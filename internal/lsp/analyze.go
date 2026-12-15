package lsp

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/diag"
	"github.com/xiongnemo/anima/internal/docgen"
	"github.com/xiongnemo/anima/internal/lint"
	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/parser"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/stdlib"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
)

type symbolEntry struct {
	Name       string
	Kind       int
	Detail     string
	Doc        string
	RawDoc     string
	URI        string
	Span       ast.Span
	Children   []symbolEntry
	CompKind   int
	MemberDocs map[string]symbolEntry
}

type importEntry struct {
	Alias    string
	RawPath  string
	IsLocal  bool
	TargetFS string
	Span     ast.Span
}

type localBinding struct {
	Name    string
	TypeStr string
	Type    sema.Type
	IsParam bool
	Span    ast.Span
}

type funcScope struct {
	Name      string
	StartLine int // 1-based
	EndLine   int // 1-based
	Bindings  map[string]localBinding
	Order     []string
}

type docSnapshot struct {
	URI          string
	Path         string
	Text         string
	Lines        []string
	ModuleDoc    string
	Program      *ast.Program
	Info         *sema.ProgramInfo
	LintFindings []lint.Finding
	Scopes       []funcScope
	Symbols      map[string]symbolEntry
	SymbolOrder  []string
	Outline      []symbolEntry
	Imports      map[string]importEntry
	Diagnostics  []Diagnostic
	ParseFailed  bool
}

var (
	errLocRe   = regexp.MustCompile(`^(?:in imported module [^:]+:\s*)?(.+?):(\d+):(\d+):\s*(.+)$`)
	declLineRe = regexp.MustCompile(`^(def|entity|type|workflow|machine|monitor|port|system|property|progress|model|protocol)\s+([A-Za-z_][A-Za-z0-9_]*)`)
)

func cloneAndRefreshFallback(snap, prev *docSnapshot) {
	// Map top-level declaration names to their current 1-based line numbers in snap.Lines.
	declLines := map[string][]int{}
	for idx, ln := range snap.Lines {
		if m := declLineRe.FindStringSubmatch(ln); m != nil {
			declLines[m[2]] = append(declLines[m[2]], idx+1)
		}
	}
	usedIdx := map[string]int{}
	refreshSpan := func(name string, sp ast.Span) ast.Span {
		if lines := declLines[name]; len(lines) > 0 {
			i := usedIdx[name]
			if i >= len(lines) {
				i = len(lines) - 1
			}
			usedIdx[name] = i + 1
			sp.Line = lines[i]
			sp.Col = 1
		}
		return sp
	}

	snap.Imports = prev.Imports
	snap.Program = prev.Program
	snap.Info = prev.Info
	snap.Scopes = prev.Scopes
	snap.SymbolOrder = append([]string(nil), prev.SymbolOrder...)
	for _, sym := range prev.Outline {
		s2 := sym
		s2.Span = refreshSpan(s2.Name, s2.Span)
		snap.Outline = append(snap.Outline, s2)
		if _, exists := snap.Symbols[s2.Name]; !exists {
			snap.Symbols[s2.Name] = s2
		}
	}
	for k, sym := range prev.Symbols {
		if _, exists := snap.Symbols[k]; !exists {
			s2 := sym
			s2.Span = refreshSpan(s2.Name, s2.Span)
			snap.Symbols[k] = s2
		}
	}
}

func analyzeDocument(uri, text string, prev *docSnapshot) *docSnapshot {
	filePath := URIToPath(uri)
	snap := &docSnapshot{
		URI:     uri,
		Path:    filePath,
		Text:    text,
		Lines:   strings.Split(text, "\n"),
		Symbols: map[string]symbolEntry{},
		Imports: map[string]importEntry{},
	}

	// Always parse raw AST first so symbols/hover/definition/outline work even if loader/sema fails.
	rawProg, parseErr := parser.Parse(filePath, text)
	if rawProg != nil {
		snap.Program = rawProg
		indexProgramSymbols(snap, rawProg, uri, filePath)
		snap.Scopes = indexFuncScopes(rawProg, filePath, nil, len(snap.Lines))
	} else if prev != nil {
		// Preserve last-known symbols, outline, and imports during incomplete edits (e.g. typing `u.`),
		// refreshing top-level declaration line numbers against the current buffer.
		cloneAndRefreshFallback(snap, prev)
	}
	if parseErr != nil {
		snap.ParseFailed = true
		snap.Diagnostics = append(snap.Diagnostics, errorToDiagnostic(parseErr.Error(), "anima-parser", filePath, snap.Lines))
		return snap
	}

	// Run static linter on the parsed AST.
	snap.LintFindings = lint.Analyze(rawProg)
	for _, f := range snap.LintFindings {
		sev := SeverityWarning
		if f.Severity == lint.SeverityHint {
			sev = SeverityHint
		}
		msg := f.Message
		if f.Fix != "" {
			msg += " (" + f.Fix + ")"
		}
		snap.Diagnostics = append(snap.Diagnostics, Diagnostic{
			Range:    spanToRange(f.Span, snap.Lines),
			Severity: sev,
			Code:     f.Code,
			Source:   "anima-lint",
			Message:  msg,
		})
	}

	// Load with local multi-file imports.
	prog, err := loader.LoadSource(filePath, text)
	if err != nil {
		snap.Diagnostics = append(snap.Diagnostics, errorToDiagnostic(err.Error(), "anima-loader", filePath, snap.Lines))
		return snap
	}

	// Semantic & type check.
	info, err := sema.Check(prog)
	if err != nil {
		snap.Diagnostics = append(snap.Diagnostics, errorToDiagnostic(err.Error(), "anima-sema", filePath, snap.Lines))
		return snap
	}
	snap.Program = prog
	snap.Info = info
	snap.Scopes = indexFuncScopes(prog, filePath, info, len(snap.Lines))

	// Run all 5 formal verification kernels and map diagnostics accurately to this file.
	sparkRep := spark.Verify(info)
	ltsRep := lts.Verify(info)
	petriRep := petri.Verify(info)
	relRep := rel.Verify(info)
	distRep := dist.Verify(info)

	rep := diag.Verification(filePath, text, prog, sparkRep, ltsRep, petriRep, relRep, distRep)
	for _, d := range rep.Diagnostics {
		snap.Diagnostics = append(snap.Diagnostics, verificationDiagnostic(snap, d))
	}

	return snap
}

func sameFile(a, b string) bool {
	if a == b {
		return true
	}
	aa, err1 := filepath.Abs(a)
	bb, err2 := filepath.Abs(b)
	if err1 == nil && err2 == nil && aa == bb {
		return true
	}
	return false
}

func spanToRange(sp ast.Span, lines []string) Range {
	line := sp.Line - 1
	if line < 0 {
		line = 0
	}
	col := sp.Col - 1
	if col < 0 {
		col = 0
	}
	endCol := col + 1
	if line < len(lines) {
		ln := lines[line]
		if col > len(ln) {
			col = len(ln)
		}
		endCol = len(ln)
		col = byteColToUTF16(ln, col)
		endCol = byteColToUTF16(ln, endCol)
		if endCol <= col {
			endCol = col + 1
		}
	}
	return Range{
		Start: Position{Line: line, Character: col},
		End:   Position{Line: line, Character: endCol},
	}
}

func spanForFile(sp ast.Span, currentFile string, lines []string) (Range, bool) {
	if sp.File != "" && !sameFile(sp.File, currentFile) {
		return Range{Start: Position{Line: 0, Character: 0}, End: Position{Line: 0, Character: 1}}, false
	}
	return spanToRange(sp, lines), true
}

func errorToDiagnostic(msg, source, currentFile string, lines []string) Diagnostic {
	if m := errLocRe.FindStringSubmatch(msg); m != nil {
		errFile := m[1]
		lineNum, _ := strconv.Atoi(m[2])
		colNum, _ := strconv.Atoi(m[3])
		text := m[4]
		if sameFile(errFile, currentFile) {
			return Diagnostic{
				Range:    spanToRange(ast.Span{File: errFile, Line: lineNum, Col: colNum}, lines),
				Severity: SeverityError,
				Source:   source,
				Message:  text,
			}
		}
		return Diagnostic{
			Range:    Range{Start: Position{Line: 0, Character: 0}, End: Position{Line: 0, Character: 1}},
			Severity: SeverityError,
			Source:   source,
			Message:  msg,
		}
	}
	return Diagnostic{
		Range:    Range{Start: Position{Line: 0, Character: 0}, End: Position{Line: 0, Character: 1}},
		Severity: SeverityError,
		Source:   source,
		Message:  msg,
	}
}

func verificationDiagnostic(snap *docSnapshot, d diag.Diagnostic) Diagnostic {
	var sp ast.Span
	if loc := d.Location; loc != nil {
		sp = ast.Span{File: loc.File, Line: loc.Line, Col: loc.Col}
	}
	rng, local := spanForFile(sp, snap.Path, snap.Lines)
	var b strings.Builder
	fmt.Fprintf(&b, "%s %s", strings.ToUpper(d.Kernel), d.Status)
	if d.Scope != "" {
		fmt.Fprintf(&b, " [%s]", d.Scope)
	}
	fmt.Fprintf(&b, ": %s", d.Message)
	if c := d.Counterexample; c != nil {
		switch c.Kind {
		case "assignment":
			var pairs []string
			for k, v := range c.Assignment {
				pairs = append(pairs, fmt.Sprintf("%s=%d", k, v))
			}
			sort.Strings(pairs)
			fmt.Fprintf(&b, " (counterexample: %s)", strings.Join(pairs, ", "))
		case "instance":
			fmt.Fprintf(&b, " | counterexample: %s", c.Instance)
		case "trace":
			for _, st := range c.Trace {
				fmt.Fprintf(&b, "\n%d. ", st.Index+1)
				if c.CycleStart != nil && *c.CycleStart == st.Index {
					b.WriteString("[cycle] ")
				}
				if st.Actor != "" {
					b.WriteString(st.Actor + ": ")
				}
				b.WriteString(st.Action)
				if st.Target != "" {
					b.WriteString(" -> " + st.Target)
				}
				if st.Detail != "" {
					b.WriteString(" " + st.Detail)
				}
			}
		}
	}
	if !local {
		fmt.Fprintf(&b, " [in %s]", sp)
	}
	return Diagnostic{Data: &d, Range: rng, Severity: SeverityError, Code: d.Code, Source: "anima-" + d.Kernel, Message: b.String()}
}

// --- AST Symbol Indexing ---

func indexProgramSymbols(snap *docSnapshot, prog *ast.Program, uri, filePath string) {
	docIdx := docgen.Extract(snap.Text)
	snap.ModuleDoc = docIdx.ModuleDoc
	attachDoc := func(e *symbolEntry) {
		if e.RawDoc == "" && e.Span.Line > 0 {
			e.RawDoc = docIdx.DocForLine(e.Span.Line)
		}
		if e.RawDoc != "" {
			if e.Doc != "" {
				e.Doc += "\n\n" + e.RawDoc
			} else {
				e.Doc = e.RawDoc
			}
		}
	}
	addSymRaw := func(e symbolEntry, withDoc bool) {
		if withDoc {
			attachDoc(&e)
		}
		snap.Outline = append(snap.Outline, e)
		if _, exists := snap.Symbols[e.Name]; !exists {
			snap.SymbolOrder = append(snap.SymbolOrder, e.Name)
			snap.Symbols[e.Name] = e
		}
	}
	addSym := func(e symbolEntry) {
		addSymRaw(e, true)
	}

	for _, d := range prog.Decls {
		switch decl := d.(type) {
		case *ast.ImportDecl:
			isLocal := !strings.HasPrefix(decl.Path, "std.")
			targetFS := ""
			if isLocal {
				// LoadSource reports resolution errors; don't fabricate a fallback path.
				targetFS, _ = loader.ResolveImportPath(filePath, decl.Path)
			}
			snap.Imports[decl.Alias] = importEntry{
				Alias:    decl.Alias,
				RawPath:  decl.Path,
				IsLocal:  isLocal,
				TargetFS: targetFS,
				Span:     decl.Span,
			}

		case *ast.TypeDecl:
			detail := "type"
			var doc strings.Builder
			fmt.Fprintf(&doc, "```anima\ntype %s = ", decl.Name)
			if decl.Alias != nil {
				detail = formatTypeExpr(decl.Alias)
				doc.WriteString(detail)
			} else if len(decl.Variants) > 0 {
				names := make([]string, 0, len(decl.Variants))
				for _, v := range decl.Variants {
					names = append(names, v.Name)
				}
				detail = strings.Join(names, " | ")
				doc.WriteString(detail)
			}
			doc.WriteString("\n```")
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindEnum,
				CompKind: CompletionKindClass,
				Detail:   detail,
				Doc:      doc.String(),
				URI:      uri,
				Span:     decl.Span,
			})
			for _, v := range decl.Variants {
				addSymRaw(symbolEntry{
					Name:     v.Name,
					Kind:     SymbolKindEvent,
					CompKind: CompletionKindClass,
					Detail:   "variant of " + decl.Name,
					Doc:      fmt.Sprintf("```anima\n%s :: %s\n```", v.Name, decl.Name),
					URI:      uri,
					Span:     v.Span,
				}, v.Span.Line != decl.Span.Line)
			}

		case *ast.EntityDecl:
			members := map[string]symbolEntry{}
			var children []symbolEntry
			var doc strings.Builder
			fmt.Fprintf(&doc, "```anima\nentity %s:\n", decl.Name)
			for _, f := range decl.Fields {
				ft := formatTypeExpr(f.Type)
				fmt.Fprintf(&doc, "    %s: %s\n", f.Name, ft)
				me := symbolEntry{
					Name:     f.Name,
					Kind:     SymbolKindField,
					CompKind: CompletionKindField,
					Detail:   ft,
					Doc:      fmt.Sprintf("```anima\n%s.%s: %s\n```", decl.Name, f.Name, ft),
					URI:      uri,
					Span:     f.Span,
				}
				attachDoc(&me)
				members[f.Name] = me
				children = append(children, me)
			}
			for _, r := range decl.Relations {
				fmt.Fprintf(&doc, "    rel %s -> %s\n", r.Name, r.Target)
				me := symbolEntry{
					Name:     r.Name,
					Kind:     SymbolKindProperty,
					CompKind: CompletionKindField,
					Detail:   "rel -> " + r.Target,
					Doc:      fmt.Sprintf("```anima\nrel %s -> %s\n```", r.Name, r.Target),
					URI:      uri,
					Span:     r.Span,
				}
				attachDoc(&me)
				members[r.Name] = me
				children = append(children, me)
			}
			if len(decl.Invariants) > 0 {
				fmt.Fprintf(&doc, "    # %d invariant(s)\n", len(decl.Invariants))
			}
			doc.WriteString("```")
			addSym(symbolEntry{
				Name:       decl.Name,
				Kind:       SymbolKindStruct,
				CompKind:   CompletionKindStruct,
				Detail:     fmt.Sprintf("entity (%d fields)", len(decl.Fields)),
				Doc:        doc.String(),
				URI:        uri,
				Span:       decl.Span,
				Children:   children,
				MemberDocs: members,
			})

		case *ast.FuncDecl:
			sig := formatFuncSig(decl)
			var doc strings.Builder
			fmt.Fprintf(&doc, "```anima\n%s\n```", sig)
			if len(decl.Requires) > 0 || len(decl.Ensures) > 0 || decl.Decreases != nil {
				doc.WriteString("\n\n**Contracts:**")
				if len(decl.Requires) > 0 {
					fmt.Fprintf(&doc, "\n- `requires`: %d clause(s)", len(decl.Requires))
				}
				if len(decl.Ensures) > 0 {
					fmt.Fprintf(&doc, "\n- `ensures`: %d clause(s)", len(decl.Ensures))
				}
				if decl.Decreases != nil {
					doc.WriteString("\n- `decreases`: termination proof present")
				}
			}
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindFunction,
				CompKind: CompletionKindFunction,
				Detail:   sig,
				Doc:      doc.String(),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.WorkflowDecl:
			params := make([]string, 0, len(decl.Params))
			for _, p := range decl.Params {
				params = append(params, fmt.Sprintf("%s: %s", p.Name, formatTypeExpr(p.Type)))
			}
			ret := "void"
			if decl.ReturnType != nil {
				ret = formatTypeExpr(decl.ReturnType)
			}
			sig := fmt.Sprintf("workflow %s(%s) -> %s", decl.Name, strings.Join(params, ", "), ret)
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindMethod,
				CompKind: CompletionKindFunction,
				Detail:   sig,
				Doc:      fmt.Sprintf("```anima\n%s\n```\nPetri / WF-Net verified workflow (%d nodes).", sig, len(decl.Nodes)),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.MachineDecl:
			kw := decl.Kind
			if kw == "" {
				kw = "machine"
			}
			states := make([]string, 0, len(decl.States))
			for _, s := range decl.States {
				states = append(states, s.Name)
			}
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindClass,
				CompKind: CompletionKindClass,
				Detail:   fmt.Sprintf("%s (%d states)", kw, len(decl.States)),
				Doc:      fmt.Sprintf("```anima\n%s %s\n```\nStates: `%s`", kw, decl.Name, strings.Join(states, "`, `")),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.PortDecl:
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindInterface,
				CompKind: CompletionKindClass,
				Detail:   fmt.Sprintf("port (%d externs)", len(decl.Externs)),
				Doc:      fmt.Sprintf("```anima\nport %s\n```\nTypestate-checked port with %d extern operation(s).", decl.Name, len(decl.Externs)),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.SystemDecl:
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindNamespace,
				CompKind: CompletionKindModule,
				Detail:   fmt.Sprintf("system (%d parts, %d checks)", len(decl.Instances), len(decl.Checks)),
				Doc:      fmt.Sprintf("```anima\nsystem %s\n```\nFSP/LTS parallel composition of %d instance(s) with %d check(s).", decl.Name, len(decl.Instances), len(decl.Checks)),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.PropertyDecl:
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindEvent,
				CompKind: CompletionKindClass,
				Detail:   "safety property",
				Doc:      fmt.Sprintf("```anima\nproperty %s\n```\nLTS safety property automaton.", decl.Name),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.ProgressDecl:
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindEvent,
				CompKind: CompletionKindClass,
				Detail:   "progress property",
				Doc:      fmt.Sprintf("```anima\nprogress %s\n```\nLTS liveness/progress property.", decl.Name),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.ModelDecl:
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindNamespace,
				CompKind: CompletionKindModule,
				Detail:   fmt.Sprintf("model (%d facts, %d asserts, %d runs)", len(decl.Facts), len(decl.Asserts), len(decl.Runs)),
				Doc:      fmt.Sprintf("```anima\nmodel %s\n```\nBounded relational model (Alloy/Kodkod-style).", decl.Name),
				URI:      uri,
				Span:     decl.Span,
			})

		case *ast.ProtocolDecl:
			addSym(symbolEntry{
				Name:     decl.Name,
				Kind:     SymbolKindNamespace,
				CompKind: CompletionKindModule,
				Detail:   fmt.Sprintf("protocol (%d roles, %d invariants)", len(decl.Roles), len(decl.Invariants)),
				Doc:      fmt.Sprintf("```anima\nprotocol %s\n```\nDistributed bounded model checking protocol.", decl.Name),
				URI:      uri,
				Span:     decl.Span,
			})
		}
	}
}

func formatFuncSig(fn *ast.FuncDecl) string {
	params := make([]string, 0, len(fn.Params))
	for _, p := range fn.Params {
		params = append(params, fmt.Sprintf("%s: %s", p.Name, formatTypeExpr(p.Type)))
	}
	ret := "void"
	if fn.ReturnType != nil {
		ret = formatTypeExpr(fn.ReturnType)
	}
	return fmt.Sprintf("def %s(%s) -> %s", fn.Name, strings.Join(params, ", "), ret)
}

func formatTypeExpr(t ast.TypeExpr) string {
	if t == nil {
		return "any"
	}
	return t.String()
}

// loadImportedSymbols parses a local imported .anm file on demand for cross-file hover/definition/completion.
func loadImportedSymbols(targetFS string) *docSnapshot {
	raw, err := os.ReadFile(targetFS)
	if err != nil {
		return nil
	}
	return sourceSymbols(targetFS, PathToURI(targetFS), string(raw))
}

func (s *Server) importedSymbols(imp importEntry) *docSnapshot {
	if imp.IsLocal && imp.TargetFS != "" {
		return s.getImportedDoc(imp.TargetFS)
	}
	src, ok := stdlib.Source(imp.RawPath)
	if !ok {
		return nil
	}
	snap := sourceSymbols(imp.RawPath, "", src)
	if snap != nil {
		public := snap.SymbolOrder[:0]
		for _, name := range snap.SymbolOrder {
			if strings.HasPrefix(name, "_") {
				delete(snap.Symbols, name)
			} else {
				public = append(public, name)
			}
		}
		snap.SymbolOrder = public
	}
	return snap
}

func sourceSymbols(targetFS, uri, src string) *docSnapshot {
	prog, err := parser.Parse(targetFS, src)
	if prog == nil && err != nil {
		return nil
	}
	snap := &docSnapshot{
		URI:     uri,
		Path:    targetFS,
		Text:    src,
		Lines:   strings.Split(src, "\n"),
		Symbols: map[string]symbolEntry{},
		Imports: map[string]importEntry{},
	}
	if prog != nil {
		snap.Program = prog
		snap.Scopes = indexFuncScopes(prog, targetFS, nil, len(snap.Lines))
		indexProgramSymbols(snap, prog, uri, targetFS)
	}
	return snap
}

func lookupStdlibDoc(modPath string) (stdlib.ModuleSpec, bool) {
	for _, m := range stdlib.Modules {
		if m.Path == modPath || strings.HasPrefix(modPath, m.Path+".") {
			return m, true
		}
	}
	return stdlib.ModuleSpec{}, false
}
