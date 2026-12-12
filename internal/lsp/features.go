package lsp

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"unicode/utf16"
	"unicode/utf8"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/format"
	"github.com/xiongnemo/anima/internal/lexer"
	"github.com/xiongnemo/anima/internal/parser"
	"github.com/xiongnemo/anima/internal/pkg"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/stdlib"
)

// --- Built-in function docs & signatures ---

type builtinDoc struct {
	Name   string
	Params []string
	Ret    string
	Doc    string
}

var builtinDocs = []builtinDoc{
	{Name: "print", Params: []string{"value: any"}, Ret: "void", Doc: "Print a value followed by a newline to stdout."},
	{Name: "len", Params: []string{"x: list | str | map"}, Ret: "int[0..]", Doc: "Return the length of a list, string, or map."},
	{Name: "str", Params: []string{"value: any"}, Ret: "str", Doc: "Convert a value to its string representation."},
	{Name: "to_str", Params: []string{"value: any"}, Ret: "str", Doc: "Convert a value to its string representation."},
	{Name: "int", Params: []string{"value: str | int"}, Ret: "int", Doc: "Convert a value to an integer."},
	{Name: "abs", Params: []string{"x: int"}, Ret: "int[0..]", Doc: "Return the absolute value of an integer."},
	{Name: "min", Params: []string{"a: int", "b: int"}, Ret: "int", Doc: "Return the smaller of two integers."},
	{Name: "max", Params: []string{"a: int", "b: int"}, Ret: "int", Doc: "Return the larger of two integers."},
	{Name: "range", Params: []string{"start: int", "end?: int"}, Ret: "list[int]", Doc: "Produce a half-open integer range for iteration."},
	{Name: "assert", Params: []string{"cond: bool"}, Ret: "void", Doc: "Assert a boolean condition (verified statically by SPARK)."},
	{Name: "Some", Params: []string{"value: T"}, Ret: "Option[T]", Doc: "Construct a present Option value."},
	{Name: "Ok", Params: []string{"value: T"}, Ret: "Result[T, E]", Doc: "Construct a successful Result value."},
	{Name: "Err", Params: []string{"error: E"}, Ret: "Result[T, E]", Doc: "Construct a failed Result value."},
}

var builtinByName = func() map[string]builtinDoc {
	m := make(map[string]builtinDoc, len(builtinDocs))
	for _, b := range builtinDocs {
		m[b.Name] = b
	}
	return m
}()

var listMethodSigs = []sema.StdMemberSig{
	{Name: "append", Params: []string{"item: T"}, Label: "append(item: T)"},
	{Name: "len", Params: nil, Label: "len()"},
	{Name: "pop", Params: nil, Label: "pop()"},
}

var strMethodSigs = []sema.StdMemberSig{
	{Name: "contains", Params: []string{"sub: str"}, Label: "contains(sub: str)"},
	{Name: "ends_with", Params: []string{"suffix: str"}, Label: "ends_with(suffix: str)"},
	{Name: "len", Params: nil, Label: "len()"},
	{Name: "replace", Params: []string{"old: str", "new: str"}, Label: "replace(old: str, new: str)"},
	{Name: "split", Params: []string{"sep: str"}, Label: "split(sep: str)"},
	{Name: "starts_with", Params: []string{"prefix: str"}, Label: "starts_with(prefix: str)"},
	{Name: "to_lower", Params: nil, Label: "to_lower()"},
	{Name: "to_upper", Params: nil, Label: "to_upper()"},
	{Name: "trim", Params: nil, Label: "trim()"},
}

var mapMethodSigs = []sema.StdMemberSig{
	{Name: "contains", Params: []string{"key: K"}, Label: "contains(key: K)"},
	{Name: "get", Params: []string{"key: K"}, Label: "get(key: K)"},
	{Name: "keys", Params: nil, Label: "keys()"},
	{Name: "len", Params: nil, Label: "len()"},
}

type snippetDef struct {
	Label  string
	Detail string
	Insert string
}

var animaSnippets = []snippetDef{
	{
		Label:  "def",
		Detail: "Function with contract",
		Insert: "def ${1:name}(${2:x: int}) -> ${3:int}:\n    requires ${4:x >= 0}\n    ensures ${5:result >= 0}\n    ${0:return x}",
	},
	{
		Label:  "entity",
		Detail: "Entity with invariant",
		Insert: "entity ${1:Name}:\n    ${2:value}: ${3:int}\n    invariant ${4:value >= 0}$0",
	},
	{
		Label:  "machine",
		Detail: "FSP/LTS state machine",
		Insert: "machine ${1:Name}:\n    state ${2:Idle}:\n        on ${3:start} -> ${4:Running}\n    state ${4:Running}:\n        on ${5:stop} -> ${2:Idle}$0",
	},
	{
		Label:  "monitor",
		Detail: "Guarded FSP/LTS monitor",
		Insert: "monitor ${1:Name}:\n    var ${2:count}: int[0..${3:10}] = 0\n    state ${4:Ready}:\n        on ${5:inc} when ${2:count} < ${3:10} -> ${4:Ready}:\n            ${2:count} = ${2:count} + 1$0",
	},
	{
		Label:  "workflow",
		Detail: "Petri / WF-Net workflow",
		Insert: "workflow ${1:Name}(${2:x: int}) -> ${3:int}:\n    start -> ${4:step_one}\n    step ${4:step_one}:\n        ${0:return x}\n        -> done",
	},
	{
		Label:  "system",
		Detail: "Composed LTS system",
		Insert: "system ${1:Name}:\n    ${2:a}: ${3:MachineA}\n    ${4:b}: ${5:MachineB}$0",
	},
	{
		Label:  "model",
		Detail: "Alloy relational model",
		Insert: "model ${1:Name}:\n    sig ${2:Node}:\n        ${3:next}: lone ${2:Node}\n    assert ${4:Safe}:\n        ${0:all n: Node | n != n.next}\n    check ${4:Safe} for 4",
	},
	{
		Label:  "protocol",
		Detail: "Distributed protocol BMC",
		Insert: "protocol ${1:Name}:\n    role ${2:Node} count ${3:3}:\n        state ${4:Init}\n    invariant ${5:Safe}:\n        ${0:True}",
	},
	{
		Label:  "match",
		Detail: "Pattern match statement",
		Insert: "match ${1:expr}:\n    ${2:Ok(v)} -> ${3:return v}\n    ${4:Err(e)} -> ${0:return 0}",
	},
	{
		Label:  "while",
		Detail: "Verified while loop",
		Insert: "while ${1:i < n}:\n    invariant ${2:0 <= i and i <= n}\n    decreases ${3:n - i}\n    ${0:i = i + 1}",
	},
}

// --- Per-function scope & type indexing ---

func indexFuncScopes(prog *ast.Program, filePath string, info *sema.ProgramInfo, totalLines int) []funcScope {
	if prog == nil {
		return nil
	}
	inFile := func(sp ast.Span) bool {
		return filePath == "" || sp.File == "" || sameFile(sp.File, filePath)
	}
	var declStarts []int
	for _, d := range prog.Decls {
		if sp := d.GetSpan(); sp.Line > 0 && inFile(sp) {
			declStarts = append(declStarts, sp.Line)
		}
	}
	sort.Ints(declStarts)

	nextDeclLine := func(line int) int {
		for _, s := range declStarts {
			if s > line {
				return s - 1
			}
		}
		if totalLines < line {
			return line
		}
		return totalLines
	}

	var scopes []funcScope
	for _, d := range prog.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || !inFile(fn.Span) {
			continue
		}
		sc := funcScope{
			Name:      fn.Name,
			StartLine: fn.Span.Line,
			EndLine:   nextDeclLine(fn.Span.Line),
			Bindings:  map[string]localBinding{},
		}
		var fi *sema.FuncInfo
		if info != nil {
			fi = info.Funcs[fn.Name]
		}
		for i, p := range fn.Params {
			var ty sema.Type
			tyStr := formatTypeExpr(p.Type)
			if fi != nil && fi.Type != nil && i < len(fi.Type.Params) && fi.Type.Params[i].Type != nil {
				ty = fi.Type.Params[i].Type
				tyStr = ty.String()
			}
			sc.Bindings[p.Name] = localBinding{
				Name:    p.Name,
				TypeStr: tyStr,
				Type:    ty,
				IsParam: true,
				Span:    p.Span,
			}
			sc.Order = append(sc.Order, p.Name)
		}
		collectLocalBindings(&sc, fn.Body, info)
		scopes = append(scopes, sc)
	}
	return scopes
}

func collectLocalBindings(sc *funcScope, stmts []ast.Stmt, info *sema.ProgramInfo) {
	for _, st := range stmts {
		switch s := st.(type) {
		case *ast.LetAssignStmt:
			if s.Name == "" || s.Name == "_" {
				continue
			}
			var ty sema.Type
			tyStr := ""
			if s.TypeAnno != nil {
				tyStr = formatTypeExpr(s.TypeAnno)
			}
			if info != nil && s.Value != nil {
				if inferred, ok := info.ExprTypes[s.Value]; ok && inferred != nil {
					ty = inferred
					if tyStr == "" {
						tyStr = inferred.String()
					}
				}
			}
			if _, exists := sc.Bindings[s.Name]; !exists {
				sc.Bindings[s.Name] = localBinding{
					Name:    s.Name,
					TypeStr: tyStr,
					Type:    ty,
					Span:    s.Span,
				}
				sc.Order = append(sc.Order, s.Name)
			}
		case *ast.ForStmt:
			if s.Var != "" && s.Var != "_" {
				if _, exists := sc.Bindings[s.Var]; !exists {
					var elemTy sema.Type
					tyStr := ""
					if info != nil && s.Iterable != nil {
						if lt, ok := info.ExprTypes[s.Iterable].(*sema.ListType); ok && lt.Elem != nil {
							elemTy = lt.Elem
							tyStr = elemTy.String()
						}
					}
					sc.Bindings[s.Var] = localBinding{
						Name:    s.Var,
						TypeStr: tyStr,
						Type:    elemTy,
						Span:    s.Span,
					}
					sc.Order = append(sc.Order, s.Var)
				}
			}
			collectLocalBindings(sc, s.Body, info)
		case *ast.IfStmt:
			for _, br := range s.Branches {
				collectLocalBindings(sc, br.Body, info)
			}
			collectLocalBindings(sc, s.Else, info)
		case *ast.WhileStmt:
			collectLocalBindings(sc, s.Body, info)
		case *ast.MatchStmt:
			for _, arm := range s.Arms {
				collectPatternLocals(sc, arm.Pattern)
				collectLocalBindings(sc, arm.Body, info)
			}
		}
	}
}

func collectPatternLocals(sc *funcScope, p ast.Pattern) {
	switch pat := p.(type) {
	case *ast.VarPat:
		if pat.Name != "" && pat.Name != "_" {
			if _, exists := sc.Bindings[pat.Name]; !exists {
				sc.Bindings[pat.Name] = localBinding{
					Name: pat.Name,
					Span: pat.Span,
				}
				sc.Order = append(sc.Order, pat.Name)
			}
		}
	case *ast.VariantPat:
		for _, f := range pat.Fields {
			collectPatternLocals(sc, f)
		}
	}
}

func findScopeAtLine(snap *docSnapshot, line1 int) *funcScope {
	for i := range snap.Scopes {
		sc := &snap.Scopes[i]
		if line1 >= sc.StartLine && line1 <= sc.EndLine {
			return sc
		}
	}
	return nil
}

func dotPrefixBefore(lines []string, pos Position) (string, bool) {
	if pos.Line < 0 || pos.Line >= len(lines) {
		return "", false
	}
	line := lines[pos.Line]
	c := pos.Character
	if c > len(line) {
		c = len(line)
	}
	prefixText := line[:c]
	identStart := len(prefixText)
	for identStart > 0 && isIdentChar(prefixText[identStart-1]) {
		identStart--
	}
	if identStart <= 0 || prefixText[identStart-1] != '.' {
		return "", false
	}
	dot := identStart - 1
	qStart := dot
	for qStart > 0 && isIdentChar(prefixText[qStart-1]) {
		qStart--
	}
	if qStart >= dot {
		return "", false
	}
	return prefixText[qStart:dot], true
}

// --- Smart Completion ---

func (s *Server) buildCompletions(snap *docSnapshot, pos Position) []CompletionItem {
	var items []CompletionItem

	// 1. Dot completion: `<prefix>.`
	if prefix, ok := dotPrefixBefore(snap.Lines, pos); ok {
		// 1a. `import std.` -> standard library modules.
		if prefix == "std" {
			for _, mod := range stdlib.Modules {
				short := strings.TrimPrefix(mod.Path, "std.")
				items = append(items, CompletionItem{
					Label:         short,
					Kind:          CompletionKindModule,
					Detail:        mod.Path,
					Documentation: mod.Description + "\n\n" + mod.VerificationGuarantee,
				})
			}
			return items
		}

		// 1b. Imported module alias (stdlib or local .anm).
		if imp, ok := snap.Imports[prefix]; ok {
			if imp.IsLocal && imp.TargetFS != "" {
				if modSnap := s.getImportedDoc(imp.TargetFS); modSnap != nil {
					for _, name := range modSnap.SymbolOrder {
						sym := modSnap.Symbols[name]
						items = append(items, CompletionItem{
							Label:         sym.Name,
							Kind:          sym.CompKind,
							Detail:        sym.Detail,
							Documentation: sym.Doc,
						})
					}
				}
				return items
			}
			for _, sig := range sema.StdlibMemberSigs(imp.RawPath) {
				items = append(items, CompletionItem{
					Label:            sig.Name,
					Kind:             CompletionKindFunction,
					Detail:           fmt.Sprintf("%s.%s", imp.RawPath, sig.Label),
					InsertText:       snippetForCall(sig.Name, sig.Params),
					InsertTextFormat: InsertTextFormatSnippet,
				})
			}
			return items
		}

		// 1c. Local variable / parameter member completion (entity fields, handle methods, list/str/map).
		if sc := findScopeAtLine(snap, pos.Line+1); sc != nil {
			if b, ok := sc.Bindings[prefix]; ok {
				items = memberCompletionsForType(snap, b.Type, b.TypeStr)
				if len(items) > 0 {
					return items
				}
			}
		}
		if typeStr := inferBindingTypeTextually(snap, pos.Line, prefix); typeStr != "" {
			items = memberCompletionsForType(snap, nil, typeStr)
			if len(items) > 0 {
				return items
			}
		}

		// 1d. Top-level entity name (e.g. `EntityName.`).
		if sym, ok := snap.Symbols[prefix]; ok && len(sym.Children) > 0 {
			for _, ch := range sym.Children {
				items = append(items, CompletionItem{
					Label:         ch.Name,
					Kind:          ch.CompKind,
					Detail:        ch.Detail,
					Documentation: ch.Doc,
				})
			}
			return items
		}
		return items
	}

	// 2. In-scope local variables & parameters (sorted first).
	seen := map[string]bool{}
	if sc := findScopeAtLine(snap, pos.Line+1); sc != nil {
		for _, name := range sc.Order {
			b := sc.Bindings[name]
			if seen[name] {
				continue
			}
			seen[name] = true
			detail := b.TypeStr
			if detail == "" {
				if b.IsParam {
					detail = "parameter"
				} else {
					detail = "local variable"
				}
			}
			items = append(items, CompletionItem{
				Label:    name,
				Kind:     CompletionKindVariable,
				Detail:   detail,
				SortText: "0_" + name,
			})
		}
	}

	// 3. Top-level symbols in current file.
	for _, name := range snap.SymbolOrder {
		if seen[name] {
			continue
		}
		seen[name] = true
		sym := snap.Symbols[name]
		items = append(items, CompletionItem{
			Label:         sym.Name,
			Kind:          sym.CompKind,
			Detail:        sym.Detail,
			Documentation: sym.Doc,
			SortText:      "1_" + sym.Name,
		})
	}

	// 4. Import aliases.
	aliases := make([]string, 0, len(snap.Imports))
	for a := range snap.Imports {
		aliases = append(aliases, a)
	}
	sort.Strings(aliases)
	for _, a := range aliases {
		if seen[a] {
			continue
		}
		seen[a] = true
		imp := snap.Imports[a]
		items = append(items, CompletionItem{
			Label:    a,
			Kind:     CompletionKindModule,
			Detail:   "import " + imp.RawPath,
			SortText: "2_" + a,
		})
	}

	// 5. Built-in functions.
	for _, b := range builtinDocs {
		if seen[b.Name] {
			continue
		}
		seen[b.Name] = true
		items = append(items, CompletionItem{
			Label:            b.Name,
			Kind:             CompletionKindFunction,
			Detail:           fmt.Sprintf("builtin %s(%s) -> %s", b.Name, strings.Join(b.Params, ", "), b.Ret),
			Documentation:    b.Doc,
			InsertText:       snippetForCall(b.Name, b.Params),
			InsertTextFormat: InsertTextFormatSnippet,
			SortText:         "3_" + b.Name,
		})
	}

	// 6. Standard library full paths.
	for _, mod := range stdlib.Modules {
		items = append(items, CompletionItem{
			Label:         mod.Path,
			Kind:          CompletionKindModule,
			Detail:        mod.Description,
			Documentation: mod.VerificationGuarantee,
			SortText:      "4_" + mod.Path,
		})
	}

	// 7. Snippets for block constructs.
	for _, sn := range animaSnippets {
		items = append(items, CompletionItem{
			Label:            sn.Label,
			Kind:             CompletionKindSnippet,
			Detail:           sn.Detail,
			InsertText:       sn.Insert,
			InsertTextFormat: InsertTextFormatSnippet,
			SortText:         "5_" + sn.Label,
		})
	}

	// 8. Keywords.
	for _, kw := range animaKeywords {
		if seen[kw] {
			continue
		}
		items = append(items, CompletionItem{
			Label:    kw,
			Kind:     CompletionKindKeyword,
			Detail:   "keyword",
			SortText: "6_" + kw,
		})
	}

	return items
}

// inferBindingTypeTextually recovers the declared type annotation of a parameter
// or typed local when the current buffer has a transient syntax error (e.g. while
// typing `car.` inside a newly added function).
func inferBindingTypeTextually(snap *docSnapshot, line0 int, name string) string {
	if line0 < 0 || line0 >= len(snap.Lines) {
		return ""
	}
	for i := line0; i >= 0; i-- {
		trimmed := strings.TrimSpace(snap.Lines[i])
		// Typed local: `name: Type = ...`
		if strings.HasPrefix(trimmed, name+":") {
			rest := strings.TrimSpace(trimmed[len(name)+1:])
			if eq := strings.IndexByte(rest, '='); eq >= 0 {
				rest = strings.TrimSpace(rest[:eq])
			}
			if rest != "" {
				return rest
			}
		}
		// Enclosing function header: `def foo(a: T, b: U) -> R:`
		if strings.HasPrefix(snap.Lines[i], "def ") || strings.HasPrefix(snap.Lines[i], "workflow ") {
			open := strings.IndexByte(trimmed, '(')
			close := strings.LastIndexByte(trimmed, ')')
			if open >= 0 && close > open {
				params := splitTopLevelCommas(trimmed[open+1 : close])
				for _, p := range params {
					colon := strings.IndexByte(p, ':')
					if colon < 0 {
						continue
					}
					pname := strings.TrimSpace(p[:colon])
					if pname == name {
						return strings.TrimSpace(p[colon+1:])
					}
				}
			}
			break
		}
	}
	return ""
}

func splitTopLevelCommas(s string) []string {
	var out []string
	depth := 0
	start := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				out = append(out, s[start:i])
				start = i + 1
			}
		}
	}
	out = append(out, s[start:])
	return out
}

func memberCompletionsForType(snap *docSnapshot, ty sema.Type, typeStr string) []CompletionItem {
	var items []CompletionItem
	switch t := ty.(type) {
	case *sema.EntityType:
		var symMembers map[string]symbolEntry
		if snap != nil {
			if sym, ok := snap.Symbols[t.Name]; ok {
				symMembers = sym.MemberDocs
			}
		}
		for _, f := range t.Fields {
			detail := ""
			if f.Type != nil {
				detail = f.Type.String()
			}
			doc := ""
			if me, ok := symMembers[f.Name]; ok {
				doc = me.Doc
			}
			items = append(items, CompletionItem{
				Label:         f.Name,
				Kind:          CompletionKindField,
				Detail:        detail,
				Documentation: doc,
			})
		}
		for _, rel := range t.Relations {
			doc := ""
			if me, ok := symMembers[rel.Name]; ok {
				doc = me.Doc
			}
			items = append(items, CompletionItem{
				Label:         rel.Name,
				Kind:          CompletionKindField,
				Detail:        fmt.Sprintf("rel -> %s", rel.Target),
				Documentation: doc,
			})
		}
		return items
	case *sema.HandleType:
		for _, sig := range sema.StdlibMemberSigs(t.Name) {
			items = append(items, CompletionItem{
				Label:            sig.Name,
				Kind:             CompletionKindMethod,
				Detail:           fmt.Sprintf("%s.%s", t.Name, sig.Label),
				InsertText:       snippetForCall(sig.Name, sig.Params),
				InsertTextFormat: InsertTextFormatSnippet,
			})
		}
		return items
	case *sema.ListType:
		return sigsToCompletionItems(listMethodSigs, "list")
	case sema.StrType:
		return sigsToCompletionItems(strMethodSigs, "str")
	case *sema.MapType:
		return sigsToCompletionItems(mapMethodSigs, "map")
	}

	// Fallback: if sema failed mid-edit, resolve entity/collection/handle types by TypeStr name.
	if typeStr != "" {
		if strings.HasPrefix(typeStr, "list[") || typeStr == "list" {
			return sigsToCompletionItems(listMethodSigs, "list")
		}
		if typeStr == "str" {
			return sigsToCompletionItems(strMethodSigs, "str")
		}
		if strings.HasPrefix(typeStr, "map[") || typeStr == "map" {
			return sigsToCompletionItems(mapMethodSigs, "map")
		}
		if sigs := sema.StdlibMemberSigs(typeStr); len(sigs) > 0 {
			return sigsToCompletionItems(sigs, typeStr)
		}
		if sym, ok := snap.Symbols[typeStr]; ok && len(sym.Children) > 0 {
			for _, ch := range sym.Children {
				items = append(items, CompletionItem{
					Label:         ch.Name,
					Kind:          ch.CompKind,
					Detail:        ch.Detail,
					Documentation: ch.Doc,
				})
			}
			return items
		}
	}
	return items
}

func sigsToCompletionItems(sigs []sema.StdMemberSig, owner string) []CompletionItem {
	items := make([]CompletionItem, 0, len(sigs))
	for _, sig := range sigs {
		items = append(items, CompletionItem{
			Label:            sig.Name,
			Kind:             CompletionKindMethod,
			Detail:           fmt.Sprintf("%s.%s", owner, sig.Label),
			InsertText:       snippetForCall(sig.Name, sig.Params),
			InsertTextFormat: InsertTextFormatSnippet,
		})
	}
	return items
}

func snippetForCall(name string, params []string) string {
	if len(params) == 0 {
		return name + "()$0"
	}
	var args []string
	idx := 1
	for _, p := range params {
		pName := p
		if colon := strings.IndexByte(pName, ':'); colon > 0 {
			pName = strings.TrimSpace(pName[:colon])
		}
		if strings.HasSuffix(pName, "?") {
			continue
		}
		args = append(args, fmt.Sprintf("${%d:%s}", idx, pName))
		idx++
	}
	if len(args) == 0 {
		return name + "($0)"
	}
	return fmt.Sprintf("%s(%s)$0", name, strings.Join(args, ", "))
}

// --- Signature Help ---

func (s *Server) handleSignatureHelp(params TextDocumentPositionParams) *SignatureHelp {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	callee, activeParam, ok := callContextAt(snap.Lines, params.Position)
	if !ok || callee == "" {
		return nil
	}

	var sigInfo *SignatureInformation

	// 1. Qualified call: `alias.func` or `var.method`.
	if dot := strings.LastIndexByte(callee, '.'); dot > 0 {
		recv := callee[:dot]
		member := callee[dot+1:]
		if imp, ok := snap.Imports[recv]; ok {
			if imp.IsLocal && imp.TargetFS != "" {
				if modSnap := s.getImportedDoc(imp.TargetFS); modSnap != nil {
					sigInfo = funcSignatureFromSnapshot(modSnap, member)
				}
			} else {
				for _, ms := range sema.StdlibMemberSigs(imp.RawPath) {
					if ms.Name == member {
						sigInfo = stdMemberToSigInfo(imp.RawPath+"."+ms.Name, ms)
						break
					}
				}
			}
		} else if sc := findScopeAtLine(snap, params.Position.Line+1); sc != nil {
			if b, ok := sc.Bindings[recv]; ok {
				sigInfo = methodSignatureForType(b.Type, member)
			}
		}
	} else {
		// 2. Local function / workflow / entity constructor.
		sigInfo = funcSignatureFromSnapshot(snap, callee)
		// 3. Built-in function.
		if sigInfo == nil {
			if b, ok := builtinByName[callee]; ok {
				pi := make([]ParameterInformation, 0, len(b.Params))
				for _, p := range b.Params {
					pi = append(pi, ParameterInformation{Label: p})
				}
				sigInfo = &SignatureInformation{
					Label:         fmt.Sprintf("%s(%s) -> %s", b.Name, strings.Join(b.Params, ", "), b.Ret),
					Documentation: b.Doc,
					Parameters:    pi,
				}
			}
		}
	}

	if sigInfo == nil {
		return nil
	}
	if len(sigInfo.Parameters) > 0 && activeParam >= len(sigInfo.Parameters) {
		activeParam = len(sigInfo.Parameters) - 1
	}
	return &SignatureHelp{
		Signatures:      []SignatureInformation{*sigInfo},
		ActiveSignature: 0,
		ActiveParameter: activeParam,
	}
}

func funcSignatureFromSnapshot(snap *docSnapshot, name string) *SignatureInformation {
	if snap.Program == nil {
		return nil
	}
	for _, d := range snap.Program.Decls {
		switch decl := d.(type) {
		case *ast.FuncDecl:
			if decl.Name != name {
				continue
			}
			var params []string
			var pi []ParameterInformation
			for _, p := range decl.Params {
				lbl := fmt.Sprintf("%s: %s", p.Name, formatTypeExpr(p.Type))
				params = append(params, lbl)
				pi = append(pi, ParameterInformation{Label: lbl})
			}
			ret := formatTypeExpr(decl.ReturnType)
			doc := ""
			if sym, ok := snap.Symbols[decl.Name]; ok {
				doc = sym.RawDoc
			}
			return &SignatureInformation{
				Label:         fmt.Sprintf("def %s(%s) -> %s", decl.Name, strings.Join(params, ", "), ret),
				Documentation: doc,
				Parameters:    pi,
			}
		case *ast.WorkflowDecl:
			if decl.Name != name {
				continue
			}
			var params []string
			var pi []ParameterInformation
			for _, p := range decl.Params {
				lbl := fmt.Sprintf("%s: %s", p.Name, formatTypeExpr(p.Type))
				params = append(params, lbl)
				pi = append(pi, ParameterInformation{Label: lbl})
			}
			ret := formatTypeExpr(decl.ReturnType)
			doc := ""
			if sym, ok := snap.Symbols[decl.Name]; ok {
				doc = sym.RawDoc
			}
			return &SignatureInformation{
				Label:         fmt.Sprintf("workflow %s(%s) -> %s", decl.Name, strings.Join(params, ", "), ret),
				Documentation: doc,
				Parameters:    pi,
			}
		case *ast.EntityDecl:
			if decl.Name != name {
				continue
			}
			var params []string
			var pi []ParameterInformation
			for _, f := range decl.Fields {
				lbl := fmt.Sprintf("%s: %s", f.Name, formatTypeExpr(f.Type))
				params = append(params, lbl)
				pi = append(pi, ParameterInformation{Label: lbl})
			}
			doc := ""
			if sym, ok := snap.Symbols[decl.Name]; ok {
				doc = sym.RawDoc
			}
			return &SignatureInformation{
				Label:         fmt.Sprintf("entity %s(%s)", decl.Name, strings.Join(params, ", ")),
				Documentation: doc,
				Parameters:    pi,
			}
		}
	}
	return nil
}

func methodSignatureForType(ty sema.Type, member string) *SignatureInformation {
	var sigs []sema.StdMemberSig
	var prefix string
	switch t := ty.(type) {
	case *sema.HandleType:
		sigs = sema.StdlibMemberSigs(t.Name)
		prefix = t.Name
	case *sema.ListType:
		sigs = listMethodSigs
		prefix = "list"
	case sema.StrType:
		sigs = strMethodSigs
		prefix = "str"
	case *sema.MapType:
		sigs = mapMethodSigs
		prefix = "map"
	}
	for _, ms := range sigs {
		if ms.Name == member {
			return stdMemberToSigInfo(prefix+"."+ms.Name, ms)
		}
	}
	return nil
}

func stdMemberToSigInfo(full string, ms sema.StdMemberSig) *SignatureInformation {
	pi := make([]ParameterInformation, 0, len(ms.Params))
	for _, p := range ms.Params {
		pi = append(pi, ParameterInformation{Label: p})
	}
	return &SignatureInformation{
		Label:      fmt.Sprintf("%s(%s)", full, strings.Join(ms.Params, ", ")),
		Parameters: pi,
	}
}

// callContextAt scans backward from pos on the current line to find the enclosing
// call expression and the 0-based active parameter index.
func callContextAt(lines []string, pos Position) (callee string, activeParam int, ok bool) {
	if pos.Line < 0 || pos.Line >= len(lines) {
		return "", 0, false
	}
	line := lines[pos.Line]
	col := pos.Character
	if col > len(line) {
		col = len(line)
	}
	depth := 0
	commas := 0
	openIdx := -1
	inStr := false
	for i := col - 1; i >= 0; i-- {
		ch := line[i]
		if ch == '"' && (i == 0 || line[i-1] != '\\') {
			inStr = !inStr
			continue
		}
		if inStr {
			continue
		}
		switch ch {
		case ')', ']', '}':
			depth++
		case '(':
			if depth == 0 {
				openIdx = i
				goto foundOpen
			}
			depth--
		case '[', '{':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				commas++
			}
		}
	}
foundOpen:
	if openIdx <= 0 {
		return "", 0, false
	}
	end := openIdx
	for end > 0 && (line[end-1] == ' ' || line[end-1] == '\t') {
		end--
	}
	start := end
	for start > 0 && (isIdentChar(line[start-1]) || line[start-1] == '.') {
		start--
	}
	if start >= end {
		return "", 0, false
	}
	return line[start:end], commas, true
}

// --- Document Formatting ---

func (s *Server) handleFormatting(params DocumentFormattingParams) []TextEdit {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	formatted, err := format.Format(snap.Path, snap.Text)
	if err != nil || formatted == snap.Text {
		return nil
	}
	endLine := len(snap.Lines) - 1
	if endLine < 0 {
		endLine = 0
	}
	endCol := 0
	if endLine < len(snap.Lines) {
		endCol = len(snap.Lines[endLine])
	}
	return []TextEdit{
		{
			Range: Range{
				Start: Position{Line: 0, Character: 0},
				End:   Position{Line: endLine, Character: endCol},
			},
			NewText: formatted,
		},
	}
}

// --- Code Actions (Quick Fixes) ---

func (s *Server) handleCodeAction(params CodeActionParams) []CodeAction {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	var actions []CodeAction
	for _, d := range params.Context.Diagnostics {
		if d.Source != "anima-lint" {
			continue
		}
		lineIdx := d.Range.Start.Line
		if lineIdx < 0 || lineIdx >= len(snap.Lines) {
			continue
		}
		lineText := snap.Lines[lineIdx]
		deleteLineRange := Range{
			Start: Position{Line: lineIdx, Character: 0},
			End:   Position{Line: lineIdx + 1, Character: 0},
		}
		if lineIdx+1 >= len(snap.Lines) {
			deleteLineRange.End = Position{Line: lineIdx, Character: len(lineText)}
		}

		switch d.Code {
		case "W001":
			actions = append(actions, CodeAction{
				Title:       "Remove unused import",
				Kind:        "quickfix",
				Diagnostics: []Diagnostic{d},
				IsPreferred: true,
				Edit: &WorkspaceEdit{
					Changes: map[string][]TextEdit{
						snap.URI: {{Range: deleteLineRange, NewText: ""}},
					},
				},
			})
		case "W002":
			// Prefix the unused local identifier at the diagnostic position with '_'.
			// (W003 unused parameters are excluded because Anima supports named-argument
			// calls like `f(x=1)`, so renaming only the declaration would break callers.)
			col := d.Range.Start.Character
			if col >= 0 && col < len(lineText) {
				actions = append(actions, CodeAction{
					Title:       "Prefix unused identifier with '_'",
					Kind:        "quickfix",
					Diagnostics: []Diagnostic{d},
					IsPreferred: true,
					Edit: &WorkspaceEdit{
						Changes: map[string][]TextEdit{
							snap.URI: {{
								Range:   Range{Start: Position{Line: lineIdx, Character: col}, End: Position{Line: lineIdx, Character: col}},
								NewText: "_",
							}},
						},
					},
				})
			}
		case "W005":
			// Only offer single-line deletion for standalone (non-block) statements so we
			// never orphan an indented block body (e.g. `if`/`for`/`while`/`match`).
			if isSafeSingleLineStmt(snap.Lines, lineIdx) {
				actions = append(actions, CodeAction{
					Title:       "Remove unreachable statement",
					Kind:        "quickfix",
					Diagnostics: []Diagnostic{d},
					IsPreferred: true,
					Edit: &WorkspaceEdit{
						Changes: map[string][]TextEdit{
							snap.URI: {{Range: deleteLineRange, NewText: ""}},
						},
					},
				})
			}
		case "W009":
			// Only delete the whole line when the self-assignment is the entire statement
			// on that line (not an inline match arm like `pat -> x = x`).
			if isStandaloneSelfAssignLine(lineText) {
				actions = append(actions, CodeAction{
					Title:       "Remove redundant self-assignment",
					Kind:        "quickfix",
					Diagnostics: []Diagnostic{d},
					IsPreferred: true,
					Edit: &WorkspaceEdit{
						Changes: map[string][]TextEdit{
							snap.URI: {{Range: deleteLineRange, NewText: ""}},
						},
					},
				})
			}
		}
	}
	return actions
}

func leadingIndent(s string) int {
	n := 0
	for n < len(s) && (s[n] == ' ' || s[n] == '\t') {
		n++
	}
	return n
}

func isSafeSingleLineStmt(lines []string, lineIdx int) bool {
	if lineIdx < 0 || lineIdx >= len(lines) {
		return false
	}
	trimmed := strings.TrimSpace(lines[lineIdx])
	if trimmed == "" || strings.HasSuffix(trimmed, ":") {
		return false
	}
	curIndent := leadingIndent(lines[lineIdx])
	for i := lineIdx + 1; i < len(lines); i++ {
		t := strings.TrimSpace(lines[i])
		if t == "" || strings.HasPrefix(t, "#") {
			continue
		}
		return leadingIndent(lines[i]) <= curIndent
	}
	return true
}

func isStandaloneSelfAssignLine(line string) bool {
	trimmed := strings.TrimSpace(line)
	if idx := strings.IndexByte(trimmed, '#'); idx >= 0 {
		trimmed = strings.TrimSpace(trimmed[:idx])
	}
	parts := strings.Split(trimmed, "=")
	if len(parts) != 2 {
		return false
	}
	lhs := strings.TrimSpace(parts[0])
	rhs := strings.TrimSpace(parts[1])
	return lhs != "" && lhs == rhs && isValidIdent(lhs)
}

func isValidIdent(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if i == 0 {
			if !((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_') {
				return false
			}
		} else if !isIdentChar(c) {
			return false
		}
	}
	return true
}

// --- Lexer-accurate identifier occurrences (References, DocumentHighlight, Rename) ---

// posSpan is a 1-based inclusive (line, col) range; startCol/endCol == 0 means full line.
type posSpan struct {
	startLine int
	startCol  int
	endLine   int
	endCol    int
}

type identSearchOpts struct {
	aliasOnly        bool
	minLine1         int
	maxLine1         int
	skipMemberAccess bool      // skip `.ident`
	skipNamedArg     bool      // skip `ident = ...` inside `(...)`
	requireAlias     string    // only match `<alias>.ident`
	typeSpans        []posSpan // AST-derived qualified type-annotation spans (never shadowed by value locals)
	shadowedRanges   []posSpan // skip occurrences inside these 1-based posSpans
}

func byteColToUTF16(line string, byteCol0 int) int {
	if byteCol0 <= 0 {
		return 0
	}
	if byteCol0 > len(line) {
		byteCol0 = len(line)
	}
	u16 := 0
	for i := 0; i < byteCol0; {
		r, size := utf8.DecodeRuneInString(line[i:])
		if r > 0xFFFF {
			u16 += 2
		} else {
			u16++
		}
		i += size
	}
	return u16
}

func utf16ColToByte(line string, u16Col int) int {
	if u16Col <= 0 {
		return 0
	}
	u16 := 0
	for i := 0; i < len(line); {
		if u16 >= u16Col {
			return i
		}
		r, size := utf8.DecodeRuneInString(line[i:])
		r1, r2 := utf16.EncodeRune(r)
		if r1 != '\uFFFD' && r2 != '\uFFFD' {
			u16 += 2
		} else {
			u16++
		}
		i += size
	}
	return len(line)
}

func posInShadowedRanges(line1, col1 int, ranges []posSpan) bool {
	for _, r := range ranges {
		if line1 < r.startLine || line1 > r.endLine {
			continue
		}
		if line1 == r.startLine && r.startCol > 0 && col1 < r.startCol {
			continue
		}
		if line1 == r.endLine && r.endCol > 0 && col1 > r.endCol {
			continue
		}
		return true
	}
	return false
}

// Return the module identifier in `mod.name` or `((mod)).name`, never
// the argument of `call(mod).name` or a field of `obj.mod.name`.
func moduleBeforeDot(toks []lexer.Token, dot int) int {
	if dot <= 0 || dot >= len(toks) || toks[dot].Kind != lexer.TokDot {
		return -1
	}
	id := dot - 1
	for id >= 0 && toks[id].Kind == lexer.TokRParen {
		id--
	}
	if id < 0 || toks[id].Kind != lexer.TokIdent {
		return -1
	}
	start := id
	for n := dot - id - 1; n > 0; n-- {
		start--
		if start < 0 || toks[start].Kind != lexer.TokLParen {
			return -1
		}
	}
	if start > 0 {
		switch toks[start-1].Kind {
		case lexer.TokDot:
			return -1
		case lexer.TokIdent, lexer.TokRParen, lexer.TokRBracket:
			if start != id {
				return -1
			}
		}
	}
	return id
}

func tokenMatchesIdentFilter(toks []lexer.Token, idx int, ident string, parenDepth int, opts identSearchOpts) bool {
	tok := toks[idx]
	if tok.Kind != lexer.TokIdent || tok.Text != ident {
		return false
	}
	if opts.requireAlias != "" {
		id := moduleBeforeDot(toks, idx-1)
		return id >= 0 && toks[id].Text == opts.requireAlias
	}
	if opts.skipMemberAccess && idx > 0 && toks[idx-1].Kind == lexer.TokDot {
		return false
	}
	if opts.aliasOnly {
		dot := idx + 1
		for dot < len(toks) && toks[dot].Kind == lexer.TokRParen {
			dot++
		}
		return moduleBeforeDot(toks, dot) == idx
	}
	if opts.skipNamedArg && parenDepth > 0 && idx+1 < len(toks) && toks[idx+1].Kind == lexer.TokAssign {
		return false
	}
	return true
}

// findIdentRangesInFStr unescapes a single-line or multiline f-string token
// identically to the lexer while retaining a map back to source (line0, byteCol)
// positions, then scans `{expr}` interpolations identically to the parser.
func findIdentRangesInFStr(filePath string, lines []string, line0, fstrByteStart int, ident string, opts identSearchOpts) []Range {
	if line0 < 0 || line0 >= len(lines) {
		return nil
	}
	firstLine := lines[line0]
	if fstrByteStart < 0 || fstrByteStart+2 >= len(firstLine) {
		return nil
	}
	quote := firstLine[fstrByteStart+1]
	if quote != '"' && quote != '\'' {
		return nil
	}
	type rawPos struct {
		line0   int
		byteCol int
	}
	var unescaped []byte
	var rawMap []rawPos

	isTriple := fstrByteStart+3 < len(firstLine) && firstLine[fstrByteStart+2] == quote && firstLine[fstrByteStart+3] == quote
	if isTriple {
		done := false
		lineCont := false
		for lIdx := line0; lIdx < len(lines) && !done; lIdx++ {
			ln := lines[lIdx]
			i := 0
			if lIdx == line0 {
				i = fstrByteStart + 4
			} else if !lineCont {
				unescaped = append(unescaped, '\n')
				rawMap = append(rawMap, rawPos{line0: -1, byteCol: -1})
			}
			lineCont = false
			for i < len(ln) {
				ch := ln[i]
				if ch == '\\' {
					if i+1 < len(ln) {
						next := ln[i+1]
						var outByte byte
						switch next {
						case 'n':
							outByte = '\n'
						case 'r':
							outByte = '\r'
						case 't':
							outByte = '\t'
						case '\\':
							outByte = '\\'
						case '"':
							outByte = '"'
						case '\'':
							outByte = '\''
						default:
							outByte = next
						}
						unescaped = append(unescaped, outByte)
						rawMap = append(rawMap, rawPos{line0: lIdx, byteCol: i + 1})
						i += 2
						continue
					}
					lineCont = true
					break
				}
				if i+2 < len(ln) && ln[i] == quote && ln[i+1] == quote && ln[i+2] == quote {
					extra := 0
					for extra < 2 && i+3+extra < len(ln) && ln[i+3+extra] == quote {
						unescaped = append(unescaped, quote)
						rawMap = append(rawMap, rawPos{line0: lIdx, byteCol: i + extra})
						extra++
					}
					done = true
					break
				}
				unescaped = append(unescaped, ch)
				rawMap = append(rawMap, rawPos{line0: lIdx, byteCol: i})
				i++
			}
		}
	} else {
		i := fstrByteStart + 2
		for i < len(firstLine) {
			ch := firstLine[i]
			if ch == '\\' && i+1 < len(firstLine) {
				next := firstLine[i+1]
				var outByte byte
				switch next {
				case 'n':
					outByte = '\n'
				case 'r':
					outByte = '\r'
				case 't':
					outByte = '\t'
				case '\\':
					outByte = '\\'
				case '"':
					outByte = '"'
				case '\'':
					outByte = '\''
				default:
					outByte = next
				}
				unescaped = append(unescaped, outByte)
				rawMap = append(rawMap, rawPos{line0: line0, byteCol: i + 1})
				i += 2
				continue
			}
			if ch == quote {
				break
			}
			unescaped = append(unescaped, ch)
			rawMap = append(rawMap, rawPos{line0: line0, byteCol: i})
			i++
		}
	}

	var out []Range
	u := 0
	for u < len(unescaped) {
		if unescaped[u] == '{' {
			if u+1 < len(unescaped) && unescaped[u+1] == '{' {
				u += 2
				continue
			}
			exprStart := u + 1
			depth := 1
			j := exprStart
			var innerQuote byte
			for j < len(unescaped) && depth > 0 {
				c := unescaped[j]
				if innerQuote != 0 {
					if c == '\\' {
						j += 2
						continue
					}
					if c == innerQuote {
						innerQuote = 0
					}
					j++
					continue
				}
				if c == '"' || c == '\'' {
					innerQuote = c
				} else if c == '{' {
					depth++
				} else if c == '}' {
					depth--
					if depth == 0 {
						break
					}
				}
				j++
			}
			if depth == 0 && j > exprStart {
				exprSrc := string(unescaped[exprStart:j])
				exprLineStarts := []int{0}
				for idx := 0; idx < len(exprSrc); idx++ {
					if exprSrc[idx] == '\n' {
						exprLineStarts = append(exprLineStarts, idx+1)
					}
				}
				if exprToks, err := lexer.Lex(filePath, exprSrc); err == nil {
					binding := opts.requireAlias
					if binding == "" {
						binding = ident
					}
					shadows := lambdaShadowSpans(exprToks, binding)
					pDepth := 0
					for k, et := range exprToks {
						switch et.Kind {
						case lexer.TokLParen:
							pDepth++
						case lexer.TokRParen:
							if pDepth > 0 {
								pDepth--
							}
						}
						if !tokenMatchesIdentFilter(exprToks, k, ident, pDepth, opts) || posInShadowedRanges(et.Span.Line, et.Span.Col, shadows) {
							continue
						}
						if et.Span.Line < 1 || et.Span.Line > len(exprLineStarts) {
							continue
						}
						uStart := exprStart + exprLineStarts[et.Span.Line-1] + (et.Span.Col - 1)
						if uStart >= 0 && uStart < len(rawMap) {
							rp := rawMap[uStart]
							if rp.line0 < 0 || rp.line0 >= len(lines) {
								continue
							}
							targetLine := lines[rp.line0]
							byteStart := rp.byteCol
							byteEnd := byteStart + len(ident)
							if byteStart >= 0 && byteEnd <= len(targetLine) && targetLine[byteStart:byteEnd] == ident {
								out = append(out, Range{
									Start: Position{Line: rp.line0, Character: byteColToUTF16(targetLine, byteStart)},
									End:   Position{Line: rp.line0, Character: byteColToUTF16(targetLine, byteEnd)},
								})
							}
						}
					}
				}
				u = j + 1
				continue
			}
		} else if unescaped[u] == '}' && u+1 < len(unescaped) && unescaped[u+1] == '}' {
			u += 2
			continue
		}
		u++
	}
	return out
}

func collectTypeExprSpans(te ast.TypeExpr, qualName string, dotIdx int, out *[]posSpan) {
	if te == nil {
		return
	}
	record := func(name string, sp ast.Span) {
		if sp.Line <= 0 || sp.Col <= 0 {
			return
		}
		if dotIdx < 0 {
			if strings.HasPrefix(name, qualName) {
				*out = append(*out, posSpan{startLine: sp.Line, endLine: sp.Line, startCol: sp.Col, endCol: sp.Col + len(qualName) - 2})
			}
		} else if name == qualName {
			*out = append(*out, posSpan{startLine: sp.Line, endLine: sp.Line, startCol: sp.Col + dotIdx + 1, endCol: sp.Col + len(name) - 1})
		}
	}
	switch t := te.(type) {
	case *ast.SimpleType:
		record(t.Name, t.Span)
	case *ast.GenericType:
		record(t.Name, t.Span)
		for _, a := range t.Args {
			collectTypeExprSpans(a, qualName, dotIdx, out)
		}
	case *ast.FuncType:
		for _, p := range t.Params {
			collectTypeExprSpans(p, qualName, dotIdx, out)
		}
		collectTypeExprSpans(t.ReturnType, qualName, dotIdx, out)
	}
}

func collectTypeSpansInStmts(stmts []ast.Stmt, qualName string, dotIdx int, out *[]posSpan) {
	for _, st := range stmts {
		switch s := st.(type) {
		case *ast.LetAssignStmt:
			collectTypeExprSpans(s.TypeAnno, qualName, dotIdx, out)
		case *ast.ForStmt:
			collectTypeSpansInStmts(s.Body, qualName, dotIdx, out)
		case *ast.WhileStmt:
			collectTypeSpansInStmts(s.Body, qualName, dotIdx, out)
		case *ast.IfStmt:
			for _, br := range s.Branches {
				collectTypeSpansInStmts(br.Body, qualName, dotIdx, out)
			}
			collectTypeSpansInStmts(s.Else, qualName, dotIdx, out)
		case *ast.MatchStmt:
			for _, arm := range s.Arms {
				collectTypeSpansInStmts(arm.Body, qualName, dotIdx, out)
			}
		}
	}
}

// collectQualifiedTypeSpans walks the parsed AST to find exact 1-based spans of
// `<alias>.<word>` appearing in type-annotation positions, where value locals never
// shadow import aliases.
func collectQualifiedTypeSpans(prog *ast.Program, filePath, alias, word string) []posSpan {
	if prog == nil || alias == "" {
		return nil
	}
	qualName := alias + "." + word
	dotIdx := len(alias)
	if word == "" {
		dotIdx = -1
	} // Select the alias itself, for any qualified type.
	inFile := func(sp ast.Span) bool {
		return filePath == "" || sp.File == "" || sameFile(sp.File, filePath)
	}
	var out []posSpan
	for _, d := range prog.Decls {
		if !inFile(d.GetSpan()) {
			continue
		}
		switch decl := d.(type) {
		case *ast.FuncDecl:
			for _, p := range decl.Params {
				collectTypeExprSpans(p.Type, qualName, dotIdx, &out)
			}
			collectTypeExprSpans(decl.ReturnType, qualName, dotIdx, &out)
			collectTypeSpansInStmts(decl.Body, qualName, dotIdx, &out)
		case *ast.EntityDecl:
			for _, f := range decl.Fields {
				collectTypeExprSpans(f.Type, qualName, dotIdx, &out)
			}
		case *ast.TypeDecl:
			collectTypeExprSpans(decl.Alias, qualName, dotIdx, &out)
			for _, v := range decl.Variants {
				for _, f := range v.Fields {
					collectTypeExprSpans(f.Type, qualName, dotIdx, &out)
				}
			}
		case *ast.PortDecl:
			for _, m := range decl.Externs {
				for _, p := range m.Params {
					collectTypeExprSpans(p.Type, qualName, dotIdx, &out)
				}
				collectTypeExprSpans(m.ReturnType, qualName, dotIdx, &out)
			}
		case *ast.WorkflowDecl:
			for _, p := range decl.Params {
				collectTypeExprSpans(p.Type, qualName, dotIdx, &out)
			}
			collectTypeExprSpans(decl.ReturnType, qualName, dotIdx, &out)
		case *ast.MachineDecl:
			for _, cv := range decl.ControlVars {
				collectTypeExprSpans(cv.Type, qualName, dotIdx, &out)
			}
		case *ast.ProtocolDecl:
			for _, r := range decl.Roles {
				for _, sv := range r.States {
					collectTypeExprSpans(sv.Type, qualName, dotIdx, &out)
				}
			}
			for _, m := range decl.Messages {
				for _, f := range m.Fields {
					collectTypeExprSpans(f.Type, qualName, dotIdx, &out)
				}
			}
		}
	}
	return out
}

func findIdentRangesInSource(filePath, src, ident string, opts identSearchOpts) []Range {
	toks, err := lexer.Lex(filePath, src)
	if err != nil {
		return nil
	}
	lines := strings.Split(src, "\n")
	var out []Range
	parenDepth := 0
	importLine := 0
	for i, tok := range toks {
		if tok.Kind == lexer.TokImport {
			importLine = tok.Span.Line
		}
		if tok.Span.Line == importLine {
			// Only the final token binds a name, either after `as` or
			// implicitly at the end of a dotted or quoted module path.
			if opts.aliasOnly && i+1 < len(toks) && toks[i+1].Kind == lexer.TokNewline && importLine > 0 && importLine <= len(lines) {
				if r, ok := aliasDeclaration(lines[importLine-1], tok, ident); ok {
					out = append(out, r)
				}
			}
			continue
		}
		switch tok.Kind {
		case lexer.TokLParen:
			parenDepth++
		case lexer.TokRParen:
			if parenDepth > 0 {
				parenDepth--
			}
		}
		if opts.minLine1 > 0 && tok.Span.Line < opts.minLine1 {
			continue
		}
		if opts.maxLine1 > 0 && tok.Span.Line > opts.maxLine1 {
			continue
		}
		line0 := tok.Span.Line - 1
		if line0 < 0 || line0 >= len(lines) {
			continue
		}
		rawLine := lines[line0]
		if tok.Kind == lexer.TokFStr {
			if len(opts.shadowedRanges) > 0 && posInShadowedRanges(tok.Span.Line, tok.Span.Col, opts.shadowedRanges) {
				continue
			}
			out = append(out, findIdentRangesInFStr(filePath, lines, line0, tok.Span.Col-1, ident, opts)...)
			continue
		}
		if !tokenMatchesIdentFilter(toks, i, ident, parenDepth, opts) {
			continue
		}
		if len(opts.shadowedRanges) > 0 && posInShadowedRanges(tok.Span.Line, tok.Span.Col, opts.shadowedRanges) {
			if !posInShadowedRanges(tok.Span.Line, tok.Span.Col, opts.typeSpans) {
				continue
			}
		}
		byteStart := tok.Span.Col - 1
		byteEnd := byteStart + len(ident)
		if byteStart < 0 || byteEnd > len(rawLine) {
			continue
		}
		out = append(out, Range{
			Start: Position{Line: line0, Character: byteColToUTF16(rawLine, byteStart)},
			End:   Position{Line: line0, Character: byteColToUTF16(rawLine, byteEnd)},
		})
	}
	return out
}

func isKeyword(w string) bool {
	for _, kw := range animaKeywords {
		if kw == w {
			return true
		}
	}
	return false
}

func memberPrefixBeforeCursor(lines []string, pos Position) (string, bool) {
	if pos.Line < 0 || pos.Line >= len(lines) {
		return "", false
	}
	line := lines[pos.Line]
	bcol := utf16ColToByte(line, pos.Character)
	if bcol >= len(line) && bcol > 0 {
		bcol = len(line) - 1
	}
	start := bcol
	for start > 0 && isIdentChar(line[start-1]) {
		start--
	}
	if start == 0 || line[start-1] != '.' {
		return "", false
	}
	pEnd := start - 1
	pStart := pEnd
	for pStart > 0 && isIdentChar(line[pStart-1]) {
		pStart--
	}
	return line[pStart:pEnd], true
}

func isCursorOnMemberAccess(lines []string, pos Position) bool {
	_, ok := memberPrefixBeforeCursor(lines, pos)
	return ok
}

func stmtsMaxLine(stmts []ast.Stmt) int {
	maxL := 0
	for _, st := range stmts {
		if sp := st.GetSpan(); sp.Line > maxL {
			maxL = sp.Line
		}
		switch s := st.(type) {
		case *ast.ForStmt:
			if m := stmtsMaxLine(s.Body); m > maxL {
				maxL = m
			}
		case *ast.WhileStmt:
			if m := stmtsMaxLine(s.Body); m > maxL {
				maxL = m
			}
		case *ast.IfStmt:
			for _, br := range s.Branches {
				if m := stmtsMaxLine(br.Body); m > maxL {
					maxL = m
				}
			}
			if m := stmtsMaxLine(s.Else); m > maxL {
				maxL = m
			}
		case *ast.MatchStmt:
			for _, arm := range s.Arms {
				if arm.Span.Line > maxL {
					maxL = arm.Span.Line
				}
				if m := stmtsMaxLine(arm.Body); m > maxL {
					maxL = m
				}
			}
		}
	}
	return maxL
}

// advanceTripleQuote scans a single line for triple-quoted string transitions,
// returning the active triple-quote byte (`'"'`, `'\”`, or `0`) at end of line.
func advanceTripleQuote(line string, inTriple byte) byte {
	inStr := byte(0)
	for i := 0; i < len(line); i++ {
		ch := line[i]
		if inTriple != 0 {
			if ch == '\\' && i+1 < len(line) {
				i++
				continue
			}
			if i+2 < len(line) && line[i] == inTriple && line[i+1] == inTriple && line[i+2] == inTriple {
				extra := 0
				for extra < 2 && i+3+extra < len(line) && line[i+3+extra] == inTriple {
					extra++
				}
				i += 2 + extra
				inTriple = 0
			}
			continue
		}
		if inStr != 0 {
			if ch == '\\' && i+1 < len(line) {
				i++
				continue
			}
			if ch == inStr {
				inStr = 0
			}
			continue
		}
		if ch == '#' {
			break
		}
		if ch == '"' || ch == '\'' {
			if i+2 < len(line) && line[i+1] == ch && line[i+2] == ch {
				inTriple = ch
				i += 2
				continue
			}
			inStr = ch
		}
	}
	return inTriple
}

// bodyBlockEndLine1 returns the 1-based last line of a statement block using the first
// body statement's indentation and the AST's max statement line, so multiline headers
// (e.g. a `for` header closing at column 0) and outdented multiline strings never
// truncate the block.
func bodyBlockEndLine1(lines []string, body []ast.Stmt, maxLine1 int) int {
	if len(body) == 0 {
		return 0
	}
	firstLine := body[0].GetSpan().Line
	if firstLine < 1 || firstLine > len(lines) {
		return stmtsMaxLine(body)
	}
	bodyIndent := leadingIndent(lines[firstLine-1])
	last := firstLine
	limit := maxLine1
	if limit > len(lines) || limit <= 0 {
		limit = len(lines)
	}
	inTriple := advanceTripleQuote(lines[firstLine-1], 0)
	for l := firstLine + 1; l <= limit; l++ {
		if inTriple != 0 {
			last = l
			inTriple = advanceTripleQuote(lines[l-1], inTriple)
			continue
		}
		trimmed := strings.TrimSpace(lines[l-1])
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		if leadingIndent(lines[l-1]) < bodyIndent {
			break
		}
		last = l
		inTriple = advanceTripleQuote(lines[l-1], 0)
	}
	if m := stmtsMaxLine(body); m > last {
		last = m
	}
	return last
}

// findForVarCol1 returns the 1-based column of the loop variable in `for <var> in ...`.
func findForVarCol1(lines []string, line1 int, varName string) int {
	if line1 < 1 || line1 > len(lines) || varName == "" {
		return 0
	}
	line := lines[line1-1]
	idx := strings.Index(line, "for ")
	if idx < 0 {
		return 0
	}
	rest := line[idx+4:]
	offset := strings.Index(rest, varName)
	if offset < 0 {
		return 0
	}
	return idx + 4 + offset + 1
}

func collectShadowSpansInStmts(stmts []ast.Stmt, lines []string, ident string, blockEnd int, out *[]posSpan) {
	for i, st := range stmts {
		switch s := st.(type) {
		case *ast.LetAssignStmt:
			if s.Name == ident && s.Span.Line > 0 {
				// Shadow the LHS binding token itself, leaving the RHS initializer unshadowed.
				*out = append(*out, posSpan{
					startLine: s.Span.Line,
					startCol:  s.Span.Col,
					endLine:   s.Span.Line,
					endCol:    s.Span.Col + len(s.Name) - 1,
				})
				// Shadow subsequent statements in the same block only (after this statement).
				if i+1 < len(stmts) {
					nextLine := stmts[i+1].GetSpan().Line
					if nextLine > 0 && nextLine <= blockEnd {
						*out = append(*out, posSpan{
							startLine: nextLine,
							endLine:   blockEnd,
						})
					}
				}
			}
		case *ast.ForStmt:
			bodyEnd := bodyBlockEndLine1(lines, s.Body, blockEnd)
			if s.Var == ident && s.Span.Line > 0 {
				// Shadow the loop variable binding on the `for` line, leaving the iterable unshadowed.
				if varCol := findForVarCol1(lines, s.Span.Line, s.Var); varCol > 0 {
					*out = append(*out, posSpan{
						startLine: s.Span.Line,
						startCol:  varCol,
						endLine:   s.Span.Line,
						endCol:    varCol + len(s.Var) - 1,
					})
				}
				if len(s.Body) > 0 && bodyEnd >= s.Body[0].GetSpan().Line {
					*out = append(*out, posSpan{
						startLine: s.Body[0].GetSpan().Line,
						endLine:   bodyEnd,
					})
				}
			}
			if bodyEnd > 0 {
				collectShadowSpansInStmts(s.Body, lines, ident, bodyEnd, out)
			}
		case *ast.IfStmt:
			for _, br := range s.Branches {
				if brEnd := bodyBlockEndLine1(lines, br.Body, blockEnd); brEnd > 0 {
					collectShadowSpansInStmts(br.Body, lines, ident, brEnd, out)
				}
			}
			if elseEnd := bodyBlockEndLine1(lines, s.Else, blockEnd); elseEnd > 0 {
				collectShadowSpansInStmts(s.Else, lines, ident, elseEnd, out)
			}
		case *ast.WhileStmt:
			if wEnd := bodyBlockEndLine1(lines, s.Body, blockEnd); wEnd > 0 {
				collectShadowSpansInStmts(s.Body, lines, ident, wEnd, out)
			}
		case *ast.MatchStmt:
			for j, arm := range s.Arms {
				armLimit := blockEnd
				if j+1 < len(s.Arms) && s.Arms[j+1].Span.Line > 0 && s.Arms[j+1].Span.Line-1 < armLimit {
					armLimit = s.Arms[j+1].Span.Line - 1
				}
				armEnd := 0
				if len(arm.Body) > 0 && arm.Body[0].GetSpan().Line == arm.Span.Line {
					armEnd = stmtsMaxLine(arm.Body)
					if armEnd < arm.Span.Line {
						armEnd = arm.Span.Line
					}
				} else {
					armEnd = bodyBlockEndLine1(lines, arm.Body, armLimit)
				}
				if patternBindsIdent(arm.Pattern, ident) && arm.Span.Line > 0 {
					endL := armEnd
					if endL < arm.Span.Line {
						endL = arm.Span.Line
					}
					*out = append(*out, posSpan{startLine: arm.Span.Line, endLine: endL})
				}
				if armEnd > 0 {
					collectShadowSpansInStmts(arm.Body, lines, ident, armEnd, out)
				}
			}
		}
	}
}

func patternBindsIdent(pat ast.Pattern, ident string) bool {
	if pat == nil {
		return false
	}
	switch p := pat.(type) {
	case *ast.VarPat:
		return p.Name == ident
	case *ast.VariantPat:
		for _, sub := range p.Fields {
			if patternBindsIdent(sub, ident) {
				return true
			}
		}
	}
	return false
}

// A lambda binds its parameters only through its expression, not the next
// argument or pipeline stage. Nested delimiters belong to the expression.
func lambdaShadowSpans(toks []lexer.Token, ident string) []posSpan {
	var spans []posSpan
	for i, tok := range toks {
		if tok.Kind != lexer.TokFatArrow || i == 0 {
			continue
		}
		first, last := i-1, i-1
		if toks[last].Kind == lexer.TokRParen {
			last--
			for first > 0 && (toks[first-1].Kind == lexer.TokIdent || toks[first-1].Kind == lexer.TokComma) {
				first--
			}
		}
		for j := first; j <= last; j++ {
			if toks[j].Kind != lexer.TokIdent || toks[j].Text != ident {
				continue
			}
			start, end := toks[j].Span, tok.Span
			depth := 0
		body:
			for _, t := range toks[i+1:] {
				switch t.Kind {
				case lexer.TokLParen, lexer.TokLBracket, lexer.TokLBrace:
					depth++
				case lexer.TokRParen, lexer.TokRBracket, lexer.TokRBrace:
					if depth == 0 {
						break body
					}
					depth--
				case lexer.TokComma, lexer.TokPipe, lexer.TokColon, lexer.TokNewline, lexer.TokEOF:
					if depth == 0 {
						break body
					}
				}
				end = t.Span
				if t.Kind == lexer.TokIdent {
					end.Col += len(t.Text) - 1
				}
			}
			spans = append(spans, posSpan{startLine: start.Line, startCol: start.Col, endLine: end.Line, endCol: end.Col})
			break
		}
	}
	return spans
}

func shadowedLineSpansForTopLevel(snap *docSnapshot, ident string) []posSpan {
	if snap == nil {
		return nil
	}
	var spans []posSpan
	if strings.Contains(snap.Text, "=>") {
		if toks, err := lexer.Lex(snap.Path, snap.Text); err == nil {
			spans = lambdaShadowSpans(toks, ident)
		}
	}
	if snap.Program != nil {
		inFile := func(sp ast.Span) bool {
			return snap.Path == "" || sp.File == "" || sameFile(sp.File, snap.Path)
		}
		for _, d := range snap.Program.Decls {
			fn, ok := d.(*ast.FuncDecl)
			if !ok || !inFile(fn.Span) {
				continue
			}
			sc := findScopeAtLine(snap, fn.Span.Line)
			endLine := len(snap.Lines)
			if sc != nil {
				endLine = sc.EndLine
			}
			bodyEnd := bodyBlockEndLine1(snap.Lines, fn.Body, endLine)
			if bodyEnd > 0 {
				endLine = bodyEnd
			}
			paramShadows := false
			for _, p := range fn.Params {
				if p.Name == ident {
					paramShadows = true
					// Shadow the parameter name itself, leaving its type annotation unshadowed.
					if p.Span.Line > 0 && p.Span.Col > 0 {
						spans = append(spans, posSpan{
							startLine: p.Span.Line,
							startCol:  p.Span.Col,
							endLine:   p.Span.Line,
							endCol:    p.Span.Col + len(p.Name) - 1,
						})
					}
					break
				}
			}
			if paramShadows {
				if len(fn.Body) > 0 && endLine >= fn.Body[0].GetSpan().Line {
					spans = append(spans, posSpan{
						startLine: fn.Body[0].GetSpan().Line,
						endLine:   endLine,
					})
				}
				continue
			}
			collectShadowSpansInStmts(fn.Body, snap.Lines, ident, endLine, &spans)
		}
		return spans
	}
	for _, sc := range snap.Scopes {
		b, shadows := sc.Bindings[ident]
		if !shadows {
			continue
		}
		if b.IsParam || b.Span.Line <= sc.StartLine {
			spans = append(spans, posSpan{startLine: sc.StartLine, endLine: sc.EndLine})
			continue
		}
		spans = append(spans, posSpan{startLine: b.Span.Line, endLine: sc.EndLine})
	}
	return spans
}

func aliasDeclaration(line string, tok lexer.Token, word string) (Range, bool) {
	start := tok.Span.Col - 1
	switch tok.Kind {
	case lexer.TokIdent:
		if tok.Text != word {
			return Range{}, false
		}
	case lexer.TokStr:
		base := strings.TrimSuffix(tok.Text, ".anm")
		if base != word && !strings.HasSuffix(base, "/"+word) && !strings.HasSuffix(base, "."+word) {
			return Range{}, false
		}
		start += 1 + len(base) - len(word)
	default:
		return Range{}, false
	}
	end := start + len(word)
	if start < 0 || end > len(line) || line[start:end] != word {
		return Range{}, false
	}
	return Range{Start: Position{Line: tok.Span.Line - 1, Character: byteColToUTF16(line, start)}, End: Position{Line: tok.Span.Line - 1, Character: byteColToUTF16(line, end)}}, true
}

func aliasRanges(snap *docSnapshot, word string) []Range {
	if _, ok := snap.Imports[word]; !ok {
		return nil
	}
	opts := identSearchOpts{skipMemberAccess: true, aliasOnly: true, shadowedRanges: shadowedLineSpansForTopLevel(snap, word)}
	// The linked AST has already replaced qualified type names.
	raw, _ := parser.Parse(snap.Path, snap.Text)
	opts.typeSpans = collectQualifiedTypeSpans(raw, snap.Path, word, "")
	return findIdentRangesInSource(snap.Path, snap.Text, word, opts)
}

func nonAliasRanges(snap *docSnapshot, word string, opts identSearchOpts) []Range {
	ranges := findIdentRangesInSource(snap.Path, snap.Text, word, opts)
	aliases := aliasRanges(snap, word)
	if len(aliases) == 0 {
		return ranges
	}
	exclude := make(map[Range]bool, len(aliases))
	for _, r := range aliases {
		exclude[r] = true
	}
	return slices.DeleteFunc(ranges, func(r Range) bool { return exclude[r] })
}

func (s *Server) handleDocumentHighlight(params TextDocumentPositionParams) []DocumentHighlight {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	word, cursor, ok := wordRangeAt(snap.Lines, params.Position)
	if !ok || word == "" || isKeyword(word) {
		return nil
	}
	opts := identSearchOpts{skipMemberAccess: true}
	if isCursorOnMemberAccess(snap.Lines, params.Position) {
		opts.skipMemberAccess = false
	} else if sc := findScopeAtLine(snap, params.Position.Line+1); sc != nil {
		if _, isLocal := sc.Bindings[word]; isLocal {
			opts.minLine1 = sc.StartLine
			opts.maxLine1 = sc.EndLine
			opts.skipNamedArg = true
		}
	} else if _, isTop := snap.Symbols[word]; isTop {
		opts.skipNamedArg = true
		opts.shadowedRanges = shadowedLineSpansForTopLevel(snap, word)
	}
	ranges := aliasRanges(snap, word)
	if !slices.Contains(ranges, cursor) {
		ranges = nonAliasRanges(snap, word, opts)
	}
	out := make([]DocumentHighlight, 0, len(ranges))
	for _, r := range ranges {
		out = append(out, DocumentHighlight{Range: r, Kind: 1})
	}
	return out
}

func (s *Server) findTopLevelReferences(declSnap *docSnapshot, word string) []Location {
	var locs []Location
	ownRanges := nonAliasRanges(declSnap, word, identSearchOpts{
		skipMemberAccess: true,
		skipNamedArg:     true,
		shadowedRanges:   shadowedLineSpansForTopLevel(declSnap, word),
	})
	for _, r := range ownRanges {
		locs = append(locs, Location{URI: declSnap.URI, Range: r})
	}

	seenPath := map[string]bool{}
	if abs, err := filepath.Abs(declSnap.Path); err == nil {
		seenPath[abs] = true
	}

	s.mu.Lock()
	openDocs := make([]*docSnapshot, 0, len(s.docs))
	for _, doc := range s.docs {
		openDocs = append(openDocs, doc)
	}
	rootURI := s.rootURI
	s.mu.Unlock()

	declIsType := false
	if sym, ok := declSnap.Symbols[word]; ok && sym.Kind != SymbolKindFunction {
		declIsType = true
	}

	addCaller := func(doc *docSnapshot) {
		for alias, imp := range doc.Imports {
			if !imp.IsLocal || imp.TargetFS == "" || !sameFile(imp.TargetFS, declSnap.Path) {
				continue
			}
			var typeSpans []posSpan
			if declIsType {
				typeSpans = collectQualifiedTypeSpans(doc.Program, doc.Path, alias, word)
			}
			for _, r := range findIdentRangesInSource(doc.Path, doc.Text, word, identSearchOpts{
				requireAlias:   alias,
				typeSpans:      typeSpans,
				shadowedRanges: shadowedLineSpansForTopLevel(doc, alias),
			}) {
				locs = append(locs, Location{URI: doc.URI, Range: r})
			}
		}
	}
	for _, doc := range openDocs {
		if sameFile(doc.Path, declSnap.Path) || inPackageCache(doc.Path) {
			continue
		}
		if abs, err := filepath.Abs(doc.Path); err == nil {
			seenPath[abs] = true
		}
		addCaller(doc)
	}

	// Also scan closed .anm files under workspace root (or declaring file's directory).
	searchRoot := ""
	if rootURI != "" {
		searchRoot = URIToPath(rootURI)
	} else if declSnap.Path != "" {
		searchRoot = filepath.Dir(declSnap.Path)
	}
	if searchRoot != "" {
		_ = filepath.WalkDir(searchRoot, func(p string, d fs.DirEntry, err error) error {
			if err != nil {
				return nil
			}
			if d.IsDir() {
				name := d.Name()
				if name == ".git" || name == pkg.CacheDirName || name == "node_modules" || name == "dist" || name == "build" {
					return filepath.SkipDir
				}
				return nil
			}
			if !strings.HasSuffix(p, ".anm") {
				return nil
			}
			abs, err := filepath.Abs(p)
			if err == nil && seenPath[abs] {
				return nil
			}
			if doc := loadImportedSymbols(p); doc != nil {
				addCaller(doc)
			}
			return nil
		})
	}
	return locs
}

func (s *Server) importedSymbol(snap *docSnapshot, pos Position, prefix, word string) *docSnapshot {
	imp, ok := snap.Imports[prefix]
	if !ok || !imp.IsLocal || imp.TargetFS == "" {
		return nil
	}
	col1 := utf16ColToByte(snap.Lines[pos.Line], pos.Character) + 1
	if posInShadowedRanges(pos.Line+1, col1, shadowedLineSpansForTopLevel(snap, prefix)) {
		return nil
	}
	target := s.getImportedDoc(imp.TargetFS)
	if target != nil {
		if _, ok := target.Symbols[word]; ok {
			return target
		}
	}
	return nil
}

func (s *Server) handleReferences(params ReferenceParams) []Location {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	word, cursor, ok := wordRangeAt(snap.Lines, params.Position)
	if !ok || word == "" || isKeyword(word) {
		return nil
	}

	prefix, onMember := memberPrefixBeforeCursor(snap.Lines, params.Position)

	if aliases := aliasRanges(snap, word); slices.Contains(aliases, cursor) {
		var locs []Location
		for _, r := range aliases {
			if !params.Context.IncludeDeclaration && r.Start.Line+1 == snap.Imports[word].Span.Line {
				continue
			}
			locs = append(locs, Location{URI: snap.URI, Range: r})
		}
		return locs
	}

	// 0. Qualified reference to a local imported module (`alias.sym`): resolve the
	// declaring module and return all references across the declaring file and all callers,
	// unless `alias` is shadowed by a local variable/parameter at the cursor line.
	if onMember && prefix != "" {
		if target := s.importedSymbol(snap, params.Position, prefix, word); target != nil {
			return s.findTopLevelReferences(target, word)
		}
	}

	// 1. Local variable or parameter (only when cursor is NOT on `.member`).
	if !onMember {
		if sc := findScopeAtLine(snap, params.Position.Line+1); sc != nil {
			if _, isLocal := sc.Bindings[word]; isLocal {
				ranges := nonAliasRanges(snap, word, identSearchOpts{
					minLine1:         sc.StartLine,
					maxLine1:         sc.EndLine,
					skipMemberAccess: true,
					skipNamedArg:     true,
				})
				locs := make([]Location, 0, len(ranges))
				for _, r := range ranges {
					locs = append(locs, Location{URI: snap.URI, Range: r})
				}
				return locs
			}
		}
	}

	// 2. Top-level symbol declared in this file: search this file (excluding shadowed
	// locals and `.member` accesses) plus both open and closed importing files in workspace.
	if !onMember {
		if _, isTop := snap.Symbols[word]; isTop {
			return s.findTopLevelReferences(snap, word)
		}
	}

	// 3. Fallback: references within current document only.
	var locs []Location
	for _, r := range findIdentRangesInSource(snap.Path, snap.Text, word, identSearchOpts{}) {
		locs = append(locs, Location{URI: snap.URI, Range: r})
	}
	return locs
}

func inPackageCache(path string) bool {
	return strings.Contains("/"+filepath.ToSlash(path), "/"+pkg.CacheDirName+"/")
}

func (s *Server) isSafeRenameTarget(snap *docSnapshot, pos Position, word string) bool {
	if snap == nil || word == "" || isKeyword(word) || inPackageCache(snap.Path) {
		return false
	}
	for _, imp := range snap.Imports {
		if imp.Span.Line == pos.Line+1 {
			return false
		}
	}
	if _, cursor, ok := wordRangeAt(snap.Lines, pos); ok && slices.Contains(aliasRanges(snap, word), cursor) {
		return false
	}
	if prefix, member := memberPrefixBeforeCursor(snap.Lines, pos); member {
		target := s.importedSymbol(snap, pos, prefix, word)
		if target == nil || inPackageCache(target.Path) {
			return false
		}
		s.mu.Lock()
		root := s.rootURI
		s.mu.Unlock()
		if root == "" {
			return false
		}
		rel, err := filepath.Rel(URIToPath(root), target.Path)
		return err == nil && filepath.IsLocal(rel)
	}
	if sc := findScopeAtLine(snap, pos.Line+1); sc != nil {
		if _, isLocal := sc.Bindings[word]; isLocal {
			return true
		}
	}
	_, isTop := snap.Symbols[word]
	return isTop
}

func (s *Server) handlePrepareRename(params TextDocumentPositionParams) *PrepareRenameResult {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	word, rng, ok := wordRangeAt(snap.Lines, params.Position)
	if !ok || !s.isSafeRenameTarget(snap, params.Position, word) {
		return nil
	}
	return &PrepareRenameResult{Range: rng, Placeholder: word}
}

func (s *Server) handleRename(params RenameParams) *WorkspaceEdit {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil || !isValidIdent(params.NewName) || isKeyword(params.NewName) {
		return nil
	}
	word, _, ok := wordRangeAt(snap.Lines, params.Position)
	if !ok || !s.isSafeRenameTarget(snap, params.Position, word) {
		return nil
	}
	locs := s.handleReferences(ReferenceParams{
		TextDocument: params.TextDocument,
		Position:     params.Position,
		Context:      ReferenceContext{IncludeDeclaration: true},
	})
	if len(locs) == 0 {
		return nil
	}
	changes := map[string][]TextEdit{}
	for _, loc := range locs {
		changes[loc.URI] = append(changes[loc.URI], TextEdit{
			Range:   loc.Range,
			NewText: params.NewName,
		})
	}
	return &WorkspaceEdit{Changes: changes}
}

func wordRangeAt(lines []string, pos Position) (string, Range, bool) {
	if pos.Line < 0 || pos.Line >= len(lines) {
		return "", Range{}, false
	}
	line := lines[pos.Line]
	if pos.Character < 0 {
		return "", Range{}, false
	}
	col := utf16ColToByte(line, pos.Character)
	if col >= len(line) && col > 0 {
		col = len(line) - 1
	}
	if col >= len(line) || !isIdentChar(line[col]) {
		return "", Range{}, false
	}
	start := col
	for start > 0 && isIdentChar(line[start-1]) {
		start--
	}
	end := col + 1
	for end < len(line) && isIdentChar(line[end]) {
		end++
	}
	return line[start:end], Range{
		Start: Position{Line: pos.Line, Character: byteColToUTF16(line, start)},
		End:   Position{Line: pos.Line, Character: byteColToUTF16(line, end)},
	}, true
}

// --- Inlay Hints ---

func (s *Server) handleInlayHint(params InlayHintParams) []InlayHint {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil || snap.Program == nil || snap.Info == nil {
		return nil
	}
	var hints []InlayHint
	var walk func(stmts []ast.Stmt)
	walk = func(stmts []ast.Stmt) {
		for _, st := range stmts {
			switch x := st.(type) {
			case *ast.LetAssignStmt:
				if x.TypeAnno != nil || x.Name == "_" || x.Value == nil {
					continue
				}
				line0 := x.Span.Line - 1
				if line0 < params.Range.Start.Line || line0 > params.Range.End.Line {
					continue
				}
				ty, ok := snap.Info.ExprTypes[x.Value]
				if !ok || ty == nil || ty.Kind() == sema.KindUnknown || ty.Kind() == sema.KindVoid {
					continue
				}
				col0 := x.Span.Col - 1 + len(x.Name)
				if line0 >= 0 && line0 < len(snap.Lines) && col0 >= 0 && col0 <= len(snap.Lines[line0]) {
					hints = append(hints, InlayHint{
						Position: Position{Line: line0, Character: col0},
						Label:    ": " + ty.String(),
						Kind:     InlayHintKindType,
					})
				}
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walk(br.Body)
				}
				walk(x.Else)
			case *ast.WhileStmt:
				walk(x.Body)
			case *ast.ForStmt:
				walk(x.Body)
			case *ast.MatchStmt:
				for _, arm := range x.Arms {
					walk(arm.Body)
				}
			}
		}
	}
	for _, d := range snap.Program.Decls {
		if fn, ok := d.(*ast.FuncDecl); ok {
			if snap.Path != "" && fn.Span.File != "" && !sameFile(fn.Span.File, snap.Path) {
				continue
			}
			walk(fn.Body)
		}
	}
	return hints
}

// --- Folding Ranges ---

func (s *Server) handleFoldingRange(params FoldingRangeParams) []FoldingRange {
	snap := s.getDoc(params.TextDocument.URI)
	if snap == nil {
		return nil
	}
	lines := snap.Lines
	var ranges []FoldingRange

	// 1. Contiguous comment blocks.
	commentStart := -1
	for i, ln := range lines {
		trimmed := strings.TrimSpace(ln)
		if strings.HasPrefix(trimmed, "#") {
			if commentStart < 0 {
				commentStart = i
			}
		} else {
			if commentStart >= 0 && i-1 > commentStart {
				ranges = append(ranges, FoldingRange{StartLine: commentStart, EndLine: i - 1, Kind: "comment"})
			}
			commentStart = -1
		}
	}
	if commentStart >= 0 && len(lines)-1 > commentStart {
		ranges = append(ranges, FoldingRange{StartLine: commentStart, EndLine: len(lines) - 1, Kind: "comment"})
	}

	// 2. Indentation-based blocks (lines ending with `:`).
	for i, ln := range lines {
		trimmed := strings.TrimSpace(ln)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		// Strip trailing inline comment before checking for ':'.
		code := trimmed
		if hash := strings.IndexByte(code, '#'); hash >= 0 {
			code = strings.TrimSpace(code[:hash])
		}
		if !strings.HasSuffix(code, ":") {
			continue
		}
		baseIndent := leadingSpaces(ln)
		lastBodyLine := -1
		for j := i + 1; j < len(lines); j++ {
			t := strings.TrimSpace(lines[j])
			if t == "" {
				continue
			}
			if leadingSpaces(lines[j]) <= baseIndent {
				break
			}
			lastBodyLine = j
		}
		if lastBodyLine > i {
			ranges = append(ranges, FoldingRange{StartLine: i, EndLine: lastBodyLine, Kind: "region"})
		}
	}
	return ranges
}

func leadingSpaces(s string) int {
	n := 0
	for _, r := range s {
		if r == ' ' {
			n++
		} else if r == '\t' {
			n += 4
		} else {
			break
		}
	}
	return n
}

// --- Workspace Symbols ---

func (s *Server) handleWorkspaceSymbol(params WorkspaceSymbolParams) []SymbolInformation {
	q := strings.ToLower(strings.TrimSpace(params.Query))
	var out []SymbolInformation
	seenFiles := map[string]bool{}

	collectFromSnap := func(snap *docSnapshot) {
		if snap == nil {
			return
		}
		seenFiles[snap.Path] = true
		for _, sym := range snap.Outline {
			if q == "" || strings.Contains(strings.ToLower(sym.Name), q) {
				out = append(out, SymbolInformation{
					Name: sym.Name,
					Kind: sym.Kind,
					Location: Location{
						URI:   snap.URI,
						Range: spanToRange(sym.Span, snap.Lines),
					},
				})
			}
		}
	}

	s.mu.Lock()
	openSnaps := make([]*docSnapshot, 0, len(s.docs))
	for _, doc := range s.docs {
		openSnaps = append(openSnaps, doc)
	}
	rootURI := s.rootURI
	s.mu.Unlock()

	for _, snap := range openSnaps {
		collectFromSnap(snap)
	}

	if rootURI != "" {
		rootDir := URIToPath(rootURI)
		if info, err := os.Stat(rootDir); err == nil && info.IsDir() {
			count := 0
			_ = filepath.WalkDir(rootDir, func(path string, d fs.DirEntry, err error) error {
				if err != nil {
					return nil
				}
				if d.IsDir() {
					name := d.Name()
					if strings.HasPrefix(name, ".") || name == "node_modules" || name == "dist" || name == "build" {
						return filepath.SkipDir
					}
					return nil
				}
				if filepath.Ext(path) != ".anm" || seenFiles[path] || count >= 200 {
					return nil
				}
				count++
				collectFromSnap(s.getImportedDoc(path))
				return nil
			})
		}
	}

	return out
}
