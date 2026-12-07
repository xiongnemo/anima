package lint

import (
	"fmt"
	"sort"
	"strings"
	"unicode"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/parser"
)

// Severity classifies a lint finding.
type Severity string

const (
	SeverityWarning Severity = "warning"
	SeverityHint    Severity = "hint"
)

// Finding describes a single static lint finding with source location and optional fix hint.
type Finding struct {
	Code     string   `json:"code"`
	Rule     string   `json:"rule"`
	Severity Severity `json:"severity"`
	Span     ast.Span `json:"span"`
	Message  string   `json:"message"`
	Fix      string   `json:"fix,omitempty"`
}

// AnalyzeSource parses src and runs all Anima lint rules on the resulting AST.
func AnalyzeSource(filePath, src string) ([]Finding, error) {
	prog, err := parser.Parse(filePath, src)
	if err != nil {
		return nil, err
	}
	return Analyze(prog), nil
}

// Analyze runs all Anima static lint rules on a parsed program and returns findings
// sorted deterministically by file, line, column, and rule code.
func Analyze(prog *ast.Program) []Finding {
	if prog == nil {
		return nil
	}
	l := &linter{
		prog:           prog,
		referencedSyms: map[string]bool{},
		composedParts:  map[string]bool{},
	}
	l.run()
	sort.Slice(l.findings, func(i, j int) bool {
		a, b := l.findings[i], l.findings[j]
		if a.Span.File != b.Span.File {
			return a.Span.File < b.Span.File
		}
		if a.Span.Line != b.Span.Line {
			return a.Span.Line < b.Span.Line
		}
		if a.Span.Col != b.Span.Col {
			return a.Span.Col < b.Span.Col
		}
		return a.Code < b.Code
	})
	return l.findings
}

type linter struct {
	prog           *ast.Program
	findings       []Finding
	referencedSyms map[string]bool
	composedParts  map[string]bool
	hasMain        bool
}

func (l *linter) add(code, rule string, sev Severity, sp ast.Span, msg, fix string) {
	l.findings = append(l.findings, Finding{
		Code:     code,
		Rule:     rule,
		Severity: sev,
		Span:     sp,
		Message:  msg,
		Fix:      fix,
	})
}

func (l *linter) run() {
	var imports []*ast.ImportDecl
	var funcs []*ast.FuncDecl
	var machines []*ast.MachineDecl
	hasSystem := false

	// Pass 1: collect top-level declarations and cross-file/file-wide references.
	for _, d := range l.prog.Decls {
		switch decl := d.(type) {
		case *ast.ImportDecl:
			imports = append(imports, decl)
		case *ast.FuncDecl:
			funcs = append(funcs, decl)
			if decl.Name == "main" {
				l.hasMain = true
			}
			l.checkSnakeCase("function", decl.Name, decl.Span)
			l.collectFuncGlobalRefs(decl)
		case *ast.TypeDecl:
			l.checkPascalCase("type", decl.Name, decl.Span)
			l.collectTypeRefs(decl.Alias)
			for _, v := range decl.Variants {
				for _, f := range v.Fields {
					l.collectTypeRefs(f.Type)
				}
			}
		case *ast.EntityDecl:
			l.checkPascalCase("entity", decl.Name, decl.Span)
			for _, f := range decl.Fields {
				l.collectTypeRefs(f.Type)
			}
			for _, inv := range decl.Invariants {
				l.collectExprRefs(inv, l.referencedSyms)
			}
		case *ast.WorkflowDecl:
			l.checkPascalCase("workflow", decl.Name, decl.Span)
			for _, p := range decl.Params {
				l.collectTypeRefs(p.Type)
			}
			l.collectTypeRefs(decl.ReturnType)
			l.collectWorkflowRefs(decl)
		case *ast.MachineDecl:
			kw := decl.Kind
			if kw == "" {
				kw = "machine"
			}
			l.checkPascalCase(kw, decl.Name, decl.Span)
			machines = append(machines, decl)
			l.collectMachineRefs(decl)
		case *ast.PortDecl:
			l.checkPascalCase("port", decl.Name, decl.Span)
			for _, ex := range decl.Externs {
				for _, p := range ex.Params {
					l.collectTypeRefs(p.Type)
				}
				l.collectTypeRefs(ex.ReturnType)
			}
		case *ast.SystemDecl:
			hasSystem = true
			l.checkPascalCase("system", decl.Name, decl.Span)
			for _, inst := range decl.Instances {
				l.composedParts[inst.TypeName] = true
				l.referencedSyms[inst.TypeName] = true
			}
		case *ast.PropertyDecl:
			l.checkPascalCase("property", decl.Name, decl.Span)
		case *ast.ProgressDecl:
			l.checkPascalCase("progress", decl.Name, decl.Span)
		case *ast.ModelDecl:
			l.checkPascalCase("model", decl.Name, decl.Span)
		case *ast.ProtocolDecl:
			l.checkPascalCase("protocol", decl.Name, decl.Span)
		}
	}

	// W001: unused imports.
	for _, imp := range imports {
		if imp.Alias == "" || strings.HasPrefix(imp.Alias, "_") {
			continue
		}
		if !l.referencedSyms[imp.Alias] {
			l.add(
				"W001", "unused-import", SeverityWarning, imp.Span,
				fmt.Sprintf("imported module %q (alias %q) is never used", imp.Path, imp.Alias),
				fmt.Sprintf("remove unused import %q", imp.Alias),
			)
		}
	}

	// Per-function checks: W002, W003, W005, W006, W007, W008, W009.
	for _, fn := range funcs {
		l.lintFunc(fn)
	}

	// W004: unused helper functions (only in executable programs that define `main`).
	if l.hasMain {
		for _, fn := range funcs {
			if fn.Name == "main" || strings.HasPrefix(fn.Name, "test_") || strings.HasPrefix(fn.Name, "_") {
				continue
			}
			if !l.referencedSyms[fn.Name] {
				l.add(
					"W004", "unused-function", SeverityHint, fn.Span,
					fmt.Sprintf("function %q is never called in this file", fn.Name),
					fmt.Sprintf("remove %q or prefix with '_' if intentionally unused", fn.Name),
				)
			}
		}
	}

	// W010: machine/monitor declared without any system composing it.
	if l.hasMain || hasSystem {
		for _, m := range machines {
			if !l.composedParts[m.Name] {
				kw := m.Kind
				if kw == "" {
					kw = "machine"
				}
				l.add(
					"W010", "unverified-machine", SeverityHint, m.Span,
					fmt.Sprintf("%s %q is never composed in a `system` block", kw, m.Name),
					fmt.Sprintf("compose %s inside a `system` block to check deadlock/safety/liveness", m.Name),
				)
			}
		}
	}
}

func (l *linter) checkPascalCase(kind, name string, sp ast.Span) {
	if name == "" || strings.HasPrefix(name, "_") {
		return
	}
	r := rune(name[0])
	if !unicode.IsUpper(r) {
		l.add(
			"W011", "naming-convention", SeverityHint, sp,
			fmt.Sprintf("%s %q should use PascalCase (start with an uppercase letter)", kind, name),
			fmt.Sprintf("rename %q to %s", name, strings.ToUpper(name[:1])+name[1:]),
		)
	}
}

func (l *linter) checkSnakeCase(kind, name string, sp ast.Span) {
	if name == "" || strings.HasPrefix(name, "_") {
		return
	}
	for _, r := range name {
		if unicode.IsUpper(r) {
			l.add(
				"W011", "naming-convention", SeverityHint, sp,
				fmt.Sprintf("%s %q should use snake_case", kind, name),
				fmt.Sprintf("rename %q to %s", name, toSnakeCase(name)),
			)
			return
		}
	}
}

func toSnakeCase(s string) string {
	var b strings.Builder
	for i, r := range s {
		if unicode.IsUpper(r) {
			if i > 0 && s[i-1] != '_' {
				b.WriteByte('_')
			}
			b.WriteRune(unicode.ToLower(r))
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// --- Reference collection (for W001 & W004) ---

func (l *linter) collectTypeRefs(t ast.TypeExpr) {
	if t == nil {
		return
	}
	switch te := t.(type) {
	case *ast.SimpleType:
		l.referencedSyms[te.Name] = true
		if dot := strings.IndexByte(te.Name, '.'); dot > 0 {
			l.referencedSyms[te.Name[:dot]] = true
		}
	case *ast.GenericType:
		l.referencedSyms[te.Name] = true
		if dot := strings.IndexByte(te.Name, '.'); dot > 0 {
			l.referencedSyms[te.Name[:dot]] = true
		}
		for _, a := range te.Args {
			l.collectTypeRefs(a)
		}
	case *ast.FuncType:
		for _, p := range te.Params {
			l.collectTypeRefs(p)
		}
		l.collectTypeRefs(te.ReturnType)
	}
}

func (l *linter) collectFuncGlobalRefs(fn *ast.FuncDecl) {
	for _, p := range fn.Params {
		l.collectTypeRefs(p.Type)
	}
	l.collectTypeRefs(fn.ReturnType)
	for _, req := range fn.Requires {
		l.collectExprRefs(req, l.referencedSyms)
	}
	for _, ens := range fn.Ensures {
		l.collectExprRefs(ens, l.referencedSyms)
	}
	if fn.Decreases != nil {
		l.collectExprRefs(fn.Decreases, l.referencedSyms)
	}
	l.collectStmtsRefs(fn.Body, l.referencedSyms, nil)
}

func (l *linter) collectWorkflowRefs(wf *ast.WorkflowDecl) {
	for _, node := range wf.Nodes {
		switch n := node.(type) {
		case *ast.StartNode:
			l.collectStmtsRefs(n.Body, l.referencedSyms, nil)
		case *ast.StepNode:
			l.collectStmtsRefs(n.Body, l.referencedSyms, nil)
		case *ast.ChoiceNode:
			for _, br := range n.Branches {
				l.collectExprRefs(br.Guard, l.referencedSyms)
			}
		case *ast.ForkNode:
			for _, br := range n.Branches {
				for _, op := range br.Ops {
					if op.Stmt != nil {
						l.collectStmtsRefs([]ast.Stmt{op.Stmt}, l.referencedSyms, nil)
					}
					if op.Target != "" {
						l.referencedSyms[op.Target] = true
						if dot := strings.IndexByte(op.Target, '.'); dot > 0 {
							l.referencedSyms[op.Target[:dot]] = true
						}
					}
				}
			}
		}
	}
}

func (l *linter) collectMachineRefs(m *ast.MachineDecl) {
	for _, cv := range m.ControlVars {
		l.collectTypeRefs(cv.Type)
		l.collectExprRefs(cv.Init, l.referencedSyms)
	}
	for _, st := range m.States {
		for _, inv := range st.Invariants {
			l.collectExprRefs(inv, l.referencedSyms)
		}
		for _, tr := range st.Transitions {
			l.collectExprRefs(tr.Guard, l.referencedSyms)
			l.collectStmtsRefs(tr.Body, l.referencedSyms, nil)
		}
	}
}

// collectStmtsRefs records identifier reads into `reads` (and optionally also tracks
// qualified calls/references). When `reads` is l.referencedSyms, it also records
// nested type annotations on LetAssignStmt.
func (l *linter) collectStmtsRefs(stmts []ast.Stmt, reads map[string]bool, bound map[string]ast.Span) {
	for _, st := range stmts {
		switch s := st.(type) {
		case *ast.LetAssignStmt:
			if s.TypeAnno != nil {
				l.collectTypeRefs(s.TypeAnno)
			}
			l.collectExprRefs(s.Value, reads)
			if bound != nil && s.Name != "_" {
				if _, exists := bound[s.Name]; !exists {
					bound[s.Name] = s.Span
				}
			}
		case *ast.CompoundAssignStmt:
			l.collectExprRefs(s.Target, reads)
			l.collectExprRefs(s.Value, reads)
		case *ast.FieldAssignStmt:
			l.collectExprRefs(s.Object, reads)
			l.collectExprRefs(s.Value, reads)
		case *ast.IndexAssignStmt:
			l.collectExprRefs(s.List, reads)
			l.collectExprRefs(s.Index, reads)
			l.collectExprRefs(s.Value, reads)
		case *ast.IfStmt:
			for _, br := range s.Branches {
				l.collectExprRefs(br.Cond, reads)
				l.collectStmtsRefs(br.Body, reads, bound)
			}
			l.collectStmtsRefs(s.Else, reads, bound)
		case *ast.MatchStmt:
			l.collectExprRefs(s.Subject, reads)
			for _, arm := range s.Arms {
				l.collectPatternRefs(arm.Pattern, reads)
				l.collectExprRefs(arm.Guard, reads)
				l.collectStmtsRefs(arm.Body, reads, bound)
			}
		case *ast.ForStmt:
			l.collectExprRefs(s.Iterable, reads)
			l.collectStmtsRefs(s.Body, reads, bound)
		case *ast.WhileStmt:
			l.collectExprRefs(s.Cond, reads)
			for _, inv := range s.Invariants {
				l.collectExprRefs(inv, reads)
			}
			l.collectExprRefs(s.Decreases, reads)
			l.collectStmtsRefs(s.Body, reads, bound)
		case *ast.ReturnStmt:
			l.collectExprRefs(s.Value, reads)
		case *ast.ExprStmt:
			l.collectExprRefs(s.Expr, reads)
		case *ast.CallStmt:
			l.collectExprRefs(s.Call, reads)
		}
	}
}

func markRef(dst map[string]bool, name string) {
	if name == "" {
		return
	}
	dst[name] = true
	if dot := strings.IndexByte(name, '.'); dot > 0 {
		dst[name[:dot]] = true
	}
}

func (l *linter) collectPatternRefs(p ast.Pattern, reads map[string]bool) {
	if p == nil {
		return
	}
	if vp, ok := p.(*ast.VariantPat); ok {
		markRef(reads, vp.Name)
		for _, f := range vp.Fields {
			l.collectPatternRefs(f, reads)
		}
	}
}

func (l *linter) collectExprRefs(e ast.Expr, reads map[string]bool) {
	if e == nil {
		return
	}
	switch ex := e.(type) {
	case *ast.Ident:
		reads[ex.Name] = true
	case *ast.FStrExpr:
		for _, part := range ex.Parts {
			if part.IsExpr {
				l.collectExprRefs(part.Expr, reads)
			}
		}
	case *ast.OldExpr:
		l.collectExprRefs(ex.Inner, reads)
	case *ast.UnaryExpr:
		l.collectExprRefs(ex.Expr, reads)
	case *ast.BinaryExpr:
		l.collectExprRefs(ex.Left, reads)
		l.collectExprRefs(ex.Right, reads)
	case *ast.RangeExpr:
		l.collectExprRefs(ex.Lo, reads)
		l.collectExprRefs(ex.Hi, reads)
	case *ast.FieldExpr:
		l.collectExprRefs(ex.Object, reads)
	case *ast.IndexExpr:
		l.collectExprRefs(ex.List, reads)
		l.collectExprRefs(ex.Index, reads)
	case *ast.CallExpr:
		l.collectExprRefs(ex.Callee, reads)
		for _, ta := range ex.TypeArgs {
			l.collectTypeRefs(ta)
		}
		for _, a := range ex.Args {
			l.collectExprRefs(a.Value, reads)
		}
	case *ast.LambdaExpr:
		l.collectExprRefs(ex.Body, reads)
	case *ast.PipeExpr:
		l.collectExprRefs(ex.Left, reads)
		l.collectExprRefs(ex.Right, reads)
	case *ast.TryExpr:
		l.collectExprRefs(ex.Inner, reads)
	case *ast.ListLit:
		for _, el := range ex.Elems {
			l.collectExprRefs(el, reads)
		}
	case *ast.MapLit:
		for _, ent := range ex.Entries {
			l.collectExprRefs(ent.Key, reads)
			l.collectExprRefs(ent.Value, reads)
		}
	case *ast.MatchExpr:
		l.collectExprRefs(ex.Subject, reads)
		for _, arm := range ex.Arms {
			l.collectPatternRefs(arm.Pattern, reads)
			l.collectExprRefs(arm.Guard, reads)
			l.collectExprRefs(arm.Value, reads)
		}
	case *ast.RunWorkflowExpr:
		markRef(reads, ex.Name)
		for _, ta := range ex.TypeArgs {
			l.collectTypeRefs(ta)
		}
		for _, a := range ex.Args {
			l.collectExprRefs(a.Value, reads)
		}
	case *ast.WithExpr:
		l.collectExprRefs(ex.Base, reads)
		for _, f := range ex.Fields {
			l.collectExprRefs(f.Value, reads)
		}
	}
}

// --- Per-function lint rules (W002, W003, W005, W006, W007, W008, W009) ---

func (l *linter) lintFunc(fn *ast.FuncDecl) {
	reads := map[string]bool{}
	for _, req := range fn.Requires {
		l.collectExprRefs(req, reads)
		l.lintExpr(req)
	}
	for _, ens := range fn.Ensures {
		l.collectExprRefs(ens, reads)
		l.lintExpr(ens)
	}
	if fn.Decreases != nil {
		l.collectExprRefs(fn.Decreases, reads)
		l.lintExpr(fn.Decreases)
	}

	paramSet := map[string]bool{}
	for _, p := range fn.Params {
		paramSet[p.Name] = true
	}

	locals := map[string]ast.Span{}
	l.collectStmtsRefs(fn.Body, reads, locals)

	// W003: unused parameters.
	for _, p := range fn.Params {
		if p.Name == "" || strings.HasPrefix(p.Name, "_") {
			continue
		}
		if !reads[p.Name] {
			l.add(
				"W003", "unused-parameter", SeverityWarning, p.Span,
				fmt.Sprintf("parameter %q of %q is never used", p.Name, fn.Name),
				fmt.Sprintf("prefix with '_' (e.g. _%s) or remove it", p.Name),
			)
		}
	}

	// W002: unused local variables (excluding parameters which are checked by W003).
	for name, sp := range locals {
		if paramSet[name] || strings.HasPrefix(name, "_") {
			continue
		}
		if !reads[name] {
			l.add(
				"W002", "unused-variable", SeverityWarning, sp,
				fmt.Sprintf("local variable %q is assigned but never used", name),
				fmt.Sprintf("prefix with '_' (e.g. _%s) or remove the assignment", name),
			)
		}
	}

	// Statement-level rules: dead code (W005), shadowing (W006), redundant bool (W007),
	// redundant if-bool (W008), self-assign (W009).
	l.lintBlock(fn.Body, paramSet)
}

func (l *linter) lintBlock(stmts []ast.Stmt, outerNames map[string]bool) {
	terminated := false
	for _, st := range stmts {
		if terminated {
			l.add(
				"W005", "dead-code", SeverityWarning, st.GetSpan(),
				"unreachable statement after return",
				"remove unreachable code",
			)
			break
		}
		switch s := st.(type) {
		case *ast.LetAssignStmt:
			l.lintExpr(s.Value)
			if id, ok := s.Value.(*ast.Ident); ok && id.Name == s.Name {
				l.add(
					"W009", "self-assign", SeverityWarning, s.Span,
					fmt.Sprintf("redundant self-assignment `%s = %s`", s.Name, s.Name),
					"remove the redundant assignment",
				)
			}
		case *ast.CompoundAssignStmt:
			l.lintExpr(s.Value)
		case *ast.FieldAssignStmt:
			l.lintExpr(s.Value)
		case *ast.IndexAssignStmt:
			l.lintExpr(s.List)
			l.lintExpr(s.Index)
			l.lintExpr(s.Value)
		case *ast.IfStmt:
			l.checkRedundantIfBool(s)
			for _, br := range s.Branches {
				l.lintExpr(br.Cond)
				l.lintBlock(br.Body, outerNames)
			}
			l.lintBlock(s.Else, outerNames)
		case *ast.MatchStmt:
			l.lintExpr(s.Subject)
			for _, arm := range s.Arms {
				l.checkPatternShadowing(arm.Pattern, outerNames)
				l.lintExpr(arm.Guard)
				l.lintBlock(arm.Body, outerNames)
			}
		case *ast.ForStmt:
			l.lintExpr(s.Iterable)
			if s.Var != "" && !strings.HasPrefix(s.Var, "_") && outerNames[s.Var] {
				l.add(
					"W006", "shadowed-variable", SeverityHint, s.Span,
					fmt.Sprintf("loop variable %q shadows an outer parameter", s.Var),
					fmt.Sprintf("rename loop variable %q to avoid shadowing", s.Var),
				)
			}
			l.lintBlock(s.Body, outerNames)
		case *ast.WhileStmt:
			l.lintExpr(s.Cond)
			for _, inv := range s.Invariants {
				l.lintExpr(inv)
			}
			l.lintExpr(s.Decreases)
			l.lintBlock(s.Body, outerNames)
		case *ast.ReturnStmt:
			l.lintExpr(s.Value)
			terminated = true
		case *ast.ExprStmt:
			l.lintExpr(s.Expr)
		case *ast.CallStmt:
			l.lintExpr(s.Call)
		}
	}
}

func (l *linter) checkPatternShadowing(p ast.Pattern, outerNames map[string]bool) {
	switch pat := p.(type) {
	case *ast.VarPat:
		if pat.Name != "" && !strings.HasPrefix(pat.Name, "_") && outerNames[pat.Name] {
			l.add(
				"W006", "shadowed-variable", SeverityHint, pat.Span,
				fmt.Sprintf("pattern binding %q shadows an outer parameter", pat.Name),
				fmt.Sprintf("rename pattern variable %q", pat.Name),
			)
		}
	case *ast.VariantPat:
		for _, f := range pat.Fields {
			l.checkPatternShadowing(f, outerNames)
		}
	}
}

func (l *linter) checkRedundantIfBool(s *ast.IfStmt) {
	if len(s.Branches) != 1 || len(s.Else) != 1 || len(s.Branches[0].Body) != 1 {
		return
	}
	r1, ok1 := s.Branches[0].Body[0].(*ast.ReturnStmt)
	r2, ok2 := s.Else[0].(*ast.ReturnStmt)
	if !ok1 || !ok2 {
		return
	}
	b1, ok1 := r1.Value.(*ast.BoolLit)
	b2, ok2 := r2.Value.(*ast.BoolLit)
	if !ok1 || !ok2 || b1.Value == b2.Value {
		return
	}
	fix := "simplify to `return <cond>`"
	if !b1.Value {
		fix = "simplify to `return not (<cond>)`"
	}
	l.add(
		"W008", "redundant-if-bool", SeverityHint, s.Span,
		"if/else only returns boolean literals; return the condition directly",
		fix,
	)
}

func (l *linter) lintExpr(e ast.Expr) {
	if e == nil {
		return
	}
	switch ex := e.(type) {
	case *ast.BinaryExpr:
		if ex.Op == "==" || ex.Op == "!=" {
			if bl, ok := ex.Right.(*ast.BoolLit); ok {
				l.add(
					"W007", "redundant-bool", SeverityWarning, ex.Span,
					fmt.Sprintf("redundant boolean comparison `%s %v`", ex.Op, boolWord(bl.Value)),
					redundantBoolFix(ex.Op, bl.Value),
				)
			} else if bl, ok := ex.Left.(*ast.BoolLit); ok {
				l.add(
					"W007", "redundant-bool", SeverityWarning, ex.Span,
					fmt.Sprintf("redundant boolean comparison `%v %s`", boolWord(bl.Value), ex.Op),
					redundantBoolFix(ex.Op, bl.Value),
				)
			}
		}
		l.lintExpr(ex.Left)
		l.lintExpr(ex.Right)
	case *ast.UnaryExpr:
		l.lintExpr(ex.Expr)
	case *ast.OldExpr:
		l.lintExpr(ex.Inner)
	case *ast.FStrExpr:
		for _, p := range ex.Parts {
			if p.IsExpr {
				l.lintExpr(p.Expr)
			}
		}
	case *ast.FieldExpr:
		l.lintExpr(ex.Object)
	case *ast.IndexExpr:
		l.lintExpr(ex.List)
		l.lintExpr(ex.Index)
	case *ast.CallExpr:
		l.lintExpr(ex.Callee)
		for _, a := range ex.Args {
			l.lintExpr(a.Value)
		}
	case *ast.LambdaExpr:
		l.lintExpr(ex.Body)
	case *ast.PipeExpr:
		l.lintExpr(ex.Left)
		l.lintExpr(ex.Right)
	case *ast.TryExpr:
		l.lintExpr(ex.Inner)
	case *ast.ListLit:
		for _, el := range ex.Elems {
			l.lintExpr(el)
		}
	case *ast.MapLit:
		for _, ent := range ex.Entries {
			l.lintExpr(ent.Key)
			l.lintExpr(ent.Value)
		}
	case *ast.MatchExpr:
		l.lintExpr(ex.Subject)
		for _, arm := range ex.Arms {
			l.lintExpr(arm.Guard)
			l.lintExpr(arm.Value)
		}
	case *ast.RunWorkflowExpr:
		for _, a := range ex.Args {
			l.lintExpr(a.Value)
		}
	case *ast.WithExpr:
		l.lintExpr(ex.Base)
		for _, f := range ex.Fields {
			l.lintExpr(f.Value)
		}
	}
}

func boolWord(b bool) string {
	if b {
		return "True"
	}
	return "False"
}

func redundantBoolFix(op string, val bool) string {
	if (op == "==" && val) || (op == "!=" && !val) {
		return "use the boolean expression directly"
	}
	return "use `not <expr>` instead"
}
