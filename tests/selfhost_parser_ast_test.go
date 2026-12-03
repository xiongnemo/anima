package tests

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/parser"
)

func formatGoExpr(e ast.Expr) string {
	if e == nil {
		return "_"
	}
	switch x := e.(type) {
	case *ast.IntLit:
		return fmt.Sprintf("I(%d)", x.Value)
	case *ast.BoolLit:
		if x.Value {
			return "B(T)"
		}
		return "B(F)"
	case *ast.StrLit:
		return "S"
	case *ast.FStrExpr:
		return fmt.Sprintf("FS(%d)", len(x.Parts))
	case *ast.NoneLit:
		return "N"
	case *ast.Ident:
		return fmt.Sprintf("ID(%s)", x.Name)
	case *ast.OldExpr:
		return fmt.Sprintf("OLD(%s)", formatGoExpr(x.Inner))
	case *ast.UnaryExpr:
		return fmt.Sprintf("U(%s,%s)", x.Op, formatGoExpr(x.Expr))
	case *ast.BinaryExpr:
		return fmt.Sprintf("BIN(%s,%s,%s)", x.Op, formatGoExpr(x.Left), formatGoExpr(x.Right))
	case *ast.RangeExpr:
		return fmt.Sprintf("RNG(%s,%s)", formatGoExpr(x.Lo), formatGoExpr(x.Hi))
	case *ast.FieldExpr:
		return fmt.Sprintf("FLD(%s.%s)", formatGoExpr(x.Object), x.Field)
	case *ast.IndexExpr:
		return fmt.Sprintf("IDX(%s,%s)", formatGoExpr(x.List), formatGoExpr(x.Index))
	case *ast.CallExpr:
		return fmt.Sprintf("CALL(%s,ta=%d,a=%d)", formatGoExpr(x.Callee), len(x.TypeArgs), len(x.Args))
	case *ast.LambdaExpr:
		return fmt.Sprintf("LAM(%d,%s)", len(x.Params), formatGoExpr(x.Body))
	case *ast.PipeExpr:
		return fmt.Sprintf("PIPE(%s,%s)", formatGoExpr(x.Left), formatGoExpr(x.Right))
	case *ast.TryExpr:
		return fmt.Sprintf("TRY(%s)", formatGoExpr(x.Inner))
	case *ast.ListLit:
		return fmt.Sprintf("LIST(%d)", len(x.Elems))
	case *ast.MapLit:
		return fmt.Sprintf("MAP(%d)", len(x.Entries))
	case *ast.MatchExpr:
		return fmt.Sprintf("MEXPR(%s,arms=%d)", formatGoExpr(x.Subject), len(x.Arms))
	case *ast.RunWorkflowExpr:
		return fmt.Sprintf("RUN(%s,a=%d)", x.Name, len(x.Args))
	case *ast.WithExpr:
		return fmt.Sprintf("WITH(%s,f=%d)", formatGoExpr(x.Base), len(x.Fields))
	default:
		return fmt.Sprintf("?(%T)", e)
	}
}

func formatGoStmt(s ast.Stmt) string {
	switch x := s.(type) {
	case *ast.LetAssignStmt:
		return fmt.Sprintf("LET(%s=%s)", x.Name, formatGoExpr(x.Value))
	case *ast.FieldAssignStmt:
		return fmt.Sprintf("FSET(%s.%s=%s)", formatGoExpr(x.Object), x.Field, formatGoExpr(x.Value))
	case *ast.IndexAssignStmt:
		return fmt.Sprintf("ISET(%s[%s]=%s)", formatGoExpr(x.List), formatGoExpr(x.Index), formatGoExpr(x.Value))
	case *ast.CompoundAssignStmt:
		return fmt.Sprintf("CSET(%s%s%s)", formatGoExpr(x.Target), x.Op, formatGoExpr(x.Value))
	case *ast.IfStmt:
		return fmt.Sprintf("IF(br=%d,else=%d)", len(x.Branches), len(x.Else))
	case *ast.MatchStmt:
		return fmt.Sprintf("MATCH(%s,arms=%d)", formatGoExpr(x.Subject), len(x.Arms))
	case *ast.ForStmt:
		return fmt.Sprintf("FOR(%s in %s,b=%d)", x.Var, formatGoExpr(x.Iterable), len(x.Body))
	case *ast.WhileStmt:
		return fmt.Sprintf("WHILE(%s,inv=%d,b=%d)", formatGoExpr(x.Cond), len(x.Invariants), len(x.Body))
	case *ast.ReturnStmt:
		return fmt.Sprintf("RET(%s)", formatGoExpr(x.Value))
	case *ast.ExprStmt:
		return fmt.Sprintf("EXPR(%s)", formatGoExpr(x.Expr))
	case *ast.CallStmt:
		return fmt.Sprintf("EXPR(%s)", formatGoExpr(x.Call))
	default:
		return fmt.Sprintf("?S(%T)", s)
	}
}

func formatGoASTFull(prog *ast.Program) []string {
	var out []string
	for _, d := range prog.Decls {
		switch decl := d.(type) {
		case *ast.ImportDecl:
			out = append(out, fmt.Sprintf("IMPORT %s as %s", decl.Path, decl.Alias))
		case *ast.TypeDecl:
			out = append(out, fmt.Sprintf("TYPE %s", decl.Name))
		case *ast.EntityDecl:
			out = append(out, fmt.Sprintf("ENTITY %s fields=%d rels=%d invs=%d",
				decl.Name, len(decl.Fields), len(decl.Relations), len(decl.Invariants)))
		case *ast.FuncDecl:
			out = append(out, fmt.Sprintf("DEF %s params=%d req=%d ens=%d stmts=%d",
				decl.Name, len(decl.Params), len(decl.Requires), len(decl.Ensures), len(decl.Body)))
			for _, st := range decl.Body {
				out = append(out, "  "+formatGoStmt(st))
			}
		case *ast.WorkflowDecl:
			out = append(out, fmt.Sprintf("WORKFLOW %s params=%d", decl.Name, len(decl.Params)))
		case *ast.MachineDecl:
			kind := "machine"
			if decl.Kind == "monitor" {
				kind = "monitor"
			}
			out = append(out, fmt.Sprintf("%s %s", kind, decl.Name))
		case *ast.PortDecl:
			out = append(out, fmt.Sprintf("port %s", decl.Name))
		case *ast.SystemDecl:
			out = append(out, fmt.Sprintf("system %s", decl.Name))
		case *ast.PropertyDecl:
			out = append(out, fmt.Sprintf("property %s", decl.Name))
		case *ast.ProgressDecl:
			out = append(out, fmt.Sprintf("progress %s", decl.Name))
		case *ast.ModelDecl:
			out = append(out, fmt.Sprintf("model %s", decl.Name))
		case *ast.ProtocolDecl:
			out = append(out, fmt.Sprintf("protocol %s", decl.Name))
		}
	}
	return out
}

func TestSelfhostFullASTParserVerificationAndParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	parserSrc := "../selfhost/parser_ast.anm"

	// 1. Formal verification gate across 3-module import (parser_ast.anm + ast.anm + lexer.anm).
	chkOut, err := exec.Command(animaBin, "check", parserSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima check failed on %s: %v\n%s", parserSrc, err, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "FORMAL VERIFICATION KERNELS PASSED") {
		t.Fatalf("missing pass banner on %s:\n%s", parserSrc, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "0 failed, 0 unknown") {
		t.Fatalf("expected 0 failed, 0 unknown on %s:\n%s", parserSrc, string(chkOut))
	}

	// 2. Build native binary of 3-module selfhost/parser_ast.anm.
	nativeBin := filepath.Join(tmp, "selfhost_parser_ast")
	if runtime.GOOS == "windows" {
		nativeBin += ".exe"
	}
	bldOut, err := exec.Command(animaBin, "build", "-o", nativeBin, parserSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima build failed on %s: %v\n%s", parserSrc, err, string(bldOut))
	}

	// 3. Built-in self-test must pass on native binary.
	natSelf, err := exec.Command(nativeBin).CombinedOutput()
	if err != nil {
		t.Fatalf("Native self_test failed: %v\n%s", err, string(natSelf))
	}
	if !strings.Contains(string(natSelf), "selfhost_parser_ast self_test PASS") {
		t.Fatalf("unexpected self_test output:\n%s", string(natSelf))
	}

	// 4. Full structural AST differential parity vs internal/parser.Parse across all 16 examples + all 5 selfhost files.
	files, err := filepath.Glob("../examples/*.anm")
	if err != nil || len(files) != 16 {
		t.Fatalf("expected 16 examples, got %v (err=%v)", files, err)
	}
	files = append(files,
		"../selfhost/ast.anm",
		"../selfhost/lexer.anm",
		"../selfhost/sat.anm",
		"../selfhost/parser.anm",
		"../selfhost/parser_ast.anm",
	)
	sort.Strings(files)

	natArgs := append([]string{"dump-many"}, files...)
	natOut, err := exec.Command(nativeBin, natArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("Native selfhost full AST parser failed: %v\n%s", err, string(natOut))
	}
	natByFile := parseParserBatchOutput(t, string(natOut))

	// Also verify VM parity on escrow_service.anm and selfhost/ast.anm.
	vmFiles := []string{"../examples/escrow_service.anm", "../selfhost/ast.anm"}
	vmArgs := append([]string{"run", parserSrc, "--", "dump-many"}, vmFiles...)
	vmOut, err := exec.Command(animaBin, vmArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("VM selfhost full AST parser failed: %v\n%s", err, string(vmOut))
	}
	vmByFile := parseParserBatchOutput(t, string(vmOut))

	for _, f := range files {
		raw, err := os.ReadFile(f)
		if err != nil {
			t.Fatalf("read %s: %v", f, err)
		}
		goProg, err := parser.Parse(f, string(raw))
		if err != nil {
			t.Fatalf("Go parser.Parse failed on %s: %v", f, err)
		}
		want := formatGoASTFull(goProg)
		gotNat, ok := natByFile[f]
		if !ok {
			t.Fatalf("Native output missing file %s", f)
		}
		if strings.Join(want, "\n") != strings.Join(gotNat, "\n") {
			// Find first differing line for actionable diff.
			maxL := len(want)
			if len(gotNat) < maxL {
				maxL = len(gotNat)
			}
			diffLine := -1
			for i := 0; i < maxL; i++ {
				if want[i] != gotNat[i] {
					diffLine = i
					break
				}
			}
			if diffLine >= 0 {
				t.Fatalf("Native AST mismatch on %s at line %d (want %d lines, got %d lines):\n  want: %s\n  got:  %s",
					f, diffLine+1, len(want), len(gotNat), want[diffLine], gotNat[diffLine])
			}
			t.Fatalf("Native AST length mismatch on %s: want %d lines, got %d lines", f, len(want), len(gotNat))
		}
		if gotVM, hasVM := vmByFile[f]; hasVM {
			if strings.Join(want, "\n") != strings.Join(gotVM, "\n") {
				t.Fatalf("VM AST mismatch on %s:\n--- Go ---\n%s\n--- VM ---\n%s",
					f, strings.Join(want, "\n"), strings.Join(gotVM, "\n"))
			}
		}
	}

	// 5. Malformed syntax must be rejected cleanly.
	badInputs := []struct {
		name string
		src  string
	}{
		{"bad_top_level", "123 + 456\n"},
		{"def_missing_colon", "def foo(x: int)\n    return x\n"},
		{"bad_expr_op", "def foo() -> int:\n    return 1 + * 2\n"},
		{"unclosed_paren", "def foo() -> int:\n    return (1 + 2\n"},
		{"bad_if_cond", "def foo() -> int:\n    if :\n        return 1\n"},
	}
	for _, tc := range badInputs {
		p := filepath.Join(tmp, tc.name+".anm")
		if err := os.WriteFile(p, []byte(tc.src), 0o644); err != nil {
			t.Fatalf("write %s: %v", tc.name, err)
		}
		out, err := exec.Command(nativeBin, "dump", p).CombinedOutput()
		if err == nil {
			t.Fatalf("expected native parser to reject %s, but succeeded:\n%s", tc.name, string(out))
		}
	}
}
