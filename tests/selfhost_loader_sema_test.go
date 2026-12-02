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
	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/sema"
)

func goLoaderSummary(t *testing.T, path string) string {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("go loader.Load(%s) failed: %v", path, err)
	}
	var lines []string
	for _, d := range prog.Decls {
		switch x := d.(type) {
		case *ast.ImportDecl:
			lines = append(lines, fmt.Sprintf("IMPORT %s as %s", x.Path, x.Alias))
		case *ast.TypeDecl:
			lines = append(lines, fmt.Sprintf("TYPE %s", x.Name))
		case *ast.EntityDecl:
			lines = append(lines, fmt.Sprintf("ENTITY %s fields=%d rels=%d invs=%d", x.Name, len(x.Fields), len(x.Relations), len(x.Invariants)))
		case *ast.FuncDecl:
			lines = append(lines, fmt.Sprintf("DEF %s params=%d req=%d ens=%d stmts=%d", x.Name, len(x.Params), len(x.Requires), len(x.Ensures), len(x.Body)))
		case *ast.WorkflowDecl:
			lines = append(lines, fmt.Sprintf("WORKFLOW %s params=%d", x.Name, len(x.Params)))
		case *ast.MachineDecl:
			if x.Kind == "monitor" {
				lines = append(lines, fmt.Sprintf("MONITOR %s", x.Name))
			} else {
				lines = append(lines, fmt.Sprintf("MACHINE %s", x.Name))
			}
		case *ast.PortDecl:
			lines = append(lines, fmt.Sprintf("PORT %s", x.Name))
		case *ast.SystemDecl:
			lines = append(lines, fmt.Sprintf("SYSTEM %s", x.Name))
		case *ast.PropertyDecl:
			lines = append(lines, fmt.Sprintf("PROPERTY %s", x.Name))
		case *ast.ModelDecl:
			lines = append(lines, fmt.Sprintf("MODEL %s", x.Name))
		case *ast.ProtocolDecl:
			lines = append(lines, fmt.Sprintf("PROTOCOL %s", x.Name))
		}
	}
	return strings.Join(lines, "\n")
}

func runAnimaCheck(t *testing.T, animaBin, relPath string) {
	t.Helper()
	src := filepath.Join("..", relPath)
	out, err := exec.Command(animaBin, "check", src).CombinedOutput()
	if err != nil {
		t.Fatalf("anima check failed on %s: %v\n%s", relPath, err, string(out))
	}
	s := string(out)
	if !strings.Contains(s, "0 failed, 0 unknown") || !strings.Contains(s, "ALL 3 FORMAL VERIFICATION KERNELS PASSED") {
		t.Fatalf("unexpected anima check output for %s:\n%s", relPath, s)
	}
}

func buildSelfhostNative(t *testing.T, animaBin, tmpDir, name, relPath string) string {
	t.Helper()
	bin := filepath.Join(tmpDir, name)
	if runtime.GOOS == "windows" {
		bin += ".exe"
	}
	src := filepath.Join("..", relPath)
	out, err := exec.Command(animaBin, "build", "-o", bin, src).CombinedOutput()
	if err != nil {
		t.Fatalf("anima build failed on %s: %v\n%s", relPath, err, string(out))
	}
	return bin
}

func TestSelfhostLoaderAndSemaVerificationAndParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := filepath.Join(tmp, "anima")
	if runtime.GOOS == "windows" {
		animaBin += ".exe"
	}
	cmd := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, string(out))
	}

	// 1. Formally verify the full 6-module closure (sema_cli + loader + sema + parser_ast + lexer + ast) with 0 failed, 0 unknown.
	runAnimaCheck(t, animaBin, "selfhost/sema_cli.anm")

	// 2. Compile combined selfhost/sema_cli.anm natively.
	cliBin := buildSelfhostNative(t, animaBin, tmp, "selfhost_sema_cli", "selfhost/sema_cli.anm")

	// 3. Run built-in self_test for both loader and sema on the native binary.
	if out, err := exec.Command(cliBin, "--self-test").CombinedOutput(); err != nil ||
		!strings.Contains(string(out), "selfhost_loader self_test PASS") ||
		!strings.Contains(string(out), "selfhost_sema self_test PASS") {
		t.Fatalf("selfhost_sema_cli --self-test failed: %v\n%s", err, string(out))
	}

	// 5. Loader differential parity against Go internal/loader on all multi-file selfhost modules.
	multiFiles := []string{
		"selfhost/parser.anm",
		"selfhost/parser_ast.anm",
		"selfhost/loader.anm",
		"selfhost/sema.anm",
		"selfhost/sema_cli.anm",
	}
	for _, rel := range multiFiles {
		abs, err := filepath.Abs(filepath.Join("..", rel))
		if err != nil {
			t.Fatalf("Abs(%s): %v", rel, err)
		}
		goSum := goLoaderSummary(t, abs)
		out, err := exec.Command(cliBin, "--load", abs).CombinedOutput()
		if err != nil {
			t.Fatalf("selfhost_sema_cli --load %s failed: %v\n%s", rel, err, string(out))
		}
		selfSum := strings.ReplaceAll(strings.TrimSpace(string(out)), "\r\n", "\n")
		if selfSum != goSum {
			t.Fatalf("loader summary mismatch on %s:\n--- GO ---\n%s\n--- SELFHOST ---\n%s", rel, goSum, selfSum)
		}
	}

	// 6. Loader negative parity: circular import detection.
	cycA := filepath.Join(tmp, "cyc_a.anm")
	cycB := filepath.Join(tmp, "cyc_b.anm")
	_ = os.WriteFile(cycA, []byte("import \"./cyc_b.anm\" as b\ndef a() -> int:\n    return 1\n"), 0644)
	_ = os.WriteFile(cycB, []byte("import \"./cyc_a.anm\" as a\ndef b() -> int:\n    return 2\n"), 0644)
	if _, err := loader.Load(cycA); err == nil {
		t.Fatalf("expected Go loader to reject circular import")
	}
	if out, err := exec.Command(cliBin, "--load", cycA).CombinedOutput(); err == nil {
		t.Fatalf("expected selfhost loader to reject circular import, got:\n%s", string(out))
	}

	// 7. Sema positive parity across ALL examples/*.anm and selfhost/*.anm.
	var allFiles []string
	for _, pattern := range []string{"../examples/*.anm", "../selfhost/*.anm"} {
		matches, err := filepath.Glob(pattern)
		if err != nil {
			t.Fatalf("Glob(%s): %v", pattern, err)
		}
		allFiles = append(allFiles, matches...)
	}
	sort.Strings(allFiles)
	if len(allFiles) < 23 {
		t.Fatalf("expected at least 23 .anm files, got %d", len(allFiles))
	}
	for _, f := range allFiles {
		abs, _ := filepath.Abs(f)
		prog, err := loader.Load(abs)
		if err != nil {
			t.Fatalf("Go loader failed on %s: %v", f, err)
		}
		if _, err := sema.Check(prog); err != nil {
			t.Fatalf("Go sema failed on %s: %v", f, err)
		}
		out, err := exec.Command(cliBin, "--check", abs).CombinedOutput()
		if err != nil {
			t.Fatalf("selfhost sema failed on %s: %v\n%s", f, err, string(out))
		}
		if !strings.HasPrefix(strings.TrimSpace(string(out)), "OK ") {
			t.Fatalf("unexpected selfhost sema output on %s: %s", f, string(out))
		}
	}

	// 8. Sema negative parity: both Go sema and selfhost sema must reject invalid programs.
	negCases := []struct {
		name string
		src  string
	}{
		{"undefined_ident", "def f() -> int:\n    return ghost\n"},
		{"undefined_func", "def f() -> int:\n    return nope(1)\n"},
		{"wrong_arity", "def g(x: int) -> int:\n    return x\ndef f() -> int:\n    return g(1, 2)\n"},
		{"missing_mut", "entity Box:\n    v: int\ndef bump(mut b: Box) -> int:\n    return b.v\ndef f() -> int:\n    b = Box(v=1)\n    return bump(b)\n"},
		{"extra_mut", "entity Box:\n    v: int\ndef peek(b: Box) -> int:\n    return b.v\ndef f() -> int:\n    b = Box(v=1)\n    return peek(mut b)\n"},
		{"arg_type_mismatch", "def g(x: int) -> int:\n    return x\ndef f() -> int:\n    return g(\"hi\")\n"},
		{"return_type_mismatch", "def f() -> int:\n    return \"bad\"\n"},
		{"if_cond_not_bool", "def f() -> int:\n    if 42:\n        return 1\n    return 0\n"},
		{"unknown_field", "entity Pt:\n    x: int\ndef f() -> int:\n    p = Pt(x=1)\n    return p.y\n"},
		{"duplicate_func", "def f() -> int:\n    return 1\ndef f() -> int:\n    return 2\n"},
	}
	for _, tc := range negCases {
		negPath := filepath.Join(tmp, "neg_"+tc.name+".anm")
		if err := os.WriteFile(negPath, []byte(tc.src), 0644); err != nil {
			t.Fatalf("write %s: %v", negPath, err)
		}
		prog, err := loader.Load(negPath)
		if err != nil {
			t.Fatalf("Go loader unexpectedly failed on neg case %s: %v", tc.name, err)
		}
		if _, err := sema.Check(prog); err == nil {
			t.Fatalf("expected Go sema to reject %s", tc.name)
		}
		out, err := exec.Command(cliBin, "--check", negPath).CombinedOutput()
		if err == nil {
			t.Fatalf("expected selfhost sema to reject %s, got:\n%s", tc.name, string(out))
		}
	}
}
