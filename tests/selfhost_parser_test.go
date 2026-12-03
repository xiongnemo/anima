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

func formatGoASTSummary(prog *ast.Program) []string {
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
		case *ast.WorkflowDecl:
			out = append(out, fmt.Sprintf("WORKFLOW %s params=%d", decl.Name, len(decl.Params)))
		case *ast.MachineDecl:
			tag := "MACHINE"
			if decl.Kind == "monitor" {
				tag = "MONITOR"
			}
			out = append(out, fmt.Sprintf("%s %s", tag, decl.Name))
		case *ast.PortDecl:
			out = append(out, fmt.Sprintf("PORT %s", decl.Name))
		case *ast.SystemDecl:
			out = append(out, fmt.Sprintf("SYSTEM %s", decl.Name))
		case *ast.PropertyDecl:
			out = append(out, fmt.Sprintf("PROPERTY %s", decl.Name))
		case *ast.ProgressDecl:
			out = append(out, fmt.Sprintf("PROGRESS %s", decl.Name))
		case *ast.ModelDecl:
			out = append(out, fmt.Sprintf("MODEL %s", decl.Name))
		case *ast.ProtocolDecl:
			out = append(out, fmt.Sprintf("PROTOCOL %s", decl.Name))
		}
	}
	return out
}

func parseParserBatchOutput(t *testing.T, out string) map[string][]string {
	t.Helper()
	res := make(map[string][]string)
	lines := strings.Split(strings.ReplaceAll(out, "\r\n", "\n"), "\n")
	var curFile string
	for _, line := range lines {
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "===FILE:") && strings.HasSuffix(line, "===") {
			curFile = strings.TrimSuffix(strings.TrimPrefix(line, "===FILE:"), "===")
			res[curFile] = nil
			continue
		}
		if curFile == "" {
			t.Fatalf("unexpected output before file header: %q", line)
		}
		res[curFile] = append(res[curFile], line)
	}
	return res
}

func TestSelfhostParserVerificationAndDifferentialParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	parserSrc := "../selfhost/parser.anm"

	// 1. Formal verification gate across multi-file import (parser.anm + imported lexer.anm).
	chkOut, err := exec.Command(animaBin, "check", "--explain", parserSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima check failed on %s: %v\n%s", parserSrc, err, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "FORMAL VERIFICATION KERNELS PASSED") {
		t.Fatalf("missing pass banner on %s:\n%s", parserSrc, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "0 failed, 0 unknown") {
		t.Fatalf("expected 0 failed, 0 unknown on %s:\n%s", parserSrc, string(chkOut))
	}

	// 2. Build native binary of multi-file selfhost/parser.anm.
	nativeBin := filepath.Join(tmp, "selfhost_parser")
	if runtime.GOOS == "windows" {
		nativeBin += ".exe"
	}
	bldOut, err := exec.Command(animaBin, "build", "-o", nativeBin, parserSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima build failed on %s: %v\n%s", parserSrc, err, string(bldOut))
	}

	// 3. Built-in self-test must pass identically on VM and Native backends.
	vmSelf, err := exec.Command(animaBin, "run", parserSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("VM self_test failed: %v\n%s", err, string(vmSelf))
	}
	natSelf, err := exec.Command(nativeBin).CombinedOutput()
	if err != nil {
		t.Fatalf("Native self_test failed: %v\n%s", err, string(natSelf))
	}
	if string(vmSelf) != string(natSelf) || !strings.Contains(string(natSelf), "selfhost_parser self_test PASS") {
		t.Fatalf("self_test mismatch:\nVM:\n%s\nNative:\n%s", string(vmSelf), string(natSelf))
	}

	// 4. Differential AST parity vs internal/parser.Parse across all 12 examples + selfhost/{lexer,sat,parser}.anm.
	files, err := filepath.Glob("../examples/*.anm")
	if err != nil || len(files) != 16 {
		t.Fatalf("expected 16 examples, got %v (err=%v)", files, err)
	}
	files = append(files, "../selfhost/lexer.anm", "../selfhost/sat.anm", "../selfhost/parser.anm")
	sort.Strings(files)

	natArgs := append([]string{"parse-many"}, files...)
	natOut, err := exec.Command(nativeBin, natArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("Native selfhost parser failed: %v\n%s", err, string(natOut))
	}
	natByFile := parseParserBatchOutput(t, string(natOut))

	// Run VM on selfhost/parser.anm itself + a flagship example to prove VM parity
	// while keeping CI runtime fast (native covers all 15 files).
	vmFiles := []string{"../selfhost/parser.anm", "../examples/escrow_service.anm"}
	vmArgs := append([]string{"run", parserSrc, "--", "parse-many"}, vmFiles...)
	vmOut, err := exec.Command(animaBin, vmArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("VM selfhost parser failed: %v\n%s", err, string(vmOut))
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
		want := formatGoASTSummary(goProg)
		gotNat, ok := natByFile[f]
		if !ok {
			t.Fatalf("Native output missing file %s", f)
		}
		if strings.Join(want, "\n") != strings.Join(gotNat, "\n") {
			t.Fatalf("Native AST summary mismatch on %s:\n--- Go parser ---\n%s\n--- Selfhost parser ---\n%s",
				f, strings.Join(want, "\n"), strings.Join(gotNat, "\n"))
		}
		if gotVM, hasVM := vmByFile[f]; hasVM {
			if strings.Join(want, "\n") != strings.Join(gotVM, "\n") {
				t.Fatalf("VM AST summary mismatch on %s:\n--- Go parser ---\n%s\n--- Selfhost parser ---\n%s",
					f, strings.Join(want, "\n"), strings.Join(gotVM, "\n"))
			}
		}
	}

	// 4b. Synthetic regression file covering unaliased quoted import and multiline sum type.
	synthPath := filepath.Join(tmp, "synth_edge.anm")
	synthSrc := "import \"./sub/util.anm\"\ntype Color =\n    | Red\n    | Green(shade: int[0..255])\n    | Blue\ndef main() -> int:\n    return 0\n"
	if err := os.WriteFile(synthPath, []byte(synthSrc), 0o644); err != nil {
		t.Fatalf("write synth_edge.anm: %v", err)
	}
	synthProg, err := parser.Parse(synthPath, synthSrc)
	if err != nil {
		t.Fatalf("Go parser.Parse failed on synth_edge.anm: %v", err)
	}
	synthWant := strings.Join(formatGoASTSummary(synthProg), "\n")
	synthNat, err := exec.Command(nativeBin, "parse", synthPath).CombinedOutput()
	if err != nil {
		t.Fatalf("Native selfhost parser failed on synth_edge.anm: %v\n%s", err, string(synthNat))
	}
	if strings.TrimSpace(string(synthNat)) != synthWant {
		t.Fatalf("synth_edge.anm mismatch:\nwant:\n%s\ngot:\n%s", synthWant, strings.TrimSpace(string(synthNat)))
	}

	// 5. Malformed syntax must be rejected cleanly (all cases on native + representative case on VM).
	badInputs := []struct {
		name string
		src  string
	}{
		{"bad_top_level", "123 + 456\n"},
		{"def_missing_colon", "def foo(x: int)\n    return x\n"},
		{"entity_missing_body", "entity Empty:\n"},
		{"type_missing_eq", "type Bad int\n"},
		{"unclosed_params", "def broken(x: int:\n    return x\n"},
		{"bad_multiline_type", "type Bad =\n    | 123\n"},
	}
	for i, tc := range badInputs {
		bp := filepath.Join(tmp, tc.name+".anm")
		if err := os.WriteFile(bp, []byte(tc.src), 0o644); err != nil {
			t.Fatalf("write bad %s: %v", tc.name, err)
		}
		if out, err := exec.Command(nativeBin, "parse", bp).CombinedOutput(); err == nil {
			t.Fatalf("Native selfhost parser unexpectedly accepted malformed %s:\n%s", tc.name, string(out))
		}
		if i == 0 {
			if out, err := exec.Command(animaBin, "run", parserSrc, "--", "parse", bp).CombinedOutput(); err == nil {
				t.Fatalf("VM selfhost parser unexpectedly accepted malformed %s:\n%s", tc.name, string(out))
			}
		}
	}

	// 6. Fileless parse / parse-many commands must fail instead of running self_test.
	for i, cmdName := range []string{"parse", "parse-many"} {
		if out, err := exec.Command(nativeBin, cmdName).CombinedOutput(); err == nil {
			t.Fatalf("Native selfhost parser unexpectedly succeeded for fileless %s:\n%s", cmdName, string(out))
		}
		if i == 0 {
			if out, err := exec.Command(animaBin, "run", parserSrc, "--", cmdName).CombinedOutput(); err == nil {
				t.Fatalf("VM selfhost parser unexpectedly succeeded for fileless %s:\n%s", cmdName, string(out))
			}
		}
	}
}
