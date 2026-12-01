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

	"github.com/xiongnemo/anima/internal/lexer"
)

func formatGoTokens(toks []lexer.Token) string {
	var b strings.Builder
	for _, t := range toks {
		esc := escapeSelfhostText(t.Text)
		if t.Kind == lexer.TokInt {
			fmt.Fprintf(&b, "%d:%d %s %s %d\n", t.Span.Line, t.Span.Col, t.Kind, esc, t.Int)
		} else {
			fmt.Fprintf(&b, "%d:%d %s %s\n", t.Span.Line, t.Span.Col, t.Kind, esc)
		}
	}
	return b.String()
}

func escapeSelfhostText(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '\\':
			b.WriteString(`\\`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		default:
			b.WriteByte(s[i])
		}
	}
	return b.String()
}

func TestSelfhostLexerVerificationAndDifferentialParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	lexerSrc := "../selfhost/lexer.anm"

	// 1. Formal verification gate must pass cleanly with 0 failed / 0 unknown.
	chkOut, err := exec.Command(animaBin, "check", "--explain", lexerSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima check failed on %s: %v\n%s", lexerSrc, err, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "FORMAL VERIFICATION KERNELS PASSED") {
		t.Fatalf("missing pass banner on %s:\n%s", lexerSrc, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "0 failed, 0 unknown") {
		t.Fatalf("expected 0 failed, 0 unknown on %s:\n%s", lexerSrc, string(chkOut))
	}

	// 2. Build native binary of selfhost/lexer.anm.
	nativeBin := filepath.Join(tmp, "selfhost_lexer")
	if runtime.GOOS == "windows" {
		nativeBin += ".exe"
	}
	bldOut, err := exec.Command(animaBin, "build", "-o", nativeBin, lexerSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima build failed on %s: %v\n%s", lexerSrc, err, string(bldOut))
	}

	// 3. Built-in self-test must pass identically on VM and Native backends.
	vmSelf, err := exec.Command(animaBin, "run", lexerSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("VM self_test failed: %v\n%s", err, string(vmSelf))
	}
	natSelf, err := exec.Command(nativeBin).CombinedOutput()
	if err != nil {
		t.Fatalf("Native self_test failed: %v\n%s", err, string(natSelf))
	}
	if string(vmSelf) != string(natSelf) || !strings.Contains(string(natSelf), "selfhost_lexer self_test PASS") {
		t.Fatalf("self_test mismatch:\nVM:\n%s\nNative:\n%s", string(vmSelf), string(natSelf))
	}

	// 4. Token-for-token differential comparison against internal/lexer.Lex
	// across ALL 12 examples/*.anm PLUS selfhost/lexer.anm itself (bootstrap),
	// on BOTH Native and VM backends.
	examples, err := filepath.Glob("../examples/*.anm")
	if err != nil || len(examples) != 12 {
		t.Fatalf("expected 12 examples, got %v (err=%v)", examples, err)
	}
	sort.Strings(examples)
	targets := append(examples, lexerSrc)

	var wantAll strings.Builder
	for _, target := range targets {
		raw, err := os.ReadFile(target)
		if err != nil {
			t.Fatalf("read %s: %v", target, err)
		}
		goToks, err := lexer.Lex(target, string(raw))
		if err != nil {
			t.Fatalf("Go lexer failed on %s: %v", target, err)
		}
		fmt.Fprintf(&wantAll, "===FILE:%s===\n", target)
		wantAll.WriteString(formatGoTokens(goToks))
	}
	want := wantAll.String()

	// Run Native self-hosted lexer across all 13 files in one batch.
	natArgs := append([]string{"lex-many"}, targets...)
	natOut, err := exec.Command(nativeBin, natArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("Native selfhost lexer failed: %v\n%s", err, string(natOut))
	}
	gotNat := strings.ReplaceAll(string(natOut), "\r\n", "\n")
	if gotNat != want {
		reportFirstDiff(t, "all 13 files (Native vs Go)", want, gotNat)
	}

	// Run VM self-hosted lexer across all 13 files in one batch (100% dual-backend parity).
	vmArgs := append([]string{"run", lexerSrc, "--", "lex-many"}, targets...)
	vmOut, err := exec.Command(animaBin, vmArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("VM selfhost lexer failed: %v\n%s", err, string(vmOut))
	}
	gotVM := strings.ReplaceAll(string(vmOut), "\r\n", "\n")
	if gotVM != want {
		reportFirstDiff(t, "all 13 files (VM vs Go)", want, gotVM)
	}

	// 5. Octal / leading-zero literal parity (Go strconv.ParseInt(..., 0, 64) semantics).
	octalPath := filepath.Join(tmp, "octal.anm")
	octalSrc := "a = 010\nb = 0_77\nc = 0\n"
	if err := os.WriteFile(octalPath, []byte(octalSrc), 0o644); err != nil {
		t.Fatalf("write octal.anm: %v", err)
	}
	goOctToks, err := lexer.Lex(octalPath, octalSrc)
	if err != nil {
		t.Fatalf("Go lexer failed on octal.anm: %v", err)
	}
	wantOct := formatGoTokens(goOctToks)
	natOct, err := exec.Command(nativeBin, "lex", octalPath).CombinedOutput()
	if err != nil {
		t.Fatalf("Native selfhost lexer failed on octal.anm: %v\n%s", err, string(natOct))
	}
	if strings.ReplaceAll(string(natOct), "\r\n", "\n") != wantOct {
		reportFirstDiff(t, "octal.anm (Native vs Go)", wantOct, strings.ReplaceAll(string(natOct), "\r\n", "\n"))
	}
	vmOct, err := exec.Command(animaBin, "run", lexerSrc, "--", "lex", octalPath).CombinedOutput()
	if err != nil {
		t.Fatalf("VM selfhost lexer failed on octal.anm: %v\n%s", err, string(vmOct))
	}
	if strings.ReplaceAll(string(vmOct), "\r\n", "\n") != wantOct {
		reportFirstDiff(t, "octal.anm (VM vs Go)", wantOct, strings.ReplaceAll(string(vmOct), "\r\n", "\n"))
	}

	// 6. Malformed-input differential parity: both Go lexer and self-hosted lexer must reject.
	badInputs := []struct {
		name string
		src  string
	}{
		{"nul_byte", "x = 1\x00\n"},
		{"mixed_indent", "def f():\n \treturn 1\n"},
		{"unterminated_string", "s = \"hello\n"},
		{"unterminated_escape", "s = \"hello\\"},
		{"invalid_hex_literal", "x = 0x\n"},
		{"invalid_bin_literal", "x = 0b\n"},
		{"invalid_octal_literal", "x = 08\n"},
		{"int64_overflow", "x = 9223372036854775808\n"},
		{"inconsistent_dedent", "def f():\n    x = 1\n  y = 2\n"},
		{"unexpected_char", "x = @\n"},
	}
	for _, tc := range badInputs {
		if _, err := lexer.Lex(tc.name+".anm", tc.src); err == nil {
			t.Fatalf("Go lexer unexpectedly accepted malformed input %q", tc.name)
		}
		badPath := filepath.Join(tmp, tc.name+".anm")
		if err := os.WriteFile(badPath, []byte(tc.src), 0o644); err != nil {
			t.Fatalf("write bad input %s: %v", tc.name, err)
		}
		if out, err := exec.Command(nativeBin, "lex", badPath).CombinedOutput(); err == nil {
			t.Fatalf("Native selfhost lexer unexpectedly accepted malformed input %q:\n%s", tc.name, string(out))
		}
		if out, err := exec.Command(animaBin, "run", lexerSrc, "--", "lex", badPath).CombinedOutput(); err == nil {
			t.Fatalf("VM selfhost lexer unexpectedly accepted malformed input %q:\n%s", tc.name, string(out))
		}
	}
}

func reportFirstDiff(t *testing.T, label, want, got string) {
	t.Helper()
	wLines := strings.Split(want, "\n")
	gLines := strings.Split(got, "\n")
	n := len(wLines)
	if len(gLines) < n {
		n = len(gLines)
	}
	for i := 0; i < n; i++ {
		if wLines[i] != gLines[i] {
			t.Fatalf("%s mismatch at token #%d:\n  want: %q\n  got : %q", label, i+1, wLines[i], gLines[i])
		}
	}
	t.Fatalf("%s token count mismatch: want %d lines, got %d lines", label, len(wLines), len(gLines))
}
