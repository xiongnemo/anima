package tests

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"

	"github.com/xiongnemo/anima/internal/lexer"
)

func TestMultilineStringVMAndNativeParity(t *testing.T) {
	tmp := t.TempDir()
	src := `def main() -> int:
    name = "Anima"
    a = """
        line 1
            indented
        line 3
        """
    b = '''
        single

        quoted
    '''
    c = f"""
        hello {name}
        "ok"
        """
    d = """inline "quotes" here"""
    print(a)
    print("---")
    print(b)
    print("---")
    print(c)
    print("---")
    print(d)
    return 0
`
	srcPath := filepath.Join(tmp, "multiline.anm")
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	binName := "anima"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	animaBin := filepath.Join(tmp, binName)
	buildCmd := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, out)
	}

	vmOut, err := exec.Command(animaBin, "run", srcPath).CombinedOutput()
	if err != nil {
		t.Fatalf("anima run failed: %v\n%s", err, vmOut)
	}

	want := "line 1\n    indented\nline 3\n---\nsingle\n\nquoted\n---\nhello Anima\n\"ok\"\n---\ninline \"quotes\" here\n"
	if string(vmOut) != want {
		t.Fatalf("VM output mismatch:\ngot:\n%q\nwant:\n%q", string(vmOut), want)
	}

	nativeBin := filepath.Join(tmp, "multiline_native")
	if runtime.GOOS == "windows" {
		nativeBin += ".exe"
	}
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, srcPath).CombinedOutput(); err != nil {
		t.Fatalf("anima build failed: %v\n%s", err, out)
	}
	nativeOut, err := exec.Command(nativeBin).CombinedOutput()
	if err != nil {
		t.Fatalf("native binary failed: %v\n%s", err, nativeOut)
	}
	if string(nativeOut) != string(vmOut) {
		t.Fatalf("VM vs native mismatch:\nVM:\n%q\nnative:\n%q", string(vmOut), string(nativeOut))
	}

	// Go vs selfhost lexer token parity on multiline string edge cases:
	// - min_indent == 0 with whitespace-only blank line
	// - continuation-only final line before closing delimiter
	// - closing delimiter line length differing from opening line (TokNewline col)
	edgeSrc := "def main() -> int:\n" +
		"    a = \"\"\"\n" +
		"line1\n" +
		"   \n" +
		"line2\n" +
		"    \"\"\"\n" +
		"    b = \"\"\"\n" +
		"        hello\n" +
		"  \\\n" +
		"        \"\"\"\n" +
		"    return 0\n"
	edgePath := filepath.Join(tmp, "edge_ml.anm")
	if err := os.WriteFile(edgePath, []byte(edgeSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	goToks, err := lexer.Lex(edgePath, edgeSrc)
	if err != nil {
		t.Fatalf("Go lexer failed: %v", err)
	}
	goFormatted := formatGoTokens(goToks)

	shLexerBin := filepath.Join(tmp, "selfhost_lexer")
	if runtime.GOOS == "windows" {
		shLexerBin += ".exe"
	}
	if out, err := exec.Command(animaBin, "build", "-o", shLexerBin, "../selfhost/lexer.anm").CombinedOutput(); err != nil {
		t.Fatalf("build selfhost/lexer.anm failed: %v\n%s", err, out)
	}
	shOut, err := exec.Command(shLexerBin, "lex", edgePath).CombinedOutput()
	if err != nil {
		t.Fatalf("selfhost lexer failed: %v\n%s", err, shOut)
	}
	if string(shOut) != goFormatted {
		t.Fatalf("Go vs selfhost lexer mismatch on multiline edge cases:\nGo:\n%s\nSelfhost:\n%s", goFormatted, string(shOut))
	}
}
