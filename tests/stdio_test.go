package tests

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/sema"
)

const readLinesSrc = `import std.io as io

def main() -> int:
    n: int[0..20] = 0
    running = True
    while running and n < 20:
        invariant: n >= 0 and n <= 20
        decreases: 20 - n
        match io.prompt(f"{n}> "):
            Ok(line) ->
                io.write("ok ")
                print(f"{line.len()}")
            Err(e) ->
                print(f"err {e}")
                if e == "end of input":
                    running = False
        n = n + 1
    return 0
`

// io.read_line, io.prompt and io.write read and write the same on both
// backends: "\n" and "\r\n" end a line, a last line needs no end (and keeps
// a "\r" that no "\n" follows), a NUL or a
// line longer than sema.MaxLine is an Err and the next line is read after
// it, and the end of input is an Err.
func TestE2EStdinReadLineParity(t *testing.T) {
	max := sema.MaxLine
	in := strings.Join([]string{
		"hello\r",
		"",
		"a\x00b",
		strings.Repeat("x", max),
		strings.Repeat("y", max) + "\r",
		strings.Repeat("z", max+1),
		strings.Repeat("w", max+1) + "\r",
		"after",
		"last\r",
	}, "\n")
	want := "0> ok 5\n" +
		"1> ok 0\n" +
		"2> err text holds a NUL\n" +
		"3> ok 65536\n" +
		"4> ok 65536\n" +
		"5> err line too long\n" +
		"6> err line too long\n" +
		"7> ok 5\n" +
		"8> ok 5\n" +
		"9> err end of input\n"

	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	path := filepath.Join(tmp, "lines.anm")
	if err := os.WriteFile(path, []byte(readLinesSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	nativeBin := filepath.Join(tmp, "lines")
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, path).CombinedOutput(); err != nil {
		t.Fatalf("anima build failed: %v\n%s", err, out)
	}
	for name, cmd := range map[string]*exec.Cmd{"VM": exec.Command(animaBin, "run", path), "native": exec.Command(nativeBin)} {
		cmd.Stdin = strings.NewReader(in)
		var out bytes.Buffer
		cmd.Stdout = &out
		cmd.Stderr = &out
		if err := cmd.Run(); err != nil || out.String() != want {
			t.Errorf("%s: err=%v, output:\n%s\nwant:\n%s", name, err, out.String(), want)
		}
	}
}
