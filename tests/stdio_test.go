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

// The interactive examples play a scripted session to the same bytes on the
// VM and as a native binary, and the session reaches the expected lines.
func TestE2EInteractiveExamplesParity(t *testing.T) {
	cases := []struct {
		file, in string
		want     []string
	}{
		{"elevator.anm", "up 2\ndown 7\ngo 0 5\ngo 2 3\nstatus\nrun\nauto 6\nnul\x00\nfoo\nquit\n",
			[]string{"hall UP:[2] DN:[7]", "E0 opens at floor 2", "E2 opens at floor 7", "E0 opens at floor 5", "E2 opens at floor 3", "[auto] simulating 6 ticks", "text holds a NUL", "unknown command: foo", "stop(s) served"}},
		{"txn_kv.anm", "set a 1\nbegin\nset a 2\nget a\nrollback\nget a\nbegin\nset b x y\ncommit\nkeys\ncommit\nnul\x00\nset c   lead\nget c  \ndel c \nget a b\n",
			[]string{"QUEUED (1/32)", "kv(txn)> 2\n", "kv> 1\n", "2 committed key(s): [a, b]", "ERR no transaction", "ERR text holds a NUL", "kv>   lead\n", "kv> OK\nkv> ERR", "1 transaction(s) committed"}},
	}
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	for _, c := range cases {
		t.Run(c.file, func(t *testing.T) {
			src := filepath.Join("..", "examples", c.file)
			nativeBin := filepath.Join(tmp, strings.TrimSuffix(c.file, ".anm"))
			if out, err := exec.Command(animaBin, "build", "-o", nativeBin, src).CombinedOutput(); err != nil {
				t.Fatalf("anima build failed: %v\n%s", err, out)
			}
			outs := map[string]string{}
			for name, cmd := range map[string]*exec.Cmd{"VM": exec.Command(animaBin, "run", src), "native": exec.Command(nativeBin)} {
				cmd.Stdin = strings.NewReader(c.in)
				var out bytes.Buffer
				cmd.Stdout = &out
				cmd.Stderr = &out
				if err := cmd.Run(); err != nil {
					t.Fatalf("%s: %v\n%s", name, err, out.String())
				}
				outs[name] = out.String()
			}
			if outs["VM"] != outs["native"] {
				t.Fatalf("VM and native differ:\nVM:\n%s\nnative:\n%s", outs["VM"], outs["native"])
			}
			for _, w := range c.want {
				if !strings.Contains(outs["VM"], w) {
					t.Errorf("output lacks %q:\n%s", w, outs["VM"])
				}
			}
		})
	}
}
