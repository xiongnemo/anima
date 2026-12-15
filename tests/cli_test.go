package tests

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestArgparse(t *testing.T) {
	vm, native := bothBackends(t, "options", `import std.argparse as ap
def main() -> int:
    specs = [
        ap.flag("verbose", "v", "Print details"),
        ap.option("output", "o", "stdout", "Destination"),
        ap.integer("count", "n", 3, "Count"),
        ap.required("user", "", "User"),
        ap.positional("input", "Source"),
        ap.remaining("files", "Extra files")
    ]
    match ap.parse("demo", specs):
        Err(msg) ->
            print(msg)
            return 2
        Ok(a) ->
            if a.help != "":
                print(a.help)
                return 0
            print(ap.has(a, "verbose"), ap.text(a, "output"), ap.number(a, "count"), ap.text(a, "user"), ap.text(a, "input"))
            for f in a.rest:
                print(f"[{f}]")
    return 0
`)
	const help = `Usage: demo [options] <input> [files...]
  -h, --help  Show this help
  -v, --verbose  Print details
  -o, --output VALUE (default: stdout)  Destination
  -n, --count INT (default: 3)  Count
  --user VALUE (required)  User
  input  Source
  files  Extra files`
	for _, tc := range []struct {
		args []string
		code int
		want string
	}{
		{[]string{"-h"}, 0, help},
		{[]string{"--help"}, 0, help},
		{[]string{"--user=Joe", "-"}, 0, "False stdout 3 Joe -"},
		{[]string{"input", "-v", "-o", "two words", "-n", "-12", "--user=a=b", "--", "--help", "", "-v"}, 0, "True two words -12 a=b input\n[--help]\n[]\n[-v]"},
		{[]string{"--count=+9223372036854775807", "--user", "x", "--verbose", "--output=-", "f"}, 0, "True - 9223372036854775807 x f"},
		{[]string{"-n=-9223372036854775808", "--output=", "--user", "x", "f"}, 0, "False  -9223372036854775808 x f"},
		{[]string{"-n", "9223372036854775808"}, 2, "-n: integer out of range"},
		{[]string{"-n", "-9223372036854775809"}, 2, "-n: integer out of range"},
		{[]string{"--count=1.0"}, 2, "--count: expected an integer"},
		{[]string{"--count=+00042", "--user=Joe", "f"}, 0, "False stdout 42 Joe f"},
		{[]string{"--count=+"}, 2, "--count: expected an integer"},
		{[]string{"--count= 1"}, 2, "--count: expected an integer"},
		{[]string{"--count=9999999999999999999999x"}, 2, "--count: expected an integer"},
		{[]string{"--count="}, 2, "--count: expected an integer"},
		{[]string{"--unknown"}, 2, "unknown option: --unknown"},
		{[]string{"-o", "--verbose"}, 2, "missing value for -o"},
		{[]string{"-n"}, 2, "missing value for -n"},
		{[]string{"--verbose=true"}, 2, "--verbose does not take a value"},
		{[]string{"-n", "0", "--count=1"}, 2, "duplicate option: --count"},
		{[]string{"--user=x"}, 2, "missing argument: input"},
		{[]string{"f"}, 2, "missing required option: --user"},
	} {
		checkArgparse(t, vm, native, tc.args, tc.code, tc.want)
	}
}

func checkArgparse(t *testing.T, vm, native, args []string, code int, want string) {
	t.Helper()
	for _, cmd := range [][]string{append(vm, "--"), native} {
		c := exec.Command(cmd[0], append(cmd[1:], args...)...)
		out, err := c.CombinedOutput()
		if c.ProcessState == nil || c.ProcessState.ExitCode() != code || strings.ReplaceAll(string(out), "\r\n", "\n") != want+"\n" {
			t.Errorf("%q: %v, output %q; want exit %d, %q", c.Args, err, out, code, want)
		}
	}
}

func TestOrdersCheckCLI(t *testing.T) {
	src, err := os.ReadFile("../examples/orders_check.anm")
	if err != nil {
		t.Fatal(err)
	}
	vm, native := bothBackends(t, "orders", string(src))
	path := filepath.Join(t.TempDir(), "batch.json")
	if err := os.WriteFile(path, []byte(`{"orders":[{"id":"A","cents":250},{"id":"B","cents":450}]}`), 0600); err != nil {
		t.Fatal(err)
	}
	checkArgparse(t, vm, native, []string{"-v", "--expected=700", path}, 0, "A: 250\nB: 450\ntotal: 700, expected: 700")
	checkArgparse(t, vm, native, []string{path}, 1, "total: 700, expected: 0")
	checkArgparse(t, vm, native, []string{path, "extra"}, 2, "unexpected argument: extra")
	if err := os.WriteFile(path, []byte(`{"orders":[{"id":"A","cents":1},{"id":"A","cents":1}]}`), 0600); err != nil {
		t.Fatal(err)
	}
	checkArgparse(t, vm, native, []string{path}, 1, "empty or duplicate order ID: A")
}

func TestArgparseDeclarations(t *testing.T) {
	vm, native := bothBackends(t, "declarations", `import std.argparse as ap
def validate(specs: list[ap.Spec]):
    match ap.parse_args("demo", specs, ["--help"]):
        Err(msg) -> print(msg)
        Ok(_) -> print("valid")
def main() -> int:
    validate([])
    validate([ap.flag("help", "", "")])
    validate([ap.integer("size", "h", 1, "")])
    validate([ap.option("output", "o", "", ""), ap.positional("output", "")])
    validate([ap.flag("verbose", "v", ""), ap.flag("version", "v", "")])
    validate([ap.flag("bad=name", "", "")])
    validate([ap.remaining("files", ""), ap.positional("last", "")])
    return 0
`)
	checkArgparse(t, vm, native, nil, 0, `valid
invalid, reserved or duplicate name: help
invalid, reserved or duplicate alias: -h
invalid, reserved or duplicate name: output
invalid, reserved or duplicate alias: -v
invalid, reserved or duplicate name: bad=name
invalid positional declaration: last`)
}

// A program is given the same arguments by `anima run f.anm -- ...` as its
// native executable is run with. The `--` was given to it as the first of
// them, so a program that reads its arguments read other ones on the VM.
func TestE2EProgramArguments(t *testing.T) {
	vm, native := bothBackends(t, "args", `import std.cli as cli

def main() -> int:
    args = cli.args()
    for i in 1..len(args):
        print(f"[{args[i]}]")
    return len(args) - 1
`)
	run := func(argv []string, args ...string) string {
		out, err := exec.Command(argv[0], append(argv[1:], args...)...).CombinedOutput()
		code := 0
		if e, ok := err.(*exec.ExitError); ok {
			code = e.ExitCode()
		} else if err != nil {
			t.Fatal(err)
		}
		if n := strings.Count(string(out), "\n"); n != code {
			t.Fatalf("%q: %d arguments counted, %d printed:\n%s", args, code, n, out)
		}
		return string(out)
	}
	for _, args := range [][]string{
		{}, {"a"}, {"a", "b c", ""}, {"-x", "--seed", "3"}, {"a", "--", "b"}, {"--", "--"}, {"--"},
	} {
		want := run(native, args...)
		if got := run(vm, append([]string{"--"}, args...)...); got != want {
			t.Errorf("anima run f.anm -- %q gives\n%s, the executable\n%s", args, got, want)
		}
		// Without the `--`, the same, but for a first argument that is one.
		if len(args) > 0 && args[0] == "--" {
			continue
		}
		if got := run(vm, args...); got != want {
			t.Errorf("anima run f.anm %q gives\n%s, the executable\n%s", args, got, want)
		}
	}
}
