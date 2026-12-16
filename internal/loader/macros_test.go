package loader

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/spark"
)

func TestMacroDistinctRequests(t *testing.T) {
	const src = `import std.requests as req
macro both():
    first = sess.get_async("http://localhost/a", timeout_ms=100)
    second = sess.get_async("http://localhost/b", timeout_ms=100)
    _ = second.await()
def main() -> int:
    sess = req.Session(4)
    both!()
    sess.close()
    return 0
`
	for _, awaitBoth := range []bool{false, true} {
		code := src
		if awaitBoth {
			code = strings.Replace(src, "_ = second.await()", "_ = second.await()\n    _ = first.await()", 1)
		}
		p, err := ParseSingle("requests.anm", code)
		if err != nil {
			t.Fatal(err)
		}
		info, err := sema.Check(p)
		if err != nil {
			t.Fatal(err)
		}
		got := strings.Join(petri.Verify(info).Errors(), "\n")
		if awaitBoth && got != "" || !awaitBoth && !strings.Contains(got, `first" created by async call is not awaited`) {
			t.Errorf("awaitBoth=%v: %q", awaitBoth, got)
		}
	}
}

func TestMacroImportAndConfig(t *testing.T) {
	root := t.TempDir()
	child := filepath.Join(root, "app")
	if err := os.Mkdir(child, 0755); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(child, "main.anm")
	lib := `macro choose(first, $x) = $x
macro choose(second, $x = 7) = cfg!(debug, $x, 0)
`
	if err := os.WriteFile(filepath.Join(root, "lib.anm"), []byte(lib), 0644); err != nil {
		t.Fatal(err)
	}
	src := `import macro "../lib.anm" as lib
def main() -> int:
    return lib.choose!(first, 42) / lib.choose!(second)
`
	if _, err := LoadSourceConfined(file, src, child); err == nil || !strings.Contains(err.Error(), "escapes") {
		t.Fatalf("unconfined: %v", err)
	}
	for _, flags := range [][]string{nil, {"debug"}} {
		p, err := LoadConfigured(file, src, root, flags)
		if err != nil {
			t.Fatal(err)
		}
		info, err := sema.Check(p)
		if err != nil {
			t.Fatal(err)
		}
		report := spark.Verify(info)
		if report.OK() != (len(flags) > 0) {
			t.Fatalf("%v: %v", flags, report.Errors())
		}
	}
}

func TestMacroRejections(t *testing.T) {
	for _, tc := range []struct{ src, want string }{
		{`macro x() = 42
def main() -> int:
    x = 7
    print(f"{x!()}")
    return 0
`, "unexpected tokens in f-string expression"},
		{"macro if() = True\ndef main() -> int:\n    print(if!())\n    return 0\n", "reserved macro name"},
		{"macro cfg($feature, $x, $y) = $x\n", "reserved macro name"},
		{"macro half() = 3 +\ndef main() -> int:\n    return half!() 6\n", "incomplete inline syntax"},
		{"macro half() = return\ndef main() -> int:\n    half!() 0\n", "incomplete inline syntax"},
		{"macro pair(($x, $x)) = $x\n", "repeated macro parameter"},
		{"macro forever() = forever!()\nforever!()\n", "recursion limit"},
		{"macro grow($a) = grow!($a + $a)\ngrow!(1)\n", "budget"},
		{"macro id($x:ident) = $x\nid!(a + b)\n", "no matching"},
		{"macro bad($x) = $x +\ndef main() -> int:\n    return bad!(2)\n", "bad! defined on line 1"},
		{"macro bad() = $missing\nbad!()\n", "unknown macro parameter"},
		{"macro f() = 1\n__anm_macro_1_tmp = 3\n", "reserved"},
		{"macro f():\n    print(1)\ndef main() -> int:\n    return f!()\n", "full line"},
	} {
		if _, err := ParseSingle("test.anm", tc.src); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: want %q, got %v", tc.src, tc.want, err)
		}
	}
}

func TestMacroQualifiedAttributes(t *testing.T) {
	dir := t.TempDir()
	lib := `macro Logged($fn, $body):
    print(stringify!($fn))
    $body
macro Read($T, ($field, int)):
    def read(item: $T) -> int:
        return item.$field
`
	if err := os.WriteFile(filepath.Join(dir, "lib.anm"), []byte(lib), 0600); err != nil {
		t.Fatal(err)
	}
	src := `import macro "./lib.anm" as lib
@derive(lib.Read)
entity Row:
    x: int
@lib.Logged()
def main() -> int:
    return read(Row(0))
`
	prog, err := LoadSource(filepath.Join(dir, "main.anm"), src)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sema.Check(prog); err != nil {
		t.Fatal(err)
	}
}
