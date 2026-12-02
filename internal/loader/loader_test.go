package loader

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/spark"
	"github.com/xiongnemo/anima/internal/vm"
)

func TestLoadLocalModulesAndVerify(t *testing.T) {
	dir := t.TempDir()
	utilSrc := `import std.bytes as x

type SmallInt = int[0..100]

entity Pair:
    a: SmallInt
    b: SmallInt

def add_pair(p: Pair) -> int[0..200]:
    return p.a + p.b

def byte_len(s: str) -> int:
    return x.from_str(s).len()

def main() -> int:
    return 99
`
	mainSrc := `import "./util.anm" as u

def main() -> int:
    p = u.Pair(a=10, b=32)
    s = u.add_pair(p)
    n = u.byte_len("hello")
    print(f"{s}:{n}")
    return 0
`
	if err := os.WriteFile(filepath.Join(dir, "util.anm"), []byte(utilSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(dir, "main.anm")
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	prog, err := Load(mainPath)
	if err != nil {
		t.Fatalf("Load failed: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("sema.Check failed: %v", err)
	}
	rep := spark.Verify(info)
	if !rep.OK() {
		t.Fatalf("SPARK verification failed: %+v", rep.Errors())
	}
	cp, err := vm.Compile(info, mainSrc, true)
	if err != nil {
		t.Fatalf("vm.Compile failed: %v", err)
	}
	var out strings.Builder
	m := vm.NewVM(cp, vm.RunOptions{Stdout: &out})
	val, err := m.Run()
	if err != nil {
		t.Fatalf("vm.Run failed: %v", err)
	}
	if val.Int != 0 || strings.TrimSpace(out.String()) != "42:5" {
		t.Fatalf("unexpected run result: val=%+v out=%q", val, out.String())
	}
}

func TestLoadDiamondAndCycleErrors(t *testing.T) {
	dir := t.TempDir()
	// Diamond: root -> a, b; a -> base; b -> base
	write := func(name, src string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	write("base.anm", "def val() -> int[0..10]:\n    return 7\n")
	write("a.anm", "import \"./base.anm\" as b\ndef fa() -> int[0..20]:\n    return b.val() + 1\n")
	write("b.anm", "import \"./base.anm\" as b\ndef fb() -> int[0..20]:\n    return b.val() + 2\n")
	rootPath := write("root.anm", "import \"./a.anm\" as a\nimport \"./b.anm\" as b\ndef main() -> int:\n    print(a.fa() + b.fb())\n    return 0\n")

	prog, err := Load(rootPath)
	if err != nil {
		t.Fatalf("diamond Load failed: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("diamond sema failed: %v", err)
	}
	if rep := spark.Verify(info); !rep.OK() {
		t.Fatalf("diamond SPARK failed: %+v", rep.Errors())
	}

	// Cycle: c1 -> c2 -> c1
	write("c1.anm", "import \"./c2.anm\" as c2\ndef f() -> int:\n    return c2.g()\n")
	write("c2.anm", "import \"./c1.anm\" as c1\ndef g() -> int:\n    return c1.f()\n")
	if _, err := Load(filepath.Join(dir, "c1.anm")); err == nil || !strings.Contains(err.Error(), "circular import") {
		t.Fatalf("expected circular import error, got: %v", err)
	}

	// Missing symbol
	badPath := write("bad.anm", "import \"./base.anm\" as b\ndef main() -> int:\n    return b.nonexistent()\n")
	if _, err := Load(badPath); err == nil || !strings.Contains(err.Error(), "no exported symbol") {
		t.Fatalf("expected missing symbol error, got: %v", err)
	}

	// Confined root rejects parent-directory traversal
	subDir := filepath.Join(dir, "sub")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	subMain := filepath.Join(subDir, "entry.anm")
	escapeSrc := "import \"../base.anm\" as b\ndef main() -> int:\n    return b.val()\n"
	if _, err := LoadSourceConfined(subMain, escapeSrc, subDir); err == nil || !strings.Contains(err.Error(), "escapes allowed project root") {
		t.Fatalf("expected confined root escape error, got: %v", err)
	}
}
