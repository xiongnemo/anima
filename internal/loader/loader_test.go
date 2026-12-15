package loader

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
	"github.com/xiongnemo/anima/internal/vm"
)

func TestBundledArgparse(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "specs.anm"), []byte(`import std.argparse as args
def verbose() -> args.Spec:
    return args.flag("verbose", "v", "Verbose")
`), 0600); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(dir, "main.anm")
	prog, err := LoadSourceConfined(file, `import specs as s
import std.argparse as ap
def main() -> int:
    print(ap.usage("demo", [s.verbose()]))
    return 0
`, dir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sema.Check(prog); err != nil {
		t.Fatal(err)
	}
	for _, src := range []string{
		"import std.cli as ap\nimport std.argparse as ap\n",
		"import std.argparse as ap\nimport std.cli as ap\n",
		"import std.argparse as ap\ndef main() -> int:\n    print(ap._is_option(\"-v\"))\n    return 0\n",
	} {
		if _, err := LoadSource(file, src); err == nil {
			t.Fatalf("unexpectedly linked: %s", src)
		}
	}
}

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

func TestLoadImportedSystemsModelsSyncAndDecreases(t *testing.T) {
	dir := t.TempDir()
	modSrc := `entity Node:
    id: int[0..10]
    rel next -> 0..1 Node

model GraphModel:
    scope 2
    fact Acyclic: acyclic(Node.next)
    assert SelfFree: forall n: Node => not (n in n.next)
    run HasNode: exists n: Node => n == n

def helper_measure(n: int[0..10]) -> int[0..10]:
    ensures: result == n
    return n

def countdown(n: int[0..10]) -> int[0..10]:
    decreases: n
    if n == 0:
        return 0
    return countdown(n - 1)

monitor Gate:
    state Free:
        on lock -> Held
    state Held:
        on unlock -> Free

property SafeGate:
    state S0:
        on lock -> S1
    state S1:
        on unlock -> S0

system GateSys:
    compose:
        w: SyncFlow / {Gate.lock -> g.lock, Gate.unlock -> g.unlock}
        g: Gate
    check:
        deadlock_free
        satisfies SafeGate

workflow SyncFlow() -> int[0..10]:
    verify: sound, 1_safe
    start -> split:
        x: int[0..10] = 1
    fork split:
        branch b1:
            sync Gate.lock
            sync Gate.unlock
        branch b2:
            y = 2
    join split_done
    step finish after split_done -> done:
        return 1
`
	rootSrc := `import "./mod.anm" as m

def main() -> int:
    r = m.countdown(3)
    w = run_workflow m.SyncFlow()
    print(r + w)
    return 0
`
	if err := os.WriteFile(filepath.Join(dir, "mod.anm"), []byte(modSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	rootPath := filepath.Join(dir, "root.anm")
	if err := os.WriteFile(rootPath, []byte(rootSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	prog, err := Load(rootPath)
	if err != nil {
		t.Fatalf("Load failed: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("sema.Check failed: %v", err)
	}
	if rep := spark.Verify(info); !rep.OK() {
		t.Fatalf("SPARK failed: %+v", rep.Errors())
	}
	if rep := lts.Verify(info); !rep.OK() {
		t.Fatalf("LTS failed: %+v", rep)
	}
	if rep := petri.Verify(info); !rep.OK() {
		t.Fatalf("Petri failed: %+v", rep)
	}
	if rep := rel.Verify(info); !rep.OK() {
		t.Fatalf("Rel failed: %+v", rep)
	}

	// Verify function-level `decreases:` with a helper call from an imported module resolves cleanly in sema.
	decMod := `def measure(n: int[0..10]) -> int[0..10]:
    return n

def rec(n: int[0..10]) -> int[0..10]:
    decreases: measure(n)
    if n == 0:
        return 0
    return rec(n - 1)
`
	decRoot := `import "./dec.anm" as d
def main() -> int:
    return d.rec(2)
`
	if err := os.WriteFile(filepath.Join(dir, "dec.anm"), []byte(decMod), 0o644); err != nil {
		t.Fatal(err)
	}
	decRootPath := filepath.Join(dir, "dec_root.anm")
	if err := os.WriteFile(decRootPath, []byte(decRoot), 0o644); err != nil {
		t.Fatal(err)
	}
	decProg, err := Load(decRootPath)
	if err != nil {
		t.Fatalf("Load dec_root failed: %v", err)
	}
	if _, err := sema.Check(decProg); err != nil {
		t.Fatalf("sema.Check failed on imported decreases helper: %v", err)
	}
}
