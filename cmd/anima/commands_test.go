package main

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestInitFmtCheckRunTestWorkflow(t *testing.T) {
	dir := t.TempDir()

	// 1. anima init creates starter project with anima.toml, src/main.anm, tests/main_test.anm.
	if code := cmdInit([]string{"--name", "starter_app", dir}); code != 0 {
		t.Fatalf("cmdInit failed with exit code %d", code)
	}
	manifestPath := filepath.Join(dir, "anima.toml")
	mainPath := filepath.Join(dir, "src", "main.anm")
	testPath := filepath.Join(dir, "tests", "main_test.anm")
	for _, p := range []string{manifestPath, mainPath, testPath} {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("expected %s: %v", p, err)
		}
	}

	// 2. Starter files must already be canonically formatted.
	if code := cmdFmt([]string{"--check", dir}); code != 0 {
		t.Fatalf("starter files failed `anima fmt --check` with code %d", code)
	}

	// 3. Starter src/main.anm must verify and run cleanly (both explicit and zero-arg inside project).
	if code := cmdCheck([]string{mainPath}); code != 0 {
		t.Fatalf("starter main.anm failed `anima check` with code %d", code)
	}
	if code := cmdRun([]string{mainPath}); code != 0 {
		t.Fatalf("starter main.anm failed `anima run` with code %d", code)
	}

	origWD, _ := os.Getwd()
	if err := os.Chdir(dir); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	if code := cmdCheck(nil); code != 0 {
		t.Fatalf("zero-arg `anima check` inside project failed with code %d", code)
	}
	if code := cmdRun(nil); code != 0 {
		t.Fatalf("zero-arg `anima run` inside project failed with code %d", code)
	}

	// 4. Starter project must pass `anima test` (resolving `import starter_app.main as app`).
	if code := cmdTest([]string{"-v", dir}); code != 0 {
		t.Fatalf("starter project failed `anima test` with code %d", code)
	}

	// 5. Re-running init without --force must not overwrite custom edits.
	custom := "def main() -> int:\n    return 0\n"
	if err := os.WriteFile(mainPath, []byte(custom), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdInit([]string{dir}); code != 0 {
		t.Fatalf("second cmdInit failed: %d", code)
	}
	got, _ := os.ReadFile(mainPath)
	if string(got) != custom {
		t.Fatalf("cmdInit overwrote existing src/main.anm without --force")
	}

	// 6. Re-running init with --force restores starter template.
	if code := cmdInit([]string{"--force", "--name", "starter_app", dir}); code != 0 {
		t.Fatalf("cmdInit --force failed: %d", code)
	}
	got, _ = os.ReadFile(mainPath)
	if string(got) != starterMainAnm {
		t.Fatalf("cmdInit --force did not restore starter src/main.anm")
	}
}

func TestPkgAddSyncListWorkflow(t *testing.T) {
	ws := t.TempDir()
	libDir := filepath.Join(ws, "calc")
	appDir := filepath.Join(ws, "app")
	if err := os.MkdirAll(filepath.Join(libDir, "src"), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(libDir, "anima.toml"), []byte("[package]\nname = \"calc\"\nversion = \"0.2.0\"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(libDir, "src", "lib.anm"), []byte("def triple(x: int[0..100]) -> int[0..300]:\n    return x * 3\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdInit([]string{"--name", "app", appDir}); code != 0 {
		t.Fatalf("cmdInit app failed: %d", code)
	}

	origWD, _ := os.Getwd()
	if err := os.Chdir(appDir); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	if code := cmdPkg([]string{"add", "--path", "../calc", "calc"}); code != 0 {
		t.Fatalf("cmdPkg add failed: %d", code)
	}
	if _, err := os.Stat(filepath.Join(appDir, "anima.lock")); err != nil {
		t.Fatalf("expected anima.lock after pkg add: %v", err)
	}
	if code := cmdPkg([]string{"list"}); code != 0 {
		t.Fatalf("cmdPkg list failed: %d", code)
	}
	if code := cmdPkg([]string{"sync"}); code != 0 {
		t.Fatalf("cmdPkg sync failed: %d", code)
	}

	appMain := filepath.Join(appDir, "src", "main.anm")
	if err := os.WriteFile(appMain, []byte("import calc as c\n\ndef main() -> int:\n    print(f\"v={c.triple(7)}\")\n    return 0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdCheck(nil); code != 0 {
		t.Fatalf("zero-arg cmdCheck with path dep failed: %d", code)
	}
	if code := cmdRun(nil); code != 0 {
		t.Fatalf("zero-arg cmdRun with path dep failed: %d", code)
	}
}

func TestFmtCheckAndWrite(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "messy.anm")
	messy := "def add( a: int[0..10],b: int[0..10] )->int:  \n  return a + b\n"
	if err := os.WriteFile(p, []byte(messy), 0644); err != nil {
		t.Fatal(err)
	}

	if code := cmdFmt([]string{"--check", p}); code == 0 {
		t.Fatalf("expected --check to fail on unformatted file")
	}
	// --check --stdout must still exit non-zero on unformatted files and leave file unchanged.
	if code := cmdFmt([]string{"--check", "--stdout", p}); code == 0 {
		t.Fatalf("expected --check --stdout to fail on unformatted file")
	}
	// -w=false must not rewrite the file on disk.
	if code := cmdFmt([]string{"-w=false", p}); code != 0 {
		t.Fatalf("expected -w=false to succeed, got %d", code)
	}
	stillMessy, _ := os.ReadFile(p)
	if string(stillMessy) != messy {
		t.Fatalf("-w=false unexpectedly modified %s", p)
	}
	if code := cmdFmt([]string{p}); code != 0 {
		t.Fatalf("cmdFmt write failed with code %d", code)
	}
	if code := cmdFmt([]string{"--check", p}); code != 0 {
		t.Fatalf("expected --check to pass after formatting")
	}
	got, _ := os.ReadFile(p)
	want := "def add(a: int[0..10], b: int[0..10]) -> int:\n    return a + b\n"
	if string(got) != want {
		t.Fatalf("formatted mismatch:\ngot:\n%s\nwant:\n%s", string(got), want)
	}
}

func TestFmtPreservesSymlink(t *testing.T) {
	dir := t.TempDir()
	target := filepath.Join(dir, "real.anm")
	link := filepath.Join(dir, "link.anm")
	if err := os.WriteFile(target, []byte("def f()->int:\n  return 1\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(target, link); err != nil {
		t.Skipf("symlinks unsupported: %v", err)
	}
	if code := cmdFmt([]string{link}); code != 0 {
		t.Fatalf("cmdFmt on symlink failed: %d", code)
	}
	if fi, err := os.Lstat(link); err != nil || fi.Mode()&os.ModeSymlink == 0 {
		t.Fatalf("symlink was replaced by a regular file")
	}
	got, _ := os.ReadFile(target)
	if string(got) != "def f() -> int:\n    return 1\n" {
		t.Fatalf("symlink target not formatted: %q", got)
	}
}

func TestTestRunnerPassFailAndStrictVerification(t *testing.T) {
	dir := t.TempDir()

	// Passing suite with void, bool, and int tests.
	passFile := filepath.Join(dir, "ok_test.anm")
	passSrc := `def test_void_ok():
    assert(2 + 2 == 4)

def test_bool_ok() -> bool:
    return True

def test_int_ok() -> int:
    return 0
`
	if err := os.WriteFile(passFile, []byte(passSrc), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{passFile}); code != 0 {
		t.Fatalf("expected ok_test.anm to pass, got code %d", code)
	}

	// Filter should run only matching test.
	if code := cmdTest([]string{"--filter", "bool", passFile}); code != 0 {
		t.Fatalf("expected filtered test to pass, got code %d", code)
	}

	// Failing assertion.
	failAssert := filepath.Join(dir, "fail_assert_test.anm")
	if err := os.WriteFile(failAssert, []byte("def test_bad():\n    assert(1 == 2)\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{failAssert}); code == 0 {
		t.Fatalf("expected failing assertion test to return non-zero")
	}

	// Failing bool return.
	failBool := filepath.Join(dir, "fail_bool_test.anm")
	if err := os.WriteFile(failBool, []byte("def test_false() -> bool:\n    return False\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{failBool}); code == 0 {
		t.Fatalf("expected False-returning test to fail")
	}

	// Failing assertion with empty message must still fail.
	failEmptyMsg := filepath.Join(dir, "fail_empty_assert_test.anm")
	if err := os.WriteFile(failEmptyMsg, []byte("def test_empty_msg():\n    assert(False, \"\")\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{failEmptyMsg}); code == 0 {
		t.Fatalf("expected failing assertion with empty message to fail")
	}

	// Returning Err(...) from test_* or main() must fail.
	failErrFn := filepath.Join(dir, "fail_err_fn_test.anm")
	if err := os.WriteFile(failErrFn, []byte("def test_err() -> Result[int, str]:\n    return Err(\"boom\")\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{failErrFn}); code == 0 {
		t.Fatalf("expected Err-returning test function to fail")
	}
	failErrMain := filepath.Join(dir, "fail_err_main_test.anm")
	if err := os.WriteFile(failErrMain, []byte("def main() -> Result[int, str]:\n    return Err(\"boom\")\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{failErrMain}); code == 0 {
		t.Fatalf("expected Err-returning main() test to fail")
	}

	// Strict fail-closed: SPARK overflow violation must fail BEFORE running.
	unverified := filepath.Join(dir, "unverified_test.anm")
	unverifiedSrc := `def overflow(a: int, b: int) -> int:
    return a + b

def test_never_runs():
    assert(overflow(1, 2) == 3)
`
	if err := os.WriteFile(unverified, []byte(unverifiedSrc), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{unverified}); code == 0 {
		t.Fatalf("expected unverified SPARK test to fail before execution")
	}

	// Strict fail-closed: void function returning int must fail BEFORE running.
	badVoid := filepath.Join(dir, "void_ret_test.anm")
	if err := os.WriteFile(badVoid, []byte("def test_bad_void():\n    return 0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if code := cmdTest([]string{badVoid}); code == 0 {
		t.Fatalf("expected void function returning int to fail")
	}
}

func TestIndentLines(t *testing.T) {
	got := indentLines("a\nb\n", "  ")
	if !strings.HasPrefix(got, "  a\n  b\n") {
		t.Fatalf("unexpected indentLines output: %q", got)
	}
}

func captureStdout(t *testing.T, fn func()) string {
	t.Helper()
	orig := os.Stdout
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Stdout = w
	fn()
	_ = w.Close()
	os.Stdout = orig
	out, err := io.ReadAll(r)
	_ = r.Close()
	if err != nil {
		t.Fatal(err)
	}
	return string(out)
}

func TestCheckKernelProgressPrefixes(t *testing.T) {
	dir := t.TempDir()

	modelSnippet := `entity Dir:
    name: str
    rel subdirs -> 0..* Dir

model FS:
    scope Dir = 2
    fact Acyclic: acyclic(Dir.subdirs)
    assert NoSelf: forall d: Dir => d not in d.^subdirs
`
	protoSnippet := `protocol PingPong:
    role Client(1):
        state phase: int[0..1] = 0
    role Server(1):
        state seen: int[0..1] = 0
    message Ping(v: int[0..0])
    network: async, drop
    max_inflight: 1
    bound: 3
    action Client.send_ping(self):
        when self.phase == 0
        self.phase = 1
        send Server[0]: Ping(v=0)
    action Server.handle_ping(self) on recv Ping(v):
        self.seen = 1
    invariant Ok:
        forall s in Server: s.seen >= 0
`
	mainSnippet := "\ndef main() -> int:\n    return 0\n"

	cases := []struct {
		name string
		src  string
		want []string
	}{
		{
			name: "plain", src: mainSnippet, want: []string{"[1/5] SPARK + AnimaSMT: not_applicable", "[2/5] FSP/LTSA & Typestate: not_applicable", "[3/5] Petri / WF-Net: not_applicable", "[4/5] Bounded Relational (Alloy/Kodkod): not_applicable", "[5/5] Distributed Protocol BMC: not_applicable", "ALL APPLICABLE CHECKS PASSED"}},
		{name: "alloy", src: modelSnippet + mainSnippet, want: []string{"[4/5] Bounded Relational (Alloy/Kodkod): bounded_pass", "[5/5] Distributed Protocol BMC: not_applicable"}},
		{name: "proto", src: protoSnippet + mainSnippet, want: []string{"[4/5] Bounded Relational (Alloy/Kodkod): not_applicable", "[5/5] Distributed Protocol BMC: bounded_pass"}},
		{name: "combined", src: modelSnippet + "\n" + protoSnippet + mainSnippet, want: []string{"[4/5] Bounded Relational (Alloy/Kodkod): bounded_pass", "[5/5] Distributed Protocol BMC: bounded_pass"}},
	}

	for _, tc := range cases {
		p := filepath.Join(dir, tc.name+".anm")
		if err := os.WriteFile(p, []byte(tc.src), 0644); err != nil {
			t.Fatal(err)
		}
		var code int
		out := captureStdout(t, func() {
			code = cmdCheck([]string{p})
		})
		if code != 0 {
			t.Fatalf("%s: cmdCheck returned %d\n%s", tc.name, code, out)
		}
		for _, w := range tc.want {
			if !strings.Contains(out, w) {
				t.Errorf("%s: expected %q in output:\n%s", tc.name, w, out)
			}
		}
	}
}

func TestCmdLint(t *testing.T) {
	dir := t.TempDir()
	cleanPath := filepath.Join(dir, "clean.anm")
	if err := os.WriteFile(cleanPath, []byte("def main() -> int:\n    return 0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	var code int
	out := captureStdout(t, func() {
		code = cmdLint([]string{"--deny-warnings", cleanPath})
	})
	if code != 0 || !strings.Contains(out, "clean") {
		t.Fatalf("clean lint failed: code=%d out=%s", code, out)
	}

	dirtyPath := filepath.Join(dir, "dirty.anm")
	if err := os.WriteFile(dirtyPath, []byte("import std.io as io\n\ndef main() -> int:\n    x = 1\n    return 0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	out = captureStdout(t, func() {
		code = cmdLint([]string{"--deny-warnings", dirtyPath})
	})
	if code == 0 || !strings.Contains(out, "W001") || !strings.Contains(out, "W002") {
		t.Fatalf("expected non-zero exit with W001 & W002, got code=%d out=%s", code, out)
	}

	out = captureStdout(t, func() {
		code = cmdLint([]string{"--json", dirtyPath})
	})
	if code != 0 || !strings.Contains(out, `"code": "W001"`) || !strings.Contains(out, `"code": "W002"`) {
		t.Fatalf("expected JSON output with W001 & W002, got code=%d out=%s", code, out)
	}
}

func TestCmdDoc(t *testing.T) {
	dir := t.TempDir()
	src := `##! Ledger module docs.

## Account balance entity.
entity Account:
    ## Current balance in cents.
    balance: int[0..10000]

# Plain comment, not a doc comment.
def helper() -> int:
    return 1

## Deposit funds.
def deposit(acc: Account, amt: int) -> int:
    requires: amt > 0
    return acc.balance + amt
`
	f1 := filepath.Join(dir, "ledger.anm")
	if err := os.WriteFile(f1, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}

	var code int
	mdOut := captureStdout(t, func() {
		code = cmdDoc([]string{f1})
	})
	if code != 0 {
		t.Fatalf("cmdDoc markdown failed: code=%d out=%s", code, mdOut)
	}
	for _, want := range []string{"Ledger module docs.", "Account balance entity.", "Current balance in cents.", "Deposit funds."} {
		if !strings.Contains(mdOut, want) {
			t.Fatalf("expected %q in markdown doc output:\n%s", want, mdOut)
		}
	}
	if strings.Contains(mdOut, "Plain comment, not a doc comment.") {
		t.Fatalf("plain comment must not appear in doc output:\n%s", mdOut)
	}

	jsonOut := captureStdout(t, func() {
		code = cmdDoc([]string{"--format", "json", f1})
	})
	if code != 0 || !strings.Contains(jsonOut, `"module_doc": "Ledger module docs."`) || !strings.Contains(jsonOut, `"Deposit funds."`) {
		t.Fatalf("cmdDoc json failed: code=%d out=%s", code, jsonOut)
	}

	outFile := filepath.Join(dir, "out.md")
	if code := cmdDoc([]string{"-o", outFile, f1}); code != 0 {
		t.Fatalf("cmdDoc -o file failed: code=%d", code)
	}
	written, err := os.ReadFile(outFile)
	if err != nil || !strings.Contains(string(written), "Deposit funds.") {
		t.Fatalf("expected doc written to %s, err=%v content=%q", outFile, err, string(written))
	}

	// Directory output with colliding basenames (`a/api.anm`, `b/api.anm`, `c/api_2.anm`)
	// must produce 3 distinct .md files without silently overwriting any module.
	multiDir := filepath.Join(dir, "multi")
	for _, sub := range []struct{ rel, doc string }{
		{"a/api.anm", "##! Module A\ndef f() -> int:\n    return 1\n"},
		{"b/api.anm", "##! Module B\ndef g() -> int:\n    return 2\n"},
		{"c/api_2.anm", "##! Module C\ndef h() -> int:\n    return 3\n"},
	} {
		p := filepath.Join(multiDir, sub.rel)
		if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(sub.doc), 0644); err != nil {
			t.Fatal(err)
		}
	}
	outDir := filepath.Join(dir, "docs_out")
	if code := cmdDoc([]string{"-o", outDir, multiDir}); code != 0 {
		t.Fatalf("cmdDoc -o dir failed: code=%d", code)
	}
	entries, err := os.ReadDir(outDir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 3 {
		t.Fatalf("expected 3 distinct doc files without overwrite, got %d: %+v", len(entries), entries)
	}
}

func TestCmdRunProjectEntryWithDashDashArgs(t *testing.T) {
	dir := t.TempDir()
	if code := cmdInit([]string{dir}); code != 0 {
		t.Fatalf("cmdInit failed: %d", code)
	}
	mainSrc := `import std.cli as cli

def main() -> int:
    xs = cli.args()
    i = 1
    while i < len(xs):
        invariant: i >= 1
        decreases: len(xs) - i
        print(xs[i])
        i = i + 1
    return 0
`
	if err := os.WriteFile(filepath.Join(dir, "src", "main.anm"), []byte(mainSrc), 0644); err != nil {
		t.Fatal(err)
	}
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(dir); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(origWD) }()

	var code int
	out := captureStdout(t, func() {
		code = cmdRun([]string{"--", "hello-arg"})
	})
	if code != 0 {
		t.Fatalf("cmdRun -- hello-arg failed with code=%d out=%s", code, out)
	}
	if !strings.Contains(out, "hello-arg") {
		t.Fatalf("expected program to receive 'hello-arg', got: %s", out)
	}

	// Literal "--" after a program argument must be preserved verbatim.
	out = captureStdout(t, func() {
		code = cmdRun([]string{filepath.Join("src", "main.anm"), "foo", "--", "bar"})
	})
	if code != 0 {
		t.Fatalf("cmdRun file foo -- bar failed with code=%d out=%s", code, out)
	}
	if !strings.Contains(out, "foo\n--\nbar") {
		t.Fatalf("expected literal '--' to be preserved in program args, got: %q", out)
	}
}

func TestAnimationRequiresVerifiedModel(t *testing.T) {
	p := filepath.Join(t.TempDir(), "app.anm")
	for _, src := range []string{"def main() -> int:\n    return 0\n", "def bad(x: int) -> int:\n    return 10 / x\n"} {
		if err := os.WriteFile(p, []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		if cmdRun([]string{"--animate", p}) == 0 {
			t.Fatal("animated plain or invalid program")
		}
	}
}

func TestUnknownBlocksExecutionAndBuild(t *testing.T) {
	src := `
protocol TinyBudget:
    role Node(3):
        state x: int[0..5] = 0
    network: async
    max_inflight: 0
    bound: 10
    max_states: 100
    action Node.inc(self):
        when self.x < 5
        self.x = self.x + 1
    invariant AlwaysValid:
        forall n in Node: n.x <= 5
def main() -> int:
    return 0
`
	dir := t.TempDir()
	p := filepath.Join(dir, "unknown.anm")
	binary := filepath.Join(dir, "app")
	if err := os.WriteFile(p, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{{p}, {"--json", p}} {
		out := captureStdout(t, func() {
			if cmdCheck(args) == 0 {
				t.Error("accepted unknown")
			}
		})
		if !strings.Contains(out, "unknown") {
			t.Fatalf("no unknown status: %s", out)
		}
	}
	if cmdRun([]string{p}) == 0 || cmdBuild([]string{"-o", binary, p}) == 0 {
		t.Fatal("unknown accepted")
	}
	if _, err := os.Stat(binary); !os.IsNotExist(err) {
		t.Fatal("unexpected executable")
	}
}
