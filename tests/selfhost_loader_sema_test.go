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
	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/sema"
)

func goLoaderSummary(t *testing.T, path string) string {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("go loader.Load(%s) failed: %v", path, err)
	}
	var lines []string
	for _, d := range prog.Decls {
		switch x := d.(type) {
		case *ast.ImportDecl:
			lines = append(lines, fmt.Sprintf("IMPORT %s as %s", x.Path, x.Alias))
		case *ast.TypeDecl:
			lines = append(lines, fmt.Sprintf("TYPE %s", x.Name))
		case *ast.EntityDecl:
			lines = append(lines, fmt.Sprintf("ENTITY %s fields=%d rels=%d invs=%d", x.Name, len(x.Fields), len(x.Relations), len(x.Invariants)))
		case *ast.FuncDecl:
			lines = append(lines, fmt.Sprintf("DEF %s params=%d req=%d ens=%d stmts=%d", x.Name, len(x.Params), len(x.Requires), len(x.Ensures), len(x.Body)))
		case *ast.WorkflowDecl:
			lines = append(lines, fmt.Sprintf("WORKFLOW %s params=%d", x.Name, len(x.Params)))
		case *ast.MachineDecl:
			if x.Kind == "monitor" {
				lines = append(lines, fmt.Sprintf("MONITOR %s", x.Name))
			} else {
				lines = append(lines, fmt.Sprintf("MACHINE %s", x.Name))
			}
		case *ast.PortDecl:
			lines = append(lines, fmt.Sprintf("PORT %s", x.Name))
		case *ast.SystemDecl:
			lines = append(lines, fmt.Sprintf("SYSTEM %s", x.Name))
		case *ast.PropertyDecl:
			lines = append(lines, fmt.Sprintf("PROPERTY %s", x.Name))
		case *ast.ModelDecl:
			lines = append(lines, fmt.Sprintf("MODEL %s", x.Name))
		case *ast.ProtocolDecl:
			lines = append(lines, fmt.Sprintf("PROTOCOL %s", x.Name))
		}
	}
	return strings.Join(lines, "\n")
}

func runAnimaCheck(t *testing.T, animaBin, relPath string) {
	t.Helper()
	src := filepath.Join("..", relPath)
	out, err := exec.Command(animaBin, "check", src).CombinedOutput()
	if err != nil {
		t.Fatalf("anima check failed on %s: %v\n%s", relPath, err, string(out))
	}
	s := string(out)
	if !strings.Contains(s, "0 failed, 0 unknown") || !strings.Contains(s, "ALL APPLICABLE CHECKS PASSED") {
		t.Fatalf("unexpected anima check output for %s:\n%s", relPath, s)
	}
}

func buildSelfhostNative(t *testing.T, animaBin, tmpDir, name, relPath string) string {
	t.Helper()
	bin := filepath.Join(tmpDir, name)
	if runtime.GOOS == "windows" {
		bin += ".exe"
	}
	src := filepath.Join("..", relPath)
	out, err := exec.Command(animaBin, "build", "-o", bin, src).CombinedOutput()
	if err != nil {
		t.Fatalf("anima build failed on %s: %v\n%s", relPath, err, string(out))
	}
	return bin
}

func TestSelfhostLoaderAndSemaVerificationAndParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := filepath.Join(tmp, "anima")
	if runtime.GOOS == "windows" {
		animaBin += ".exe"
	}
	cmd := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, string(out))
	}

	// 1. Formally verify the full 6-module closure (sema_cli + loader + sema + parser_ast + lexer + ast) with 0 failed, 0 unknown.
	runAnimaCheck(t, animaBin, "selfhost/sema_cli.anm")

	// 2. Compile combined selfhost/sema_cli.anm natively.
	cliBin := buildSelfhostNative(t, animaBin, tmp, "selfhost_sema_cli", "selfhost/sema_cli.anm")

	// 3. Run built-in self_test for both loader and sema on the native binary.
	if out, err := exec.Command(cliBin, "--self-test").CombinedOutput(); err != nil ||
		!strings.Contains(string(out), "selfhost_loader self_test PASS") ||
		!strings.Contains(string(out), "selfhost_sema self_test PASS") {
		t.Fatalf("selfhost_sema_cli --self-test failed: %v\n%s", err, string(out))
	}

	// 5. Loader differential parity against Go internal/loader on all multi-file selfhost modules.
	multiFiles := []string{
		"examples/orders_check.anm",
		"selfhost/parser.anm",
		"selfhost/parser_ast.anm",
		"selfhost/loader.anm",
		"selfhost/sema.anm",
		"selfhost/sema_cli.anm",
	}
	for _, rel := range multiFiles {
		abs, err := filepath.Abs(filepath.Join("..", rel))
		if err != nil {
			t.Fatalf("Abs(%s): %v", rel, err)
		}
		goSum := goLoaderSummary(t, abs)
		out, err := exec.Command(cliBin, "--load", abs).CombinedOutput()
		if err != nil {
			t.Fatalf("selfhost_sema_cli --load %s failed: %v\n%s", rel, err, string(out))
		}
		selfSum := strings.ReplaceAll(strings.TrimSpace(string(out)), "\r\n", "\n")
		if selfSum != goSum {
			t.Fatalf("loader summary mismatch on %s:\n--- GO ---\n%s\n--- SELFHOST ---\n%s", rel, goSum, selfSum)
		}
	}

	// 6. Loader negative parity: circular import detection.
	cycA := filepath.Join(tmp, "cyc_a.anm")
	cycB := filepath.Join(tmp, "cyc_b.anm")
	_ = os.WriteFile(cycA, []byte("import \"./cyc_b.anm\" as b\ndef a() -> int:\n    return 1\n"), 0644)
	_ = os.WriteFile(cycB, []byte("import \"./cyc_a.anm\" as a\ndef b() -> int:\n    return 2\n"), 0644)
	if _, err := loader.Load(cycA); err == nil {
		t.Fatalf("expected Go loader to reject circular import")
	}
	if out, err := exec.Command(cliBin, "--load", cycA).CombinedOutput(); err == nil {
		t.Fatalf("expected selfhost loader to reject circular import, got:\n%s", string(out))
	}

	// 6b. Loader & sema regression parity for imported ADT constructors and per-function shadowing.
	adtMod := filepath.Join(tmp, "adt_mod.anm")
	adtMain := filepath.Join(tmp, "adt_main.anm")
	_ = os.WriteFile(adtMod, []byte("type Color =\n    | Red\n    | Rgb(r: int)\n\ndef helper() -> int:\n    return 7\n\ndef other(helper: int) -> int:\n    return helper\n\ndef caller() -> int:\n    return helper()\n\ndef match_shadow(c: Color) -> int:\n    v = match c:\n        Rgb(helper) -> helper\n        Red -> helper()\n    return v\n"), 0644)
	_ = os.WriteFile(adtMain, []byte("import \"./adt_mod.anm\" as m\n\ndef use_all() -> int:\n    c1 = m.Red\n    c2 = m.Rgb(1)\n    return m.caller() + m.other(3) + m.match_shadow(c2)\n"), 0644)
	if prog, err := loader.Load(adtMain); err != nil {
		t.Fatalf("Go loader failed on adt_main: %v", err)
	} else if _, err := sema.Check(prog); err != nil {
		t.Fatalf("Go sema failed on adt_main: %v", err)
	}
	if out, err := exec.Command(cliBin, "--check", adtMain).CombinedOutput(); err != nil {
		t.Fatalf("selfhost sema failed on adt_main: %v\n%s", err, string(out))
	}
	badAdtMain := filepath.Join(tmp, "adt_bad_main.anm")
	_ = os.WriteFile(badAdtMain, []byte("import \"./adt_mod.anm\" as m\n\ndef bad() -> int:\n    c = m.Rgb()\n    return 0\n"), 0644)
	if prog, err := loader.Load(badAdtMain); err != nil {
		t.Fatalf("Go loader unexpectedly failed on adt_bad_main: %v", err)
	} else if _, err := sema.Check(prog); err == nil {
		t.Fatalf("expected Go sema to reject m.Rgb() with missing arg")
	}
	if out, err := exec.Command(cliBin, "--check", badAdtMain).CombinedOutput(); err == nil {
		t.Fatalf("expected selfhost sema to reject m.Rgb() with missing arg, got:\n%s", string(out))
	}

	// 6c. Sema positive regression parity for reordered named args, user pipelines, and fs.write_atomic.
	posCases := []struct {
		name string
		src  string
	}{
		{"socket_port_payload", `import std.socket as sock
type PortValue = Wrapped(n: int) | Empty
def udp(s: sock.UdpSocket) -> PortValue:
    return Wrapped(s.port())
def tcp(s: sock.TcpListener) -> PortValue:
    return Wrapped(s.port())
`},
		{"variant_fields", "type Choice = A | B\ntype Outer = Wrapped(v: Choice, msg: Result[Option[int], str]) | Other\ndef make() -> Outer:\n    return Wrapped(A, Ok(Some(1)))\n"},
		{"named_args_reordered", "def f(a: int, b: str) -> int:\n    return a\ndef main() -> int:\n    return f(b=\"ok\", a=42)\n"},
		{"named_map_sum", "def main() -> int:\n    identity = x => x\n    return [1, 2] |> map(identity) |> sum()\n"},
		{"flat_find", "def main() -> int:\n    return [1] |> flat_map(x => [x]) |> find(y => True) |> unwrap_or(0)\n"},
		{"fold_flat", "def use() -> list[int]:\n    return [1] |> fold([1], (a, x) => a) |> flat_map(y => [y])\n"},
		{"fold_empty_seed", "def use() -> list[int]:\n    return [1] |> fold([], (a, x) => [x])\n"},
		{"fold_empty_map", "import std.fp as fp\ndef use() -> map[str, int]:\n    return fp.fold([1], {}, (a, x) => {\"key\": x})\n"},
		{"fold_empty_append", "def use() -> list[int]:\n    return [1] |> fold([], (a, x) => a.append(x))\n"},
		{"fold_empty_step", "def use() -> list[int]:\n    return [1] |> fold([1], (a, x) => [])\n"},
		{"filter_ok_fold", "def main() -> int:\n    return [Err(\"bad\"), Ok(1)] |> filter_ok() |> fold(0, (a, x) => x)\n"},
		{"filter_some_fold", "import std.fp as fp\ndef main() -> int:\n    return fp.filter_ok([None, Some(1)]) |> fold(0, (a, x) => x)\n"},
		{"fold_then", "import std.fp as fp\ndef main() -> int:\n    return fp.fold([1], Some(1), (a, x) => a) |> and_then(y => Some(y)) |> unwrap_or(0)\n"},
		{"fold_typed_fn", "def use(f: fn() -> int) -> fn() -> int:\n    return [1] |> fold(f, (a, x) => () => x)\n"},
		{"fold_fn", "def use() -> int:\n    f = [1] |> fold(() => 0, (a, x) => () => x)\n    return f()\n"},
		{"fold_stable_fn", "def use() -> Option[int]:\n    f = [1, 2] |> fold(() => None, (a, x) => () => Some(a() |> unwrap_or(x)))\n    return f()\n"},
		{"then_default", "def main() -> int:\n    return Some(1) |> and_then(x => Some(x)) |> unwrap_or(0)\n"},
		{"then_empty_error", "def use(r: Result[int, list[int]]) -> Result[int, list[int]]:\n    return r |> and_then(x => Err([]))\n"},
		{"typed_reassignment", "def use() -> list[str]:\n    v: Option[list[str]] = Some([])\n    v = Some([\"text\"])\n    return v |> unwrap_or([])\n"},
		{"empty_list_default", "def use(xs: Option[list[int]]) -> list[int]:\n    return xs |> unwrap_or([])\n"},
		{"nested_option_lists", "def use() -> list[list[Option[int]]]:\n    return [Some([None]), Some([Some(1)])] |> map(x => (x |> unwrap_or([Some(2)])))\n"},
		{"nested_option_maps", "def use() -> list[map[str, Option[int]]]:\n    return [Some({\"k\": Some(1)}), Some({\"k\": None})] |> map(x => (x |> unwrap_or({})))\n"},
		{"empty_map_default", "import std.fp as fp\ndef use(xs: Option[map[int, str]]) -> map[int, str]:\n    return fp.unwrap_or(xs, {})\n"},
		{"then_result", "import std.fp as fp\ndef use(r: Result[int, str]) -> Result[str, str]:\n    return fp.and_then(r, x => Ok(str(x)))\n"},
		{"map_callback_try", "def use(f: fn(int) -> Result[int, str]) -> list[Result[int, str]]:\n    return [Ok(1)] |> map(x => f(x?))\n"},
		{"typed_pipe_extra", "def use(f: fn(int, str) -> int) -> int:\n    return 1 |> f(\"a\")\n"},
		{"typed_pipe_nested", "def use(f: fn(Result[int, str]) -> int, n: Result[int, str]) -> int:\n    return n |> f\n"},
		{"typed_map", "def use(f: fn(int) -> str) -> list[str]:\n    return [1] |> map(f)\n"},
		{"callback_alias", "def main() -> int:\n    f = () => 7\n    g = f\n    return g()\n"},
		{"stored_callback", "def main() -> int:\n    fs = [() => 7]\n    f = fs[0]\n    return f()\n"},
		{"stored_unary", "def main() -> int:\n    fs = [x => 7]\n    f = fs[0]\n    return f(1)\n"},
		{"stored_options", "def main() -> int:\n    fs = [() => Some(7), () => None]\n    f = fs[0]\n    print(f())\n    return 0\n"},
		{"stored_find", `import std.fp as fp
def use() -> Option[int]:
    fs = [() => ([1] |> fp.find(x => True)), () => Some(1)]
    f = fs[0]
    return f()
`},
		{"stored_results", "def main() -> int:\n    fs = [() => Ok(1), () => Err(\"bad\")]\n    f = fs[0]\n    print(f())\n    return 0\n"},
		{"match_fresh_containers", `def values(flag: bool) -> list[int]:
    return match flag:
        True -> []
        False -> [1]
def table(flag: bool) -> map[str, int]:
    return match flag:
        True -> {"x": 1}
        False -> {}
`},
		{"match_qualified_view", `import std.bytes as b
def choose(x: b.ByteView, flag: bool) -> b.ByteView:
    return match flag:
        True -> x
        False -> b.from_str("abc")
`},
		{"match_complementary_results", `def choose(x: bool) -> Result[int, str]:
    return match x:
        True -> Ok(1)
        False -> Err("bad")
`},
		{"match_default_callback", `import std.fp as fp
def use(f: fn() -> int) -> int:
    g = match Some(1):
        Some(x) -> f
        None -> fp.unwrap_or(Some(f), f)
    return g()
`},
		{"piped_default_callback", `def use() -> int:
    g = Some(() => 1) |> unwrap_or(() => 2)
    return g()
`},
		{"stored_match", `def main() -> int:
    f = match Some(1):
        Some(x) -> () => 1
        None -> () => 2
    fs = [f]
    g = fs[0]
    return g()
`},
		{"void_callback", "def use(f: fn(int)):\n    f(1)\ndef apply(g: fn(int) -> void):\n    use(g)\n"},
		{"map_workflow_try", `workflow W(n: int) -> Result[int, str]:
    start -> Finish
    step Finish -> done:
        return Ok(n)
def main() -> int:
    print([1] |> map(x => Ok(run_workflow W(x)?)))
    return 0
`},
		{"pipe_user_call", "def inc(x: int) -> int:\n    return x + 1\ndef add(x: int, y: int) -> int:\n    return x + y\ndef main() -> int:\n    a: int = 1 |> inc()\n    b: int = a |> inc\n    return b |> add(2)\n"},
		{"fs_write_atomic_int", "import std.fs as fs\ndef main() -> Result[int, str]:\n    return fs.write_atomic(\"a.txt\", \"hi\")\n"},
		{"gather_int_futures", "import std.concurrent as conc\nimport std.requests as req\ndef work(x: int) -> int:\n    return x\ndef main() -> list[int]:\n    pool = conc.ThreadPool(1, 4)\n    f = pool.submit(() => work(1))\n    res: list[int] = req.gather([f])\n    pool.shutdown()\n    return res\n"},
	}
	for _, tc := range posCases {
		posPath := filepath.Join(tmp, "pos_"+tc.name+".anm")
		if err := os.WriteFile(posPath, []byte(tc.src), 0644); err != nil {
			t.Fatalf("write %s: %v", posPath, err)
		}
		prog, err := loader.Load(posPath)
		if err != nil {
			t.Fatalf("Go loader failed on pos case %s: %v", tc.name, err)
		}
		if _, err := sema.Check(prog); err != nil {
			t.Fatalf("Go sema failed on pos case %s: %v", tc.name, err)
		}
		if out, err := exec.Command(cliBin, "--check", posPath).CombinedOutput(); err != nil {
			t.Fatalf("selfhost sema failed on pos case %s: %v\n%s", tc.name, err, string(out))
		}
	}

	// 7. Sema positive parity across ALL examples/*.anm and selfhost/*.anm.
	var allFiles []string
	for _, pattern := range []string{"../examples/*.anm", "../selfhost/*.anm"} {
		matches, err := filepath.Glob(pattern)
		if err != nil {
			t.Fatalf("Glob(%s): %v", pattern, err)
		}
		allFiles = append(allFiles, matches...)
	}
	sort.Strings(allFiles)
	if len(allFiles) < 23 {
		t.Fatalf("expected at least 23 .anm files, got %d", len(allFiles))
	}
	for _, f := range allFiles {
		abs, _ := filepath.Abs(f)
		prog, err := loader.Load(abs)
		if err != nil {
			t.Fatalf("Go loader failed on %s: %v", f, err)
		}
		if _, err := sema.Check(prog); err != nil {
			t.Fatalf("Go sema failed on %s: %v", f, err)
		}
		out, err := exec.Command(cliBin, "--check", abs).CombinedOutput()
		if err != nil {
			t.Fatalf("selfhost sema failed on %s: %v\n%s", f, err, string(out))
		}
		if !strings.HasPrefix(strings.TrimSpace(string(out)), "OK ") {
			t.Fatalf("unexpected selfhost sema output on %s: %s", f, string(out))
		}
	}

	// 8. Sema negative parity: both Go sema and selfhost sema must reject invalid programs.
	negCases := []struct {
		name string
		src  string
	}{
		{"socket_port_pipeline", `import std.socket as net
def bad(s: net.TcpListener) -> int:
    return 1 |> s.port()
`},
		{"entity_socket_port", `entity UdpSocket:
    x: int
type PortValue = Wrapped(n: int) | Empty
def bad(s: UdpSocket) -> PortValue:
    return Wrapped(s.port())
`},
		{"entity_listener_argument", `import std.socket as net
entity TcpListener:
    x: int
def port_of(s: net.TcpListener) -> int:
    return s.port()
def bad(s: TcpListener) -> int:
    return port_of(s)
`},
		{"socket_port_wrong_payload", `import std.socket as sock
type PortValue = Wrapped(n: bool) | Empty
def udp(s: sock.UdpSocket) -> PortValue:
    return Wrapped(s.port())
`},
		{"imported_payload", "import \"./adt_mod.anm\" as m\ndef bad() -> int:\n    c = m.Rgb(\"red\")\n    return 0\n"},
		{"variant_field_type", "type Choice = A | B\ntype Outer = Wrapped(v: Choice) | Other\ndef bad() -> Outer:\n    return Wrapped(42)\n"},
		{"variant_second_field", "type Pair = Both(x: int, y: bool) | Empty\ndef bad() -> Pair:\n    return Both(0, 1)\n"},
		{"variant_bare", "type Choice = Single(n: int) | Empty\ndef bad() -> Choice:\n    return Single\n"},
		{"variant_pipeline", "type Shape = Circle(n: int) | Empty\ndef bad() -> Shape:\n    return 1 |> Circle()\n"},
		{"variant_bare_pipeline", "type Shape = Circle(n: int) | Empty\ndef bad() -> Shape:\n    return 1 |> Circle\n"},
		{"option_pipeline", "def bad() -> Option[int]:\n    return 1 |> Some()\n"},
		{"undefined_ident", "def f() -> int:\n    return ghost\n"},
		{"typed_pipe_arity", "def use(f: fn(int, int) -> int) -> int:\n    return 1 |> f\n"},
		{"then_mixed_errors", "def use(r: Result[int, str]) -> int:\n    return r |> and_then(x => Err(1)) |> unwrap_or(0)\n"},
		{"then_wrong_error", "def use(r: Result[int, list[int]]) -> Result[int, list[int]]:\n    return r |> and_then(x => Err([\"x\"]))\n"},
		{"filled_empty_payload", "def use() -> list[int]:\n    v = Some([])\n    v = Some([\"text\"])\n    return v |> unwrap_or([1])\n"},
		{"filled_empty_map", "def use() -> map[int, int]:\n    r = Ok({})\n    r = Ok({1: \"text\"})\n    return r |> unwrap_or({1: 2})\n"},
		{"wrong_empty_default", "def use(xs: Option[map[int, str]]) -> map[int, str]:\n    return xs |> unwrap_or([])\n"},
		{"wrong_nested_default", "def use() -> list[list[Option[int]]]:\n    return [Some([None]), Some([Some(1)])] |> map(x => (x |> unwrap_or([Some(\"bad\")])))\n"},
		{"flat_find_type", "def main() -> int:\n    return [1] |> flat_map(x => [\"a\"]) |> find(y => True) |> unwrap_or(0)\n"},
		{"fold_wrong_acc", "def main() -> int:\n    return [1] |> fold(0, (a, x) => \"s\")\n"},
		{"fold_wrong_fn", "def use(f: fn() -> int) -> fn() -> int:\n    return [1] |> fold(f, (a, x) => () => \"x\")\n"},
		{"fold_unstable_fn", "def use() -> Option[int]:\n    f = [1, 2] |> fold(() => None, (a, x) => () => Some(len(a() |> unwrap_or(\"s\"))))\n    return f()\n"},
		{"fold_wrong_fn_arity", "def use(f: fn() -> int) -> fn() -> int:\n    return [1] |> fold(f, (a, x) => y => x)\n"},
		{"fold_wrong_key", "def use() -> map[int, int]:\n    return [1] |> fold({}, (a, x) => {1: x})\n"},
		{"filter_ok_wrong_acc", "def main() -> int:\n    return [Ok(\"x\")] |> filter_ok() |> fold(0, (a, x) => x)\n"},
		{"stored_callback_arity", "def main() -> int:\n    fs = [() => 7]\n    f = fs[0]\n    return f(1)\n"},
		{"wrong_default_callback", `import std.fp as fp
def use(f: fn() -> int, h: fn() -> str) -> int:
    g = fp.unwrap_or(Some(f), h)
    return g()
`},
		{"mixed_match_values", `def choose(x: bool) -> int:
    y = match x:
        True -> True
        False -> 42
    match y:
        True -> return 1
        False -> return 0
`},
		{"mixed_match_callback", `def main() -> int:
    f = match Some(1):
        Some(x) -> () => 1
        None -> "str"
    return f()
`},
		{"stored_callback_return", "def main() -> int:\n    fs = [() => \"s\"]\n    f = fs[0]\n    return f()\n"},
		{"stored_callback_subtract", "def main() -> int:\n    fs = [x => x - 1]\n    f = fs[0]\n    return f(\"a\")\n"},
		{"stored_mixed_options", "def use() -> Option[int]:\n    fs = [() => None, () => Some(1), () => Some(\"x\")]\n    f = fs[2]\n    return f()\n"},
		{"stored_mixed_find", `import std.fp as fp
def use() -> Option[int]:
    fs = [() => fp.find(["a"], x => True), () => Some(1)]
    f = fs[0]
    return f()
`},
		{"typed_pipe_type", "def use(f: fn(str) -> int) -> int:\n    return 1 |> f\n"},
		{"typed_pipe_no_params", "def use(f: fn() -> int) -> int:\n    return 1 |> f()\n"},
		{"typed_call_type", "def use(f: fn(int) -> int) -> int:\n    return f(\"x\")\n"},
		{"typed_map_type", "def use(f: fn(str) -> int) -> list[int]:\n    return [1] |> map(f)\n"},
		{"annotated_pipe_type", "def main() -> int:\n    f: fn(str) -> str = x => x\n    print(1 |> f)\n    return 0\n"},
		{"reassigned_mapper", "def main() -> int:\n    mapper = x => x\n    mapper = x => \"a\"\n    return [1] |> map(mapper) |> sum()\n"},
		{"shadowed_capture_sum", "def main() -> int:\n    x = \"s\"\n    get = () => x\n    return [1] |> map(x => get()) |> sum()\n"},
		{"non_value_callback", "def pair(x: int, y: int) -> int:\n    return x\ndef main() -> int:\n    return [1] |> map(pair) |> sum()\n"},
		{"undefined_func", "def f() -> int:\n    return nope(1)\n"},
		{"wrong_arity", "def g(x: int) -> int:\n    return x\ndef f() -> int:\n    return g(1, 2)\n"},
		{"missing_mut", "entity Box:\n    v: int\ndef bump(mut b: Box) -> int:\n    return b.v\ndef f() -> int:\n    b = Box(v=1)\n    return bump(b)\n"},
		{"extra_mut", "entity Box:\n    v: int\ndef peek(b: Box) -> int:\n    return b.v\ndef f() -> int:\n    b = Box(v=1)\n    return peek(mut b)\n"},
		{"arg_type_mismatch", "def g(x: int) -> int:\n    return x\ndef f() -> int:\n    return g(\"hi\")\n"},
		{"return_type_mismatch", "def f() -> int:\n    return \"bad\"\n"},
		{"void_returns_value", "def main():\n    print(\"hi\")\n    return 0\n"},
		{"void_returns_string", "def f():\n    return \"bad\"\n"},
		{"bare_return_in_int_func", "def f(x: int) -> int:\n    if x > 0:\n        return\n    return 1\n"},
		{"if_cond_not_bool", "def f() -> int:\n    if 42:\n        return 1\n    return 0\n"},
		{"unknown_field", "entity Pt:\n    x: int\ndef f() -> int:\n    p = Pt(x=1)\n    return p.y\n"},
		{"duplicate_func", "def f() -> int:\n    return 1\ndef f() -> int:\n    return 2\n"},
		{"named_arg_unknown", "def g(a: int, b: str) -> int:\n    return a\ndef f() -> int:\n    return g(a=1, c=\"x\")\n"},
		{"named_arg_type_mismatch", "def g(a: int, b: str) -> int:\n    return a\ndef f() -> int:\n    return g(b=1, a=\"x\")\n"},
		{"pipe_wrong_type", "def inc(x: int) -> int:\n    return x + 1\ndef f() -> int:\n    return \"bad\" |> inc()\n"},
		{"pipe_bare_wrong_type", "def inc(x: int) -> int:\n    return x + 1\ndef f() -> int:\n    return \"bad\" |> inc\n"},
		{"fs_write_atomic_void", "import std.fs as fs\ndef f() -> Result[void, str]:\n    return fs.write_atomic(\"a.txt\", \"hi\")\n"},
		{"entity_ctor_missing_field", "entity Pt:\n    x: int\n    y: int\ndef f() -> Pt:\n    return Pt(x=1)\n"},
		{"entity_ctor_unknown_field", "entity Pt:\n    x: int\ndef f() -> Pt:\n    return Pt(x=1, z=2)\n"},
		{"entity_ctor_wrong_type", "entity Pt:\n    x: int\ndef f() -> Pt:\n    return Pt(x=\"bad\")\n"},
		{"option_payload_mismatch", "def f() -> Option[int]:\n    return Some(\"bad\")\n"},
		{"result_payload_mismatch", "def f() -> Result[int, str]:\n    return Ok(\"bad\")\n"},
	}
	for _, tc := range negCases {
		negPath := filepath.Join(tmp, "neg_"+tc.name+".anm")
		if err := os.WriteFile(negPath, []byte(tc.src), 0644); err != nil {
			t.Fatalf("write %s: %v", negPath, err)
		}
		prog, err := loader.Load(negPath)
		if err != nil {
			t.Fatalf("Go loader unexpectedly failed on neg case %s: %v", tc.name, err)
		}
		if _, err := sema.Check(prog); err == nil {
			t.Fatalf("expected Go sema to reject %s", tc.name)
		}
		out, err := exec.Command(cliBin, "--check", negPath).CombinedOutput()
		if err == nil {
			t.Fatalf("expected selfhost sema to reject %s, got:\n%s", tc.name, string(out))
		}
	}
}
