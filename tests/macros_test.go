package tests

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/playground"
)

const macroDerives = `import std.json as json
import std.csv as csv
import std.argparse as ap

macro Json($T, *$fields):
    def ident!(json_, $T)(item: $T) -> str:
        return json.encode(item)

macro Csv($T, *$fields):
    def ident!(csv_, $T)(item: $T) -> Result[str, str]:
        row: list[str] = []
        each $fields:
            row = row.append(str(item.$0))
        return csv.write([row])

macro Args($T, *$fields):
    def ident!(args_, $T)() -> list[ap.Spec]:
        specs = [ap.flag("verbose", "v", "Log details")]
        each $fields:
            specs = specs.append(ap.required(stringify!($0), "", stringify!($1)))
        return specs

@derive(Json, Csv, Args)
entity Order:
    id: str
    cents: int
    invariant: cents >= 0

macro logged($fn, $message, $body):
    print(stringify!($fn), $message)
    $body

@logged("start")
def show(cents: int) -> int:
    requires: cents > 0
    ensures: result == 0
    item = Order("a,b", cents)
    print(json_Order(item))
    print(csv_Order(item))
    print(len(args_Order()))
    return 0

def main() -> int:
    return show(700)
`

func TestMacroDerives(t *testing.T) {
	want := "show start\n{\"cents\":700,\"id\":\"a,b\"}\nOk(\"a,b\",700\r\n)\n3\n"
	runOnBothBackends(t, "derives", macroDerives, want)
	r := playground.Execute(playground.Request{Action: "run", Source: macroDerives})
	if !r.OK || r.Stdout != want {
		t.Fatal(r)
	}
	for _, change := range [][2]string{{"700", "0"}, {"result == 0", "result == 1"}, {"cents >= 0", "cents < 0"}, {"    $body", "    return 0"}} {
		code := strings.Replace(macroDerives, change[0], change[1], 1)
		r := playground.Execute(playground.Request{Action: "run", Source: code})
		if r.OK || r.Stdout != "" {
			t.Errorf("accepted %q: %+v", change, r)
		}
	}
}

func TestMacroCLIConfig(t *testing.T) {
	dir := t.TempDir()
	cli := buildCLI(t, dir)
	src := `macro limit() = cfg!(broken, 0, 2)
def main() -> int:
    print(10 / limit!())
    return 0
`
	path := filepath.Join(dir, "cfg.anm")
	if err := os.WriteFile(path, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(cli, "expand", path).CombinedOutput()
	if err != nil || !strings.Contains(string(out), "10 / 2") {
		t.Fatalf("expand: %s %v", out, err)
	}
	if _, err := loader.LoadSource(path, string(out)); err != nil {
		t.Fatal(err)
	}
	for _, cmd := range []string{"check", "run", "build"} {
		c := exec.Command(cli, cmd, "--cfg", "broken", path)
		c.Dir = dir
		if out, err := c.CombinedOutput(); err == nil || !strings.Contains(string(out), "SPARK") {
			t.Fatalf("%s: %s %v", cmd, out, err)
		}
	}
	invalid := strings.Replace(src, "broken, 0", "broken, undefined_name", 1)
	if err := os.WriteFile(path, []byte(invalid), 0644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cli, "check", "--json", "--cfg", "broken", path).CombinedOutput(); err == nil || !strings.Contains(string(out), "undefined_name") {
		t.Fatalf("JSON diagnostics lost selected configuration: %s %v", out, err)
	}
}

const macroProcedure = `macro def default_value(t: Syntax) -> Syntax:
    if t.text == "int":
        return quote!(42)
    return quote!(0)
macro Number() = int[0..42]
macro present($v) = Some($v)
macro select((left, $a, $b)) = $a
macro select((right, $a, $b)) = $b
def main() -> int:
    x: Number!() = default_value!(int)
    match Some(x):
        present!(value) -> print(value, select!((right, 99, default_value!(str))))
        None -> print(0)
    return 0
`

func TestMacroProcedures(t *testing.T) {
	runOnBothBackends(t, "procedure", macroProcedure, "42 0\n")
	for _, body := range []string{
		`return fs.read_text("file")`, `return cli.args()`, `return socket.connect("host", 1)`,
		`return 10 / 0`, `return quote!($missing)`, `while True:`, `return default_value(t)`,
	} {
		src := strings.Replace(macroProcedure, "return quote!(42)", body, 1)
		src = strings.ReplaceAll(src, "default_value!(int)", "default_value!(str)")
		if _, err := loader.ParseSingle("procedure.anm", src); err == nil {
			t.Errorf("accepted unverified branch %q", body)
		}
	}
}

const macroWorkflow = `macro pipeline($kind, $node):
    $kind Pipeline() -> int:
        verify: sound, 1_safe
        start -> prepare:
            prepare = 42
        step prepare -> 准备:
            x = prepare
        $node 准备 -> finish:
            finish = x
        step finish -> done:
            return finish
pipeline!(workflow, step)
def main() -> int:
    print(run_workflow Pipeline())
    return 0
`

func TestMacroWorkflowScope(t *testing.T) {
	runOnBothBackends(t, "macro_workflow", macroWorkflow, "42\n")
}

func TestMacroModels(t *testing.T) {
	data, err := os.ReadFile("../examples/macros/orders.anm")
	if err != nil {
		t.Fatal(err)
	}
	src := string(data)
	runOnBothBackends(t, "macro_orders", src, "700 True\n")
	check := func(src string) playground.Response {
		return playground.Execute(playground.Request{Action: "run", Source: src})
	}
	valid := check(src)
	if !valid.OK || valid.Stdout != "700 True\n" || len(valid.Kernels) != 5 {
		t.Fatal(valid)
	}
	for i, change := range [][2]string{
		{"return $2", "return $1"},
		{"sync Ledger.reserve", "sync Ledger.post"},
		{"release $lock", ""},
		{"a != b", "a == b"},
		{"self.credits == 0", "self.credits < 2"},
	} {
		r := check(strings.Replace(src, change[0], change[1], 1))
		if r.OK || r.Stdout != "" || r.Stage != "verify" || len(r.Kernels) != 5 || r.Kernels[i].Status != "failed" {
			t.Errorf("%q: %s %v %s", change, r.Stage, r.Kernels, r.Stderr)
		}
	}
}
