package lint

import (
	"testing"

	"github.com/xiongnemo/anima/internal/ast"
)

func hasCode(findings []Finding, code string) bool {
	for _, f := range findings {
		if f.Code == code {
			return true
		}
	}
	return false
}

func TestLintRules(t *testing.T) {
	tests := []struct {
		name     string
		src      string
		wantCode string
		absent   string
	}{
		{
			name: "W001 unused import",
			src: `import std.io as io

def main() -> int:
    return 0
`,
			wantCode: "W001",
		},
		{
			name: "W001 used import is clean",
			src: `import std.io as io

def main() -> int:
    io.write("hi")
    return 0
`,
			absent: "W001",
		},
		{
			name: "W002 unused local variable",
			src: `def main() -> int:
    unused_val = 42
    return 0
`,
			wantCode: "W002",
		},
		{
			name: "W002 underscore local is ignored",
			src: `def main() -> int:
    _ignored = 42
    return 0
`,
			absent: "W002",
		},
		{
			name: "W003 unused parameter",
			src: `def helper(x: int, y: int) -> int:
    return x

def main() -> int:
    return helper(1, 2)
`,
			wantCode: "W003",
		},
		{
			name: "W004 unused function in main file",
			src: `def orphan(x: int) -> int:
    return x

def main() -> int:
    return 0
`,
			wantCode: "W004",
		},
		{
			name: "W004 library file without main does not warn",
			src: `def exported_helper(x: int) -> int:
    return x
`,
			absent: "W004",
		},
		{
			name: "W005 dead code after return",
			src: `def main() -> int:
    return 0
    print("never")
`,
			wantCode: "W005",
		},
		{
			name: "W006 shadowed variable in for loop",
			src: `def sum_list(x: int, xs: list[int]) -> int:
    acc = x
    for x in xs:
        acc = acc + x
    return acc

def main() -> int:
    return sum_list(0, [1, 2])
`,
			wantCode: "W006",
		},
		{
			name: "W007 redundant bool comparison",
			src: `def check(flag: bool) -> bool:
    return flag == True

def main() -> int:
    if check(True):
        return 0
    return 1
`,
			wantCode: "W007",
		},
		{
			name: "W008 redundant if returning bool literals",
			src: `def is_pos(n: int) -> bool:
    if n > 0:
        return True
    else:
        return False

def main() -> int:
    if is_pos(1):
        return 0
    return 1
`,
			wantCode: "W008",
		},
		{
			name: "W009 self assignment",
			src: `def main() -> int:
    x = 1
    x = x
    return x
`,
			wantCode: "W009",
		},
		{
			name: "W010 unverified machine without system",
			src: `machine Unchecked:
    state Idle:
        on go -> Done
    state Done:
        on reset -> Idle

def main() -> int:
    return 0
`,
			wantCode: "W010",
		},
		{
			name: "W011 naming convention entity and func",
			src: `entity badEntity:
    x: int

def badFunc(e: badEntity) -> int:
    return e.x

def main() -> int:
    return badFunc(badEntity(x=1))
`,
			wantCode: "W011",
		},
		{
			name: "W001 qualified run_workflow and variant pattern credit import",
			src: `import "./flows.anm" as fl
import "./types.anm" as ty

def run_one(v: int) -> int:
    res = run_workflow fl.Job(v)
    match res:
        ty.Done(n) -> return n
        _ -> return 0
`,
			absent: "W001",
		},
		{
			name: "W003 lambda parameter does not credit unused outer parameter",
			src: `def f(x: int, xs: list[int]) -> list[int]:
    return xs |> map((x) => x + 1)
`,
			wantCode: "W003",
		},
		{
			name: "W001 local variable does not credit unused same-named import",
			src: `import std.io as io

def main() -> int:
    io = 42
    return io
`,
			wantCode: "W001",
		},
		{
			name: "W002 unused local in one branch not hidden by read in sibling branch",
			src: `def f(flag: bool) -> int:
    if flag:
        tmp = 1
        return 0
    else:
        tmp = 2
        return tmp
`,
			wantCode: "W002",
		},
		{
			name: "W004 unused self-recursive helper is still reported",
			src: `def dead_rec(n: int) -> int:
    if n <= 0:
        return 0
    return dead_rec(n - 1)

def main() -> int:
    return 0
`,
			wantCode: "W004",
		},
		{
			name: "W002 local read only by ensures postcondition is not unused",
			src: `def f(x: int) -> int:
    ensures: y == x + 1
    y = x + 1
    return x + 1
`,
			absent: "W002",
		},
		{
			name: "W002 ensures result does not credit unused local named result",
			src: `def f(x: int) -> int:
    ensures: result == x + 1
    result = 999
    return x + 1
`,
			wantCode: "W002",
		},
		{
			name: "W003 ensures old(result) credits parameter named result",
			src: `def f(result: int) -> int:
    ensures: result == old(result) or result == 0
    return 0
`,
			absent: "W003",
		},
		{
			name: "W001 import alias colliding with enclosing function name is still credited",
			src: `import std.io as io

def io() -> int:
    io.write("hi")
    return 0

def main() -> int:
    return io()
`,
			absent: "W001",
		},
		{
			name: "W003 qualified workflow/variant import alias does not hide unused parameter",
			src: `import "./flows.anm" as fl

def f(fl: int) -> int:
    return run_workflow fl.Job(1)
`,
			wantCode: "W003",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			findings, err := AnalyzeSource("test.anm", tc.src)
			if err != nil {
				t.Fatalf("AnalyzeSource failed: %v", err)
			}
			if tc.wantCode != "" && !hasCode(findings, tc.wantCode) {
				t.Errorf("expected finding %s, got %+v", tc.wantCode, findings)
			}
			if tc.absent != "" && hasCode(findings, tc.absent) {
				t.Errorf("did not expect finding %s, got %+v", tc.absent, findings)
			}
		})
	}
}

func TestW002SideEffectAdvice(t *testing.T) {
	findings, err := AnalyzeSource("test.anm", `def side() -> int:
    return 1

def main() -> int:
    res = side()
    return 0
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range findings {
		if f.Code == "W002" {
			if f.Fix == "" || f.Fix == "prefix with '_' (e.g. _res) or remove the assignment" {
				t.Fatalf("expected side-effect-safe fix advice, got %q", f.Fix)
			}
			return
		}
	}
	t.Fatalf("expected W002 finding, got %+v", findings)
}

func TestW001SystemInstanceQualifiedImport(t *testing.T) {
	prog := &ast.Program{
		Decls: []ast.Decl{
			&ast.ImportDecl{Path: "./machines.anm", Alias: "m", Span: ast.Span{Line: 1, Col: 1}},
			&ast.SystemDecl{
				Name: "Sys",
				Span: ast.Span{Line: 3, Col: 1},
				Instances: []ast.InstanceDecl{
					{Name: "p", TypeName: "m.Worker", Span: ast.Span{Line: 5, Col: 9}},
				},
			},
		},
	}
	for _, f := range Analyze(prog) {
		if f.Code == "W001" {
			t.Fatalf("unexpected W001 for import used by system instance: %+v", f)
		}
	}
}
