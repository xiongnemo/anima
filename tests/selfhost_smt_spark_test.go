package tests

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/native"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/smt"
	"github.com/xiongnemo/anima/internal/verify/spark"
)

func goSMTStatus(f smt.BoolExpr) string {
	res := smt.CheckSat(smt.And(f, smt.Int64Pins()))
	switch res.Status {
	case smt.StatusSat:
		return "SAT"
	case smt.StatusUnsat:
		return "UNSAT"
	default:
		return "UNKNOWN"
	}
}

func goSMTSuiteExpected() map[string]string {
	x := smt.Var("x")
	y := smt.Var("y")
	z := smt.Var("z")
	a := smt.Var("a")
	b := smt.Var("b")
	return map[string]string{
		"oct_sat": goSMTStatus(smt.And(
			smt.Ge(x, smt.Const(0)),
			smt.Le(x, smt.Const(10)),
			smt.Eq(y, x.Add(smt.Const(1))),
		)),
		"oct_unsat": goSMTStatus(smt.And(
			smt.Ge(x, smt.Const(5)),
			smt.Le(x, smt.Const(4)),
		)),
		"oct_trans_unsat": goSMTStatus(smt.And(
			smt.Lt(x, y),
			smt.Lt(y, z),
			smt.Le(z, x),
		)),
		"lia_parity_unsat": goSMTStatus(smt.Eq(x.Scale(2), smt.Const(1))),
		"lia_2x_2y_3_unsat": goSMTStatus(smt.Eq(
			x.Scale(2).Add(y.Scale(2)),
			smt.Const(3),
		)),
		"lia_2x_3y_7_sat": goSMTStatus(smt.And(
			smt.Eq(x.Scale(2).Add(y.Scale(3)), smt.Const(7)),
			smt.Ge(x, smt.Const(0)),
			smt.Ge(y, smt.Const(0)),
		)),
		"cdcl_lia_unsat": goSMTStatus(smt.And(
			smt.Or(smt.Gt(x, smt.Const(0)), smt.Gt(y, smt.Const(0))),
			smt.Le(x, smt.Const(0)),
			smt.Le(y, smt.Const(0)),
		)),
		"cdcl_lia_sat": goSMTStatus(smt.And(
			smt.Or(smt.Ge(x, smt.Const(10)), smt.Le(x, smt.Const(-10))),
			smt.Neq(x, smt.Const(10)),
			smt.Ge(x, smt.Const(0)),
			smt.Le(x, smt.Const(12)),
		)),
		"fits_int64_safe_unsat": goSMTStatus(smt.And(
			smt.Ge(x, smt.Const(0)), smt.Le(x, smt.Const(1000)),
			smt.Ge(y, smt.Const(0)), smt.Le(y, smt.Const(1000)),
			smt.Not(smt.FitsInt64(x.Add(y))),
		)),
		"fits_int64_overflow_sat": goSMTStatus(smt.And(
			smt.FitsInt64(x),
			smt.FitsInt64(y),
			smt.Not(smt.FitsInt64(x.Add(y))),
		)),
		"implies_taut_unsat": goSMTStatus(smt.Not(
			smt.Implies(smt.Gt(x, smt.Const(5)), smt.Gt(x, smt.Const(0))),
		)),
		"disjoint_comp_unsat": goSMTStatus(smt.And(
			smt.Ge(a, smt.Const(1)), smt.Le(a, smt.Const(5)),
			smt.Eq(b.Scale(2), smt.Const(1)),
		)),
		"max_int64_negate_unsat": goSMTStatus(smt.And(
			smt.Ge(x, smt.Const(9223372036854775807)),
			smt.Not(smt.Ge(x, smt.Const(9223372036854775807))),
		)),
		"min_int64_sat": goSMTStatus(smt.And(
			smt.FitsInt64(x),
			smt.Not(smt.Ge(x, smt.Const(-9223372036854775807))),
		)),
	}
}

func goSparkPassed(t *testing.T, path string) (bool, *spark.Report) {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("go loader.Load(%s) failed: %v", path, err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("go sema.Check(%s) failed: %v", path, err)
	}
	rep := spark.Verify(info)
	return rep.Failed == 0 && rep.Unknown == 0, rep
}

func selfSparkPassed(t *testing.T, cli, path string) bool {
	t.Helper()
	out, err := exec.Command(cli, "--spark", path).CombinedOutput()
	lines := strings.Split(strings.ReplaceAll(strings.TrimSpace(string(out)), "\r\n", "\n"), "\n")
	counts := map[string]int{"PROVED": 0, "FAILED": 0, "UNKNOWN": 0}
	for _, line := range lines[1:] {
		fields := strings.Fields(line)
		if len(fields) != 3 || fields[0] != "VC" {
			t.Fatalf("invalid VC: %s", line)
		}
		if _, ok := counts[fields[1]]; !ok {
			t.Fatalf("unknown status: %s", line)
		}
		counts[fields[1]]++
	}
	want := fmt.Sprintf("SUMMARY proved=%d failed=%d unknown=%d", counts["PROVED"], counts["FAILED"], counts["UNKNOWN"])
	pass := counts["FAILED"] == 0 && counts["UNKNOWN"] == 0
	exit, rejected := err.(*exec.ExitError)
	if lines[0] != want || (pass && err != nil) || (!pass && (!rejected || exit.ExitCode() != 1)) {
		t.Fatalf("inconsistent verifier output: %v\n%s", err, out)
	}
	if !pass {
		t.Logf("%s", out)
	}
	return pass
}

func TestSelfhostSMTAndSPARKVerificationAndParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := filepath.Join(tmp, "anima")
	if runtime.GOOS == "windows" {
		animaBin += ".exe"
	}
	cmd := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, string(out))
	}

	// 1. Verify both modules with all applicable kernels.
	runAnimaCheck(t, animaBin, "selfhost/smt.anm")
	runAnimaCheck(t, animaBin, "selfhost/spark.anm")

	// 2. Compile selfhost/spark_cli.anm to a native binary via Go's native backend.
	cliSrc := filepath.Join("..", "selfhost", "spark_cli.anm")
	prog, err := loader.Load(cliSrc)
	if err != nil {
		t.Fatalf("load spark_cli.anm: %v", err)
	}
	info, serr := sema.Check(prog)
	if serr != nil {
		t.Fatalf("sema spark_cli.anm: %v", serr)
	}
	cliBin := filepath.Join(tmp, "selfhost_spark_cli")
	if runtime.GOOS == "windows" {
		cliBin += ".exe"
	}
	if err := native.BuildNative(info, cliBin, ""); err != nil {
		t.Fatalf("BuildNative spark_cli.anm: %v", err)
	}

	// 3. Compare each SMT verdict against Go internal/verify/smt.
	smtOut, err := exec.Command(cliBin, "--smt-test").CombinedOutput()
	if err != nil {
		t.Fatalf("spark_cli --smt-test failed: %v\n%s", err, string(smtOut))
	}
	expectedSMT := goSMTSuiteExpected()
	seenSMT := map[string]bool{}
	for _, line := range strings.Split(strings.TrimSpace(string(smtOut)), "\n") {
		fields := strings.Fields(line)
		if len(fields) != 3 || fields[0] != "SMT_CASE" {
			t.Fatalf("invalid SMT result: %q", line)
		} else {
			name, got := fields[1], fields[2]
			if seenSMT[name] {
				t.Fatalf("duplicate SMT case %q", name)
			}
			want, ok := expectedSMT[name]
			if !ok {
				t.Errorf("unexpected SMT case %q", name)
				continue
			}
			seenSMT[name] = true
			if got != want {
				t.Errorf("SMT parity mismatch for %s: selfhost=%s, go=%s", name, got, want)
			}
		}
	}
	if len(seenSMT) != len(expectedSMT) {
		t.Fatalf("expected %d SMT cases, got %d\n%s", len(expectedSMT), len(seenSMT), string(smtOut))
	}

	// 4. Differential SPARK parity across positive & negative Anima programs.
	cases := []struct {
		name     string
		wantPass bool
		src      string
	}{
		{
			name: "neg_extrema_other_branch",
			src: `def test(x: int) -> int:
    if x < 9223372036854775807:
        return max(x + 1, 0)
    return 1 / (x - 9223372036854775807)
`,
		},
		{
			name: "neg_user_map_capacity",
			src: `def map(xs: list[int]) -> list[int]:
    return [1, 2]
def test() -> int:
    xs: list[int, cap=1] = [1] |> map()
    return 0
`,
		},
		{
			name:     "pos_nested_variant_returns",
			wantPass: true,
			src: `type Choice = Pair(a: int, b: int) | Empty
type Outer = Wrapped(v: Choice) | Other
def pick(x: Outer) -> int:
    match x:
        Wrapped(v) ->
            match v:
                Pair(a, b) -> return a
                Empty -> return 0
        Other -> return 1
`,
		},
		{
			name:     "pos_exhaustive_patterns",
			wantPass: true,
			src: `type Choice = A | B
type Outer = Wrapped(v: Choice, flag: bool) | Other
def pick(x: Outer) -> int:
    match x:
        Wrapped(A, _) -> return 0
        Wrapped(B, True) -> return 1
        Wrapped(B, False) -> return 2
        Other -> return 3
def boolean(x: bool) -> int:
    match x:
        True -> return 1
        False -> return 0
def ranged(x: int[0..10]) -> int:
    match x:
        0..5 -> return 0
        6..10 -> return 1
def nested(x: Option[Choice]) -> int:
    match x:
        Some(A) -> return 1
        Some(B) -> return 2
        None -> return 0
`,
		},
		{
			name: "neg_correlated_patterns",
			src: `type Choice = A | B
type Outer = Wrapped(x: Choice, y: Choice) | Other
def pick(x: Outer) -> int:
    match x:
        Wrapped(A, A) -> return 0
        Wrapped(B, B) -> return 1
        Other -> return 2
`,
		},
		{
			name:     "pos_match_expr_guard_division",
			wantPass: true,
			src: `def pick(x: int) -> int:
    return match x:
        n if n != 0 -> 4 / n
        _ -> 0
def outer(x: int, b: bool) -> int:
    return match b:
        _ if x != 0 -> 4 / x
        _ -> 0
`,
		},
		{
			name: "neg_match_guard_on_saved_value",
			src: `def pick(x: int) -> int:
    saved = x
    x = 0
    return match saved:
        n if n != 0 -> 4 / x
        _ -> 0
`,
		},
		{
			name:     "pos_match_guard_on_saved_value",
			wantPass: true,
			src: `def pick(x: int) -> int:
    saved = x
    x = 0
    return match saved:
        n if n != 0 -> 4 / n
        _ -> 0
`,
		},
		{
			name: "neg_match_expr_guard_division",
			src: `def pick(x: int) -> int:
    return match x:
        n if n == 0 -> 4 / n
        _ -> 0
`,
		},
		{
			name: "neg_guarded_bool",
			src: `def pick(x: bool, y: bool) -> int:
    match x:
        True if y -> return 0
        False -> return 1
`,
		},
		{
			name:     "pos_match_expr_int_coverage",
			wantPass: true,
			src: `def pick(x: int[0..10]) -> int:
    return match x:
        0 -> 0
        1..10 -> 4 / x
def guarded(x: int) -> int:
    return match x:
        0 -> 0
        n if n != 0 -> 4 / n
`,
		},
		{
			name: "neg_match_expr_range_gap",
			src: `def pick(x: int[0..10]) -> int:
    return match x:
        0 -> 0
        2..10 -> 1
`,
		},
		{
			name: "neg_range_gap",
			src: `def pick(x: int[0..10]) -> int:
    match x:
        0..4 -> return 0
        6..10 -> return 1
`,
		},
		{
			name: "neg_partial_variant_return",
			src: `type Choice = Pair(a: int, b: int) | Empty
def pick(x: Choice) -> int:
    match x:
        Pair(0, b) -> return b
        Empty -> return 0
`,
		},
		{
			name: "neg_subject_reads_before_mutation",
			src: `entity Box:
    n: int[0..1]
def clear(mut b: Box) -> int[0..0]:
    b.n = 0
    return 0
def sample(mut b: Box) -> int:
    match b.n + clear(mut b):
        0 -> return 0
    return 1 / b.n
`,
		},
		{
			name:     "pos_direct_mutating_subject",
			wantPass: true,
			src: `entity Box:
    n: int
def clear(mut b: Box) -> bool:
    b.n = 0
    return True
def sample(mut b: Box) -> int:
    match clear(mut b):
        True -> return 1
        False -> return 0
`,
		},
		{
			name: "neg_false_guard_mutates_divisor",
			src: `entity Box:
    n: int
def clear(mut b: Box) -> bool:
    b.n = 0
    return False
def sample(mut b: Box) -> int:
    match b.n:
        0 -> return 0
        _ if clear(mut b) -> return 2
    return 1 / b.n
`,
		},
		{
			name: "neg_guard_return_gap",
			src: `def guard(x: int[0..10]) -> int:
    match x:
        0 -> return 0
        n if n >= 2 -> return 1
`,
		},
		{
			name:     "pos_guard_return_coverage",
			wantPass: true,
			src: `def guard(xs: list[int]) -> int:
    match len(xs):
        0 -> return 0
        n if n >= 1 -> return 1
`,
		},
		{
			name:     "pos_verified_entity_factory_argument",
			wantPass: true,
			src: `entity Box:
    n: int
    invariant: n > 0
def make_box() -> Box:
    return Box(n=1)
def use(b: Box) -> int:
    return 1 / b.n
def sample() -> int:
    return use(make_box())
`,
		},
		{
			name: "neg_broken_entity_factory_result",
			src: `entity Box:
    n: int
    invariant: n > 0
def make_box() -> Box:
    b = Box(n=1)
    b.n = 0
    return b
`,
		},
		{
			name: "neg_invalid_entity_argument",
			src: `entity Box:
    d: int
    invariant: d > 0
def use(b: Box) -> int:
    return 1 / b.d
def test(mut b: Box) -> int:
    b.d = 0
    x = use(b)
    b.d = 1
    return x
`,
		},
		{
			name: "neg_early_return_entity_invariant",
			src: `entity Box:
    d: int
    invariant: d > 0
def fail() -> Result[int, str]:
    return Err("bad")
def test(mut b: Box) -> Result[int, str]:
    b.d = 0
    x = fail()?
    b.d = 1
    return Ok(x)
`,
		},
		{
			name: "neg_copy_stale_after_mutation",
			src: `entity Source:
    n: int
entity Box:
    n: int
    other: int
    invariant: n > 0
def reset(mut s: Source) -> int:
    s.n = 0
    return 2
def sample(mut s: Source, b: Box) -> Box:
    s.n = 1
    updated = b with {other: reset(mut s), n: s.n}
    return updated
`,
		},
		{
			name:     "pos_inline_constructor_copy",
			wantPass: true,
			src: `entity Box:
    n: int
    other: int
    invariant: n > 0
def sample() -> Box:
    updated = Box(n=1, other=0) with {other: 2}
    return updated
`,
		},
		{
			name: "neg_inline_constructor_copy",
			src: `entity Box:
    n: int
    invariant: n > 0
def sample() -> Box:
    return Box(n=1) with {n: 0}
`,
		},
		{
			name:     "pos_take_copy_capacity",
			wantPass: true,
			src: `entity Box:
    xs: list[int, cap=1]
def sample(b: Box) -> Box:
    updated = b with {xs: [1, 2] |> take(1)}
    return updated
`,
		},
		{
			name: "neg_take_copy_capacity",
			src: `entity Box:
    xs: list[int, cap=1]
def sample(b: Box) -> Box:
    return b with {xs: [1, 2] |> take(2)}
`,
		},
		{
			name: "neg_copy_capacity",
			src: `entity Box:
    xs: list[int, cap=1]
def test(b: Box) -> int:
    y = b with {xs: [1, 2]}
    return 0
`,
		},
		{
			name:     "pos_copy_capacity",
			wantPass: true,
			src: `entity Box:
    xs: list[int, cap=1]
def test(b: Box) -> int:
    y = b with {xs: [1]}
    return 0
`,
		},
		{
			name:     "pos_masked_shift_count",
			wantPass: true,
			src: `def sample(n: int) -> int:
    return 1 << (n & 31)
`,
		},
		{
			name: "neg_masked_shift_overflow",
			src: `def sample(n: int) -> int:
    return 1 << (n & 63)
`,
		},
		{
			name: "neg_shift_count",
			src: `def sample(n: int) -> int:
    return 1 >> n
`,
		},
		{
			name: "neg_shift_overflow",
			src: `def sample(n: int[0..63]) -> int:
    return 1 << n
`,
		},
		{
			name: "neg_division_overflow",
			src: `def sample(n: int) -> int:
    return n / -1
`,
		},
		{
			name: "neg_field_index",
			src: `entity Item:
    n: int[1..9]
def sample(xs: list[Item]) -> int[1..9]:
    return xs[0].n
`,
		},
		{
			name:     "pos_field_index",
			wantPass: true,
			src: `entity Item:
    n: int[1..9]
def sample(xs: list[Item]) -> int[1..9]:
    requires: len(xs) > 0
    return xs[0].n
`,
		},
		{
			name:     "neg_capacity_pipe",
			wantPass: false,
			src: `def size(xs: list[int, cap=1]) -> int[0..1]:
    return len(xs)
def sample() -> int:
    return [1, 2] |> size()
`,
		},
		{
			name:     "neg_capacity_field",
			wantPass: false,
			src: `entity Box:
    xs: list[int, cap=1]
def sample() -> Box:
    return Box(xs=[1, 2])
`,
		},
		{
			name:     "neg_try_payload",
			wantPass: false,
			src: `def zero() -> Result[int, str]:
    return Ok(0)
def port(x: int[1..9]) -> int:
    return x
def sample() -> Result[int, str]:
    return Ok(port(zero()?))
`,
		},
		{
			name:     "pos_try_payload",
			wantPass: true,
			src: `def read() -> Result[int[1..9], str]:
    return Ok(3)
def port(x: int[1..9]) -> int:
    return x
def sample() -> Result[int, str]:
    n = read()?
    return Ok(port(n))
`,
		},
		{
			name:     "pos_capacity_return",
			wantPass: true,
			src: `def make() -> list[int, cap=2]:
    return [1, 2]
def size(xs: list[int, cap=2]) -> int:
    return len(xs)
def sample() -> int:
    return size(make())
`,
		},
		{
			name:     "neg_capacity_return",
			wantPass: false,
			src: `def make() -> list[int, cap=1]:
    return [1, 2]
`,
		},
		{
			name:     "neg_alias_element",
			wantPass: false,
			src: `def bad() -> int:
    xs: list[int[1..3]] = [1]
    ys = xs
    ys[0] = 0
    return 5 / xs[0]
`,
		},
		{
			name:     "pos_result_payload",
			wantPass: true,
			src: `def read() -> Result[int[1..9], str]:
    return Ok(3)
def port(x: int[1..9]) -> int:
    return x
def sample() -> int:
    res = read()
    match res:
        Ok(x) -> return port(x)
        Err(e) -> return 0
`,
		},
		{
			name:     "neg_result_payload",
			wantPass: false,
			src: `def read() -> Result[int[1..9], str]:
    return Ok(0)
`,
		},
		{
			name:     "pos_large_coefficient",
			wantPass: true,
			src: `def scale(x: int[-9223372..9223372]) -> int:
    return x * 1000000000000
`,
		},
		{
			name:     "pos_list_capacity",
			wantPass: true,
			src: `def size(xs: list[int, cap=1]) -> int[0..1]:
    return len(xs)
def one() -> int:
    return size([1])
`,
		},
		{
			name:     "neg_list_capacity",
			wantPass: false,
			src: `def size(xs: list[int, cap=1]) -> int[0..1]:
    return len(xs)
def two() -> int:
    return size([1, 2])
`,
		},
		{
			name:     "neg_list_capacity_reassign",
			wantPass: false,
			src: `def bad() -> int:
    xs: list[int, cap=1] = [1]
    xs = xs.append(2)
    return len(xs)
`,
		},
		{
			name:     "pos_inferred_call_list",
			wantPass: true,
			src: `import std.cli as cli
def arg() -> str:
    args = cli.args()
    if len(args) > 1:
        return args[1]
    return ""
`,
		},
		{
			name:     "neg_inferred_call_list",
			wantPass: false,
			src: `import std.cli as cli
def arg() -> str:
    args = cli.args()
    return args[len(args)]
`,
		},
		{
			name:     "pos_join_bounded",
			wantPass: true,
			src: `def choose(flag: bool) -> int[1..2]:
    x = 0
    if flag:
        x = 1
    else:
        x = 2
    return x
`,
		},
		{
			name:     "neg_join_one_unsafe_arm",
			wantPass: false,
			src: `def choose(flag: bool) -> int[1..1]:
    x = 0
    if flag:
        x = 1
    else:
        x = 2
    return x
`,
		},
		{
			name:     "pos_wide_linear_sum",
			wantPass: true,
			src: `def inc(x: int, y: int[1..20]) -> int:
    requires: x <= 9223372036854775787
    return x + y
`,
		},
		{
			name:     "neg_wide_linear_sum",
			wantPass: false,
			src: `def inc(x: int, y: int[1..20]) -> int:
    requires: x <= 9223372036854775788
    return x + y
`,
		},
		{
			name:     "pos_requires_ensures_result",
			wantPass: true,
			src: `def inc(x: int[0..1000]) -> int[1..1001]:
    requires: x >= 0
    ensures: result == x + 1
    return x + 1
`,
		},
		{
			name:     "pos_type_alias_range",
			wantPass: true,
			src: `type Port = int[1..65535]
def next_port(p: Port) -> int[2..65536]:
    return p + 1
`,
		},
		{
			name:     "pos_bounded_nonlinear_mul",
			wantPass: true,
			src: `def area(w: int[0..1000], h: int[0..1000]) -> int:
    return w * h
`,
		},
		{
			name:     "pos_safe_div",
			wantPass: true,
			src: `def safe_div(a: int[0..1000], b: int[1..100]) -> int:
    requires: b > 0
    return a / b
`,
		},
		{
			name:     "pos_list_index_and_append",
			wantPass: true,
			src: `def push_and_get(xs: list[int], i: int) -> int:
    requires: i >= 0 and i < len(xs)
    ys = xs.append(42)
    return ys[i]
`,
		},
		{
			name:     "pos_map_key_guard",
			wantPass: true,
			src: `def lookup(m: map[str, int], k: str) -> int:
    if k in m:
        return m[k]
    return 0
`,
		},
		{
			name:     "pos_while_inv_and_decreases",
			wantPass: true,
			src: `def countdown(n: int[0..100]) -> int[0..100]:
    ensures: result == 0
    i = n
    while i > 0:
        invariant: i >= 0 and i <= n
        decreases: i
        i = i - 1
    return i
`,
		},
		{
			name:     "pos_recursive_decreases",
			wantPass: true,
			src: `def sum_to(n: int[0..100]) -> int:
    decreases: n
    if n == 0:
        return 0
    return sum_to(n - 1)
`,
		},
		{
			name:     "pos_entity_ctor_invariant",
			wantPass: true,
			src: `entity Account:
    balance: int[0..1000]
    limit: int[0..1000]
    invariant: balance <= limit

def open_acc(b: int[0..500]) -> Account:
    return Account(balance=b, limit=500)
`,
		},
		{
			name:     "pos_call_precondition",
			wantPass: true,
			src: `def helper(x: int[0..100]) -> int:
    requires: x >= 10
    return x

def caller(a: int[10..50]) -> int:
    return helper(a)
`,
		},
		{
			name:     "neg_failing_ensures",
			wantPass: false,
			src: `def bad_inc(x: int[0..100]) -> int:
    ensures: result > x + 1
    return x + 1
`,
		},
		{
			name:     "neg_vacuous_requires",
			wantPass: false,
			src: `def vacuous(x: int) -> int:
    requires: x > 10 and x < 5
    return x
`,
		},
		{
			name:     "neg_int64_overflow",
			wantPass: false,
			src: `def add_unbounded(a: int, b: int) -> int:
    return a + b
`,
		},
		{
			name:     "neg_div_by_zero",
			wantPass: false,
			src: `def bad_div(a: int[0..100], b: int[0..100]) -> int:
    return a / b
`,
		},
		{
			name:     "neg_list_oob",
			wantPass: false,
			src: `def bad_get(xs: list[int], i: int) -> int:
    requires: i >= 0
    return xs[i]
`,
		},
		{
			name:     "neg_loop_inv_step",
			wantPass: false,
			src: `def bad_loop(n: int[0..100]) -> int:
    i: int = 0
    while i < n:
        invariant: i == 0
        decreases: n - i
        i = i + 1
    return i
`,
		},
		{
			name:     "neg_loop_decreases",
			wantPass: false,
			src: `def bad_dec(n: int[1..100]) -> int:
    i = n
    while i > 0:
        invariant: i >= 0 and i <= n
        decreases: i
        i = i
    return i
`,
		},
		{
			name:     "neg_rec_decreases",
			wantPass: false,
			src: `def bad_rec(n: int[0..100]) -> int:
    decreases: n
    if n == 0:
        return 0
    return bad_rec(n)
`,
		},
		{
			name:     "neg_entity_invariant",
			wantPass: false,
			src: `entity Account:
    balance: int[0..1000]
    limit: int[0..1000]
    invariant: balance <= limit

def bad_acc() -> Account:
    return Account(balance=600, limit=500)
`,
		},
		{
			name:     "neg_call_requires",
			wantPass: false,
			src: `def need_pos(x: int[0..100]) -> int:
    requires: x >= 10
    return x

def bad_caller(a: int[0..50]) -> int:
    return need_pos(a)
`,
		},
		{
			name:     "neg_map_unguarded_lit_key",
			wantPass: false,
			src: `def bad_map_lit(m: map[str, int]) -> int:
    return m["missing"]
`,
		},
		{
			name:     "neg_map_self_assign_missing",
			wantPass: false,
			src: `def bad_map_self(mut m: map[str, int], k: str) -> int:
    m[k] = m[k]
    return 0
`,
		},
		{
			name:     "neg_map_stale_in_after_reassign",
			wantPass: false,
			src: `def bad_map_stale(m: map[str, int], k1: str, k2: str) -> int:
    k = k1
    if k in m:
        k = k2
        return m[k]
    return 0
`,
		},
		{
			name:     "neg_match_arm_mutates_divisor",
			wantPass: false,
			src: `def bad_match_div(x: int[0..10]) -> int:
    d: int[0..10] = 1
    match x:
        0 ->
            d = 0
        _ ->
            d = 1
    return 10 / d
`,
		},
		{
			name:     "neg_mut_call_invalidates_field",
			wantPass: false,
			src: `entity Box:
    v: int[0..10]

def zero_box(mut b: Box) -> int:
    b.v = 0
    return 0

def bad_mut_div(mut b: Box) -> int:
    requires: b.v > 0
    _ = zero_box(mut b)
    return 10 / b.v
`,
		},
		{
			name:     "neg_literal_list_oob",
			wantPass: false,
			src: `def bad_lit_idx() -> int:
    return [1, 2][2]
`,
		},
		{
			name:     "neg_list_reassign_stale_len",
			wantPass: false,
			src: `def bad_list_reassign(ys: list[int]) -> int:
    xs = [1, 2, 3]
    xs = ys
    return xs[2]
`,
		},
		{
			name:     "neg_map_write_guard_contradiction",
			wantPass: false,
			src: `def bad_map_write_div(mut m: map[str, int], k: str, z: int[0..10]) -> int:
    if not (k in m):
        m[k] = 1
        if k in m:
            return 10 / z
    return 0
`,
		},
		{
			name:     "neg_wrong_map_call_requires",
			wantPass: false,
			src: `def need_k(m: map[str, int], k: str) -> int:
    requires: k in m
    return m[k]

def bad_map_arg(m: map[str, int], m2: map[str, int], k: str) -> int:
    if k in m:
        return need_k(m2, k)
    return 0
`,
		},
		{
			name:     "pos_map_literal_initial_keys",
			wantPass: true,
			src: `def read_lit() -> int:
    m = {"a": 1, "b": 2}
    return m["a"]
`,
		},
		{
			name:     "pos_mut_call_preserves_field_range",
			wantPass: true,
			src: `entity Box:
    v: int[0..10]

def touch_box(mut b: Box) -> int:
    b.v = 5
    return 0

def safe_after_mut(mut b: Box) -> int:
    _ = touch_box(mut b)
    return b.v + 1
`,
		},
		{
			name:     "neg_old_map_membership_after_insert",
			wantPass: false,
			src: `def bad_old_in(mut m: map[str, int], k: str) -> int:
    ensures: old(k in m)
    m[k] = 1
    return 0
`,
		},
		{
			name: "neg_match_list_arm_division",
			src: `def pick(flag: bool) -> list[int]:
    return match flag:
        True -> []
        False -> [1 / 0]
`,
		},
		{
			name:     "pos_match_direct_delete",
			wantPass: true,
			src: `def drop(mut m: map[str, int]) -> int:
    match m.delete("x"):
        True -> return 1
        False -> return 0
`,
		},
		{
			name:     "pos_match_delete_keeps_other_key",
			wantPass: true,
			src: `def drop() -> int:
    m = {"x": 1, "y": 2}
    match m.delete("x"):
        True -> return m["y"]
        False -> return 0
`,
		},
		{
			name:     "pos_match_delete_keeps_guarded_key",
			wantPass: true,
			src: `def drop(mut m: map[str, int]) -> int:
    if "y" in m:
        match m.delete("x"):
            True -> return m["y"]
            False -> return 0
    return 0
`,
		},
		{
			name: "neg_match_alias_delete",
			src: `def drop() -> int:
    m = {"x": 1}
    a = m
    match a.delete("x"):
        True -> return m["x"]
        False -> return 0
`,
		},
		{
			name: "neg_match_alias_dynamic_delete",
			src: `def drop(key: str) -> int:
    m = {"x": 1}
    a = m
    match a.delete(key):
        True -> return m["x"]
        False -> return 0
`,
		},
		{
			name: "neg_match_delete_invalidates_membership",
			src: `def drop(mut m: map[str, int]) -> int:
    if "x" in m:
        match m.delete("x"):
            True -> return m["x"]
            False -> return 0
    return 0
`,
		},
		{
			name:     "neg_nested_map_delete_invalidates_inner",
			wantPass: false,
			src: `def bad_nested_delete(mut flags: map[bool, int], mut items: map[str, int]) -> int:
    if "x" in items:
        flags.delete(items.delete("x"))
        return items["x"]
    return 0
`,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(tmp, tc.name+".anm")
			if err := os.WriteFile(p, []byte(tc.src), 0644); err != nil {
				t.Fatalf("write %s: %v", p, err)
			}
			goPass, goRep := goSparkPassed(t, p)
			if goPass != tc.wantPass {
				t.Fatalf("Go SPARK unexpected verdict on %s: pass=%v want=%v (proved=%d failed=%d unknown=%d)",
					tc.name, goPass, tc.wantPass, goRep.Proved, goRep.Failed, goRep.Unknown)
			}
			selfPass := selfSparkPassed(t, cliBin, p)
			if selfPass != goPass {
				t.Fatalf("SPARK parity mismatch on %s: selfhost pass=%v, go pass=%v", tc.name, selfPass, goPass)
			}
		})
	}

	t.Run("selfhost_delete_literal_keeps_other_literal", func(t *testing.T) {
		p := filepath.Join(tmp, "selfhost_delete_literal_keeps_other_literal.anm")
		src := `def keep_other_key() -> int:
    m = {"a": 1, "b": 2}
    m.delete("a")
    return m["b"]
`
		if err := os.WriteFile(p, []byte(src), 0644); err != nil {
			t.Fatalf("write %s: %v", p, err)
		}
		if !selfSparkPassed(t, cliBin, p) {
			t.Fatal("expected selfhost SPARK to preserve unrelated literal key across delete")
		}
	})

	// 5. Real example parity: examples/escrow_service.anm.
	escrowPath := filepath.Join("..", "examples", "escrow_service.anm")
	goPass, goRep := goSparkPassed(t, escrowPath)
	selfPass := selfSparkPassed(t, cliBin, escrowPath)
	if !goPass || !selfPass {
		t.Fatalf("escrow_service.anm parity failed: goPass=%v (proved=%d failed=%d unknown=%d), selfPass=%v",
			goPass, goRep.Proved, goRep.Failed, goRep.Unknown, selfPass)
	}
	fmt.Printf("selfhost SMT+SPARK parity: %d/%d SMT cases + %d/%d SPARK cases + escrow_service.anm matched Go 100%%\n", len(expectedSMT), len(expectedSMT), len(cases), len(cases))
}
