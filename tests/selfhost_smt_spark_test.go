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

	// 1. Formally verify selfhost/smt.anm and selfhost/spark.anm with all 3 Anima kernels (0 failed, 0 unknown).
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

	// 3. Differential SMT parity: compare all 12 SMT cases against Go internal/verify/smt.
	smtOut, err := exec.Command(cliBin, "--smt-test").CombinedOutput()
	if err != nil {
		t.Fatalf("spark_cli --smt-test failed: %v\n%s", err, string(smtOut))
	}
	expectedSMT := goSMTSuiteExpected()
	seenSMT := map[string]bool{}
	for _, line := range strings.Split(strings.TrimSpace(string(smtOut)), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 3 && fields[0] == "SMT_CASE" {
			name, got := fields[1], fields[2]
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

	// 4. Differential SPARK parity across 20 positive & negative Anima programs.
	cases := []struct {
		name     string
		wantPass bool
		src      string
	}{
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
			out, runErr := exec.Command(cliBin, "--spark", p).CombinedOutput()
			selfPass := runErr == nil && strings.Contains(string(out), "failed=0 unknown=0")
			if selfPass != goPass {
				t.Fatalf("SPARK parity mismatch on %s: selfhost pass=%v, go pass=%v\nselfhost output:\n%s",
					tc.name, selfPass, goPass, string(out))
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
		out, runErr := exec.Command(cliBin, "--spark", p).CombinedOutput()
		if runErr != nil || !strings.Contains(string(out), "failed=0 unknown=0") {
			t.Fatalf("expected selfhost SPARK to preserve unrelated literal key across delete:\n%s", string(out))
		}
	})

	// 5. Real example parity: examples/escrow_service.anm.
	escrowPath := filepath.Join("..", "examples", "escrow_service.anm")
	goPass, goRep := goSparkPassed(t, escrowPath)
	out, runErr := exec.Command(cliBin, "--spark", escrowPath).CombinedOutput()
	selfPass := runErr == nil && strings.Contains(string(out), "failed=0 unknown=0")
	if !goPass || !selfPass {
		t.Fatalf("escrow_service.anm parity failed: goPass=%v (proved=%d failed=%d unknown=%d), selfPass=%v\n%s",
			goPass, goRep.Proved, goRep.Failed, goRep.Unknown, selfPass, string(out))
	}
	fmt.Printf("selfhost SMT+SPARK parity: %d/%d SMT cases + %d/%d SPARK cases + escrow_service.anm matched Go 100%%\n", len(expectedSMT), len(expectedSMT), len(cases), len(cases))
}
