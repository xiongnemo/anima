package diag

import (
	"encoding/json"
	"os"
	"testing"
)

func TestDiagProtocolAllKernels(t *testing.T) {
	// 1. Valid program
	okRep := Check("good.anm", "def main() -> int:\n    return 0\n")
	if !okRep.OK || okRep.Schema != Schema || okRep.Stage != "verify" || len(okRep.Diagnostics) != 0 {
		t.Fatalf("unexpected ok report: %+v", okRep)
	}

	// 2. Parse error with file/line/col
	parseRep := Check("bad.anm", "def broken(\n")
	if parseRep.OK || parseRep.Stage != "parse" || len(parseRep.Diagnostics) != 1 {
		t.Fatalf("unexpected parse report: %+v", parseRep)
	}
	if parseRep.Diagnostics[0].Kernel != KernelParser || parseRep.Diagnostics[0].Code != "parse_error" {
		t.Fatalf("unexpected parse diag: %+v", parseRep.Diagnostics[0])
	}

	// 3. Semantic error
	semaRep := Check("sema.anm", "def main() -> int:\n    return unknown_var\n")
	if semaRep.OK || semaRep.Stage != "sema" || len(semaRep.Diagnostics) != 1 || semaRep.Diagnostics[0].Kernel != KernelSema {
		t.Fatalf("unexpected sema report: %+v", semaRep)
	}

	// 4. SPARK postcondition failure with assignment counterexample
	sparkRep := Check("spark.anm", "def bad(x: int[0..10]) -> int[0..10]:\n    ensures: result > 5\n    return x\n")
	if sparkRep.OK || len(sparkRep.Diagnostics) == 0 {
		t.Fatalf("expected spark failure: %+v", sparkRep)
	}
	d := sparkRep.Diagnostics[0]
	if d.Kernel != KernelSpark || d.Code != "spark_postcondition" || d.Counterexample == nil || d.Counterexample.Kind != "assignment" {
		t.Fatalf("unexpected spark diag: %+v", d)
	}

	// 5. LTS deadlock failure with trace counterexample
	ltsRep := Check("lts.anm", `machine Dead:
    state S0:
        on go -> S1
    state S1:
        invariant: True

system DeadSys:
    compose:
        d: Dead
    check:
        deadlock_free
`)
	if ltsRep.OK || len(ltsRep.Diagnostics) == 0 {
		t.Fatalf("expected lts failure: %+v", ltsRep)
	}
	if ltsRep.Diagnostics[0].Kernel != KernelLTS || ltsRep.Diagnostics[0].Code != "lts_deadlock" || ltsRep.Diagnostics[0].Counterexample == nil || ltsRep.Diagnostics[0].Counterexample.Kind != "trace" {
		t.Fatalf("unexpected lts diag: %+v", ltsRep.Diagnostics[0])
	}

	// 6. Alloy/Rel assertion failure with instance counterexample
	relRep := Check("rel.anm", `entity Node:
    rel next -> 0..1 Node

model Broken:
    scope Node = 2
    assert self_loop: forall n: Node => n in n.next
`)
	if relRep.OK || len(relRep.Diagnostics) == 0 {
		t.Fatalf("expected rel failure: %+v", relRep)
	}
	if relRep.Diagnostics[0].Kernel != KernelRel || relRep.Diagnostics[0].Counterexample == nil || relRep.Diagnostics[0].Counterexample.Kind != "instance" {
		t.Fatalf("unexpected rel diag: %+v", relRep.Diagnostics[0])
	}

	// 7. JSON round-trip check
	raw, err := json.Marshal(sparkRep)
	if err != nil {
		t.Fatal(err)
	}
	var decoded Report
	if err := json.Unmarshal(raw, &decoded); err != nil {
		t.Fatal(err)
	}
	if decoded.Schema != Schema || decoded.Diagnostics[0].ID != "spark-001" {
		t.Fatalf("unexpected decoded report: %+v", decoded)
	}
}

func TestSparkCodeIgnoresFunctionName(t *testing.T) {
	rep := Check("fn_name.anm", "def overflow(x: int[0..10]) -> int[0..10]:\n    ensures: result > 5\n    return x\n")
	if rep.OK || len(rep.Diagnostics) == 0 {
		t.Fatalf("expected failure: %+v", rep)
	}
	if rep.Diagnostics[0].Code != "spark_postcondition" {
		t.Fatalf("expected spark_postcondition, got %q (%+v)", rep.Diagnostics[0].Code, rep.Diagnostics[0])
	}
}

func TestLTSCodePrefersLTLOverActionName(t *testing.T) {
	rep := Check("ltl_action.anm", `machine M:
    state S0:
        on deadlock -> S0

system S:
    compose:
        m: M
    check:
        ltl: never deadlock
`)
	if rep.OK || len(rep.Diagnostics) == 0 {
		t.Fatalf("expected LTL failure: %+v", rep)
	}
	if rep.Diagnostics[0].Code != "lts_ltl" {
		t.Fatalf("expected lts_ltl, got %q (%+v)", rep.Diagnostics[0].Code, rep.Diagnostics[0])
	}
}

func TestKernelStatuses(t *testing.T) {
	bounded := Check("bounded.anm", `entity Node:
    rel next -> 0..1 Node

model Chain:
    scope Node = 2
    fact no_cycles: acyclic(Node.next)
    assert no_self: forall n: Node => n not in n.next
`)
	s := bounded.Summary[KernelRel]
	if !bounded.OK || bounded.Schema != "anima.diagnostics/v2" || s.Status != Bounded || s.Checked == 0 || s.Proved != 0 {
		t.Fatalf("expected v2 bounded counts: %+v", bounded)
	}
	src, err := os.ReadFile("../../examples/escrow_service.anm")
	if err != nil {
		t.Fatal(err)
	}
	r := Check("escrow.anm", string(src))
	if !r.OK || len(r.Summary) != 5 {
		t.Fatalf("%+v", r)
	}
	for k, status := range map[string]string{KernelSpark: Proved, KernelLTS: Proved, KernelPetri: Proved, KernelRel: NotApplicable, KernelDist: NotApplicable} {
		if r.Summary[k].Status != status {
			t.Errorf("%s: %+v", k, r.Summary)
		}
	}
	r = Check("empty.anm", "##! No checks here.\n")
	for _, sum := range r.Summary {
		if sum.Status != NotApplicable {
			t.Errorf("%+v", r)
		}
	}
}

func TestStructuredWitnesses(t *testing.T) {
	read := func(name string) *Counterexample {
		t.Helper()
		path := "../../tests/bugs/" + name + ".anm"
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		raw, err := json.Marshal(Check(path, string(src)))
		if err != nil {
			t.Fatal(err)
		}
		var report Report
		if err := json.Unmarshal(raw, &report); err != nil || report.OK || len(report.Diagnostics) == 0 {
			t.Fatalf("%s: %v", raw, err)
		}
		d := report.Diagnostics[0]
		if d.Counterexample == nil || d.Location == nil || d.Location.Line < 1 || d.Status != Failed {
			t.Fatalf("missing witness/location: %s", raw)
		}
		return d.Counterexample
	}
	lts := read("lts_livelock_progress")
	if lts.CycleStart == nil || *lts.CycleStart != 0 || len(lts.Trace) == 0 || lts.Trace[0].Action != "spin" || lts.Trace[0].FromID == nil {
		t.Fatal(lts)
	}
	path := read("petri_pool_leak").Trace
	if len(path) == 0 || *path[0].FromID != 0 || path[len(path)-1].Detail != "done=1, pool:arm=1" {
		t.Fatal(path)
	}
	for i, step := range path {
		if step.Action == "" || (i > 0 && *path[i-1].ToID != *step.FromID) {
			t.Fatal(path)
		}
	}
	graph := read("rel_filesystem_cycle").Graph
	if graph == nil || len(graph.Entities["Dir"]) == 0 || len(graph.Relations["Dir.subdirs"]) == 0 {
		t.Fatal(graph)
	}
	steps := read("dist_2pc_unilateral_commit").Trace
	if len(steps) < 2 || steps[0].Actor == "" || steps[0].Target == "" || steps[0].Detail == "" || steps[1].Kind != "recv" {
		t.Fatal(steps)
	}
	for i, st := range steps {
		if st.Index != i {
			t.Fatal(steps)
		}
	}
}
