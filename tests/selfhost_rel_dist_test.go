package tests

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/native"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/rel"
)

type selfhostRelCheck struct {
	name   string
	kind   string
	proved bool
}

type selfhostRelReport struct {
	ok     bool
	proved int
	failed int
	models int
	checks []selfhostRelCheck
}

type selfhostDistCheck struct {
	name   string
	kind   string
	status string
}

type selfhostDistProto struct {
	name       string
	states     int
	maxDepth   int
	exhaustive bool
	checks     []selfhostDistCheck
}

type selfhostDistReport struct {
	ok      bool
	proved  int
	failed  int
	unknown int
	protos  map[string]selfhostDistProto
}

func buildSelfhostRelDistCLI(t *testing.T) string {
	t.Helper()
	tmpDir := t.TempDir()
	driverPath := filepath.Join("..", "selfhost", "rel_dist_cli.anm")
	prog, err := loader.Load(driverPath)
	if err != nil {
		t.Fatalf("load driver error: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("sema driver error: %v", err)
	}
	binPath := filepath.Join(tmpDir, "rel_dist_driver")
	if runtime.GOOS == "windows" {
		binPath += ".exe"
	}
	if err := native.BuildNative(info, binPath, ""); err != nil {
		t.Fatalf("compile selfhost rel/dist driver: %v", err)
	}
	return binPath
}

func parseSelfhostRelOutput(out string) (selfhostRelReport, error) {
	var rep selfhostRelReport
	seen := false
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "REL_SUMMARY ") {
			kv := parseKV(strings.Fields(line)[1:])
			rep.ok = kv["ok"] == "true"
			rep.models, _ = strconv.Atoi(kv["models"])
			rep.proved, _ = strconv.Atoi(kv["proved"])
			rep.failed, _ = strconv.Atoi(kv["failed"])
			seen = true
		} else if strings.HasPrefix(line, "REL_CHECK ") {
			kv := parseKV(strings.Fields(line)[1:])
			rep.checks = append(rep.checks, selfhostRelCheck{
				name:   kv["name"],
				kind:   kv["kind"],
				proved: kv["proved"] == "true",
			})
		} else if strings.HasPrefix(line, "READ_ERR ") || strings.HasPrefix(line, "LEX_ERR ") || strings.HasPrefix(line, "PARSE_ERR ") {
			return rep, fmt.Errorf("selfhost cli error: %s", line)
		}
	}
	if !seen {
		return rep, fmt.Errorf("missing REL_SUMMARY in output:\n%s", out)
	}
	return rep, nil
}

func parseSelfhostDistOutput(out string) (selfhostDistReport, error) {
	rep := selfhostDistReport{protos: map[string]selfhostDistProto{}}
	seen := false
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "DIST_SUMMARY ") {
			kv := parseKV(strings.Fields(line)[1:])
			rep.ok = kv["ok"] == "true"
			rep.proved, _ = strconv.Atoi(kv["proved"])
			rep.failed, _ = strconv.Atoi(kv["failed"])
			rep.unknown, _ = strconv.Atoi(kv["unknown"])
			seen = true
		} else if strings.HasPrefix(line, "DIST_PROTO ") {
			kv := parseKV(strings.Fields(line)[1:])
			st, _ := strconv.Atoi(kv["states"])
			dp, _ := strconv.Atoi(kv["depth"])
			rep.protos[kv["name"]] = selfhostDistProto{
				name:       kv["name"],
				states:     st,
				maxDepth:   dp,
				exhaustive: kv["exhaustive"] == "true",
			}
		} else if strings.HasPrefix(line, "DIST_CHECK ") {
			kv := parseKV(strings.Fields(line)[1:])
			p := rep.protos[kv["proto"]]
			p.checks = append(p.checks, selfhostDistCheck{
				name:   kv["name"],
				kind:   kv["kind"],
				status: kv["status"],
			})
			rep.protos[kv["proto"]] = p
		} else if strings.HasPrefix(line, "READ_ERR ") || strings.HasPrefix(line, "LEX_ERR ") || strings.HasPrefix(line, "PARSE_ERR ") {
			return rep, fmt.Errorf("selfhost cli error: %s", line)
		}
	}
	if !seen {
		return rep, fmt.Errorf("missing DIST_SUMMARY in output:\n%s", out)
	}
	return rep, nil
}

func checkRelParity(t *testing.T, cliBin, label, path string, wantOK bool) {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("%s: load error: %v", label, err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("%s: sema error: %v", label, err)
	}
	goRep := rel.Verify(info)
	goOK := goRep.Failed == 0
	if goOK != wantOK {
		t.Fatalf("%s: Go rel.Verify OK=%v, want %v (proved=%d failed=%d)", label, goOK, wantOK, goRep.Proved, goRep.Failed)
	}

	cmd := exec.Command(cliBin, "rel", path)
	outBytes, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%s: selfhost rel exec error: %v\noutput:\n%s", label, err, string(outBytes))
	}
	shRep, err := parseSelfhostRelOutput(string(outBytes))
	if err != nil {
		t.Fatalf("%s: parse selfhost rel output: %v", label, err)
	}
	if shRep.ok != goOK {
		t.Fatalf("%s: rel OK mismatch: selfhost=%v go=%v\noutput:\n%s", label, shRep.ok, goOK, string(outBytes))
	}
	if shRep.models != len(goRep.Models) {
		t.Fatalf("%s: model count mismatch: selfhost=%d go=%d", label, shRep.models, len(goRep.Models))
	}
	if shRep.proved != goRep.Proved || shRep.failed != goRep.Failed {
		t.Fatalf("%s: rel counts mismatch: selfhost=(proved=%d failed=%d) go=(proved=%d failed=%d)\noutput:\n%s",
			label, shRep.proved, shRep.failed, goRep.Proved, goRep.Failed, string(outBytes))
	}
	goChecks := map[string]bool{}
	for _, m := range goRep.Models {
		for _, c := range m.Checks {
			goChecks[c.Kind+":"+c.Name] = (c.Status == rel.StatusProved)
		}
	}
	shChecks := map[string]bool{}
	for _, c := range shRep.checks {
		shChecks[c.kind+":"+c.name] = c.proved
	}
	for k, gv := range goChecks {
		sv, ok := shChecks[k]
		if !ok {
			t.Fatalf("%s: missing check %q in selfhost output\noutput:\n%s", label, k, string(outBytes))
		}
		if sv != gv {
			t.Fatalf("%s: check %q proved mismatch: selfhost=%v go=%v\noutput:\n%s", label, k, sv, gv, string(outBytes))
		}
	}
}

func checkDistParity(t *testing.T, cliBin, label, path string, wantOK bool) {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("%s: load error: %v", label, err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("%s: sema error: %v", label, err)
	}
	goRep := dist.Verify(info)
	goOK := goRep.Failed == 0 && goRep.Unknown == 0
	if goOK != wantOK {
		t.Fatalf("%s: Go dist.Verify OK=%v, want %v (proved=%d failed=%d unknown=%d)",
			label, goOK, wantOK, goRep.Proved, goRep.Failed, goRep.Unknown)
	}

	cmd := exec.Command(cliBin, "dist", path)
	outBytes, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%s: selfhost dist exec error: %v\noutput:\n%s", label, err, string(outBytes))
	}
	shRep, err := parseSelfhostDistOutput(string(outBytes))
	if err != nil {
		t.Fatalf("%s: parse selfhost dist output: %v", label, err)
	}
	if shRep.ok != goOK {
		t.Fatalf("%s: dist OK mismatch: selfhost=%v go=%v\noutput:\n%s", label, shRep.ok, goOK, string(outBytes))
	}
	if shRep.proved != goRep.Proved || shRep.failed != goRep.Failed || shRep.unknown != goRep.Unknown {
		t.Fatalf("%s: dist counts mismatch: selfhost=(proved=%d failed=%d unknown=%d) go=(proved=%d failed=%d unknown=%d)\noutput:\n%s",
			label, shRep.proved, shRep.failed, shRep.unknown, goRep.Proved, goRep.Failed, goRep.Unknown, string(outBytes))
	}
	for _, gp := range goRep.Protocols {
		sp, ok := shRep.protos[gp.Name]
		if !ok {
			t.Fatalf("%s: missing protocol %q in selfhost output\noutput:\n%s", label, gp.Name, string(outBytes))
		}
		if sp.states != gp.StatesExplored || sp.maxDepth != gp.MaxDepth || sp.exhaustive != gp.Exhaustive {
			t.Fatalf("%s[%s]: exploration mismatch: selfhost=(states=%d depth=%d exh=%v) go=(states=%d depth=%d exh=%v)\noutput:\n%s",
				label, gp.Name, sp.states, sp.maxDepth, sp.exhaustive, gp.StatesExplored, gp.MaxDepth, gp.Exhaustive, string(outBytes))
		}
		shMap := map[string]string{}
		for _, c := range sp.checks {
			shMap[c.kind+":"+c.name] = c.status
		}
		for _, c := range gp.Checks {
			got := shMap[c.Kind+":"+c.Name]
			if got != string(c.Status) {
				t.Fatalf("%s[%s]: check %s:%s status mismatch: selfhost=%q go=%q\noutput:\n%s",
					label, gp.Name, c.Kind, c.Name, got, string(c.Status), string(outBytes))
			}
		}
	}
}

func TestSelfhostRelAndDistFormalVerification(t *testing.T) {
	tmp := t.TempDir()
	animaBin := filepath.Join(tmp, "anima")
	if runtime.GOOS == "windows" {
		animaBin += ".exe"
	}
	cmd := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, string(out))
	}
	runAnimaCheck(t, animaBin, "selfhost/rel.anm")
	runAnimaCheck(t, animaBin, "selfhost/dist.anm")
}

func TestSelfhostRelParity(t *testing.T) {
	cliBin := buildSelfhostRelDistCLI(t)
	repoRoot, _ := filepath.Abs("..")

	// 1. Existing positive & negative Alloy files
	fileCases := []struct {
		relPath string
		wantOK  bool
	}{
		{"examples/alloy_filesystem.anm", true},
		{"examples/alloy_rbac.anm", true},
		{"tests/bugs/rel_filesystem_cycle.anm", false},
		{"tests/bugs/rel_tree_disconnected.anm", false},
		{"tests/bugs/rel_rbac_escalation.anm", false},
		{"tests/bugs/rel_vacuous_facts.anm", false},
	}
	for _, fc := range fileCases {
		t.Run(fc.relPath, func(t *testing.T) {
			checkRelParity(t, cliBin, fc.relPath, filepath.Join(repoRoot, fc.relPath), fc.wantOK)
		})
	}

	// 2. Comprehensive inline positive & negative relational fixtures
	inlineCases := []struct {
		name   string
		wantOK bool
		src    string
	}{
		{
			name:   "pos_acyclic_tree_and_builtins",
			wantOK: true,
			src: `entity Node:
    id: int
    rel parent -> 0..1 Node

model Tree:
    scope Node = 4
    fact AcyclicParent: acyclic(Node.parent)
    fact HasRoot: exists r: Node => no(r.parent)
    assert Irrefl: irreflexive(Node.parent)
    assert Functional: functional(Node.parent)
    assert NoSelfCycle: forall n: Node => n not in n.^parent
    run DeepTree: exists a, b: Node => b in a.^parent and a != b

def main() -> int:
    return 0
`,
		},
		{
			name:   "pos_symmetric_equivalence_and_set_ops",
			wantOK: true,
			src: `entity Elem:
    id: int
    rel eq -> 0..* Elem

model Equiv:
    scope Elem = 3
    fact Refl: reflexive(Elem.eq)
    fact Sym: symmetric(Elem.eq)
    fact Trans: transitive(Elem.eq)
    assert SelfInEq: forall x: Elem => x in x.eq
    assert TransposeSame: forall x: Elem => x.eq == x.~eq
    assert UnionSelf: forall x: Elem => x.eq | x.~eq == x.eq
    assert InterSelf: forall x: Elem => x.eq & x.~eq == x.eq
    assert DiffEmpty: forall x: Elem => no(x.eq - x.~eq)
    run NonEmpty: exists x: Elem => some(x.eq)

def main() -> int:
    return 0
`,
		},
		{
			name:   "pos_injective_surjective_total_bijection",
			wantOK: true,
			src: `entity Key:
    id: int
    rel maps -> 1..1 Val

entity Val:
    id: int

model Bijection:
    scope Key = 3
    scope Val = 3
    fact Inj: injective(Key.maps)
    fact Surj: surjective(Key.maps)
    assert Func: functional(Key.maps)
    assert Tot: total(Key.maps)
    assert EveryValMappedOnce: forall v: Val => one(v.~maps)
    run HasMapping: exists k: Key => exists v: Val => v in k.maps

def main() -> int:
    return 0
`,
		},
		{
			name:   "neg_cycle_violates_acyclic",
			wantOK: false,
			src: `entity Node:
    id: int
    rel next -> 1..1 Node

model Cyclic:
    scope Node = 3
    fact NonEmpty: exists n: Node => n in Node
    assert IsAcyclic: acyclic(Node.next)

def main() -> int:
    return 0
`,
		},
		{
			name:   "neg_unsat_run",
			wantOK: false,
			src: `entity Node:
    id: int
    rel edge -> 0..* Node

model UnsatRun:
    scope Node = 3
    fact Acyclic: acyclic(Node.edge)
    run ImpossibleCycle: exists n: Node => n in n.^edge

def main() -> int:
    return 0
`,
		},
		{
			name:   "neg_failed_multiplicity_assertion",
			wantOK: false,
			src: `entity User:
    id: int
    rel badge -> 0..2 Badge

entity Badge:
    id: int

model BadMult:
    scope User = 2
    scope Badge = 2
    assert AtMostOneBadge: forall u: User => lone(u.badge)

def main() -> int:
    return 0
`,
		},
	}
	tmpDir := t.TempDir()
	for _, tc := range inlineCases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(tmpDir, tc.name+".anm")
			if err := os.WriteFile(p, []byte(tc.src), 0o644); err != nil {
				t.Fatal(err)
			}
			checkRelParity(t, cliBin, tc.name, p, tc.wantOK)
		})
	}
}

func TestSelfhostDistParity(t *testing.T) {
	cliBin := buildSelfhostRelDistCLI(t)
	repoRoot, _ := filepath.Abs("..")

	// 1. Existing positive & negative distributed protocol files
	fileCases := []struct {
		relPath string
		wantOK  bool
	}{
		{"examples/mini_redis_raft.anm", true},
		{"tests/bugs/dist_2pc_unilateral_commit.anm", false},
		{"tests/bugs/dist_raft_split_brain.anm", false},
		{"tests/bugs/dist_paxos_agreement_violation.anm", false},
	}
	for _, fc := range fileCases {
		t.Run(fc.relPath, func(t *testing.T) {
			checkDistParity(t, cliBin, fc.relPath, filepath.Join(repoRoot, fc.relPath), fc.wantOK)
		})
	}

	// 2. Comprehensive inline positive & negative distributed protocol fixtures
	inlineCases := []struct {
		name   string
		wantOK bool
		src    string
	}{
		{
			name:   "pos_2pc_safe",
			wantOK: true,
			src: `protocol TwoPhaseCommit:
    role Coord(1):
        state phase: int[0..2] = 0
        state votes: int[0..2] = 0

    role Part(2):
        state decided: int[0..2] = 0

    message Prepare()
    message VoteYes()
    message Commit()
    message Abort()

    network: async, drop
    max_inflight: 4
    bound: 6

    action Coord.start(self):
        when self.phase == 0
        self.phase = 1
        broadcast Part: Prepare()

    action Part.on_prepare(self) on recv Prepare():
        when self.decided == 0
        send Coord[0]: VoteYes()

    action Coord.on_vote(self) on recv VoteYes():
        when self.phase == 1 and self.votes < 2
        self.votes = self.votes + 1
        if self.votes == 2:
            self.phase = 2
            broadcast Part: Commit()

    action Part.on_commit(self) on recv Commit():
        when self.decided == 0
        self.decided = 1

    action Part.on_abort(self) on recv Abort():
        when self.decided == 0
        self.decided = 2

    invariant Agreement:
        forall p1 in Part: forall p2 in Part:
            not (p1.decided == 1 and p2.decided == 2)

    reachable CanCommit:
        exists p in Part: p.decided == 1

def main() -> int:
    return 0
`,
		},
		{
			name:   "pos_fifo_bounded_delivery",
			wantOK: true,
			src: `protocol FifoPipe:
    role Sender(1):
        state seq: int[0..2] = 0

    role Recv(1):
        state last: int[0..2] = 0
        state bad: bool = False

    message Data(n: int[1..2])

    network: fifo
    max_inflight: 3
    bound: 6

    action Sender.send_next(self):
        when self.seq < 2
        self.seq = self.seq + 1
        send Recv[0]: Data(self.seq)

    action Recv.on_data(self) on recv Data(n):
        if n <= self.last:
            self.bad = True
        else:
            self.last = n

    invariant InOrder:
        forall r in Recv: not r.bad

    reachable Done:
        exists r in Recv: r.last == 2

def main() -> int:
    return 0
`,
		},
		{
			name:   "pos_crash_and_partition_safe",
			wantOK: true,
			src: `protocol CrashSafe:
    role Node(2):
        state epoch: int[0..1] = 0
        state acked: bool = False

    message Ping(e: int[0..1])

    network: async, crash, partition
    max_crashes: 1
    max_inflight: 2
    bound: 4

    action Node.send_ping(self):
        when self.epoch == 0
        self.epoch = 1
        broadcast_others Node: Ping(self.epoch)

    action Node.on_ping(self) on recv Ping(e):
        when e == 1
        self.acked = True

    invariant EpochMonotone:
        forall n in Node: n.epoch >= 0 and n.epoch <= 1

    reachable GotPing:
        exists n in Node: n.acked

def main() -> int:
    return 0
`,
		},
		{
			name:   "neg_safety_violation_reorder",
			wantOK: false,
			src: `protocol ReorderBreaksOrder:
    role Sender(1):
        state seq: int[0..2] = 0

    role Recv(1):
        state last: int[0..2] = 0
        state bad: bool = False

    message Data(n: int[1..2])

    network: async
    max_inflight: 3
    bound: 6

    action Sender.send_next(self):
        when self.seq < 2
        self.seq = self.seq + 1
        send Recv[0]: Data(self.seq)

    action Recv.on_data(self) on recv Data(n):
        if n <= self.last:
            self.bad = True
        else:
            self.last = n

    invariant InOrder:
        forall r in Recv: not r.bad

def main() -> int:
    return 0
`,
		},
		{
			name:   "neg_unreachable_target",
			wantOK: false,
			src: `protocol UnreachableState:
    role Worker(1):
        state x: int[0..2] = 0

    message Tick()

    network: async
    max_inflight: 2
    bound: 4

    action Worker.step(self):
        when self.x == 0
        self.x = 1

    reachable NeverTwo:
        exists w in Worker: w.x == 2

def main() -> int:
    return 0
`,
		},
		{
			name:   "neg_vacuous_no_action_fires",
			wantOK: false,
			src: `protocol DeadProtocol:
    role Worker(1):
        state ready: bool = False

    message Go()

    network: async
    max_inflight: 2
    bound: 3

    action Worker.run(self):
        when self.ready
        self.ready = False

    invariant AlwaysNotReady:
        forall w in Worker: not w.ready

def main() -> int:
    return 0
`,
		},
	}
	tmpDir := t.TempDir()
	for _, tc := range inlineCases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(tmpDir, tc.name+".anm")
			if err := os.WriteFile(p, []byte(tc.src), 0o644); err != nil {
				t.Fatal(err)
			}
			checkDistParity(t, cliBin, tc.name, p, tc.wantOK)
		})
	}
}
