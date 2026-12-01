package dist_test

import (
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/parser"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/dist"
)

func checkProto(t *testing.T, src string) *dist.Report {
	t.Helper()
	prog, err := parser.Parse("test.anm", src)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("sema failed: %v", err)
	}
	return dist.Verify(info)
}

func TestTwoPhaseCommitSafe(t *testing.T) {
	src := `
protocol TwoPhaseCommit:
    role Coordinator(1):
        state phase: int[0..2] = 0
        state yes_mask: int[0..3] = 0
        state prepared_sent: bool = False

    role Participant(2):
        state phase: int[0..3] = 0

    message Prepare(r: int[0..0])
    message VoteYes(from_id: int[0..1])
    message VoteNo(from_id: int[0..1])
    message Commit(r: int[0..0])
    message Abort(r: int[0..0])

    network: async, drop, duplicate, reorder, crash
    max_inflight: 4
    bound: 8

    action Coordinator.send_prepare(self):
        when not self.prepared_sent and self.phase == 0
        self.prepared_sent = True
        broadcast Participant: Prepare(r=0)

    action Participant.vote_yes(self) on recv Prepare(r):
        when self.phase == 0
        self.phase = 1
        send Coordinator[0]: VoteYes(from_id=self.id)

    action Participant.vote_no(self) on recv Prepare(r):
        when self.phase == 0
        self.phase = 3
        send Coordinator[0]: VoteNo(from_id=self.id)

    action Coordinator.on_yes(self) on recv VoteYes(from_id):
        when self.phase == 0
        self.yes_mask = self.yes_mask | (1 << from_id)
        if self.yes_mask == 3:
            self.phase = 1
            broadcast Participant: Commit(r=0)

    action Coordinator.on_no(self) on recv VoteNo(from_id):
        when self.phase == 0
        self.phase = 2
        broadcast Participant: Abort(r=0)

    action Participant.on_commit(self) on recv Commit(r):
        self.phase = 2

    action Participant.on_abort(self) on recv Abort(r):
        self.phase = 3

    invariant Atomicity:
        forall p1 in Participant, p2 in Participant:
            not (p1.phase == 2 and p2.phase == 3)

    reachable CanCommit:
        exists p in Participant: p.phase == 2

    reachable CanAbort:
        exists p in Participant: p.phase == 3

def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if !rep.OK() {
		t.Fatalf("expected safe 2PC to pass, got errors: %v", rep.Errors())
	}
	if rep.Proved != 3 {
		t.Fatalf("expected 3 proved checks (1 invariant + 2 reachables), got %d", rep.Proved)
	}
}

func TestTwoPhaseCommitBuggyUnilateralCommit(t *testing.T) {
	src := `
protocol Buggy2PC:
    role Coordinator(1):
        state phase: int[0..2] = 0
        state prepared_sent: bool = False

    role Participant(2):
        state phase: int[0..3] = 0

    message Prepare(r: int[0..0])
    message VoteNo(from_id: int[0..1])
    message Abort(r: int[0..0])

    network: async, drop, crash
    max_inflight: 4
    bound: 8

    action Coordinator.send_prepare(self):
        when not self.prepared_sent
        self.prepared_sent = True
        broadcast Participant: Prepare(r=0)

    action Participant.vote_yes(self) on recv Prepare(r):
        when self.phase == 0
        self.phase = 1

    action Participant.vote_no(self) on recv Prepare(r):
        when self.phase == 0
        self.phase = 3
        send Coordinator[0]: VoteNo(from_id=self.id)

    action Participant.unilateral_commit(self):
        when self.phase == 1
        self.phase = 2

    invariant Atomicity:
        forall p1 in Participant, p2 in Participant:
            not (p1.phase == 2 and p2.phase == 3)

def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if rep.OK() {
		t.Fatalf("expected buggy 2PC to fail Atomicity")
	}
	if rep.Failed != 1 {
		t.Fatalf("expected 1 failure, got %d", rep.Failed)
	}
	chk := rep.Protocols[0].Checks[0]
	if chk.Trace == nil || len(chk.Trace.Steps) == 0 {
		t.Fatalf("expected non-empty counterexample trace")
	}
	mermaid := dist.FormatTraceMermaid(chk.Trace)
	if !strings.Contains(mermaid, "sequenceDiagram") {
		t.Fatalf("expected Mermaid sequenceDiagram, got: %s", mermaid)
	}
}

func TestRaftElectionSafetyAndBug(t *testing.T) {
	safeSrc := `
protocol RaftElection:
    role Node(3):
        state role: int[0..2] = 0
        state term: int[0..1] = 0
        state voted_for: int[-1..2] = -1
        state votes: int[0..3] = 0
        state vote_mask: int[0..7] = 0

    message RequestVote(term: int[1..1], cand: int[0..2])
    message VoteResp(term: int[1..1], voter: int[0..2], granted: bool)

    network: async, drop, duplicate, reorder, crash
    max_inflight: 4
    max_crashes: 1
    bound: 6

    action Node.start_election(self):
        when self.role == 0 and self.term == 0
        self.term = 1
        self.role = 1
        self.voted_for = self.id
        self.votes = 1
        self.vote_mask = 1 << self.id
        broadcast_others Node: RequestVote(term=self.term, cand=self.id)

    action Node.handle_rv(self) on recv RequestVote(t, cand):
        if t > self.term:
            self.term = t
            self.role = 0
            self.voted_for = -1
            self.votes = 0
            self.vote_mask = 0
        if t == self.term and (self.voted_for == -1 or self.voted_for == cand):
            self.voted_for = cand
            send Node[cand]: VoteResp(term=self.term, voter=self.id, granted=True)

    action Node.handle_vr(self) on recv VoteResp(t, voter, granted):
        if t > self.term:
            self.term = t
            self.role = 0
            self.voted_for = -1
            self.votes = 0
            self.vote_mask = 0
        if self.role == 1 and t == self.term and granted and ((self.vote_mask & (1 << voter)) == 0):
            self.vote_mask = self.vote_mask | (1 << voter)
            self.votes = self.votes + 1
            if self.votes >= 2:
                self.role = 2

    invariant ElectionSafety:
        forall a in Node, b in Node:
            (a.role == 2 and b.role == 2 and a.term == b.term) => a.id == b.id

    reachable LeaderElected:
        exists n in Node: n.role == 2

def main() -> int:
    return 0
`
	rep := checkProto(t, safeSrc)
	if !rep.OK() {
		t.Fatalf("expected safe Raft election to pass, got errors: %v", rep.Errors())
	}

	// Buggy variant: forgets voted_for check, allowing split brain in same term.
	buggySrc := strings.Replace(safeSrc,
		"if t == self.term and (self.voted_for == -1 or self.voted_for == cand):",
		"if t == self.term:",
		1)
	bugRep := checkProto(t, buggySrc)
	if bugRep.OK() {
		t.Fatalf("expected buggy Raft election to fail ElectionSafety")
	}
}

func TestSingleDecreePaxosSafeAndBug(t *testing.T) {
	safeSrc := `
protocol SingleDecreePaxos:
    role Proposer(2):
        state phase: int[0..2] = 0
        state prom_mask: int[0..3] = 0
        state prom_cnt: int[0..2] = 0
        state max_ab: int[0..2] = 0
        state prop_val: int[1..2] = self.id + 1

    role Acceptor(2):
        state promised: int[0..2] = 0
        state acc_ballot: int[0..2] = 0
        state acc_val: int[0..2] = 0
        state accepted_b1_v1: bool = False
        state accepted_b2_v2: bool = False

    message Prepare(b: int[2..2], pid: int[1..1])
    message Promise(b: int[2..2], aid: int[0..1], ab: int[0..2], av: int[0..2])
    message Accept(b: int[1..2], v: int[1..2])

    network: async, drop, duplicate, reorder
    max_inflight: 6
    bound: 10

    action Proposer.propose_b1(self):
        when self.id == 0 and self.phase == 0
        self.phase = 2
        broadcast Acceptor: Accept(b=1, v=1)

    action Proposer.prepare_b2(self):
        when self.id == 1 and self.phase == 0
        self.phase = 1
        broadcast Acceptor: Prepare(b=2, pid=1)

    action Acceptor.on_prepare(self) on recv Prepare(b, pid):
        if b > self.promised:
            self.promised = b
            send Proposer[pid]: Promise(b=b, aid=self.id, ab=self.acc_ballot, av=self.acc_val)

    action Proposer.on_promise(self) on recv Promise(b, aid, ab, av):
        if self.phase == 1 and b == 2 and ((self.prom_mask & (1 << aid)) == 0):
            self.prom_mask = self.prom_mask | (1 << aid)
            self.prom_cnt = self.prom_cnt + 1
            if ab > self.max_ab and av > 0:
                self.max_ab = ab
                self.prop_val = av
            if self.prom_cnt >= 2:
                self.phase = 2
                broadcast Acceptor: Accept(b=2, v=self.prop_val)

    action Acceptor.on_accept(self) on recv Accept(b, v):
        if b >= self.promised:
            self.promised = b
            self.acc_ballot = b
            self.acc_val = v
            if b == 1 and v == 1:
                self.accepted_b1_v1 = True
            if b == 2 and v == 2:
                self.accepted_b2_v2 = True

    invariant Agreement:
        not ((forall a in Acceptor: a.accepted_b1_v1) and (forall a in Acceptor: a.accepted_b2_v2))

    reachable CanChooseV1:
        forall a in Acceptor: a.accepted_b1_v1

    reachable CanChooseV2:
        forall a in Acceptor: a.accepted_b2_v2

def main() -> int:
    return 0
`
	rep := checkProto(t, safeSrc)
	if !rep.OK() {
		t.Fatalf("expected safe Single-Decree Paxos to pass, got errors: %v", rep.Errors())
	}
	if rep.Proved != 3 {
		t.Fatalf("expected 3 proved checks (Agreement + 2 reachables), got %d", rep.Proved)
	}

	// Buggy variant: Acceptor ignores `b >= self.promised` when accepting.
	buggySrc := strings.Replace(safeSrc, "if b >= self.promised:", "if True:", 1)
	bugRep := checkProto(t, buggySrc)
	if bugRep.OK() {
		t.Fatalf("expected buggy Single-Decree Paxos to fail Agreement")
	}
}

func TestNetworkFaultsFIFOvsReorderAndDuplicate(t *testing.T) {
	// Protocol that sends M1 then M2; safe under FIFO, fails under reorder!
	base := `
protocol OrderCheck:
    role Sender(1):
        state sent: bool = False

    role Receiver(1):
        state got_first: bool = False
        state bad_order: bool = False

    message M1()
    message M2()

    network: %s
    max_inflight: 4
    bound: 5

    action Sender.go(self):
        when not self.sent
        self.sent = True
        send Receiver[0]: M1()
        send Receiver[0]: M2()

    action Receiver.on_m1(self) on recv M1():
        self.got_first = True

    action Receiver.on_m2(self) on recv M2():
        if not self.got_first:
            self.bad_order = True

    invariant InOrder:
        forall r in Receiver: not r.bad_order

    reachable GotFirst:
        exists r in Receiver: r.got_first

def main() -> int:
    return 0
`
	fifoRep := checkProto(t, strings.Replace(base, "%s", "fifo", 1))
	if !fifoRep.OK() {
		t.Fatalf("expected OrderCheck to pass under fifo, got: %v", fifoRep.Errors())
	}
	reorderRep := checkProto(t, strings.Replace(base, "%s", "async, reorder", 1))
	if reorderRep.OK() {
		t.Fatalf("expected OrderCheck to fail under async/reorder")
	}

	// Duplicate fault test: counter increments on each delivery; safe without duplicate, fails with duplicate!
	dupBase := `
protocol DupCheck:
    role Sender(1):
        state sent: bool = False
    role Receiver(1):
        state count: int[0..2] = 0
    message Ping()
    network: %s
    max_inflight: 2
    bound: 4
    action Sender.send_once(self):
        when not self.sent
        self.sent = True
        send Receiver[0]: Ping()
    action Receiver.on_ping(self) on recv Ping():
        when self.count < 2
        self.count = self.count + 1
    invariant AtMostOnce:
        forall r in Receiver: r.count <= 1
    reachable Delivered:
        exists r in Receiver: r.count == 1
def main() -> int:
    return 0
`
	noDup := checkProto(t, strings.Replace(dupBase, "%s", "async", 1))
	if !noDup.OK() {
		t.Fatalf("expected DupCheck to pass without duplicate, got: %v", noDup.Errors())
	}
	withDup := checkProto(t, strings.Replace(dupBase, "%s", "async, duplicate", 1))
	if withDup.OK() {
		t.Fatalf("expected DupCheck to fail with duplicate enabled")
	}
}

func TestBudgetExceededReportsUnknownAndFails(t *testing.T) {
	// Deliberately tiny max_states so BFS hits budget before bound.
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
	rep := checkProto(t, src)
	if rep.OK() {
		t.Fatalf("expected budget-exceeded protocol to NOT report OK")
	}
	if rep.Unknown == 0 || !rep.Protocols[0].BudgetExceeded {
		t.Fatalf("expected Unknown>0 and BudgetExceeded=true, got unknown=%d budget=%v", rep.Unknown, rep.Protocols[0].BudgetExceeded)
	}

	// Even with no invariants and an already-witnessed reachable, budget exhaustion must fail.
	reachOnly := `
protocol TinyBudgetReachOnly:
    role Node(3):
        state x: int[0..5] = 0
    network: async
    max_inflight: 0
    bound: 10
    max_states: 100
    action Node.inc(self):
        when self.x < 5
        self.x = self.x + 1
    reachable ReachedOne:
        exists n in Node: n.x == 1
def main() -> int:
    return 0
`
	rep2 := checkProto(t, reachOnly)
	if rep2.OK() {
		t.Fatalf("expected budget-exceeded reachable-only protocol to NOT report OK")
	}
	if rep2.Unknown == 0 || !rep2.Protocols[0].BudgetExceeded {
		t.Fatalf("expected Unknown>0 and BudgetExceeded=true for reachable-only protocol")
	}
}

func TestVacuousProtocolAndUnreachableRejected(t *testing.T) {
	vacuous := `
protocol DeadProto:
    role Node(1):
        state x: int[0..1] = 0
    network: async
    bound: 4
    action Node.never(self):
        when False
        self.x = 1
    invariant TriviallyTrue:
        forall n in Node: n.x == 0
def main() -> int:
    return 0
`
	rep := checkProto(t, vacuous)
	if rep.OK() {
		t.Fatalf("expected vacuous protocol to be rejected")
	}

	// Network faults (e.g. crash/partition) must NOT hide a vacuous protocol whose actions never fire.
	vacuousWithFaults := `
protocol DeadProtoWithCrash:
    role Node(2):
        state x: int[0..1] = 0
    network: async, crash, partition
    bound: 4
    action Node.never(self):
        when False
        self.x = 1
    invariant TriviallyTrue:
        forall n in Node: n.x == 0
def main() -> int:
    return 0
`
	repFaults := checkProto(t, vacuousWithFaults)
	if repFaults.OK() {
		t.Fatalf("expected vacuous protocol with network faults to be rejected")
	}

	unreach := `
protocol UnreachProto:
    role Node(1):
        state x: int[0..1] = 0
    network: async
    bound: 4
    action Node.noop(self):
        when self.x == 0
        self.x = 0
    reachable Impossible:
        exists n in Node: n.x == 1
def main() -> int:
    return 0
`
	rep2 := checkProto(t, unreach)
	if rep2.OK() {
		t.Fatalf("expected unreachable witness check to fail")
	}
}

func TestStateBoundsViolationCaught(t *testing.T) {
	src := `
protocol OverflowProto:
    role Node(1):
        state x: int[0..1] = 0
    network: async
    bound: 4
    action Node.inc(self):
        self.x = self.x + 1
    invariant Dummy:
        forall n in Node: n.x >= 0
def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if rep.OK() {
		t.Fatalf("expected state bounds violation to fail verification")
	}
	foundBounds := false
	for _, c := range rep.Protocols[0].Checks {
		if c.Kind == "bounds" && c.Status == dist.StatusFailed {
			foundBounds = true
		}
	}
	if !foundBounds {
		t.Fatalf("expected bounds failure check, got: %+v", rep.Protocols[0].Checks)
	}
	if rep.Protocols[0].Exhaustive {
		t.Fatalf("aborted search must not claim Exhaustive=true")
	}
	for _, c := range rep.Protocols[0].Checks {
		if c.Kind == "invariant" && c.Status == dist.StatusProved {
			t.Fatalf("aborted search must not report unchecked invariant %s as PROVED", c.Name)
		}
	}
}

func TestPartitionBlocksAndHealRestores(t *testing.T) {
	src := `
protocol PartitionCheck:
    role Sender(1):
        state sent: bool = False
    role Receiver(1):
        state got: bool = False
    message Hello()
    network: async, partition
    max_inflight: 2
    bound: 4
    action Sender.send_hi(self):
        when not self.sent
        self.sent = True
        send Receiver[0]: Hello()
    action Receiver.on_hi(self) on recv Hello():
        self.got = True
    invariant Valid:
        forall r in Receiver: r.got or not r.got
    reachable Delivered:
        exists r in Receiver: r.got
    reachable CanPartition:
        exists s in Sender: s.partitioned
def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if !rep.OK() {
		t.Fatalf("expected PartitionCheck to pass, got: %v", rep.Errors())
	}
}

func TestProtocolIffOperator(t *testing.T) {
	src := `
protocol IffCheck:
    role Node(1):
        state a: bool = False
        state b: bool = False
    network: async
    bound: 3
    action Node.flip(self):
        when not self.a
        self.a = True
        self.b = True
    invariant BiImplication:
        forall n in Node: n.a <=> n.b
    reachable Flipped:
        exists n in Node: n.a <=> True
def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if !rep.OK() {
		t.Fatalf("expected IffCheck to pass, got: %v", rep.Errors())
	}
}

func TestIntermediateIntegerOverflowRejected(t *testing.T) {
	src := `
protocol IntOverflow:
    role Node(1):
        state x: int[0..1] = 0
    network: async
    bound: 3
    action Node.wrap(self):
        self.x = (9223372036854775807 + 1) + 9223372036854775807 + 1
    invariant Dummy:
        forall n in Node: n.x >= 0
def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if rep.OK() {
		t.Fatalf("expected intermediate int64 overflow to fail verification")
	}
}

func TestInflightLimitPrunesInsteadOfPartialDrop(t *testing.T) {
	// Broadcast to 2 nodes with max_inflight=1 must NOT silently drop the 2nd
	// message and witness a partial-send state.
	src := `
protocol NoSilentDrop:
    role Sender(1):
        state sent: bool = False
    role Receiver(2):
        state got: bool = False
    message Ping()
    network: async
    max_inflight: 1
    bound: 4
    action Sender.bcast(self):
        when not self.sent
        self.sent = True
        broadcast Receiver: Ping()
    action Receiver.on_ping(self) on recv Ping():
        self.got = True
    reachable PartialSent:
        exists r in Receiver: r.got
def main() -> int:
    return 0
`
	rep := checkProto(t, src)
	if rep.OK() {
		t.Fatalf("expected PartialSent to be unreachable when broadcast exceeds max_inflight=1")
	}
}

func TestProtocolSemaErrors(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "unbounded int state",
			src: `
protocol BadInt:
    role N(1):
        state x: int = 0
    action N.a(self):
        self.x = 1
def main() -> int:
    return 0
`,
			want: "explicit finite bounds",
		},
		{
			name: "fifo and reorder conflict",
			src: `
protocol BadNet:
    role N(1):
        state x: int[0..1] = 0
    network: fifo, reorder
    action N.a(self):
        self.x = 1
def main() -> int:
    return 0
`,
			want: "cannot combine fifo and reorder",
		},
		{
			name: "unknown role in action",
			src: `
protocol BadRole:
    role N(1):
        state x: int[0..1] = 0
    action Ghost.a(self):
        self.x = 1
def main() -> int:
    return 0
`,
			want: "unknown role",
		},
		{
			name: "message arg count mismatch",
			src: `
protocol BadMsg:
    role N(1):
        state x: int[0..1] = 0
    message M(a: int[0..1], b: bool)
    action N.a(self):
        send N[0]: M(a=1)
def main() -> int:
    return 0
`,
			want: "expects 2 field(s), got 1",
		},
		{
			name: "deep_quantifier_nesting",
			src: `
protocol DeepQuant:
    role N(4):
        state x: int[0..1] = 0
    network: async
    action N.step(self):
        self.x = 1
    invariant TooDeep:
        forall a in N: forall b in N: forall c in N: forall d in N: forall e in N: a.x == 0
def main() -> int:
    return 0
`,
			want: "quantifier nesting depth",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog, err := parser.Parse("bad.anm", tc.src)
			if err != nil {
				t.Fatalf("unexpected parse error: %v", err)
			}
			_, err = sema.Check(prog)
			if err == nil {
				t.Fatalf("expected semantic error containing %q, got nil", tc.want)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected error containing %q, got %q", tc.want, err.Error())
			}
		})
	}
}
