# Distributed protocol model checking

A `protocol` block specifies a bounded distributed system — roles with finite local state, typed messages, explicit network fault assumptions, actions, safety invariants, and reachability witnesses — and is checked by Anima's fifth verification kernel (`internal/verify/dist`) before anything runs.

The checker performs deterministic explicit-state breadth-first search (BFS) in pure Go with no external solver. When an invariant fails, it returns a shortest counterexample trace (and renders it as a Mermaid sequence diagram in `anima check`, `anima uml`, and `anima studio`). When a search hits its state budget or aborts on a bounds error, unchecked properties are reported `UNKNOWN` and fail `anima check`, `anima run`, and `anima build`.

## Syntax

```
protocol TwoPhaseCommit:  # distributed protocol for the bounded model checker
    role Coordinator(1):  # exactly one coordinator node
        state phase: int[0..2] = 0  # 0 collecting votes, 1 committed, 2 aborted
        state yes_mask: int[0..3] = 0  # bitmask of participants that voted yes
        state prepared_sent: bool = False  # whether Prepare has been broadcast

    role Participant(2):  # two participant nodes
        state phase: int[0..3] = 0  # 0 init, 1 voted yes, 2 committed, 3 aborted

    message Prepare(r: int[0..0])  # message: ask participants to prepare
    message VoteYes(from_id: int[0..1])  # message: a participant votes yes
    message VoteNo(from_id: int[0..1])  # message: a participant votes no
    message Commit(r: int[0..0])  # message: decision to commit
    message Abort(r: int[0..0])  # message: decision to abort

    network: async, drop, duplicate, reorder, crash  # adversarial network: may drop, duplicate, reorder, crash
    max_inflight: 4  # at most 4 messages in flight
    bound: 8  # explore executions up to 8 steps

    action Coordinator.send_prepare(self):  # coordinator action: start the round
        when not self.prepared_sent and self.phase == 0  # enabled only once, before any decision
        self.prepared_sent = True  # remember that Prepare was sent
        broadcast Participant: Prepare(r=0)  # send Prepare to every participant

    action Participant.vote_yes(self) on recv Prepare(r):  # participant action: vote yes on Prepare
        when self.phase == 0  # only vote once
        self.phase = 1  # mark as voted yes
        send Coordinator[0]: VoteYes(from_id=self.id)  # reply to coordinator 0 with this node's id

    action Participant.vote_no(self) on recv Prepare(r):  # participant action: vote no on Prepare (nondeterministic choice)
        when self.phase == 0  # only vote once
        self.phase = 3  # a no vote aborts locally
        send Coordinator[0]: VoteNo(from_id=self.id)  # reply with a no vote

    action Coordinator.on_yes(self) on recv VoteYes(from_id):  # coordinator action: triggered by a yes vote
        when self.phase == 0  # ignore votes after deciding
        self.yes_mask = self.yes_mask | (1 << from_id)  # set this participant's bit
        if self.yes_mask == 3:  # both participants voted yes
            self.phase = 1  # decide commit
            broadcast Participant: Commit(r=0)  # tell every participant

    action Coordinator.on_no(self) on recv VoteNo(from_id):  # coordinator action: triggered by a no vote
        when self.phase == 0  # ignore votes after deciding
        self.phase = 2  # decide abort
        broadcast Participant: Abort(r=0)  # tell every participant

    action Participant.on_commit(self) on recv Commit(r):  # participant action: apply Commit
        self.phase = 2  # mark as committed

    action Participant.on_abort(self) on recv Abort(r):  # participant action: apply Abort
        self.phase = 3  # mark as aborted

    invariant Atomicity:  # safety invariant over all reachable states
        forall p1 in Participant, p2 in Participant:  # for every pair of participants
            not (p1.phase == 2 and p2.phase == 3)  # never one committed while another aborted

    reachable CanCommit:  # reachability check: commit is actually possible
        exists p in Participant: p.phase == 2  # some participant can commit

    reachable CanAbort:  # reachability check: abort is actually possible
        exists p in Participant: p.phase == 3  # some participant can abort
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-commit)

## Roles, state, and messages

- `role Name(N):` declares `N` indexed nodes (`0..N-1`) of that role (`1 <= N <= 6`, total nodes across all roles `<= 8`). Each node has an implicit read-only integer `self.id` in `0..N-1`.
- Every `state` variable and `message` field must have a finite scalar type: `bool` or a bounded integer `int[lo..hi]` (or a type alias resolving to one). Unbounded `int` is rejected by the semantic checker.
- `state` initializers may reference `self.id` (for example `state prop_val: int[1..2] = self.id + 1`).
- Every write to a state variable, every message field argument, and every intermediate integer arithmetic operation (`+`, `-`, `*`, `/`, `%`, `<<`) is checked against its declared range and `int64` overflow. A violation fails verification with a concrete trace to the offending transition.

## Network fault models and bounds

| Option | Meaning |
|---|---|
| `async` | Messages may be delivered in any order (default). |
| `fifo` | Per `(sender, receiver)` pair, only the earliest in-flight message can be delivered next. Cannot be combined with `reorder`. |
| `drop` | Any in-flight message may be dropped by the network. |
| `duplicate` | Delivering a message may also leave a copy in flight. |
| `reorder` | Explicit unordered delivery (mutually exclusive with `fifo`). |
| `crash` | Nodes may crash (stop executing and receiving) up to `max_crashes` total crashed nodes. |
| `partition` | Nodes may be isolated into a separate partition and later healed; messages across partitions are blocked. |

Exploration bounds:

- `max_inflight: N` (`0..16`, default `4`): maximum packets in flight simultaneously. Transitions that would exceed `max_inflight` are pruned (never silently turned into partial drops), and `exhaustive` becomes `false`.
- `max_crashes: N` (`0..total_nodes`, default `1` when `crash` is enabled): maximum number of nodes that may crash in a run.
- `bound: D` (`1..64`, default `12`): maximum BFS transition depth.
- `max_states: S` (`100..500000`, default `100000`): maximum distinct states explored. If exhausted before completing `bound`, verification reports `UNKNOWN` and fails.

## Actions

- Internal actions: `action Role.name(self):` with optional `when <guard>` and body statements (`self.f = expr`, `if / elif / else`, `send Role[idx]: Msg(...)`, `broadcast Role: Msg(...)`, `broadcast_others Role: Msg(...)`).
- Receive handlers: `action Role.name(self) on recv Msg(p1, p2):` bind message fields to local names and fire when a matching packet is delivered to a non-crashed node of `Role`.

## Invariants, reachability, and vacuity

- `invariant Name:` is checked on every reachable state up to `bound`. Formulas support `forall x in Role: ...`, `exists x in Role: ...`, `not`, `and`, `or`, `=>`, `<=>`, and scalar comparisons. Quantifier nesting depth is capped at `4`.
- `reachable Name:` succeeds when at least one reachable state satisfies the formula (emitting a shortest witness trace) and fails if no state up to `bound` witnesses it.
- **Vacuity check:** if a protocol declares no `reachable` checks and no protocol action (`action`, `recv`, or `duplicate`) ever fires from the initial state — even if network faults (`crash`, `partition`) generate extra states — the protocol is rejected as vacuous.

## Classic protocol benchmarks in this repository

- **Two-Phase Commit (2PC):** verified safe under `async, drop, duplicate, reorder, crash` (`internal/verify/dist/dist_test.go`); negative bug test `tests/bugs/dist_2pc_unilateral_commit.anm` catches a prepared participant committing unilaterally.
- **Raft leader election:** embedded directly in [`examples/mini_redis_raft.anm`](https://anima.anzupop.com/playground.html#example=mini_redis_raft) (`protocol RaftElection`, proving `ElectionSafety` and witnessing `LeaderElected` under `async, drop, duplicate, reorder, crash`); negative bug test `tests/bugs/dist_raft_split_brain.anm` catches a missing `voted_for` check causing split brain.
- **Single-Decree Paxos:** verified safe `Agreement` with `CanChooseV1` and `CanChooseV2` witnesses (`TestSingleDecreePaxosSafeAndBug`); negative bug test `tests/bugs/dist_paxos_agreement_violation.anm` catches an Acceptor ignoring `b >= self.promised`.
