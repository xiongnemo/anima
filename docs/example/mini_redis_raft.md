# Mini Redis with 3-Node Raft Replication

[Open mini_redis_raft.anm in the Playground](https://anima.anzupop.com/playground.html#example=mini_redis_raft)

A 3-node Raft-replicated Mini Redis cluster over TCP (client RESP2) and UDP (inter-node Raft RPCs). It supports leader election, quorum log replication, follower write rejection (`-ERR not leader`), automatic failover on leader crash (`SIGKILL`), and log catch-up when a restarted node rejoins. It is compatible with `redis-cli` (including `--pipe`) and Python `redis-py`.

```
anima run examples/mini_redis_raft.anm                                              # built-in 3-node self-test
anima run examples/mini_redis_raft.anm -- node <id> <resp_port> <p0> <p1> <p2> [cluster_token]
```

`<id>` is `0`, `1`, or `2`; `<resp_port>` is the node's TCP port for Redis clients; `<p0> <p1> <p2>` are the three nodes' UDP ports for Raft RPCs; `[cluster_token]` is an optional shared secret authenticating peer UDP messages (defaults to `local-raft-cluster`).

## Protocol and Raft behaviour

- **Client commands**: supports the same RESP2 and inline command subset as [Mini Redis](mini_redis.md) (`PING`, `ECHO` including raw binary `--pipe` sentinels, `GET`, `SET`, `DEL`, `EXISTS`, `INCR`, `DECR`, `INCRBY`, `DECRBY`, `MGET`, `MSET`, `KEYS`, `DBSIZE`, `FLUSHDB`, `CLIENT`, `HELLO 2`, `COMMAND`, `QUIT`, plus HTTP cross-protocol rejection).
- **Stateless frontend commands**: `PING`, `ECHO`, `CLIENT`, `HELLO`, `COMMAND`, and `QUIT` are answered directly at the TCP frontend without going through the Raft log.
- **Replicated writes**: `SET`, `DEL`, `INCR`, `DECR`, `INCRBY`, `DECRBY`, `MSET`, and `FLUSHDB` are validated for valid UTF-8 (before JSON encoding) and UDP payload size, appended to the leader's log, replicated to a majority (2 of 3 nodes), and applied to the state machine only after commit. Followers reject writes with `-ERR not leader`.
- **Leader election and Raft §8 safety**: election timeouts are staggered per node id; upon winning an election, the new leader appends a no-op entry in its current term so entries from earlier terms can be safely committed once replicated to a quorum.
- **Peer RPC authentication**: every UDP `RequestVote`, `VoteReply`, `AppendEntries`, and `AppendReply` carries `cluster_token` and is dropped if the token does not match.

## Formal models and what is proved

All applicable checks pass (`919` SPARK VCs, `0` failed, `0` unknown; `2` LTS systems, `0` typestate errors; `1` WF-net; `1` distributed protocol model):

- **Distributed Raft election (`protocol RaftElection`).** Bounded explicit-state model checking of 3 Raft nodes over an asynchronous network with `drop`, `duplicate`, `reorder`, and `crash` (`max_crashes: 1`, `max_inflight: 4`, `bound: 6`). Proves `ElectionSafety` (at most one leader per term) and witnesses `LeaderElected`. See [protocols.md](../protocols.md).
- **Election safety (`system RaftElectionModel`).** Composes `monitor ElectionBallot` (tracking `voted` and `leaders` in a single term) with three candidate machines (`n0`, `n1`, `n2`). Model-checked `deadlock_free` and `satisfies ElectionSafety` (at most one leader can be elected in a term).
- **Commit exclusion and liveness (`system RaftClusterModel`).** Composes two `workflow RaftWriteFlow` workers with `monitor CommitGate`. Model-checked `deadlock_free`, `satisfies CommitExclusion`, `progress MustReleaseCommit`, and `ltl: always (worker_a.acquire -> eventually worker_a.release)`.
- **Workflow soundness (`workflow RaftWriteFlow`).** Proved bounded, 1-safe, sound, and short-circuit L4-live as a Petri WF-net.
- **Wire parsing, UTF-8 validation, and arithmetic.** Every `ByteView` read/slice in RESP2, inline parsing, raw binary ECHO, and `is_valid_utf8` is proved in bounds with strict `decreases` termination; all integer arithmetic is proved overflow-free. See [contracts.md](../contracts.md).
- **Resource ownership.** All TCP listeners/streams, UDP sockets, and thread pools are owned uniquely and closed on every path. See [ownership.md](../ownership.md).

## What is not proved

- **End-to-end linearizability and Raft Log Matching across the live UDP network**: `RaftElectionModel` verifies single-term election safety at the LTS model level, not the full multi-term network implementation. Fault tolerance is tested via multi-process VM and native E2E tests (`TestE2EMiniRedisRaftCluster`) including `SIGKILL` leader failover and node restart.
- **Read linearizability**: `GET`, `MGET`, `EXISTS`, `KEYS`, and `DBSIZE` read from the local applied state machine without a leader lease or `ReadIndex` round-trip, so a partitioned former leader can serve stale reads until it steps down.
- **Disk persistence and log compaction**: the Raft log and key-value store live in memory only, and logs are not snapshotted.
- **Fixed cluster size**: membership is fixed to 3 nodes (`id` in `0..2`); dynamic reconfiguration is not supported.
