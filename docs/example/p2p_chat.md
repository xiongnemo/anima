# Leaderless P2P Chat Node

[Open p2p_chat.anm in the Playground](https://anima.anzupop.com/playground.html#example=p2p_chat)

A leaderless peer-to-peer chat node with vector-clock causal delivery, dynamic peer discovery over UDP, and an embedded per-node HTTP + RFC 6455 WebSocket web UI. Every client is itself a full node with no central server or elected leader.

```
anima run examples/p2p_chat.anm                                                     # built-in self-test
anima run examples/p2p_chat.anm -- node <name> <http_port> <p2p_port> [seed_host:seed_p2p_port ...]
```

For example, to run a 3-node local mesh:

```
anima run examples/p2p_chat.anm -- node alice 8081 9001
anima run examples/p2p_chat.anm -- node bob   8082 9002 127.0.0.1:9001
anima run examples/p2p_chat.anm -- node carol 8083 9003 127.0.0.1:9002
```

Open `http://127.0.0.1:8081/`, `http://127.0.0.1:8082/`, and `http://127.0.0.1:8083/` in a browser; each node serves its own live WebSocket chat UI, displays its active peer list and vector clock, and allows joining additional peers at runtime.

## Protocol and architecture

- **Vector-clock causal delivery (`vc_is_ready`, `causal_receive`)**:
  - Each node maintains `local_vc: map[str, int]`. Sending a message increments `local_vc[self]` and attaches a snapshot of `local_vc` to `ChatMsg`.
  - An incoming message `m` from `sender` is delivered only when `m.vc[sender] == local_vc[sender] + 1` and for every other node `k != sender`, `m.vc[k] <= local_vc[k]`.
  - Messages arriving ahead of their causal dependencies are held in `holdback` (bounded at 256 messages) and drained in causal order once missing predecessors arrive.
- **Dynamic membership & anti-entropy over UDP (`p2p_port`)**:
  - `join`: introduces a node to a seed peer; the seed adds the newcomer, gossips the `join` to existing peers, and replies with `peers` (full known peer list plus delivered message history).
  - `peers`: merges newly discovered peers (introducing itself to them for transitive mesh discovery) and feeds any unseen messages into `causal_receive`.
  - `chat`: deduplicates by `msg_id`, gossips once to known peers, and feeds into `causal_receive`.
  - `leave`: sent on graceful shutdown so peers remove the departing node.
  - Periodic anti-entropy sync broadcasts `peers` + history every ~2 seconds so missed UDP packets recover automatically.
- **Per-node HTTP & RFC 6455 WebSocket UI (`http_port`)**:
  - `GET /`: serves the embedded HTML/CSS/JS chat UI.
  - `GET /api/state`: returns JSON `{node, addr, version, vc, peers, messages, holdback_count}`.
  - `POST /api/send`: sends a chat message (`{"text":"..."}`).
  - `POST /api/join`: dynamically joins a peer (`{"peer":"host:p2p_port"}`).
  - `GET /ws` (`Upgrade: websocket`): performs the RFC 6455 handshake using pure verified SHA-1 + Base64 (`ws_accept_key`), accepts masked client text frames (`{"type":"send","text":"..."}` / `{"type":"join","peer":"..."}`), replies to Ping (`0x9`) with Pong (`0xA`), and pushes live state snapshots to connected browsers whenever the node's state version advances.

## Formal models and what is proved

All applicable checks pass (`660` SPARK VCs, `0` failed, `0` unknown; `2` LTS systems, `0` typestate errors; `1` WF-net):

- **Causal delivery safety & liveness (`system CausalDeliveryModel`).** Composes `monitor CausalBuffer` with an out-of-order network (`CausalNet`) where `m2` (causally depending on `m1`) may arrive before `m1`. Proves `deadlock_free`, `satisfies CausalOrder` (`deliver_m2` can never occur before `deliver_m1`), `progress BothDelivered`, and `ltl: always (recv_m2 -> eventually deliver_m2)`. The negative counterpart `tests/bugs/lts_p2p_causal_violation.anm` omits the `del_m1 == 1` guard and is rejected by `CausalOrder`.
- **State exclusion & liveness (`system NodeStateModel`).** Composes two `workflow P2pEventFlow` workers with `monitor StateGate` and proves `deadlock_free`, `satisfies StateExclusion`, `progress MustReleaseState`, and `ltl: always (worker_a.acquire -> eventually worker_a.release)`.
- **Workflow soundness (`workflow P2pEventFlow`).** Proved bounded, 1-safe, sound, and short-circuit L4-live as a Petri WF-net.
- **Pure verified SHA-1, Base64, WebSocket framing, HTTP parsing, and holdback drain.** Every `ByteView` read/slice, 32-bit bitwise rotation, schedule index, and mask XOR is statically proved in bounds and overflow-free with strict `decreases` termination. See [contracts.md](../contracts.md).
- **Resource ownership.** Every `TcpListener`, `TcpStream`, `UdpSocket`, and `ThreadPool` has a single owner and is closed/shut down on every path. See [ownership.md](../ownership.md).

## What is not proved

- **NAT traversal and internet-scale mesh routing**: nodes communicate directly over UDP (`host:p2p_port`) on reachable addresses without STUN/ICE/TURN hole-punching or DHT routing.
- **Peer authentication and transport encryption**: UDP gossip and HTTP/WebSocket run in plaintext (`ws://` / `http://`) without TLS or cryptographic message signatures.
- **Unbounded history / UDP packet size**: anti-entropy sync bundles delivered history into a single JSON UDP packet (`<= 60_000` bytes); long-running rooms would require paginated sync or compaction.
- **WebSocket binary/fragmented frames and large client frames**: `parse_ws_frame` handles single-frame text/ping/close client frames up to 65,535 bytes and rejects 64-bit extended client lengths or embedded NUL bytes; server-to-client state snapshots support 7-bit, 16-bit, and 64-bit RFC 6455 frame lengths up to 4 MiB.
- **No persistence**: message history and vector clocks are in-memory only; restarting a node with the same name clears its local clock until peers sync history.
