# Concurrent UDP TFTP Server

[Open tftp_server.anm in the Playground](https://anima.anzupop.com/playground.html#example=tftp_server)

A concurrent UDP Trivial File Transfer Protocol server implementing RFC 1350 and the RFC 1123 §4.2.3.1 fix for the Sorcerer's Apprentice Syndrome. Each transfer runs in its own worker with an ephemeral UDP Transfer Identifier (TID), timeout-based retransmission, `octet` and `netascii` modes, and an in-memory file store.

```
anima run examples/tftp_server.anm                               # built-in self-test (11 checks)
anima run examples/tftp_server.anm -- server 127.0.0.1 6969      # listen on UDP until killed
```

In `server` mode, the server prints `tftp_server listening on <host>:<port>` and handles concurrent `RRQ` / `WRQ` transfers until killed. Self-test mode exits 0 on pass and 1 on failure.

## Protocol behaviour

- **Opcodes**: `RRQ` (1), `WRQ` (2), `DATA` (3), `ACK` (4), `ERROR` (5).
- **Modes**: `octet` (raw binary) and `netascii` (CRLF / LF line-ending conversion).
- **Ephemeral TIDs**: the main listener receives `RRQ` / `WRQ` on the well-known port and spawns a worker thread that binds an ephemeral UDP port (`port = 0`) for the transfer. Packets from an unexpected peer address/port receive `ERROR(5)` (Unknown transfer ID) without aborting the transfer.
- **Retransmission and Sorcerer's Apprentice prevention (RFC 1123 §4.2.3.1)**:
  - During `RRQ`, the sender retransmits the current `DATA` block **only on timeout** (200 ms, up to 5 retries), never upon receiving a duplicate `ACK` for an already-acknowledged block.
  - During `WRQ`, after acknowledging the final short block (`< 512` bytes), the server dallies for 300 ms (exceeding the 200 ms retransmit interval) to re-ACK if the final `ACK` was lost.
- **Storage limits**: the in-memory store enforces at most `32` files and `2 MiB` total stored bytes, returning `ERROR(3)` (Disk full or allocation exceeded) when exceeded while still permitting 0-byte `WRQ` uploads when file slots remain.

## Formal models and what is proved

All applicable checks pass (`487` SPARK VCs, `0` failed, `0` unknown; `2` LTS systems, `0` typestate errors; `1` WF-net):

- **Sorcerer's Apprentice prevention (`system SorcererApprenticeModel`).** Composes `monitor RrqSender` with the peer acknowledgement model and proves `deadlock_free` and `satisfies NoSorcererApprentice`: receiving a duplicate `ACK` can never trigger a `retransmit_data` transition; only a timeout can. The negative counterpart `tests/bugs/lts_tftp_sorcerers_apprentice.anm` models the classic RFC 1350 bug and is rejected by `NoSorcererApprentice`.
- **Store exclusion and liveness (`system TftpServerModel`).** Composes two `TftpTransferFlow` workers with `monitor StoreGate` and proves `deadlock_free`, `satisfies StoreExclusion`, `progress MustReleaseStore`, and `ltl: always (worker_a.acquire -> eventually worker_a.release)`.
- **Workflow soundness (`workflow TftpTransferFlow`).** Proved bounded, 1-safe, sound, and short-circuit L4-live as a Petri WF-net.
- **Packet parsing, block numbering, and bounds.** Every `ByteView` read/slice in opcode/mode/block parsing and `netascii` conversion is proved in bounds with terminating loops; block numbers (`0..65535`) and storage totals are proved overflow-free. See [contracts.md](../contracts.md).
- **Socket ownership.** The listener socket and every worker's ephemeral UDP socket are uniquely owned and closed on every path (including error and timeout paths). See [ownership.md](../ownership.md).

## What is not proved

- **Block-number wraparound past 65535 blocks (~32 MiB)**: transfers are bounded by the 2 MiB in-memory store limit; RFC 2347 option negotiation (`blksize`, `tsize`, `timeout`) is not implemented.
- **Link-level timing guarantees**: timeout durations (200 ms retransmit, 300 ms dally) are chosen for local/LAN testing and are not formally verified against arbitrary network latency.
- **Persistence and authentication**: files are stored in memory only, and TFTP itself has no authentication or encryption.
