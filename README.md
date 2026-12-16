# Anima (`.anm` / `.anbc`)

Anima is a general-purpose language in which the model of a program and the program are one source file. Data contracts, state machines, concurrency, workflows, relational models and distributed protocols are written next to the code, and five verification kernels check them before anything runs. `anima run` and `anima build` refuse a program that `anima check` does not pass.

The verifier is written in Go with no external solver, and the whole toolchain is one static binary.

```
type Money = int[0..1_000_000]  # refinement type: an amount from 0 to 1,000,000

entity Account:  # UML entity (class) holding an account's money
    balance: Money  # spendable balance
    escrow:  Money  # money reserved in escrow
    invariant: balance + escrow <= 1_000_000  # class invariant: the total never exceeds the cap

def lock_funds(mut acc: Account, amt: int[1..10_000]) -> bool:  # move amt from balance to escrow; mut = may modify acc
    ensures: acc.balance + acc.escrow == old(acc.balance) + old(acc.escrow)  # postcondition: total money is conserved
    if acc.balance >= amt:  # only lock if there is enough balance
        acc.balance = acc.balance - amt  # take the money out of the balance
        acc.escrow = acc.escrow + amt  # put it into escrow
        return True  # report success
    return False  # not enough balance: change nothing

def main() -> int:  # program entry point
    acc = Account(balance=500, escrow=0)  # construct an Account with named fields
    ok = lock_funds(mut acc, 120)  # call the verified function, passing acc mutably
    print(ok, acc.balance, acc.escrow)  # prints: True 380 120
    return 0  # exit status 0 means success
```

`anima check` proves the ranges, the invariant, the `ensures` and that no operation overflows; the program prints `True 380 120` on both backends. Write `acc.escrow + amt + 1` instead and the check fails with a counterexample (`acc.balance=1, acc.escrow=999999, amt=1`).

## What is checked

| Kernel | Checks | Details |
|---|---|---|
| **Contracts** (SPARK-style weakest preconditions, own SMT solver) | range types `int[lo..hi]`, `requires` / `ensures` / `old(...)`, entity `invariant`s, int64 overflow, index, map-key and byte-view bounds, exhaustive `match`, loop and recursion termination (`decreases`) | [docs/contracts.md](docs/contracts.md) |
| **FSP / LTS and ownership** | `monitor`, `machine` and `property` as labelled transition systems: safety, deadlock freedom, `progress`, bounded FLTL; one owner for every socket, file and thread pool, closed on every path | [docs/concurrency.md](docs/concurrency.md), [docs/ownership.md](docs/ownership.md) |
| **Petri / WF-net** | a `workflow` as a workflow net: boundedness, 1-safety, soundness (option to complete, proper completion, no dead transitions) | [docs/workflows.md](docs/workflows.md) |
| **Bounded relational** (Alloy/Kodkod-style CDCL) | `model` / `fact` / `assert` / `run` over finite scopes: concrete counterexample graphs, vacuity and contradiction rejection | [docs/contracts.md](docs/contracts.md) |
| **Distributed protocol BMC** | `protocol` roles, typed messages and explicit network faults (`async`, `fifo`, `drop`, `duplicate`, `reorder`, `crash`, `partition`): safety `invariant`s, `reachable` witnesses, shortest Mermaid counterexamples | [docs/protocols.md](docs/protocols.md) |

Before the kernels, the semantic checker settles the type of every value and refuses what the backends could not run as written: [docs/language.md](docs/language.md).

A verified program runs on a bytecode VM (`anima run`) or is compiled through C11 to a native executable (`anima build`). Both do the same thing, and tests run the same sources on both: [docs/backends.md](docs/backends.md).

## Quick start

```bash
# Build the single static binary (no Go dependencies outside the standard library)
CGO_ENABLED=0 go build -o anima ./cmd/anima

# Run the verification kernels, with the proofs explained
./anima check --explain examples/escrow_service.anm

# Run on the bytecode VM
./anima run examples/secure_gateway.anm

# Compile to a native executable (needs gcc, OpenSSL 3 headers and libgc: apt install libssl-dev libgc-dev)
./anima build -o /tmp/gateway examples/secure_gateway.anm && /tmp/gateway

# Bytecode disassembly, UML views, FSP / PNML exports
./anima disasm examples/escrow_service.anm
./anima uml --format mermaid examples/escrow_service.anm
./anima export --fsp /tmp/escrow.fsp --pnml /tmp/escrow.pnml examples/escrow_service.anm

# Web studio with diagrams and an animator
./anima studio examples/escrow_service.anm
```

## Documentation

> **Web docs & Quickstart:** [anima.anzupop.com](https://anima.anzupop.com/) (Landing page + searchable Language Reference & Standard Library)

| Document | What it covers |
|---|---|
| [docs/reference.md](docs/reference.md) | **Anima Language Reference** — complete syntax, types, contracts, entities, concurrency, workflows, Alloy models, distributed protocols, stdlib & CLI |
| [docs/language.md](docs/language.md) | variables, comparisons, calls, lambdas, values of unknown or open type, returns, `match` |
| [docs/contracts.md](docs/contracts.md) | what the contract kernel proves and what it knows: overflow, entities and aliases, element ranges, indexes, map keys, pipelines, byte views |
| [docs/ownership.md](docs/ownership.md) | handles: sockets, files, thread pools, futures, and `?` |
| [docs/concurrency.md](docs/concurrency.md) | monitors, machines, properties, progress |
| [docs/workflows.md](docs/workflows.md) | workflows: paths, `choice` / `merge`, `fork` / `join`, soundness |
| [docs/protocols.md](docs/protocols.md) | distributed protocols: roles, network faults, bounded model checking, 2PC / Raft / Paxos |
| [docs/stdlib.md](docs/stdlib.md) | Standard modules: text, files, collections, exact decimals, CSV, TOML, time zones, regex, LZ4, CLI, logging and bounded HTTP downloads |
| [docs/backends.md](docs/backends.md) | the VM, the native backend, what "the same on both" covers, the studio, the CLI |
| [docs/example/](docs/example/) | formal program specifications for every example: what each does, what is proved, and what is not |
| [docs/design.md](docs/design.md) | why the language exists and the decisions behind it |

## Examples

| Open in Playground | Docs | Shows |
|---|---|---|
| [`examples/orders_check.anm`](https://anima.anzupop.com/playground.html#example=orders_check) | [docs/example/orders_check.md](docs/example/orders_check.md) | a CLI with `std.argparse`: check a JSON order batch against an expected total in cents |
| [`examples/escrow_service.anm`](https://anima.anzupop.com/playground.html#example=escrow_service) | [docs/example/escrow_service.md](docs/example/escrow_service.md) | entities with invariants, a port protocol, a monitor with a safety property and progress, a sound workflow |
| [`examples/secure_gateway.anm`](https://anima.anzupop.com/playground.html#example=secure_gateway) | [docs/example/secure_gateway.md](docs/example/secure_gateway.md) | a network service: sockets, JSON decoding into entities, byte views, pipelines |
| [`examples/concurrent_http.anm`](https://anima.anzupop.com/playground.html#example=concurrent_http) | [docs/example/concurrent_http.md](docs/example/concurrent_http.md) | a concurrent HTTP server: each connection is moved into a worker of a thread pool |
| [`examples/agent_sandbox.anm`](https://anima.anzupop.com/playground.html#example=agent_sandbox) | [docs/example/agent_sandbox.md](docs/example/agent_sandbox.md) | a reference monitor for an LLM agent: budgets, an unreachable unapproved shell call, a sound tool workflow |
| [`examples/dining_philosophers_safe.anm`](https://anima.anzupop.com/playground.html#example=dining_philosophers_safe) | [docs/example/dining_philosophers_safe.md](docs/example/dining_philosophers_safe.md) | the asymmetric, deadlock-free dining philosophers |
| [`examples/single_lane_bridge.anm`](https://anima.anzupop.com/playground.html#example=single_lane_bridge) | [docs/example/single_lane_bridge.md](docs/example/single_lane_bridge.md) | the single-lane bridge: safety and progress |
| [`examples/readers_writers.anm`](https://anima.anzupop.com/playground.html#example=readers_writers) | [docs/example/readers_writers.md](docs/example/readers_writers.md) | fair readers-writers lock |
| [`examples/alloy_filesystem.anm`](https://anima.anzupop.com/playground.html#example=alloy_filesystem) | [docs/example/alloy_filesystem.md](docs/example/alloy_filesystem.md) | bounded filesystem relations |
| [`examples/alloy_rbac.anm`](https://anima.anzupop.com/playground.html#example=alloy_rbac) | [docs/example/alloy_rbac.md](docs/example/alloy_rbac.md) | role-based access control |
| [`examples/stun.anm`](https://anima.anzupop.com/playground.html#example=stun) | [docs/example/stun.md](docs/example/stun.md) | a STUN client and server over UDP: every read of a datagram proved inside it, sockets closed by hand, the order of the tests as a property of a workflow |
| [`examples/mini_redis.anm`](https://anima.anzupop.com/playground.html#example=mini_redis) | [docs/example/mini_redis.md](docs/example/mini_redis.md) | a concurrent RESP2 key-value server (`redis-cli` & `redis-py` compatible): verified framing and loop termination, single-owner store actor, mutex monitor and sound request workflow |
| [`examples/mini_redis_raft.anm`](https://anima.anzupop.com/playground.html#example=mini_redis_raft) | [docs/example/mini_redis_raft.md](docs/example/mini_redis_raft.md) | 3-node Raft-replicated Mini Redis cluster: leader election, quorum log replication, failover, single-leader-per-term ballot model and sound write workflow |
| [`examples/dns_server.anm`](https://anima.anzupop.com/playground.html#example=dns_server) | [docs/example/dns_server.md](docs/example/dns_server.md) | an authoritative UDP DNS server (RFC 1035): statically proved termination and bounds for name-compression pointers, A/AAAA/CNAME/TXT/NS/SOA records, zone gate monitor and sound query workflow |
| [`examples/tftp_server.anm`](https://anima.anzupop.com/playground.html#example=tftp_server) | [docs/example/tftp_server.md](docs/example/tftp_server.md) | a concurrent UDP TFTP server (RFC 1350 + RFC 1123 §4.2.3.1): ephemeral TIDs, timeout retransmission, `octet`/`netascii` modes, model-checked Sorcerer's Apprentice prevention, store gate monitor and sound transfer workflow |
| [`examples/p2p_chat.anm`](https://anima.anzupop.com/playground.html#example=p2p_chat) | [docs/example/p2p_chat.md](docs/example/p2p_chat.md) | a leaderless P2P chat node: vector-clock causal delivery, dynamic UDP mesh discovery, per-node HTTP + RFC 6455 WebSocket UI (verified SHA-1/Base64 & framing), model-checked causal ordering and sound event workflow |
| [`examples/elevator.anm`](https://anima.anzupop.com/playground.html#example=elevator) | [docs/example/elevator.md](docs/example/elevator.md) | an interactive elevator over `std.io`: SPARK keeps the car in the shaft and the motor off while the doors are open, an LTS interlock with liveness, a sound request workflow holding the motor |
| [`examples/txn_kv.anm`](https://anima.anzupop.com/playground.html#example=txn_kv) | [docs/example/txn_kv.md](docs/example/txn_kv.md) | an interactive transactional KV REPL over `std.io`: SPARK bounds and empties staged writes, LTS keeps `commit`/`rollback` inside `begin`, a sound commit workflow returns the WAL slot and the store lock; the path to transactions in Mini Redis |
| [`examples/blackjack.anm`](https://anima.anzupop.com/playground.html#example=blackjack) | [docs/example/blackjack.md](docs/example/blackjack.md) | interactive Blackjack over `std.io`: SPARK conserves the 2000 chips and the 52 cards and keeps the house able to pay 3:2, an LTS hand order with every bet settled, a sound round workflow returning the stake |
| [`examples/holdem.anm`](https://anima.anzupop.com/playground.html#example=holdem) | [docs/example/holdem.md](docs/example/holdem.md) | interactive heads-up fixed-limit Texas Hold'em over `std.io`: SPARK conserves the chips and keeps the pot equal to both contributions (no uncalled bet after an all-in), an LTS street order with every hand paid, a sound hand workflow returning the button |
| [`examples/connect4.anm`](https://anima.anzupop.com/playground.html#example=connect4) | [docs/example/connect4.md](docs/example/connect4.md) | interactive Connect Four over `std.io`: SPARK proves board bounds, gravity and a single winner, LTS proves strict alternation and that every game ends within 42 moves, a sound move workflow returning the column lock |

## Status

The six programs the language is being built towards:

| Program | Status |
|---|---|
| Concurrent HTTP server | done ([`examples/concurrent_http.anm`](https://anima.anzupop.com/playground.html#example=concurrent_http), [docs/example/concurrent_http.md](docs/example/concurrent_http.md)) |
| STUN NAT detection | done ([`examples/stun.anm`](https://anima.anzupop.com/playground.html#example=stun), [docs/example/stun.md](docs/example/stun.md)) |
| Mini Redis, then Raft replication | done ([`examples/mini_redis.anm`](https://anima.anzupop.com/playground.html#example=mini_redis), [docs/example/mini_redis.md](docs/example/mini_redis.md); [`examples/mini_redis_raft.anm`](https://anima.anzupop.com/playground.html#example=mini_redis_raft), [docs/example/mini_redis_raft.md](docs/example/mini_redis_raft.md)) |
| DNS server | done ([`examples/dns_server.anm`](https://anima.anzupop.com/playground.html#example=dns_server), [docs/example/dns_server.md](docs/example/dns_server.md)) |
| TFTP server | done ([`examples/tftp_server.anm`](https://anima.anzupop.com/playground.html#example=tftp_server), [docs/example/tftp_server.md](docs/example/tftp_server.md)) |
| Peer-to-peer chat node | done ([`examples/p2p_chat.anm`](https://anima.anzupop.com/playground.html#example=p2p_chat), [docs/example/p2p_chat.md](docs/example/p2p_chat.md)) |

## Repository

```
cmd/anima          the command-line tool
internal/lexer     tokens
internal/parser    syntax tree (internal/ast)
internal/sema      names, types, calls, workflow paths
internal/verify    the kernels: smt (solver), spark (contracts), lts (FSP and ownership), petri (workflow nets), rel (bounded relational), dist (distributed protocol BMC)
internal/vm        bytecode compiler and virtual machine
internal/native    C11 generator and its runtime
internal/stdlib    catalog of the standard modules
internal/studio    web studio
examples           twelve verified programs
selfhost           self-hosted, self-verified toolchain components (lexer)
tests              end-to-end tests; tests/bugs holds programs that must be refused
```

```bash
go vet ./...
go test -race -short ./...
```

Each program in `tests/bugs` has a fault a checker is there to find (many were accepted once and went wrong when run); `tests/e2e_test.go` holds each one to the error it must give.
