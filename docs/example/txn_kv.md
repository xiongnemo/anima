# Interactive Transactional KV

[Open txn_kv.anm in the Playground](https://anima.anzupop.com/playground.html#example=txn_kv)

An in-memory key-value store with `BEGIN` / `COMMIT` / `ROLLBACK`, driven from the terminal through `std.io`. Writes inside a transaction are staged and only reach the store on commit; three kernels check the rules before the REPL starts.

```
anima run examples/txn_kv.anm
```

Commands: `set K V` (the value is the rest of the line after the one space that follows `K`, spaces included; other commands ignore trailing spaces), `get K`, `del K`, `begin`, `commit`, `rollback`, `keys`, `help`, `quit`. Outside a transaction every write is applied at once (autocommit). End of input (Ctrl-D) rolls back an open transaction and exits with code `0`:

```
kv> set a 1
OK
kv> begin
OK
kv(txn)> set a 2
QUEUED (1/32)
kv(txn)> set b hello world
QUEUED (2/32)
kv(txn)> get a
2
kv(txn)> rollback
OK
kv> get a
1
kv> commit
ERR no transaction
kv> quit
0 transaction(s) committed
```

`get` inside a transaction sees its own staged writes (`2` above); `keys` lists committed keys only.

## Model

- `entity Db`: the committed `store`, the staged `puts` and `dels`, `open: int[0..1]` and `ops: int[0..32]`, with `invariant: open == 1 or ops == 0`.
- `begin`, `stage`, `rollback`, `apply`, `read`: the executable store. `stage` returns `False` instead of a 33rd write; `rollback` and `apply` ensure `open == 0 and ops == 0`.
- `monitor Session`: `Auto` (autocommit writes, `begin`) and `InTxn` (staged writes, `commit`, `rollback`), with `in_txn` as a `control` variable.
- `property TxnBrackets`: `begin` is followed by exactly one `commit` or `rollback` before the next `begin`.
- `workflow Commit`: `validate`, then a `choice` between `refuse` and a `fork` whose `log` branch holds the `wal` pool token and whose `locking` branch holds the `lock` token while it synchronises `Session.commit`; `install` applies the staged writes.
- `machine Repl`: the user may type any command at any time; `Session` decides which are legal.
- `system Client`: composes `Repl`, `Commit` and `Session`.
- `words`: splits a line into at most 3 words over a `ByteView`; `main`: the command loop over `io.prompt`, bounded to 100,000 turns.

## What is proved

All applicable checks pass (`123` SPARK VCs, `0` failed, `0` unknown; system `Client` with `42` states; workflow `Commit` with `22` markings):

- **SPARK**: a transaction never stages more than 32 writes, a closed transaction stages nothing (the `Db` invariant holds after every call), every byte `words` reads is inside the line, and every loop terminates.
- **FSP/LTS**: `Client` is `deadlock_free`, `satisfies TxnBrackets` (no `commit` or `rollback` outside `begin`, no nested `begin`), and `satisfies CanFinish` (`progress {commit, rollback}`: from every reachable state a transaction can still end).
- **Petri / WF-Net**: `Commit` is bounded, 1-safe and sound: every commit completes and returns both the write-ahead-log slot and the store lock.
- **I/O**: end of input, a NUL byte and a line over 65536 bytes are `Err` values that `main` handles (end of input exits; the other two print `ERR ...` and the REPL reads the next line); the VM and the native binary print the same bytes for the same input.

Each of these edits is rejected before the program runs:

| Edit | Kernel | Result |
|---|---|---|
| delete `if db.ops >= 32: return False` in `stage` | SPARK | `SPARK FAILED [def:stage.field_db.ops_bounds]`, counterexample `db.ops=32` |
| add `on rollback -> Auto` to state `Auto` | FSP/LTS | `PROPERTY TxnBrackets VIOLATED`: `"rollback" illegal in property state "Outside"` |
| delete `release lock` | Petri | `IMPROPER COMPLETION`, `sound=false` |

## From here to Mini Redis

[`examples/mini_redis.anm`](mini_redis.md) serves the same kind of store to many `redis-cli` clients over TCP, but has no transactions. Moving this core there means:

1. Put `Db` behind its single-owner store actor and reuse its RESP2 parser instead of `words`.
2. Map `BEGIN` / `COMMIT` / `ROLLBACK` to Redis's `MULTI` / `EXEC` / `DISCARD`, with one staged `puts`/`dels` per connection. (Redis queues whole commands and answers `QUEUED` even for `GET`; this REPL lets a transaction read its own writes instead.)
3. Keep `Session` per connection and `Commit` as the `EXEC` workflow, so the store lock is still proved to be released on every path.

[`examples/mini_redis_raft.anm`](mini_redis_raft.md) then replicates committed writes across three nodes; an `EXEC` becomes one log entry.

## What is not proved

- **Isolation between clients**: there is one client; concurrent transactions, conflicts and isolation levels are not modelled.
- **Durability**: `append_wal` is a step of the workflow, not a file; nothing survives the process.
- **The link between the workflow and the code**: the `Session` events model the order of the REPL's actions; that `run` performs them in that order is shown by the contracts of `begin`, `stage`, `rollback` and `apply`, not by the LTS kernel.
