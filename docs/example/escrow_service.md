# Escrow Service

[Open escrow_service.anm in the Playground](https://anima.anzupop.com/playground.html#example=escrow_service)

A unified showcase combining all three Anima verification kernels in a single file: UML entities with refinement invariants and SPARK conservation contracts, a linear `port` typestate protocol (`AuditLog`), an FSP/LTS monitor with safety, progress, and FLTL checks, and a sound Petri workflow net.

```
anima run examples/escrow_service.anm
```

Expected output: `escrow ok1=True ok2=False balance=750 escrow=250`, exit code `0`.

## Model and execution

- **Data model**: `Account` holds `balance: Money` and `escrow: Money` (`int[0..1_000_000]`) with `invariant: balance + escrow <= 1_000_000`. `LedgerOrder` relates an `amount: TxAmount` (`int[1..10_000]`) to a `buyer -> 1 Account`.
- **Conservation function**: `lock_funds(mut acc, amt)` requires `acc.balance + acc.escrow <= 990_000` and ensures `acc.balance + acc.escrow == old(acc.balance) + old(acc.escrow)`.
- **Audit port**: `port AuditLog` enforces the state machine `Closed --open_log--> Open --write_entry--> Open --close_log--> Closed`.
- **Workflow (`HandleOrder`)**: locks funds, branches on success (`reject_tx` on failure), forks `commit_vault` (synchronized on `VaultMutex.acquire` / `release`) in parallel with `risk_audit` (acquiring a `verifier_slot` pool token and driving `AuditLog` through `open_log` -> `write_entry` -> `close_log`), then joins and returns.

## What is proved

All applicable checks pass (`37` SPARK VCs, `0` failed, `0` unknown; `1` LTS system, `0` typestate errors; `1` WF-net):

- **Conservation and range invariants.** SPARK proves `Account`'s invariant and `lock_funds`'s `ensures` conservation postcondition without signed overflow. See [contracts.md](../contracts.md).
- **Port typestate.** Every path through `risk_audit` opens, writes, and closes `AuditLog` in protocol order.
- **Mutual exclusion and liveness (`system EscrowCluster`).** Two concurrent `HandleOrder` workers sharing `monitor VaultMutex` are proved `deadlock_free`, satisfy `property MutualExclusion`, `progress MustReleaseLock`, and `ltl: always (worker_a.acquire -> eventually worker_a.release)`. See [concurrency.md](../concurrency.md).
- **Workflow soundness (`workflow HandleOrder`).** Bounded, 1-safe, sound, and short-circuit L4-live as a Petri WF-net. See [workflows.md](../workflows.md).

## What is not proved

- **External `AuditLog` implementation**: `AuditLog` methods are `extern` protocol stubs; actual log durability is not modeled.
- **Multi-account atomic transfers**: only single-account balance-to-escrow conservation is modeled.
