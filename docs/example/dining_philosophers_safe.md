# Dining Philosophers

[Open dining_philosophers_safe.anm in the Playground](https://anima.anzupop.com/playground.html#example=dining_philosophers_safe)

The classic Dining Philosophers concurrency problem solved via asymmetric lock ordering. One philosopher picks up `left` then `right`; the other picks up `right` then `left`, breaking the circular wait cycle.

```
anima run examples/dining_philosophers_safe.anm
```

Expected output: `SafeDiners verified: asymmetric lock ordering eliminates circular wait`, exit code `0`.

## Model

- `machine Fork`: alternates `Free --get--> Taken --put--> Free`.
- `machine Philosopher`: acquires `left.get`, then `right.get`, then releases `left.put`, `right.put`.
- `machine AsymmetricPhilosopher`: acquires `right.get`, then `left.get`, then releases `right.put`, `left.put`.
- `system SafeDiners`: composes `f0: Fork`, `f1: Fork`, `p0: Philosopher(left=f0, right=f1)`, and `p1: AsymmetricPhilosopher(left=f1, right=f0)`.

## What is proved

All applicable checks pass (`0` SPARK VCs; `1` LTS system with `9` states and `12` edges, `0` typestate errors):

- **Deadlock freedom**: `SafeDiners` has no terminal/deadlock state (`deadlock_free`).
- **Fair progress**: both `progress P0Eats = {p0.get}` and `progress P1Eats = {p1.get}` hold in every terminal SCC of the composed LTS. See [concurrency.md](../concurrency.md).

## What is not proved

- **Arbitrary table size \(N\)**: the model verifies the 2-philosopher, 2-fork instance (`SafeDiners`), not parameterized \(N\)-philosopher induction.
- **Runtime thread execution**: `main` prints the verification summary; the machines are model-checked at verification time rather than executed as OS threads.
