# Workflows

A `workflow` is an activity graph: steps, `choice` / `merge` (exclusive split and join), `fork` / `join` (parallel split and join) and token `pool`s. It is checked four ways:

| Checker | What it checks |
|---|---|
| Petri kernel | the graph as a workflow net: boundedness, soundness |
| Semantic checker | which variables may be read and assigned where |
| Contract kernel | every step, along every path that reaches it |
| Ownership checker | handles, along every path |

```
workflow HandleOrder(mut acc: Account, amt: TxAmount) -> bool:  # Petri/WF-Net workflow for one order
    verify: sound, 1_safe  # prove: always completes, at most one token per place
    pool verifier_slot: int[0..2] = 2  # resource pool with 2 slots that must be returned

    start -> check_and_lock:  # entry step
        ok = False  # default: not locked
        if acc.balance + acc.escrow <= 990_000:  # headroom check so lock_funds' precondition holds
            ok = lock_funds(mut acc, amt)  # SPARK-verified call that reserves the money

    choice after check_and_lock:  # exclusive branch after check_and_lock
        when ok -> parallel_settle  # funds locked: settle in parallel
        when not ok -> reject_tx  # not enough funds: reject

    fork parallel_settle:  # split into branches that run concurrently
        branch commit_vault:  # branch 1: take and release the vault lock
            sync VaultMutex.acquire  # synchronise with the VaultMutex monitor's acquire
            sync VaultMutex.release  # synchronise with its release
        branch risk_audit:  # branch 2: risk audit
            acquire verifier_slot  # take one slot from the pool
            call AuditLog.open_log()  # port calls must follow AuditLog's typestate
            call AuditLog.write_entry(amt, True)  # record the transaction
            call AuditLog.close_log()  # close the log
            release verifier_slot  # return the slot (a leak is rejected)
    join settle_done  # wait for both branches

    step finalize_ok after settle_done -> done:  # runs after the join, then reaches done
        return True  # workflow result: success
    step reject_tx -> done:  # the rejection path also ends at done
        return False  # workflow result: failure
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=escrow_service)

([`examples/escrow_service.anm`](https://anima.anzupop.com/playground.html#example=escrow_service).) A function runs it with `run_workflow HandleOrder(mut acc, 250)`; the arguments are bound by position.

Contents: [The net](#the-net) · [Paths](#paths) · [Variables](#variables) · [Fork branches](#fork-branches) · [Handles](#handles)

## The net

The workflow is compiled into a place / transition workflow net: `pool`s are places with tokens, `fork` / `join` an AND-split and AND-join, `choice` / `merge` an XOR-split and XOR-join.

The Petri kernel verifies:

- **coverability** by the Karp-Miller tree: boundedness and `1_safe`;
- **soundness** after van der Aalst: *option to complete*, *proper completion*, *no dead transitions*;
- the same again through the short-circuit theorem (the short-circuited net is bounded and live), as a cross-check.

The net is of the workflow as it runs, and a node no run comes to is refused (`DEAD TRANSITION`):

- a step goes to its target, or else by the `choice` after it, or else to the `fork` after it, or else to the first step written after it, or else to the first `merge` written after it. A `join` and a `merge` go on the same way, but for the `fork`. What is written after a node and not taken is refused: a `choice` after a node with a target, a `fork` after a step with a `choice`, the first of two `choice`s after one node.
- a `fork` goes to its branches, so a `choice` after a `fork` is refused.
- a step whose body returns on every path ends the workflow, so what only it goes to is refused.
- the branches of a `fork` meet at the first `join` of the workflow. Each name in `merge m after a, b` must name a node of the workflow (not a `fork`, not `m` itself, once each) that goes to `m`.

A graph the backends could not run one way only is refused the same way: two joins for one fork, a step or a `merge` that goes nowhere, a target that does not exist, two steps after one `merge`.

`anima export --pnml out.pnml` writes the net as ISO PNML.

## Paths

A workflow is verified one path at a time, as it runs.

- A step is checked with what is known on the way to it. It does not see what a step written above it assigned when no run goes from one to the other.
- Each branch of a `choice` is checked with its guard, and the earlier guards false.
- A `merge` node is where the branches of a `choice` come together and does nothing itself: the step after it is checked once for each path that reaches it.
- A workflow that returns a value returns one on every path (`workflow:W.returns`).
- A workflow that comes back to a node is refused (`acyclic`): a loop needs an invariant, so it is written in a function.
- A workflow has one `start`.

A sequence of k `choice`s is 2^k paths, each checked.

## Variables

A variable of a workflow is read only where every path to the read has assigned it, in the start or on each path. On a path that has not, it would be `()`.

```
step yes -> fin:  # path 1: assigns d, then goes to fin
    d = 5  # d is defined only on this path
step no -> fin:  # path 2: does not assign d
    print("no")  # just prints
step fin -> done:  # both paths merge here
    return 10 / d      # refused: the path through `no` has not assigned d
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-unassigned)

The check is by name and is cautious: a nested `if c: d = 1` on a path where `d` is not yet assigned, or a loop variable of that name, is refused too.

## Fork branches

The branches of a `fork` run at the same time: on the VM each on a copy of the variables, natively as threads on the variables themselves. So:

- A branch only assigns variables that no other branch names. What each assigned is there after the join.
- A branch writes nothing in place: no field, no element, no `mut` argument, since another branch may reach the entity or list by another name. In-place work goes in a step.
- Handles (channels, mutexes) are what branches share.
- A `return` in a branch is refused: the workflow returns from a step.

## Handles

The handles of a workflow are followed along each path it can run, as the contract kernel follows it: a step finds them as the way to it left them, whatever is written above it, and every way out of the workflow must leave them closed. See [ownership.md](ownership.md).
