# Concurrency models: the FSP / LTS kernel

Processes are written as state machines and composed into a `system`; the kernel builds the labelled transition system of the composition and checks it. The notation follows FSP and the LTSA tool of Magee and Kramer.

Handles (sockets, files, thread pools) are checked by the same kernel: see [ownership.md](ownership.md).

## What is written

| Declaration | Meaning |
|---|---|
| `machine` | a process: states and the actions that move between them |
| `monitor` | a process with guarded actions over control variables, and a state `invariant` |
| `property` | a safety property: a process that the system must never leave (any other trace reaches `ERROR`) |
| `progress P = {a, b}` | a progress property: one of the actions can always still happen |
| `system` | a parallel composition (`compose:`) and what to check of it (`check:`) |

From [`examples/single_lane_bridge.anm`](https://anima.anzupop.com/playground.html#example=single_lane_bridge):

```
property OneWaySafety:  # safety property: the allowed order of bridge events
    state Empty:  # bridge is empty
        on red_enter -> RedBusy  # a red car may enter
        on blue_enter -> BlueBusy  # or a blue car may enter
    state RedBusy:  # a red car is on the bridge
        on red_exit -> Empty  # only red may leave next
    state BlueBusy:  # a blue car is on the bridge
        on blue_exit -> Empty  # only blue may leave next

progress RedProgress = {red_enter}  # progress: red_enter must keep happening (no starvation)

system SingleLaneBridge:  # compose processes and model-check them
    compose:  # the processes running in parallel
        red: RedCar  # red car process
        blue: BlueCar  # blue car process
        ctrl: BridgeController  # the bridge controller monitor
    check:  # what the LTS kernel must prove
        deadlock_free  # no reachable deadlock
        satisfies OneWaySafety  # every trace obeys OneWaySafety
        satisfies RedProgress  # red cars are never starved
        ltl: always (red_enter -> eventually red_exit)  # LTL: every red car that enters eventually exits
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=single_lane_bridge)

A `workflow` takes part in a composition through its `sync` operations (`sync VaultMutex.acquire` in [`examples/escrow_service.anm`](https://anima.anzupop.com/playground.html#example=escrow_service)). Its process is the workflow as it runs:

- a step does the action of its name once its body has run, wherever it goes next: to its target, to each branch of the `choice` after it, or out of the workflow where the body has a `return` or a `?`;
- a `join` does `join_<name>` the same way, the start, a `choice` and a `merge` are silent, and the branches of a `fork` do their operations in every order;
- no guard and no statement is read: every branch of a `choice` may be taken.

## What is checked

- **Safety**: the composition never reaches the `ERROR` state of a `property` (state `-1`, as in LTSA).
- **Deadlock freedom** (`deadlock_free`).
- **Progress**, under fair choice: no terminal strongly connected component (found by Tarjan's algorithm) lacks the actions of the property, which rules out starvation and livelock.
- **Bounded FLTL** formulas (`ltl:`).

Composition is the `||` of FSP, with relabelling, hiding (`hide:`) and action priority (`priority_low:`).

## Who takes part in an action

The alphabet of a machine is every action it is written with: also one in a state it never reaches, and one under a guard that never holds. A part takes part in each action of its alphabet, so an action it never offers never happens. It is not left to the other parts to do without it.

| Written | Done with |
|---|---|
| `on go` in a `machine` | every other machine and monitor of the system with `go` in its alphabet, all at once |
| `on left.get`, in a part composed as `Phil(left=f0)` | the part `f0` |
| `on f0.get` | the part `f0` |
| `on Gate.go`, `sync Gate.go` | the part of the system that is a `monitor Gate` |

- A monitor, and a part that another is bound to or names, moves only with the part that calls it, and calls no part itself: `on b.put` in it is refused. The caller's action is matched to its action of the same name.
- An instance written `B / {a -> b}` has `b` in its alphabet where its machine has `a`, and no longer `a`. It relabels only actions its machine has, each once.
- What an action is done with is read from the name the instance gives it. `Car / {Gate.go -> go}` does `go` with every part that has `go` in its alphabet, and no longer with the monitor; `Car / {go -> Gate.go}` does it with the monitor.
- A `sync Gate.go` of a workflow has the name `Gate.go`. A workflow does alone what it does with no part, so its `Gate.go` is relabelled only to an action done with a part of the system (`W / {Gate.go -> Gate.run}`): `W / {Gate.go -> go}` is refused.
- A system in which `left` is bound to no part, `f0` is no part, or no part is a `monitor Gate`, is refused: the action would be done with nothing. So is one with two parts that are a `monitor Gate`, where a part does `Gate.go`.

## What a model is written with

The guards, invariants and assignments of a `machine` or `monitor` are not run by either backend; this kernel works them out, over the values of its control variables. Nothing in them is given a value it does not have, so they are written only with what the kernel works out, and anything else is a semantic error.

- A **control variable** is an int of a range, `int[lo..hi]`, of at most 33 values: the model holds a state for each. Its first value is written with the control variables before it; with none written it is `lo`.
- An **int** is an int literal, a control variable, `-` `~` `+` `-` `*` `/` `%` `&` `|` `^` `<<` `>>`, or `abs`, `min`, `max` of ints.
- A **bool** is `True`, `False`, a comparison of two ints, `==` or `!=` of two bools, or `not`, `and`, `or`, `implies` of bools.
- A **transition** holds assignments to control variables (`n = n + 1`, `n += 1`) and `if`s of them.
- A **property** has no variables: no guard, invariant or body. Each state goes one way on an action, to a state of the property or to `ERROR`.

So a call of a `def`, `len`, a list, `in`, a `str`, an `Option` and a `bool` control variable are refused in a model. They used to be read as `0` or `False`.

The contract kernel proves of every guard, invariant, first value and assignment what it proves of a function's: no overflow, no division by zero, no shift by a count outside `0..63`, and each control variable in its range. An invariant is proved to hold, and to have a value, where the machine starts (with the first values, written or `lo`) and where each transition arrives.

A failed check gives a trace to the violation. `anima check --save-cex trace.json` saves it, and `anima run --replay trace.json` replays it on the VM. An `ltl: always (a -> eventually b)` check also fails (`LTL VACUOUS`) if the trigger action `a` is never reachable in the composed system.

## Export

`anima export --fsp out.fsp` writes the processes as standard `.fsp`, which LTSA reads. An action a process is written with and never offers is in its alphabet there too (`P = (...) + {go}.`).

## Examples

- [`examples/single_lane_bridge.anm`](https://anima.anzupop.com/playground.html#example=single_lane_bridge): safety and progress for two kinds of cars.
- [`examples/dining_philosophers_safe.anm`](https://anima.anzupop.com/playground.html#example=dining_philosophers_safe): the asymmetric solution is deadlock free.
- [`examples/escrow_service.anm`](https://anima.anzupop.com/playground.html#example=escrow_service): a mutex monitor composed with two instances of a workflow.
