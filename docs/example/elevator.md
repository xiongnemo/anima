# Interactive Elevator (`examples/elevator.anm`)

An elevator controller for floors `0..9` that is driven from the terminal through `std.io`. Each command is served by a verified workflow, and three kernels prove that the motor never runs with the doors open.

```
anima run examples/elevator.anm
```

Commands: `call N` or a bare `N` (send the car to floor `N`), `status`, `help`, `quit`. End of input (Ctrl-D) ends the session cleanly:

```
[floor 0] > call 3
  doors closing
  ^ floor 1
  ^ floor 2
  ^ floor 3
  doors open at floor 3
[floor 3] > quit
1 trip(s) served
```

With no input at all (`anima run examples/elevator.anm < /dev/null`) it prints the banner, `bye (end of input)` and `0 trip(s) served`, exit code `0`.

## Model

- `type Floor = int[0..9]`, `type Door = int[0..1]`, `entity Car` with `floor`, `door` and a bounded `trips` counter.
- `close_door`, `open_door`, `travel` and `serve`: the executable controller. `travel` requires `car.door == 0` and ensures `car.floor == to and car.door == 0`; `serve` ensures every request ends at `to` with `car.door == 1`.
- `monitor Elevator`: `DoorsOpen --close--> Ready --depart--> Moving --arrive--> Stopped --open--> DoorsOpen`, with `door` and `moving` as `control` variables and an invariant in every state.
- `property DoorInterlock`: the only legal order of `close`, `depart`, `arrive`, `open`.
- `workflow Request`: one request; a `choice` between a trip and "already here", a `fork` whose `drive` branch holds the single `motor` pool token while it synchronises with `Elevator`, and a `display` branch.
- `system Controller`: composes `Request` with `Elevator`.
- `main`: the command loop over `io.prompt`, bounded to 10,000 turns.

## What is proved

All three kernels pass (`94` SPARK VCs, `0` failed, `0` unknown; system `Controller` with `19` states; workflow `Request` with `20` markings):

- **SPARK**: the car never leaves `0..9` (each step is proved inside `Floor`), both travel loops and the command loop terminate, `travel` is only called with doors shut, and `trips` stays in `0..1_000`.
- **FSP/LTS**: `Moving` is only reachable with `door == 0` (state invariants), `Controller` is `deadlock_free`, `satisfies DoorInterlock`, and `ltl: always (depart -> eventually open)`.
- **Petri / WF-Net**: `Request` is bounded, 1-safe and sound: every request completes and the motor token is always returned.
- **I/O**: end of input, a NUL byte and a line over 65536 bytes are `Err` values that `main` handles (end of input exits; the other two are reported and skipped); the VM and the native binary print the same bytes for the same input.

Each of these edits is rejected before the program runs:

| Edit | Kernel | Result |
|---|---|---|
| delete `close_door(mut car)` in `serve` | SPARK | `SPARK FAILED [def:serve.call_travel_requires_1]`, counterexample `car.door=1` |
| swap `sync Elevator.close` and `sync Elevator.depart` | FSP/LTS | `DEADLOCK at state 7 [req=trip:1_1, ctl=DoorsOpen[door=1,moving=0]]` |
| `moving = 1` under `on arrive -> Stopped` | FSP/LTS | the invariant of `Stopped` does not hold |
| delete `release motor` | Petri | `IMPROPER COMPLETION`, `sound=false` |

## What is not proved

- **Physical timing**: door dwell times, acceleration and sensors are not modelled; one step of `travel` is one floor.
- **Request scheduling**: commands are served one at a time in the order typed; there is no queue of hall calls and no fairness between floors.
- **The link between the workflow and the code**: the `sync` events of `Request` model the order in which the controller acts; that `serve` performs them in that order is shown by its contracts (`travel` requires shut doors, `serve` ensures open doors at the end), not by the LTS kernel.
