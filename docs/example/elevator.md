# Interactive Multi-Car Elevator Bank

[Open elevator.anm in the Playground](https://anima.anzupop.com/playground.html#example=elevator)

A 3-car elevator bank (`E0`, `E1`, `E2`) serving floors `0..9`, driven from the terminal through `std.io`. You can press hall `UP`/`DOWN` buttons on any floor, press cabin floor buttons inside any car, step one tick at a time, run until all requests are served, or launch `auto` to simulate live passenger traffic. Three independent verification kernels check the model before anything runs.

```
anima run examples/elevator.anm
```

Commands:
- `up N`: press the hall UP button on floor `N` (`0..8`; floor `9` has no UP button)
- `down N`: press the hall DOWN button on floor `N` (`1..9`; floor `0` has no DOWN button)
- `go C F`: press cabin floor button `F` (`0..9`) inside car `C` (`0..2`, or `E0`..`E2`)
- `step` (or empty Enter): advance one verified tick across all 3 cars
- `run`: advance ticks until all pending hall and cabin requests are served
- `auto [N]`: simulate `N` ticks (`1..50`, default `12`) of deterministic hall calls + boarding riders pressing cabin buttons, then drain remaining requests
- `status`, `help`, `quit`

End of input (Ctrl-D) ends the session cleanly with exit code `0`.

## Model

- `type Floor = int[0..9]`, `type CarId = int[0..2]`, `type Bit = int[0..1]`, `type Dir = int[-1..1]`, `type Seed = int[0..65_535]`.
- `entity Bank`: holds all 3 cars' `floors`, `doors`, `dirs`, the 10-floor `hall_up`/`hall_dn` button panels, the 30-button `cabin` panel (`car * 10 + floor`), `picked_dir`, bounded `served`/`ticks` counters, and `seed`.
- `press_up` (`int[0..8]`), `press_down` (`int[1..9]`), `press_cabin` (`CarId`, `Floor`), `step_floor` (`requires: door == 0` and shaft bounds), `move_car`, `pick_target` (LOOK in current direction + nearest-car hall assignment), `step_bank`, `run_until_idle`, and `auto_sim`.
- `monitor Elevator`: `DoorsOpen --close--> Ready --depart--> Moving --arrive--> Stopped --open--> DoorsOpen`, with `door` and `moving` as `control` variables and an invariant in every state.
- `property DoorInterlock`: the only legal order of `close`, `depart`, `arrive`, `open`.
- `workflow Tick`: one verified bank tick; a `choice` between active dispatch and idle tick, a `fork` whose `drive` branch holds the single `motor` pool token while synchronising with `Elevator`, and a `display` branch.
- `system Controller`: composes `Tick` with `Elevator`.

## What is proved

All applicable checks pass (`570` SPARK VCs, `0` failed, `0` unknown; system `Controller` with `19` states; workflow `Tick` with `20` markings):

- **SPARK**: every car stays in floors `0..9`, hall UP is never pressed on floor `9` and hall DOWN is never pressed on floor `0`, `step_floor`/`move_car` can only be called with `door == 0`, every list index (`floors`, `doors`, `dirs`, `hall_up`, `hall_dn`, `cabin`) is statically in-bounds, `served`/`ticks` never overflow, and every loop terminates.
- **FSP/LTS**: `Moving` is only reachable with `door == 0` (state invariants), `Controller` is `deadlock_free`, `satisfies DoorInterlock`, and `ltl: always (depart -> eventually open)`.
- **Petri / WF-Net**: `Tick` is bounded, 1-safe and sound: every tick completes and the motor token is always returned.
- **I/O**: end of input, a NUL byte, and a line over 65536 bytes are `Err` values handled by `main`; the VM and native binary produce identical output byte-for-byte (including `auto`).

Each of these edits is rejected before the program runs:

| Edit | Kernel | Result |
|---|---|---|
| call `move_car` with `door_c` while `door_c == 1` | SPARK | `SPARK FAILED [def:step_bank.call_move_car_requires_1]` |
| swap `sync Elevator.close` and `sync Elevator.depart` | FSP/LTS | `DEADLOCK at state 7 [req=trip:1_1, ctl=DoorsOpen[door=1,moving=0]]` |
| `moving = 1` under `on arrive -> Stopped` | FSP/LTS | the invariant of `Stopped` does not hold |
| delete `release motor` | Petri | `IMPROPER COMPLETION`, `sound=false` |

## What is not proved

- **Physical timing**: door dwell times, acceleration, and passenger weight sensors are not modelled; one tick moves each active car by one floor.
- **Global dispatch optimality / starvation freedom**: `pick_target` uses LOOK + nearest-car assignment, which works well in practice, but global worst-case wait time across all 3 cars is not formally proved.
