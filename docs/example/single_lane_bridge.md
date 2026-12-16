# Single-Lane Bridge

[Open single_lane_bridge.anm in the Playground](https://anima.anzupop.com/playground.html#example=single_lane_bridge)

A classic mutual-exclusion and liveness concurrency model (from Magee & Kramer's FSP/LTSA): red and blue cars share a single-lane bridge controlled by a monitor that prevents opposite-direction collisions.

```
anima run examples/single_lane_bridge.anm
```

Expected output: `SingleLaneBridge verified: OneWaySafety + DeadlockFree + Red/Blue Fair Progress + LTL`, exit code `0`.

## Model

- `machine RedCar` / `machine BlueCar`: cycle `OffBridge --enter--> OnBridge --exit--> OffBridge`.
- `monitor BridgeController`: maintains `n_red: control int[0..1] = 0` and `n_blue: control int[0..1] = 0`, guarding `red_enter` with `n_blue == 0` and `blue_enter` with `n_red == 0`.
- `property OneWaySafety`: forbids a blue car entering while the bridge is `RedBusy`, and forbids a red car entering while `BlueBusy`.
- `system SingleLaneBridge`: composes `red: RedCar`, `blue: BlueCar`, and `ctrl: BridgeController`.

## What is proved

All applicable checks pass (`19` SPARK VCs for monitor invariants/guards, `0` failed, `0` unknown; `1` LTS system with `3` states and `4` edges, `0` typestate errors):

- **Monitor state invariants**: SPARK proves `n_red` and `n_blue` satisfy each state's `invariant:` on entry and across every transition.
- **Safety and deadlock freedom**: `SingleLaneBridge` is `deadlock_free` and `satisfies OneWaySafety`.
- **Progress and temporal liveness**: satisfies `progress RedProgress = {red_enter}`, `progress BlueProgress = {blue_enter}`, `ltl: always (red_enter -> eventually red_exit)`, and `ltl: always (blue_enter -> eventually blue_exit)`. See [concurrency.md](../concurrency.md).

## What is not proved

- **Multi-car convoying and starvation under unfair scheduling**: this instance models one red car and one blue car (capacity 1 per direction); with multiple cars per direction, an explicit turn variable would be required to prevent starvation.
- **Runtime simulation**: `main` prints the verification summary; the concurrency model is verified statically by the LTS kernel.
