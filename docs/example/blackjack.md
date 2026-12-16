# Interactive Blackjack

[Open blackjack.anm in the Playground](https://anima.anzupop.com/playground.html#example=blackjack)

Blackjack (21) against the dealer in the terminal, through `std.io`. Three kernels check, before the first card is dealt, that no chip and no card is ever invented or lost.

```
anima run examples/blackjack.anm
anima build -o blackjack examples/blackjack.anm && ./blackjack
```

Commands: `bet N` or a bare `N` (play a hand for `N` chips), `chips`, `help`, `quit`; during a hand `h` (hit) or `s` (stand). You start with 500 chips, the house with 1500. The dealer stands on 17, a blackjack pays 3 to 2, and the 52-card shoe is reshuffled once more than 28 cards are gone. End of input (Ctrl-D) stands during a hand and ends the session with exit code `0`:

```
[500 chips] > bet 10
  dealer shows 4 [?]
  you: 9 6 = 15
  (h)it or (s)tand? h
  you: 9 6 Q = 25
  bust
[490 chips] > 50
  dealer shows 3 [?]
  you: 7 5 = 12
  (h)it or (s)tand? s
  you: 7 5 = 12
  dealer: 7 3 9 = 19
  dealer wins
[440 chips] > chips
  you 440, house 1560
```

The shoe is shuffled from a fixed seed, so a session replays card for card on the VM and as a native binary.

## Model

- `entity Game`: the chips (`player`, `house`, `pot`), the shoe (`cards`, `top`, `seed`) and both hands (hard total, aces, card count), with `invariant: player + house + pot == 2000`, `invariant: 2 * house >= 3 * pot` (the house can always pay a blackjack) and `invariant: len(cards) == 52`. All mutable state is in one entity, so every call keeps every invariant at once.
- `shuffle`: Fisher-Yates over the 52 cards; `deal_player` / `deal_dealer`: require a card left in the shoe and room in the hand; `settle`: moves the pot to the player or the house for each of the four outcomes and ensures `pot == 0`.
- `play`: one hand. The player's loop is bounded by `decreases: 23 - 2 * g.p_n - stood`, the dealer's by `decreases: 11 - g.d_n`.
- `monitor Table`: `Betting -> Staked -> PlayerTurn -> DealerTurn -> Settling`, with the card counts as `control` variables.
- `property HandOrder`: the only legal order of `bet`, `deal`, `hit`, `stand`, `bust`, `draw`, `reveal`, `settle`.
- `workflow Round`: `check` (the player covers the bet and the house can pay it), then a `choice` between `refuse` and a `fork` whose `escrow` branch holds the `stake` pool token from `bet` to `settle`.
- `machine Seats`: the player and the dealer may try any move; `Table` decides which are legal.
- `system Casino`: composes `Round`, `Table` and `Seats`.

## What is proved

All applicable checks pass (`463` SPARK VCs, `0` failed, `0` unknown; system `Casino` with `435` states; workflow `Round` with `18` markings):

- **SPARK**: the 2000 chips are conserved by every function, the house never goes below zero (a blackjack is only paid while `2 * house >= 3 * pot`), every card read is inside the shoe, hands never exceed 11 cards, and every loop terminates.
- **FSP/LTS**: `Casino` is `deadlock_free`, `satisfies HandOrder` (the dealer never draws before the player stands, no second bet, no settlement before the deal) and `ltl: always (bet -> eventually settle)`.
- **Petri / WF-Net**: `Round` is bounded, 1-safe and sound: every round completes and returns the stake token.
- **I/O**: end of input, a NUL byte and a line over 65536 bytes are `Err` values; end of input exits, the other two are reported and skipped.

Each of these edits is rejected before the program runs (`tests/games_test.go`):

| Edit | Kernel | Result |
|---|---|---|
| pay a blackjack 2 to 1: `extra = p + p` in `settle` | SPARK | `SPARK FAILED [def:settle.field_g.house_bounds]` |
| add `on draw -> PlayerTurn` to state `PlayerTurn` | FSP/LTS | `PROPERTY HandOrder VIOLATED`: `"draw" illegal in property state "Player"`, and `LTL VIOLATED` |
| delete `release stake` | Petri | `IMPROPER COMPLETION`, `sound=false` |

## What is not proved

- **Fairness of the shuffle**: the generator is a fixed linear congruential generator; the proofs are about conservation and order, not randomness.
- **Splits, doubles and insurance**: not part of this game.
- **The link between the workflow and the code**: the `Table` events model the order of `play`; that `play` deals in that order is shown by its contracts, not by the LTS kernel.
