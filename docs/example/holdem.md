# Interactive Texas Hold'em

[Open holdem.anm in the Playground](https://anima.anzupop.com/playground.html#example=holdem)

Heads-up fixed-limit Texas Hold'em against the computer in the terminal, through `std.io`. Three kernels check, before the first hand, that no chip is ever created, lost or left unmatched in the pot.

```
anima run examples/holdem.anm
anima build -o holdem examples/holdem.anm && ./holdem
```

Commands: `deal` or Enter (play a hand), `chips`, `help`, `quit`; on each street `c` (check or call), `b` (bet) or `f` (fold). Both sides start with 1000 chips and ante 10; bets are 20 before the flop and on the flop, 40 on the turn and the river. End of input (Ctrl-D) folds during a hand and ends the session with exit code `0`:

```
[you 930 | computer 1070] > deal
  you hold 5c 2c  board:  (high card)  pot 20
  (c)heck, (b)et or (f)old? b
  you bet 20
  computer calls
  you hold 5c 2c  board: Ac 3c 2d  (a pair)  pot 60
  ...
  you hold 5c 2c  board: Ac 3c 2d 5s Jc  (a flush)  pot 180
  (c)heck, (b)et or (f)old? b
  you bet 40
  computer calls
  computer shows 6h 6d (a pair)
  you win 260 with a flush
[you 1060 | computer 940] >
```

The deck is shuffled from a fixed seed, so a session replays card for card on the VM and as a native binary.

## Model

- `entity Table`: the stacks (`you`, `bot`), the `pot`, what each side put in this hand (`in_you`, `in_bot`) and the deck, with `invariant: you + bot + pot == 2000`, `invariant: pot == in_you + in_bot` and `invariant: len(cards) == 52`. Hole cards are deck positions `0..3` and the board `4..8`, so no card is dealt twice.
- `put`: moves chips from one stack into the pot (the precondition is that the stack covers it); `award`: pays the pot to one side or splits it, and ensures the pot and both contributions are zero.
- `score`: the best five-card hand among up to 7 cards as one number (category, then five tie-break ranks), from high card to straight flush, including the ace-low straight.
- `street`: one betting round. Each bet is capped by both stacks, so it can always be called in full; it requires and ensures `in_you == in_bot`, and awards the pot itself on a fold.
- `monitor Dealer`: `Idle -> Preflop -> Flop -> Turn -> River -> Paying`, with at most 3 actions per street as a `control` variable and `fold` from every street.
- `property StreetOrder`: the board is dealt in order, nothing is dealt after a fold, and every hand is paid once.
- `workflow Hand`: `seat` (both sides can ante), then a `choice` between `refuse` and a `fork` whose `chips` branch holds the dealer `button` pool token from `ante` to `award`.
- `machine Players` and `system Poker`: the players may try any action; `Dealer` decides which are legal.

## What is proved

All applicable checks pass (`715` SPARK VCs, `0` failed, `0` unknown; system `Poker` with `53` states; workflow `Hand` with `16` markings):

- **SPARK**: the 2000 chips are conserved by every function, the pot is always exactly what the two sides put in, both sides have put in the same amount whenever a street ends (so an all-in never leaves an uncalled bet; with two players there is never a side pot), every card and count read is in bounds, and every loop terminates.
- **FSP/LTS**: `Poker` is `deadlock_free`, `satisfies StreetOrder` and `ltl: always (ante -> eventually award)`.
- **Petri / WF-Net**: `Hand` is bounded, 1-safe and sound: every hand completes and returns the button.
- **I/O**: end of input, a NUL byte and a line over 65536 bytes are `Err` values; end of input exits, the other two are reported and skipped.

Each of these edits is rejected before the program runs (`tests/games_test.go`):

| Edit | Kernel | Result |
|---|---|---|
| delete `if amt > t.bot: amt = t.bot` in `street` | SPARK | `SPARK FAILED [def:street.call_put_requires_1]`: a bet the computer's stack cannot cover |
| add `on turn -> Turn` to state `Preflop` | FSP/LTS | `PROPERTY StreetOrder VIOLATED`: `"turn" illegal in property state "Pre"` |
| delete `release button` | Petri | `IMPROPER COMPLETION`, `sound=false` |

## What is not proved

- **That `score` ranks hands as poker does**: SPARK proves it is in bounds and terminates; that a flush beats a straight is tested by playing, not proved.
- **Raises, no-limit betting and more than two players**: one bet per street, called or folded; side pots between three or more players are not modelled.
- **Fairness of the shuffle and the computer's play**: a fixed linear congruential generator and a simple rule-based opponent.
