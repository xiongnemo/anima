# Interactive Connect Four

[Open connect4.anm in the Playground](https://anima.anzupop.com/playground.html#example=connect4)

Connect Four against the computer in the terminal, through `std.io`. Three kernels check, before the first disc falls, that the board stays legal and that every game ends.

```
anima run examples/connect4.anm
anima build -o connect4 examples/connect4.anm && ./connect4
```

Type a column `1`-`7` to drop your disc (`X`), or `quit`. The computer (`O`) wins if it can, blocks your four if it must, and otherwise plays the open column closest to the centre. End of input (Ctrl-D) ends the session with exit code `0`:

```
your move> 4
  computer plays 4
 | | | | | | | |
 | | | | | | | |
 | | | | | | | |
 | | | | | | | |
 | | | |O| | | |
 | | | |X| | | |
  1 2 3 4 5 6 7
your move> 9
  type a column 1-7
```

A full column is refused with `that column is full`, and the game ends with `You win!`, `The computer wins.` or `Draw: the board is full.`

## Model

- `entity Board`: 42 `cells` stored row by row from the bottom, the `heights` of the 7 columns, the number of `moves` and the `winner`, with `invariant: len(cells) == 42 and len(heights) == 7`. A disc is only ever written at `cells[heights[c] * 7 + c]`, so gravity holds by construction.
- `run_len` / `wins_at`: count discs in the four directions through a cell, bounds-checking each step before reading it.
- `drop`: refuses a full column, a finished game or a full board with `-1` and leaves the board unchanged; otherwise the disc lands on top of the column. It ensures only the mover can become the winner, so there are never two winners.
- `choose`: the computer's column; `-1` only on a full board.
- `monitor Game`: `YouMove -> ItMoves -> YouMove ... -> Over`, with `r: control int[0..21]` counting full rounds; after 21 rounds the only move left is `draw`.
- `property Alternate`: you move first, the colours alternate, and nobody moves after the game is over; `progress Ends = {you_win, it_wins, draw}`.
- `workflow Move`: `check` (the game is open), then a `choice` between `refuse` and a `fork` whose `disc` branch holds the `column` pool token while the disc falls and whose `judge` branch scans for four in a row.
- `machine Players` and `system Match`: the players may try any move; `Game` decides which are legal.

## What is proved

All applicable checks pass (`251` SPARK VCs, `0` failed, `0` unknown; system `Match` with `65` states; workflow `Move` with `14` markings):

- **SPARK**: every cell read or written is inside the 6 x 7 board, a disc never goes into a full column, only the player who just moved can win, and every loop terminates.
- **FSP/LTS**: `Match` is `deadlock_free`, `satisfies Alternate` and `satisfies Ends`: every game reaches a win or a draw within 42 moves.
- **Petri / WF-Net**: `Move` is bounded, 1-safe and sound: every move completes and returns the column lock.
- **I/O**: end of input, a NUL byte and a line over 65536 bytes are `Err` values; end of input exits, the other two are reported and skipped.

Each of these edits is rejected before the program runs (`tests/games_test.go`):

| Edit | Kernel | Result |
|---|---|---|
| delete `if h >= 6: return -1` in `drop` | SPARK | `SPARK FAILED [def:drop.index_bounds]`, plus the call, assignment and return-range checks |
| add `on you -> YouMove` to state `ItMoves` | FSP/LTS | `PROPERTY Alternate VIOLATED`: `"you" illegal in property state "Its"` |
| delete `release column` | Petri | `IMPROPER COMPLETION`, `sound=false` |

## What is not proved

- **That `wins_at` finds every four in a row**: SPARK proves it is in bounds and terminates; that it sees every line is tested by playing.
- **That the computer plays well**: it looks one move ahead.
- **The link between the workflow and the code**: the `Game` events model the order of `main`; that `main` alternates the moves is shown by its code and the contracts of `drop`, not by the LTS kernel.
