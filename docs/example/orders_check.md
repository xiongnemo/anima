# Reconcile a batch of orders

[Open orders_check.anm in the Playground](https://anima.anzupop.com/playground.html#example=orders_check)

```sh
printf '%s\n' '{"orders":[{"id":"A","cents":250},{"id":"B","cents":450}]}' > orders.json
anima run examples/orders_check.anm -- --help
anima run examples/orders_check.anm -- -v --expected=700 orders.json
anima build -o orders-check examples/orders_check.anm
./orders-check -e 700 orders.json
```

The first `--` separates Anima's arguments from the program's. To check a file named `-orders.json`, use `anima run examples/orders_check.anm -- -e 700 -- -orders.json`.

`--verbose` prints each order as it is processed. By default only the comparison is printed, and the expected total is zero. With no arguments the example prints usage.

| Exit | Meaning |
|---|---|
| 0 | Help, or the computed and expected totals agree |
| 1 | File or JSON error, empty or repeated ID, sum too large, or totals differ |
| 2 | Invalid command line |

The verifier checks the sum and indexing in the program and [argument parser](../stdlib.md#stdargparse). At runtime the JSON decoder requires `orders` to be a list of records with a string `id` and integer `cents` in `0..1_000_000_000`. The program checks uniqueness, caps each batch at `1_000_000_000_000_000` cents and compares totals; these are not static claims about an external file. It reads one whole JSON object, not a stream of JSON lines.
