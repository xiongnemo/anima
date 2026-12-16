# `std.decimal`

`Decimal(units: int, scale: int)` represents `units / 10^scale`. For example,
`Decimal(units=-125, scale=2)` represents `-1.25`. Units span the full signed
64-bit range, and valid scales run from 0 through 18.

```anima
import std.decimal as dec

def total() -> Result[str, str]:
    first = dec.parse("12.345", 3)?
    second = dec.parse("0.5", 3)?
    subtotal = dec.add(first, second)?
    rounded = dec.rescale(subtotal, 2, "half_even")?
    return dec.format(rounded)

def main() -> int:
    match total():
        Ok(text) -> print(text)
        Err(msg) -> print(msg)
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-decimal)

The subtotal is `12.845`. The example prints `12.84` because the retained digit
4 is even. Switching to `"half_up"` gives `12.85`.

## API

| Call | Result | Behavior |
| --- | --- | --- |
| `parse(text: str, scale: int)` | `Result[Decimal, str]` | Parse exactly and pad missing fractional places with zeros. |
| `format(value: Decimal)` | `Result[str, str]` | Print exactly `scale` places. At scale 0, print the integer alone. |
| `add(left: Decimal, right: Decimal)` | `Result[Decimal, str]` | Add equal-scale values and keep their scale. |
| `subtract(left: Decimal, right: Decimal)` | `Result[Decimal, str]` | Subtract right from left at their common scale. |
| `rescale(value: Decimal, scale: int, mode: str)` | `Result[Decimal, str]` | Increase scale exactly or reduce scale with the selected rounding policy. |

Parsing accepts an optional ASCII sign, one or more ASCII digits and an optional
decimal point followed by one or more ASCII digits. It rejects whitespace,
exponents, separators, missing digits and excess fractional places, including
trailing zeros. To round an input, parse it at its original scale and call
`rescale`. Formatting normalizes leading zeros, a leading plus and negative zero.

## Rounding

The mode is required and checked on every call. A reduction considers all
discarded digits at once.

| Mode | Rule | 2.5 → scale 0 | -2.5 → scale 0 |
| --- | --- | --- | --- |
| `"exact"` | Require all discarded digits to be zero | `Err` | `Err` |
| `"truncate"` | Toward zero | 2 | -2 |
| `"floor"` | Toward negative infinity | 2 | -3 |
| `"ceiling"` | Toward positive infinity | 3 | -2 |
| `"half_even"` | Nearest, ties to even | 2 | -2 |
| `"half_up"` | Nearest, ties away from zero | 3 | -3 |

## Scope and guarantees

The bundled Anima source is verified with its caller. The verifier checks byte
accesses, integer overflow and divisors. Conversion and arithmetic use decimal
digits and integer operations throughout. Every operation validates scales,
including those supplied through the public entity constructor. Invalid inputs,
mismatched scales, invalid modes, inexact conversion in `"exact"` mode and results
outside the signed 64-bit range return `Err`. Use `?` to propagate an error or
`match` to handle it.

For mixed scales, explicitly rescale the operands before adding or subtracting.
The chosen scale determines the representable range. At scale 18 the largest
positive value is `9.223372036854775807`.
