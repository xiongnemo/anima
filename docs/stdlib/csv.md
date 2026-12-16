# `std.csv`

Use `import std.csv as csv` to read or write a whole comma-separated table in memory. The first row is ordinary data. Every field is a string, including empty fields and numbers with leading zeros.

| Call | Result |
| --- | --- |
| `csv.read(text: str)` | `Result[list[list[str]], str]` |
| `csv.write(rows: list[list[str]])` | `Result[str, str]` |

```anima
import std.csv as csv

def example() -> Result[str, str]:
    rows: list[list[str]] = [
        ["name", "note"],
        ["Li, Mei", "She said \"yes\".\nDone."],
    ]
    text = csv.write(rows)?
    decoded: list[list[str]] = csv.read(text)?
    for row in decoded:
        for field in row:
            print(field)
    return Ok(text)

def main() -> int:
    match example():
        Ok(text) -> print(text)
        Err(msg) -> return 1
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-csv)

The encoded string is `"name,note\r\n\"Li, Mei\",\"She said \"\"yes\"\".\nDone.\"\r\n"`.

## Format

- The reader accepts CRLF and LF record separators and an optional final separator. A bare CR outside quotes is an error. The writer ends each record with CRLF.
- A quoted field may contain commas, CR, LF and doubled double quotes. The reader preserves embedded line endings and whitespace. A quote in an unquoted field, text after a closing quote, or an unclosed quote returns `Err`.
- The writer quotes fields containing commas, CR, LF or double quotes and doubles each literal double quote. It encodes a single empty field as `""` followed by CRLF so readers that skip blank lines can retain it.
- Empty input gives zero rows. Each blank line gives one row containing one empty field. A trailing comma adds an empty field. Every row must have at least one field and match the first row's width.

## Guarantees and scope

Both functions return the first error with a one-based logical row number, for example `Err("csv row 2: expected 2 fields, got 1")`. Line breaks inside quotes do not advance the row number. A failed read or write gives no partial table or text.

The module uses Anima's NUL-free `str`. It follows RFC 4180 quoting rules and accepts non-ASCII text, tabs and LF separators. It treats all field content literally. For a valid table, writing then reading preserves row order, field boundaries and contents. Reading then writing can normalize quoting and record separators.

The compiler verifies the Anima source with its caller, including byte access, list indexing, arithmetic bounds and loop termination. Format and width checks run on the supplied data. The VM and native tests check round trips and error diagnostics. The API materializes the entire table. The reader reserves one slot per physical line and the writer joins complete records once. Very wide rows or fields with many escaped quotes can still incur quadratic copying within a record.
