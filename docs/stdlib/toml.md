# `std.toml`

Read a bounded TOML configuration from a string. Use `fs.read_text(path)?` from `std.fs` to supply the contents of a file.

```anima
import std.toml as toml

def report(text: str) -> Result[int, str]:
    doc = toml.parse(text)?
    port = toml.get_int(doc, "server.port")?
    tls = toml.get_bool(doc, "server.tls")?
    hosts: list[str] = toml.get_strings(doc, "server.hosts")?
    for host in hosts:
        print(host, port, tls)
    return Ok(0)

def main() -> int:
    config = "[server]\nport = 8_080 # development\ntls = false\nhosts = ['localhost', '::1']"
    match report(config):
        Ok(code) -> return code
        Err(msg) ->
            print(msg)
            return 1
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-toml)

## API

`parse(text: str) -> Result[Document, str]` reads the entire document. A malformed or unsupported entry anywhere returns `Err`. In the following calls `doc` is a `Document` and `path` is a case-sensitive `str` with dots between bare names, such as `title` or `server.http.port`.

| Call | Result |
|---|---|
| `has(doc, path)` | `bool`, true for a scalar or array |
| `has_table(doc, path)` | `bool`, true for a named table, including implicit parents |
| `get_str(doc, path)` | `Result[str, str]` |
| `get_int(doc, path)` | `Result[int, str]` |
| `get_bool(doc, path)` | `Result[bool, str]` |
| `get_strings(doc, path)` | `Result[list[str], str]` |
| `get_ints(doc, path)` | `Result[list[int], str]` |
| `get_bools(doc, path)` | `Result[list[bool], str]` |
| `dumps(doc)` | `str`, the original text |

Each getter returns `Err` for a missing key, table, or type mismatch. An empty array is valid for all three array getters. Treat the document as read-only. For a successful parse, `dumps(doc)` preserves the original comments, whitespace, spelling and line endings byte for byte. It reads the saved source, so changes to the lookup maps have no effect on its output.

## Supported TOML subset

- UTF-8 text with LF or CRLF line endings, an optional final newline, spaces and horizontal tabs. A `#` outside strings starts a comment to the end of the line. Raw ASCII controls except tab and line endings are rejected, including DEL.
- One `key = value` assignment or `[table]` header per logical line. Keys and table components consist of one or more ASCII letters, digits, `_` or `-`. Headers accept multiple components, for example `[server . http]`. Assignments use a single bare key relative to the current table, initially the root.
- A nested header creates its implicit parents. A later header may explicitly declare each such parent once. Repeated keys, repeated explicit headers, and collisions between values and table paths are errors.
- Single-line literal strings in single quotes, and single-line basic strings in double quotes. Basic strings support `\"`, `\\`, `\b`, `\t`, `\n`, `\f` and `\r`. Write Unicode characters directly.
- Lowercase `true` and `false`. Signed 64-bit decimal integers allow an optional `+` or `-` and single underscores between digits. Only zero itself may start with `0`.
- Flat arrays of a single scalar type, with commas between elements and an optional trailing comma. The opening `[` must be on the assignment line. Comments and newlines are allowed inside the array.

Quoted keys, dotted assignment keys, inline tables, arrays of tables, nested or mixed arrays, multiline strings, Unicode escapes, non-decimal integers, floating-point numbers and dates/times all return `Err`.

## Limits and verification

The reader accepts up to 65,536 input bytes, 1,024 assignments and explicit headers combined, 16 components and 256 bytes per normalized table path, 256 elements per array and 256 escapes per basic string. Exceeding a limit returns `Err`. An empty file parses as an empty document.

The compiler verifies the bundled Anima source with the importing program, including byte-view bounds, list and map accesses, integer arithmetic and loop termination. The parser checks syntax, encoding, uniqueness and value types at runtime. The result type exposes each failure to the caller. Application-specific constraints, such as a valid port range, belong in the caller.
