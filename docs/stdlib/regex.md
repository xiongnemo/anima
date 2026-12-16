# `std.regex`

The VM, WASM playground and native C11 runtime use the same case-sensitive regular expression dialect. Each call checks the pattern at runtime. A malformed pattern returns `Err(message)` with a zero-based UTF-8 byte offset. A valid pattern that finds nothing returns `Ok`.

```anima
import std.regex as rx

def main() -> int:
    match rx.search("[A-Z]{2}-[0-9]+", "id=ZZ-512"):
        Err(msg) ->
            print(msg)
            return 1
        Ok(hit) ->
            match hit:
                Some(value) -> print(value)
                None -> print("no match")
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-regex)

This prints `ZZ-512`.

## Calls

| Call | Return type | Meaning of `Ok` |
|---|---|---|
| `fullmatch(pattern: str, text: str)` | `Result[bool, str]` | The entire text matches. |
| `is_match(pattern: str, text: str)` | `Result[bool, str]` | Some substring matches. |
| `search(pattern: str, text: str)` | `Result[Option[str], str]` | `Some(substring)` for the first match, `None` if absent. |
| `find_all(pattern: str, text: str, limit: int[1..4096])` | `Result[list[str], str]` | The first `limit` non-overlapping matches in order, or fewer if exhausted. |

Search uses the earliest starting position and the longest match there. For example, `search("a|abc", "xabc")` gives `Ok(Some("abc"))`. An empty match counts as a match, including at the end. After each non-empty match, `find_all` resumes at its end. After an empty match it advances one code point, or stops at the end. Thus `find_all("b*", "b猫b", 16)` gives `Ok(["b", "", "b", ""])`. Anchors always refer to the original text.

## Dialect

Patterns and text must be valid UTF-8. A character is one Unicode code point. Matching uses scalar values directly without normalization or locale rules. In Anima string literals, double a regex backslash, as in `rx.fullmatch("\\d{4}", "2026")`.

| Syntax as seen by the regex engine | Meaning |
|---|---|
| `abc`, `a\|b`, `(ab)` | Concatenation, alternation and grouping. Repetition binds most tightly, then concatenation, then alternation. Groups do not capture. Empty patterns, branches and groups are allowed. |
| `.` | One character except LF. |
| `^`, `$` | Absolute beginning and end, including when the text ends in LF. |
| `[abc]`, `[a-z]`, `[^一-龥]` | Set, inclusive range, complemented set. Put a literal hyphen first or last or escape it. Escape literal brackets. Ranges require two literal endpoints in ascending order. |
| `\d`, `\w`, `\s` | ASCII digits, ASCII letters/digits/underscore, and ASCII whitespace (space or U+0009 through U+000D). Uppercase `\D`, `\W` and `\S` complement these sets. All six work inside classes. |
| `\n`, `\r`, `\t`, `\f`, `\v` | Line feed, carriage return, tab, form feed and vertical tab. Backslash also quotes `\ . ^ $ \| ( ) [ ] { } * + ? -`. |
| `*`, `+`, `?` | Zero or more, one or more, zero or one. |
| `{m}`, `{m,n}`, `{m,}` | Exactly `m`, from `m` to `n` inclusive, at least `m`. Decimal counts range from 0 to 255. |

Apply one quantifier to a literal, dot, class or group. Bare anchors cannot be quantified. Unsupported escapes, malformed classes and repetitions, lazy or possessive suffixes, lookaround, backreferences, inline flags and special group syntax produce errors.

## Bounds and verification

The compiler checks argument types and arity. For `find_all`, the contract kernel must prove `1 <= limit <= 4096` (`limit_bounds`). Both runtimes check the limit again. Syntax, UTF-8 and resource checks run inside the intrinsics. Exceeding a runtime budget returns `Err` without partial results.

- Maximum pattern length is 1,024 bytes. Maximum text length is 1,048,576 bytes.
- Group nesting is limited to 32. Compilation uses at most 2,048 NFA states, including the accepting state and expanded repetitions.
- Each call has 16,777,216 units of matching work. Each state visited at a character boundary costs one unit plus the number of entries in its character class. A literal counts as a one-entry class. The match count limit bounds output, and the work budget applies to the whole scan.

The engine runs a Thompson nondeterministic finite automaton backwards. At each text boundary it visits a state at most once, keeping the furthest possible end. This gives the longest match for every start in one pass, including for nested repetition and nullable cycles. Matching time is linear in text length for a fixed pattern. Scratch space is proportional to text length plus the compiled pattern. The implementation uses Go for the VM and WASM and portable C11 for native builds on Windows and POSIX.
