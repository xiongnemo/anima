# std.datetime

Convert between Gregorian calendar dates, RFC 3339 strings and Unix timestamps. Each `DateTime` carries its UTC offset in **minutes east of UTC**. The same input gives the same result regardless of the host clock, locale, `TZ` or installed time zone database.

```anima
import std.datetime as dt

def display() -> Result[str, str]:
    instant = dt.parse_rfc3339("2024-03-10T07:00:00.125Z")?
    print(dt.to_unix_ms(instant)?)
    local = dt.in_zone(instant, "America/New_York")?
    return dt.format_rfc3339(local)

def main() -> int:
    match display():
        Ok(text) -> print(text)
        Err(msg) -> return 1
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-datetime)

```text
1710054000125
2024-03-10T03:00:00.125-04:00
```

## Calendar and offsets

`DateTime` has eight `int` fields in the order shown in `make`. The proleptic Gregorian calendar covers years 1 through 9999, months 1 through 12 and days starting at 1. Hours run from 0 through 23, minutes and seconds from 0 through 59, and nanoseconds from 0 through 999999999. Offsets range from −1439 through +1439 minutes. For example, India uses 330 and New York in winter uses −300.

| Call | Return | Meaning |
| --- | --- | --- |
| `is_leap_year(year)` | `bool` | Gregorian leap rule, false outside the supported years |
| `days_in_month(year, month)` | `int[0..31]` | Month length, zero for an invalid year or month |
| `valid_date(year, month, day)` | `bool` | Check the full calendar date |
| `weekday(year, month, day)` | `Result[int, str]` | Monday = 1 through Sunday = 7 |
| `make(year, month, day, hour, minute, second, nanosecond, offset_minutes)` | `Result[DateTime, str]` | Validate all eight fields |
| `at_offset(d, offset_minutes)` | `Result[DateTime, str]` | Represent the same instant at a new offset |

## RFC 3339 and Unix time

In the tables, `d` is a `DateTime`, `text` and `zone` are strings, and all other arguments are integers.

| Call | Return | Meaning |
| --- | --- | --- |
| `parse_rfc3339(text)` | `Result[DateTime, str]` | Parse a timestamp with an explicit, known offset |
| `format_rfc3339(d)` | `Result[str, str]` | Use uppercase T and Z, preserve nonzero offsets and trim trailing fractional zeros |
| `to_unix(d)` | `Result[int, str]` | Whole Unix seconds |
| `from_unix(seconds, offset_minutes)` | `Result[DateTime, str]` | Convert Unix seconds to local time |
| `to_unix_ms(d)` | `Result[int, str]` | Whole Unix milliseconds |
| `from_unix_ms(ms, offset_minutes)` | `Result[DateTime, str]` | Convert milliseconds, including values from `std.time.now_ms()` |

The accepted RFC 3339 subset uses `YYYY-MM-DDThh:mm:ss`, an optional decimal point and 1–9 fractional digits, then `Z` or `±hh:mm`. Lowercase `t` and `z` also work. Leap seconds, unknown offset `-00:00`, whitespace, trailing data and extra fractional digits produce `Err`. Formatting uses `Z` for offset zero.

Unix time starts at 1970-01-01T00:00:00Z. Every day counts 86400 seconds. Both integer conversions round down, so 1969-12-31T23:59:59.999999999Z yields −1 second or −1 millisecond. The year bound applies to the calendar date at the requested offset. A change of offset that crosses that bound returns `Err`.

## Named time zones

| Call | Return | Meaning |
| --- | --- | --- |
| `zone_offset(seconds, zone)` | `Result[int, str]` | Minutes east of UTC at a Unix second |
| `in_zone(d, zone)` | `Result[DateTime, str]` | Convert an instant, preserving its nanoseconds |

`UTC` and `Etc/UTC` always have offset zero. The following case-sensitive region names support **2010 through 2035 by UTC year**. The rules are fixed in the module. Future changes to legislation require a module update. Unsupported names and years return `Err`.

| Rule | Names |
| --- | --- |
| US and Canada | `America/New_York`, `America/Toronto`, `America/Chicago`, `America/Denver`, `America/Los_Angeles` |
| Europe | `Europe/London`, `Europe/Dublin`, `Europe/Paris`, `Europe/Berlin`, `Europe/Rome`, `Europe/Madrid`, `Europe/Athens`, `Europe/Helsinki` |
| Australia | `Australia/Sydney`, `Australia/Melbourne`, `Australia/Adelaide` |
| New Zealand | `Pacific/Auckland` |
| Fixed offset | `Asia/Shanghai`, `Asia/Hong_Kong`, `Asia/Singapore`, `Asia/Tokyo`, `Asia/Seoul`, `Asia/Kolkata`, `Asia/Kathmandu`, `Asia/Dubai`, `Australia/Perth`, `Australia/Brisbane`, `America/Phoenix`, `Pacific/Honolulu` |

Summer time adds one hour. The US and Canadian zones switch at 02:00 local time on the second Sunday in March and the first Sunday in November. European zones switch at 01:00 UTC on the last Sundays in March and October. The Australian zones with summer time start at 02:00 on the first Sunday in October and Auckland starts at 02:00 on the last Sunday in September. Both end at 03:00 local time on the first Sunday in April. The new offset applies at the transition instant.

Conversion starts from an instant with a known offset. In the repeated autumn hour, 2024-11-03T01:30:00-04:00 and 2024-11-03T01:30:00-05:00 identify two different instants in New York. Supply an explicit offset to disambiguate local input. The output stores the resolved offset only. Reapply `in_zone` when converting a different instant.

## Verification

The compiler verifies this bundled Anima source with each importing program, including arithmetic and byte access bounds. Functions accepting a `DateTime` recheck its fields, including values constructed or modified directly. Calendar rules and transition dates are implemented in source and exercised by VM and native parity tests. The safety checks do not prove agreement with every revision of the IANA database.
