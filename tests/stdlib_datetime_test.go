package tests

import (
	"fmt"
	"os/exec"
	"strings"
	"testing"
	"time"
)

func checkDatetime(t *testing.T, src, want string, args ...string) {
	t.Helper()
	vm, native := bothBackends(t, "datetime", src)
	for _, cmd := range [][]string{append(vm, "--"), native} {
		out, err := exec.Command(cmd[0], append(cmd[1:], args...)...).CombinedOutput()
		if err != nil {
			t.Fatalf("%s: %v\n%s", cmd[0], err, out)
		}
		lines := strings.Split(strings.ReplaceAll(string(out), "\r\n", "\n"), "\n")
		expected := strings.Split(want, "\n")
		if len(lines) != len(expected) {
			t.Fatalf("%s: got %d lines, want %d\n%s", cmd[0], len(lines), len(expected), out)
		}
		for i, line := range lines {
			if line != expected[i] {
				t.Fatalf("%s line %d: got %q, want %q", cmd[0], i+1, line, expected[i])
			}
		}
	}
}

func TestDatetimeRoundTrip(t *testing.T) {
	const src = `import std.datetime as dt
import std.cli as cli

def convert(s: str) -> Result[str, str]:
    d = dt.parse_rfc3339(s)?
    text = dt.format_rfc3339(d)?
    weekday = dt.weekday(d.year, d.month, d.day)?
    sec = dt.to_unix(d)?
    ms = dt.to_unix_ms(d)?
    whole = dt.from_unix(sec, d.offset_minutes)?
    milli = dt.from_unix_ms(ms, d.offset_minutes)?
    a = dt.format_rfc3339(whole)?
    b = dt.format_rfc3339(milli)?
    return Ok(f"{text} {weekday} {sec} {ms} {a} {b}")

def main() -> int:
    args: list[str] = cli.args()
    for i in 1..len(args):
        match convert(args[i]):
            Ok(text) -> print(text)
            Err(msg) -> print(msg)
    return 0
`
	args := []string{
		"0001-01-01T00:00:00+23:59",
		"9999-12-31T23:59:59.999999999-23:59",
		"1969-12-31T23:59:59.999999999Z",
		"1970-01-01T05:45:00+05:45",
		"1970-01-01T00:00:00.000000001-00:30",
		"1900-03-01T00:00:00Z",
		"2000-02-29T12:34:56.123400000+00:00",
		"2024-02-29t18:29:00.1z",
		"2100-03-01T00:00:00Z",
	}
	// Sample January boundaries over a full Gregorian cycle, including
	// years in which the mean-year estimate needs correction.
	for year := 1800; year < 2200; year++ {
		args = append(args, fmt.Sprintf("%04d-01-01T00:00:00+05:30", year))
	}
	var want strings.Builder
	for _, s := range args {
		d, err := time.Parse(time.RFC3339Nano, strings.ToUpper(s))
		if err != nil {
			t.Fatal(err)
		}
		weekday := (int(d.Weekday())+6)%7 + 1
		fmt.Fprintln(&want, d.Format(time.RFC3339Nano), weekday, d.Unix(), d.UnixMilli(),
			d.Format(time.RFC3339), d.Truncate(time.Millisecond).Format(time.RFC3339Nano))
	}
	checkDatetime(t, src, want.String(), args...)
}

func TestDatetimeZones(t *testing.T) {
	const src = `import std.datetime as dt

def show(s: str, zone: str) -> Result[str, str]:
    d = dt.parse_rfc3339(s)?
    local = dt.in_zone(d, zone)?
    return dt.format_rfc3339(local)

def show_zone(s: str, zone: str):
    match show(s, zone):
        Ok(text) -> print(text)
        Err(msg) -> print(msg)

def main() -> int:
    show_zone("2024-03-10T06:59:59.999999999Z", "America/New_York")
    show_zone("2024-03-10T07:00:00Z", "America/New_York")
    show_zone("2024-11-03T05:30:00Z", "America/New_York")
    show_zone("2024-11-03T06:30:00Z", "America/New_York")
    show_zone("2024-03-31T00:59:59Z", "Europe/Berlin")
    show_zone("2024-03-31T01:00:00Z", "Europe/Berlin")
    show_zone("2024-10-27T01:00:00Z", "Europe/London")
    show_zone("2024-04-06T15:59:59Z", "Australia/Sydney")
    show_zone("2024-04-06T16:00:00Z", "Australia/Sydney")
    show_zone("2024-10-05T16:00:00Z", "Australia/Sydney")
    show_zone("2024-09-28T14:00:00Z", "Pacific/Auckland")
    show_zone("2024-02-29T18:15:00-05:00", "Asia/Kathmandu")
    show_zone("2010-01-01T00:00:00Z", "Asia/Shanghai")
    show_zone("2035-12-31T23:59:59Z", "Australia/Adelaide")
    show_zone("2009-12-31T23:59:59Z", "Asia/Tokyo")
    show_zone("2036-01-01T00:00:00Z", "America/Los_Angeles")
    show_zone("1970-01-01T00:00:00+01:00", "UTC")
    show_zone("2024-01-01T00:00:00Z", "Local")
    return 0
`
	checkDatetime(t, src, `2024-03-10T01:59:59.999999999-05:00
2024-03-10T03:00:00-04:00
2024-11-03T01:30:00-04:00
2024-11-03T01:30:00-05:00
2024-03-31T01:59:59+01:00
2024-03-31T03:00:00+02:00
2024-10-27T01:00:00Z
2024-04-07T02:59:59+11:00
2024-04-07T02:00:00+10:00
2024-10-06T03:00:00+11:00
2024-09-29T03:00:00+13:00
2024-03-01T05:00:00+05:45
2010-01-01T08:00:00+08:00
2036-01-01T10:29:59+10:30
named zone outside 2010..2035
named zone outside 2010..2035
1969-12-31T23:00:00Z
unsupported time zone
`)
}

func TestDatetimeValidation(t *testing.T) {
	const src = `import std.datetime as dt
import std.cli as cli

def reject(value: Result[dt.DateTime, str]):
    match value:
        Ok(_) -> print("unexpected success")
        Err(_) -> print("rejected")

def check() -> Result[str, str]:
    d = dt.make(2000, 2, 29, 0, 30, 0, 123, 60)?
    utc = dt.at_offset(d, 0)?
    d.day = 30
    match dt.format_rfc3339(d):
        Ok(_) -> print("accepted invalid entity")
        Err(_) -> print("rejected")
    return dt.format_rfc3339(utc)

def main() -> int:
    print(dt.is_leap_year(1900), dt.is_leap_year(2000), dt.days_in_month(2024, 2), dt.days_in_month(2024, 13))
    print(dt.valid_date(0, 1, 1), dt.valid_date(2024, 4, 31), dt.valid_date(2024, 12, 31))
    match check():
        Ok(text) -> print(text)
        Err(msg) -> print(msg)
    reject(dt.make(2020, 1, 1, 0, 0, 0, 1000000000, 0))
    reject(dt.from_unix(0, -1440))
    reject(dt.from_unix(9223372036854775807, 0))
    reject(dt.from_unix_ms(-9223372036854775807, 0))
    reject(dt.from_unix(-62135596800, -1))
    reject(dt.from_unix_ms(253402300799999, 1))
    args: list[str] = cli.args()
    for i in 1..len(args):
        reject(dt.parse_rfc3339(args[i]))
    return 0
`
	invalid := []string{
		"", "0000-01-01T00:00:00Z", "1900-02-29T00:00:00Z", "2100-02-29T00:00:00Z",
		"2023-04-31T00:00:00Z", "2024-01-01T24:00:00Z", "2024-01-01T00:60:00Z",
		"2016-12-31T23:59:60Z", "2024-01-01T00:00:00", "2024-01-01 00:00:00Z",
		"2024-01-01T00:00:00.Z", "2024-01-01T00:00:00.1234567890Z", "2024-01-01T00:00:00.1aZ",
		"2024-01-01T00:00:00+24:00", "2024-01-01T00:00:00+00:60", "2024-01-01T00:00:00-00:00",
		"2024-01-01T00:00:00Zjunk", "2024-01-01T00:00:00+0000", "2024-01-01T00:00:00+00.00",
		"2024-01-01T00:+1:00Z", "2024-01-01T00:00:00.éZ", "2024-01-01T00:00:00z ",
	}
	checkDatetime(t, src, "False True 29 0\nFalse False True\nrejected\n2000-02-28T23:30:00.000000123Z\n"+strings.Repeat("rejected\n", 6+len(invalid)), invalid...)
}
