package tests

import (
	"fmt"
	"os/exec"
	"strings"
	"testing"
)

func TestStdlibDecimal(t *testing.T) {
	type example struct{ call, want string }
	cases := []example{
		{`d.parse("+0012.3", 3)`, "12300 3 12.300"},
		{`d.parse("-0.00", 3)`, "0 3 0.000"},
		{`d.parse("-0.001", 3)`, "-1 3 -0.001"},
		{`d.parse("9", 18)`, "9000000000000000000 18 9.000000000000000000"},
		{`d.parse("0000000000000000000009223372036854775807", 0)`, "9223372036854775807 0 9223372036854775807"},
		{`d.parse("-9223372036854775808", 0)`, "-9223372036854775808 0 -9223372036854775808"},
		{`d.parse("9.223372036854775807", 18)`, "9223372036854775807 18 9.223372036854775807"},
		{`d.parse("-92233720368547758.08", 2)`, "-9223372036854775808 2 -92233720368547758.08"},
		{`d.parse("9.223372036854775808", 18)`, "decimal overflow"},
		{`d.parse("-92233720368547758.09", 2)`, "decimal overflow"},
		{`d.parse("922337203685477581", 1)`, "decimal overflow"},
		{`d.parse("1.230", 2)`, "too many fractional digits"},
		{`d.parse("1.1", 0)`, "too many fractional digits"},
		{`d.parse("0", -1)`, "invalid scale"},
		{`d.parse("0", 19)`, "invalid scale"},
		// show also checks format on Decimals constructed without parse.
		{`Ok(amount(0, 19))`, "invalid scale"},
		{`Ok(amount(0, -1))`, "invalid scale"},

		{`d.add(amount(127, 2), amount(-87, 2))`, "40 2 0.40"},
		{`d.subtract(amount(127, 2), amount(128, 2))`, "-1 2 -0.01"},
		{`d.add(amount(999999999, 2), amount(2, 2))`, "1000000001 2 10000000.01"},
		{`d.subtract(amount(-999999999, 2), amount(2, 2))`, "-1000000001 2 -10000000.01"},
		{`d.subtract(amount(1000000000, 0), amount(1, 0))`, "999999999 0 999999999"},
		{`d.add(amount(-2000000000, 0), amount(1, 0))`, "-1999999999 0 -1999999999"},
		{`d.add(hi, amount(1, 0))`, "decimal overflow"},
		{`d.add(lo, amount(-1, 0))`, "decimal overflow"},
		{`d.add(lo, hi)`, "-1 0 -1"},
		{`d.add(hi, lo)`, "-1 0 -1"},
		{`d.add(amount(0, 0), lo)`, "-9223372036854775808 0 -9223372036854775808"},
		{`d.subtract(lo, amount(1, 0))`, "decimal overflow"},
		{`d.subtract(hi, amount(-1, 0))`, "decimal overflow"},
		{`d.subtract(amount(0, 0), lo)`, "decimal overflow"},
		{`d.subtract(amount(-1, 0), lo)`, "9223372036854775807 0 9223372036854775807"},
		{`d.subtract(lo, lo)`, "0 0 0"},
		{`d.add(lo, amount(0, 2))`, "invalid or mismatched scales"},
		{`d.subtract(amount(0, 19), amount(0, 19))`, "invalid or mismatched scales"},

		{`d.rescale(hi, 1, "exact")`, "decimal overflow"},
		{`d.rescale(lo, 1, "truncate")`, "decimal overflow"},
		{`d.rescale(lo, 0, "exact")`, "-9223372036854775808 0 -9223372036854775808"},
		{`d.rescale(amount(-9, 0), 18, "exact")`, "-9000000000000000000 18 -9.000000000000000000"},
		{`d.rescale(amount(-9223372036854775807 - 1, 18), 0, "floor")`, "-10 0 -10"},
		{`d.rescale(amount(9223372036854775807, 18), 0, "half_up")`, "9 0 9"},
		{`d.rescale(amount(-1000, 4), 1, "exact")`, "-1 1 -0.1"},
		{`d.rescale(amount(1, 18), 0, "exact")`, "inexact decimal"},
		{`d.rescale(amount(125, 2), 1, "half_even")`, "12 1 1.2"},
		{`d.rescale(amount(135, 2), 1, "half_even")`, "14 1 1.4"},
		{`d.rescale(amount(-125, 2), 1, "half_even")`, "-12 1 -1.2"},
		{`d.rescale(amount(-135, 2), 1, "half_even")`, "-14 1 -1.4"},
		{`d.rescale(amount(125, 2), 1, "half_up")`, "13 1 1.3"},
		{`d.rescale(amount(-125, 2), 1, "half_up")`, "-13 1 -1.3"},
		{`d.rescale(amount(12499, 4), 1, "half_up")`, "12 1 1.2"},
		{`d.rescale(amount(-12501, 4), 1, "half_even")`, "-13 1 -1.3"},
		{`d.rescale(amount(-5, 1), 0, "half_even")`, "0 0 0"},
		{`d.rescale(amount(999, 2), 1, "half_up")`, "100 1 10.0"},
		{`d.rescale(amount(-101, 2), 0, "floor")`, "-2 0 -2"},
		{`d.rescale(amount(-101, 2), 0, "ceiling")`, "-1 0 -1"},
		{`d.rescale(amount(101, 2), 0, "ceiling")`, "2 0 2"},
		{`d.rescale(amount(-199, 2), 0, "truncate")`, "-1 0 -1"},
		{`d.rescale(amount(1, -1), 0, "exact")`, "invalid scale"},
		{`d.rescale(lo, 19, "exact")`, "invalid scale"},
		{`d.rescale(hi, 0, "unknown")`, "invalid rounding mode"},
	}
	for _, input := range []string{"", "-", "+", ".", "+.1", ".1", "1.", "1.2.3", "-+1", " 1", "1 ", "1e2", "1_2", "１２", "0x10", "1,000", "1.-2"} {
		cases = append(cases, example{fmt.Sprintf("d.parse(%q, 2)", input), "invalid decimal"})
	}

	var src strings.Builder
	src.WriteString(`import std.decimal as d

def amount(units: int, scale: int) -> d.Decimal:
    return d.Decimal(units=units, scale=scale)

def show(result: Result[d.Decimal, str]):
    match result:
        Err(msg) -> print(msg)
        Ok(value) ->
            match d.format(value):
                Err(msg) -> print(msg)
                Ok(text) -> print(value.units, value.scale, text)

def main() -> int:
    hi = amount(9223372036854775807, 0)
    lo = amount(-9223372036854775807 - 1, 0)
`)
	for _, tc := range cases {
		fmt.Fprintf(&src, "    show(%s)\n", tc.call)
	}
	src.WriteString("    return 0\n")

	vm, native := bothBackends(t, "decimal", src.String())
	for _, cmd := range [][]string{vm, native} {
		out, err := exec.Command(cmd[0], cmd[1:]...).CombinedOutput()
		if err != nil {
			t.Fatalf("%q: %v\n%s", cmd, err, out)
		}
		lines := strings.Split(strings.TrimSuffix(strings.ReplaceAll(string(out), "\r\n", "\n"), "\n"), "\n")
		if len(lines) != len(cases) {
			t.Fatalf("%q: expected %d cases, got\n%s", cmd, len(cases), out)
		}
		for i, tc := range cases {
			if lines[i] != tc.want {
				t.Errorf("%q: %s = %q, want %q", cmd, tc.call, lines[i], tc.want)
			}
		}
	}
}
