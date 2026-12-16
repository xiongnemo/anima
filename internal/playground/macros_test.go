package playground

import (
	"strings"
	"testing"
)

func TestMacroPlayground(t *testing.T) {
	src := `macro trace($x):
    tmp = $x
    print(stringify!($x), "=", tmp)
macro twice($x:value):
    print($x, $x)
macro constants(*$rows):
    each $rows:
        def ident!(read_, $0)() -> int[0..100]:
            return $1
constants!{(count, 42), (size, 7)}
def next() -> int:
    print("once")
    return 12
def main() -> int:
    tmp = 3
    trace!(read_count() + tmp)
    twice!(next())
    print(tmp, read_size(), "trace!($x)")
    return 0
`
	resp := Execute(Request{Action: "run", Source: src})
	if !resp.OK || resp.Stdout != "read_count() + tmp = 45\nonce\n12 12\n3 7 trace!($x)\n" {
		t.Fatalf("%+v", resp)
	}
	for _, action := range []string{"format", "lint", "doc", "check"} {
		if r := Execute(Request{Action: action, Source: src}); !r.OK {
			t.Fatalf("%s: %+v", action, r)
		}
	}
	bad := Execute(Request{Action: "run", Source: strings.Replace(src, "(size, 7)", "(size, 101)", 1)})
	if bad.OK || bad.Stage != "verify" || bad.Stdout != "" {
		t.Fatalf("%+v", bad)
	}
	for _, action := range []string{"run", "check", "format", "lint", "doc"} {
		imp := Execute(Request{Action: action, Source: `import macro "a.anm" as a`})
		if imp.OK || !strings.Contains(imp.Stderr, "local macro imports") {
			t.Fatalf("%s: %+v", action, imp)
		}
	}
}

func TestMacroProofLocation(t *testing.T) {
	src := `macro scale($x) = 30 / $x
def main() -> int:
    print(scale!(0))
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if r.OK || r.Stdout != "" || r.Stage != "verify" || len(r.Diagnostics) != 1 {
		t.Fatal(r)
	}
	d := r.Diagnostics[0]
	if d.Location == nil || d.Location.Line != 3 || d.Location.Col != 11 || !strings.Contains(d.Message, "scale! defined on line 1") {
		t.Fatalf("lost expansion location: %+v", d)
	}
}

func TestMacroDefaultLocation(t *testing.T) {
	src := `macro where($n = line!()) = $n
def main() -> int:
    print(where!())
    print(where!(), where!(42))
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "3\n4 42\n" {
		t.Fatal(r)
	}
}

func TestMacroWrapperOrder(t *testing.T) {
	src := `macro wrapped($fn, $body):
    print("before")
    $body
def requires() -> int:
    print("inside")
    return 0
@wrapped()
def main() -> int:
    ensures: result == 0
    requires()
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "before\ninside\n" {
		t.Fatal(r)
	}
}

func TestMacroKeywordLabel(t *testing.T) {
	src := `macro show():
    x = 6
    x = 7
    print(answer(x=x))
def answer(x: int) -> int:
    return x
def main() -> int:
    show!()
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "7\n" {
		t.Fatal(r)
	}
}

func TestMacroInterpolationNames(t *testing.T) {
	src := `entity Order:
    price: int
macro show():
    price = 42
    print(f"{order.price} {'price'} {\"price\"} {Order(price=3).price} {price}")
def main() -> int:
    order = Order(7)
    show!()
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "7 price price 3 42\n" {
		t.Fatal(r)
	}
}

func TestMacroInterpolationBudget(t *testing.T) {
	src := `macro show():
    x = 42
    print(f"{len('CSV')} {x}")
def main() -> int:
    show!()
    return 0
`
	csv := strings.Repeat(`\"`, 8192) + `@0@1`
	r := Execute(Request{Action: "run", Source: strings.Replace(src, "CSV", csv, 1)})
	if !r.OK || r.Stdout != "8196 42\n" {
		t.Fatal(r)
	}
	r = Execute(Request{Action: "run", Source: strings.Replace(src, "{x}", strings.Repeat("{x}", 256), 1)})
	if r.OK || r.Stdout != "" || !strings.Contains(r.Stderr, "interpolation budget") {
		t.Fatal(r)
	}
}

func TestMacroMultilineInterpolation(t *testing.T) {
	src := `macro show():
    price = "private"
    print(f"{f'''\n    {pri\\\n    ce}\n'''}")
def main() -> int:
    price = "caller"
    show!()
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if r.OK || r.Stdout != "" || !strings.Contains(r.Stderr, "bind complex interpolation") {
		t.Fatal(r)
	}
	safe := strings.Replace(src, `price = "private"`, `other = "private"`, 1)
	r = Execute(Request{Action: "run", Source: safe})
	if !r.OK || r.Stdout != "caller\n" {
		t.Fatal(r)
	}
}

func TestMacroInterpolationQuotedScopes(t *testing.T) {
	src := `macro show():
    x = "private"
    print(f"{'''it's''' + x + '''I'm'''}")
def main() -> int:
    x = "caller"
    other = "safe"
    show!()
    return 0
`
	for _, expr := range []string{`'''it's''' + x + '''I'm'''`, `f'{x}'`, `f\"{x}\"`, `x in [other]`, `f'{f\"{x}\"}'`} {
		r := Execute(Request{Action: "run", Source: strings.Replace(src, `'''it's''' + x + '''I'm'''`, expr, 1)})
		if r.OK || r.Stdout != "" || !strings.Contains(r.Stderr, "bind complex interpolation") {
			t.Errorf("%s: %+v", expr, r)
		}
	}
	for _, expr := range []string{`f'x {other}'`, `f\"x {other}\"`, `f'''x {other}'''`, `'''x ''' + other`} {
		r := Execute(Request{Action: "run", Source: strings.Replace(src, `'''it's''' + x + '''I'm'''`, expr, 1)})
		if !r.OK || r.Stdout != "x safe\n" {
			t.Errorf("%s: %+v", expr, r)
		}
	}
}

func TestMacroInterpolation(t *testing.T) {
	src := `macro show():
    金额 = 42
    x = 8
    print(f"{{金额}}: {金额} {x} {tax}")
def main() -> int:
    金额 = 7
    x = 1
    tax = 9
    show!()
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "{金额}: 42 8 9\n" {
		t.Fatal(r)
	}
	bad := Execute(Request{Action: "run", Source: strings.Replace(src, "{x}", "{x + 1}", 1)})
	if bad.OK || bad.Stdout != "" || !strings.Contains(bad.Stderr, "bind complex interpolation") {
		t.Fatal(bad)
	}
}

func TestMacroWorkflowWordsInStatements(t *testing.T) {
	src := `macro show():
    price = 42
    choice: int = price
    print(choice)
    match 1:
        when -> print(price)
    match 1:
        workflow if price == 42 -> print(price)
        _ -> print(0)
def main() -> int:
    price = 7
    choice = 8
    show!()
    print(price, choice)
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "42\n42\n42\n7 8\n" {
		t.Fatal(r)
	}
}

func TestMacroBlockNameIsNotWorkflowSyntax(t *testing.T) {
	src := `macro step($body):
    $body
macro show():
    step!():
        x = 42
        print(x)
    print(x)
def main() -> int:
    x = 7
    show!()
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "42\n7\n" {
		t.Fatal(r)
	}
}

func TestMacroBindingScope(t *testing.T) {
	src := `macro show():
    x = x + 1
    print(x)
    for items in items:
        print(items)
    print(len(items))
def main() -> int:
    x = 1
    items = [3, 4]
    show!()
    print(x)
    return 0
`
	r := Execute(Request{Action: "run", Source: src})
	if !r.OK || r.Stdout != "2\n3\n4\n2\n1\n" {
		t.Fatal(r)
	}
}
