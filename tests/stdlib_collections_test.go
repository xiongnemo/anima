package tests

import (
	"bytes"
	"os/exec"
	"strings"
	"testing"
)

const collectionsSource = `import std.sort as sort
import std.set as sets
import std.deque as dq

def main() -> int:
    m: map[int, str] = {10: "ten", -2: "negative", 2: "two"}
    ks: list[int] = m.keys()
    m[0] = "zero"
    print(ks, m.keys())
    flags: map[bool, int] = {True: 1, False: 2}
    print(flags.keys())
    xs: list[int] = [3, -2, 3, -9]
    print(sort.ints(xs), xs, sort.strings(["z", "A", "2", "10"]))
    s = sets.strings(["x", "x", "a"])
    t = sets.strings(["b", "a"])
    print(sets.items(sets.union(s, t)), sets.items(sets.difference(s, t)), sets.items(sets.intersection(s, t)))
    added = sets.add(mut s, "a")
    removed = sets.remove(mut s, "a")
    print(added, removed, sets.contains(s, "x"))
    nums = sets.ints([10, 2, 2])
    _ = sets.add_int(mut nums, -2)
    print(sets.items_int(nums))
    q = dq.strings()
    _ = dq.push_back(mut q, "a")
    _ = dq.push_front(mut q, "b")
    print(dq.size(q))
    print(dq.pop_front(mut q))
    print(dq.pop_back(mut q))
    print(dq.pop_front(mut q))
    n = dq.ints()
    _ = dq.push_front_int(mut n, 42)
    print(dq.pop_back_int(mut n))
    print(dq.size_int(n))
    return 0
`

func TestCollections(t *testing.T) {
	vm, native := bothBackends(t, "collections", collectionsSource)
	checkArgparse(t, vm, native, nil, 0, `[-2, 2, 10] [-2, 0, 2, 10]
[False, True]
[-9, -2, 3, 3] [3, -2, 3, -9] [10, 2, A, z]
[a, b, x] [x] [a]
False True True
[-2, 2, 10]
2
Some(b)
Some(a)
None
Some(42)
0`)
}

const contextSource = `import std.context as ctx
import std.time as time
import std.io as io
import std.log as log

def main() -> int:
    start = time.monotonic_ms()
    c = ctx.with_timeout(300000)
    other = c
    print(ctx.done(c))
    ctx.cancel(other)
    print(ctx.done(c), ctx.remaining_ms(c), ctx.done(ctx.with_timeout(0)))
    print(time.monotonic_ms() >= start)
    io.write_err("warning\n")
    log.info("a\nb", {"id": "12", "level": "other"})
    return 0
`

func TestContextAndLog(t *testing.T) {
	vm, native := bothBackends(t, "context", contextSource)
	for _, cmd := range [][]string{vm, native} {
		c := exec.Command(cmd[0], cmd[1:]...)
		var buf bytes.Buffer
		c.Stderr = &buf
		out, err := c.Output()
		if err != nil || strings.ReplaceAll(string(out), "\r\n", "\n") != "False\nTrue 0 True\nTrue\n" || strings.TrimSpace(strings.ReplaceAll(buf.String(), "\r\n", "\n")) != `warning
{"fields":{"id":"12","level":"other"},"level":"info","message":"a\nb"}` {
			t.Errorf("%v: %v, stdout=%q stderr=%q", cmd, err, out, buf.String())
		}
	}
}
