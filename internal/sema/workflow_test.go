package sema

import (
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/parser"
)

// A workflow variable is read only where every path to the read has
// assigned it: on a path that has not, it is () on both backends.
func TestSemaWorkflowVariableIsAssignedOnEveryPath(t *testing.T) {
	const head = `workflow W(n: int) -> int:
    verify: sound

    start -> a:
        ok = n > 0
`
	const choice = `
    choice after a:
        when ok -> yes
        when not ok -> no
`
	const missing = "is not assigned on every path"
	cases := []struct {
		name, body string
		want       string // part of the error, or "" when it is accepted
	}{
		{"assigned on one path, read where the paths meet", choice + `
    step yes -> fin:
        d = 5
    step no -> fin:
        print("no")
    step fin -> done:
        return d
`, `"d" ` + missing + ` to step fin`},
		{"the same through a merge", choice + `
    step yes -> m:
        d = 5
    step no -> m:
        print("no")
    merge m after yes, no -> fin
    step fin -> done:
        return d
`, `"d" ` + missing},
		{"read in the guard of a later choice", choice + `
    step yes -> fin:
        d = 5
    step no -> fin:
        print("no")
    step fin:
        print("fin")
    choice after fin:
        when d > 3 -> big
        else -> small
    step big -> done:
        return 1
    step small -> done:
        return 2
`, `"d" ` + missing + ` to this choice`},
		{"read in a fork branch", choice + `
    step yes -> split:
        d = 5
    step no -> split:
        print("no")
    fork split:
        branch left:
            x = d + 1
        branch right:
            y = 2
    join both
    step fin after both -> done:
        return y
`, `"d" ` + missing + ` to branch left`},
		{"updated in place where it may not be assigned", choice + `
    step yes -> fin:
        d = 5
    step no -> fin:
        print("no")
    step fin -> done:
        d += 1
        return 1
`, `"d" ` + missing},
		{"assigned in a step the path does not run", `
    step a -> fin:
        print("a")
    step other -> fin:
        d = 5
    step fin -> done:
        return d
`, `"d" ` + missing},

		{"assigned on both paths", choice + `
    step yes -> fin:
        d = 5
    step no -> fin:
        d = 6
    step fin -> done:
        return d
`, ""},
		{"assigned in the start", `
    step a -> fin:
        d = n
    step fin -> done:
        return d
`, ""},
		{"read on the path that assigned it only", choice + `
    step yes -> done:
        d = 5
        return d
    step no -> done:
        return 2
`, ""},
		{"assigned in a fork branch, read after the join", `
    step a -> split:
        print("a")
    fork split:
        branch left:
            x = 1
        branch right:
            y = 2
    join both
    step fin after both -> done:
        return x + y
`, ""},
		{"a lambda parameter named like a variable of another path", choice + `
    step yes -> fin:
        d = 5
    step no -> fin:
        print("no")
    step fin -> done:
        return [1, 2] |> map(d => d + 1) |> sum()
`, ""},
		{"assigned again where the paths meet, then read", choice + `
    step yes -> fin:
        d = 5
    step no -> fin:
        print("no")
    step fin -> done:
        d = 7
        return d
`, ""},
	}
	for _, c := range cases {
		prog, err := parser.Parse("wf.anm", head+c.body+"\ndef main() -> int:\n    return 0\n")
		if err != nil {
			t.Fatalf("%s: parse: %v", c.name, err)
		}
		_, err = Check(prog)
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: expected it accepted, got %v", c.name, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: expected an error containing %q, got %v", c.name, c.want, err)
		}
	}
}

func TestSemaWorkflowMergeAfters(t *testing.T) {
	const head = `workflow W(n: int) -> int:
    verify: sound

    start -> a:
        ok = n > 0
`
	const choice = `
    choice after a:
        when ok -> yes
        when not ok -> no
`
	cases := []struct {
		name, body string
		want       string
	}{
		{"unknown node", choice + `
    step yes -> m:
        r = 1
    step no -> m:
        r = 2
    merge m after yes, ghost -> fin
    step fin -> done:
        return r
`, `merge m names unknown node "ghost"`},
		{"duplicate node", choice + `
    step yes -> m:
        r = 1
    step no -> m:
        r = 2
    merge m after yes, yes -> fin
    step fin -> done:
        return r
`, `merge m lists "yes" more than once`},
		{"self reference", choice + `
    step yes -> m:
        r = 1
    step no -> m:
        r = 2
    merge m after yes, m -> fin
    step fin -> done:
        return r
`, `merge m cannot be after itself`},
		{"fork", `
    step a -> f:
        print("a")
    fork f:
        branch x:
            call print("x")
    merge m after f -> fin
    join j -> done
    step fin -> done:
        return 1
`, `merge m cannot be after fork "f"`},
		{"step that always returns", choice + `
    step yes -> done:
        return 1
    step no -> m:
        r = 2
    merge m after yes, no -> fin
    step fin -> done:
        return r
`, `merge m is after step "yes", which returns on every path`},
		{"step with different target", choice + `
    step yes -> other:
        r = 1
    step no -> m:
        r = 2
    step other -> done:
        return r
    merge m after yes, no -> fin
    step fin -> done:
        return r
`, `merge m is after step "yes", which goes to "other", not "m"`},
		{"step followed by choice that does not reach merge", choice + `
    step yes:
        r = 1
    choice after yes:
        when ok -> other
        else -> other
    step other -> done:
        return r
    step no -> m:
        r = 2
    merge m after yes, no -> fin
    step fin -> done:
        return r
`, `merge m is after step "yes", which does not go to "m"`},
		{"step with conflicting step after", choice + `
    step yes:
        r = 1
    step s after yes -> done:
        return r
    step no -> m:
        r = 2
    merge m after yes, no -> fin
    step fin -> done:
        return r
`, `merge m is after step "yes", which goes to "s", not "m"`},
		{"two merges after the same step", choice + `
    step yes:
        r = 1
    step no:
        r = 2
    merge m1 after yes -> fin
    merge m2 after yes, no -> fin
    step fin -> done:
        return r
`, `merge m2 is after step "yes", which goes to "m1", not "m2"`},
		{"named choice that does not reach merge", `
    step a -> c:
        r = 1
    choice c:
        when ok -> yes
        else -> no
    step yes -> done:
        return r
    step no -> done:
        return r
    merge m after c -> done
`, `merge m is after choice "c", which does not go to "m"`},
		{"join with different target", `
    step a -> f:
        r = 1
    fork f:
        branch x:
            call print("x")
    join j -> done
    merge m after j -> done
`, `merge m is after join "j", which goes to "done", not "m"`},
		{"merge with different target", choice + `
    step yes -> m1:
        r = 1
    step no -> m1:
        r = 2
    merge m1 after yes, no -> done
    merge m2 after m1 -> done
`, `merge m2 is after merge "m1", which goes to "done", not "m2"`},
		{"wires steps without explicit target", choice + `
    step yes:
        r = 1
    step no:
        r = 2
    merge m after yes, no -> fin
    step fin -> done:
        return r
`, ""},
		{"step followed by choice with branch to merge", choice + `
    step yes:
        r = 1
    choice after yes:
        when ok -> m
        else -> no
    step no -> m:
        r = 2
    merge m after yes, no -> fin
    step fin -> done:
        return r
`, ""},
		{"named choice with branch to merge", `
    step a -> c:
        r = 1
    choice c:
        when ok -> m
        else -> no
    step no -> m:
        r = 2
    merge m after c, no -> fin
    step fin -> done:
        return r
`, ""},
		{"named attached choice with branch to merge", `
    step a:
        r = 1
    choice c after a:
        when ok -> m
        else -> no
    step no -> m:
        r = 2
    merge m after c, no -> fin
    step fin -> done:
        return r
`, ""},
		{"named attached choice that does not reach merge", `
    step a:
        r = 1
    choice c after a:
        when ok -> yes
        else -> no
    step yes -> done:
        return r
    step no -> done:
        return r
    merge m after c -> done
`, `merge m is after choice "c", which does not go to "m"`},
		{"choice branch after else is unreachable", `
    step a -> c:
        r = 1
    choice c:
        else -> no
        when ok -> m
    step no -> m:
        r = 2
    merge m after c, no -> fin
    step fin -> done:
        return r
`, `merge m is after choice "c", which does not go to "m"`},
		{"wires join and chained merge", choice + `
    step yes -> f:
        r = 1
    fork f:
        branch x:
            call print("x")
    join j
    step no:
        r = 2
    merge m1 after j, no
    merge m2 after m1 -> fin
    step fin -> done:
        return r
`, ""},
	}
	for _, c := range cases {
		prog, err := parser.Parse("wf.anm", head+c.body+"\ndef main() -> int:\n    return 0\n")
		if err != nil {
			t.Fatalf("%s: parse: %v", c.name, err)
		}
		_, err = Check(prog)
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: expected it accepted, got %v", c.name, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: expected an error containing %q, got %v", c.name, c.want, err)
		}
	}
}
