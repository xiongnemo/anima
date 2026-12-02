package rel_test

import (
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/parser"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/rel"
)

func verifySrc(t *testing.T, src string) *rel.Report {
	t.Helper()
	prog, err := parser.Parse("test.anm", src)
	if err != nil {
		t.Fatalf("parse failed: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("sema failed: %v", err)
	}
	return rel.Verify(info)
}

func TestOrgHierarchyAcyclicAndClosure(t *testing.T) {
	src := `
entity User:
    name: str
    rel manager -> 0..1 User

model OrgModel:
    scope 4
    fact acyclic(User.manager)
    assert NoSelfManage: forall u: User => u not in u.manager
    assert NoTwoCycle: forall u: User => forall v: User => not (v in u.manager and u in v.manager)
    assert SelfInReflClosure: forall u: User => u in u.*manager
    run HasThreeChain: exists a: User => exists b: User => exists c: User => b in a.manager and c in b.manager and c in a.^manager
`
	rep := verifySrc(t, src)
	if !rep.OK() {
		t.Fatalf("expected OrgModel to pass, got errors: %v", rep.Errors())
	}
	if rep.Proved != 5 || rep.Failed != 0 {
		t.Fatalf("expected 5 proved (satisfiable + 3 asserts + 1 run), got proved=%d failed=%d", rep.Proved, rep.Failed)
	}
}

func TestCycleCounterexampleFound(t *testing.T) {
	src := `
entity User:
    name: str
    rel manager -> 0..1 User

model CyclicOrg:
    scope 3
    fact irreflexive(User.manager)
    assert NoCycles: forall u: User => u not in u.^manager
`
	rep := verifySrc(t, src)
	if rep.OK() {
		t.Fatalf("expected NoCycles to fail with a 2-cycle counterexample")
	}
	errs := strings.Join(rep.Errors(), "\n")
	if !strings.Contains(errs, "NoCycles") || !strings.Contains(errs, "counterexample:") {
		t.Fatalf("expected NoCycles counterexample in errors, got:\n%s", errs)
	}
}

func TestVacuousModelDetected(t *testing.T) {
	// Every finite non-empty graph where every node has out-degree 1 must have a cycle.
	src := `
entity Node:
    id: int
    rel parent -> 1 Node

model ImpossibleTree:
    scope 4
    fact acyclic(Node.parent)
`
	rep := verifySrc(t, src)
	if rep.OK() {
		t.Fatalf("expected ImpossibleTree to fail vacuity check")
	}
	errs := strings.Join(rep.Errors(), "\n")
	if !strings.Contains(errs, "vacuous model") {
		t.Fatalf("expected vacuous model error, got:\n%s", errs)
	}
}

func TestUnrelatedEntitiesDoNotMaskVacuity(t *testing.T) {
	// 1. Quantified variable shadowing an unrelated entity name (Bystander)
	// must NOT pull Bystander into the model to mask Node's vacuity.
	srcShadow := `
entity Bystander:
    x: int

entity Node:
    id: int
    rel parent -> 1 Node

model ShadowVacuous:
    scope 3
    fact acyclic(Node.parent)
    assert Self: forall Bystander: Node => Bystander not in Bystander.parent
`
	rep1 := verifySrc(t, srcShadow)
	if rep1.OK() {
		t.Fatalf("expected ShadowVacuous to fail vacuity check despite shadowed variable name")
	}

	// 2. Reverse navigation .~parent on Node must NOT pull in Other/OtherTarget
	// that happen to reuse the relation name `parent`.
	srcRev := `
entity OtherTarget:
    x: int

entity Other:
    rel parent -> 0..1 OtherTarget

entity Node:
    id: int
    rel parent -> 1 Node

model ReverseVacuous:
    scope 3
    fact acyclic(Node.parent)
    assert NoSelfRev: forall n: Node => n not in n.~parent
`
	rep2 := verifySrc(t, srcRev)
	if rep2.OK() {
		t.Fatalf("expected ReverseVacuous to fail vacuity check despite reused relation name on unrelated entity")
	}
}

func TestAtomlessModelRejectedAsVacuous(t *testing.T) {
	src := `
entity Plain:
    x: int

model EmptyModel:
    scope 3
`
	rep := verifySrc(t, src)
	if rep.OK() {
		t.Fatalf("expected atomless EmptyModel to fail vacuity check")
	}
	errs := strings.Join(rep.Errors(), "\n")
	if !strings.Contains(errs, "references no entities") {
		t.Fatalf("expected atomless vacuous error, got:\n%s", errs)
	}
}

func TestPigeonholeWithInjectiveAndPerEntityScope(t *testing.T) {
	src := `
entity User:
    name: str
    rel badge -> 1 Badge

entity Badge:
    code: int

model BadgeModel:
    scope User=3, Badge=2
    fact injective(User.badge)
    assert AtMostTwoUsers: forall a: User => forall b: User => forall c: User => a == b or b == c or a == c
    run TwoUsers: exists a: User => exists b: User => a != b
`
	rep := verifySrc(t, src)
	if !rep.OK() {
		t.Fatalf("expected BadgeModel to pass, got errors: %v", rep.Errors())
	}
	// Now verify that asking for 3 distinct users fails.
	srcFail := src + `    run ThreeUsers: exists a: User => exists b: User => exists c: User => a != b and b != c and a != c
`
	repFail := verifySrc(t, srcFail)
	if repFail.OK() {
		t.Fatalf("expected ThreeUsers run to fail by pigeonhole principle")
	}
}

func TestRBACReverseNavSetOpsAndSubset(t *testing.T) {
	src := `
entity Perm:
    name: str

entity Role:
    title: str
    rel perms -> 0..* Perm

entity User:
    name: str
    rel roles -> 1..* Role

model RBAC:
    scope 3
    fact surjective(User.roles)
    fact forall u: User => nonempty(u.roles)
    assert EveryRoleHasUser: forall r: Role => nonempty(r.~roles)
    assert UserPermsSubsetAllPerms: forall u: User => (u.roles.perms | u.roles.perms) subset Perm
    assert DiffWithSelfEmpty: forall u: User => empty(u.roles - u.roles)
    assert ReverseRoundTrip: forall u: User => forall r: Role => (r in u.roles <=> u in r.~roles)
    run SharedPerm: exists u: User => exists v: User => u != v and nonempty(u.roles.perms & v.roles.perms)
`
	rep := verifySrc(t, src)
	if !rep.OK() {
		t.Fatalf("expected RBAC model to pass, got errors: %v", rep.Errors())
	}
}

func TestMultiplicityBoundsInRelationalModel(t *testing.T) {
	src := `
entity Item:
    price: int

entity Order:
    id: int
    rel items -> 2..3 Item

model SmallItemScope:
    scope Order=2, Item=1
    assert NoOrderCanExist: no o: Order => o == o
`
	rep := verifySrc(t, src)
	if !rep.OK() {
		t.Fatalf("expected SmallItemScope to pass (Item#0 can exist, Order cannot), got errors: %v", rep.Errors())
	}
}

func TestRelationalModelSemaErrors(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "scope zero rejected",
			src: `
entity A:
    x: int
model M:
    scope 0
`,
			want: "must be in 1..8",
		},
		{
			name: "scope out of range",
			src: `
entity A:
    x: int
model M:
    scope 9
`,
			want: "must be in 1..8",
		},
		{
			name: "non-homogeneous acyclic",
			src: `
entity A:
    rel b -> 1 B
entity B:
    x: int
model M:
    fact acyclic(A.b)
`,
			want: "requires a homogeneous relation",
		},
		{
			name: "mismatched entity equality",
			src: `
entity A:
    x: int
entity B:
    y: int
model M:
    assert Bad: forall a: A => forall b: B => a == b
`,
			want: "different entities",
		},
		{
			name: "unknown relation",
			src: `
entity A:
    x: int
model M:
    assert Bad: forall a: A => empty(a.nope)
`,
			want: "has no relation",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			prog, err := parser.Parse("bad.anm", tc.src)
			if err != nil {
				t.Fatalf("parse failed unexpectedly: %v", err)
			}
			_, err = sema.Check(prog)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected sema error containing %q, got %v", tc.want, err)
			}
		})
	}
}

func TestAlloyQuantifiersCardinalityAndSetEquality(t *testing.T) {
	src := `entity Node:
    rel children -> 0..* Node

model TreeProps:
    scope Node = 3
    fact Acyclic: acyclic(Node.children)
    fact SingleParent: all n: Node => lone(n.~children)
    fact UniqueRoot: one r: Node => all n: Node => n in r.*children

    assert RootEqualsAll: all r: Node => (no(r.~children) => r.*children == Node)
    assert DisjointKids: forall a, b: Node => (a != b => no(a.children & b.children))
    assert NoSharedChild: no a, b: Node => (a != b and some(a.children & b.children))
    assert LoneRoot: lone r: Node => no(r.~children)
    assert QuantWordAsVar: forall one: Node => one in Node
    run HasChild: some r: Node => some(r.children)
`
	rep := verifySrc(t, src)
	if !rep.OK() {
		t.Fatalf("expected TreeProps to pass, got failures: %+v", rep.Errors())
	}
}
