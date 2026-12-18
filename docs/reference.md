# Anima Language Reference

Anima (`.anm`) is a statically typed, indentation-delimited systems and modeling language. Executable code and formal models can live in the same source file. See the [searchable language manual](https://anima.anzupop.com/reference.html), [tutorial](https://anima.anzupop.com/quickstart.html) or [standard library](https://anima.anzupop.com/stdlib.html).

**Execution.** A module contains declarations. Use a parameterless `main` for an executable. Without one, the ordinary VM runner tries the first parameterless workflow; a pure model can be checked without an entry point. [Try the entry point](https://anima.anzupop.com/playground.html#example=reference-entry-en): `successor(41)` prints 42; `successor(100)` violates the parameter range before anything is printed.

**Verification.** After macro expansion, loading and type checking, the applicable kernels check contracts, concurrency and ownership, workflows, relational models and distributed protocols. A [bounded pass](https://anima.anzupop.com/reference-verification.html#status) applies only within the selected limits. Both failure and uncertainty block execution and native builds. See also [how the compiler bootstraps](https://anima.anzupop.com/bootstrap.html).

**Contents:**

[1. Lexical structure](#1-lexical-structure) · [2. Modules & imports](#2-modules--imports) · [3. Types & refinement ranges](#3-types--refinement-ranges) · [4. Expressions & operators](#4-expressions--operators) · [5. Statements & control flow](#5-statements--control-flow) · [6. Functions & SPARK contracts](#6-functions--spark-contracts) · [7. Entities, relations & algebraic types](#7-entities-relations--algebraic-types) · [8. Ownership & ports](#8-ownership--ports) · [9. Concurrency models (FSP / LTS)](#9-concurrency-models-fsp--lts) · [10. Workflows (Petri / WF-nets)](#10-workflows-petri--wf-nets) · [11. Bounded relational models (Alloy)](#11-bounded-relational-models-alloy) · [12. Distributed protocols (BMC)](#12-distributed-protocols-bmc) · [13. Standard library](#13-standard-library) · [14. CLI, LSP & diagnostics](#14-cli-lsp--diagnostics)

[15. Macros](#15-macros)

---

## 1. Lexical structure

- **Encoding & layout**: UTF-8 with `INDENT` / `DEDENT`. Prefer four spaces. The host counts a tab as four spaces and rejects mixing tabs and spaces in one indentation.
- **Comments & doc comments**:
  - `# ...` — ordinary line comment, ignored by documentation tools.
  - `## ...` — declaration documentation comment (outer doc, like Rust `///`), attached to the immediately following declaration or member (`def`, `entity`, field, `type`, `workflow`, `machine`, `state`, etc.). Supports Markdown and is rendered by LSP Hover, Completion, Signature Help, and `anima doc`.
  - `##! ...` — module documentation comment (inner doc, like Rust `//!`) at the top of a file, describing the entire module.
- **Identifiers**: The host accepts a Unicode letter or `_` followed by letters, decimal digits or `_`. Prefer ASCII names for portability.
- **Integer literals**: Signed 64-bit integers (`int`). Use decimal (`42`, `1_000_000`), hexadecimal (`0xFF`) or binary (`0b1010`). The host reads `010` as octal 8; it rejects `0o755`.
- **String literals**: Double-quoted `"hello\n"` or single-quoted `'hello'`, plus triple-quoted multiline strings `"""..."""` and `'''...'''` (which strip common indentation). Escapes include `\n`, `\r`, `\t`, `\\`, `\"`, `\'`. Do not rely on `\xNN` for byte escapes.
- **Format strings**: `f"balance={acc.balance}, ok={ok}"` and multiline `f"""..."""` / `f'''...'''` interpolate expressions inside `{...}` (escape literal braces with `{{` and `}}`).
- **Booleans & none**: `True`, `False`, `None`.

### Hard keywords

```text
import  as  def  mut  if  elif  else  match  for  in  while  return
run_workflow  and  or  not  implies  True  False  None  with
```

### Contextual modeling keywords

Used at declaration or clause positions: `type`, `entity`, `rel`, `invariant`, `requires`, `ensures`, `decreases`, `old`, `own`, `port`, `extern`, `protocol`, `machine`, `monitor`, `property`, `progress`, `system`, `compose`, `check`, `hide`, `priority_low`, `deadlock_free`, `satisfies`, `ltl`, `always`, `eventually`, `workflow`, `verify`, `pool`, `start`, `step`, `choice`, `merge`, `fork`, `branch`, `join`, `after`, `when`, `sync`, `acquire`, `release`, `call`, `done`, `model`, `scope`, `fact`, `assert`, `run`, `forall`, `all`, `exists`, `some`, `no`, `one`, `lone`, `role`, `state`, `message`, `network`, `max_inflight`, `max_crashes`, `bound`, `max_states`, `action`, `on`, `recv`, `send`, `broadcast`, `reachable`.

---

## 2. Modules & imports

Standard library modules and local `.anm` files are imported at the top of a file:

```anima
import std.socket as sock  # standard library module, used as `sock.`
import std.json as json  # JSON encode/decode, used as `json.`
import std.concurrent as conc  # verified concurrency primitives, used as `conc.`
import "./lexer.anm" as lex  # local file relative to this one, used as `lex.`
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-imports)

- **Standard modules**: see the [standard library](stdlib.md) or run `anima stdlib`.
- **Local modules**: Relative paths (`"./mod.anm"`, `"../common/util.anm"`) load another `.anm` file. Circular imports are rejected. All imported modules are verified together before execution.

---

## 3. Types & refinement ranges

### Built-in types

| Type | Description |
|---|---|
| `int` | Signed 64-bit integer (`-2^63` to `2^63 - 1`); arithmetic overflow is statically rejected |
| `int[lo..hi]` | Refinement integer range (`lo <= x <= hi`), proved at every declaration, assignment, and call |
| `bool` | Boolean (`True` / `False`) |
| `str` | Immutable string; `len` counts bytes. Use `std.utf8` for strict decoding and scalar counts. |
| `void` | No result (return annotation may be omitted on procedures) |
| `list[T]` | Growable homogeneous list |
| `map[K, V]` | Key-value map (`K` is `int`, `str`, or `bool`) |
| `Option[T]` | `Some(T)` or `None` |
| `Result[T, E]` | `Ok(T)` or `Err(E)` |
| `ByteView` | Immutable zero-copy byte slice (`std.bytes`) |

### Type aliases

```anima
type Money = int[0..1_000_000]  # refinement type: an amount from 0 to 1,000,000
type Port  = int[1..65535]  # a TCP/UDP port number
type MaybeUser = Option[User]  # alias for an optional User
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-aliases)

### Range preservation

A variable declared with a refinement type keeps its range across all subsequent assignments and loop iterations:

```anima
i: int[0..10] = 0  # annotated variable: SPARK tracks its range
while i < 10:  # loop while i is below 10
    decreases: 10 - i  # termination measure: must shrink each iteration
    i = i + 1  # advance the counter
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-range)

SPARK proves `i + 1` stays within `0..10` and cannot overflow `int64`.

---

## 4. Expressions & operators

### Precedence (lowest to highest)

| Level | Operators | Meaning |
|---|---|---|
| 1 | `\|>` | Pipeline (`x \|> f(a)` desugars to `f(x, a)`) |
| 2 | `implies` | Logical implication (boolean) |
| 3 | `or` | Short-circuit logical OR |
| 4 | `and` | Short-circuit logical AND |
| 5 | `not` | Logical NOT |
| 6 | `==` `!=` `<` `<=` `>` `>=` `in` | Comparison and membership |
| 7 | `..` | Range in a `for` loop (exclusive upper bound) |
| 8 | `with` | Functional entity copy (`e with { field: val }`) |
| 9 | `\|` | Bitwise OR (`int`) |
| 10 | `^` | Bitwise XOR (`int`) |
| 11 | `&` | Bitwise AND (`int`) |
| 12 | `<<` `>>` | Bit shifts (`int`; shift count proved in `0..63`) |
| 13 | `+` `-` | Addition, subtraction (overflow checked) |
| 14 | `*` `/` `%` | Multiplication, division, remainder (divisor `!= 0` and overflow checked) |
| 15 | `-x` `~x` | Unary negation, bitwise NOT |
| 16 | `e?` `e[i]` `e.f` `e(...)` | Error propagation, indexing, field/method access, call |

Arithmetic at a given level groups left. `implies` groups right. Use `a < b and b < c`, not `a < b < c`.

### Lambdas & pipelines

```anima
total = [1, -2, 3, 4]  # start the pipeline with a list literal
    |> filter((x) => x > 0)  # keep only positive values
    |> map((x) => x * 10)  # multiply each by 10
    |> fold(0, (acc, x) => acc + x)  # add them up, starting from 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-pipeline)

Pipeline stages include `map`, `filter`, `fold`, `take`, `drop`, `any`, `all`, `sum`, `count`, `reverse`, `unwrap_or`, `and_then`, plus any user-defined function taking the piped value as its first argument.

### Error propagation (`?`)

On `Result[T, E]` or `Option[T]`, `expr?` unwraps `Ok(v)` / `Some(v)` or returns `Err(e)` / `None` immediately from the enclosing function. It does not close handles. [Try propagation and matching](https://anima.anzupop.com/playground.html#example=reference-propagate-en).

---

## 5. Statements & control flow

- **Variable declaration & assignment**:
  ```anima
  x = 10
  y: int[0..100] = 25
  y += 5
  xs[0] = 42
  acc.balance = acc.balance - amt
  ```

  [Try in Playground](https://anima.anzupop.com/playground.html#example=doc-assignment)
- **Conditionals**: `if cond: ... elif cond2: ... else: ...`
- **Bounded `for` loops**:
  ```anima
  for i in 0..10:       # 0, 1, ..., 9
      if sum <= 100:
          sum += i
  for item in items:    # iterate over list[T]
      print(item)
  ```

  [Try in Playground](https://anima.anzupop.com/playground.html#example=doc-for)
- **`while` loops with termination**:
  ```anima
  while n > 0:
      invariant: n >= 0
      decreases: n
      n = n - 1
  ```

  [Try in Playground](https://anima.anzupop.com/playground.html#example=doc-while)
- **Exhaustive `match`** (statement or expression):
  ```anima
  label = match res:
      Ok(v)  -> f"ok:{v}"
      Err(e) -> f"err:{e}"
  ```

  [Try in Playground](https://anima.anzupop.com/playground.html#example=doc-match)
  All constructors of an `Option`, `Result`, or user `type` ADT must be covered unless a wildcard `_` arm is present.

---

## 6. Functions & SPARK contracts

Both compilers reject type parameters on function declarations. Use concrete parameter and return types such as `list[int]` or `Result[int, str]`.

Functions carry optional preconditions (`requires`), postconditions (`ensures`), and termination measures (`decreases` for recursion):

```anima
def lock_funds(mut acc: Account, amt: int[1..10_000]) -> bool:  # move amt into escrow; mut = may modify acc
    requires: acc.balance + acc.escrow <= 1_000_000  # precondition the caller must establish
    ensures: acc.balance + acc.escrow == old(acc.balance) + old(acc.escrow)  # postcondition: old(...) is the value on entry
    if acc.balance >= amt:  # only lock if there is enough balance
        acc.balance = acc.balance - amt  # take the money out of the balance
        acc.escrow = acc.escrow + amt  # put it into escrow
        return True  # report success
    return False  # not enough balance: change nothing
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-contracts)

- **Parameter modes**:
  - Default: immutable value (entities/lists/maps passed by reference without mutating fields unless `mut`).
  - `mut x: T`: caller passes `mut arg`; callee may mutate fields/elements. To prevent aliasing hazards, a variable passed as `mut` cannot be read elsewhere in the same statement.
  - `own h: Handle`: transfers linear ownership of a resource handle into the callee.
- **Special contract expressions**:
  - `result`: return value inside `ensures`.
  - `old(expr)`: value of `expr` at function entry inside `ensures`.
  - `len(xs)`: length of a `list`, `map`, `str`, or `ByteView`.
- **Automatic proof obligations**:
  - Every `int64` arithmetic operation cannot overflow; every `/` and `%` has non-zero divisor; every shift count is in `0..63`.
  - Every `xs[i]` has `0 <= i < len(xs)`; every `m[k]` is proved present (`k in m`); every `ByteView` read/slice is proved in bounds.
  - **Vacuity check**: an unsatisfiable `requires` or contradictory entity `invariant` is rejected.

See [docs/contracts.md](contracts.md) and [docs/language.md](language.md) for full details.

---

## 7. Entities, relations & algebraic types

### Entities & relations (`entity`, `rel`)

Entities are UML classes with fields, typed relations, and statically enforced `invariant`s:

```anima
entity Customer:  # UML entity (class)
    id: int[1..100_000]  # attribute with a refined type

entity Order:  # another entity
    amount: int[1..1_000_000]  # order total, never zero or negative
    rel buyer  -> 1 Customer  # association: exactly one buyer
    rel backup -> 0..1 Customer  # association: optional backup contact
    rel items  -> 1..* LineItem  # association: one or more line items
    invariant: amount > 0  # class invariant checked by SPARK
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-entities)

- **Multiplicities**:
  - `1 T` → field of type `T`
  - `0..1 T` → field of type `Option[T]`
  - `* T`, `0..* T`, `1..* T`, `n T`, `n..m T`, `n..* T` → field of type `list[T]` with length bounds enforced as entity invariants at construction, update, and `json.decode`.
- **Construction**: `Order(amount=100, buyer=c, backup=None, items=[item])` or positional.
- **Functional update**: `updated = order with { amount: 200 }` copies the entity, replaces the named fields, and re-proves all invariants.

### Algebraic data types (`type`)

```anima
type Shape =  # algebraic data type (sum type)
    | Circle(radius: int[1..1000])  # variant with one field
    | Rect(w: int[1..1000], h: int[1..1000])  # variant with two fields
    | Empty  # variant with no payload
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-adt)

Construct with `Circle(radius=10)` or `Circle(10)`, and deconstruct exhaustively with `match`.

---

## 8. Ownership & ports

### Linear handles

System handles (`TcpListener`, `TcpStream`, `UdpSocket`, `File`, `ThreadPool`) are linearly tracked by the ownership checker:

- Every handle has a single owner at any point in time.
- Passing a handle to an `own` parameter or moving it into a worker closure transfers ownership; using it afterward is a compile-time error.
- Close or transfer every handle on every path. `?` is rejected while an owned handle remains open. [Futures](ownership.md#futures) have separate rules for pool tasks and requests.

### External protocol ports (`port`)

A `port` declares model events along with a typestate protocol checked by the LTS kernel. It does not bind foreign functions. Port calls are logged internally in the VM and do not perform external I/O in native code.

```anima
port AuditLog:  # boundary to the outside world (UML port)
    extern def open_log()
    extern def write_entry(amt: int, ok: bool)
    extern def close_log()
    protocol:  # typestate: the legal call order
        state Closed:  # initial state: log not open
            on open_log -> Open  # calling open_log moves to Open
        state Open:  # the log is open
            on write_entry -> Open  # writing is allowed repeatedly
            on close_log -> Closed  # closing returns to Closed
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-port)

See [docs/ownership.md](ownership.md) for handle rules.

---

## 9. Concurrency models (FSP / LTS)

Anima includes a complete FSP/LTSA-style concurrency modeling kernel (`machine`, `monitor`, `property`, `progress`, `system`):

```anima
monitor BridgeController:  # FSP/LTS monitor guarding the bridge
    red:  control int[0..2] = 0  # red cars currently on the bridge
    blue: control int[0..2] = 0  # blue cars currently on the bridge
    state Active:  # the single control state
        invariant: red == 0 or blue == 0  # safety invariant: never both colours at once
        on red_enter when blue == 0 and red < 2 -> Active:  # red may enter only if no blue and room left
            red = red + 1  # count the red car in
        on red_exit when red > 0 -> Active:  # a red car leaves
            red = red - 1  # count it out
        on blue_enter when red == 0 and blue < 2 -> Active:  # blue may enter only if no red and room left
            blue = blue + 1  # count the blue car in
        on blue_exit when blue > 0 -> Active:  # a blue car leaves
            blue = blue - 1  # count it out

property OneWaySafety:  # safety property: the allowed order of bridge events
    state Empty:  # bridge is empty
        on red_enter  -> RedBusy  # a red car may enter
        on blue_enter -> BlueBusy  # or a blue car may enter
    state RedBusy:  # a red car is on the bridge
        on red_exit -> Empty  # only red may leave next
    state BlueBusy:  # a blue car is on the bridge
        on blue_exit -> Empty  # only blue may leave next

progress RedProgress = {red_enter}  # progress: red_enter must keep happening (no starvation)

system SingleLaneBridge:  # compose processes and model-check them
    compose:  # the processes running in parallel
        red:  RedCar  # red car process
        blue: BlueCar  # blue car process
        ctrl: BridgeController  # the controller above
    check:  # what the LTS kernel must prove
        deadlock_free  # no reachable deadlock
        satisfies OneWaySafety  # every trace obeys OneWaySafety
        satisfies RedProgress  # red cars are never starved
        ltl: always (red_enter -> eventually red_exit)  # LTL: every red car that enters eventually exits
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-bridge)

- **Supported checks**: `deadlock_free`, `satisfies <Property>`, `satisfies <Progress>` (Tarjan SCC under fair choice), `ltl: always <act>`, `ltl: always (<a1> -> eventually <a2>)` (with vacuity detection).
- **Composition operators**: shared-action synchronization, bound instances `Phil(left=f0)`, relabeling `B / {a -> b}`, hiding `hide: {tau_act}`, and `priority_low: {act}`.
- **Export**: `anima export --fsp out.fsp <file.anm>` exports standard LTSA `.fsp`.

See [docs/concurrency.md](concurrency.md).

---

## 10. Workflows (Petri / WF-nets)

A `workflow` is an executable activity graph verified as a Workflow Net (Petri net) for boundedness, 1-safety, and van der Aalst soundness (option to complete, proper completion, no dead transitions):

```anima
workflow ProcessPayment(mut acc: Account, amt: int[1..10_000]) -> bool:  # Petri/WF-Net workflow for one payment
    verify: sound, 1_safe  # prove: always completes, at most one token per place
    pool slot: int[0..2] = 2  # resource pool with 2 slots that must be returned

    start -> validate:  # entry step
        ok = lock_funds(mut acc, amt)  # SPARK-verified call that reserves the money

    choice after validate:  # exclusive branch after validate
        when ok     -> settle  # funds locked: settle
        when not ok -> reject  # not enough funds: reject

    fork settle:  # split into branches that run concurrently
        branch vault:  # branch 1: take and release the vault lock
            sync VaultMutex.acquire  # synchronise with the VaultMutex monitor's acquire
            sync VaultMutex.release  # synchronise with its release
        branch audit:  # branch 2: write the audit log
            acquire slot  # take one slot from the pool
            call AuditLog.open_log()  # port calls must follow AuditLog's typestate
            call AuditLog.write_entry(amt, True)  # record the payment
            call AuditLog.close_log()  # close the log
            release slot  # return the slot (a leak is rejected)
    join settled  # wait for both branches

    step finish after settled -> done:  # runs after the join, then reaches done
        return True  # workflow result: success
    step reject -> done:  # the rejection path also ends at done
        return False  # workflow result: failure
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-payment)

Invoke from a function with `run_workflow ProcessPayment(mut acc, 250)`. Export ISO PNML via `anima export --pnml out.pnml <file.anm>`. See [docs/workflows.md](workflows.md).

---

## 11. Bounded relational models (Alloy)

A `model` block performs Alloy/Kodkod-style bounded relational analysis over declared `entity` and `rel` types, compiled directly to CNF and solved by Anima's built-in CDCL SAT solver:

```anima
entity File:  # UML entity: a file
    name: str  # file name

entity Dir:  # UML entity: a directory
    name: str  # directory name
    rel subdirs -> 0..* Dir  # association: zero or more child Dirs
    rel files   -> 0..* File  # association: zero or more Files

model FileSystem:  # Alloy-style bounded relational model
    scope Dir = 4  # up to 4 Dirs per instance
    scope File = 4  # up to 4 Files per instance

    fact AcyclicDirs: acyclic(Dir.subdirs)  # fact: the directory graph has no cycles
    fact SingleParentDir: forall d: Dir => lone(d.~subdirs)  # fact: each Dir has at most one parent (~ = transpose)
    fact UniqueRoot: one r: Dir => forall d: Dir => d in r.*subdirs  # fact: one root reaches every Dir (* = reflexive closure)
    fact EveryFileOwnedOnce: forall f: File => one(f.~files)  # fact: every File belongs to exactly one Dir

    assert NoDirContainsSelf: forall d: Dir => d not in d.^subdirs  # assertion: no Dir is its own descendant (^ = closure)
    assert DisjointSubtrees: forall a, b: Dir => (a != b => no(a.subdirs & b.subdirs))  # assertion: different Dirs never share a child

    run NonTrivialTree: exists r: Dir => exists c: Dir => exists f: File => c in r.^subdirs and f in c.files  # run: the facts allow a nested file (not vacuous)
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-filesystem)

- **Scope**: `scope N` or `scope Entity = N` (`1..8` atoms per entity, default `4`).
- **Built-in relation predicates**: `acyclic(E.r)`, `irreflexive(E.r)`, `reflexive(E.r)`, `symmetric(E.r)`, `antisymmetric(E.r)`, `transitive(E.r)`, `injective(E.r)`, `surjective(E.r)`, `functional(E.r)`, `total(E.r)`.
- **Navigation & closure**: `.r` (join), `.~r` (transpose), `.^r` (transitive closure), `.*r` (reflexive-transitive closure).
- **Quantifiers**: `forall`/`all`, `exists`/`some`, `no`, `one`, `lone` (including multi-variable `forall a, b: E => ...`).
- **Set operations & cardinality**: `|`, `&`, `-`, `==`, `!=`, `in`, `not in`, `subset`, `empty(S)`, `nonempty(S)`, `one(S)`, `lone(S)`, `some(S)`, `no(S)`.
- **Vacuity**: every `model` must admit at least one non-empty instance; contradictory `fact`s fail verification.

See [docs/contracts.md#bounded-relational-models-model](contracts.md#bounded-relational-models-model).

---

## 12. Distributed protocols (BMC)

A `protocol` block performs explicit-state bounded model checking over finite-state roles, typed messages, and network fault models:

```anima
protocol TwoPhaseCommit:  # distributed protocol for the bounded model checker
    role Coordinator(1):  # exactly one coordinator node
        state phase: int[0..2] = 0  # 0 collecting votes, 1 committed, 2 aborted
        state yes_mask: int[0..3] = 0  # bitmask of participants that voted yes
        state sent: bool = False  # whether Prepare has been broadcast
    role Participant(2):  # two participant nodes
        state phase: int[0..3] = 0  # 0 init, 1 voted, 2 committed, 3 aborted

    message Prepare(r: int[0..0])  # message: ask participants to prepare
    message VoteYes(from_id: int[0..1])  # message: a participant votes yes
    message Commit(r: int[0..0])  # message: decision to commit
    message Abort(r: int[0..0])  # message: decision to abort

    network: async, drop, duplicate, reorder, crash  # adversarial network: may drop, duplicate, reorder, crash
    max_inflight: 4  # at most 4 messages in flight
    bound: 8  # explore executions up to 8 steps

    action Coordinator.send_prepare(self):  # coordinator action: start the round
        when not self.sent and self.phase == 0  # enabled only once, before any decision
        self.sent = True  # remember that Prepare was sent
        broadcast Participant: Prepare(r=0)  # send Prepare to every participant

    action Participant.vote_yes(self) on recv Prepare(r):  # participant action: triggered by receiving Prepare
        when self.phase == 0  # only vote once
        self.phase = 1  # mark as voted
        send Coordinator[0]: VoteYes(from_id=self.id)  # reply to coordinator 0 with this node's id

    action Coordinator.on_yes(self) on recv VoteYes(from_id):  # coordinator action: triggered by a yes vote
        when self.phase == 0  # ignore votes after deciding
        self.yes_mask = self.yes_mask | (1 << from_id)  # set this participant's bit
        if self.yes_mask == 3:  # both participants voted yes
            self.phase = 1  # decide commit
            broadcast Participant: Commit(r=0)  # tell every participant

    action Participant.on_commit(self) on recv Commit(r):  # participant action: triggered by Commit
        self.phase = 2  # mark as committed

    invariant Atomicity:  # safety invariant over all reachable states
        forall p1 in Participant, p2 in Participant:  # for every pair of participants
            not (p1.phase == 2 and p2.phase == 3)  # never one committed while another aborted

    reachable CanCommit:  # reachability check: guards against a vacuous model
        exists p in Participant: p.phase == 2  # some participant can actually commit
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-protocol)

- **Fault flags**: `async`, `fifo`, `drop`, `duplicate`, `reorder`, `crash`, `partition`.
- **Bounds**: `max_inflight` (`0..16`), `max_crashes`, `bound` (`1..64`), `max_states` (`100..500000`). Exhausting `max_states` fails verification as `UNKNOWN`.
- **Counterexamples**: shortest trace rendered as both text and Mermaid sequence diagram.

See [docs/protocols.md](protocols.md).

---

## 13. Standard library

| Module | Highlights |
|---|---|
| `std.fp` (prelude) | `map`, `filter`, `fold`, `take`, `drop`, `any`, `all`, `sum`, `count`, `reverse`, `unwrap_or`, `and_then`, `len`, `str`, `abs`, `min`, `max`, `print`, `assert` |
| `std.concurrent` | `ThreadPool`, `Future[T]`, `Mutex[T]` (`with_lock`), `parallel_map` |
| `std.socket` | `TcpListener`, `TcpStream` (`send_text`, `recv_text`, `send_bytes`, `recv_bytes`), `UdpSocket` (`send_to`, `recv_from`) |
| `std.requests` | HTTP/HTTPS client (`get`, `post`, `get_headers`, `post_headers`, `download`, `Session`, `gather`) |
| `std.sort`, `std.set`, `std.deque` | Sorted copies, sets and double-ended queues of strings or integers |
| `std.context`, `std.log` | Cooperative cancellation and JSON lines on stderr |
| `std.decimal`, `std.datetime` | Fixed-point arithmetic, RFC 3339 and selected time zones |
| `std.csv`, `std.toml` | Rectangular tables and a TOML configuration subset |
| `std.regex`, `std.compress` | Bounded UTF-8 matching and raw LZ4 blocks |
| `std.json` | `encode`, `decode` (validates entity invariants & `rel` multiplicities on decode) |
| `std.bytes` | Immutable `ByteView` (`from_str`, `u16_be`, `u32_be`, `concat`, `slice`, `read_u8`, `read_u16_be`, `read_u32_be`, `to_hex`, `to_base64`) |
| `std.crypto` | `sha1`, `sha256`, `hmac_sha256`, `random_bytes` |
| `std.strings`, `std.utf8` | `split`, `join`, `trim`, ASCII case, search, `parse_int`, strict `decode`, scalar `count` |
| `std.fs`, `std.path` | `open`, `read_text`, `write_atomic`, `read_bytes`, `write_bytes_atomic`, `mkdir`, `read_dir`, `join`, `base`, `dir`, `ext` |
| `std.cli` | `args()`, `env_get(name)`, `parse_int(text)` |
| [`std.argparse`](stdlib.md#stdargparse) | `parse`, `parse_args`, `usage`, flags, string and integer options, positional arguments |
| `std.io` | `read_line()`, `prompt(text)`, `write(text)` |
| `std.time` | `now_ms()`, `monotonic_ms()`, `sleep_ms(ms)` |

Run `anima stdlib` or see [docs/stdlib.md](stdlib.md) for every function signature and argument rule.

---

## 14. CLI, LSP & diagnostics

After the frontend succeeds, `anima check --json` reports `summary.<kernel>.status` for `spark`, `lts` (including typestate), `petri`, `rel` and `dist`. `proved` applies to the stated obligations. `bounded_pass` means checks passed only within the model scope or protocol bound, counted separately from proofs. `not_applicable` means no applicable checks. `failed` and `unknown` (including exhausted search budgets) both block `run`, animation and native builds. Trace replay displays a saved witness without running the program.

Diagnostics use one-based lines and UTF-8 byte columns. `counterexample` includes exact decimal `assignment_exact` values alongside numeric assignments, zero-based trace indices and optional `cycle_start`, or a relational `graph` with entity sets and directed edges alongside the text instance. For a reachable Petri completion failure, the trace shows fired transitions and the resulting token counts. Select a location in the Playground to jump to source. For a direct parameter divisor, the editor can suggest adding a nonzero precondition. This **restricts callers**: apply only if zero should be invalid. The Playground rechecks without running, and LSP republishes diagnostics on edits. Callers must still prove the new precondition.

```text
anima init    [dir]
anima pkg     sync [--locked] [--offline] | update | list | add [options] <name>
anima expand  [--cfg features] <file.anm>
anima check   [--cfg features] [--explain] [--json | --json-model] [--save-cex trace.json] [file.anm]
anima run     [--cfg features] [--seed N] [--animate] [--replay trace.json] [file.anm] [-- args...]
anima build   [--cfg features] [-o out_bin] [--emit-c out.c] [file.anm]
anima disasm  <file.anm>
anima uml     [--format mermaid|dot] <file.anm>
anima export  [--fsp out.fsp] [--pnml out.pnml] <file.anm>
anima fmt     [--check] [path...]
anima lint    [--json] [--deny-warnings] [path...]
anima doc     [--format md|json] [-o out_path] [path...]
anima test    [path...]
anima studio  [--addr 127.0.0.1:7788] <file.anm>
anima lsp
anima stdlib
anima version
```

- **Backends**: `anima run` executes on the deterministic bytecode VM; `anima build` compiles via C11 (auto-detecting `gcc`, `clang`, or MSVC `cl.exe` on Windows; override with `ANIMA_CC`). See [docs/backends.md](backends.md).
- **Structured JSON diagnostics**: `anima check --json <file.anm>` outputs `anima.diagnostics/v2` JSON with file/line/column spans, kernel name, and counterexample traces for AI/CI tooling. When migrating from v1, read `summary.rel.bounded_pass` and `summary.dist.bounded_pass` instead of `proved` for these two kernels (missing counts are zero). Typestate is counted under `lts`.
- **LSP & Editor**: `anima lsp` runs a stdio Language Server with live five-kernel diagnostics, hover, go-to-definition, completions, and document symbols. Install the universal `.vsix` from GitHub Releases into VS Code, VS Code Insiders, or Cursor (`code --install-extension anima-lang_*.vsix` or `code-insiders --install-extension anima-lang_*.vsix`).

### Reproducible dependencies

Run `anima pkg sync` and commit `anima.lock`. Sync restores pinned Git commits even if a branch or tag moves, adds new dependencies and checks SHA-256 over Anima sources and manifests (including path dependencies). Normal imports only read local files: missing Git pins, changed revisions and checksum mismatches stop the load. Restore the original files or run `anima pkg update` to deliberately refresh **all** pins and local checksums. Never edit the Git cache as a way to update a dependency.

In CI run `anima pkg sync --locked` before `anima test` to populate the cache without changing the lock. Use `anima pkg sync --offline` for a read-only check of a pre-populated cache; it also requires an exact lock and fails if a checkout is missing or at the wrong commit.

## 15. Macros

[Macro syntax and limits](macros.md) · [Try the five-kernel order table in Playground](https://anima.anzupop.com/playground.html#example=macros-orders)

Use `anima expand [--cfg debug] file.anm` to inspect the selected expansion.
Run `check`, `run` or `build` with the same flags. Expanding is not proof.
