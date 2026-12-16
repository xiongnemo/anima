# Macros

Anima expands token trees before it parses the resulting module. The Go CLI,
Playground and standalone compiler use the same expander written in Anima.
Expansion cannot mark a proof as successful. The selected program still needs
to type-check and pass all applicable verification kernels.

## Syntax or value?

```anima
macro trace($x):
    tmp = $x
    print(stringify!($x), "=", tmp)

macro twice($x:value):
    print($x, $x)

def next() -> int:
    print("once")
    return 7

def main() -> int:
    tmp = 3
    trace!(tmp + 4)
    twice!(next())
    print(tmp)
    return 0
```
[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-macro-trace)

`$x` substitutes syntax. Parenthesize arithmetic arguments in a template
to control precedence. `stringify!` renders normalized syntax, not original
whitespace or comments. `$x:value` binds a statement macro argument once,
so `once` prints just once. Generated local assignments and loop variables
get private names; `tmp` in the caller is still 3. The prefix `__anm_macro_`
is reserved. Free names resolve at the call site. Use `$name:ident` to
require an identifier, or `ident!(prefix_, $name)` to build one explicitly.
Strings are single tokens. A template can interpolate a private variable as
`f"{tmp}"`. Bind any calculation involving it to a local first: compound
slots containing a private name and macro calls inside slots are rejected.

## Rules and tables

```anima
macro choose(first, $x) = ($x)
macro choose(second, $x = 7) = cfg!(debug, 9, $x)

macro constants(*$rows):
    each $rows:
        def ident!(read_, $0)() -> int[0..100]:
            ensures: result == $1
            return $1

constants!{(count, 42), (size, 7)}

def main() -> int:
    print(choose!(first, read_count()), choose!(second), read_size())
    print(file!(), line!())
    return 0
```
[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-macro-table)

Rules match in declaration order. A literal matches one token. A tuple
pattern such as `macro select((left, $a, $b)) = $a` matches one argument
with that shape, e.g. `select!((left, 1, 2))`. Defaults
fill omitted arguments. The final `*$rows` captures remaining arguments;
`each` iterates over them, with `$0`, `$1`, … for tuple components.
Use `=` for inline syntax (including types and match patterns), or `:`
for a whole-line expansion. `file!()` and `line!()` refer to the call site.

In a local project, move the two `choose` rules into a macro-only module.
Use `import macro "./choices.anm" as c` and `c.choose!(second)`. A macro
library contains only macro definitions. Playground accepts single files,
not local macro imports.

Run `anima expand --cfg debug table.anm` to inspect the selected source.
`cfg!(debug, 9, $x)` selects 9 with that flag and `$x` otherwise. The
target OS is enabled automatically. Use the same comma-separated features
with `check`, `run` and `build`; a check does not cover other configurations.

## Blocks, attributes and derives

```anima
macro logged($fn, $message, $body):
    print(stringify!($fn), $message)
    $body

macro show($body):
    print("begin")
    $body
    print("end")

@logged("start")
def amount(n: int[1..9]) -> int:
    ensures: result == n
    return n

def main() -> int:
    show!():
        print(amount(7))
    return 0
```
[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-macro-block)

The final argument receives the indented body. Keep it exactly once on
its own line at the outer level of the template. Function attributes get
the function name first, then attribute arguments and the original body.
The signature and contracts stay outside the wrapper. `@derive(A, B)`
keeps the entity and invokes each macro with its name and ordinary
`(field, type)` pairs. Methods and invariants are not fields.

## Bounded procedures

```anima
macro def default_value(t: Syntax) -> Syntax:
    if t.text == "int":
        return quote!(42)
    return quote!(0)

macro Number() = int[0..42]
macro present($v) = Some($v)

def main() -> int:
    x: Number!() = default_value!(int)
    match Some(x):
        present!(value) -> print(value, default_value!(str))
        None -> print(0)
    return 0
```
[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-macro-procedure)

`macro def` uses a restricted compile-time subset, not general VM code.
The expander validates every instruction, even in untaken branches.
Inline procedures take `Syntax` parameters and must return `quote!(...)`
on every path. A generating procedure takes a final `list[Syntax]`, loops
over that list once and uses `emit:`. Conditions compare `.text`, or a
field pair's `.name` or `.kind`, to a string with `==` or `!=`. There are
no compile-time file, process or network calls. Emitted runtime calls are
ordinary Anima code and are checked as such.

## Contracts and models

[Try the order table in Playground](https://anima.anzupop.com/playground.html#example=macros-orders)

The table generates both a monitor and transition functions. The independent
postcondition `result + phase == 1` checks that a transition changes phase.
Replace `return $2` with `return $1` to break the implementation. Separately,
try dropping `release $lock` or changing `self.credits == 0` to
`self.credits < 2`. The workflow and delivery protocol check different
properties. Generating code and a model together is not a proof that
arbitrary implementations refine the model. Relational and protocol results
only apply within the specified bounds.

## Limits

Macro modules are limited to 4,096 input tokens each and 1,000,000 input
bytes including direct macro imports. Expansion must stabilize within 32
passes. The engine budgets 8,192 token/step charges and 1,000,000 charged
bytes, including intermediate work, and at most 1,024 template instantiations.
Hygiene checks allow 256 slots per format string and 64 nested format strings.
Procedures have at most 32 instructions. Exceeding a limit stops compilation;
no partial expansion is run.
