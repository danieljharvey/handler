# Roadmap: effects to WasmGC

Seven phases from the current CEK interpreter to a WASM component. Every
unhandled effect becomes a component import.

Effects are Koka style. An effect is a named group of operations, the way a
typeclass is a named group of methods. Rows track the group, `perform` names
one operation, and one handler serves the whole group.

The numbers are a real dependency order, not a preference. Each phase needs
the one before it.

```
Expr  ->  Typed  ->  Core  ->  Machine  ->  core.wasm  ->  component.wasm
done      done      done       done         done           done
```

Every phase is done. A source file becomes a component that wasmtime runs,
and the effects it does not handle become the interfaces that component
imports.

## Where the code is today

| Area | State |
| --- | --- |
| Semantics | **Deep** handlers. `splitAtHandler` keeps the `FMark` in `captured`, so a resume reinstalls it. |
| Continuations | **Multi-shot**. `VCont` holds a persistent `[Frame]`. Nothing invalidates it. |
| Host effects | `Blocked` already models them. `stepsPrintWriter` resumes once and returns once. |
| Types | Inferred. Hindley-Milner with scoped-label effect rows. |
| Handlers | A clause list plus an optional return clause. A handler may hold a value: `state(s = 0)`, and `k v s` resumes with the next. |
| Arithmetic | `+ - * /` and `== != < > <= >=`, plus `&& \|\| not`, `if` and a `bool` type. |
| Equality | `==` walks a record and a variant too. Not a function, and not an open one. |
| Names | `Env` is a runtime `Map`. No free-variable analysis exists. |
| Recursion | `let rec f x = e and g y = e2; b`. A group, every binding a function. |
| Blocks | `let f x = e; rest`. Top level bindings. `;` separates statements and nothing else. |
| Separators | `:` says a label holds this. `,` separates a list. `;` separates a statement. `=` binds a name. |
| Core | A-normal form, unique names, a total return clause. Two frames, not five. |
| Machine | Flat blocks, positional environments, per-program frames. No name lookup. |
| WasmGC | Every case runs under wasmtime. `print` goes out over WASI. A scalar is an `i31ref`. |
| Types downstream | Every Core name and node, and every machine local and slot, has the type the checker found. |
| Component | Every case builds a component, and its world is the entry point's effect row. A declared variant crosses as a WIT variant. |
| Strings | A GC array of bytes. `++`, `length`, `take`, `drop`, `to_int` and literals. They cross a component boundary. |
| Records | A written one is closed. Reading a field opens one, so `\r -> r.x` typechecks. |
| Type names | `type Point = { x: Int }` is nominal, built by `Point { x: 1 }`. A name for a scalar or another name is an alias. See "Nominal types". |
| Generics | `type list<a> = ..` and `effect error<e> { .. }`. A row label carries its arguments. |
| Variants | A declared one is closed and nominal. A case nothing declares gets an open row. A case that carries nothing writes its name alone. |
| Patterns | An arm binds a record by its fields, and a literal or a case in one is a test. |
| Signatures | `let f x: int -> int = ..`. Goes in before the body is read, and says nothing about effects. |
| Recursion | A type may mention itself from inside a field or a case. Lists work. |
| Tests | Case files under `test/cases`, each run on all four machines. |
| Printing | `compiler --format` writes the tree back out, comments and all. Every case file is in that layout. |
| Editors | `tree-sitter-handler` is the grammar Neovim reads. `just nvim` installs it. |
| Files | `import "./list.hnd" (list, Cons, size as count);`. A library binds and runs nothing. A type or an effect it defines is renamed after its hash, and a value after its file and its name. |
| Warnings | A `let` binding, a type or an import item that nothing the file runs, tests or exports reaches, however far down. `--check` shows them for a file, a build for every file it reads, and the editor as you type. `--strict` makes them fail. See `Compiler.Warn`. |
| Exports | A library gives only what it writes `export` in front of, and passes on an import only with `export import`. |

## How the work is checked

Almost every test is two files in a directory: a program, and what it must
produce. `test/cases/passing/<name>` holds `input.hnd` and `output.txt`;
`test/cases/failing/<name>` holds `input.hnd` and `error.txt`. Adding a case
needs no Haskell and no recompilation.

`Compiler.Run.run` is the pipeline in one place: parse, typecheck, evaluate.
A case covers all three, so a change anywhere shows up as a diff in a file
somebody can read.

What a source file cannot show stays in Haskell: the shape of the tree, the
spans, and unification.

## Records, and what closed means

`{ x: 1, y: 2 }` builds one, `r.x` reads one, and `{ x: int, y: int }` is
its type. Fields are kept in label order, so `{ y: 2, x: 1 }` is the same
record written differently. They run left to right as written, so their
effects keep the order the source has.

**A written record is closed, and reading a field opens one.** `{ x: 1 }`
names every field it has, so its type does. `r.x` says only that `r` is a
record with an `x`, so it gives `{ x: a | b }` and `\r -> r.x` typechecks.
See `test/cases/passing/record-read-off-an-unknown-record`.

The tail is generalised with everything else, so one function serves two
record types that share only the field it reads:

```
let name r = r.name;
name { name: "a", size: 1 } ++ name { name: "b", other: true }
```

**A record whose shape is known still says exactly what is wrong.** Reading a
field that a closed record does not have is `there is no field z in
{x: int}`, and reading one off an int is `cannot read the field x of int`.
Only a record that is open, or one nothing is known about yet, grows the
field. That is the same split a variant has: a declaration is nominal, and
what has no declaration is a row.

**A record and a variant unify by one rule.**
`Compiler.Typecheck.Unify.unifyRowed` serves both, because both keep unique
labels and differ only in what a label means. A label both sides have unifies
what it holds, a label one side has must be absorbed by the other's open
tail, and two open ones share a fresh tail so later growth reaches both.

**An open record has no surface form**, so it can neither be a program's
answer nor cross a boundary. A closed one still crosses as it did.

**A field is found by looking, not by an offset.** Nothing after the
typechecker knows a record's shape, so a record carries its labels as small
integers beside its values, and `$field` scans them. The label lists are
short, so this is honest rather than clever.

Open records are why that scan now earns its keep rather than merely being
simple. `\r -> r.x` runs on a record of any shape that has an `x`, and an
offset would have to come from the caller. The scan already answers.

**A field is generalised, so the tail is too.** Instantiating a scheme
renames a tail rather than solving it, which is why `applyType` has a case for
a tail bound to a plain variable. Without it every use of a
record-polymorphic function would share one tail and the second use would
fail.

## Variants, and how a closed one knows itself

```
type outcome = < Found: int, Missing >

match search 20 with {
  Found n -> n,
  Missing -> 0 - 1
}
```

A closed variant cannot be worked out from one case: `Ok 1` could belong to
`< Ok: int >` or to `< Ok: int, Err: string >`. So a constructor says which
variant it belongs to by its __name__, the way `perform read` says which
effect it belongs to. Case names are unique across all variants, and the
parser checks that, exactly as it checks operation names.

A match works the same way from the other end. The arms name the variant, so
`\r -> match r with { Ok n -> .., Err e -> .. }` typechecks even though the
subject's type is not known where it is written. That is the one thing closed
__records__ cannot do, because a field name says nothing about which record it
belongs to.

Every case of the variant must have an arm, and no others. That is the same
check a handler's clauses get.

All of that is about a case some declaration names. A case nothing declares
gets an open row instead, and that is a section of its own: see "A variant
nothing declares is open".

A capital letter starts a constructor and a lower one starts a name. That is
what tells `Ok 1` from an application of a function called `Ok`.

**A variant does not cross the boundary.** The canonical ABI carries one as a
discriminant plus a payload wide enough for every case, and joining those is
work nothing here does yet. `crosses` says no, so the compiler refuses rather
than emitting a world it cannot honour.

## Types have names now, and names may mention themselves

```
type list = < Nil, Cons: { head: int, tail: list } >

let rec total xs =
  match xs with { Nil -> 0, Cons c -> c.head + total c.tail };
total (upto 10)
```

A declared type is a __reference__ rather than a shape, so a type that
mentions itself is still a finite tree. What each name stands for travels
with the program as its `TypeTable`.

**The rule for comparing types.** Two names are the same type only when they
are the same name. A name and a shape are compared by looking under the name.

That is what people mean by nominal, and it is also what makes this
terminate: two unrelated names fail at once instead of unfolding for ever,
and a name against a shape uses up one step of a finite tree.

It also means a plain value still fits where a named type is wanted.
`{ x: 1, y: 2 }` is a `point` and `1` is an `inches`, so no construction
syntax was needed. But `inches` and `feet` are different types, which is the
whole reason for naming them.

**Recursion has to be guarded, and it has to end.** Two checks, and the
second is the one that matters.

`type a = a` says nothing, so the mention must sit inside a record field or a
variant case. That is guardedness.

`type stream = { head: int, rest: stream }` passes that and is still no
use: every way of building one needs another one first, and the machine is
strict, so it would never stop. The parser rejects it, and says where the
building could end.

A type is one a terminating program can produce when a record has every
field, a variant has one case, or a scalar. An __arrow always counts__,
because a closure is built without running its body:

```
type stream = { head: int, rest: unit -> stream }

let rec spin u = spin u;
{ head: 1, rest: spin }
```

That is a real value. `spin` never returns, and it is a value all the same.

The check is a least fixed point, so it gets a pair that need each other
right: `type a = < X: b >` with `type b = < Y: a >` is rejected, and adding
one case that stops to either makes both fine.

**A recursive type does not cross the boundary.** WIT forbids one outright:
`type node-body depends on itself`. `crosses` walks the names it has seen and
answers no, so the layout rules never meet a cycle.

**To do: send a recursive structure across the boundary anyway.** A list,
a tree or a `Json` value is the common case, and today none of them can be
an import's argument or a program's answer. Three ways, best first:

- **As an arena.** A recursive type `t` crosses as
  `record t-tree { nodes: list<t-node>, root: u32 }`, where `t-node` is `t`
  with each place that holds a `t` replaced by a `u32` index into `nodes`.
  The compiler writes it with one walk and reads it back with one pass
  from the end, so both are linear. WIT allows every part of it. The host
  sees an arena, not a tree, so its bindings must rebuild the tree or walk
  the indices. A value with shared parts is copied once for each place
  that holds it, unless the walk keeps a table of what it wrote.
- **As a resource.** The value stays in our heap, and the host gets a
  handle with methods to look at one node at a time. Nothing is copied,
  but each node costs a call, and the value must stay alive until the host
  drops the handle.
- **As text.** Send a `string` in a format both sides read, such as JSON.
  This works now, by hand, and costs a print and a parse.

The arena is the one to build first: it keeps the value a value, and only
`crosses`, the WIT writer, and `flatten`/`storeInto`/`loadFrom` change.

## A file holds declarations only

A file is its declarations, one after another, with nothing between them:
imports, types, effects, classes, instances, bindings and tests. A program
is a file that binds `main`, and `main` is what it runs. A file that binds
no `main` is a library.

```
effect console { print: Int -> Unit }

let double x = x * 2

let rec sum n = if n == 0 then 0 else n + sum (n - 1)

let main = (perform print (double 3); sum 10)
```

**A `;` only splits the statements of a block.** A declaration ends where
the next one starts, because each starts with a keyword no expression can
hold. So a `;` after one is an error, `a declaration needs no ;`.

**There is no expression in a file.** A file used to be a block that ended
in the expression it ran, and that last expression needed a `;` before it:
`let x = 1` then `x + 1` reads as `let x = 1 x + 1`. A statement such as
`perform print 1;` at the top of a file is refused too: it goes in a
binding.

**`main` is a binding like any other.** The parser ends the file's block
with `main`, written nowhere, so nothing after the parser knows where the
value came from. A test runs without it. An imported file that binds `main`
is refused, the way one that performs when it is bound is.

**Only `main` performs where it is bound.** Every other binding of a file
is a function or a value that runs nothing, so a binding nothing reads
never runs, and reading the file in order says nothing about what happens
when. `let launch = perform launch_missiles "go"` is refused:
`launch performs missiles where it is bound, and only main may`. Written
`let launch u = ..`, it runs when it is called. The typechecker checks this
on the block that is left once the value units are checked, because a
binding may call a function that performs, and only the types say so. The
test harness binds its runs with keywords, which no file can bind, so it is
not held to it.

## Blocks, and where a binding may go

A block is bindings separated by `;`, then the expression they are for.
There is no `in`.

```
(
  let double x = x * 2;
  let rec sum n = if n == 0 then 0 else n + sum (n - 1);
  perform print (double 3);
  sum 10
)
```

A binding takes parameters, so `let f x y = e` is `let f = \x y -> e`.
An expression before a `;` is a binding too, to a name nothing reads. That
is what makes `perform print (double 3);` a statement.

**A block is in three places only**: inside brackets, a match arm body,
and a handler clause body. Everywhere else takes one expression.

That rule is what makes `let f x = e; rest` read one way. If a bound
expression could be a block, `rest` could belong either to `f` or to the
file, and nothing in the text would say which. So a function body that
binds needs brackets:

```
let rec eval env e = (
  perform step ();
  match e with { Lit n -> n, Var k -> look env k }
);
```

**Everything but a statement is separated by `,`.** A match arm and a handler
clause used to take a `;`, which now separates the statements inside one arm.
A record, a variant and an effect declaration take a `,` as well. So `;` says
"another statement" and nothing else, wherever it appears.

**A label takes a `:`, and `=` binds a name.** `{ x: 1 }` builds a record,
`{ x: int }` is its type, and `{ x: held }` is the pattern that takes one
apart. A record value used to take a `=`, which made one brace read two ways
for no reason: a field says what it holds, and that is what `:` says
everywhere else in the language. `=` is left with one job.

The two never stand in the same place, so nothing is ambiguous to read.
`{ x: 1 }` is only ever an expression and `{ x: int }` only ever a type,
and the position says which.

**The colon sits against the label**, with no space in front of it. It binds
the label to what follows, so a space on both sides made it look like an
operator between two things of equal weight. That is the spacing WIT already
uses, so the world a program becomes reads the way the program does. The
parser skips whitespace, so a file written the old way still reads; only the
layout `--format` gives has changed.

## What an arm may say

An arm binds a pattern, not one name:

```
match e with {
  Lit n -> n,
  Add { left, right } -> value left + value right,
  Nil -> 0
}
```

A field pattern binds the field to its own name, and `{ inner = { width } }`
nests. A case that carries a unit needs no pattern at all.

**A pattern reads a field, so it does not change what typechecks.** A record
still has to be known where its field is read, which is why
`\b -> match b with { { width } -> width }` is rejected. See
`test/cases/failing/match-pattern-needs-a-known-record`.

**A literal in a pattern is a test**, so an arm may fail and several arms may
name one case:

```
match s with {
  Box { width: 0, height } -> 0,
  Box { width, height } -> width * height,
  Dot 0 -> 0 - 1,
  Dot n -> n
}
```

**Whether the arms take every value, and whether every arm can run, is a
real check. Done.** When every case a match names is declared, the parser
checks the arms the way Maranget's "Warnings for pattern matching" does: a
row for each arm, a column for each place in the value, cases, literals,
record fields and names all taken apart together. A match that misses a
value names one, `this match has no arm for Use (Some Mop)`, and an arm the
arms above it already take is refused, `this arm can never run`. So the
arms for a case may come in any order, and the last of them may test:

```
match v with {
  Use (Some w) -> x,
  Use None -> y,
  Look -> a,
  Walk -> b
}
```

What the last arm for a case does not take goes to a loop that calls
itself, which the check says nothing reaches; the printer does not write it.
A case still has one arm by the time anything else looks, because the group
becomes one, so nothing after the parser changed. The parser knows each
case's variant from the file's declarations and, through "Compiler.Load",
from the files it imports. A match on a case nothing declares keeps the old
rule: the last arm for a case tests nothing.

**Every field is bound before the tests run**, so a test reads a name and not
a field. That is what keeps the fields of a pattern in the order they were
written: the bindings are the record of that order, and the printer reads
them back. The arms after a test sit in the same bindings and bind their own
names again.

**A case inside a pattern is a test too. Done.** `Add { left: Lit 0 }` is an
arm, and so is `Neg (Neg inner)`: a case after a case name needs brackets,
and a field's pattern does not. It is a match inside a match, so the parser
desugars an arm that holds one in another way:

```
let $else = \$unit -> <the arms after this one>;
let $left = p.left; let right = p.right;
match $left with { Lit $n -> if $n == 0 then <body> else $else (), _ -> $else () }
```

**The arms after it are a function of a unit**, because every match and
every literal in the pattern can fail, and each one goes on to them. Written
out in each place, they would double with every case in a pattern. A pattern
with no case in it is desugared the way it always was.

**The `_` arm needs a declaration**, the way a written one does, because it
stands for the cases the pattern does not name. So a case nothing declares
is refused in a pattern. A variant with one case leaves the `_` arm nothing
to cover, and that one is dropped and not refused.

**A case is always a test**, even when its variant has only that one case.
A value match's last arm cannot hold one. See
`test/cases/passing/a-pattern-holds-a-case` and the three failing cases
whose names start with `a-pattern-holds`, `a-value-arm-holds` and
`last-arm-for-a-case-holds`.

The printer reads the pattern back from that shape. Only a made-up name is
taken apart, because the parser names every part of a pattern that tests.

**When a match ends in `_`, a case whose arms all test goes on to it. Done.**
`match t with { Door { state: Closed } -> true, _ -> false }` was refused,
because the door's only arm tests and the last arm for a case has to take
every value. Now the `_` body is put in as that case's last arm. It is the
same expression, spans and all, so the printer knows it and does not write
it out. The platformer port found this in its first file. See
`test/cases/passing/a-testing-case-goes-on-to-the-wildcard`.

A match on a value tests literals instead of naming cases:

```
let name n = match n with { 0 -> "none", 1 -> "one", other -> "many" };
```

Every arm before the last is a test, and the last one takes what is left. A
literal does not cover every value, so the last arm has to bind a name. The
one exception is a pair of `true` and `false`, which is every bool.

**A match on a value is an `if` chain over `==` by the time anything else
sees it.** The parser desugars it, the way it already turns `let f x y = e`
into two lambdas, so `Match` in the tree is always a match on a variant and
no other phase changed. That is also why the arms of one match are all of
one kind: the first arm settles which.

## Taking a string apart

`++` builds a string. `length`, `take` and `drop` are the three ways to look
inside one.

```
let rec endOfWord s i =
  if i == length s then i
  else if take (drop s i) 1 == " " then i else endOfWord s (i + 1);
```

**They count characters, not bytes.** A string is a `$Bytes` array, so
counting bytes would be `array.len` and one instruction. It is a scan
instead, because `take` on a byte count can cut a character in half, and
half a character is not a string a component may hand across the boundary.
`$charLength` and `$charOffset` in `Compiler.Wasm.Runtime` are those scans:
a byte whose top two bits are `10` continues a character, and every other
byte starts one. Haskell's `take` and `drop` on a `String` count code points
too, so the four machines agree.

**They clamp rather than fail.** A count past the end of the string is the
whole string, and a count below zero is none of it. So `take "abc" 10` is
`"abc"`, `drop "abc" 10` is `""`, and the character at `i` is
`take (drop s i) 1`, which is `""` past the end.

That is what makes an Option type unnecessary here. A clamped range is a
real string, and `==` tests for `""`. Compare division, which still has no
answer for a zero divisor: there is no string to hand back, so that one is a
decision and this one is not.

**They are keywords, not names.** `perform` is the model: the parser reads
one, so no machine needs a value for it and no program can bind it. Each
takes atoms, so `take s n ++ rest` reads the way an application does. That
is also why `Prim` carries a list of operands rather than two: `length`
takes one, and `take` takes a string and an int, which are not the same
type.

The one thing that is left is parsing a number out of a string. `to_int`
cannot be made total by clamping, so it needs the same answer division
needs, and that decision has not been taken.

## Types take parameters

```
type list<a> = < Nil, Cons: { head: a, tail: list<a> } >
type option<a> = < Some: a, None >
type result<a, e> = < Ok: a, Err: e >
```

One declaration serves every element type. Before this, a list of strings was
a second declaration with a second pair of case names, because case names are
unique across all variants.

Nothing is built in. `option` and `result` are ordinary declarations, and a
program that wants a third writes it.

**A parameter is in scope in the body and nowhere else.** So the `a` of
`option` and the `a` of `result` are unrelated, and a parameter hides a
declared type of the same name. `TypeDecl` carries `tdParams`, and `expand`
is what puts an argument in for a parameter.

**One assignment serves every case of a variant.** `Some 1` has to make the
`None` of the same `option<int>` carry a unit and not something else, so
`caseEnv` hands the typechecker the parameters and `freshFor` makes one fresh
variable for each. Reading each case on its own would give the two `a` of
`< Left: a, Right: a >` different variables.

**Two names unify when they are the same name and their arguments agree.**
`list<int>` against `list<string>` fails on the argument, and `list<int>`
against a shape looks under the name with the argument already in. That is
the same nominal rule as before, one step down.

**Guardedness has to put the argument in.** `type box<a> = a` with
`type t = box<t>` is `t = t`, and only the substitution shows it. So the
check walks the expanded body rather than the written one. See
`test/cases/failing/type-recursive-through-a-parameter`.

**Inhabitation does not look at the arguments.** A parameter counts as a type
a value exists for, because every type that can be written in its place is
one: a declared name is checked here, and a shape is inhabited or it is
refused where it is written. So `list<a>` is inhabited through `Nil` and
`type stream<a> = { head: a, rest: stream<a> }` is still refused.

**A name with arguments has no WIT name.** WIT has no user-declared generics,
so `pair<int>` erases to `{ left: int, right: int }` and takes the name its
labels give it, `rec-left-right`. It still crosses: erasing is what an alias
means, and the record it stands for is what the boundary sees.

An operation cannot take a parameter yet. `effect error<e>` needs a row label
to carry a payload, which is the same change open records need.

## An effect takes parameters, and a row label carries them

```
effect error<e> { throw: e -> a }
```

`perform throw "boom"` puts `error<string>` in the row, not a bare `error`.
The row is `<error<string> | r>`, and the world it becomes says
`throw: func(v: string)`.

**Matching is by label, and the arguments are unified where the label is
found.** So `error<string>` against `error<int>` fails on the argument and not
on the label, the same way a record field of one name at two types does. See
`test/cases/failing/effect-argument-must-agree`.

**One assignment ties the performs to the clauses.** A handler makes one
fresh variable for each parameter of its effect, and shares it with the label
it discharges and with every clause. That is what makes `throw why k` in the
clause see the `string` that `perform throw` put in the row.

**A parameter is not what makes an effect polymorphic.** `throw: e -> a` has
two variables and they are not the same kind. `e` is a parameter, so the row
answers it and the world can name it. `a` is the operation's own, fresh at
every use, and that is what still forces `error` to be handled inside the
program when an operation answers with anything.

Two things are refused at the boundary, and both say the host cannot make the
value: a signature with a variable of its own, and an argument nothing
settled. `effect store<a> { ping: unit -> bool }` is the second one, because
nothing in it ever says what `a` is.

**Two throw sites of one type still have to agree.** `perform throw 1` and
`perform throw "x"` make `error<int>` meet `error<string>`, and they
conflict. What collects them is the next section: give each site a case of
its own, and the payload grows instead of clashing.

## A variant nothing declares is open

This is what a program collecting its own error cases needs, and it is what
the last section could not give on its own.

```
effect error<e> { throw: e -> a }

let checked n =
  if n < 0 then
    perform throw (BelowZero n)
  else if n > 9 then
    perform throw (AboveNine "too big")
  else
    n;
```

Nothing declares `BelowZero` or `AboveNine`. Each one is a variant with one
case and an open tail, so the two join in the row, and the arms of the
handler's `match` are what close it:

```
throw why k ->
  match why with {
    BelowZero got -> ..,
    AboveNine said -> ..
  }
```

No declaration names the sum. That is the whole point: the set of errors a
program can raise is worked out from where it raises them.

**A declared case is unchanged.** `Ok 1` still builds the whole closed
variant its declaration names, a `match` on it still says which arm is
missing by name, and `test/cases/failing/variant-missing-arm` still records
that. The two kinds live side by side, and the first arm of a `match` decides
which one it is.

**The tail is an ordinary type variable.** So nothing new is substituted,
generalised or occurs-checked. That is sound because a tail appears in one
position and nowhere else, so no rule can bind it to anything but a variant.
`applyType` merges a solved tail's cases into the ones in front of it, which
is what collapses a chain.

**Unification is the record rule, not the scoped-label rule.** A case both
sides have unifies its payload. A case one side has must be absorbed by the
other's open tail, and a closed variant has no tail to absorb it with. Two
open ones each grow to take what the other has and share one fresh tail, so
later growth reaches both.

**The arms of a match are closed, and that settles two things.** A missing
arm is a type error, because the subject still has the case the arms do not.
An arm for a case nothing ever builds is allowed: it is dead code rather than
a contradiction, and the subject's type simply grows a case. That is the trade
a closed arm row makes, and it is the right way round.

**A typo now fails where the types meet.** `Con` where `Cons` was meant is no
longer rejected where it is written, because nothing can tell it from a case
the program meant to invent. It builds a variant of its own, and that variant
does not agree with the declared one. See
`test/cases/failing/variant-typo-meets-a-declared-type`.

**An open variant has no surface form.** No syntax writes one, so `toSurface`
answers nothing and it can neither be a program's answer nor cross a
boundary.

## What `==` compares

`==` takes two values of any one type it can walk to the bottom: a scalar, a
record of them, or a variant of them. `<` and `>` still take two ints, because
ordering a string is a decision and not an operator.

Which type it is has to be known where the comparison is written, the way a
field read has to know its record. `\x y -> x == y` is rejected. See
`test/cases/failing/type-equality-needs-a-known-type`.

**Three things are refused, and all three for the same reason.** A function
has no answer any machine can give. A type still unknown does not say what to
walk. A record or a variant still __open__ does not say what it holds, so the
walk would not know what it had missed. A record holding a function is
refused too, because the walk reaches it. See
`test/cases/failing/type-equality-on-a-function`.

**A type that mentions itself is fine.** Meeting a name twice stops the
typechecker looking rather than making it refuse, because the value being
walked is finite even though the type is not. Two lists compare. See
`test/cases/passing/equality-walks-a-recursive-type`.

**Nothing after the typechecker knows the type**, so the machines decide by
looking at the value. Each one turns its own value into a `Compared`, and
`applyPrim` is the only place that says what equality means. That is what
keeps the three of them agreeing, the way the differential harness needs.

In WasmGC `$same` is that walk in one function. It tests for a `$Str` and
calls `$bytesEqual`, walks a `$Record` field by field, compares a `$Variant`
by its tag and then its payload, and otherwise unboxes two `$Num`.

**A record's fields are compared by position, not by label.** The typechecker
has already said both sides are one type, and fields are kept in label order
wherever they are built, so the two label arrays are the same. That is one
place the honest scan `$field` does is not needed.

## The printer, and what a tree cannot give back

`compiler --format <file>` prints the parsed program as source again.
`Compiler.Print` is the whole of it. One line when it fits in 80 columns,
and a broken form when it does not: every construct renders flat first and
takes that if it fits, which is `group`.

**A broken form indents from the line it is on, and never from the column it
happens to start at.** That is the `home` column every printing function
carries beside the column it starts at: the second one only answers whether
the flat form fits. Aligning under an opening bracket walks off the right of
the page as soon as anything nests, so brackets that hold something broken
take lines of their own, and the last argument of a call keeps its line and
breaks inside itself.

Every case file is already in that layout, and `PrintSpec` fails while one
is not. `just format` rewrites them. That way the printer is exercised by
every program in the suite, not by examples written for it.

**Three things the tree does not hold.**

Comments are not in it. They are scanned out of the source again and put
back in front of the declaration or statement they sit above, with a blank
line where the source had one. A comment inside an expression moves to the
statement it is in. That is the one place the text does not come back where
it was.

A block writes the comments of its own first statement, so every block keeps
them: the whole program, what brackets hold, a match arm body and a handler
clause body. A comment needs a line of its own, so a block that has one never
takes the flat form; `fits` turns down anything with a newline in it, and
every flat form is chosen by `group`.

Two things follow from a comment finding a statement by its offset. A
bracketed block starts where its first statement does rather than at the
bracket, or a comment after the bracket would go to the second statement. And
a statement that carries a comment is never folded into an arm's pattern,
because folding it would drop what was written in front of it. See
`test/cases/passing/comments-in-every-block`.

A match arm has no offset of its own, so a comment in front of one comes out
in front of the arm body. Giving an arm a span is what that would need.

A comment inside a type's record or variant goes with the field or case
after it, and one at the end of a field's line stays there. The parser
keeps them on the declaration (`tdDocs`), and the type is printed one field
to a line, each comment above the field it is in front of. One between
`type T =` and `{ first` is the first field's. The `--` lines right above a
type, or a field or case, with no blank line between, are its doc, which
the language server shows. Docs are not in a unit's hash, so editing one
rebuilds nothing.

There is one blank line between the things at the top of a file: each
declaration, test, and `let` or `let rec` group.
Imports stay together. A comment above something stays with it, and the
blank line goes above the comment. The statements of a block inside brackets
are left as they are.

The parser desugars, and the printer puts every one of them back. A record
pattern is a run of field reads off the arm's binder, a match on a value is
an `if` chain over `==`, and `let f x y = e` is two lambdas.

**Each is found by its shape, not by the names in it.** So the printer also
tidies: an arm written as `Add p -> let left = p.left; ..` comes out as
`Add { left, .. }`, and an `if` chain over one name comes out as a match. It
only does that when nothing else reads the name, because the short form does
not bind it. That is the one thing the printer changes rather than lays out.

A name the parser invented starts with `$`, which no source can spell. Most
are gone with the sugar they came from. A binder nothing reads prints as no
pattern at all, and anything left takes `p`, `p1`, `p2`, picked so they
collide with nothing in the program.

## The editor grammar

`tree-sitter-handler/grammar.js` follows `src/Parser.hs` rule for rule, so a
change to one belongs in the other. `just grammar` regenerates
`src/parser.c`, which is checked in, and `just nvim` compiles that and copies
the queries to `~/.config/nvim/queries/handler`.

`just grammar-check` parses every case file with it. Every one that passes
reads, and the ones the compiler rejects for their syntax are rejected here
too. That is what says the two agree.

Two rules are looser on purpose, because an editor reads a file while it is
still being written: a type declaration and an effect declaration may come in
any order, and a program may be only declarations with no body yet.

## A case that carries nothing

```
type list<a> = < Nil, Cons: { head: a, tail: list<a> } >

let rec total xs = match xs with { Nil -> 0, Cons c -> c.head + total c.tail };
total (Cons { head: 1, tail: Nil })
```

`Nil` is `Nil: unit`, and `: unit` is what a case with no payload means. An
arm for one already needed no pattern, so this is the same shorthand at the
other two ends: where the case is declared, and where one is built.

**A case a declaration gives a unit takes no argument.** That is the rule
that makes `unify TyInt ty` two arguments to `unify` rather than one `TyInt`
that carries `ty`. Without it the shorthand would silently change what an
application means, and `test/cases/passing/play` caught exactly that.

So the parser reads the declarations before the body and keeps the cases that
carry a unit. A constructor in that set takes no atom. Every other one takes
the atom after it if there is one, which is what a case nothing declares
needs: there is no declaration to say what it holds.

The editor grammar has no declarations to read, so it takes the atom after a
constructor whenever there is one. The two still agree on what parses, which
is what `just grammar-check` asks.

## What a binding may say

```
let double: int -> int = \x -> x * 2;
let rec sum n: int -> int = if n == 0 then 0 else n + sum (n - 1);
```

**The signature is the type of the name being bound.** Naming the parameters
does not change what it says, so `let f x: int -> int = x + 1` and
`let f: int -> int = \x -> x + 1` are the same binding. That is the rule that
makes one form printable as the other, which is what `--format` does.

**It says the shape, and nothing about effects.** A written arrow carries no
row, the same way an operation's signature does not, so a signature says what
a value is rather than what reaching it performs.

**A signature goes in before the body is read.** A lambda it covers takes its
parameter's type from the signature rather than a fresh variable, so the body
is read with the parameters known.

That is what `==` needs. It has to know what it compares where it is written,
and inference reads a body before anything outside it, so a use is too late.
Before this, `test/cases/passing/play` had a `same_var` that did
`a ++ "" == b ++ ""`, forcing both sides to a string for no other reason. A
signature on `find_var` says what the list holds, and the comparison is
`needle_var == var` again. Reading a field off a parameter works the same
way, because the record is known where the field is read. See
`test/cases/passing/a-signature-settles-what-equality-compares`.

The signature is followed only as far as the lambdas go. A name is looked
through first, so `type fn = int -> int` does not hide the arrow it points
at. Anything else is read the ordinary way, and the check below still says
whether the two agree.

**Unifying is not enough on its own.** `let f: a -> a = \x -> x + 1` would
pass with `a` solved to `int`, and the signature would then say more than the
body gives. So every variable the signature wrote has to still be an unsolved
variable afterwards, and a different one from the others, and one the scope
around it has not already fixed. See
`test/cases/failing/signature-says-more-than-the-body` and
`test/cases/failing/signature-ties-two-variables`.

That check reads what is solved where the binding is. A binding whose value
is not generalised can still have a variable settled by a later use, and
nothing says so there.

## Recursion that goes both ways

```
let rec even n = if n == 0 then true else odd (n - 1)
and odd n = if n == 0 then false else even (n - 1);
```

`and` joins a group. Every name of the group is in scope in every body, and
every binding of it takes a parameter, so each one is a function and nothing
has to tie a knot through a mutable environment.

**Recursion is monomorphic inside the group and general outside it.** One
arrow is made for each binding before any body is read, and each binding is
generalised only once every body has been read.

**No closure holds another.** Every block of a group takes the same captured
values, so a member reaches another by naming its code and handing it the
environment it already has. A member reaches itself through `OSelf`, which is
the same closure without building one. So a group of functions that call each
other has no cycle in it, and the machine needs no back-patch and no mutable
cell.

That is what `OCode` is in `Compiler.Machine.Types`: a closure over that
block, holding this block's environment. The block names have to be taken
before any body is built, because each body names the others.

## The rest of the operators

```
17 / 5 == 3
3 <= 3 && 4 >= 4 && not (5 <= 4)
1 != 2 || 1 == 2
```

**Dividing by zero is zero.** That is the decision `/` was waiting on, and
the language had already made it elsewhere: `take` and `drop` clamp rather
than fail, so a count past the end is the whole string. Answering an edge
keeps every operation total, which is what lets all four machines give the
same answer with no runtime error for any of them to report. WasmGC's
`i32.div_s` traps on a zero divisor, so `$divide` tests it first.

`/` truncates toward zero, which is what `i32.div_s` does, so the
interpreters use `quot` and not `div`.

**`&&` and `\|\|` are not operators.** Each one has to stop at the first
operand when that settles the answer, and an operand of this language may
perform. So the parser turns `a && b` into `if a then b else false` and
`a \|\| b` into `if a then true else b`, and nothing after the parser knows
there was an operator. See
`test/cases/passing/an-operand-that-does-not-run`, where four operands are
written and two run.

The printer reads them back, the way it reads a match out of an `if` chain
over `==`. A program that writes either `if` by hand prints as the operator,
because the two say the same thing.

`not` is a keyword and one atom, the way `length` is, so no machine needs a
value for it and no program can bind it.

## What is still missing

Nothing that was on this list is left. Generics, effect parameters, open
variants, open records, equality and the operators are all done.

What follows is what writing
`test/cases/passing/interpreter-for-a-small-language` turned up, worst first:

| Gap | What it costs today |
| --- | --- |
| No `to_int` | Done. `to_int s` is `Some` of the number `s` spells, or `None`. See below. |
| A pattern holds no case | Done. See "What an arm may say". |
| No `i64` | Done: `Int64`. See "An `Int64` is a 64-bit integer". |

### `to_int`

`to_int "42"` is `Some 42`, and `to_int "4x"` is `None`. It answers an
`option<int>`, the way `get` does, because zero would read the same as
`"0"`. It is a function and not a keyword, so a program that binds the name
itself still works.

**What a number is.** An optional `-`, then one or more of the digits 0 to
9, and nothing else: no `+`, no space, and no other digits. Zeros in front
are allowed, and `-0` is 0. A number outside 32 bits is `None`, because an
int is 32 bits on the WasmGC machine and every machine has to agree.
`Compiler.Types.readInt` is the rule, and `$toInt` in the runtime is the
same rule in Wasm. See `test/cases/passing/to-int-reads-a-number`.

**An operator that answers an option is run with the array operators.**
`applyPrim` answers a literal, so `to_int` goes through what was
`applyArray`, which can build a variant. That path took a string too, so its
names changed: `isValuePrim`, `applyValuePrim` and `ValueAnswer`.

## Tests written beside the code

Done. A test sits in the program, next to what it tests, and the compiler
runs it.

```
let rec count n = ..;

test "count adds one per step" =
  (
    let total =
      handle count 10 with state(s = 0) { return x -> x, get u k -> k s s, put v k -> k () v };
    perform equal { title: "ten steps", got: total, want: 10 }
  );

handle .. -- the program, as now
```

**`test "title" = body;` is written the way a binding is.** A block goes in
brackets everywhere else in the language, so it does in a test too. The
roadmap first had braces, which would have been the one place a brace held
a block. `test` is a keyword, so `interpreter-for-a-small-language` calls
its field `condition` now.

**A test may perform `test` and nothing else.** Its program is checked by
`typecheckOpen`, which says what the program performs and asks nothing
about a host. Anything but `test` in that row is an error that names the
effect: `the test "reads" performs console, and nothing in it handles that`.
So a test that needs `console` or `state` handles it itself, and the handler
it writes is the mock. See `test/cases/passing/tests-handle-what-they-perform`.

**The effect is the compiler's.** `testEffect` is in `Compiler.Types`, and
`resolve` adds it to every program after what the file declares, so no
declared operation's number moves:

```
effect test {
  check: { ok: bool, title: string } -> unit,
  equal: { got: a, title: string, want: a } -> unit
}
```

A declaration that takes one of its names is an error where it is written:
`check is part of the effect test, which every program has`. The loader
never renames it, so every file means the same effect by it.

**A test goes in the block a file is, and nowhere else.** Anywhere else it
would see values that only exist while the program runs, and the parser
says so. A library file may hold tests, because a test runs nothing when the
file is read.

**A test is not in the tree.** `Program` has `pTests` beside `pBody`, and
the typed program has none, so tests are gone before Core by construction
and nothing after the parser steps round one. The printer puts each back
where it was written the way it puts back a comment. A comment inside a test
stays inside it: comments are attached to statements in their own region, a
test's or the file's, so a test is never attached to its own first line.

**A test runs only the bindings it reaches.** `Compiler.Test` walks the
file's block: each binding, where it starts, the names it binds and reads,
and whether it and everything before it runs nothing. A name in the test
reaches the last binding of it above the test, and that binding's names
reach further. If one of them runs something, the test is refused:
`the test "seed" uses seed, and binding seed runs something, so a test
cannot have it`. What the file imports is above every test, because its
bindings come first and their spans are another file's.

**Every build checks the tests, and `--test` runs them.** `frontEnd`,
`--watch` and both builds refuse a test that does not typecheck, so a broken
test is found by the next build. The build cache's key holds each test's
hash for that reason. Running them is `compiler --test <file>`, and `--watch`
runs them after the program on every change.

**The reference machine runs them, and `Compiler.Test` is their host.** It
steps the machine itself, so it can count: a test that takes a hundred
million steps is `did not finish`, which a tight loop reaches in about two
seconds. It was ten million, and the platformer port outgrew it: a step of
that game is about three thousand steps of the machine, so a test could play
about three thousand steps of the game. Profiling the Haskell machines found
no laziness to blame, but a cost in every step that a small-step machine in
Haskell has by design, so the budget went up instead. A `check` or an `equal` is kept with the span of its `perform`, which
`Blocked` now carries, and the machine resumes with `()`, so one failed check
does not stop the ones after it.

```
fail: some fail / wrong   input:8:5
fail: some fail / a record   input:9:5
  got:  {a: 2, b: "x"}
  want: {a: 3, b: "x"}
pass: some fail / a string
did not finish: never ends, after 100000000 steps
nothing checked: checks nothing
```

`--test` exits with a failure when any check fails or any test does not
finish.

**A folder is every file in it.** `compiler --test <folder>` tests every
`.hnd` file under it, each on its own, a library as much as a program: a
file is linked for its tests whether or not it ends in an expression. A file
with no tests says nothing, and one that does not compile says why and fails
the folder. A place is written with the file's path, because there is more
than one file. `compiler --watch <folder>` does it again whenever any of
those files changes, and the kept results mean only the tests whose code
changed run. A passing case with tests records this in `tests.txt`, beside
`output.txt`, and `just accept` writes it like any other file.

**A test that passed is not run again until what it runs changes.** See
"A test's result, kept by its deep hash".

### `equal`, and what it needs

`equal` is what makes a failure say something. `check` only knows that a
`bool` was `false`.

**The operation is already polymorphic at each use.** `a` is not a parameter
of `test`, so `instantiateOp` makes it fresh at every perform. One test can
compare ints and then strings with no conflict, and the row says only
`test`. Nothing about the declaration needs new machinery.

**`a` must be comparable where the perform is written. Done.** That is the rule
`==` has, for the same reasons: a function has no answer, and an unknown or
open type does not say what to walk. The perform rule calls `comparable` on
`a` after it unifies the argument, and refuses with the error `==` gives.
That is one special case for one operation the compiler declares. There is
no syntax for "a variable that `==` accepts", and one operation does not need
one.

**The harness compares, not the program.** It turns `got` and `want` into a
`Compared`, the way `applyPrim` does, so `equal` means what `==` means.

**The harness prints both values with `renderValue`.** The reference
machine's values still say what they are: a literal knows if it is an int,
a bool or a string, and a record and a case carry their labels. So no type
has to reach the run, and no `show` has to exist in the language. Only the
reference machine runs a test, so the WasmGC values, where an int and a bool
are one `i31ref`, never have to be printed.

**A clause cannot choose an operation's own variable. Done.** A clause used
to get the same fresh variables a perform gets, so it could decide what `a`
was. This typechecked and then stopped at run time with
`cannot use "x" as an int`:

```
effect fail { fail: unit -> a }

handle perform fail () ++ "x" with fail { fail u k -> k 5 }
```

A clause for `equal` written in the program could have done the same with
`r.got + 1`. The harness is Haskell and cannot, but a user's own `test`
handler is a thing the language allows.

Now each of the operation's own variables is a `TypeRigid` in the clause: a
type that unifies only with itself. `k 5` is `cannot match a with int`, and
a clause for `fail` can only not resume. After the clause, a rigid variable
in the answer, the residual row, what the handler holds, the effect's
parameters or the scope is refused. See
`test/cases/failing/clause-chooses-an-operation-type` and
`test/cases/failing/operation-type-leaves-its-clause`.

`r.got == r.want` in a clause for `equal` is refused too, because `a` is
not comparable. Only the harness compares.

`throw why k` keeps working when `e` is a parameter of the effect, because
the row answers it. `effect-takes-a-parameter` had declared `error` with no
`<e>`, so its clause had chosen `string` for every perform. It says `<e>`
now, which is what its comment always said.

### The order to build it

1. Rigid variables in a clause. Done.
2. The `test` statement in the parser, the printer and the tree-sitter
   grammar, and the closed row in the typechecker. Done.
3. Free variables of an `Expr`, and the rule that what a test uses performs
   nothing. Done: `Compiler.Unit.freeVars` and `runsNothing`.
4. The harness on the reference machine, a step budget, `--test`, and
   `tests.txt`. Done.
5. `equal`: `comparable` at its perform, and `renderValue` in the report.
   Done. `renderValue` moved into "Compiler" so the harness can use it.

## Property tests

Done. A property is a test that takes arguments, and the compiler makes
them up. See `Compiler.Property` for the values and `Compiler.Test` for the
runs, and the cases `properties-make-up-their-arguments`,
`a-property-lists-every-case-of-a-small-type` and
`a-property-says-what-it-cannot-make-up`.

```
property "add commutes" a b = perform equal { title: "same", got: a + b, want: b + a };
```

The harness runs it with a different `a` and `b` each time: a hundred
new cases each run, or every case there is when there are few enough. When a check fails, it makes the arguments smaller until the check
would pass, and reports the smallest that still fails:

```
fail: add commutes / same   input:1:31
  with a = 0, b = 1
  got:  1
  want: 0
```

**A property is written the way a binding is.** `property "title" a b =
body;` names its parameters the way `let f a b = body` does, so nothing new
is needed to write them. The form first asked for, `\(a: int, b: int) ->`,
would be the language's only lambda that takes several parameters, and its
only place a parameter's type is written beside it. A signature does the
same job and exists already:

```
property "reverse twice" xs: list<int> -> unit =
  perform equal { title: "same list", got: reverse (reverse xs), want: xs };
```

**Everything else is a test's rule.** It goes in the block a file is. It
performs `test` and nothing else. It runs only the bindings it reaches, and
each of those runs nothing when it is bound. `prepareTests` already does all
of that, and a property is a test whose body is a function.

**A parameter's type decides what is made up for it.** The typechecker
knows each parameter's type once the property is checked, and the harness
builds values of it as the reference machine's values:

| Type | What is made up |
| --- | --- |
| `int` | small numbers first, then larger ones, within 32 bits, and `0`, `1`, `-1` always |
| `bool`, `unit` | each value |
| `string` | short strings first, ASCII and then not |
| a record | each field, made up on its own |
| a variant | a case, then its payload. A case that refers back to the type is chosen less often as the value grows, so a list ends |

**A parameter whose type is not known is refused.** `property "id" x =
perform equal { .., got: x, want: x }` gives `x` any type, and there is
nothing to make up for any type. That is the rule `equal` has, for the same
reason, and a signature is how a property says which type it means. A
function, an open record and an open variant are refused too: nothing can
compare a made-up function, and an open type does not say what it holds.

**The cases come from the types.** Each type has a count of its values:
`bool` has 2, `unit` 1, a variant the sum of its cases, and a record the
product of its fields. `int`, `string`, an array, and a type that refers
back to itself have too many to list. When every parameter has a count and
their product is at most 1000, the harness lists every case one time, from
the smallest, and makes up nothing. Two `bool` parameters are 4 cases, and
the property is then a proof and not a sample. The first failure is the
smallest, so nothing is shrunk.

When some parameters can be listed and some cannot, the harness goes round
the listed ones in order and makes up the others. So each value of a `bool`
comes up as often as the other. When the listed ones alone have more than
1000 cases, all of them are made up.

`--cases n` asks for more: n new cases each run, and a list of up to n cases
when n is more than 1000.

**The cases are one sequence, and each run goes further along it.** The
cases come from a seed, and the seed is the hash of the property's title, so
case 0, case 1 and on are the same every time. Each case that passes is kept
by its arguments, under the property's deep hash. A run walks the sequence,
skips every case that is kept, and stops after a hundred new ones. So in
watch mode a property checks a hundred more cases on every change, and the
longer it is left the more it has checked. A case that is the same as one
already run in the run is skipped too, which small sizes often make: `0`,
`""` and `Nil` come up again and again.

That means two machines can disagree: one that has run a property many
times has checked more than a new one. That is wanted. A failure is a real
failure wherever it is found, and the arguments are reported, so it can be
written as a test.

An edit to the property, or to anything it reaches, changes its deep hash,
and the sequence starts again from case 0. A property that lists every case
has nothing new to run once they all pass, so its result is kept whole, the
way a test's is.

**A failure is run first next time.** A case that fails is not kept as a
pass. Its place in the sequence is kept instead, and the next run starts
there, shrinks it again to the same smallest arguments, and goes on only
once it passes.

**The size goes round.** Case n is made at size n mod 100, from 0 to 99, and
the seed goes on. So each hundred cases has new values, and small cases keep
coming. A size that only grew would make long strings and lists, which are
slow to run and slow to shrink.

**A pure run starts at case 0.** A harness with no cache, such as the
suite's own examples, runs the first hundred cases of the sequence, so its
answer is the same every time.

**Smaller arguments, by type.** An int moves towards zero, a string and a
list get shorter, a record shrinks one field at a time, and a variant moves
to a case that does not refer back to its type. Each smaller candidate runs
the property again, and the first that still fails is taken, until none
does. What is reported is a failure the harness actually saw.

**What a property runs is its function, applied.** The body is a lambda for
each parameter, so the harness evaluates the property to a closure and
applies it to each made-up value in turn. Each case has its own step budget.

**The function is a binding in the tree.** The parser makes `property "t" a
b: s = body` into `let property: s = \a b -> body; property`. The first
form kept the signature beside the tree, and the loader, which renames an
imported type in every signature it finds, did not find it: `list<int>` in a
property did not match the `list` that `reverse` takes. In the tree, every
pass that reads a signature reads this one. No program can write the name,
because `property` is a keyword.

**An int shrinks by halves of the distance.** Zero first, then `n - n/2`,
`n - n/4` and on to `n - 1`, as QuickCheck does. Halving `n` and then taking
one away found a failure at a billion one step at a time, and stopped at
the limit of a thousand smaller runs nowhere near it. Now
`a < 1000000000` reports `a = 1000000000`.

### Open questions

- **Arguments a program chooses.** Some properties need a value with a
  shape, such as a sorted list. QuickCheck has `Gen`. Here it could be an
  effect the harness handles, `perform choose_int { low: 0, high: 10 }`,
  which would make a generator an ordinary function that performs it. Not
  for the first version.
- **What an `int` is.** The reference machine adds two ints as Haskell does,
  and Wasm adds them in 32 bits. A property about overflow would pass on one
  and fail on the other. The cases stay within 32 bits, and that difference
  belongs to the differential harness, not to properties.

### The order to build it

Every step is done.

1. `property "title" a b = body;` in the parser, the printer and the
   tree-sitter grammar, as a test with parameters.
2. The parameter types from the typechecker, and the refusal of one that is
   not known or cannot be made up.
3. Counting and listing a type's values, making them up from a seed, and
   running a property's cases.
4. Shrinking, and reporting the arguments of the smallest failure.
5. Keeping each passed case, a run that goes on along the sequence, a failure
   run first, and a whole result for a property that lists every case.
6. `--cases n`.

## Benches

Done. A bench is a function of its size, written beside the code the way a
property is, and `compiler --bench <file>` times it on Wasm. See
`Compiler.Bench`, `cbits/wasm_bench.c`, the case `benches-beside-the-code`
and `test/BenchSpec.hs`.

```
let rec count acc n = if n == 0 then acc else count (acc + 1) (n - 1);

bench "count" n = perform equal { title: "counts", got: count 0 n, want: n };
```

```
bench: count
  n = 4194304   10.7 ms   ×4.0
  n = 16777216  42.8 ms   ×4.0
  n = 67108864  171 ms    ×4.0    was 173 ms, 1% faster
```

**A bench is a property with one parameter.** `bench "title" n = body;`
names its size the way `property` names its arguments, and may say its type
with a signature. The parser makes it `let bench = \n -> body; bench`, so
everything that reads a property's signature reads this one. Its size is an
`Int`, or a type that agrees with one, and anything else is refused where it
is written. See `test/cases/failing/a-bench-size-is-an-int`.

**Everything else is a test's rule.** It goes in the block a file is,
performs `test` and nothing else, and runs only bindings that run nothing.
Every build checks it, the way it checks a test. `--test` and the program
leave it alone: it is in `pTests` with the kind `Bench`, and
`prepareTests` gives back only the tests.

**Wasm times it, and nothing else does.** The reference machine counts
steps, which say nothing about the code we generate. Each bench is a module
of its own: the file's bindings it can see, and a loop that asks the host
for a size, runs the bench at it, and asks again. The module runs in the
wasmtime the compiler links, as the tests do, but with no fuel, because
counting fuel slows the code it times. A thread moves the engine's epoch on
every millisecond, and a run that takes more than ten seconds traps.

**The host chooses the sizes.** 1, then four times the last, five runs of
each, until the best run of a size takes 100 ms, or the size reaches 2^28.
The best of five is kept, because noise only ever adds. The report shows the
last three sizes, and how many times longer each took than the one before:
about ×4 is linear, and about ×16 is quadratic. The time of a run is from
the host's answer to the next ask, so one call out and back is in it.

**A check is what keeps the work.** The simplifier drops a binding that
nothing reads when building it can do nothing, and a call it inlines can
become operators that it drops. So a bench whose answer no check reads can
time nothing. `bench/run.mjs` checks every answer for the same reason. A
bench with no check says so, and one whose largest size takes less than the
target says the work may not grow with its size.

**A check that fails stops the bench.** The reference machine runs that size
again, so the report says where the check is and what it compared, with the
size the way a property's arguments are. When the reference machine passes
it, the report says so: an `Int` on Wasm is 32 bits, so `n * (n + 1)` fails
at `n = 65536` on Wasm only. `--bench` exits with a failure for a check that
fails, a run that traps or takes too long, and a bench that cannot be built.

**The last result is kept, by the file and the title.** Each size's best
time goes into the build cache when a bench runs to its end. The next run
says how much faster or slower the largest size is. The compiler is not in
the key, because a change to the compiler is one of the things a bench
measures. The deep hash is not in it either, because a change to the code is
the other.

### Open questions

- **A folder.** `--bench` takes one file. `--test` takes a folder, and
  `--bench` could do the same.
- **A size the bench chooses.** Sizes four times apart suit linear work.
  `fib n` at `n = 64` does not finish, so an exponential bench has to turn
  its size into its argument itself.
- **A literal past 32 bits.** Fixed: such a literal is an `Int64`, so
  `0 - 1000000000000` is one, and one past 64 bits is a parse error.

## A language server

Diagnostics are done: `compiler --lsp` reports every syntax error and every
unit's type error in a file as it is edited, and `compiler --check file`
prints the same. See `Compiler.Diagnose`, `app/Server.hs`, and
`DiagnoseSpec`. Go to definition works on an import: on its path it opens
that file, and on a name in its list it goes to where that file declares
the name (`Diagnose.definitionAt`). Hover shows the type under the cursor
(`Diagnose.hoverAt`). On a type's name, wherever it is written and whatever
file declares it, it shows the type's doc and its declaration as the
formatter prints it, every field with its type, its default and its
comments. On a case, the case's doc, what building it takes and its type's
declaration. On a field's name in a record, a spread or a field read, the
field as declared, with its doc. Where any other name is bound, and test
results, are still to do. An editor shows every error in a file as it is typed, the type
of a name under the cursor, and where a name is bound. One syntax error
must not hide every other diagnostic in the file.

**What there is today.**

| Part | State |
| --- | --- |
| Errors | One for each build. The parser stops at the first syntax error, and `resolve` and the typechecker stop at their first error: each answers an `Either`. So a missing `;` hides every type error, and one type error hides the rest. |
| The tree-sitter grammar | Recovers from errors, and parses all 247 passing case files and examples with no error. Neovim uses it to highlight. |
| Checking by unit | The typechecker checks a file a unit at a time, and keeps each unit's result by its hash in a `TypeCache`. After an edit, only the unit that changed, and the units that read it, are checked again. |
| Types on the tree | Every node of the typed tree has its type and its span, so a hover is a lookup by place. |
| Tests | `--watch` runs a file's tests again on each save. A failed check has its span. |

**Recovery at the statement.** A file is a block of statements, with types,
effects, tests and properties between them. On a syntax error, the parser
records the error, skips to the next statement that starts a line (`let`,
`type`, `effect`, `test`, `property`), and goes on. Megaparsec has
`withRecovery` and `registerParseError` for this. A statement it skipped is
a hole. When `let name` was read, the name is still bound, with a type that
agrees with anything and reports nothing, so the statements that use it
still check.

**Every unit's type error.** A unit that fails gives its name the same kind
of type, and the units after it are checked as usual. So a file reports one
type error for each unit that has one, not one for the file.

**Megaparsec, or tree-sitter as the front end.** Tree-sitter parses
incrementally and already recovers, and the editor already has it. But its
grammar takes more than the compiler does: a test or a type in any block,
for example. The compiler would need a binding to its C library, a
conversion from its tree to `Program Span` for every form, and its own
messages for every error the grammar lets through. So two grammars would
decide what a program is, where today one decides and `just grammar-check`
checks that the other agrees. The plan is to keep Megaparsec as the parser
that decides, add recovery to it, and leave tree-sitter to do what the
editor does with it now. This is worth asking again if parsing is the slow
part of an edit, so it is measured first.

**The server.** `--lsp` in the same executable, over standard input and
output, with Haskell's `lsp` package. If the compiler moves to Rust first
(see the next section), it is built there instead, with the Rust binding
to tree-sitter, and the question of which parser decides is asked again.

**Tests in the editor.** A file's tests run in the background after each
save, and a failed check is a diagnostic at its span. A property can take
tens of seconds, so its result comes when it is ready, and never holds back
the diagnostics of the code.

**What it measured.** With the library compiled, `-O1`: parsing the
platformer's `game.hnd`, about 2,900 lines, takes 60 ms. Linking it, with
every file it imports parsed, resolved and checked, takes 225 ms. Checking
its 209 units, nothing cached, takes 47 ms. So parsing is not the slow part
of an edit, and Megaparsec stays the parser that decides. The libraries are
most of the time, and the server keeps their units in its type cache.

**How recovery is built.** It needed no change to the parser. The file is
linked, and when that fails on a syntax error in it, the error is kept, the
statement it is in is replaced with spaces, and the file is linked again.
Spaces keep every offset after it where it was. An error at the very start
of a statement is the one before it missing its `;`, so that one is
skipped. A skipped binding's name is not in scope after it, so "not in
scope" for that name is left out. A unit that does not check gives its
names a quantified variable, so its uses say nothing, and the units after
it are checked: see `typecheckEveryUnit`. Each test is prepared on its own,
so one that does not check does not hide another.

**What is left out.** The boundary check of the entry point's effects,
which the build does, is not in `typecheckEveryUnit`. A file that imports a
file with an error reports it at the top. Only the file the editor has open
is read from the editor; what it imports is read from disk.

### The order to build it

1. Measure how long parsing, resolving and checking the platformer's
   `game.hnd` take, each on its own. Done.
2. Recovery in the parser at each statement, and every syntax error
   reported. A failing case with three syntax errors in it. Done.
3. A hole for each statement skipped and each unit that fails, and every
   unit's type error reported. Done.
4. `--lsp`, with diagnostics on each change. Done.
5. The type under the cursor, and where a name is bound, across imports.
   Go to definition on an import's path and on the names it lists is done;
   a name used in the body is not. Hover is done, with docs on types,
   fields and cases.
6. Test results as diagnostics.

## A compiler in Rust

The port is not started. Two goals: (a) tests run fast, as WasmGC on a
wasmtime the compiler carries inside it, and (b) the compiler is faster in
general. Goal (a) is done without the port.

**What it costs today.**

| What | Time |
| --- | --- |
| One step of the platformer on the reference machine, in Haskell | about 1.4 ms |
| The same step as WasmGC, in Node | about 0.17 ms |
| The property that plays the platformer, a hundred cases | 31 s |
| The property that plays the egg | 13 s |
| The whole suite | 101 s |
| A component of the platformer, from nothing | 1.8 s |
| A component of the egg, from nothing | 0.5 s |

The compiler is about 19,700 lines of Haskell, with its executable and its
tests, and the Wasm back end is 3,600 of them. The suite runs wasmtime as a
separate process.

**Goal (a) is done, in Haskell.** `--test` builds every test of a file
that is not kept into one core module, and runs it inside the compiler with
the `libwasmtime` it links. See `runTestsCachedWith` in `Compiler.Test`,
`Compiler.Wasm.Embedded`, and `cbits/wasm_tests.c`.

| File, cache off | Reference machine | Wasm |
| --- | --- | --- |
| `examples/platformer/game.hnd` | 37.2 s | 6.3 s |
| `examples/egg/game.hnd` | 10.4 s | 1.9 s |
| `examples/platformer/physics.hnd` | 1.15 s | 1.26 s |

For the platformer, the Wasm run splits into 2.7 s to build the module in
Haskell, 0.1 s to read its 6.9 MB of text, 0.8 s for wasmtime to compile
it, and 1.9 s to run 46 tests and a hundred cases of the property. The
typecheck is 0.16 s of the build, so most of the build is lowering and
emitting, the same back end a component's build spends 1.8 s in. So what
is left is the back end, which is goal (b).

- **The module is the file.** Its bindings, up to the first that performs
  where it is bound, with each test run where it is written, so it sees the
  bindings above it and no others. A property is bound once and applied to
  the arguments of each case, written as literals.
- **`check` and `equal` become `report`.** `equal` takes two values of any
  type, so the test effect cannot be an import. The harness performs an
  effect of its own: `start` begins a test or a case and gives the store a
  fresh budget of fuel, and `report` takes one string, `1` or `0` and then
  the title. `equal` is a `report` of whether the two are `==`. A record
  would cross as its fields in an order the world decides; a string is
  always a pointer and a length.
- **A pass on Wasm is a pass.** Every machine already has to agree with the
  reference machine, and the suite checks that. Anything else, a failed
  check, a trap, a test out of fuel, or a module that does not build, runs
  again on the reference machine, which writes the report it always has and
  shrinks a property's failure. So a failure costs what it did before, and
  a pass costs a Wasm run.
- **It says what it did.** `--test` writes how many tests ran on Wasm, and
  why Wasm stopped if it did, to standard error. `HANDLER_WASM_TESTS=off`
  runs everything on the reference machine. `WasmTestsSpec` runs every case
  that records its tests through this path, and requires the same report
  byte for byte, and every test that passed to have passed on Wasm.
- **A trap ends the module.** The test that trapped, and every test after
  it, go to the reference machine. A test that never ends uses up 4 billion
  units of fuel first, about 1.3 s.
- **A build has 30 seconds.** Building is pure, and a bug in the compiler
  can make it run on, so a build that takes longer leaves every test to the
  reference machine.
- **The suite's examples run on Wasm too.** Each file's tests run once, as
  `--test` runs them, and each test is a case that reads its own result.
  One more case for each file requires that nothing went to the reference
  machine but a failure. The examples group went from 61 s to 27 s, and the
  suite from 78 s to 46 s.

**Two bugs in the simplifier, found by building every file's tests.** No
component had ever been built from these bindings before, since a game
only builds what it reaches.

- **Types that never ended.** Copying a generic function gives the copy the
  types at its call, and `freshen` put them in with `applyType`, which
  applies a substitution again to what it puts in. A type at the call can
  hold a variable with the same number as one of the function's own,
  brought there by an earlier copy, and `a` for `list<a>` then goes on for
  ever. The type is built lazily, so nothing failed until `==` compared
  two, and the build never ended. The egg's `player_types.hnd` did this.
  Now the types are put in once, by `applyOnce`. See the case
  `a-copy-of-a-copy-has-types-that-end`.
- **A binding dropped while a copy still called it.** A function read once
  and copied into its call is dropped. The read count is from the start of
  the round, and a recursive function given that function, copied in the
  same round, calls it too, so the drop left those calls naming nothing,
  and lowering to the machine said `NameNotReachable`. The egg's
  `switch_tiles`, given to `indexed_map`, did this in `logic/action.hnd`.
  Now it is dropped only when nothing after it names it. No small program
  found the bug, so the examples group's check that `action.hnd` runs on
  Wasm is what guards it.

**What the plan said before it was built.** A test runs on the reference
machine because that is what the harness has. The Haskell compiler can build a
file's tests as one module, with an export for each test, and run it under
wasmtime as a process or through wasmtime's C API. A process costs about
10 ms to start, once a file and not once a test. The steps are about eight
times faster, and that is most of what (a) asks for, for much less work
than a port. The eight is from Node, so it is measured again under
wasmtime. So this is built and measured first.

What a test needs on Wasm that the reference machine gives it now:

- **`check` and `equal`** become imports. The host compares the two values
  and renders them when they differ. A failed check does not stop the test,
  because the import returns.
- **A step budget** becomes wasmtime's fuel.
- **A property's arguments** are made by the host and cross the boundary as
  any argument does. The shrinking stays in the host.
- **The reference machine stays the oracle.** Every case already runs on
  every machine and has to agree, so a test that answers differently on
  Wasm is a bug in the back end, found by the suite.

**Goal (b) needs a profile before a decision.** It depends on where a cold
build of the platformer spends its time. If most of it is the typechecker
or the Wasm emitter, a port to Rust is likely to help. If most of it is
hashing, the cache or reading files, a port changes little that a fix in
Haskell would not.

**If the port goes ahead.**

- **The case files are the specification.** The Rust compiler gives the
  same `output.txt`, `tests.txt`, `world.wit` and `error.txt`, byte for
  byte, for every case and every example. Both compilers run the whole
  suite until the Haskell one is retired.
- **The pipeline is ported a stage at a time:** the parser, loading and
  `resolve`, the typechecker, Core, the machine, the Wasm emitter, then the
  component and its WIT. Each stage is checked against the Haskell stage's
  output, so each IR needs a printed form both sides write.
- **The `wasmtime` crate is inside the compiler.** It runs the tests, and
  can run `--run` on Wasm.
- **The reference machine is ported too.** It is 366 lines, and it is the
  oracle every machine is checked against.
- **A cache key names the compiler.** So the two compilers never read
  each other's results, and the hashes do not have to agree.

### The order to build it

1. Profile a cold build of the platformer, and say where the time goes.
2. A file's tests built as one module and run under wasmtime, from the
   Haskell compiler. Done: in the process, through the C API.
3. Decide on the port from those two results.
4. If it goes ahead: the parser first, checked against every case file,
   and then each stage after it in order.

### Open questions

- **After a trap.** The tests after one that trapped could run in a second
  module, which leaves that test out, instead of on the reference machine.
- **Arguments as literals.** A property's cases are in the module, so the
  module changes every run, and neither the build nor wasmtime's compile can
  be kept. Arguments the host passes in would let both be kept.
- **What `--run` runs.** The reference machine prints what a program does
  as it steps. On Wasm, a program's output is its imports, so the same
  output needs the host to write it in the same form.

## Type names are capitalised

Done. A type's name starts with a capital letter: `type Colour = <
Red, Green >`, `List<a>`, `Spray`. A type variable stays lowercase: `a`,
`b`, `k`.

**Why.** In a signature today, a name that starts in lower case is a
declared type when one has that name, and a type variable when none does.
So a type a file forgot to import becomes a variable, and the error is a
variable that cannot be what the body needs. The loader has a rule of its
own to catch that, and names the file to import the type from. With a
capital for a type and lower case for a variable, the spelling says which
it is: a capital name that is not declared is an error where it is
written, and a lowercase one is always a variable. The rule in the loader,
and the guess behind it, go.

It also reads the way the cases already do. A case is capitalised, so in
`Cons: { head: a, tail: List<a> }` every name that is declared somewhere
starts with a capital, and every name that stands for something else does
not.

**What changes.**

- **The parser.** A type name is a name that starts with a capital, in a
  declaration and in a signature. A lowercase name in a type is a variable,
  with no lookup. `typeParser` decides this now by asking what is declared.
- **The built-in types too.** `Int`, `Bool`, `String`, `Unit`, `Array<a>`
  and `Option<a>`, so every type follows the one rule.
- **A type and a case may share a name**, since types and cases are apart:
  `type Box = < Box: Int >`. Nothing a program writes puts the two in one
  place. Hover does: it takes a capitalised word for a case before it asks
  whether it is a type, so it has to ask where the word is first, in a
  type or in an expression.
- **WIT.** A WIT name is kebab case, and lower case. The world writes a
  type's name lowered and with hyphens, so `SpriteSheet` is
  `sprite-sheet`, and jco gives it back to JavaScript as `SpriteSheet`.
  Two names that lower to the same WIT name are an error, as two that
  share a name are now.
- **Every file.** 193 type declarations in `examples/` and `test/cases/`,
  and every signature that names them. The formatter can do the renaming,
  since it prints from the tree: a rename on the tree, then `just format`.
- **The tree-sitter grammar and its highlighting.** A type name gets its
  own node, so an editor colours a type apart from a variable.

**One change, with no transition.** Nothing outside this repository uses
the language, so every file is renamed in the same change as the parser.

**How it was done.** The files were renamed by the tree-sitter grammar,
before the parser changed: every name in a type position that a file
declares or imports as a type became PascalCase, `door_cell` as
`DoorCell`, and every built-in type its capital. An import item that
named a type and a value there became both, `Layout, layout`. A type and
its case can now share a spelling, as the egg's `Clockwise` does, and one
item imports both.

- **The parser.** A capitalised name in a type is `Int`, `Bool`,
  `String`, `Unit`, `Array<a>` or a declared type, and a lowercase one a
  variable, which takes no arguments. A declaration's name must be
  capitalised, and a program may not declare a built-in one. Each says
  what to write instead.
- **The loader** asks about a capitalised name in a signature that
  nothing in scope declares, where it asked about a variable. A long
  lowercase name in a signature says a type's name starts with a capital.
- **WIT** writes `HoldRing` as `hold-ring`, which is what `hold_ring` gave,
  so no world changed.
- **The grammar** has `type_variable` beside `type_name`, and no
  `primitive_type`: the built-in types are names, and the highlights pick
  them out by their spelling.

### The order to build it

1. The built-in types are capitalised too. Decided.
2. The parser and the printer take a capitalised type name, and a
   lowercase name in a type is a variable. Done.
3. Rename every type in `examples/` and `test/cases/`, by the tree, and
   accept what the cases record. Done.
4. WIT names lowered, and the components and their hosts checked. Done.
5. The tree-sitter grammar and its queries. Done.

## A snake game you can play

Playable. A real program, written in the language, that a person plays:
snake, in a terminal. Everything so far has been checked with programs
written to check one thing. A game is a few hundred lines that have to work
together, and it will find what is missing faster than more cases would.

**The rule: what the game needs is built when the game needs it.** Each gap
it finds goes into this roadmap where it belongs, gets fixed there, and the
game goes on. Nothing is added because a game might want it.

**What it is made of.** `examples/snake/`, with the game split the way a
real program would be: a list library, a grid, the rules, and the loop.
Each file has tests beside its code, and `compiler --test examples/snake`
runs them. The host is a small JavaScript file beside them, and
`just snake` builds the component and starts it.

**The host's effects.** What the game asks the outside world for is its
world's imports:

```
effect screen { draw: string -> unit }
effect keys { key: unit -> int }
effect clock { sleep: int -> unit }
effect dice { roll: int -> int }
```

`draw` takes the whole frame as one string. `key` answers the key pressed
since it last asked, as a number, with `0` for none. `roll n` answers a
number from `0` to `n - 1`. The rules never perform these: they are
functions of the state, and only the loop performs. So a test of the rules
needs no handler, and a test of the loop handles all four, the way a test
handles anything it performs.

**The loop is a recursion.** `let rec play state = (..; play next)` draws,
sleeps, reads a key, and calls itself with the next state. The call is a
tail call, so it runs as long as the game does without growing a stack.

### What it found

The game is about 270 lines in four files, with 24 checks beside them. What
writing and playing it found, in the order it found it:

| Gap | What happened |
| --- | --- |
| `==` on two parameters | `glyph g p` compared `p` with the snake's head, and neither type is known there. That is the language's rule, and a signature on `glyph` settled it. Not a gap, but the first thing a new program meets. |
| No `%` | Wanted twice: a digit of the score, and the cell a dice roll names. Done: `%` has the sign of the left side, the way `i32.rem_s` does, and `a % 0` is `a`, so `a == (a / b) * b + a % b` for every `b`. See `test/cases/passing/remainder`. |
| A record field with `_` could not cross | The case for `%` answered a record with `binds_like_times` in it, and the world would not parse: WIT spells a field in kebab case. Done: a field is a WIT name like any other. |
| A program ran out of linear memory | Every string handed to the host was copied into linear memory by an allocator that never gave any back, so a page was gone after about 240 frames. Done: the heap goes back to where it was after each call to an import, since what the call wrote is dead once it returns, and one call that needs more than a page grows the memory. See `a-string-crosses-many-times` and `a-string-bigger-than-a-page-crosses`. |
| No way to change one field of a record | Done, as a spread: `{ ...g, food: f }`. See "A record spread". The four places that rebuilt a six-field record each write the one field they change. |
| No negative literal | Done: `-42` is a number where an expression starts. An argument cannot start with a minus, so a negative argument is `f (-1)`, and `n -1` is still `n` take away one. A pattern may be one. See `test/cases/passing/negative-literals`. |
| No `int` to `string` | Not a gap: `show_int` is six lines of the game, using `take` and `drop`. |
| A variant cannot cross the boundary | As expected: a key is a number. |

### Done when

- the game can be played from start to game over, in a terminal, with
  `just snake`. Done;
- its rules have tests beside them, and `--test examples/snake` passes.
  Done;
- `just test` builds the game, so a change that breaks it is found. Done:
  `test/ExamplesSpec.hs` runs every test the game holds and builds it to a
  component and its world. It now does the same for every example, and
  checks that each file is in the printer's layout;
- every gap it found is in this roadmap, fixed or with a reason it is not.
  Done, all of them.

## A record spread

Done. `{ ...g, food: f }` is the record `g` with `food` in place of its own.
It is JavaScript's spread, with one difference: a field written always
replaces the one the spread brings, wherever it is written. So
`{ food: f, ...g }` means the same as `{ ...g, food: f }`, which is how the
printer writes it, and how JavaScript would read it too.

**It is an update, not an extension.** Every field written has to be one the
base has, so `{ ...origin, z: 1 }` is `there is no field z in {x: int, y:
int}`, and a misspelt field is an error and not a new one. A field written may
change the type of what it replaces. A record spreads one other record at
most.

**The base runs first, then the fields, left to right as written.** That is
the order a record's fields already run in, with the spread first.

**Nothing after the typechecker sees one.** Once inference is over,
`expandSpreads` writes each one out: the base bound to a name, each field
written bound in turn, and then the whole record, the fields written by
name and the rest read off the base. Core, the machines and Wasm are
unchanged. The names it makes start with `$` and the place the spread
starts, so the typecheck cache moves them with a unit the way it moves the
parser's.

**So it has to know every field.** A spread whose record is still open once
inference is over is refused: `a spread copies every field of its record,
and {x: int | a} could have more. A signature says which record it is`. A
function that spreads the record it is given needs a signature, and the
snake game's three such rules have one. Accepting it there would mean
copying a record whose fields are only known when it runs, in every back
end.

A test runs what the typechecker built now, not the tree as written, which
is what found that a test with a spread in it stopped.

## It is the egg

Playable in a terminal, `just egg`, and in a browser, `just egg-web`. A port of
`danieljharvey/it-is-the-purescript-egg`, a puzzle game
written in PureScript, to this language: roll eggs round a board that turns,
merge them, and get them back to the egg cup. It is the second real program,
and five times the size of snake.

**What there is to port.** About 1,600 lines of rules, 600 of browser
rendering, 2,000 of tests, and twenty levels as JSON. The rules use `Maybe`,
`Array`, `Matrix`, `Map` and `Tuple`, and `Eq` and `Show` instances. None of
those exist here: the game brings its own lists, `option`, grid and map, `==`
already compares a record or a variant, and a `Show` is a function.

**Terminal first.** The board is drawn as text, the way snake's is, with the
snake host. Sprites on a canvas come after, and need a host that runs a frame
loop in a browser, which a component that never returns does not fit.

**Every spec comes across.** Each PureScript spec becomes tests beside the
code it checks, so the port is checked by the original's own tests, and the
test feature gets its largest use.

**The levels become source.** A script reads each JSON level once and writes
a `.hnd` file for it. The language does not read JSON, and the game does not
need it to.

**The same rule as snake.** What the game needs is built when it needs it,
and goes into this roadmap.

### The order to build it

1. The game's own library: lists, `option`, a grid and an integer map, with
   tests.
2. Its types and data: tiles, player kinds, coordinates.
3. The rules, a module at a time in the order they depend on each other:
   `Board`, `Movement`, `PlayerTypes`, `Collisions`, `Map`, `Action`,
   `CreatePlayers`, `TakeTurn`, `PathFinder`, each with its spec.
4. The levels, written out from their JSON.
5. A terminal renderer and a loop, and `just egg`.

All five are done. `examples/egg/main.hnd` draws each tile as two
characters, reads the arrow keys, and goes on to the next level when one is
won. Snake's host became `examples/terminal-host.mjs`, which both games use.
The gaps still open are in `examples/egg/GAPS.md`. What the port found and
the compiler now fixes is below, under "What the port fixed".

**The browser.** `examples/egg/browser.hnd` plays the same loop, which is in
`game.hnd` now and takes the drawing, the clock and the keys as three
functions. It sends each frame as tiles and sprites through a `canvas`
effect, and `examples/egg/web` draws them with the original's pictures,
turned the way the original turns them. The game still never returns, so it
runs in a worker that sleeps and reads keys through shared memory, as the
terminal host does. A browser gives a page shared memory only when it is
cross-origin isolated, so `web/serve.mjs` sends the two headers that ask for
it. A game that returned after each frame would not need the worker; that
needs an export that takes the state and gives it back.

**A frame is one call.** The `canvas` effect had a call for each tile and
each sprite, about 165 a frame, and the egg now sends one `frame` with the
tiles and the sprites as two arrays.

| A tick, median | A call per tile | A call per frame | And code from a table |
| --- | --- | --- | --- |
| Node, with jco's glue | 1.34 ms | 0.19 ms | 0.20 ms |
| Node, the game's own work | 0.43 ms | 0.18 ms | 0.18 ms |
| wasmtime, native | 0.64 ms | 0.72 ms | 0.49 ms |

Under Node a tick is seven times faster. Natively a call per frame was a
little slower, and the boundary was not why. wasmtime 47 makes each
`ref.func` a call into its runtime with a hash lookup, and the code made one
for every closure and every return frame. Building the two arrays makes
more closures, so the native host lost there what it saved in calls.

**A block's code comes from a table.** Every block with the shared
signature has its place in one table, `$code`, by its number, and a
closure, a return frame and a handler read it from there. A global for each
block took the `ref.func` calls away too, but only took the tick to 0.66
ms: wasmtime looks at every global each time it collects, and there were
650 of them. The table took it to 0.49 ms. V8 makes a `ref.func` cheap
already, so Node is the same either way.

**Native.** `just egg-native` plays the same component in a window. A Rust
host in `examples/egg/native` runs it with wasmtime and draws it with
macroquad, the way `web/main.js` draws it. The game runs on a thread of its
own, and the host defines the three imports by name, with a Rust type for
the record a frame is. wasmtime checks that type when it links, so the host
needs no WIT from the build. A tick is 0.62 ms,
against 0.42 ms for the game's own work under V8 and 1.29 ms with jco's
glue. V8 runs WasmGC faster than wasmtime does, and wasmtime's calls to the
host cost much less.

### What the port fixed

Each of these was found by the port, and each has a case.

- **An alias of a named type is that type.** `type intbox = box<int>` was a
  different type from `box<int>`, and only in one direction. A name that
  only renames another is now unfolded before two names count as different.
  The port still writes out `grid<tile>` and the like, 108 places, because
  it was written before the fix.
  `test/cases/passing/an-alias-of-a-named-type-is-that-type`.
- **A record built only from values is generalised.** A tile table is a
  record with a function in it, and it kept one effect row for every use,
  so every caller's effects were joined until the play loop made the row
  contain itself: "cannot build an infinite effect row".
  `test/cases/passing/a-record-of-values-is-generalised`.
- **A library binding may call a function that performs nothing.** A call
  counted as running something, so a library could hold no constant built
  by calls and a test could use none. The typechecker now says whether a
  call performs, and a library binding that does is an error that names the
  effect. `test/cases/passing/a-library-constant-built-by-calls`.
- **A match on cases may end with `_`.** It stands for every case the arms
  before it do not name, binds nothing, and needs a declared type. The
  last arm for a case that is named still takes every value of it.
  `test/cases/passing/a-wildcard-arm-covers-the-rest`.
- **The equality message says a signature fixes it.** A lambda passed to a
  generic function is read before the argument that would type it, so
  `nub_by (\a b -> a.k == b.k) xs` is refused. Reading the argument
  first is not done.
- **A case or a type a file forgot to import is an error that says where it
  is.** A case name not in scope became a new open variant, and a type name
  not in scope in a signature a type variable, and the error was a page of
  types or a variable that could not be what the body needs. Now the loader
  names the case or type and the file to import it from, when a file the
  importer reaches defines it. A name nobody declares is still a variant or
  a variable, and a longer variable that the body contradicts says no type
  has its name. `test/cases/failing/import-a-case-it-does-not-import` and
  `import-a-type-it-does-not-import`.
- **A type or an effect may come between bindings.** One after a `let` did
  not parse. When a type comes late the file is read again knowing every
  type's cases, so a case with no payload used above its type takes no
  argument. `test/cases/passing/a-type-after-a-binding`.

## An array, and option built in

```
let row = [Wall, Floor, Floor];
let cells: array<tile> = set row 2 Egg;
match get cells 5 with { Some t -> t, None -> Wall }
```

The egg showed what a list costs. A lookup in its grid walks to the row and
then to the cell, the path finder had to be written again to fit the step
budget, and the tile set is a nest of 320 lines of `Cons`. An array is read
by position, and a literal writes one in a line.

**Immutable for now.** No operation changes an array. `set` and `push` give
back a copy, so a continuation resumed twice sees the same array both times,
the way it sees the same record. An array that changes in place needs a
decision about what a resumed continuation sees, and nothing needs one yet.

**`option` is built in.** `get` answers whether the index is there, and
`option` is the type that says so. A type a program declares cannot be what
a built-in operation answers, so `option<a> = < Some: a, None >` is now every
program's, the way the effect `test` is. It needs no import, and a program
may not declare a type called `option` or a case called `Some` or `None`. It
is still an alias, so a match on one and `==` need nothing new. The egg's
`lib/option.hnd` keeps only `with_default` and `map_option`.

**The operations.**

| Written | Type | At an edge |
| --- | --- | --- |
| `[a, b, c]`, `[]` | `array<a>` | |
| `size xs` | `array<a> -> int` | |
| `get xs i` | `array<a> -> int -> option<a>` | `None` below 0 or past the end |
| `set xs i v` | `array<a> -> int -> a -> array<a>` | the same array below 0 or past the end |
| `push xs v` | `array<a> -> a -> array<a>` | |
| `slice xs from to` | `array<a> -> int -> int -> array<a>` | each end clamped, so `to < from` is `[]` |
| `append xs ys` | `array<a> -> array<a> -> array<a>` | |
| `repeat n v` | `int -> a -> array<a>` | `[]` below 1 |

No operation fails, for the reason dividing by zero does not: every machine
gives the same answer, and none has a runtime error to report. `==`
compares two arrays value by value, when what they hold can be compared.

**They are functions, not keywords.** Ten files declare an operation
called `get`, and 12 bind one of the seven names, so a keyword would break
them. A
name the program does not bind is the built-in function: resolve makes it a
lambda for each operand around the operator, so `get xs` is a value like any
other. A binding of the name hides it, the way it hides any name.
`test/cases/passing/a-built-in-function-a-binding-hides`.

**One definition of what each does.** `Compiler.Types.applyArray` says what
every operation answers, the way `applyPrim` does for the scalar ones. Each
of the three reference machines says how it sees an int and an array in its
own values, and builds its own value from the answer. WasmGC has a native
array, so `$Array` is a GC array of values, a literal is one
`array.new_fixed`, and each operation is a runtime function that copies.
Its slots are mutable only because `array.copy` writes into a new one.

**An array crosses the boundary** as a WIT `list`, both ways. Like a
string, it flattens to a pointer and a length, and its values go one after
another in linear memory, a record in full and a string copied out. A loop
writes it, so the module has a `$lowerList` and a `$liftList` for each type
a list at the boundary holds, named by that type. Each call to an import
takes back the memory the call used, as it does for a string.
`test/cases/passing/an-array-crosses-the-boundary` sends lists of records
with strings, and a list of lists, and answers with a list.

**Not yet.** A higher-order built-in, `map` or a `make n f`, would have to
call a function that may perform, which is a continuation inside an
operator. These are library functions over `get` and `size` for now.

**The egg uses it.** A grid is one array, row after row, behind the same
functions, so a cell is one lookup and not a walk to the row and then to
the cell. The tile set, the player types and the level list are array
literals, not nests of `Cons`. A table keeps its entries in an array. That
needed one change to the language: an array literal of values is a value,
so it is generalised the way a record of values is. Without that, the tile
table's function kept one effect row for every use, and the browser build
failed with "cannot build an infinite effect row".
`test/cases/passing/an-array-of-values-is-generalised`.

`lib/array.hnd` has what the built-ins do not: `from_list`, `to_list`, `map`,
`indexed_map` and `zip_with`. Nothing changes an array, so each builds the
two halves and joins them, and building n values copies about n log n.

The array exposed a search the port had copied from the original. Turning
the board searched every turned cell for each cell, 38,000 comparisons on
a 14 by 14 board, and the browser build turns the board on every frame to
draw it. Each cell now reads the cell that turns onto it, one lookup.

| Measured, with no cache | Lists | Arrays |
| --- | --- | --- |
| A tick, the game's own work | 0.80 ms | 0.42 ms |
| A tick, with jco's glue | 1.71 ms | 1.29 ms |
| `--test examples/egg` | 2.92 s | 3.27 s |

The tick is the browser build with drawing stubbed and no sleep, the median
of 600 ticks with five turns. "The game's own work" leaves out the glue's
`process.env` read on each host call. Most of the gain is the turn: the
grid lookups were not where a tick spent its time.

The tests are about 10% slower. The extra time is spread over every file,
one or two hundredths of a second each, and `lib/array.hnd`'s own tests
add 0.07 s. With the cache off, every file loads its imports again, and
many now import `lib/array.hnd`. The reference machine runs the tests, and
building an array from a list takes it more steps than building a list.
The path finder's found squares were a grid built from a list on every
round, which made its file slower, 0.46 s to 0.60 s. They are a sorted
array searched by halving now, and the file takes 0.36 s.

## Nominal types

Type classes need this first. An instance is found by the type it is for,
so a type has to keep its name. Today it does not.

**A name falls off a type today.** A name is a reference, and a name meets a
shape by looking under the name (`Compiler.Typecheck.Unify`). So the name is
kept only where a signature wrote it:

| Written | Its type today |
| --- | --- |
| `Found 1` | `< Found: Int, Missing >`, the shape. `Outcome` since step 1 |
| `match o with { Found n -> .., Missing -> .. }` | the subject is the shape. `Outcome` since step 1 |
| `{ x: 1, y: 2 }` | `{ x: Int, y: Int }`, the shape |
| `let c: Coord = { x: 1, y: 2 }` | `Coord`, from the signature |

Which of the two a variable ends up holding depends on which one it met
first. An instance looked up by name would then be found or not found by the
order of inference.

**The rule.** A declared record or a declared variant is a nominal type. A
value of it is built by naming it, and its type is the name. A name meets a
closed shape and fails. A name meets an open shape, and the shape becomes
the name, so `\r -> r.x` still takes a `Coord`, and an open variant still
joins a declared one where its tail allows. See step 4 for why it becomes
the name rather than the name's fields.

Everything else stays as it is:

- An alias of a scalar or of another name, `type Inches = Int` or
  `type Board = Grid<Cell>`, keeps today's rule. Two names still differ,
  and `1` still fits an `Inches`. See `type-two-names-do-not-match` and
  `plain-value-fits-a-named-type`.
- A record nothing names, `{ title: "t", got: 1, want: 1 }`, is a shape, as
  now. So is a variant of cases nothing declares.
- `==`, the machines, Core and the Wasm emitter do not change. A name
  unfolds to the same shape it did before.

**A variant already says its name.** Case names are unique, so `Found`
names `Outcome`. `caseEnv` keeps the parameters and the cases of a declared
case, and it needs the name of the type too. Then `Variant` gives
`TypeNamed "Outcome" args`, and `variantOfArms` gives the same for a match.
No source changes.

**A record does not say its name.** A field set does not name a record, the
way a case names a variant: two declarations may share one. So a named
record is written with its name:

```
let c = Coord { x: 1, y: 2 };
{ ...c, x: 3 }
```

A spread keeps the type of its base, so most updates need no change. A
spread that changes the type of a field of a nominal record is refused,
because the answer is no longer that type.

**What it costs to move.** The examples and the cases have 193 type
declarations: 99 variants and 81 records. They have about 886 record
literals and 220 spreads. Many of the literals are the arguments of an
operation, and those stay shapes. The typechecker knows each place where a
closed literal meets a nominal record, so its error says the fix:
`write Coord { .. }`.

### The order to build it

1. `caseEnv` carries the type's name. `Variant` and `variantOfArms` give
   the name. Unification still unfolds, so every case passes as before.
   Check that the hover text, the errors and the WIT names still read
   well, because names now show in more places. Done. `CaseInfo` keeps
   the name, `Some 1` is an `Option<Int>`, and a match on `Some` takes
   one. One recorded error changed, and reads better: in
   `variant-typo-meets-a-declared-type`, the `Nil` inside `Con` is
   `List<a>` now, not the whole shape. The suite took 51.6 s, against
   51.8 s before.
2. `Coord { .. }` in the parser, the printer, the tree-sitter grammar and
   the typechecker. A spread keeps its base's name. Done. The parser, the
   printer and the grammar needed nothing: they already read `Coord { .. }`
   as a constructor with a record after it, the way they read
   `Cons { .. }`. `constructors` in `Compiler.Types` says what a
   declaration builds: a variant's cases, or a record's own name. The
   resolve pass, the imports and the units read it, so a record's
   constructor is renamed by its type's hash, and an import of the type
   brings it, under the name it is imported as. The typechecker turns
   `Coord { .. }` into a `Record` node whose type is `Coord`, so nothing
   after it sees the constructor. `Coord r` is refused: a record type is
   built with its fields written. A spread of a base already known to be
   a named record is that type, and a field written keeps its type. The
   world of `record-spread` says `point` now for `moved`, whose signature
   says `Point -> Point`. A missing field says `cannot match {x: Int, y:
   Int} with {x: Int}`, which step 3 should make say the field.
3. The error for a closed literal that meets a nominal record, with the fix
   in its text. Move the examples and the cases. Record each case whose
   meaning changes.
4. A name meets a closed shape and fails. `plain-value-fits-a-named-type`
   splits: the scalar half still passes, and the record half moves to
   `failing`.

   Steps 3 and 4 are done, as one, because the error that says the fix
   only exists once the rule does. A closed shape that meets a declared
   record or variant is `ShapeIsNotNamed`: `{x: Int, y: Int} is not a
   Point. A Point is built by its name: Point { .. }`. A missing field
   says which field. `a-plain-record-is-not-a-named-one` is the record
   half of `plain-value-fits-a-named-type`.

   **An open shape becomes the name.** The first rule was that a name met
   an open shape by looking under itself, and that was wrong. Unifying
   `{ entries: a | t }` with `Table` solved `t` to the rest of the fields,
   so the open record became a closed shape, and the next time it met
   `Table` it was refused. Nothing in the source could fix that. Now the
   labels in front are unified with the name's fields, and the tail is
   solved to the name itself. `applyType` reads a record or a variant
   whose tail is a name as that name. `applyOnce` in the simplifier does
   the same.

   **What moving the code found.** A throwaway script read each error and
   wrote the name in front of the literal it found there, and the rest
   was by hand. 57 files changed, and no recorded output, test result or
   world of an example changed.

   - A value with no signature is a shape wherever it is used, so its
     definition had to be named: `sky`, `empty_tile`, the level and
     player tables, `nothing` in the platformer.
   - A case that carries a declared record writes both names:
     `Found (Place { .. })`.
   - The egg had two types called `Level`, one for a level as its file
     writes it and one for a level in play. The loader imports the first
     as `LevelText` now. Before, a shape stood for either.
   - `to_indexed` in `lib/grid.hnd` gave a shape the egg had named
     `GenericRenderItem`. The library declares `Indexed<a>` now, and the
     egg's name is an alias of it.
   - A property's made-up argument is written with its constructor when
     the harness builds the module for Wasm, from the plan's shape:
     `writtenAs` in `Compiler.Property`. `renderArgument` still writes a
     record without its name, so a failing case is shown as
     `{ key: 1, value: 2 }` and not `Entry { .. }`. It needs the shape too.
   - A spread whose base is not known yet is still a shape. A base whose
     type is settled later, as in `let rec go i s = .. { ...s, .. }`
     with no signature, could not have its name back. None of the
     examples needed it, but the order of inference decides it.
5. Measure the suite and an egg tick before and after. Step 1 makes types
   smaller, because a name is one node and a shape is many. The suite
   took 51.8 s before step 1 and 47.9 s after step 4, with 49 more cases,
   but the machine was not idle for the second number, so it shows only
   that nothing got much slower. The egg tick is not measured yet.

### Open questions

- A type may share a name with a case: `type Clockwise = < Clockwise,
  AntiClockwise >`. `Coord { .. }` reads as the case `Coord` with a record
  payload when a case `Coord` exists. Refuse a record type that has the
  name of a case, or let the case win? Answered: refused, as Haskell
  refuses two data constructors with one name. A variant may still have
  its own name as a case, because a variant has no constructor of its own.
  Two imports that bring one name are `NamedTwice` already. Aliases or
  namespaces for this come later, if at all. See
  `test/cases/failing/a-record-type-has-the-name-of-a-case`.
  `variant-carries-a-record` was the one program it found, and its record
  is a `Place` now.
- `type Pair<a> = { left: a, right: a }` names a shape for WIT today. Is
  that a nominal record now, or does WIT naming need an alias form that
  stays a shape?
- A nominal type with one field, as a newtype for `Inches`, is
  `Inches { value: 1 }`. Is that good enough, or does a scalar want its own
  form later?

## Type classes

```
class Show a { show: a -> String }

instance Show Int { show = show_int }
instance Show Coord {
  show = \c -> "(" ++ show c.x ++ ", " ++ show c.y ++ ")"
}
```

The examples have about 20 functions named `show_*`, and each one exists
because `show` cannot be overloaded. `sort_by` takes its order as a
function, and `==` is a special case in the typechecker with a second
special case for `equal`.

**Effects and classes are close, but an effect does not do this job.** A
handler is found by where it is in the program, and an instance is found by
a type. `effect show<a>` cannot hold two instances at once: a perform finds
the first `show` label in the row, and fails if its argument is not that
type.

### The first slice: overloading at a known type

This is the rule `==` has today. Where a method is used, its type must be
known by the end of the binding group, and the use becomes the instance's
own binding. `\x -> show x` is refused with the error that
`type-equality-needs-a-known-type` gives.

- A class has one parameter of kind `Type`. No superclass, no default
  method.
- An instance is for a nominal type, or for `Int`, `Bool`, `String`,
  `Unit` or `Array`. It has no context, so `Show List<a>` waits.
- An instance for an alias is refused, because it would be an instance for
  what the alias stands for.
- `Scheme` does not change, and nothing after the typechecker sees a class.

**How it is written.** A class lists its methods the way an effect lists
its operations. An instance writes each method the way a binding is
written, its parameters before the `=`.

```
class Show a { show: a -> String }

instance Show Int { show n = show_int n }
instance Show Coord {
  show c = "(" ++ show c.x ++ ", " ++ show c.y ++ ")"
}
```

**An instance is bindings, and a list beside them.** Its methods are one
`let rec` group in the block where the instance is written, each under a
name no source can write: `show@Coord`. So an instance sees the bindings
above it, and the methods of one instance may call each other and
themselves. Everything after the typechecker sees bindings and nothing
else. `pInstances` says which class, which type and which binding is
which method, the way `pTests` keeps the tests beside the block. The
printer reads it to write the instance back, and the typechecker reads it
to find one.

That makes two rules. Every method takes a parameter, because a `let rec`
binds functions only, so a method like `empty: a` waits. And an instance
is written above where it is used, the way a binding is.

**A use of a method.** A name no binding holds that a class declares is a
method. It gets the method's type with a fresh variable for the class's
parameter, and a constraint is kept beside it, with the instances in scope
where it is written. Where the typed tree is made, the type is looked up:
a built-in type or a declared one has its instance, and the use becomes
that instance's binding. A variable is `show needs a known type`.

**The units.** What a unit uses is worked out before the typecheck, so
which instance a use needs is not known then. A use of a method uses every
instance of its class in scope. That is more than it needs, and it is the
only answer that keeps the cache right.

**Its name is a type's name.** A class and a type cannot share a name, so
an import of `Show` means one thing.

### After that

1. Constraints in a scheme. `\x -> show x` is `Show a => a -> String`.
   Before Core, a constraint becomes a dictionary, a closed record of
   functions. Records already exist, so Core, the machine and Wasm do not
   change.
2. An instance with a context, so `List<a>`, `Option<a>` and `Array<a>`
   get one.
3. `==` as the class `Eq`, with what `comparable` walks as the built-in
   instance. The special case for `equal` goes.
4. Superclasses, so `Ord` needs `Eq`. Then `sort` needs no function.

Higher kinds, so `Functor` or `Monad`, are not on this list. A
`TypeNamed` has a name in front and cannot have a variable there.

### What makes it hard

**An open record or an open variant has no instance.** It has no name and
no fixed shape. A function over `< A: Int | r >` that uses `show` would
need a constraint on every case in `r`. That is a constraint on a row and
not on a type. The first slice refuses it, as `comparable` does, and no
later step plans it.

**A method's arrow has a row.** Decide if a method is pure or polymorphic
in its row. If it is polymorphic, an instance that performs leaks its
effect into every caller of `show`. Pure is the first answer, and it is
the easy one to relax.

**An instance comes with an import, unnamed.** `import "./coord.hnd"
(Coord)` does not name an instance. An instance has to live in the file
of its class or of its type, with no orphans. Then importing either brings
it. A unit that uses an instance has the instance's hash in its interface
and in its deep hash, or the typecheck cache and the test cache answer
from a stale instance.

**A constraint on a binding that is not a value.** It is not generalised,
so its constraint stays until later code settles the type. That is where
`typecheckCached` already stops a walk. A constraint nothing settles is an
ambiguity error. Literals are not overloaded, so no defaulting is needed.

**A dictionary costs a field read and a call.** `$field` scans labels.
The simplifier can inline a dictionary it knows. Measure an egg tick
before step 1 above, and after it.

### What a class costs

**A class is worth having only if it costs what the function a program
would write by hand costs.** `test/cases/passing/a-class-costs-what-a-function-does`
holds the proof: each bench there has a twin written by hand, and
`compiler --bench` on that file gives each pair the same time at the same
size. Its test checks that each pair gives the same answer. A dictionary
there is passed by hand, as a record of the methods, which is what a
constraint will be.

Measured before the work below, at 16.7 million steps, with the time for
each step:

| The loop calls `size_of` through | Before | After |
| --- | --- | --- |
| a `let` | 2.6 ns | 2.6 ns |
| a `let rec` | 6.5 ns | 2.6 ns |
| an instance | 6.5 ns | 2.6 ns |
| a dictionary, passed down the recursion | 117 ns | 2.6 ns |
| a dictionary, to a generic function | 202 ns | 2.7 ns |
| a dictionary, to a large function that is not recursive | about 390 ns | as by hand |

Three changes to `Compiler.Core.Simplify` did it:

- **A `let rec` group none of whose bodies calls any of it is plain
  `let`s.** Only a function a `let` binds was ever copied into its calls,
  and an instance's methods are always a group. So every method call was
  a real call, and the record it was given was built on every step.
- **A recursive function given a known record of functions is copied for
  it,** the way one given a known function already was. In the copy a
  field read off the record is the function in that field, so each call
  through it is a known call, and small enough to copy in turn. A
  dictionary goes first among a function's parameters for this reason:
  the copy takes the parameter after it as its first, and the next round
  copies the function again for that one if it is known.
- **A function given a known record of functions is copied into the call
  up to the size a recursive one is copied, 200 nodes,** where any other
  is copied only up to 24 or when it is called once. This one costs code:
  a copy at every call, not one copy for each function and dictionary
  shared by every call. The simplifier has no place to put a definition
  every call can see. If code size grows too much once constraints
  exist, that shared copy is the next thing to build.

**The examples are the same code either way.** The same compiler, given
the examples as they were before classes and as they are with them,
writes byte for byte the same Wasm for snake and for both builds of the
egg, and 0.8% less for the platformer. So `Show` costs exactly what the
`show_*` functions it replaced did.

**The two new rules cost the egg a little on their own.** Against the
build from before classes, the egg is 6.5% more code in the terminal and
7.9% in the browser, from its own `let rec` groups that call nothing in
them and its `Table`, a record with a function in it. Over five runs of
6000 frames the egg took 830 ms against 814 ms, about 2% and near the
noise, and the platformer was unchanged. None of the 22 programs under
`bench/programs` changed at all: each writes the same Wasm text.

**Every tool sees it.** The printer, tree-sitter, the hover in the
language server, the errors, and the Rust compiler all need a constraint
in a type.

### The order to build it

1. Nominal types. See above. Done.
2. `class` and `instance` in the parser, the printer and the tree-sitter
   grammar. An instance is a unit, with its hash. Done: the group its
   methods are is the unit.
3. Overloading at a known type, in one file. Done. The resolve pass
   checks each class and instance and gives each method's binding the
   class's type for it, and the typechecker chooses an instance where the
   typed tree is made, in `resolveMethods`. An instance's method may not
   perform. See `a-class-and-its-instances`, `an-instance-calls-itself`,
   and the ten failing cases that start `a-method`, `an-instance`,
   `a-class` and `two-instances`.
4. Classes and instances across imports. Done, with a simpler rule than
   the one planned: every instance in a file this one imports, and in the
   files below it, is in scope, whatever the import names. An instance's
   methods are bindings, and a file already links every binding below it,
   so the instances were there already. Two files that give one class an
   instance for one type cannot both be imported:
   `two-files-give-one-instance`.

   A class is a unit, `UnitClass`, and defines its name and its methods'
   names, so a use of a method is a use of its class, and a method cannot
   have the name of a binding the file imports. A class and its methods
   are named by its unit's hash, an instance's bindings by their group's,
   and an import of a class brings its methods the way an effect brings
   its operations. The typechecker and the units find a method's
   instances from `pInstances`, by the name of the type each is for, not
   from the names of the bindings, which a hash renames.

   A file is linked with every file it imports now, not only the ones a
   name it imports came from. Before, two imports of one name from two
   files kept the second file and dropped the first.
5. Replace the examples' `show_*` functions, and count what the move
   found. Done. `lib/text.hnd` in the egg declares `Show`, with `Int` and
   `Bool`, and eleven of the egg's types give an instance where they are
   declared, 13 `show_*` functions in all. The platformer's `show_number`
   is the egg's `Show Int`, and snake has its own class in its own
   `text.hnd`, 14 instances in all. The worlds and the frames of all four
   games are the same as before.

   What the move found:

   - A test reached only the bindings its names named, so a test that
     used a method had no instance. A method a test uses reaches every
     instance of it now, the way a unit's uses do.
   - The egg's terminal and browser builds each bound a `show` of their
     own, the function that draws a frame, which an import of the class
     would clash with. It is `display` now.
   - `show_level_url` and the platformer's `show_layer` are not shows: the
     first builds a path and the second a game. They kept their names.
6. Constraints in a scheme, and dictionaries. Measured. Under way:

   **Inferred, in one file. Done.** A binding that uses a method at a
   type it quantifies takes that type's instance as a constraint:
   `let say x = describe x` is `Describe a => a -> String`. When a
   binding is generalised, the uses inside it whose type is one of its
   variables are claimed by it, one dictionary for each class and
   variable, and become constraints of its scheme. A use of a binding
   with constraints keeps a pending use for each, the way a use of a
   method does, and is served by an instance or by a binding around it.
   A recursive group's bindings all take the group's dictionaries.

   The dictionaries go in once the tree is typed, in `elaborate`, so
   nothing after the typechecker sees a class. A binding takes a lambda
   for each dictionary in front of its own parameters, a use of a method
   is its instance's binding or a field of a dictionary taken, a use of a
   binding with constraints is given its dictionaries, and a call inside
   a recursive group gives the group's own. Each instance has a
   dictionary, a record of its methods bound after them, that the
   parser makes and the printer leaves out.

   Every value unit now uses every instance above it, its methods and
   its dictionary: which a use needs is only known once it is typechecked,
   and nothing written says which bindings have a constraint. A unit's
   hash changes with it, which changes the comments in the Wasm and
   nothing else: the examples are the same code.

   A use whose type nothing settles is still refused:
   `a-method-at-a-type-nothing-says`.

   **Measured.** `a-class-costs-what-a-function-does` has a generic
   function and a large one with a constraint beside the twins written
   by hand, and each takes the same time as its twin: 178 ms against 178
   ms, and 271 ms against 266 ms with the machine busy.

   **In a signature. Done.** A signature writes what its binding needs
   after `where`: `let say x: a -> String where Describe a`. A binding
   with a signature takes the dictionaries it writes, in that order, used
   or not, and one its body needs that it does not write is refused:
   `say needs Describe a, so its signature has to say so: where Describe
   a`. A binding without one still has its constraints found. A
   constraint on a variable the type has no use for is refused where it
   is written. It is `TConstrained` at the top of a signature's `Ty`, so
   a binding carries it the way it carries any signature, and the
   printer, the hash, the renaming and the grammar write and read it.

   The hover says a binding's constraints the way a signature writes
   them, `say: a -> String where Describe a`. What the dictionaries add
   to a tree has `Span 0 0`, so a use under the cursor is the type it was
   written at and not the dictionaries it is given.

   **Across files. Done for what the cases cover.** A binding with a
   constraint in a library is given an instance the library never saw:
   `a-constraint-from-another-file`. A dictionary's fields are named by
   the methods as they were written, since an import renames a method by
   its class's hash.

   **What is left.** A recursive group whose bindings need constraints on
   different variables is refused as ambiguous, because a group shares
   one set of dictionaries. An instance whose method needs a constraint
   on the instance's own parameter waits for step 7, a context.
7. Contexts, then `Eq`, then superclasses.

   **Contexts. Done.** An instance says what it needs after `where`, the
   way a signature does: `instance Show List<a> where Show a { .. }`. The
   resolve pass gives each method's binding, and the dictionary, a
   signature with the context as its constraints, so the methods take its
   dictionaries the way any binding with a constraint does, and every use
   gives the dictionary them in the order the context writes.

   What serves a use is a tree now: an instance's binding given what its
   context needs, each served in turn, or a dictionary a binding takes.
   `show` at `List<Int>` is the list's method given the `Int`
   dictionary. Before a binding claims the uses on its own variables, a
   use with one of them inside its type is served by the instance for
   it, so `show` at `List<a>` leaves `Show a`, which the binding claims.

   An instance whose method needs what its context does not say is
   refused with what to write, and a use whose instance needs one that
   is not there says which. A list by an instance with a context takes
   what a function for a list of boxes written by hand does: 130 ms
   against 133 ms at a million.

   **`Eq`. Done, built in.** `==` at a type not known where it is written
   is `Eq` of that type, which a binding around it claims the way it
   claims a method's use, so `let same x y = x == y` is
   `a -> a -> Bool where Eq a`, and a signature has to say it. A use at a
   type with variables inside it, `List<a>`, is `Eq` of each variable, by
   the walk `comparable` does. A use at a type `==` can never walk, a
   function or an open record, is refused where it is known.

   Nothing is passed for `Eq`. The machines compare by looking at the
   values, so a generic `==` is the same primitive as any other, and
   costs what it does: `Eq a` says only which types a binding may be
   used at. So `Eq` has no methods and no instance anyone writes, every
   program has it the way it has `Option`, and declaring it or an
   instance of it is refused. The harness's `equal` is checked the same
   way, so a generic test helper with `where Eq a` works.

   The check that the defunctionalised code is well formed refused `==`
   on two values of a type the machine does not know. That is a generic
   function's `Eq` now, and Wasm's `$same` compares those by looking, so
   it is allowed. See `a-generic-function-compares`.

   **Superclasses. Done.** A class says what is above it after `where`:
   `class Ord a where Eq a { less: a -> a -> Bool }`. A class's
   dictionary holds each superclass's in a field, `$super@Show`, named by
   the class as written. The resolve pass puts that field in each
   instance's dictionary and its signature, with a name the typechecker
   serves the way it serves any use, so an instance needs one of each
   class above it for its type, and a context serves one where it needs
   it. A class comes after the classes above it, and one above itself is
   refused.

   A binding that has a class has every class above it: a use of one of
   them is read from the class's dictionary, a field at a time, so a
   signature that says `Ord a` need not also say `Eq a`. With no
   signature, a class another one claimed has above it is not taken
   twice.

   `Eq` above a class is checked the same way and costs a closure: its
   field holds `==` at the instance's type, which is what checks the type
   is one `==` can walk, and nothing reads it. An empty record said
   nothing about the type, and an instance at a function type passed.

   Two uses in one place are told apart by the name written there as
   well as by the place. An instance's dictionary is one place, the
   instance, holding its methods and the classes above it, and the first
   superclass's use took over the record's first method.

   A generic function that has `size_of` only through a class below
   `Size` takes what one written by hand does: 175 ms against 176 ms.

   **`Ord`, built in. Done.** Every program has
   `type Ordering = < Less, Equal, Greater >` and
   `class Ord a where Eq a { compare: a -> a -> Ordering }`, the way
   Haskell's is built on `compare`, with instances for `Int` and `Bool`. A
   program writes instances for its own types: an order is a choice a
   type makes, where `==` is not. With no default methods, `less`, `max`
   and the rest are functions with `Ord a`, which cost nothing. A string
   has no instance: ordering one is a decision, not an operator.

   The two instances are bindings, so the resolve pass puts them at the
   top of every block, and nothing renames or exports them, the way
   `Option` is every file's own. Every file has the same, so none is
   ever two instances. The two nodes of each that hold the rest of the
   block have its span, so the block's span is the one the program
   wrote; a cache key leaves `Span 0 0` where it is, so a program that
   moves down its file still finds them; and a test sees them above it,
   as it sees what the file imports.

   The egg's `sort_by` takes an `Ordering`, the way Haskell's `sortBy`
   does, and `sort` is `sort_by compare`. A tie keeps the order the two
   came in, which `a <= b` in its test had not. The examples compile to
   the same code as before.

   **A method's own variables and its effects. Done.** This is the start
   of `Functor`, whose `map` has `a` and `b` as well as its class's `f`.

   A method may have type variables of its own, and a dictionary passed
   as a parameter serves them already. Haskell gives a dictionary's field
   a `forall`, and this needs none: each use of a method takes a new copy
   of the class's signature, not the dictionary's type, and WasmGC holds
   every function field as `(ref eq)`. A function too large to copy into
   its calls keeps its dictionary at run time, and uses `open` at `Bool`
   and at `String` with it.

   A method's effects were wrong. A signature gives each arrow a new row,
   so `open 3 (\n -> perform say n)`, through a method, performed nothing
   by its type, and the program's world did not import `say`. Now every
   arrow of a method's signature has one row, new at each use, and the
   instance is checked against the same. That is sound: an instance's
   method performs nothing of its own, so its effects come from the
   functions it is given, and one row says they happen at any
   application. A method with no function argument has a row nothing
   fills, as before. The examples compile to the same code as before.

   **`Functor`. Done.** A type variable can take type arguments: `f<a>`.
   `class Functor f { map: (a -> b) -> f<a> -> f<b> }` is a class over a
   type that still takes one, and `instance Functor List` is for `List`
   with its argument left off.
   - `f<a>` unifies with a name by its last arguments, the way Haskell's
     rule goes, so `f<a>` against `Result<String, Int>` gives
     `f := Result<String>`, and `instance Functor Result<e>` maps over
     what is `Ok`.
   - resolve counts arguments in place of kinds. One type gives a
     variable one number of them, a constraint gives its class's number,
     an instance leaves off the class's number, and a type's or an
     operation's declaration gives a variable none. `list<Int>` with
     `List` declared is still a type written in lower case.
   - `Functor` is the egg's, in `lib/functor.hnd`, with `Option`'s
     instance, and `List`'s is in `lib/list.hnd`. `map_option` is gone.
     The egg and the platformer compile to the same code as before, so
     the classes cost nothing there.
   - In the cost case, a map over a million boxes takes 197 ms by hand,
     197 ms through `Functor` and 200 ms through a constraint.

   **`Foldable`, `Applicative` and `Traversable`, and `Array`. Done.**
   - `Array` with its argument left off is a name, so `Functor Array` is
     an instance, and `f<a>` with `f := Array` is `Array<a>` again.
   - A method may have constraints of its own, on its own variables:
     `traverse: (a -> f<b>) -> t<a> -> f<t<b>> where Applicative f`. The
     instance's method takes their dictionaries after its context's. Its
     dictionary holds it without them, and each use gives them, from an
     instance or from a constraint around the use. The only use of an
     instance's binding is in its dictionary, because no source can
     write a name with `@`, so that use is where they are left off.
   - The egg has `lib/foldable.hnd`, `lib/applicative.hnd` and
     `lib/traversable.hnd`, each with `Option`'s instance. `List` has
     `Foldable` and `Traversable` in `lib/list.hnd`, and `Array` has
     `Functor`, `Foldable` and `Traversable` in `lib/array.hnd`.
     `fold_left` and `fold_right` are `Foldable`'s methods now.
   - An instance with two methods made them one `let rec` group, and the
     simplifier copies a recursive function for a known function only
     when it is alone in its group. The platformer was about 8% slower.
     The simplifier now splits a group into the functions that call each
     other. The bench programs compile to the same code as before, and
     the platformer and the egg are 2% to 3% faster than before Foldable.
   - A library's instance with a class above it from another library
     failed. A library is resolved again where a file imports it, and its
     dictionary got the field for the class above a second time.
   - In the cost case, `fold_left` takes 295 ms through `Foldable` and
     288 ms by hand. `traverse` takes 386 ms through `Traversable` and
     391 ms by hand with the same `map` and `apply`. A `traverse` that
     matches on `Option` directly takes 250 ms: an `Option` of a closure,
     then `apply`, is what costs, and the simplifier does not see through
     it yet.

   **Built in. Done.** `Functor`, `Foldable`, `Applicative` and
   `Traversable` are every program's, the way `Eq` and `Ord` are, with
   instances for `Option` and `Array`. A built-in type's instances are
   built in too. `List` is the egg's, so its instances stay there.
   - They are written as source, in `Parser.preludeSource`, and read
     once. An instance for an array is a loop, which a tree written in
     Haskell says badly. An array is built in halves and joined, the way
     the egg's always was.
   - The prelude's spans are at `preludeOffset`, 2^50 below zero. The
     dictionary pass tells two uses apart by where they are, so each
     node needs a place of its own, and the cache keeps a span relative
     to its unit, so a span below zero can be a file's. Nothing is shown
     there, and the cache moves neither a span nor a made-up name there.
   - A program that writes an instance every program has, such as
     `Functor Option` or `Ord Int`, is refused. Before, its own replaced
     the built-in one, because linking can bring the built-ins in.
   - A program that uses none of them compiles to the same code as
     before: snake and every bench program.
   - Checking the egg took 60% longer once it had these instances. Every
     value unit depends on every instance above it, and its key wrote
     each one's hash as hex, a digit at a time. The key has the hash's
     bytes now. The egg checks in 755 ms, against 795 ms before
     Foldable, and the platformer in 715 ms, against 677 ms.

### Open questions

- `class` and `instance`, or other words? Answered: `class` and
  `instance`, with methods written the way a binding is.
- Does a class name share the namespace of a type, or of an effect?
  Answered: a type's.
- `deriving`? The walk `==` does already knows how to reach every field.

## Work done once, by hash

Not started. The compiler should never do the same work twice: not a
typecheck, not a lowering, not a build, and later not a test. A piece of
work is named by the hash of what it read, and a result found under that
hash is used instead.

`~/Git/actors` does this already, and its notes say what goes wrong. See
`implementation-notes/ivm-and-memoisation.md` there. Its cache "never hit
across queries" at first, because compiling one function twice gave two
hashes: fresh names came out in a random order, and some hashes were of
pointers. The work was making compilation deterministic, not the cache.

### A unit is what gets a hash

**A program is `pTypes`, `pDecls` and one `pBody`**, and a top-level function
is a `let` inside that block. `Compiler.Unit.splitUnits` cuts it into units:

- each group of types that mention each other, which is one type alone
  unless two mention each other,
- each effect declaration,
- each `let` or `let rec` group at the head of the block that runs nothing
  when it is bound,
- and what is left: the entry point.

**Runs nothing** means no call, no `perform` and no `handle` outside a
lambda. The operators are in, because every one is total. A call is out even
when the function performs nothing, because saying so needs the typechecker.
Once a unit's typecheck is cached, a call whose row is empty can come in.

**Only the head of the block.** The first statement that runs something ends
the units, and everything after it is the entry point, bindings and all. A
binding after it could still be a unit, but taking it out would mean
rewriting the block around it.

A unit that is a value performs nothing when it is bound. That is the same
rule a test has for what it uses, and the same rule a library file has for
everything in it. See "Files, and what one may import" below.

**A unit is hashed without its spans.** A blank line above it must not change
it. The hash is of the tree with every span removed, the way
`fold-types/src/strip.rs` does it in `actors`, plus the hash of each unit it
names.

**Spans are kept relative to the start of the unit.** An error still points
at the right place, because the unit's start in the file is added when the
error is shown. A unit that moves down the file is still a hit.

### Numbering must start again in each unit

**The parser's names are numbered per unit. Done.** A pattern's binder gets
a name the source did not write, and the parser makes it from where the
pattern starts: `$123`. That is a position, so a blank line above changed
every hash that held one. `Compiler.Unit` numbers them again from `$0` in
each unit, in the order the tree meets them, before it hashes. The tree the
machines run keeps the parser's names. Only the hashed text is renumbered.

**The typechecker's and Core's counters are still global.** `nextVar`
numbers type and row variables across the whole program, and `fresh` in
`Compiler.Core.Lower` numbers Core names the same way. Nothing hashes what
they make yet, so nothing misses because of them. The step that caches a
unit's typecheck numbers from zero in each unit. A type variable that a
scheme quantifies is already local to it. A Core name only has to be unique
inside the function that holds it, so a unit can start again too.

**A property test guards it.** `test/UnitSpec.hs` takes every case file,
moves the whole program down the file, and checks that no hash changes. It
also adds an unrelated unit at the head of the block, and checks that no
other unit's hash changes, and nor does the entry point's. That is how the
`$123` leak was found: fifty cases failed the first time.

### Two kinds of key

| Work | Its key | Why |
| --- | --- | --- |
| Typecheck, Core, Machine, a Wasm function | The unit, and the **interface** of each unit it names | A caller needs only what a callee looks like from outside. |
| Running a test | The test, and the **deep hash** of each unit it uses | An answer depends on every body it runs. |

**An interface is what a caller is allowed to depend on**: the scheme, the
arity `Compiler.Core.Arity` found, and whether a call can perform. The last
two are there because the passes that make direct calls look across
functions. An edit inside a body that changes none of the three changes no
interface, so no caller is done again. That is what GHC's `.hi` files buy.

**A deep hash is the hash of a unit and of everything it reaches.** It is
the key `actors` calls `deep_hash`, and it is the only sound key for an
answer. A changed body anywhere below a test means the test runs again.

**Every key includes a hash of the compiler.** Otherwise a fix to a pass
would hand back what the broken pass made.

**A unit whose type is settled by later code is not cached on its own.** A
binding that is not a value is not generalised, so a later use can still
decide its type. Only a unit whose scheme is closed gets its own entry. The
rest are typed with the entry point, as now.

### Where results go

A build is kept there now, whole: see "A build kept whole" below. The
typecheck cache is still in memory. See "The typecheck, a unit at a time",
and "A store across processes" for the plan to keep it.

A directory of files, each named by its key. Writing one is atomic: write
it under a temporary name, then rename it. Two compilers then share a
directory safely, and a half-written file is never read.

Nothing is ever wrong in it, only unused. A collection keeps what the last
build and the one before it reached, and drops the rest. `actors` does the
same and calls it generational.

### Files, and what one may import

**A file is a module, and every file is a set of units.** A library file is
declarations and values only. The file a build starts from is the same, and
binds `main`, which is what it runs.

```
-- list.hnd
type list<a> = < Cons: { head: a, tail: list<a> }, Nil >
let rec length xs = ..;
```

```
-- main.hnd
import "./list.hnd" (list, Cons, Nil, length);

length (Cons { head: 1, tail: Nil })
```

**An import says what it brings in.** A path is relative to the importing
file, and the list names what comes into scope. Nothing comes in that the
list does not name, so a reader finds every name in the file they are
reading.

**Names are unique in a scope, not in the world.** Today a case name and an
operation name must be unique across the program, because a constructor and
a `perform` say which declaration they mean by their name alone. Two
libraries written apart will both have an `Ok`. So the rule becomes: unique
among what one file can see, its own names and what it imports. An import
that would clash renames:

```
import "./result.hnd" (result, Ok, Err);
import "./parse.hnd" (Ok as Parsed, parse);
```

**After resolution, a name is a hash.** A case is the pair of its
declaration's hash and its name, and so is an operation. Nothing after the
resolve pass sees a file or a path. So two libraries with an `Ok` each are
two cases, and two files that import one library share one type, because
they name the same hash.

**Two declarations written alike are one declaration.** Their units hash the
same, so they are the same type. That is right for a record alias, which is
structural already. For a variant it means two files that each write
`type colour = < Red, Green >` share it. That is the opposite of what a
nominal type usually means, and it is decided: they are one type. A variant
is still nominal against a variant written differently. Unison also has a
`unique` kind that mixes something more into its hash, so that two alike
are two. Add it when a program needs it.

**An import lists what it brings in, for now.** `import "./list.hnd"` with
`list.Cons` at each use would read well too, but `.` already reads a field,
so it changes more of the parser. It can come later beside the list.

**Files may not import each other in a cycle.** A cycle would need one hash
for the whole cycle, which Unison has and this does not need yet. A
`let rec` group stays inside one file.

**The world names an effect by where it is declared.** Today every effect is
an interface of `handler:program`, by its own name. Two imported files may
each declare an effect `log`, and a world cannot import both under that
name. So an effect's interface name comes from its file: `log` from
`./trace.hnd` is `trace-log`, or an interface of a package named by the
file, whichever WIT reads better. The effect's identity is its hash either
way. The name is for the person reading the world.

**A build is everything the entry point reaches.** The units to lower are
found by following hashes from the entry, so what is never used is never
lowered and never emitted. Linking the Wasm functions of those units is the
one pass over the whole program, and it is cheap.

**`--test` takes any file.** A library file can hold tests. Running them all
in a project runs only the ones whose deep hash is new.

### The order to build it

1. Cut a file into units, and number the parser's names in each unit from
   zero. The property test for stable hashes. Done: `Compiler.Unit`, and
   `compiler --units <file>` prints each unit, its hash and what it names.
2. Hash the units without spans. Done, with SHA-256 from
   `cryptohash-sha256`, which needs nothing but `bytestring`. What is hashed
   is a compact encoding of the tree: a tag byte for each node, a count
   before each list and a length before each name. It began as `show`, whose
   record syntax made hashing cost twice what it does now.
3. Cache the typecheck of a unit by interface. Done, in memory. See "The
   typecheck, a unit at a time" below.
4. `import`: the parser, the printer, the tree-sitter grammar, names unique
   in a scope, `as`, and resolution to hashes. Done. See "Files, as they were
   built" below.
5. Cache Core, the machine and each Wasm function. The world names an
   effect by its file. Measured, and the cache not built: see "What the back
   end costs" below. The emitter writes a `Builder`, a whole build is kept
   on disk, and the world names an effect by its file. Done.
6. Cache a test's results by deep hash, once tests exist. Done: see "A
   test's result, kept by its deep hash".

The suite takes about eight seconds for 772 cases today, so the first gain
is not the build. It is `--watch` and tests, and a cache that cannot be
measured yet is not built yet.

### The typecheck, a unit at a time

**Every program is checked a unit at a time now.** `typecheckCached` walks
the value units in order. Each one is checked alone, in an environment that
holds only the schemes of the units it names, with a substitution of its own.
That is the work the block did when it reached the binding, in the same
order, so a program fails where it used to. `typecheckTyped` is the same
walk with an empty cache, so every case file runs it.

**The first unit whose scheme is not closed ends the walk.** It, the units
after it and the entry point are checked as one block, the old way. A
binding that is not a value is not generalised, so `let xs = Nil` leaves a
variable that later code settles, and that unit cannot stand alone.

**A key is the unit's tree with spans counted from its start, and the
interface of every unit it names.** An interface is each scheme with its
variables numbered in the order the type meets them, and the hashes of the
types and effects the scheme mentions. A type or an effect is its own
interface. An edit to a body that keeps its scheme checks that unit again
and nothing after it.

**What is kept is relative to the unit's start.** Every span and every name
the parser made from a position is moved back by the unit's start before it
is kept, and forward by the new start when it is used. A made-up name can be
before the node that starts its unit, so a relative one can be below zero.

**A check starts its counter past every variable it can read.** A scheme
from another check keeps its own numbers. A fresh variable with the same
number as a quantified one made `applyType` rename it to itself for ever.
`runInferFrom` starts past them instead.

**Renumbering a scheme is a rename, not a substitution.** `applyType`
applies a substitution to what it has just put in, so `2 -> 0` and then
`0 -> 1` sent 2 to 1. Two variables became one, and `let first a b = a`
could no longer be used at two types.

**The cache is in memory, and lives as long as the process.** `--watch` keeps
it from one run to the next and says how many units came from it. A run keeps
only what it used. On disk it needs the typed tree written out and read
back, which nothing does yet, and every key then needs the compiler's hash
too.

**A file that imports kept nothing of its own, until it was fixed.** The
check of a library gave back only the entries it used, and the linker took
that as the whole cache, so the entry file's own units from the run before
were dropped before it was checked. Watch mode on the platformer's
`bits.hnd` checked all 17 of its units after a comment. The linker now
keeps the cache it was given beside the library's entries, and the check of
the file itself, which comes last, still gives back only what the build
used. A comment or an unused type checks nothing now, and a changed
constant checks its one unit. `CacheSpec` guards it.

**Next: the cache on disk.** Each `--test`, and the first run of each
`--watch`, typechecks every unit from nothing, since the cache goes with the
process. The test results are already kept on disk, by deep hash, so a
second `--test` skips running what passed, but not checking it. Keeping
the type cache beside them needs `Checked` written out and read back, with
each key also naming the compiler. The cache's directory, and its pruning
of what is old, are already there.

**What it measured.** A program of 400 functions in a chain, compiled with
`-O1`:

| | Time |
| --- | --- |
| Parse | 24 ms |
| Typecheck, the old way, before this | 3,270 ms |
| Typecheck, a unit at a time, nothing cached | 27 ms |
| The same, every unit from the cache | about 16 ms |

The row that matters most is the second. The old check generalised each
binding against the whole environment through one substitution that grew
with the program, so it was quadratic. A unit at a time is linear before the
cache does anything.

The cache itself saves less than that. What is left on a hit is cutting the
units, hashing each key, and moving the kept tree to where the unit is now.
Parsing now costs more than all of it, and nothing caches a parse.

**The typed tree's variable numbers are no longer unique across units.**
Each unit numbers its own. Nothing after the typechecker unifies, and a
variable means "any type" to `Compiler.Machine.Rep` whatever its number, so
nothing notices.

## One graph of bindings across files

Done: steps 1 to 7 below, and what "Done when" asks for is met. What is
left is under "What is left" at the end. When this was written, a file is a graph of units, and a build is a graph of
files. The two do not meet: a library is handed to the file that imports it
as a whole program, everything below it included. This section is the plan
to make one graph, of every unit in every file a build reads, and to do all
the work of a build on it.

### What was measured

`just incremental` makes a program of layers, one file each. Each function
names two in the layer below, and one in each layer is edited. See
`bench/Incremental.hs`. With 8 layers of 25 functions, 224 units:

| Edit | Units checked | If a key held only interfaces | Watch | Build |
| --- | ---: | ---: | ---: | ---: |
| Nothing cached | 224 | 224 | 121 ms | 433 ms |
| No edit | 0 | 0 | 91 ms | 396 ms |
| A body in layer 0, the bottom | 36 | 1 | 102 ms | 439 ms |
| A body in layer 3 | 15 | 1 | 95 ms | 447 ms |
| A body in layer 7, the top | 1 | 1 | 94 ms | 430 ms |
| A type in layer 0 | 36 | 3 | 104 ms | 435 ms |

"Watch" is `runCached` with the type cache from the run before, the way
`--watch` runs. "Build" is `compiler <file>` with the build cache on disk.

With nothing edited, the time grows with depth, not with size:

| Layers × functions | Units | No edit, watch |
| --- | ---: | ---: |
| 8 × 100 | 824 | 355 ms |
| 32 × 25 | 824 | 1,163 ms |

### What is wrong

**A library carries everything below it.** `visitAs` builds a library's
program from the file and the values of every file it imports, and those
carry theirs. It resolves that program, cuts it into units, hashes them and
walks the type cache over all of them. So a file at depth k does the work
of every file under it, and a build does work that grows with the square of
its depth. The cache makes each unit a hit, but every hit is still found.

**An imported name holds a deep hash.** `ownModule` renames what a library
defines after its unit's hash: `size#6c546825056d22de`. That hash is of the
unit and of every unit it names. A caller's tree holds the name, so an edit
to a body gives every unit above it a new tree, and a new key, in every file
up to the entry. Inside one file, names are plain and a key stops at an
interface, as "Two kinds of key" says it should. Across files it does not.

**A build links each library again for its warnings.** `linkedFor` links
the entry, then links each file it read once more, each from no modules at
all. It is not timed alone. But a build whose result is in the cache takes
about 400 ms, where one link in memory takes about 115 ms and starting the
process takes 30 ms.

**`--watch` says 0 units were checked after an edit to a library.** The
library's check is inside `linkCached`, and its `CacheStats` are dropped.
The check of the whole program, which comes after, finds every unit in the
cache.

### The graph

**A node is a unit, wherever it is written.** A file is parsed once, and its
units are cut once. A unit keeps the file it came from, for its spans and
its messages, and nothing else about the file is in the graph.

**An edge is a name, resolved once.** A name a unit uses is resolved to the
unit that defines it: one in the same file, or one an import brings. An
import is an edge between files only while names are resolved. After that
it is gone.

**A value is named by where it is.** The name a build gives `size` in
`list.hnd` is the file and the name, not a hash. An edit to its body then
changes its unit and nothing that names it. The key of a unit that names it
holds its interface, so a caller is checked again only when the scheme, the
arity or whether a call can perform changes.

**A type, an effect, a case and an operation keep their hash.** "Two
declarations written alike are one declaration" is decided, and it needs a
type to be named by what it is. A type is its own interface, so naming it
by its hash costs nothing: an edit to a type changes every user's interface
anyway.

**The deep hash is still made, beside the name.** A test's result and a
whole build are kept by the deep hash, and they still need it. It is made on
the graph: a unit's hash and the deep hash of each unit it names. Nothing
puts it in a tree.

**A cycle is still an error.** Files may not import each other in a cycle,
so the graph has none across files. A `let rec` group is one unit, as now.

### A build on the graph

1. Parse each file the entry reaches, and cut it into units.
2. Resolve every name to a node. An error names the file and the place, as
   an import error does now.
3. Walk the graph from the entry and from every test. What is not reached
   is not checked, lowered or emitted. This is `prune` without the program
   it prunes.
4. Typecheck the reached nodes in dependency order, each with the schemes of
   the nodes it names. The key is the unit, its names, and the interface of
   each node it names. A library unit that performs when it is bound is an
   error, as now.
5. Check the entry file's head, from the first unit that is not a value, as
   one block, as now. Only the entry can have one.
6. Make one program from the checked nodes in dependency order, for Core
   and everything after. This is the one pass over the whole build.

Each file is parsed, resolved and checked once, so a build is linear in what
it reads. A file checked for its own sake, by `--check` or the editor, is a
build that starts from it.

**Warnings come from the same graph.** A binding nothing reaches is a node
with no edge into it from a root of its file. Nothing is linked again.

**The graph is kept between runs.** `--watch` and the language server keep
it with the type cache. A file whose text is the same keeps its nodes. A
file whose text changed is parsed again, and only the names into it are
resolved again.

**Counts are of the whole graph.** `CacheStats` counts every node the walk
checks or finds, in every file.

### Done when

The same bench, the same program:

| Edit | Units checked |
| --- | ---: |
| A body, at any depth | 1 |
| A type, in layer k | 1, and the units that name it |
| A comment, anywhere | 0 |

And with nothing edited, 32 × 25 takes no more than twice what 8 × 100
takes, because they have as many units. A build whose result is in the
cache links each file once.

### The order to build it

1. Count every check in `CacheStats`, the libraries' too, so `--watch` says
   what it did and the bench can read it. Done: `linkCachedStats` gives the
   libraries' counts, and `runCached` adds them.
2. Name a value by its file and its name, not by its hash. Make the deep
   hash on the graph of units for the keys that need it: the build, and a
   test's result. Done. The deep hash needed no change: `unitHashes` adds
   the hash of each unit a unit uses, not of its name. A value's suffix is
   a hash of its file, its name, and which binding of that name it is.
3. Give an importer the library's interface, not its program. The schemes
   come from the cache, by the node each name resolves to. Each file is then
   parsed, resolved and checked once. Done: a library's program has none of
   the values below it. `typecheckCachedWith` checks it against an
   `Imported`, the scheme and the interface of each value other files
   define, and gives back what its own values add. `splitUnitsWith` gives
   each imported value a unit below zero, so a key holds its interface just
   as it would inside the whole program. The entry gathers every value once,
   in the order the files were visited.
4. Walk one graph for the typecheck, from the entry and the tests, in place
   of one walk for each file. Done, as far as it needs to go: each file is
   still walked once, but the check of the whole program takes each library
   value as its file's check left it, by name, in `importedChecked`, and
   makes no key for it. The libraries' entries are kept beside the whole
   check's, for the next run. A build also passes the link's cache to the
   check, which started from nothing and so checked every unit twice.
5. Make the program for Core from the graph, and drop `prune`. Done: the
   entry is resolved without the library values, and gets each it reaches
   after, as its own file's check resolved it. What it reaches is found
   from free names: every library instance binding, and what the entry,
   its tests and those reach. `prune` found the same, because every value
   names every instance binding placed before it. `--units`, every module
   and every component of the examples are the same as before.
6. Find warnings on the graph, and stop linking each library again in
   `linkedFor`. Done for the second half: the link keeps each library as it
   was written, with what each import item brings, in `linkedLibraries`,
   and `linkedFor` warns from those. The warnings are still found a file at
   a time, by `Compiler.Warn`, which is fast. The examples and a program of
   four files give the same warnings as before, and the same modules.
7. Keep the graph between runs in `--watch` and the language server. Done:
   a library's visit is a `Visit`, kept by a key of everything it reads:
   its text, its path, where it is from the entry, and the interface of
   each file it imports. A file's interface is what an importer reads of
   it: its exports, its declarations and instances, the interfaces of its
   own values, and the interfaces of the files it imports. A visit with the
   same key is taken as it is: nothing in the file is parsed, resolved or
   checked. `runKept` and `analyseKept` take and give them, and `--watch`
   and the language server keep them.

   **An interface holds the interfaces below it.** A file can name a value
   from two files down, through an `export import`, and every unit names
   every instance binding in scope, so what a file reads is not only what
   its own imports define. So a change to a type at the bottom visits every
   file above it again, though each unit there is still found in the type
   cache. A body edit or a comment visits only its own file. `CacheSpec`
   has a case that fails without it.

Steps 1 and 2 change no structure. They fix how many units an edit
checks, but not the time, because the time is in linking. Steps 3 to 6 make
a build linear, and that is where the time is.

**What steps 1 and 2 measured.** The same 8 × 25 program, the median of 3:

| Edit | Checked before | Checked after | Watch before | Watch after |
| --- | ---: | ---: | ---: | ---: |
| No edit | 0 | 0 | 104 ms | 76 ms |
| A body in layer 0 | 36 | 1 | 107 ms | 70 ms |
| A body in layer 3 | 15 | 1 | 102 ms | 77 ms |
| A type in layer 0 | 36 | 3 | 111 ms | 70 ms |
| A type in layer 3 | 15 | 3 | 101 ms | 71 ms |

Every count is now the one the plan expects. The time fell by about a
quarter even with no edit, which the counts do not explain. A name made from
a deep hash is not shorter than one made from a place, so it is not the
length of the names. It is not looked into yet.

**What step 3 measured.** The median of 3, or of 5 for a build:

| | Before | After |
| --- | ---: | ---: |
| 8 × 25, no edit, watch | 76 ms | 41 ms |
| 8 × 100, no edit, watch | 355 ms | 160 ms |
| 32 × 25, no edit, watch | 1,163 ms | 165 ms |
| 8 × 25, nothing cached, build | 433 ms | 240 ms |
| 8 × 25, no edit, build | 396 ms | 202 ms |

32 × 25 and 8 × 100 have as many units, and now take as long.

**What is left, measured.** A profile of 32 × 25 with nothing edited, after
step 6: parsing is 39% of the time, `typeKey` 21%, and the rest is mostly
cutting and hashing units. Parsing is megaparsec's own cost, about 1.8 ms
for a file of 25 lines, and every file is parsed on every run. Step 7 keeps
a file that has not changed, and is what is left for `--watch` and the
editor. About half of the `typeKey` time is the check of the whole program
after the libraries', which finds every unit in the cache. Step 4 is what
removes it.

**What steps 4 and 5 measured.** The median of 3, or of 5 for a build:

| | After step 6 | After step 4 | After step 5 |
| --- | ---: | ---: | ---: |
| 8 × 25, no edit, watch | 41 ms | 32 ms | 31 ms |
| 8 × 100, no edit, watch | 160 ms | 98 ms | 99 ms |
| 32 × 25, no edit, watch | 165 ms | 138 ms | 143 ms |
| 8 × 25, nothing cached, build | 128 ms | 115 ms | 101 ms |

Step 5 is within the noise for `--watch`, which a profile said it would
be: the second resolve and `prune` were less than a tenth of a run.

**What step 7 measured.** `--watch`, the median of 3:

| | After step 5 | After step 7 |
| --- | ---: | ---: |
| 8 × 25, no edit | 31 ms | 2.7 ms |
| 8 × 25, a body in layer 0 | 31 ms | 5.3 ms |
| 8 × 25, a type in layer 0 | 32 ms | 31 ms |
| 32 × 25, no edit | 143 ms | 8.8 ms |
| 32 × 25, a body in layer 0 | 143 ms | 12.6 ms |
| 32 × 25, a type in layer 0 | 143 ms | 147 ms |

The editor's check of the egg, 40 files, in GHCi: 3.5 s with the type cache
alone, 1.3 s with each library kept. GHCi interprets, so only the ratio
means anything.

### What is left

- **The language server prepares every test on each check.** Done: its
  walk, `typecheckEveryUnitWith`, takes each library value as its own
  file's check left it, the way `runKept` does. On the egg, compiled, the
  walk went from 57 ms to 7 to 21 ms, and a check with each library kept is
  about 100 ms. Of that, `prepareEachTest` is 76 to 95 ms, and it is what
  is left to make smaller.
- **A type edit at the bottom parses every file above it.** Each of their
  units is a hit, but each file is parsed and resolved. An interface that
  held only what a file can reach, not everything below it, would visit
  fewer. That needs the set of names each file's units can see.
- **Nothing is kept across processes.** A build parses and checks every
  file. The type cache and the visits are in memory. See "A store across
  processes".

**What step 6 measured.** A build, 8 × 25, the median of 5:

| | Before step 3 | After step 3 | After step 6 |
| --- | ---: | ---: | ---: |
| Nothing cached | 433 ms | 240 ms | 128 ms |
| No edit | 396 ms | 202 ms | 90 ms |
| A body edit | 439 ms | 241 ms | 128 ms | A profile
before the step found 45% of the time in `typeKey` and most of the rest in
hashing: each library hashed and keyed every unit below it.

**The instances every program has are not imported.** A library's check
gave back every value unit it checked, and those include the instances
every program has. A library that imported another then had them in scope
before its own were placed, so its own got other keys, and every build
checked 24 units again. A library now gives only the values it defines.
`CacheSpec` checks a chain of two.

### Open questions

- **What path names a value.** A path from the directory the build runs in
  is what `Files` uses now. Two builds from two directories then name a
  value two ways, and miss in each other's cache. A path from the nearest
  folder with a marker file would not. Nothing needs it yet.
- **Whether a whole build should still be kept.** With each unit's check
  kept, the next cache is of Core and each Wasm function, by the deep hash.
  "What the back end costs" measured that. A build kept whole may then be
  more than is needed.
- **Whether the type cache goes to disk first.** Each `--test` and each
  first `--watch` checks every unit. See "A store across processes": the
  type cache goes to disk inside each file's visit.

## A store across processes

Not started. `--watch` and the language server keep each library's visit
and the type cache between runs, in memory. A build, `--test` and the first
`--watch` start from nothing: they parse, resolve and check every file
again. This section keeps the same things on disk, so one process starts
where the last one stopped.

The design is the one Nix uses. Each result is kept under a key of
everything that made it, and is never changed after it is written. A change
stops at the first result whose own hash did not change. Nix calls that
early cutoff, and here the interface hash does it.

### What is there now

| Nix | Here |
| --- | --- |
| A store path, keyed by its inputs | A `Visit`, keyed by `visitKey`: the text, the path, the path from the entry, and the interface of each import |
| An output hash, for early cutoff | `visitInterface`: a body edit does not change it |
| A derivation's outputs | An `Entry`, keyed by `typeKey`. A test result and a whole build, keyed by the deep hash |
| `/nix/store`, written once and renamed into place | `Compiler.Cache`: files under `$HANDLER_CACHE`, written under a temporary name and renamed |
| GC roots | Nothing. `keepNewest` keeps the 5000 files used last |

`Compiler.Cache` is the store already. It keeps a whole build and each
test's result, as bytes. Three things are missing.

### What is missing

1. **A way to write a `Visit` as bytes.** Nothing in the compiler is
   serialised now. Add `binary`, which comes with GHC, and derive `Generic`
   and `Binary` for `Visit`, `Entry`, and what they hold: `Program Span`,
   `Module`, `Imported`, `Scheme`, `Checked` and the typed trees. Each file
   starts with a format number. A key holds `compilerIdentity`, so a new
   compiler never reads what an old one wrote, but the number makes a bad
   read fail as a miss and not as a crash.
2. **A root for each file.** The loader does not need to read the disk
   while it runs. Before a build, read the last visits of each file a root
   names, and give them to `linkEntryKept` as the map `--watch` keeps.
   `visitAs` compares the keys already: a match is taken as it is, and a
   mismatch is parsed and checked again. After the build, write each new
   visit and update its file's root. The store is then the state of
   `--watch`, kept on disk.
3. **The type cache inside the visits.** A unit's `typeKey` is known only
   while its file is checked, so nothing can look one up before the check.
   But each `Visit` holds `visitUsed`, the type cache entries of its units.
   When a file's text changes, its old visit's entries are the warm cache
   for its new check. An edit to one function in a cold process then
   checks one unit, as it does in `--watch`. No store of `Entry` files on
   their own is needed.

### The store's layout

- `$HANDLER_CACHE/visit/<key>`: one `Visit`, never changed after it is
  written.
- `$HANDLER_CACHE/root/<hash of the file's path>`: the keys of that file's
  last few visits, newest first. A root is the only file that is written
  again. It is written under a temporary name and renamed, as every file is.
- Each kind of file is in a folder of its own, with a limit of its own.
  `keepNewest` now counts every name in one folder, so a folder in it
  would count as a file.

A root keeps a few keys, not one. A file visited from two entries has two
keys, because `fromEntry` is in the key, and a switch to another branch and
back should find the first branch's visits.

### Done when

The build table of `just incremental`, 8 × 25. Now a build with no edit is
90 ms, and about 30 ms of that is the process starting.

- A build with no edit takes 40 ms or less.
- A body edit at the bottom takes 45 ms or less, and checks 1 unit.
- A build with nothing cached is no more than 5% slower than now, with the
  writes.
- The first `--test` after a build checks no unit.
- A store that is deleted, filled with bad bytes, or written by another
  compiler gives the same output as no store.

### The order to build it

1. **Measure a decode first.** A `Visit` holds the parsed program and its
   checked trees, and a file of 25 lines parses in about 1.8 ms. Encode the
   visits of the egg, then time a decode of each against a parse and check
   of the same file. If the decode is not much faster, drop `visitWritten`
   from what is kept: it is the written program, which only the warnings
   need, and they can parse the file again.
2. **`Binary` for `Visit`,** and a test that a decoded visit gives the same
   build as the visit before it was encoded.
3. **Visits and roots in `Compiler.Cache`:** `loadVisits` and
   `storeVisits`, with their own folders and limits.
4. **A build reads and writes them.** `compile` in `app/Main.hs` calls
   `linkEntryKept` with the visits from the store. Measure.
5. **A missed visit gives its entries.** When a file's key changes, the
   root's last visit for that path puts its `visitUsed` in the type cache.
   Measure a body edit.
6. **`--test`, the first `--watch` and the language server** start from the
   store, and write back to it.
7. **Collection by roots.** Keep each visit a root names, and the files
   used last, up to the limit.

### Open questions

- **Whether a whole build is still kept.** `buildKey` hashes every unit of
  the linked program, so a hit still needs the link. With the visits on
  disk the link is cheap, and a whole build kept may cost more to write
  than it saves.
- **Where a root is from.** A path from the directory the build runs in is
  what `Files` uses now, so two directories give two roots for one file.
  See "What path names a value" above.

## Don't use `String`

Started. `String` is a linked list of characters, so it costs a cell for
each one and `<>` copies its whole left side. The emitter showed what that
can cost: writing the Wasm text went from 195 ms to 28 ms for 400 functions
when it became a `Builder`, and the text did not change at all. See "What the
back end costs".

| Where | What | State |
| --- | --- | --- |
| `Compiler.Types` | `Identifier`, `Label`, `Effect`, `Operation`, `TyName` and `TyVar`, `LString`, and an import item's names | `Text`. Done. |
| `Compiler.Wasm.Emit` | the module text | `Builder`. Done. |
| `Compiler.Print` | builds the whole file as a `String`, and measures pieces of it to lay them out | Still `String`. |
| `Compiler.Wasm.Wit`, `Compiler.Wasm.Runtime`, `Compiler.Wasm.Host` | build their text as a `String`, which the emitter then copies into its `Builder` | Still `String`. |
| `Compiler.Report`, the renderers in `Compiler.Run` | messages and answers | Leave these. They are short, and only one is made at a time. |

**Names are `Text`, and nothing moved.** Every passing case compiles to the
same module and component, prints the same, and has the same unit hashes.
Measured on 400 functions in a chain, before and after, twice each:

| Stage | `String` | `Text` |
| --- | --- | --- |
| Parse alone | 33 to 36 ms | 31 to 34 ms |
| Parse, resolve and link | 35 ms | 33 ms |
| Typecheck | 29 ms | 30 ms |
| Machine, with the optimiser | 20 ms | 21 ms |
| Wasm text | 29 to 31 ms | 29 ms |

The names in that program are short, `f123`, so a comparison was already
cheap. A message, a printed value and the printer still unpack a name, at
the edge where text is made for a person.

**The printer was quadratic, and that was not `String`.** Finding which
statement a comment belongs to took the whole source up to every statement,
and scanned every comment for every statement. Printing 400 functions took
106 ms and 800 took 420 ms. It now finds each comment's statement once and
the blank lines in one walk: 7 ms and 16 ms, and every case prints the same.

## What a JSON parser needs

`examples/json` is a JSON parser written the plain way the language allows,
with its tests and benches beside it. Its README has the times. Against
`JSON.parse` in Node it is 100x slower on a long string, and 180x to 3000x
slower on the other inputs, because four of its five benches are quadratic.

Each cost has a bench of its own, so each number belongs to one cause. Most
needed first:

| Gap | What it costs today | Measured |
| --- | --- | --- |
| An array is built in quadratic time | Done. See "An array has room to grow". | `push` 16384 times: 145 ms before. 16777216 times now takes 247 ms, linear. The parser: objects 772 ms to 176 ms, numbers 326 ms to 20.5 ms, at 16384. |
| A character index on a non-ASCII string is a scan | Done. See "A string remembers where it was". | A 32 KB string with one `é`: 510 ms before, 0.6 ms after. |
| A string is built in quadratic time | Done for a string built on its right. See "A string has room to grow". | 65536 appends took 144 ms. 16777216 now take 306 ms. Escapes in the parser: 1.51 s to 25 ms at 65536. |
| A character is a string | Done. See "A character is a `Char`". | 40 ns a character before. 7.1 ns now, in the parser's long string. |
| No `Float`, no 64-bit `Int` | Done: see "A float is a `Float`" and "An `Int64` is a 64-bit integer". | Correct answers, not speed. |
| No character from its code | Done: `from_code`. The parser does not read `\uXXXX` yet. | Correct answers, not speed. |

The int loop at 4.8 ns a step is the compiler's to fix, not the language's.
A self tail call is a `return_call` and not a loop, and `%` is a call to
`$remainder`.

### An array built in one copy

1. `flatten`: make the node array in O(n). One way is a `concat` builtin
   that joins an array of arrays in one copy. `flatten` can then build each
   subtree's nodes and join them once. Without a compiler change, a
   divide-and-conquer append in `lib/ui.hnd` gives O(n log n).

   Since "An array has room to grow", `append acc xs` onto one array
   that is passed along is O(n) for the whole run, with no new builtin.
   `append (flatten left) (flatten right)` still copies at each level when
   the left side has no room, so it is O(n log n) for a balanced tree.

### An array has room to grow

Done. An array is a struct now: `$items`, the slots, `$len`, how many of
them it holds, and `$room`, a struct that the arrays sharing those slots
share, which says how many of them some array holds. A literal, `repeat`,
`set`, `slice` and an array from a host fill their slots exactly, as before.

**`push` and `append` write in place when they can.** That is when the
array ends where the used slots end, and there are free slots after it. No
array can see those slots, because each sees only its own `$len`. Otherwise
they copy into twice the slots needed, so the next ones have room. A run of
pushes or appends onto one array is linear, where it was quadratic.

**An array still never changes.** No slot that an array can see is written.
Two pushes onto one array give two arrays: the first goes in place, and the
second finds the slots used and copies. A continuation resumed twice sees
the same array twice. See
`test/cases/passing/an-array-grows-in-place-and-stays-the-same`.

**What it cost.** A free slot holds a value nothing reads, until the array
is dropped, and an array that grew has up to twice the slots it needs.
`just bench-against HEAD` on `grid`, `search` and `interpreter`: 0.94x to
1.02x under V8, and 1.02x to 1.04x under wasmtime, on a busy machine.

**Still a copy.** `set` copies the whole array, so a loop of `set`s, as in
`grid`, is quadratic. `slice` copies the part it keeps. Either could share
slots the way strings do, with a start as well as a length.

**To do: the sharing made some array uses slower. Perhaps make two
separate types.** Every array now pays for the room to grow: one more
struct to reach the slots, a `$room` to check on each `push` and `append`,
and up to twice the slots an array needs. A program that builds an array
once and then only reads it gets nothing back for that. One way is two
types: a fixed array, as before, with the plain layout, and a growable one
(a builder) that `push` and `append` write into, turned into a fixed array
when it is done. Measure first which uses got slower and by how much; the
benches above moved by less than the noise of a busy machine.

### A known type goes down: check mode

`checkAgainst` types an expression against a type that is already known:
the parameter of the function it goes to, what an operation or a case
takes, a field of a known record, a signature, and the other branch of an
`if` or `match`. It grew out of `inferAgainst`, which did this for a
lambda under a signature only.

- A lambda takes its parameter from the arrow before its body is read.
- A record literal where a named record type goes is that type, so
  `Waits { .. }` needs no `Wait { .. }` inside it.
- A field of a record whose fields are known is checked against its type.
- Anything else is inferred, and the caller unifies as before, so no error
  message changed.

**A type on a lambda's parameter.** `\s: State -> body`. `Lambda` holds the
type as `Maybe Ty`, the way `Let` holds a signature. A type with an arrow
goes in brackets, or its arrow would be read as the lambda's.

**What check mode cannot do.** A type nothing in the unit knows stays
unknown. In `perform fork { task: \u -> \s -> { ...s, .. } }`, nothing says
which type the `s` of `tasks<s>` is, so the spread is still refused, and
its message now says to write `\s: State ->`. An effect row in a
signature, `State -{tasks<State>}-> State`, would also settle it. To do.

Type-check time is the same: the platformer, egg and codec examples took
the same time as before, within 0.03 s.

### A method in a `_` arm

Fixed. A `_` arm is copied once for each case it covers, with the same
spans, and the dictionary plan finds a use by its span and name. So a
method used in a `_` arm that covered two or more cases had two entries,
and `useOf` left it as a bare name, which failed in lowering:
`UnboundInLowering "decode"`. The arm binds nothing its body can read, so
the copies have the same types, and `copiesOnce` keeps the first copy's
entries. See `test/cases/passing/a-method-in-a-wildcard-arm`. It was there
before `Int64`; `examples/json/codec.hnd` found it.

### An `Int64` is a 64-bit integer

Done. `Int64` is a whole number in 64 bits that wraps, as `i64` does. It
crosses a component as WIT `s64`. See
`test/cases/passing/an-int64-is-a-64-bit-integer`.

| | |
| --- | --- |
| `+`, `-`, `*`, `/`, `%` | two `Int64`s. Never mixed with an int or a float |
| `<`, `<=`, `>`, `>=`, `==` | two `Int64`s too, and `Ord Int64` |
| `to_int64 n` | the int, 64 bits wide |
| `wrap_int n` | the low 32 bits, as an `Int`. `to_int` already reads a string |
| `to_float n` | takes an `Int64` as well as an `Int` |
| `truncate x` | answers an `Int64` where its use says so, saturating at 64 bits |
| `parse_int64 s` | `Option<Int64>`, the way `to_int` reads, within 64 bits |
| `show_int64 n` | the number in decimal |

Division follows the int's rules: by zero is 0, and the remainder by zero is
what was divided. The least value over -1 wraps to itself where `i64.div_s`
would trap.

**A whole-number literal is an `Int` or an `Int64`, as its use says.** So
`x + 1` works on an `Int64`, and `let id : Int64 = 12` needs no conversion.
The literal's type variable is marked integral: unifying it with any type
but `Int` or `Int64` fails at once, as if the literal were an `Int`, so
`if 1 then ..` still says "cannot match Bool with Int". A use that nothing
settles is an `Int`, by the same rule as `+`: a binding that would
generalise it, or the end of the program. A literal past 32 bits is always
an `Int64`, and the parser refuses one past 64 bits. After the typechecker,
`widenInt64` rewrites each literal typed `Int64` to an `LInt64`, and each
`truncate` that answers one to `PTruncate64`, because those two compute a
different answer at the other width.

What this took beyond the new type:
- An error shows a literal's type that nothing settled as `Int`, through
  `throwType`, so `{ x: 1 }` in a message is still `{x: Int}`.
- The answer type and the typed tree are read after the last number uses
  settle. Read before, a program answering `1 + 2` had a variable for its
  type, and could not cross the boundary.
- A signature variable that a number use still holds is refused:
  `let bad x: a -> a = x + 1` says the body needs `Int` there. The same gap
  was there for `+` alone since `Float`.

**Not generic over the width.** A literal, `+` or `truncate` settles to
one type for each binding. So a helper such as "a whole number of either
width" cannot serve both an `Int` and an `Int64` caller. A `Num`-like class
over `Int`, `Int64` and `Float` would allow it, at the cost of a dictionary
where the type is not known.

**Held plain.** An `Int64` is a `$I64` box as a value, and a plain `i64` in a
local `$w<n>`, a direct entry's parameter, a worker's result and a join,
as a float is. A loop of 67M `Int64` steps takes 311 ms, and the same loop
on `Int` 318 ms. The repo's benches did not slow, and type checking the
platformer takes the same time as before.

### A float is a `Float`

Done. `Float` is a 64-bit IEEE 754 number, written `1.5`, `0.25`, `1e3` or
`-2.5E-7`: digits alone are an `Int`. See
`test/cases/passing/a-float-is-a-64-bit-number`.

| | |
| --- | --- |
| `+`, `-`, `*`, `/` | two ints or two floats, and the same back. Never one of each: `to_float 1 + 1.5` |
| `<`, `<=`, `>`, `>=`, `==` | two floats too. IEEE: a NaN equals nothing, and `0.0 == -0.0` |
| `to_float n` | `Float`, exactly |
| `truncate x` | `Int`, toward zero. Past the int range is its nearest end, and NaN is 0, as `i32.trunc_sat_f64_s` gives |
| `parse_float s` | `Option<Float>`, rounded to the nearest, ties to even |
| `show_float x` | `String`: the fewest digits that read back as `x` |
| `Ord Float` | `compare`, by value |

**When `+` is an int and when a float.** The two sides are one type. When
it is not known where `+` is written, the use waits, and the binding around
it settles it when it generalises: still unknown there, it is an `Int`. So
`let twice x = x + x` is a function of ints, and a function of floats says
so with a signature: `let rec sum xs i acc : Array<Float> -> Int -> Float -> Float = ...`.
A use whose type belongs to an enclosing binding waits for that one. See
`NumberUse` and `settleNumbers` in `Compiler.Typecheck`. A type that names
an int or a float, `type Meters = Float`, is that number, and `+` on it
answers the plain type.

**Text.** `show_float` follows JavaScript's `Number.prototype.toString`,
except that a whole number keeps `.0`: `0.30000000000000004`, `100.0`,
`1e+21`, `1e-7`, `NaN`, `Infinity`. `parse_float` reads JSON's number with
zeros in front allowed: `-`, digits, then `.digits`, then `e`, a sign and
digits, and nothing else. The printer writes a literal the way Python does,
with an exponent below `0.0001` and from `1e16` up and no `+`, so `1e20`
stays `1e20`.

**Every machine agrees on the text.** The digits are Burger and Dybvig's
free-format algorithm, where an even mantissa may use the point halfway to
its neighbour, since reading rounds a tie to even. So `1e23` is `1e+23`, and
not `9.999999999999999e+22` as GHC's `floatToDigits` gives.
`Compiler.Types.shortestDigits` and `$showFloat` in `Compiler.Wasm.Floats`
are one algorithm, with big whole numbers in each. `readFloat` reads the
exact rational. `$parseFloat` takes one multiply or divide when there are at
most 15 digits and a power of ten up to 22, which rounds once and is right.
Otherwise it estimates and steps one float at a time, comparing against the
halfway points exactly. It keeps 800 digits and one for any after them, which
cannot move the nearest float. A fuzz of about 25,000 random floats and
decimal strings gave the same text on the reference machine and on Wasm, a
value that Python reads back as the input's, and Python's shortest digits.

**Held plain where its type is known.** A float as a value is a `$Flt`, one
`f64` in a struct, and its rep is `RFloat`. Float arithmetic and `to_float`
answer a plain `f64` in a local `$f<n>`, the way an int answers into `$r<n>`.
A direct entry takes a float parameter as an `f64`, a worker returns one, and
a join of a float hands one over. It is boxed only where a value is needed:
a field, a payload, an array, a closure's argument, an effect. Only a block
that makes a plain float declares `$f` locals, and only such a block counts
them in its frame cost; counting them everywhere made `perform-deep` 1.2x to
1.6x slower, because the stack budget ran out sooner. See
`test/cases/passing/a-float-is-held-plain`.

| Loop of float steps | Boxed | Plain | |
| --- | --- | --- | --- |
| a sum, 16.8M steps | 234 ms | 58.2 ms | 4.0x |
| a polynomial, 4.2M steps | 162 ms | 14.5 ms | 11x |
| Newton steps, 4.2M | 122 ms | 36.9 ms | 3.3x |

Each is a self tail call on wasmtime, so a step is a `return_call`. The
repo's 66 bench sizes under V8 moved by less than 8%, except two below 0.3 ms.

**Across the boundary.** A float crosses a component as WIT `f64`. The ABI
module now says what core type each flat word is (`Flat`, `flatTypes`): a
float is one `f64` in a parameter and eight bytes at an eight-byte boundary
in memory. Where two cases of a variant put an `f64` and an `i32` at one
place, the place is an `i64`: the `f64`'s bits, or the `i32` zero-extended.
A variant whose case holds another variant with such a place does not cross
yet, because that inner variant's words come out of one block and one of
them cannot be converted alone. See
`test/cases/passing/a-float-crosses-the-boundary`, and the hand-written host
in `ComponentSpec` that reads the `i64`. wasmtime writes an `f64` in plain
decimal, `4` and `0.000…5`, so the test reads both answers' numbers as floats
before it compares them.

**Not yet.**
- `parse_float` on JSON numbers: the numbers bench went from 80.6 ms with
  the int reader to 129 ms at 262144, about 1.6x. Each number makes a slice,
  an option and a box, and its digits are scanned twice. The option could go
  the way `char_at`'s did when a match takes it apart.
- A WASI module's string answer is copied into 64 KB of memory and nothing
  grows it, so an answer past that traps. This was there before floats; the
  fuzz found it.

### A character is a `Char`

Done. `Char` is one Unicode code point, written `'a'`, `'\n'` or `'é'`,
with the escapes a string has. See `test/cases/passing/a-char-is-a-code-point`.

| | |
| --- | --- |
| `char_at s i` | `Option<Char>`: character `i`, counting characters the way `take` does, or `None` |
| `code c` | `Int`: its number |
| `from_code n` | `Option<Char>`: `None` below 0, above 0x10FFFF, or for a surrogate |
| `show_char c` | `String`: the one character |
| `==`, `<`, `<=`, `>`, `>=` | by number. `<` takes two ints or two characters, and has to know which where it is written, the way `==` has to know its type |
| `Ord Char` | `compare`, by number |

**Held as its number.** After the typechecker a `Char` is an `Int`: `RInt`, an
`i32`, boxed as an int is. `code` is no instruction at all. At a component
boundary it crosses as WIT `char`. The reference machines keep it as
`LChar`, so an answer is written `'a'`.

**No option when a match takes it apart.** `match char_at s i with { .. }`
would build `Some c` and take it apart at once. When everything that reads
the answer is a match, the emitter calls `$charCode`, which answers the
number or -1, and the arms test that. See `HCharCode` and `onlyMatched` in
`Compiler.Wasm.Emit`. In the JSON parser this took the long string from
125 ms to 60 ms at 8 MB.

**Escapes the printer writes.** A control character with a name is written
by its name, `'\n'`. Any other character that does not print, such as a NUL
or a zero-width space, is written by its code point, `'\u{0}'`, `"\u{200b}"`.
A literal reads `\u{X}` to `\u{XXXXXX}`, and refuses a surrogate or a value
past `10FFFF`. The printer wrote a NUL raw before, which made a file binary.

### A string has room to grow

Done. A string has a fifth field, `$room`, the same `$Room` an array has.
`++` writes in place when the string on its left ends where the used bytes
end and the right one fits after it. A slice keeps the room of the string it
came from, so a `drop` that ends at the end can grow in place too. No string
can see a byte past its own end, so none changes. See
`test/cases/passing/a-string-grows-in-place-and-stays-the-same`.

**Twice the bytes only after a `++`.** A copy gets twice the bytes it needs
when the left string came from `++` itself, and exactly as many otherwise.
Twice the bytes every time made `string-drop`, which adds on the left and so
copies every time anyway, 1.6x slower under both engines. With the rule it
is 1.00x. A run of `acc ++ piece` still grows by doubling after its second
step. Adding on the left, `piece ++ acc`, still copies every time.

### What it did to memory

No bench measured memory, only time. The peak resident size of a Node
process that runs one program, against `HEAD`, above the 45.6 MB that Node
takes for a program that does nothing:

| Program | `HEAD` | Now |
| --- | --- | --- |
| An array of 32768 numbers, parsed | 93.5 MB | 16.0 MB |
| A string with 16384 escapes, parsed | 37.0 MB | 9.8 MB |
| An array of 8192 objects, parsed | 45.3 MB | 49.9 MB |
| A 2 MB ASCII string, parsed | 28.2 MB | 32.9 MB |
| A string with one `é`, 4096 copies, parsed | 6.1 MB | 7.1 MB |

A peak is mostly garbage that is not yet collected, so a copy that is no
longer made is memory no longer used. Where the peak grew, the input string
was built by `++`, so it holds up to twice its bytes, and a non-ASCII slice
has a cursor. A bench of memory, beside the bench of time, is still to do.

Under V8 in that run, the 2 MB ASCII string took 46 ms against 37 ms. Under
wasmtime, `--bench` puts it at 3% slower. A fifth field on every string may
cost V8 that much. Measure it on a quiet machine before deciding.

### A string remembers where it was

Done. A string that is not all ASCII has a cursor: the last character number
`$charOffset` found in it, and the byte where that character starts. The
next search starts from there, or walks back from there when that is nearer
than the start. So `take (drop s i) 1` for i = 0, 1, 2 and so on costs a step
each, not a scan from the start each. See `$scanTo` in
`Compiler.Wasm.Runtime`, and `test/cases/passing/a-string-remembers-where-it-was`.

**The cursor is a cache.** Every position it holds is a true one, so no
answer depends on it. The reference machines have no cursor and agree with
Wasm on every case.

**An ASCII string has none.** The field that said a string was all ASCII is
now `$cursor`, a `(ref null $Cursor)`, and null says the same thing. So an
ASCII string is the size it was, and its path through `take` and `drop` is
the one it had. A slice of a non-ASCII string gets a new cursor at its start.

**Each string has its own.** One cursor for the whole program, in globals,
was tried too. It made the same benches linear, but a program that reads two
non-ASCII strings in turn moves it every time, and is quadratic again.

**What it cost.** `just bench-against HEAD` on `strings`, `string-drop` and
`interpreter`: 0.98x to 1.15x under V8, where 1.15x is a run of 0.6 ms, and 0.98x to 1.08x under wasmtime.
The machine was busy with other work during those runs, and two runs of one
build differed by up to 40%, so that is all the precision these numbers have.
Run them again on a quiet machine before you trust a few percent either way.
Under V8, code that never ran moved one program by up to 1.4x, which is the
effect `bench/run.mjs` warns about.

## The code we generate

`just bench` runs `bench/programs` at three sizes each and checks every
answer. `just bench-against <rev>` builds a revision beside the working tree
and runs both straight after each other, because a number saved minutes
earlier is not a fair "before". Under V8 two such runs agree within 5%.
Under wasmtime one run can be off by a fifth, so only a second run that
agrees counts. wasmtime is about ten times slower than V8 on every program
here, so compare engines before blaming a change.

What is done, and what it bought against where it started:

| Change | What it fixed |
| --- | --- |
| A frame knows its nearest mark, and a tail resume shares | A perform under deep recursion was quadratic and ran out of stack. It is now constant. |
| Literals are not allocated | A literal was boxed and unboxed on the spot. |
| Types after the typechecker | Every binder, node, local and environment slot has a type. |
| A scalar is an `i31ref` | An int, a bool or a unit is not an allocation unless the int needs more than 31 bits. |
| A number stays a number in a block | Arithmetic reads plain `i32` locals, and `==` on a scalar or a string is direct. |
| A known record field by position | The fields of a closed record are not searched. A host record is in label order too. |
| A let floats out of a let | `let t = (let t0 = n - 1 in f t0)` pushed a frame for arithmetic. Now only the call does. |
| A call with every argument | A known function given all it takes is one direct `return_call`, with no closure for the first argument and no frame for the rest. |
| Worker/wrapper | That entry takes an int or a bool as an `i32`, so `loop` runs on plain numbers. Its closure's entry stays uniform. |
| One argument is every argument | A known function of one argument is called directly too, so `fib` and `recurse-deep` skip `$apply` and pass a number. |
| A pure call runs on the Wasm stack | A call of a function that can perform nothing has nothing to capture across it, so it is a plain `call` that comes straight back, and the rest of the block runs in place. A byte budget sends it to the heap frame once the Wasm stack might run out. `fib` 0.39x under V8, 0.18x under wasmtime. |
| A direct-style worker | A pure function whose body never needs a continuation gets a third entry with none. It returns an int or a bool as an `i32`, and its stack budget is a parameter, not a global. `fib` 28 is 1.4ms under V8, against 1.0ms for `fib` written by hand in plain Wasm. |
| A clause that resumes last runs in place | `read u k -> k 1` captures nothing: it runs at the perform, with the perform's continuation, and answers where it resumed. Only when nothing before the resume can perform. `perform-shallow` 0.64x under V8. |
| Join points | `let x = if c then a else b; rest` pushed a frame for `rest`. A branch that answers now branches to `rest`, written in place, and only a branch that calls or performs pushes the frame. A loop with a branch in it can then have a direct-style worker. `join` 0.11x under V8, 0.03x under wasmtime. |
| A held value written in place | `k v s` at the end of a clause run in place writes the handler's mark, unless a capture holds it. `state-held` 0.27x under V8, 0.35x under wasmtime. |
| Flat data | A record is one array, labels first. A case declared to carry a closed record holds the record's fields after its tag, so `Cons` is one allocation, not three, and a record only read as that payload is never built. `list` at a million 0.06x under V8, 0.38x under wasmtime. |

| Static closures | A closure that captures nothing is built once, when the module starts, by the element segment of a `$static` table, and read from there. The bench does not move, because building such a closure was never much of a step. The egg's native tick 0.94x. |
| A simplifier | `Compiler.Core.Simplify`, before every other Core pass. A known function bound by a plain `let` that is small, or called once, is copied into its call with fresh names and its types made the call's. What that leaves is cleaned up until nothing changes: a `let` of an atom is the atom, a binding nothing reads goes when building it does nothing, a `match` on a variant built in sight takes its arm, a field of a record built in sight is that field, an `if` on a literal is its branch, and an operator on literals is its answer. `float-in` 0.24x under V8 and 0.36x under wasmtime, because its record is never built now; `record-return` 0.45x and 0.63x; `small-functions` 0.71x and 0.53x; `grid` 0.91x and 0.80x. The egg's tick 0.89x under Node and natively. |

| A string is a view | `$Str` holds its bytes, where it starts in them, how many it has, and whether every one is ASCII. `take` and `drop` share the bytes and copy nothing, and in an ASCII string `length`, `take` and `drop` need no scan, because a character is a byte. A literal is built once, by a table's element segment, and two uses of it are one value, so `==` on it is one test. `strings` 0.36x under V8 and 0.51x under wasmtime, `string-drop` at 16,000 0.09x and 0.17x, `interpreter` 0.73x under V8. |
| A recursive function copied for the function it is given | A function alone in its `let rec` that passes its first parameter on unchanged to every call of itself, given a known lambda, gets a copy with that lambda in place of the parameter, so each call of it inside is a known call the simplifier can copy in. `map f`, `fold f` and `iterate f` are all this. `generic` 0.04x under V8 and 0.03x under wasmtime, as fast as `loop`; `higher-order` 0.12x and 0.11x; `closures` 0.31x and 0.33x. |
| A perform whose handler is known | `Compiler.Core.Known`, after `Compiler.Core.Resume`. A perform reaches the handler of the `handle` it is in, when no lambda and no other `handle` is between them, and a recursive function sees the handler every call of it sees. When that handler holds nothing and its clause runs in place, the clause body goes where the perform was, and there is no search and no call. Inside another `handle` only that one handler is known, because its clauses can hand a continuation out of both. `perform-shallow` 0.03x under V8 and 0.12x under wasmtime, as fast as `loop`; `perform-deep` 0.21x and 0.53x at 16,000. Nothing in the egg changes: none of its performs reaches a stateless clause that runs in place. |
| A match on a branch goes into it | A `match` on a name bound to an `if` or a `match`, which nothing else reads, is copied into each way out of the branch, and where one builds a variant the copy takes its arm. The option `small-functions` builds and takes apart is never built now: 0.24x under V8 and 0.33x under wasmtime, as fast as `loop`. |
| The same work once | An operator, or a field read, worked out again in sight of the first is the first answer. TurboFan already does this, so `cse` is 1.00x under V8; under wasmtime it is 0.71x, because `%` is a call Cranelift does not look into. |
| A handler's clauses built once | When no clause of a handler captures anything, its array of clauses is the same every time, so a table's element segment builds it when the module starts. One empty environment serves every closure, clause and frame with nothing in it. `search` 0.90x under V8 and 0.88x under wasmtime; `recurse-deep` 0.22x and 0.70x, because each of its frames had an empty environment of its own. |
| A let in a let's bound half comes first | The simplifier moves a `let` or `let rec` out of the bound half of another, as `flatten` does, so what it binds is known to the rest. A specialised copy is bound that way, so before this nothing after it could see it, and its calls went one argument at a time. A `let rec` that only its own bodies call goes. `closures` 0.37x under V8 and 0.29x under wasmtime. |
| A handler that answers a function of a state holds it | `handle .. with { return x -> \s -> .., get u k -> \s -> k s s, .. } first`, where every clause is a lambda of the state and the handler is applied straight away, becomes the same handler holding `first`, each clause the body of its lambda. Each function a clause answers was applied to the state at once anyway, and a held handler's `k v` is a function of the next state too. The clauses then run in place. `state` 0.30x under V8 and 0.26x under wasmtime, the same as `state-held`. |
| A record a function takes apart is passed as its fields | `Compiler.Core.Fields`, after `Compiler.Core.Arity`, and the simplifier runs again after it. A `let rec` function every use of which is a call with every argument, that only reads fields of a parameter or hands it on to itself in the same place, takes those fields instead, and each call reads them from what it would have passed. A record built at the call is then never built. `record-return` 0.20x under V8 and 0.18x under wasmtime, as fast as `loop`. |

With all four, the egg's tick is 0.67x under Node and 0.64x natively.

The last two together, against the commit before them: `loop` 0.15x under V8
and 0.08x under wasmtime, `list` 0.52x and 0.07x, `perform-shallow` 0.33x
and 0.36x. `state` has not moved.

### What is next

**Calls of more than one argument. Done.** `Compiler.Core.Arity` turns a call
that gives a known function every argument into one `CCall`, and the machine
gives that function a second entry that takes them all. A call of a function
nothing knows now gives every argument in one call too: see "A function
takes all its arguments at once" below. That entry is the worker: it takes an int or a bool as a plain
`i32`, and the closure's own entry is the wrapper. `loop` is 0.20x again
under V8 for it, ten million steps in about 4ms.

**`i64`.** A separate type, so `int` keeps its meaning and its `s32` at the
boundary. The open question is the operators: there are no type classes, so
either `+` works on both and the operands decide, falling back to `int` when
nothing does, the way F# does it, or `i64` gets operators of its own. A
literal needs a suffix or a type from context either way.

**The bench says what is still slow.** `bench/programs` had a program for
each optimisation already made, and each was one tight loop. It now has one
for each still to make (`closures`, `small-functions`, `float-in`,
`generic`, `record-return`, `cse`) and five written like real code, where no
one thing dominates: `interpreter`, `sort`, `strings`, `grid` and
`search`. Against `loop`, ten million steps in 4.9 ms under V8, `generic`
takes 89 ms for as many steps, and `strings` 770 ms for a million.

**V8 numbers need optimised code, and tiny loops move with layout.** The
bench runs node with `--no-liftoff` now. Each program is one long call, and
how much of it ran before V8 optimised its functions depended on the size of
the module: a change to the string helpers made `small-functions`, which
has no strings, 1.4x slower without the flag and the same with it. Even
then, `loop` and `join` are so small that where their code lands matters:
removing one unused runtime function made `loop` 1.6x slower, and putting
it back undid that. A change to `loop` or `join` counts only when their own
code changed. `generic` is as small: with the same loop, byte for byte, it
went from 5.5 ms to 9.0 ms when an unused copy of `iterate` was dropped,
and 9.0 ms is what `loop` takes.

**A function called once is copied once a round.** Floating a `let` out of
a bound half made more functions known, and the egg took 3 seconds to
compile, not 0.65. A curried function called once was copied for its first
argument, the lambda that gave was copied for its second, and both dead
copies stayed until the next round, inside the body every caller then
copied in turn: three times bigger at each level, 1.1 million nodes after
one round. A function copied because it is called once is now copied at
most once a round, and its binding goes in the same round. The egg compiles
in 0.45 seconds.

**wasmtime's GC heap starts at nothing.** It grows a little each time it
runs out, so how often it collects depends on the order things happen to be
allocated in. The first simplifier made the egg's native tick 0.47 ms to
0.77 ms, though it allocated less, by Node's count. With the heap started at
64 MB both builds were fast, and the simplified one faster: 0.36 ms to 0.32
ms. The native host starts its heap at 64 MB now. `wasmtime run`, which the
bench uses, does not, so a change that only moves allocation around can
move a wasmtime number on its own.

**A run of pure calls in code that performs grew with its square.** A pure
call in a block that can perform has two roads: on the Wasm stack, with the
rest written in place, and, when the stack is too deep, a frame block that
runs the rest. A join does the same, with the rest in place for a branch
that jumps and in a frame for one that calls. Each frame block held the whole
of the rest after it, pure calls and joins and all, so every frame of a run
held the run after it. The platformer's game step, inlined into the loop
that reads the keys, was 974 KB of module.

Two changes made it linear. The frame of a pure call is only entered when
the stack was too deep, so inside it a pure call and a join take the heap
road and nothing else: the frame is pushed and the rest written once, in
it. And a join's branch that ends in a call to a known pure function calls
on the stack and jumps, rather than pushing the join's frame; when the stack
is too deep it pushes that frame and calls in tail position, and the frame is
where the answer goes. A join whose only way out without jumping is such a
call has a frame that is only for a deep stack too.

| Program | Before | After |
| --- | --- | --- |
| platformer | 973,841 bytes | 383,611 bytes |
| egg | 292,470 bytes | 209,968 bytes |
| snake | 23,877 bytes | 20,923 bytes |

`just bench-against` shows nothing it can tell from noise, and the
platformer's frame is 0.14 ms as it was. See `makeFrame` and
`pushFrameWith` in `Compiler.Machine.Lower`.

**What effects have to do with inlining.** Nothing, for whether it is right:
a handler is found by searching out from the perform when it runs, and a
copied body runs where the call ran. They decide where it pays. A pure
function runs on the Wasm stack and may have a direct-style worker, and
copying a pure helper in can make its caller pure too. And a `handle` and
the code it runs, brought into one function, give every perform inside a
handler known when the program is compiled. That is the next step.

### What GHC does, and what carries over

GHC's optimiser is mostly the simplifier run many times over Core, plus a
few analyses that feed it. Most of it is about laziness, and this language
is strict. What is left, against this pipeline:

| GHC | Here | Worth it |
| --- | --- | --- |
| Arity analysis and eta expansion | A run of lambdas is one function of several arguments. This is the calls item above. | Done. |
| Worker/wrapper | The worker of that function takes its scalars as plain numbers, and the wrapper is the uniform entry. Strictness is free: every argument is evaluated. | Done, for every function a call can see. The body is written twice, once per entry: 4% more Wasm over the corpus. A record parameter the function only takes apart is passed as its fields. |
| Join points | `let x = if c then a else b; rest` pushes a frame for `rest` today, which is a heap allocation. When neither branch performs or calls, `rest` is a jump, not a frame. | Done. A join inside the bound half of another still pushes the outer frame. |
| Static closures | A lambda that captures nothing is built every time. It could be one global, made when the module starts. | Done, as a table, not globals: wasmtime looks at every global when it collects. |
| Inlining and beta reduction | A small function or one used once is copied to where it is called. A lambda is a value, so this is safe across a handler. A `let rec` is never inlined into itself. | Done, for a function bound by a plain `let`. |
| Case of known constructor | `match Cons { .. } with ..` picks its arm at compile time, and so does `if true`. Mostly what inlining leaves behind. | Done, with a field of a known record, an operator on literals, and a `match` on an `if` or a `match` whose branches build a variant. |
| Dead code | A pure binding nothing reads is dropped. A perform is never pure. | Done for what builds a value. A call stays even when it performs nothing, because it might not stop. |
| Float in | A pure binding moves into the one branch that reads it, so the other branch does not allocate it. Every primitive here is total, so moving one cannot add a failure. | Medium. |
| Float out, full laziness | A pure binding that depends on nothing inside a lambda moves out of it, so it is built once. Only a value that allocates is worth moving. | Low. Static closures get most of it. |
| Loopification | A function that calls itself in tail position becomes a loop with plain locals. After direct calls, that call is already a `return_call` to a known function. | After calls. |
| Specialisation | A polymorphic function used at `int` gets an `int` copy, so its numbers can be plain. Costs code size. | Done when inlining copies it, and for a recursive function given a known lambda. |
| Common subexpressions | Two equal pure expressions are worked out once. ANF names them both already, so it is a lookup. | Done for operators and field reads. |
| Constructed product result | A function that answers a record answers its fields. Here an answer goes through `$ret` to a frame, so this needs typed frames first. | Not yet. |
| Rewrite rules, the static argument transformation | Rules need a library to write them in. The transformation helps a recursion that passes one argument unchanged. | No. |

One thing GHC has no reason to do matters here: **a clause that resumes as
the last thing it does**. That is a function call, not a capture. It is done
for a clause whose body is pure up to the resume: `Compiler.Core.Resume`
marks it, and the perform runs it with its own continuation. When the compiler
can see the handler, the clause body goes where the perform is, and the
search and the call go too. Koka passes the handler down instead, which
also works when the handler is known only where the function is called.

`state` was not helped by any of it. Its clauses are `get u k -> \s -> k s s`:
they answer a function that resumes later, so they do not resume last, and
every get and put still captures. What `state` wants is a handler that holds
a value of its own, which is a change to the language: a parameter on the
handler, threaded by the runtime instead of by a closure per operation.
The simplifier now turns the first form into the second when the handler
is applied straight away to its first state, so `state` runs as fast as
`state-held` without the program changing.

That is in the language now. `handle e with state(s = 0) { get u k -> k s s,
put v k -> k () v, return x -> { value: x, state: s } }` is `runState`:
the first value is worked out outside the handler, every clause and the
return clause see what it holds now as `s`, and a resume gives the answer
and the next value. Nothing changes in place, so a resume twice gives each
its own: the old continuation still holds what it held when it was caught.
A clause of such a handler that resumes last, with only pure work before,
runs in place: it answers, and the handler holds the next value from then
on. The mark is written when no captured continuation holds it, and the
frames down to it are copied when one does, so the old continuation still
holds what it held. A capture marks every handler it holds as shared.
`state-held`, which is `state` with the handler holding the count, is 20ms
at a million against 79ms for the closure version under V8.

## A function takes all its arguments at once

Every function used to take one argument, so `f a b` was two calls.
`Compiler.Core.Arity` hid that when the call could see which function it
called. When it could not, each argument after the first cost a closure, a
frame and an indirect call. A counter in the emitter showed where that went:

- `bench/programs` made no such call at all.
- The egg made 469 a tick, almost all from one `indexed_map` in
  `logic/map.hnd`, whose function is a value.
- The gui programs made as many calls through `$apply` as known calls, most
  of them from the prelude's `fold_left` for `Array`.

Currying was in the language by chance, and it made a slow call look the
same as a fast one. So a function now takes all its arguments at once.

**The language.**

- `A -> B -> C` is a function of two arguments. A function that answers a
  function has brackets: `A -> (B -> C)`.
- `\a b -> e` is a lambda of two parameters, and `\a -> \b -> e` is a
  lambda that answers a lambda. A typed parameter is `\x: T -> e` alone and
  `\(x: T) y -> e` among others.
- `let f x y = e` and `let rec f x y = e` take two parameters.
- `f a b` gives every argument. Too few or too many is a type error that
  says how many the function takes, and how to write the rest as a lambda,
  `\y -> f x y`, or the call of what it answers, `(f x) y`.
- An operation still takes one argument. In a handler that holds a value,
  `k v s` is a call of two arguments.
- A class's dictionaries are still passed one at a time, before the
  function's own arguments.

**The compiler.** `Lambda`, `App` and `RecBinding` hold lists, and so do
`TFun` and `TypeFun`. Core has `CLam [Name]`, `CApp Atom [Atom]` and a
`let rec` member with a list of parameters, and `Compiler.Core.Arity` only
names a call it can see. A closure's block takes every parameter, as an
entry for direct calls does. In Wasm, `$Code` and `$Closure` are the types
of one argument, and `$Code<n>` and `$Closure<n>` of `n`. A call of one or
two arguments of a function nothing knows goes through `$apply` or
`$apply2`, because a continuation can be either. A call of more casts the
closure and calls its code. `$apply2` resumes a handler that holds a value
with the next one in the same call, so the `$Resume` that waited for it is
gone.

**What it bought.** `bench/programs` is the same within noise under V8 and
wasmtime, as it should be, since nothing there called a value. The egg's
native tick, 600 ticks five times, has a median of 0.16ms against 0.24ms,
and a p90 of 0.24ms against 0.38ms.

## What the boundary really costs

Strings were added to find that out, because a number tells you nothing.
Everything here was measured, not assumed.

**A GC value does not cross by itself.** A string is a `$Bytes` array in the
GC heap. Every host that reads linear memory needs the bytes copied one at a
time. `$copyToMemory` and `$fromMemory` in `Compiler.Wasm.Runtime` are those
two loops, and there is no instruction that skips them.

**A record parameter is free; a record result is not.** A `record` of two
`s32` flattens to two core parameters and needs no memory. The same record as
a __result__ fails with `module does not export a memory named memory`. So
product types would only have shown half the problem.

**The two directions are not the same shape.** This is the one that cost the
most time, twice.

| | Import, answering with a string | Export, answering with a string |
| --- | --- | --- |
| Core shape | a trailing `(param i32)` to write into | `(result i32)`, a pointer it wrote |
| Who allocates | the caller | the callee |

An import is handed room and fills it. An export finds its own room and says
where. Getting them the wrong way round gives `type mismatch for function
read-string: expected [] -> [I32] but found [I32] -> []`.

**The receiving side needs `cabi_realloc`.** A component that takes a string
must export it, because it has to find room for the bytes. Ours exports one
now, a bump allocator over the same page, because a host that answers with a
string writes into our memory and asks us where.

**A record parameter is flattened; a record result is written down.** A
parameter becomes its fields, in order, and touches no memory. A result is
wider than one word, so it goes through linear memory: an export writes the
fields and hands back where it put them.

A record inside a record is laid out inline, not behind a pointer. A string
field is two words: where its bytes are, and how many.

```
point { x: s32, y: s32 }          x at 0, y at 4
named { id: s32, label: string }  id at 0, ptr at 4, len at 8
box   { at: point, tag: s32 }     at.x 0, at.y 4, tag 8
```

`Compiler.Wasm.Abi` holds those rules, and every number in it was measured
against `wasm-tools` rather than read off a specification.

**WIT names a record; we do not.** A `type` declaration gives one a real
name, and that is the point of writing one:

```
type point = { x: int, y: int }
type person = { home: point, name: string }
```

```wit
record point { x: s32, y: s32 }
record person { home: point, name: string }
```

A scalar alias earns its keep the same way, because the world is the only
place the difference is visible:

```
type inches = int
type feet = int
```

```wit
type inches = s32;
type feet = s32;
record point { x: inches, y: inches }
read-int: func() -> feet;
```

Both are `s32` and the ABI does not care, but a reader does.

An alias is not a new type. `Ty` carries `TNamed`, so the name survives into
the world, and everything that cares what a type __is__ looks straight
through it: inference, the layout rules, and the code generator all see the
shape. One alias may name another, in any order. One that reaches itself has
no shape, and the parser says so.

Without an alias the name is made from the labels: `{ id: int, label :
string }` becomes `record rec-id-label`. That is stable for one program and
means nothing outside it.

**The entry point is the one place a name is guessed.** Inference gives back
a shape with no name on it, so a record answer is matched against the
aliases, and two aliases for the same record are interchangeable anyway. A
scalar answer is left as `s32`: `func() -> inches` when the program really
answers feet would be a lie, and `s32` already says everything true.

**What crosses, and what does not.** Every row here was run.

| | Parameter | Result |
| --- | --- | --- |
| `unit` | yes | yes |
| `int`, `bool` | yes | yes |
| `string` | yes | yes |
| record, nested or holding a string | yes | yes |
| declared variant, `option` and an enum | yes | yes |
| variant nothing declares | no | no |
| function | no | no |

The WASI module is the one exception. It has no way to write a record down as
text, so it declines a record answer and the golden driver leaves it out for
those cases. A component carries one properly, and `ComponentSpec` checks
that it does.

The entry point says what it really answers with: `func()` for unit,
`-> s32`, `-> bool` or `-> string`. A program that answers with a record or a
function has no component at all, and the compiler says so instead of handing
back a number that means nothing. `test/cases/passing/lambda-is-a-value`
records that refusal as its world.

### A variant crosses the boundary

A declared variant is a WIT `variant`, and one whose cases carry nothing is
an `enum`. `option` is WIT's own `option`. A variant with arguments is named
after them, because WIT has no generics: `either<int, string>` is
`variant either-s32-string`. A case is kebab-case, so `KeyDown` is
`key-down`, and one that would be a WIT keyword gets a `%` in front.

```wit
variant shape { box(rec-width-height), dot(s32), gone }
enum light { red, amber, green }
```

**The layout is the canonical ABI's.** In memory, a discriminant of one
byte while there are at most 256 cases, then every case's payload at one
offset: the first one past the discriminant that every payload's alignment
accepts. Flattened, the discriminant and then the words of the widest case,
with zeros after a narrower one. Every word here is an `i32`, so joining two
cases' words is always `i32`. A variant of one word, such as an enum, is a
result on its own. A wider one goes through memory, as a record does.
`Compiler.Wasm.Abi` holds the numbers, and `witCases` the order: a
declaration's own, except `option`, which WIT numbers `none` first.

**A bool is one byte in memory.** It was four, which was never right: a
record holding a bool, written down, put every later field in the wrong
place. Nothing had crossed with one in memory until now.

**The name comes back from the cases.** Inference types a declared variant
by its cases, so the answer has lost its name. A case belongs to one
declaration, so the first case finds it, and matching the declared payloads
says what the parameters are. `Right "x"` alone leaves `Left`'s type open,
and an open type cannot cross.

**Every declared case has a label number**, because the host can answer
with a case the program never builds.

**The reference host cannot answer with a variant**, so a case file only
shows one going out: as the answer, or to `discard`. `ComponentSpec` has a
host written by hand that answers with known ones: a case with a record, an
enum and an `option`, and one that reads a variant back off its flattened
parameters. wasmtime lifts and lowers by the canonical ABI, so a layout of
ours that disagreed would give a different answer.

**wasmtime leaves out a record field that is `none`.** Its text form allows
that, so `ComponentSpec` compares answers as trees and drops such a field on
both sides.

**An argument wider than sixteen words goes in memory. Done.** The
canonical ABI flattens at most sixteen words of parameters, `MAX_FLAT_PARAMS`
in its specification. Past that, the caller writes the argument into memory,
laid out the way a result is, and passes one pointer. The compiler used to
refuse anything wider instead, and the check reached answers too, though an
answer wider than a word always goes through memory. Now `spills` and
`paramWords` in `Compiler.Wasm.Abi` say when, and the emitter writes the
argument down with `storeInto`. The platformer's frame found it, at
seventeen words. `test/cases/passing/record-spread` answers with a record
that wide, and builds now. `ComponentSpec` has a host that adds up a
seventeen-field record through the pointer.

**A type and an operation may not share a name. Done.** WIT puts the types
and the functions of an interface in one namespace, and the types and the
imports of a world in another. So `light: unit -> light` in one effect, or
an effect `sink` beside an answer of type `sink`, cannot be a component.
`witWorld` says so and names both, where `wasm-tools` would only say a name
is defined twice. The program still runs. See
`test/cases/passing/an-operation-and-a-type-share-a-name` and
`test/cases/passing/an-effect-and-a-type-share-a-name`.

**A name WIT keeps for itself gets a `%`. Done.** A type, a field, a case,
an effect and an operation alike: `type record` is `record %record`, and
`effect list` is `interface %list`. Only the world's text has it. The name a
core module imports is still `handler:program/list`. See
`test/cases/passing/keywords-cross-as-wit-names`.

**The tests link with `wac plug`.** A type the world declares is a type the
component imports, and `wasm-tools compose` took it for an instance it had
to find, so no program with both an import and a declared answer type could
be linked. Nothing had both until variants crossed. `wac` is in the dev
shell, and `ComponentSpec` plugs the host in with it.

## Build-time options

Not started. A program built for a phone should not carry the code that
only a desktop runs. The program says what the setting is and what it is
by default, and the build gives it a value:

```
type Mode = < Mobile, Desktop >
let mode: Mode = Mobile;
if mode == Mobile then expensiveMobile () else expensiveDesktop ()
```

**The dead branch already goes.** The simplifier picks the arm of a `match`
on a known case, nested patterns too. It now also answers `==` and `!=`
when both sides are known all the way down: a literal, or a case or record
made of known parts. So the branch not taken goes, and so does a function
only that branch calls. See "Dead branches" in `test/CoreSpec.hs`. What is
missing is a way to give the setting a value from outside the source.

**One way.** `compiler --set mode=Desktop` puts `Desktop` in place of what
the source binds `mode` to, before the typecheck. The typecheck then sees
an ordinary binding, and the simplifier drops the other branch. An
environment variable could feed the same thing.

### Open questions

- **What marks a setting.** Any top-level `let`, or only one the source
  marks, such as `option mode: Mode = Mobile`? A mark says which names a
  build may change, and an editor can show it.
- **Which types.** A closed variant of cases with no payload is the easy
  one. `Bool`, `Int` and `String` are next. A value with a payload needs
  the parser on the command line.
- **A flag, or the environment.** A flag shows in the command that ran. An
  environment variable reaches a build a tool starts, but a build that
  reads one can differ with nothing in the command to say why.
- **The cache.** A value from the build must be part of the unit's hash, or
  a build kept from before answers with the old value. See "Work done once,
  by hash".
- **Tests.** Does `--test` run with the default only, or with each value a
  test names?
- **A value that names nothing.** `--set mode=Tablet` should fail as a type
  error does, at the binding's place.

## Phase 0 — settle three semantics questions

Each one changes the typing rules. Decide before you write them, not after.

**Deep or shallow handlers. Settled: deep.** `splitAtHandler` now keeps the
`FMark` in `captured`, so a resume reinstalls the handler.

Under the old shallow rule the handler was consumed by the first `perform`.
Two reads in a row could not reach the same handler, and the second one
escaped to the host. Shallow handlers do buy one idiom, serving each operation
with a different handler, but that idiom needs a handler around a resumption,
which the phase 2 rule gives no type.

**Arithmetic. Done.** `+ - * /` give an int, `== != < > <= >=` give a bool,
and `if c then a else b` branches on one. `bool` is a base type beside `int`
and `unit`.

Division came later, with the answer for a zero divisor that it was waiting
on: zero. See "The rest of the operators".

There is still no unary minus. Write `0 - x`.

**Immutability.** Multi-shot resume is sound only because `Kont` is a
persistent list. Never add mutable closure state. Write this down as a rule
now.

**Recursion. Done.** `let rec f x = e; b`, with one or more parameters, and
`and` joins a group. A recursive binding is always a function, so nothing has
to tie a knot through a mutable environment. `VRecClosure` carries its whole
group and binds every name of it when applied.

Recursion is monomorphic inside the group and generalised outside it. See
"Recursion that goes both ways".

`Kont` is a heap list, not the machine stack, so depth costs memory and
nothing else. A tail call pops its frames before the body runs, so a tail
recursive loop runs in constant continuation space.

Shipped: the same interpreter, with arithmetic and the decisions recorded
here.

## Phase 1 — effect declarations. Done.

A prerequisite of the typechecker, not a follow-on. `perform read ()` cannot
know its result type, and the machine cannot know which handler serves it.

An effect declares a group of operations. A handler serves the whole group
and supplies one clause per operation, plus a return clause.

```
effect console {
  print_int: int -> unit,
  print_string: string -> unit
}

handle (perform print_int 1)
with console {
  return x -> x,
  print_int i k -> k (),
  print_string s k -> k ()
}
```

Clauses need a separator. Without one, `applicationParser` runs `some
atomParser` straight into the next clause name and then fails on its `->`.

Two name rules:

- Effect labels are unique. Rows carry labels, and a WIT world cannot hold
  two interfaces of the same name.
- Operation names are unique across all effects, so `perform print_int`
  resolves with no annotation. Qualified syntax, `perform console.print_int`,
  can come later.

Do not overload an operation on its argument type. That would force the
handler search to compare types at runtime, which undoes erasure and costs
you the `i32` tag comparison in phase 5. Use two operations in one effect
instead. That is what the group is for.

**This reaches the runtime, not only the typechecker.** In `Compiler.hs`:

- `Handler` becomes a label plus a clause list plus an optional return clause.
- `Perform` carries the label and the operation. Resolve the label in a pass
  after parsing, so the machine needs no environment.
- `FPerform` carries both, for the same reason.
- `splitAtHandler` matches the label, then selects the clause by operation.
- Add `NoClauseForOperation` to `EvalError`. The totality check in phase 2
  should make it unreachable.

Shipped: parser, AST and machine changes. The tests are case files now.

## Phase 2 — the typechecker. Done.

`src/Compiler/Typecheck.hs` holds it. `typecheck` returns the type of the
entry point and the effects it does not handle, which is the import list for
phase 6. The cases under `test/cases` cover it.

One thing the rule turns out to forbid: a handler around a resumption. The
continuation carries the row that is left after the handler runs, and
handling anything more from it asks for a row that contains itself. See
`test/cases/failing/handler-around-a-resume`.

The rest of this section is the design it follows.

Types are `Int`, `Unit`, and an arrow that carries an effect row:
`a -{row}-> b`. Use Hindley-Milner inference with row unification, in the
style of Leijen's scoped labels. Duplicate labels are meaningful: `<c, c | r>`
is not `<c | r>`, which is what lets an inner handler forward to an outer one.

Rows carry effect **labels**, never operation names. Labels have no payload,
so the row code is the record row code with the field type removed.

- `Perform op a` looks up the operation, unifies `a` with its parameter type,
  and adds the operation's **label** to the current row.
- `Lambda` moves the body row onto the arrow. `App` absorbs it back.
- Every effect in the entry point's row must be monomorphic. A polymorphic
  effect cannot be an import, because the host cannot make a value of unknown
  type. An operation `fail: forall a. unit -> a` must be handled inside the
  program.

The rule for `handle`, with effect `E` declaring operations `o1 .. on`:

```
G |- e: t ! <E | eps>
G, x:t |- rbody: t' ! eps
for each i:  G, pi:ai, ki:(bi -{eps}-> t') |- bodyi: t' ! eps
--------------------------------------------------------------
G |- handle e with E { return x -> rbody | oi pi ki -> bodyi }: t' ! eps
```

Three things to read off it. Every clause shares the answer type `t'` and the
residual row `eps`. Each `ki` takes its own `bi` from that operation's
signature. And `ki` carries `eps`, not `<E | eps>`, which is the deep handler
rule settled in phase 0.

Check that the clause set equals the effect's operation set. A missing clause
is a type error, not a runtime one.

Two traps from the reference implementation. Give literals, variables and
lambdas a fresh open row tail, never the empty row, or sequencing two effects
fails. Close free tails to empty once, at the top level. And generalise values
only, the syntactic value restriction.

**The payoff.** The effect row of the top-level expression is exactly the set
of uncaught effects. That set is your WIT import list. You get it for free.

Shipped as `src/Compiler/Typecheck.hs`, with accept and reject cases.

## Phase 3 — Core IR and the oracle. Done.

The safety net for phase 4 is in place.

`src/Compiler/Core/Lower.hs` desugars `Expr` into `Core`. Three things happen
in one walk:

- **A-normal form.** Every operand is an atom, so an application, a
  primitive and a `perform` hold no half-evaluated work.
- **Unique names.** Two `Name`s are equal exactly when they name the same
  binder. Shadowing is gone.
- **A total return clause.** An absent one becomes `return x -> x`.

`src/Compiler/Core/Eval.hs` is a second CEK machine. A-normal form pays off
here: it needs two frames where the surface machine needs five. `FArg` and
`FFun` held a half-evaluated application, and `FPerform` held an effect while
its argument ran. With atomic operands there is nothing to hold.

`src/Compiler/Core/Free.hs` gives the free-variable set. `freeVarsOfLambda`
is what phase 4 puts in the brackets of `MkClosure code_id [free vars]`.
A recursive function does not capture its own name, because the closure knows
its own code.

**The oracle.** Every case runs on both machines, on every build. That check
lives in the golden driver itself, so no case can skip it, and it covers the
failing cases as well as the passing ones. A disagreement is reported in
place of the answer, so the recorded file cannot match it.

`Compiler.steps` stays the reference forever. `Compiler.Run.run` still uses
it; `runViaCore` and `runViaMachine` are the later stages. `Outcome` holds a
rendered answer, so it belongs to no machine and they compare as text.

Here is `factorial` after lowering. Every operand is an atom, and each name
carries the unique that makes it distinct.

```
letrec fact_0 n_1
  let t_2
    prim PLess n_1 2
    if t_2
      atom 1
      let t_4
        let t_3
          prim PSub n_1 1
          app fact_0 t_3
        prim PMul n_1 t_4
  app fact_0 10
```

Shipped: `Compiler.Core.Lower`, `Compiler.Core.Eval`, `Compiler.Core.Free`
and the differential harness.

## Phase 4 — closure conversion, lifting, defunctionalised CPS. Done.

The three passes are one walk in `src/Compiler/Machine/Lower.hs`, because
each asks the same question at the same place: what does this piece of code
need from outside itself?

1. **Closure conversion.** A lambda becomes a block plus a list of values to
   capture. `Compiler.Core.Free` says what to capture and the list order
   fixes the layout, so a captured value is reached by position. A recursive
   function reaches itself through the `OSelf` register, so it never captures
   itself.
2. **Lambda lifting.** A block goes into one flat map as it is built, so
   nothing nests.
3. **CPS and defunctionalisation.** A `let` whose bound expression is a call,
   a perform or a handle turns into a frame: the rest of the block becomes
   its own block, and what it still needs becomes that block's environment.
   The frame variants are therefore made for the program.

A block ends in one of four ways. It returns a value to the continuation, it
tail calls, it performs, or it pushes something and carries on. Nothing is
half-evaluated, because Core is already in A-normal form.

A closure and a return frame are the same shape: a block, plus a vector of
values. Entering either binds one incoming value to `OParam`. That is what
phase 5 turns into two GC structs over one code reference.

Nothing in `src/Compiler/Machine/Eval.hs` looks a name up. A value comes from
a fixed offset in the environment, a fixed offset in the block's own locals,
or one of three registers: the incoming value, the closure being run, and the
continuation a handler clause was given.

Here is `factorial`:

```
0 k_t env[1]
  PMul env0 param
  return local0

1 rec_fact env[0]
  PLess param 2
  if local0
    return 1
  else
    push 0 [param]
    PSub param 1
    tail self local1

2 main env[0]  -- entry
  closure 1 []
  tail local0 10
```

`rec_fact` captures nothing. The recursive call pushes block 0 holding `n`,
then tail calls itself, and block 0 does the multiply when the answer comes
back. A tail call pushes no frame, so a tail recursive loop runs in constant
continuation space, the same as the reference machine.

**How it is checked.** Two ways, both over the whole corpus.

Every case runs on all three machines and the answers must match. A
disagreement names the machines, so the first one that differs names the pass
at fault.

`test/MachineSpec.hs` lowers every passing case and checks the code is well
formed: every block a body names exists, every capture list is as long as the
block it feeds expects, every `OEnv` index is inside the environment, and
every `OLocal` index names a local already bound. A case file cannot show
that, because a program can give the right answer while holding an offset
that only a different input would reach.

Shipped: `Compiler.Machine.Types`, `Compiler.Machine.Lower`,
`Compiler.Machine.Eval` and the well-formedness check.

## Phase 5 — WasmGC backend. Done.

Mechanical once phase 4 lands. No allocator, no lifetimes.

Declare one recursive type group. Values and frames become GC structs.

```wat
(rec
  (type $Value  (sub (struct)))
  (type $VInt   (sub $Value (struct (field i32))))
  (type $VClos  (sub $Value (struct (field $code (ref $Code))
                                    (field $env  (ref $Env)))))
  (type $Frame  (sub (struct (field $tag i32)
                             (field $next (ref null $Frame))))))
```

- `Kont` is a nullable linked list of `$Frame`. Capturing one is a single
  pointer, because the list is never mutated. Resuming is not: the captured
  part has to be relinked onto the new tail, so it costs the length of that
  part. The Haskell machines pay the same, so nothing is lost, but do not
  plan for O(1).
- Dispatch with `return_call_ref` so the machine loop does not grow the stack.
- Each effect label gets a small integer at compile time, held in the frame's
  `$tag`. The handler search is then a linear scan comparing one `i32`.
- Engine support is checked. `flake.nix` pins wasmtime 47 and wasm-tools
  1.256. Both WasmGC and tail calls work with no feature flags. Whatever
  wasmtime is on `PATH` may not: version 24 answers `not implemented: GC
  operators not yet implemented`, so run the checks inside `nix develop`.
- `ref.func $f` needs `(elem declare func $f)` or the module does not
  validate.
- The design is proven against a real program. `factorial` was hand written
  in the shape this backend will emit, from the block dump in phase 4. It
  validates, and it answers 3628800. At a million deep it answers in 0.22
  seconds, so `return_call_ref` does keep the stack flat.

`src/Compiler/Wasm/Runtime.hs` holds the type group and the five steps that
are not per-block: hand a value to the continuation, apply, perform, relink a
captured continuation, and copy one frame. `Compiler.Wasm.Emit` writes one
Wasm function per block. `Compiler.Wasm.Host` is WASI: `print` formats a
decimal line to standard output.

Two things the design settled along the way.

Every scalar is one `$Num` box. The typechecker already proved which of int,
bool and unit a value is, so nothing needs a runtime tag: false is 0 and unit
is 0. Only an `i32` crosses the boundary, so the runner renders the answer
from the entry point's type.

`$Closure` and `$Return` are the same shape, a `$Code` and an `$Env`, because
"Compiler.Machine.Eval" already treats a closure and a return frame as one
thing.

**How it is checked.** `test/WasmSpec.hs` is a fourth machine in the same
list the other three are in, so every case is assembled, run under wasmtime,
and compared. It is the only one in `IO`, which is why that list is
`Text -> IO Outcome`.

Standard output carries the answer: every printed line, then the number
`run` gave back. An operation with no handler writes a line starting with `!`
and traps, so the runner names it instead of reporting a bare trap.

If wasmtime is missing or too old, the suite says so once and leaves that
machine out. A green suite that ran nothing is worse than a red one.

Shipped: a module that runs the whole corpus under `wasmtime`.

## Phase 6 — component and WIT. Done.

The phase 2 effect row and the phase 1 signatures meet here.

Generate the world from the unhandled effects of the entry point. One effect
becomes one interface, one operation becomes one function in it.

```wit
interface console {
  print-int:    func(v: s32);
  print-string: func(s: string);
}

world program {
  import console;
  export run: func() -> s32;
}
```

The row already tracks labels, so the entry point's row gives you the import
list at interface granularity with no extra work.

Wrap the core module with `wasm-tools component new`. Keep `s32` and unit as
the only boundary types at first, because the canonical ABI does not carry GC
references across.

The handler search stays dynamic in the general case. A `perform` inside a
row-polymorphic function cannot be resolved at compile time, because whether
it is handled depends on the call site. That is what row polymorphism means.

Where the enclosing row is closed and ground, the compiler can replace the
frame scan with a direct import call. The entry point is the main such place.
Treat this as an optimisation, not as the compilation rule.

An import returns once, which makes host effects one-shot and tail-resumptive.

`Compiler.Wasm.Wit` writes the world. `Compiler.Wasm.Emit` has a second host
mode where each unhandled operation is a real import, named the way the
component model names it. `compiler --component <dir> <file>` writes both
beside each other.

The claim that this phase gets the import list for free turned out to be
true. `witWorld` takes the declarations and the effect row, and that is all
it takes. An effect the program handles itself never appears.

```
package handler:program;

interface writer {
  print: func(v: s32);
}

world program {
  import writer;
  export run: func() -> s32;
}
```

**How it is checked.** The world is recorded beside every passing case as
`world.wit`, so a change to it is a diff somebody reads.
`test/ComponentSpec.hs` puts each case through the whole flow: assemble,
`component embed`, `component new`, `validate`, then `component targets` to
check the component conforms to that exact world, signatures and all. A component with no imports is run
on its own; one with imports is composed with a generated host that does
nothing but exist, which is enough to show the import is satisfiable and the
program runs through it. The answer is compared with the reference machine.

The printed lines are not compared there, because that host throws them away.
The WASI machine in the golden driver already checks them on every case.

Two notes for later. `wasm-tools compose` was deprecated in favour of `wac`,
and the tests use `wac plug` now: see "A variant crosses the boundary". And a host that really prints would need a
preview1 adapter, which the wasmtime package does not ship, so the host used
in the tests is a stub.

Shipped: a component that `wasmtime` runs.

## Risk

Phase 4 is done and the oracle held. It found nothing, because every case
agreed on the first run, and a deliberate fault in either the machine or the
lowering was caught at once.

Phases 5 and 6 are transcription. The shapes to declare in WasmGC are the
ones `Compiler.Machine.Eval` already has: a value, a closure, a frame, and a
nullable linked list of frames.

Not covered: runtime error reporting. There is nothing to report yet,
because every operation is total: `take` and `drop` clamp and dividing by
zero is zero. The first operation that can fail is the one that needs this.
Optimisation has started; see "The code we generate".

Source positions in diagnostics and an effect payload larger than an integer
were on this list and are done.

### Files, as they were built

**`Compiler.Load` turns the files into one program.** Nothing after it knows
there were several. It reads a file's imports first, checks each file it
imports before it, then parses the file, checks its scope, renames what it
imports, puts what those files define in front of it, and runs `resolve` on
the whole. A cycle is found on the way down and reported in the file that
closes it.

**A library is checked on its own, with what it imports.** It is parsed,
resolved and typechecked as a program whose block ends in nothing, so an
error inside it is reported in it, under its own path. The file a build
starts from is called `input` in a message wherever it is, as it always was.
See `test/cases/failing/import-library-type-error`.

**What a library defines is named after its unit's hash.** Once a library
resolves, each unit of its own gets `name#` and the first sixteen hex digits
of its hash. A case and an operation take the hash of the declaration that
has them. A unit's hash takes in what it imports by the names those already
have, and those names hold their hashes, so the hash covers everything
below it. Two files that write the same declaration give it the same name,
and it is one type. See `test/cases/passing/import-the-same-declaration-twice`.

**A `#` cannot be written, so a renamed name cannot be captured.** An
imported value is renamed only where it is free, and a binder in the
importing file can never be called `size#49d627da`. That is why values are
renamed always and not only on a clash.

**A library gives only what it exports.** `export let`, `export type`,
`export effect` and `export class` say what the files that import it may
name. A type brings its cases, an effect its operations and a class its
methods. Everything else is private, and importing it says so:
`failing/import-a-name-the-file-does-not-export`. Instances have no name,
so every instance below a file is in scope in it, as before.

**Only what a file imports is in its scope.** A library's own `helper` is in
the program, because `double` needs it, but the file that imported `double`
cannot name it. See `test/cases/failing/import-private-name-not-visible`. A
name in the import list that is also declared in the file, in the same
namespace, is an error.

**What nothing reaches is left out.** After linking, a library binding that
no unit of the entry file reaches, however far down, is dropped. The entry
file's own bindings all stay, used or not, as before.

**People see the name the file wrote.** A message, a printed value, a WIT
name and the host all use `baseName`, the part before the `#`. Only the
component's host lookup still needs the whole name, because it finds the
operation in the declarations by it.

**A file is printed with what it imports.** The parser has to know which
imported cases take no payload before it can read the body, so `parseFile`
links what the file imports first. `PrintSpec` checks every `.hnd` file in a
case, a library as much as the entry, and `just format-cases` formats them
all.

**What was not done, and is now.** Each has a case.

- **An effect brings its operations.** `import "./counter.hnd" (counter)`
  imports `next` and `reset` too, under the names their file gave them,
  because a handler for the effect has to name every one.
  `test/cases/passing/import-an-effect-brings-its-operations`.
- **An import may say its namespace**, with the keyword that declares that
  kind of name: `type point`, `effect state`, `perform get`, `let size`. An
  item with none still means every namespace that has the name, so no file
  changed. `import-a-name-in-one-namespace`, and
  `failing/import-a-kind-the-file-does-not-have`.
- **A file passes on what it imports with `export import`.** A file may
  import from another anything that file imports with `export import`, under
  the name it imports it as, so one file can gather what others define. A
  plain `import` is the file's own. A name means one thing in a file, so
  this adds no clash. The hint for a case or a type a file forgot still
  names the file that defines it. `import-what-a-file-imports`.
- **Two types with one name at the boundary.** A world names a type after
  its file as well when another type of the program has its name, the way
  it names every imported effect: `flat-point` and `deep-point`. Before, it
  wrote one record for both, the wrong shape for one of them.
  `two-imported-types-with-one-name-cross`.
- **A message about a library's code points into the library.** Each file
  has a base, from the hash of its path, and a library's code has its spans
  moved on by it before it is resolved. The text a message is rendered
  against is every file of the build, each after a line that names it and
  gives its base, so `Compiler.Report` finds the file a span is in. No
  error type changed. `failing/an-error-in-a-library-points-into-it`.
- **A library's units are checked once a build.** The loader carries one
  type cache, and a library is checked as an importer sees it: renamed,
  each binding wrapped round the next, starting at its own code. So an
  importer finds every unit of it in the cache. `--test` on a folder passes
  one cache from file to file. `--test examples/egg` with no disk cache went
  from 3.44 s to 2.91 s, and its `main.hnd` from 0.50 s to 0.40 s. The cache
  is still in memory only.
- **Sixteen hex digits.** 64 bits of hash in a name, so a clash needs about
  four billion definitions in one program.

### What the back end costs

Measured before building step 5, on the program of 400 functions in a
chain, and on 800, compiled with `-O1`. Each time includes a `show` that
forces the result, so the small ones are smaller than they look.

| Stage | 400 | 800 |
| --- | --- | --- |
| Parse, resolve, link | 38 ms | 67 ms |
| Typecheck | 26 ms | 60 ms |
| Core | 8 ms | 17 ms |
| Machine, with the optimiser | 20 ms | 39 ms |
| Wasm text | 195 ms | 400 ms |

**The Wasm text is the cost, and it is the volume.** 400 small functions
become 2,036 Wasm functions and 4.5 million characters: about 170 lines for
each source function, as a wrapper, a direct-style worker and the frames of
its continuations. Writing that much as a Haskell `String` takes 0.5 ms a
function. It grows in a straight line.

**The emitter looked up program-wide tables by walking the program.**
`labelNumber` ran `nub` over every block on each field read, and a string
literal and a shared record did the same. They are now `Tables`, built once
for the module. That changed nothing measurable here, because this program
reads few fields, but it was work done again for every use.

**A function's text cannot be cached as it is.** It holds numbers the whole
program hands out: block names like `$b801` and `$n797`, label numbers, data
segment indices, shape globals and operation numbers. One new function near
the top renumbers all of them, so every cached function would miss. Caching
it needs those names to come from the unit, not from a position in the
program, through Core, the machine and the emitter.

**The text is written with a `Builder` now. Done.** A `String` made with
`<>` is copied again at every level it is joined at, and a block's body is
joined many levels deep. The emitter's pieces are `Wat`, a `Builder`, and the
module goes to its file or to standard output without becoming a `String` at
all. The text of every case and of the 400-function program is the same
byte for byte.

| Wasm text | Before | After |
| --- | --- | --- |
| 400 functions | 195 ms | 28 ms |
| 800 functions | 400 ms | 60 ms |

### A build kept whole

**`compiler <file>` and `--component` keep what they write, by a key.**
`Compiler.Cache` keeps one file for each key in the XDG cache directory,
`~/.cache/handler`. `HANDLER_CACHE` names another, and `HANDLER_CACHE=off`
turns it off. A file is written under another name and renamed, so a
half-written one is never read. The 500 used most recently are kept.

**The key is the compiler, what was asked for, and every unit's hash.** The
compiler is its path, its size and when it was built, which says what
hashing the executable would and reads nothing. The units are the linked
program's, so a library's are in it, and a key needs only parsing and
linking: a build found under it skips the typechecker and everything after.

**A comment or a blank line finds the last build.** That is only right
because nothing a build writes depends on where anything is. Every passing
case was built, moved down its file, and built again: every module and
every component came out the same.

| 400 functions | Time |
| --- | --- |
| Built | 182 ms |
| Built again | 91 ms |
| A comment added | 93 ms |
| A function changed | 168 ms |

What is left on a hit is starting the process, parsing and linking. It is a
whole build or nothing: one changed function builds everything again.

### Spans of a build

**`HANDLER_TRACE=path` writes how long each step of a build took.**
`Compiler.Trace` adds one JSON line to the file for each span when it ends,
in the form gui's hot host writes to `.build/trace.jsonl`:
`{"kind":"span","name":…,"id":…,"parent":…,"root":…,"start_us":…,"ms":…,"fields":{…}}`.
With no `HANDLER_TRACE`, a span writes nothing. `HANDLER_TRACE_PARENT` and
`HANDLER_TRACE_ROOT` put the compiler's spans under a span of the program
that runs it.

**A build of a file, and `--component`, have these spans:** `build`, then
`read` (how many files), `link` (how many libraries, and how many of their
units the typecheck cache had), `warnings`, `cache key`, and one `cache`
span for each output with `hit`. On a miss, the build is under it:
`typecheck`, `tests`, `lower core`, `lower machine`, `wit` and `emit`.
Last, `write`, with the bytes written.

**A span counts what its step forces.** Most of the compiler is lazy, so
each step forces its result to weak head normal form, or its bytes in full.
Work a step leaves for later is counted in the span that forces it: `lower
core` is small because `lower machine` forces most of it.

### A world names an effect by its file

**An imported effect's interface is named by the file that declares it.**
`writer` from `./io.hnd` is `io-writer`, and from `./lib/io.hnd` it is
`lib-io-writer`. The path is from the directory of the file the build starts
from, and a `..` is `up`. The entry file's own effects keep their names. So
two files can each declare a `log`, and both reach the host. See
`test/cases/passing/import-two-effects-with-one-name`.

**The file is beside the effect, not in it.** `EffectDecl` has `edFile`,
which the loader sets and which no hash reads. Two files that write the same
effect still declare one, under the name the first file gives it.

**One name, used everywhere.** The world, the interface, the core module's
imports and the test host all ask `interfaceName` for it. `witImports` hands
the host each interface under that name, so the two cannot drift apart.

### A test's result, kept by its deep hash

**A test's program is already its deep hash.** The block a test runs is the
bindings it reaches around its body, so the entry hash of that block covers
the body, everything it reaches however far down, and every declaration any
of it names, the test effect included. The key is that hash, the test's
title and the compiler. Nothing else is in a test's answer: the reference
machine does not number anything, and the step budget is the compiler's.

**Only a pass is kept.** A pass is reported without a place, so nothing
kept needs a span, and a key without spans finds it after an edit that
moved the test or anything above it. A failure is reported with where its
check is written, which such an edit changes, so a failed or unfinished test
runs every time. That is the test being worked on, so it would anyway.

Storing a failure's place relative to something would not have been enough.
A binding's span covers the rest of the block, so it contains the test, and
a check inside an imported helper has a span in another file.

| `--test` after | Run | Kept |
| --- | --- | --- |
| Nothing changed | 0 | 2 |
| A binding only one test reaches changed | 1 | 1 |
| A line added above everything | 0 | 2 |
| What a test reaches changed, so it fails | 1, and it says why | 1 |

`--test` says how many ran and how many were kept on standard error, so what
it prints is the same either way. `--watch` uses the same results. The cache
is the build cache, which keeps 5,000 entries now, because each test's result
is a file of its own.

### A test is checked a unit at a time

**A test was checked as one block.** Every build checks every test, so a
test that stops typechecking is found by the next build. Each test was the
bindings it reaches around its body, checked by `typecheckOpen` with no unit
cache. The egg's browser test reaches the whole game, so the whole game was
one substitution, and composing a substitution applies the new part to every
binding already in it. A heap profile showed 556 MB of `applyType` thunks
from `Subst`'s `<>`. A strict map there made the build slower, because the
work was real; the thunks only put it off.

**Now a test uses the walk the program uses.** `typecheckOpenCached` checks
the same units, and `prepareTests` is given the cache the program's own check
filled, so every binding a test reaches is found there and only its body is
new work. The answers are the same: `--test examples/egg` and
`examples/snake` print the same thing byte for byte, and the three games'
`core.wat` and WIT are the same.

| Cold, `HANDLER_CACHE=off` | Before | After |
| --- | --- | --- |
| `--component` of `egg/browser.hnd` | 1.80 to 1.92 s, 396 MB | 0.66 s, 13 MB |
| `--component` of `egg/main.hnd` | 1.69 to 1.72 s | 0.63 s |
| `--test examples/egg` | 7.67 to 8.50 s | 3.38 to 3.57 s |
| The case suite | 11.77 s | 10.40 s |

### A substitution is triangular

**Composing applied each binding to every other.** `extendSubst` was
`new <> old`, and `<>` applies `new` to every binding in `old`. So a block
with n bindings cost about n squared, which is what made a test's block, and
still makes any large block, slow. A binding that is not generalised makes
one: it and everything after it are checked with the entry point as one
block.

**Now a binding goes in as it is.** Its type can name a variable that is
bound later, and `applyType` already follows each variable it finds. The one
place that did not was a record or variant tail that only renames another
variable: under composition that rename was always to a variable with no
binding, and now it can be to one bound later. `solvedTail` follows the
renames, and two specs in `UnifySpec` fail without it.

The answers are the same: the case suite, the egg's and snake's tests, and
the three games' `core.wat` and WIT. The benchmark is 800 functions that
each call the one before, with and without a binding at the top that is not
generalised.

| Cold, `HANDLER_CACHE=off` | Composed | Triangular |
| --- | --- | --- |
| 200 functions, one block | 0.82 s | 0.05 s |
| 400 functions, one block | 3.35 s | 0.09 s |
| 800 functions, one block | 15.51 s | 0.18 s |
| 800 functions, a unit each | 0.16 s | 0.15 s |
| `--component` of `egg/browser.hnd` | 0.66 s | 0.54 to 0.57 s |
| `--test examples/egg` | 3.38 to 3.57 s | 2.69 to 2.74 s |
| The case suite | 10.40 s | 9.19 s |

A long chain of renames makes each lookup walk it. Nothing here builds one,
and the benchmark would show it if something did.

