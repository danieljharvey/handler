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
| Handlers | A clause list plus an optional return clause. |
| Arithmetic | `+ - *` and `< >`, plus `if` and a `bool` type. No division. |
| Equality | `==` on any one scalar type: int, bool, string or unit. |
| Names | `Env` is a runtime `Map`. No free-variable analysis exists. |
| Recursion | `let rec f x = e; b`. One binding, always a function. |
| Blocks | `let f x = e; rest`. Top level bindings. Arms and clauses take `,`. |
| Core | A-normal form, unique names, a total return clause. Two frames, not five. |
| Machine | Flat blocks, positional environments, per-program frames. No name lookup. |
| WasmGC | Every case runs under wasmtime. `print` goes out over WASI. |
| Component | Every case builds a component, and its world is the entry point's effect row. |
| Strings | A GC array of bytes. `++` and literals. They cross a component boundary. |
| Records | Closed. `{ x = 1 }`, `r.x`, `{ x : int }`. They cross the boundary. |
| Type aliases | `type point = { x : int }`. A name for a shape, and the WIT name. |
| Variants | `type r = < Ok : int, Err : string >`, `Ok 1`, `match e with { .. }`. |
| Patterns | An arm binds a record by its fields, or tests a literal. |
| Recursion | A type may mention itself from inside a field or a case. Lists work. |
| Tests | Case files under `test/cases`, each run on all four machines. |
| Printing | `compiler --format` writes the tree back out. Every case file is in that layout. |
| Editors | `tree-sitter-handler` is the grammar Neovim reads. `just nvim` installs it. |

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

`{ x = 1, y = 2 }` builds one, `r.x` reads one, and `{ x : int, y : int }` is
its type. Fields are kept in label order, so `{ y = 2, x = 1 }` is the same
record written differently. They run left to right as written, so their
effects keep the order the source has.

**Closed** means a record type names every field it has. There is no row
variable, so `\r -> r.x` does not typecheck: the record has to be known where
the field is read. See
`test/cases/failing/type-field-needs-a-known-record`.

That is the one thing left undone, and the machinery for it is already here.
`Compiler.Typecheck.Types` says the effect row is "the record row with the
field type removed". Putting the type back gives open records, and
`Compiler.Typecheck.Unify` carries over. It needs `Row` to take a payload and
`Subst` to keep a second map, the way it already keeps types and rows apart.

**A field is found by looking, not by an offset.** Nothing after the
typechecker knows a record's shape, so a record carries its labels as small
integers beside its values, and `$field` scans them. Type-directed
compilation would turn that scan into one index. The label lists are short,
so this is honest rather than clever.

**A record does not cross the boundary.** `witWorld` rejects one as a payload
too big, the same as any type that is not a number, unit or a string. The
experiment that chose strings over records says why this is the easier half:
a record parameter flattens to scalars and needs no memory, and only a record
result needs a return area.

## Variants, and how a closed one knows itself

```
type outcome = < Found : int, Missing : unit >

match search 20 with {
  Found n -> n,
  Missing u -> 0 - 1
}
```

A closed variant cannot be worked out from one case: `Ok 1` could belong to
`< Ok : int >` or to `< Ok : int, Err : string >`. So a constructor says which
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

A capital letter starts a constructor and a lower one starts a name. That is
what tells `Ok 1` from an application of a function called `Ok`.

**A variant does not cross the boundary.** The canonical ABI carries one as a
discriminant plus a payload wide enough for every case, and joining those is
work nothing here does yet. `crosses` says no, so the compiler refuses rather
than emitting a world it cannot honour.

## Types have names now, and names may mention themselves

```
type list = < Nil : unit, Cons : { head : int, tail : list } >

let rec total xs =
  match xs with { Nil u -> 0, Cons c -> c.head + total c.tail };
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
`{ x = 1, y = 2 }` is a `point` and `1` is an `inches`, so no construction
syntax was needed. But `inches` and `feet` are different types, which is the
whole reason for naming them.

**Recursion has to be guarded, and it has to end.** Two checks, and the
second is the one that matters.

`type a = a` says nothing, so the mention must sit inside a record field or a
variant case. That is guardedness.

`type stream = { head : int, rest : stream }` passes that and is still no
use: every way of building one needs another one first, and the machine is
strict, so it would never stop. The parser rejects it, and says where the
building could end.

A type is one a terminating program can produce when a record has every
field, a variant has one case, or a scalar. An __arrow always counts__,
because a closure is built without running its body:

```
type stream = { head : int, rest : unit -> stream }

let rec spin u = spin u;
{ head = 1, rest = spin }
```

That is a real value. `spin` never returns, and it is a value all the same.

The check is a least fixed point, so it gets a pair that need each other
right: `type a = < X : b >` with `type b = < Y : a >` is rejected, and adding
one case that stops to either makes both fine.

**A recursive type does not cross the boundary.** WIT forbids one outright:
`type node-body depends on itself`. `crosses` walks the names it has seen and
answers no, so the layout rules never meet a cycle.

## Blocks, and where a binding may go

A program is a block: bindings separated by `;`, then the expression they
are for. There is no `in`.

```
let double x = x * 2;
let rec sum n = if n == 0 then 0 else n + sum (n - 1);
perform print (double 3);
sum 10
```

A binding takes parameters, so `let f x y = e` is `let f = \x -> \y -> e`.
An expression before a `;` is a binding too, to a name nothing reads. That
is what makes `perform print (double 3);` a statement.

**A block is in four places only**: the whole program, inside brackets, a
match arm body, and a handler clause body. Everywhere else takes one
expression.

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

**A match arm and a handler clause are separated by `,`.** They used to take
a `;`, which now separates the statements inside one arm. A record and a
variant already used `,`, so braces and angles read the same way
throughout. An effect declaration still separates its signatures with `;`,
because nothing in it is an expression.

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

## What `==` compares

`==` takes two values of any one scalar type: an int, a bool, a string or a
unit. `<` and `>` still take two ints, because ordering a string is a
decision and not an operator.

Which type it is has to be known where the comparison is written, the way a
field read has to know its record. `\x -> \y -> x == y` is rejected, and so
is a record or a function on either side. See
`test/cases/failing/type-equality-needs-a-known-type`.

**Nothing after the typechecker knows the type**, so the machines decide by
looking at the value. `applyPrim` compares two `Lit` values, and in WasmGC
`$equal` tests for a `$Str` and calls `$bytesEqual`, or unboxes two `$Num`
and uses `i32.eq`. That is the same honest scan `$field` does for a label.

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

`just grammar-check` parses every case file with it. All 80 that pass read,
and the four the compiler rejects for their syntax are rejected here too.
That is what says the two agree.

Two rules are looser on purpose, because an editor reads a file while it is
still being written: a type declaration and an effect declaration may come in
any order, and a program may be only declarations with no body yet.

## What is still missing

Generics. `list` holds ints and nothing else, so a list of strings is a
second declaration. That is the next real gap, and it is what makes a
collecting writer worth writing.

Records and variants are both closed. `\r -> r.x` still does not typecheck,
because a field name says nothing about which record it belongs to. A match
does work on an unknown subject, because its arms name the variant. Open rows
would fix the record half, and the machinery is half here: the effect row is
the record row with the field type removed.

Equality on a record or a variant. `==` compares two scalars, and a walk
over a shape nothing downstream knows is the same problem `$field` has. The
message says so where the comparison is written.

The rest is what writing `test/cases/passing/interpreter-for-a-small-language`
turned up, worst first:

| Gap | What it costs today |
| --- | --- |
| No `/`, `<=`, `>=`, `!=`, `&&`, `\|\|`, `not` | `show` divides by ten by counting down, and a test reads `> 0`. |
| No mutual recursion | `let rec` binds one function, so `even`/`odd` needs one of them inlined. |
| No type signature | `let f : int -> int = ..` does not parse, so intent is nowhere. |
| No `{ r with x = 3 }` | A record is rebuilt field by field. |
| A pattern does not test | `Add { left = 0 }` is not an arm, because a case arm cannot fail. |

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
type point = { x : int, y : int }
type person = { home : point, name : string }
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

Without an alias the name is made from the labels: `{ id : int, label :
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

## Phase 0 — settle three semantics questions

Each one changes the typing rules. Decide before you write them, not after.

**Deep or shallow handlers. Settled: deep.** `splitAtHandler` now keeps the
`FMark` in `captured`, so a resume reinstalls the handler.

Under the old shallow rule the handler was consumed by the first `perform`.
Two reads in a row could not reach the same handler, and the second one
escaped to the host. Shallow handlers do buy one idiom, serving each operation
with a different handler, but that idiom needs a handler around a resumption,
which the phase 2 rule gives no type.

**Arithmetic. Done.** `+ - *` give an int, `== < >` give a bool, and
`if c then a else b` branches on one. `bool` is a base type beside `int` and
`unit`.

Division is missing. It needs an answer for a zero divisor, and that is a
decision, not an operator. Take it with the effect system: `div` can be an
operation of an effect that the caller handles.

There is no unary minus, and no `&&` or `||`. Write `0 - x`, and nest an
`if`.

**Immutability.** Multi-shot resume is sound only because `Kont` is a
persistent list. Never add mutable closure state. Write this down as a rule
now.

**Recursion. Done.** `let rec f x = e; b`, with one or more parameters. A
recursive binding is always a function, so nothing has to tie a knot through
a mutable environment. `VRecClosure` carries its own name and binds it when
applied.

Recursion is monomorphic inside the function and generalised outside it. One
binding at a time: there is no mutual recursion yet.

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
  print_int    : int -> unit
  print_string : string -> unit
}

handle (perform print_int 1)
with console {
  return x -> x;
  print_int i k -> k ();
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
  type. An operation `fail : forall a. unit -> a` must be handled inside the
  program.

The rule for `handle`, with effect `E` declaring operations `o1 .. on`:

```
G |- e : t ! <E | eps>
G, x:t |- rbody : t' ! eps
for each i:  G, pi:ai, ki:(bi -{eps}-> t') |- bodyi : t' ! eps
--------------------------------------------------------------
G |- handle e with E { return x -> rbody | oi pi ki -> bodyi } : t' ! eps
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

Two notes for later. `wasm-tools compose` is deprecated in favour of `wac`,
which is not in nixpkgs yet. And a host that really prints would need a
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

Not covered: optimisation, runtime error reporting, source positions in
diagnostics, and any effect payload larger than an integer.
