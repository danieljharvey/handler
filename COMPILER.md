# Compiler changes that the hot programs need

This file lists the changes to the `handler` compiler that the programs in
this repo need, most important first. Each item comes from a real problem
found while writing `lib/` and `examples/`. The compiler version is
`3cecf12`.

| # | Change | What it fixes | Workaround today |
| --- | --- | --- | --- |
| 1 | Type a lambda from where it goes | A task's change cannot be `\s -> { ...s, f: x }` | A named function with a signature, applied in part |
| 2 | A type on a lambda's argument | No way to say which record a lambda takes | The same |
| 3 | A record literal takes its name from the expected type | `Waits { key, ... }` is refused | Write `Waits (Waiting { key, ... })` |
| 4 | File paths in errors | Errors in the entry file say `input@98:25` | Find the file by hand |
| 5 | `Float` and a 64-bit `Int` | JSON fractions, large numbers, SQL columns | `Decimal` text in `lib/json.hnd` |
| 6 | `\u{...}` in string literals | No way to write U+FFFD or an emoji by code | Paste the character into the source |
| 7 | `take` and `drop` on arrays | `take` works only on strings | `slice xs 0 n` |
| 8 | A warning when a task's change reads the old state | A change can lose another task's work | Review |
| 9 | Effect rows that say a task only reads | A reload must not run a write again | `fork_write`, not built yet |
| 10 | Types and operations in one WIT interface with the same name | A type `Command` clashes with `command` | Rename the type |
| 11 | Recursive types across the boundary | A view tree must be flattened | Done |
| 12 | A type parameter that holds nothing, across the boundary | `frame` cannot take each program's `Widget<k>` | Done |
| 13 | A test finds an instance declared just above it | A test fails to find an instance declared above it | Done |
| 15 | The host owns the loop | A web host cannot block in `frame`, and a reload must interrupt the program | Done: a program that answers a `Step` |
| 16 | A function in a named type keeps its effects | A task given to `fork` that performs `run` type checks with no `process` import | Done |
| 17 | A file two imports away sees every export | An export after a top-level application is "not in scope" two imports away | Make the binding a function: `let ys u = pair 1` |
| 18 | One function argument, run inside and outside its handler | "cannot build an infinite effect row" for a program that is correct | An operation that the outer handler serves runs the argument |

Items 1 to 3 are one piece of work: bidirectional type checking. They have
the most effect, because every task in every program meets them.

## 1. Type a lambda from where it goes

**Done, with one limit.** The checker now passes a known type down: to a
call's argument, an operation's argument, a case's payload, a record
field, a signature, and the branches of `if` and `match`. A lambda checked
against an arrow takes its parameter from it.

The `fork` example above still needs a type, because nothing in `load`
says that the `s` of `tasks<s>` is `State`. Check mode cannot find a type
that is not there. Write `\s: State -> ..` (item 2). An effect row in a
signature, such as `-{tasks<State>}->`, would be another way; it does not
parse yet.


**The problem.** A task ends with a change to the state, a function
`State -> State`. The plain way to write one is refused:

```
perform fork { label: "slow", task: \u ->
  (let _o = perform run (cmd "sleep" ["1"]); \s -> { ...s, done: s.done + 1 }) };
```

```
[error]: a spread copies every field of its record, and {done: Int | a}
could have more. A signature says which record it is
```

The compiler checks the spread when it reaches the lambda. At that point
`s` is only "a record with a field `done`". But `fork` has the type
`{ label: String, task: Unit -> (s -> s) } -> Unit`, and here `s` is
`State`. So the type of the lambda is known from where it goes, if the
checker uses it.

**Where it hurts.** Every task in the PR viewer and `examples/repo`. The
programs work around it with named functions:

```
let with_prs prs s: Array<Pr> -> State -> State = { ...s, prs: prs, listed: true, error: "" };

-- and in the task:
only_if same_list (from_json out (\j -> with_prs (map to_pr (as_items j))))
```

The PR viewer has five such functions only for this reason.

**The change.** Two parts, and either one fixes this case:

1. **Check mode for lambdas.** When the checker knows the type that an
   expression must have, it passes that type down. A lambda checked
   against `State -> State` gives `s` the type `State` before it looks at
   the body. Most places where a lambda goes have a known type: a call's
   argument, a record field with a known type, an effect operation's
   argument.
2. **A deferred spread check.** Record a "this row is closed" constraint
   at the spread, and check it when the binding group is solved, not at
   the spread. By then `fork`'s `s` has met `State` through `run_tasks`.

Part 1 is the usual fix, and it also helps items 2 and 3. Part 2 alone
fixes spreads with no other change.

## 2. A type on a lambda's argument

**Done.** `\s: State -> body`. A type with an arrow in it goes in
brackets: `\f: (Int -> Int) -> body`. A lambda of more parameters puts each
typed one in brackets: `\(f: Int -> Int) n -> body`.


**The problem.** No syntax gives a lambda's argument a type:

```
let counted = \s: State -> { ...s, left: or_else left s.left };
```

```
[error]: unexpected ": "
     │ Note: expecting "->"
```

**The change.** Accept `\s: T -> body`, and `\(s: T) -> body` if the
grammar needs brackets. The checker treats it like a signature on a
`let`. This is small, and it gives a way out wherever item 1 cannot see
the type.

## 3. A record literal takes its name from the expected type

**Done.** `Waits { key: key, label: label, resume: r }` is a `Waiting<s>`.
A record written where nothing says its type is still a shape.


**The problem.** A named record type must be built by its name, even where
the expected type is known:

```
type Waiting<s> = { key: String, label: String, resume: Answer -> Step<s> }
type Step<s> = < Done: s -> s, Waits: Waiting<s> >

Waits { key: key, label: label, resume: r }
```

```
[error]: {key: String, label: String, resume: Answer -{e}-> Step<a>} is
not a Waiting<a>. A Waiting is built by its name: Waiting { .. }
```

The constructor `Waits` takes a `Waiting<s>`, so the literal can only be
that type. The same error came for `Loop { .. }`, `Pr { .. }` and
`Request { .. }`.

**The change.** With check mode from item 1, a record literal checked
against a named record type becomes that type, if the fields match. Keep
the error where the expected type is not known.

## 4. File paths in errors

**Done.** Every command names the entry file by the path it was given,
as `lib/app.hnd@98:21` or `lib/app.hnd:98:21`.

**The problem.** An error in the entry file names the file `input`:

```
[error]: unexpected ": "
     ╭──▶ input@98:21-98:22
```

An error in an imported file has its path (`lib/app.hnd@40:15`), so only
the entry file is affected. The hot window shows this error, and the user
must know which file is the entry.

**The change.** Name the entry file by the path given on the command line.

## 5. `Float` and a 64-bit `Int`

**Done.** `Float` is a 64-bit float, and `Int64` is a separate 64-bit
integer. A whole-number literal is an `Int` or an `Int64` from its use.

**The problem.** `1.5` does not parse, and `Int` is 32 bits:

```
let f = 1.5;
[error]: unexpected '5'
```

**Where it hurts.**

- **JSON:** `lib/json.hnd` keeps a fraction as text, in `Decimal "1.5"`.
  A large number, such as a GitHub id above 2^31, wraps with no error.
- **SQL:** a `sql` effect would send `numeric`, `float8` and `bigint`
  columns as text.
- **Times:** a Unix time in milliseconds does not fit in 32 bits.

**The change.** Add `Float` (WIT `f64`) and `Int64`, or make `Int` 64
bits (WIT `s64`). Add `show_float`, `parse_float` and the conversions.

## 6. `\u{...}` in string literals

**Done.** A string or character literal reads `\u{X}` to `\u{XXXXXX}`,
and refuses a surrogate or a value past `10FFFF`.

**The problem.** A string literal has no escape for a code point:

```
let from_number n = match from_code n with { Some c -> show_char c, None -> "\u{FFFD}" };
[error]: unexpected '\'
```

`lib/json.hnd` has the character itself in its source instead.

**The change.** Accept `\u{X}` to `\u{XXXXXX}` in string and character
literals. Refuse surrogates and values above `10FFFF`.

## 7. `take` and `drop` on arrays

**Done.** `take` and `drop` cut an array when the first operand is known
to be one there. When nothing says, it is a string, as before.

**The problem.** `take` and `drop` work only on strings:

```
let xs = take [1, 2, 3] 2;
[error]: cannot match String with Array<Int>
```

**The change.** Make `take` and `drop` work on arrays too, through a
class or two more builtins. `slice` already does the work.

## 8. A warning when a task's change reads the old state

**The problem.** A task's change must read the state from its argument.
This change uses `state` from the start of the task instead, so it undoes
any change that another task made while this one waited:

```
let load state =
  (
    perform fork { label: "list", task: \u ->
      (let prs = decode (perform run cmd); \s -> { ...state, prs: prs }) };
    state
  );
```

It compiles, and the bug shows only when two tasks end close together.

**The change.** A warning when a function that a task returns reads a
variable whose type is the task's state type, other than its own argument.
The checker knows both types at the `fork`.

## 9. Effect rows that say a task only reads

**The problem.** A task still waiting at a reload is lost, and `resume`
starts it again. That is safe for `gh pr view` or a `GET`, but a `POST`
run twice can make two of something. Today nothing stops a program from
forking a write as a plain task.

**The change.** Split the `wait` effect into reads and writes, and give
`fork` a task type whose effect row has no write operations. Then a write
needs `fork_write`, and the type checker proves that every plain task is
safe to start again. This needs effect rows on the task's function type to
be closed and checked at the `fork`.

## 10. Types and operations with the same WIT name

**Done.** A type with the WIT name of an operation or an effect gets
`-type` after it, such as `command-type`. The operation keeps its name.

**The problem.** A type and an operation that map to the same WIT name
clash:

```
lib/shell.hnd:26:3: command of shell and the type command are both command
in WIT, which keeps the types and the functions of an interface in one
namespace. Rename one of them
```

The type `Command` was in `lib/task.hnd`, and the operation `command` is in
`lib/shell.hnd`. The two files only meet in `lib/app.hnd`, so the error
comes far from both.

**The change.** Rename one of the two automatically in the WIT, such as
the type to `command-type`, when they clash. The host matches operations
by name, so keep the operation's name.

## 11. Recursive types across the boundary

**Done.** A type that mentions itself crosses as a pool of its nodes. See
`withNodes` and `boundaryTy` in `Compiler.Wasm.Abi`, and `poolFunctions`
in `Compiler.Wasm.Emit`.

```
type Tree = < Leaf: Int, Node: { left: Tree, right: Tree } >
```

```wit
type tree = s32;
record rec-left-right { left: tree, right: tree }
variant tree-node { leaf(s32), node(rec-left-right) }
send: func(v: tuple<tree, list<tree-node>>);
```

- A node has the same cases or fields as its type. Where the type holds
  one of these types, the node holds an `s32`: an index into that type's
  pool.
- A value crosses as a tuple: the value, with each such type in it as an
  index, then one list of nodes for each type it reaches. Two types that
  mention each other, or a tree that holds another tree, get one pool each.
- A node takes the next slot of its pool before its children do, so the
  root is the first node.
- A node is written straight into its slot. Its children can grow the pool
  and move it, so each write reads where the pool is again, and the value
  of a write that can grow a pool comes before its address.
- A pool starts as big as the biggest it was before, so a view the same
  size as the last one does not grow it.
- A node that comes back is read from its index. An index past the end of
  its pool traps.

**What it saved.** A tree of 87,381 nodes, sent to an import under V8,
median of seven frames:

| | Time |
| --- | --- |
| `flatten` by hand, then the copy of its array | 11.7 ms |
| The tree as a pool | 2.0 ms |

At 349,525 nodes it was 55.7 ms against 7.8 ms. Most of the old cost was
`flatten` itself: the copy of its array took 1.5 ms of the 11.7 ms.

Under wasmtime the gain was smaller, because there a GC allocation costs
much more than under V8. In the gui repo's `examples/stress/rows.hnd`, at
100,006 nodes, a step took 143.6 ms with `flatten`. It took 154.1 ms when
the program still copied the tree to give it String keys, and 118 ms when
each widget held its key's name and nothing was copied (item 12). Writing
each node straight into its pool, and not through a scratch node, changed
the copy out of the program by less than 1 ms.

**What does not cross.**

- A type that makes a new type each time it mentions itself, such as
  `Nested<a> = < Flat: a, Deeper: Nested<Array<a>> >`. Each type needs a
  pool, so it would need pools without end. See
  `test/cases/passing/a-type-that-makes-a-new-type-each-time-does-not-cross`.
- A named record that mentions itself, as the payload of a case. A case
  that carries a record holds the record's values after its tag, so there
  is no record value to put in the pool. A record written in the case, or
  a variant, crosses.

**What was there before.** A recursive type, such as a widget tree, could
not cross. `lib/ui.hnd` flattened each view into an array of nodes, where
each node named its children by index, and changed each key to a string.

## 12. A type parameter that holds nothing, across the boundary

**Done.** An imported operation may have type variables of its own when
each one is only an argument to a parameter that holds nothing: in
`type Widget<k> = < Text: String, Box: Array<Widget<k>> >`, `k` holds
nothing. Such an operation, `frame: Widget<k> -> Unit`, sends the same
thing whatever `k` is, so one import serves every `k`, and `Unit` goes in
for `k` in the WIT.

`phantoms` in `Compiler.Types` finds these parameters: each type starts
with all of them, and loses each one its body holds, until nothing
changes. A parameter passed on only to such a parameter, of the type
itself or another, holds nothing either.

The gui repo uses it for keys. Each widget holds its key's name, and `k`
only checks that the view and `update` agree on the keys. See
`test/cases/passing/a-type-parameter-nothing-holds-does-not-stop-an-import`.

## 13. A test finds an instance declared just above it

**Done.** A test that used a generic function at a type failed with
"there is no instance of Dec for K above here" when the test came right
after the instance. The same code worked as a program.

An instance's dictionary is made where the statement after the instance
starts. When that statement is a test, the dictionary starts where the
test starts, and `Compiler.Test` took only bindings that start before a
test. Now it takes those that start at the test too (`isAbove`): no
binding written in the file starts where a test starts. See
`test/cases/passing/a-test-right-after-an-instance-finds-it`.

## 14. Work the generated code did for nothing

**Done.** A profile of every bench program, and of snake, the egg and the
platformer run with no terminal, showed work that the code did and did not
need:

- `p == q` on two records of a known closed type called `$same`, which
  tested what each field was before it compared it. Now each field is
  compared the way its type says, and the first that differs ends it.
  `$same` also tests for an `i31` first now, and says that a value is
  equal to itself. In snake, `$same` was 20% of the time and is now gone
  from the profile. Snake runs 5000 frames in 250 ms, from 350 ms.
- A case that carries nothing, such as `Nil`, was a new array each time.
  Now the module builds one global for each such case when it starts.
- `match get xs i with { .. }` built a `Some` and took it apart at once.
  `$arrayElem` answers two values instead, the way `char_at` already did.
- A frame or closure that captured all of its block's environment, in
  order, built a copy of it. Now it takes the environment itself.
- A clause that never reads `k`, such as `found i k -> Some i`, captured
  the continuation anyway. `$Clause`'s `$inplace` is 2 for such a clause,
  and `$perform` passes no continuation.
- Not changed: `n % 7` and `n / 7` call `$remainder` and `$divide`, which
  test for 0. With a constant divisor as `i32.rem_s` and `i32.div_s`,
  `small-functions` ran 1.33x slower under V8, which inlines the helpers.
- `bench/programs/string-drop.hnd` said that each `drop` copies, but a
  `drop` is a view. Its time went to `s ++ repeat ..`, which copied the
  whole string on each step. It now builds the string at its end.

`just bench-against HEAD`, at the largest size: `closures` 0.92x, `state`
0.92x, `sort` 0.89x, `search` 0.96x, `state-held` 0.96x, `grid` 0.97x. The
others did not change. `fib` is 1.1x, with the same code for its own
functions: only the helpers changed, which moves how V8 compiles the
module. See the note at the top of `bench/run.mjs`.

In the platformer, about 40% of a frame is jco reading the scene out of
linear memory, most of it the `img` and `tint` strings of each sprite. In
Node, jco's `_debugLog` costs 10% to 14% in all three games, because it
reads `process.env` on each call. Neither is code this compiler makes.

## 15. The host owns the loop

**Done.** A program that answers a `Step` is driven by its host. `Step`
is built in, as `Option` is:

```
type Step<o, i, a> = < Done: a, Waiting: { out: o, resume: i -> Step<o, i, a> } >
```

The component exports `start` and `resume` in place of `run`:

- `start: func() -> option<o>` runs the program to its answer. `Waiting`
  keeps `resume` and gives the host `some(out)`. `Done` gives `none`.
- `resume: func(answer: i) -> option<o>` applies the `resume` kept to the
  host's answer, and answers the same way.

A program makes a `Step` with a handler. `gui`'s `hosted` turns the
`window` effect's `frame` into one:

```
handle app () with window {
  return a -> Done a,
  frame tree next -> Waiting { out: tree, resume: next }
}
```

So nothing about a program changes but its last line, and the type checker
says which loop it has. `Compiler.Wasm.Emit.stepEntry` reads the answer's
tag and fields, keeps `resume` in a global, and lowers an `Option` the
way `run` lowers an answer. Each `resume` takes the linear heap back to
where it was before the last answer, so a program can go round for ever.
An `o` or `i` that holds a type that mentions itself crosses as a pool,
with the option around the root.

What it is for:

- A host that cannot block, such as a browser, calls the program once for
  each batch of events.
- Between two calls no program code runs, so a host can drop the instance
  for a new build without an epoch interrupt.
- The host can call the program on any thread.

It is not faster. In `gui`'s headless iOS host, 2000 clicks on
`examples/minimal` take 133 to 138 ms either way, about 67 µs each. A
thread round trip is 2.8 µs of that.

Limits: an `i` of several words must be a list or a string, which memory
holds the way the parameters do; another shape is refused, and so is an
`i` that holds a type that mentions itself. One `resume` is kept at a
time. The tests can only make one call per `wasmtime run`, so they check
`start` and a `resume` with nothing kept; `gui`'s headless example calls
`resume` again and again.

An earlier version took `--yield <operation>`: the compiler parked the
continuation of an unhandled perform. The `Step` answer replaced it,
because the program says it and the type checker checks it.

## 16. A function in a named type keeps its effects

**Done.** The checker lost the effects of a function that a named type
holds: a type alias, a record field, a variant case, or an operation's
argument, such as the task given to `fork`. Each one type checked, and the
program performed an effect that nothing served. `unfold` gave each arrow
of a named type a fresh row each time it opened the type.

Now each arrow position in a declaration is a parameter of the type that
nobody writes: a hidden row (`Compiler.Types.Layout`).

- An arrow takes the next hidden row. A name inside the body takes that
  name's hidden rows, so they become hidden rows of the outer type too.
- Types that mention each other, such as `gui`'s `Step` and `Waiting`, are
  one group with one list of hidden rows. A name of the group passes the
  whole list on, which keeps it finite.
- An effect's operations get hidden rows in the same way. They go into the
  label's arguments beside the effect's own parameters, so a perform and
  its clause agree on them.
- A `TypeRow` holds a hidden row where a type goes. It comes after the
  arguments a program writes. Messages and the boundary leave it off.

Each arrow has its own row, not one row for the whole type. In `gui`,
`fork` takes `Unit -> (s -> s)`: the task waits, and the change it gives
is applied outside the `wait` handler. One row would give the change the
task's effects, and every program would import `wait`.

Rows in a label's arguments needed three fixes that nothing met before:

- The occurs check for a row looks inside a label's arguments.
- A scheme quantifies the row variables inside a label's arguments
  (`rowVarsInOrder`), or every use of a function shares them.
- The side condition in `unifyRow` fires only when the rewrite grew the
  tail that both rows share. Unifying a label's arguments can solve the
  tail without any recursion.

The fix found a real bug in `gui`: `serve_process` gave back a `Step`
whose `resume` ran outside its `process` handler. The checker now refuses
that with "cannot build an infinite effect row", and the message names
the effect: a function that `tasks` is given would perform `tasks`. See
`test/cases/failing/an-operation-given-a-function-that-performs-it` and
the cases named `...-keeps-its-effects`.

## 17. A file two imports away sees every export

A file may lose names that it imports from a file one step further away.
This happens when that file has a top-level binding that is an
application, not a value. The binding is not generalised, and each name
after it in that file is "not in scope" in the file at the top. The file
in the middle checks with no error.

```
-- c.hnd
let pair x = [x, x];
export let ys = pair 1;
export let after u = 2;

-- b.hnd
import "./c.hnd" (after);
export let both u = after ();

-- main.hnd
import "./b.hnd" (both);
both ()
```

`compiler --run main.hnd` gives:

```
[error]: the variable after#f538af6c765f8349 is not in scope
     ╭──▶ b.hnd@2:21-2:26
```

`--check b.hnd` gives no error. The same three files with
`export let ys = [1, 1];` run and print `2`. With
`export let ys u = pair 1;` they also run. `HANDLER_CACHE=off` gives the
same error, so the cache does not cause it.

`sean` met this in `court_model`. Its rooms had `leave_old_judge = [action
...]`, `shiny_man = patient ...`, and `treatment_room = Place { things:
append ... }`. The workaround made each one a function of `u`.

Found with `3cf36ae`. The local build of `main` (near `0b13b19`) gives the same error.

## 18. One function argument, run inside and outside its handler

A function that takes an argument which performs an effect cannot run
that argument both under a new handler for the effect and outside it. The
program is correct, and the checker refuses it.

```
effect ask { get: Unit -> Int }

let quiet rule = handle rule () with ask { return x -> x, get u k -> k 0 };

let both rule = quiet rule + rule ();

handle both (\u -> perform get () + 1) with ask { return x -> x, get u k -> k 10 }
```

```
[error]: cannot build an infinite effect row: e would have to be {ask, e}, which holds e again
     ╭──▶ main.hnd@5:17-5:37
```

`rule` is bound by a lambda, so it has one type. `quiet rule` makes the
row of `rule` equal to `{ask | e}`, where `e` is the row of `both`. The
call `rule ()` makes it equal to `e`. With `both rule = quiet rule` alone,
the program runs and prints `1`.

`sean` met this in its engine. `act` ran a thing's rules, and `able` ran
the same rules under extra handlers, to see if a verb would do something.
The workaround is a new `world` operation, `could`. `act` performs it, and
the clause in `play` calls `able`. The two uses are then under different
handlers, and the rows do not meet.

Two ways to fix it:

- A parameter that is used at two rows gets a type that is general in its
  row. This needs a signature with a `forall`, or a rule for higher rank.
- A `mask` form, as in Koka, lets the call `rule ()` skip one `ask`
  handler. The two uses then agree on one row.

Found with `3cf36ae`. The local build of `main` (near `0b13b19`) gives the same error.

## Already fixed

These problems came up earlier and are fixed in `3cecf12`:

- `push` and `++` copied the whole array or string. `flatten` took 5.1 s
  for 50,000 nodes; it now takes 35 ms.
- A string had no fast index by character, and a character was a string.
  `char_at`, `Char` and `from_code` fixed both, and made the JSON parser
  possible.
