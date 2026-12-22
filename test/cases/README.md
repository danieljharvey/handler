# Case files

A case is a directory with an input file and the result it must produce.
Adding a case needs no Haskell and no recompilation.

```
test/cases/passing/<name>/input.hnd    the program
test/cases/passing/<name>/output.txt   what it evaluates to
test/cases/passing/<name>/world.wit    the WIT world it compiles to

test/cases/failing/<name>/input.hnd    the program
test/cases/failing/<name>/error.txt    the error it must give
```

Any other `.hnd` file in a case's directory, or below it, is a file
`input.hnd` may import, by a path relative to the file that imports it. A
build starts from `input.hnd` and reads the others only through imports.

`world.wit` is the effect row of the entry point, written as a world, plus
what the program answers with. An effect the program handles itself does not
appear in it. If the answer is something the boundary cannot carry, the file
records the refusal instead, and the WasmGC machines are left out of that
case. `just accept` records it like any other file.

## Add a case

1. Write `input.hnd`. A program is its declarations, and binds `main`,
   which is what it runs.
2. Run `just accept`. It records the missing file.
3. Read what it recorded. Commit it only if it is correct.

A case with no recorded file fails. `just accept` is the only thing that
writes one, so nothing is recorded by accident.

## The output format

`output.txt` holds one line per line the host printed, each prefixed with
`print:`, then the value of the whole program on the last line.

```
print: 42
()
```

A record prints with its fields in label order, the way WIT writes one, so
all four machines compare with nothing to normalise.

```
{x: 1, y: 20}
```

A printed string prints its own text, not the way it is written in source.

```
print: hello, world
()
```

`error.txt` holds the rendered error, the same text a user sees.

```
input:3:1: the handler for console has no clause for read_int
```

## A case the compiler cannot serve yet

Put a `PENDING` file in the case directory. Write in it why the case waits.

A pending case must fail. It passes the suite by failing, and the report
names it `<name> (pending)`. The moment it produces what its recorded file
says, the test fails and tells you to delete the `PENDING` file.

`just accept` never writes the recorded file of a pending case. That file is
written by hand, before the code to meet it exists, so nothing may overwrite
it.

No case is pending today.

## What is not a case file

Three things a source file cannot show stay in Haskell:

- the shape of the tree the parser builds, in `test/ParserSpec.hs`;
- the spans it records, in the same file;
- unification, in `test/UnifySpec.hs`, because nothing calls it yet.

## Where to start reading

Four cases show what the effect system is for. Each one is a classic monad
written as a handler.

| Case | What it needs |
| --- | --- |
| `passing/handle-perform` | reader: one resume |
| `passing/early-exit-without-a-resume` | either: no resume |
| `passing/writer-folded-by-the-handler` | writer: resume, then fold |
| `passing/state-through-the-answer-type` | state: the return clause changes the answer type |
| `passing/multi-shot-resume` | the list monad: two resumes from one clause |

Those five are the shapes a language with no record type can reach. A record
lets a handler answer with more than one thing, which is what most of them
were really after:

| Case | What the record adds |
| --- | --- |
| `passing/writer-returns-value-and-log` | the body's answer as well as what it said |
| `passing/state-returns-value-and-state` | the answer and the last state |
| `passing/either-finds-an-answer` | a tag beside the value, instead of a default |
| `passing/either-with-a-real-variant` | a variant, so the wrong case cannot be read at all |
| `passing/operation-carries-two-things` | an operation takes one argument, so a record is how it takes two |
| `passing/search-reports-count-and-best` | multi-shot resume folding two answers into one |

## What a case runs

`Compiler.Run.run` parses the source, typechecks it, then evaluates it with a
host handler for `print`. A case therefore covers all three, and an error
from any of them lands in `error.txt`.

Every case runs on four machines: the reference, `Compiler.steps`; the same
program lowered to Core; the same program lowered again to the
defunctionalised machine; and that machine written out as WasmGC and run
under `wasmtime`. All four must give the same answer. A disagreement
is reported in place of the answer, so no recorded file can match it and the
case fails:

```
the machines disagree.
reference:
  3628800
core:
  3628800
machine:
  6235301
```

The WasmGC machine needs `wasm-tools` and `wasmtime` from `flake.nix`, so run
`just test` inside `nix develop`. Outside it, the suite says so once and
leaves that machine out.

The first machine that differs names the pass at fault. So adding a case adds
two differential tests as well, for free, whether the case passes or fails.

A passing case is also put through two more checks. `test/MachineSpec.hs`
lowers it and checks that every offset in the defunctionalised code is in
range. `test/ComponentSpec.hs` builds it into a WebAssembly component, checks the
component conforms to `world.wit` with `wasm-tools component targets`, and
runs it.
