# Case files

A case is a directory with an input file and the result it must produce.
Adding a case needs no Haskell and no recompilation.

```
test/cases/passing/<name>/input.hnd    the program
test/cases/passing/<name>/output.txt   what it evaluates to

test/cases/failing/<name>/input.hnd    the program
test/cases/failing/<name>/error.txt    the error it must give
```

## Add a case

1. Write `input.hnd`. A program is the effect declarations, then one
   expression.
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

The typechecker cases under `failing/type-*` work this way. Their line and
column numbers are a guess at where phase 2 will point. Read each diff and
re-record it when the typechecker lands.

## What is not a case file

Three things a source file cannot show stay in Haskell:

- the shape of the tree the parser builds, in `test/ParserSpec.hs`;
- the spans it records, in the same file;
- unification, in `test/UnifySpec.hs`, because nothing calls it yet.

## Cases that change when the typechecker lands

Three cases give a runtime error today that becomes a type error in phase 2:
`apply-a-non-function`, `variable-not-in-scope` and
`no-handler-for-the-operation`. The program is rejected either way, so they
are not pending. Re-record them when the message changes.
