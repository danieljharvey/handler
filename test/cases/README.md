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

## What is not a case file

Three things a source file cannot show stay in Haskell:

- the shape of the tree the parser builds, in `test/ParserSpec.hs`;
- the spans it records, in the same file;
- unification, in `test/UnifySpec.hs`, because nothing calls it yet.
