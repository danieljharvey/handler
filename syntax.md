# Syntax review

A review of the surface syntax, from December 2026. The syntax grew one
rule at a time, and most of the problems below come from rules that each
made sense alone and were never compared. Each claim was checked by running
a small program through `compiler --run`.

Done: declarations no longer end in `;`, a file holds only declarations,
and only `main` or a function may perform at the top of a file. See "A file
holds only declarations" in `ROADMAP.md`.

## What works

- Each separator has one job. `;` separates statements, `,` separates
  everything else, `:` connects a label to what it holds, and `=` binds a
  name.
- Comparisons do not chain, and `&&` and `||` stop early.
- The pattern syntax is regular, and the compiler checks that every case is
  covered.

## Problems, worst first

**1. The `:` after a name has two meanings.** In
`let add x y: Int -> Int -> Int = x + y`, the type is for `add`, but it
reads as the type of `y`. In `\x: Int -> x + 1`, the text reads like the
type `Int -> x`. A fix is to type each parameter and the result,
`let add (x: Int) (y: Int): Int = ...`, or to put the signature on its own
line.

**2. Brackets change what an arrow means.** There is no automatic currying,
so `Int -> Int -> Int` takes two arguments and `Int -> (Int -> Int)` takes
one. In most languages the two are the same type. This does not reopen the
2026-12-16 arity decision, only its spelling. `(Int, Int) -> Int` or
`Int, Int -> Int` would show the arity.

**3. The parse depends on the declarations.** `Nil x` is two things or one,
depending on whether `Nil` carries a value. The editor grammar cannot know
that, so it parses differently from the compiler. A case also takes one
atom while a function takes all its arguments, so `Wrap g 3` fails but
`f g 3` works.

**4. Some built-ins are keywords and others are not.** `not`, `length`,
`take` and `drop` are keywords. `size`, `push`, `char_at` and `show` are
ordinary names. `apply length "abc"` parses as `apply (length "abc")` and
fails with "this function takes 2 arguments, and 1 is given". Nothing in
that message points to the keyword.

**5. Blocks follow two rules.** A match arm or a handler clause takes a
block with no brackets. A `let` body, a `then` branch or a `test` body needs
`( ... )`. So `let f x = let y = x + 1; y * 2` fails with "a let needs
brackets here", and the examples are full of `= (` … `)`.

**6. The capital-letter rule does not cover everything.** Types, classes and
cases start with a capital letter, but effects must be lower case:
`effect Log { ... }` fails with "unexpected 'L'". Operations are global
names (`perform fail`), so two effects cannot both have an operation with
the same name.

**7. `<` `>` has three jobs.** It holds type arguments (`List<Int>`),
variant types (`< North, South >`) and comparisons. `Pair<< A, B >>`
parses, but it is hard to read.

## Smaller items

- An instance method must take a parameter, so a class cannot have a
  constant method.
- In a handler that holds state, `k` takes two arguments, but the clause
  does not show this.
- `perform` takes exactly one atom, so an operation with no input needs
  `perform op ()`.
- The import kind for an operation is `perform`, but the other kinds
  (`type`, `effect`, `let`) name what is declared.
- `f 5 -1` is `(f 5) - 1`, as in Haskell. The editor grammar lexes `-1` as
  one integer, so the two parsers can disagree there.

## Order

Fix 1, 2 and 5 first: those forms are on almost every line, and each fix is
a decision about how code is written, not about the compiler. Items 3 and 4
also cause the error messages that are hardest to understand.
