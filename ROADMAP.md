# Roadmap: effects to WasmGC

Seven phases from the current CEK interpreter to a WASM component. Every
uncaught effect becomes a component import.

The numbers are a real dependency order, not a preference. Each phase needs
the one before it.

```
Expr  ->  Typed  ->  Core  ->  Machine  ->  core.wasm  ->  component.wasm
have       P2        P3         P4           P5             P6
```

## Where the code is today

| Area | State |
| --- | --- |
| Semantics | **Deep** handlers. `splitAtHandler` keeps the `FMark` in `captured`, so a resume reinstalls it. |
| Continuations | **Multi-shot**. `VCont` holds a persistent `[Frame]`. Nothing invalidates it. |
| Host effects | `Blocked` already models them. `stepsPrintWriter` resumes once and returns once. |
| Types | None. `Effect` is a bare `String`. `hParam` carries no type. |
| Arithmetic | None. `LInt` exists but no operator consumes it. |
| Names | `Env` is a runtime `Map`. No free-variable analysis exists. |

## Phase 0 — settle three semantics questions

Each one changes the typing rules. Decide before you write them, not after.

**Deep or shallow handlers. Settled: deep.** `splitAtHandler` now keeps the
`FMark` in `captured`, so a resume reinstalls the handler.

Under the old shallow rule the handler was consumed by the first `perform`.
Two reads in a row could not reach the same handler, and the second one
escaped to the host. Shallow handlers do buy one idiom, serving each operation
with a different handler, but that idiom needs recursion and the language has
none.

**Arithmetic.** Add integer primitives. The typechecker needs base types that
do something, and no test program can compute a number today.

**Immutability.** Multi-shot resume is sound only because `Kont` is a
persistent list. Never add mutable closure state. Write this down as a rule
now.

Ships: the same interpreter, with `+` and a decision recorded in the repo.

## Phase 1 — effect signatures

A prerequisite of the typechecker, not a follow-on. `perform read ()` cannot
know its result type.

Add a declaration form and a program node that holds declarations plus one
expression.

```
effect print : int -> unit
effect read  : unit -> int

handle perform print (perform read ()) with print x k -> k ()
```

This one addition serves three later phases. It types `Perform`, it names the
boundary types, and it becomes the WIT world in phase 6.

**Effect labels must be unique. No overloading.** Two effects both named
`print` would force the handler search to compare types at runtime. That
undoes erasure and costs you the `i32` tag comparison in phase 5. A WIT world
cannot hold two imports of the same name either, so the boundary forces the
rule anyway. If you later want one `print` over several types, use a sum type
or a `show` effect.

Ships: parser and AST changes, with tests in `test/TestMain.hs`.

## Phase 2 — the typechecker

Your next port of call. It also produces the import list for phase 6, at no
extra cost.

Types are `Int`, `Unit`, and an arrow that carries an effect row:
`a -{row}-> b`. A row is a set of effect labels plus a tail variable. Use
Hindley-Milner inference with row unification, in the style of Leijen's scoped
labels.

- `Perform e a` looks up the signature and adds `e` to the current row.
- `Handle body h` requires row `{eff | r}` on the body and produces row `r`.
- `Lambda` moves the body row onto the arrow. `App` absorbs it back.
- Every effect in the entry point's row must be monomorphic. A polymorphic
  effect cannot be an import, because the host cannot make a value of unknown
  type. `effect fail : forall a. unit -> a` must be handled inside the
  program.

**The payoff.** The effect row of the top-level expression is exactly the set
of uncaught effects. That set is your WIT import list. You get it for free.

Ships: `src/Typecheck.hs`, plus accept and reject tests.

## Phase 3 — Core IR and the oracle

Build the safety net here, before the pass that can break everything.

Desugar `Expr` into a small explicit `Core`. Resolve names to unique
identifiers. Compute the free-variable set of each lambda.

Then write a Core interpreter and test it against `Compiler.steps` on a shared
corpus of programs. Keep `steps` forever as the reference. Every later stage
must agree with it.

Ships: `src/Core.hs`, `src/Desugar.hs`, and a differential test harness.

## Phase 4 — closure conversion, lifting, defunctionalised CPS

The largest phase and the main risk. Nothing here touches WASM.

Three passes, in this order:

1. **Closure conversion.** A lambda becomes `MkClosure code_id [free vars]`.
   The environment layout is fixed at compile time, so the runtime `Map`
   disappears.
2. **Lambda lifting.** Every code block moves to a flat top-level list.
3. **CPS and defunctionalisation.** Each continuation point becomes a frame
   variant, generated per program rather than the fixed five you have now.

The output is the machine you already wrote, specialised to one program.
Interpret it in Haskell and run it against the phase 3 oracle. Do not move on
until they agree.

Ships: a defunctionalised machine that passes the same corpus as `steps`.

## Phase 5 — WasmGC backend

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

- `Kont` is a nullable linked list of `$Frame`. Multi-shot resume copies one
  pointer, because the list is never mutated.
- Dispatch with `return_call_ref` so the machine loop does not grow the stack.
- Check current engine support for both WasmGC and tail calls before you
  commit.

Ships: a core module that runs the corpus under `wasmtime`.

## Phase 6 — component and WIT

The phase 2 effect row and the phase 1 signatures meet here.

Generate the world from the uncaught effects of the entry point.

```wit
world program {
  import print: func(v: s32);
  import read:  func() -> s32;
  export run:   func() -> s32;
}
```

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

Ships: a component that a JavaScript or `wasmtime` host can run.

## Risk

Risk sits in phase 4. Phases 5 and 6 are transcription once the machine is
correct. Spend the effort on the phase 3 oracle, because it is the only thing
that will tell you the CPS pass is wrong.

Not covered: optimisation, runtime error reporting, source positions in
diagnostics, and any effect payload larger than an integer.
