------------------------- MODULE StepHeapLifecycle -------------------------
(*
 * TLA+ model of handler/src/Compiler/Wasm/Emit.hs (stepEntry + host import)
 * and handler/src/Compiler/Wasm/Host.hs (cabi_realloc bump heap):
 *
 *   - Linear memory bump heap: $heap starts at 1024; $outMark starts at 0.
 *   - start():
 *       (when FixResetHeapOnStart = TRUE: resets $heap := 1024)
 *       runs body (may call host imports; each import saves local $mark=$heap,
 *       allocates args/result, restores $heap=$mark), then leaving:
 *         sets $resume (non-null if Waiting, null if Done)
 *         sets $outMark := $heap
 *         lowerAnswer allocates output in [$outMark .. $heap)
 *   - host prepares next resume(arg):
 *       if arg is string/list/spilled, host calls cabi_realloc -> allocates
 *       input in [$heap .. $heap + inSize), advancing $heap
 *   - resume(arg):
 *       if $resume = null -> TRAP
 *       lifted := read arg from linear memory (now in GC heap)
 *       $heap := $outMark      <-- rewinds BOTH previous output AND host input!
 *       runs $apply($resume, lifted) (may call host imports)
 *       leaving: sets $resume, $outMark := $heap, lowerAnswer
 *
 * Toggle constants:
 *   AllowRestart = FALSE        => single start() -> resume()* host protocol
 *   AllowRestart = TRUE         => host reuses the Wasm instance by calling start() again
 *   FixResetHeapOnStart = FALSE => pre-fix Emit.hs (leaks heap on restart)
 *   FixResetHeapOnStart = TRUE  => fixed Emit.hs ((global.set $heap (i32.const 1024)) in start)
 *)
EXTENDS Naturals, TLC

CONSTANTS
    HeapBase,           \* 1024 (modeled as 10 for small state space)
    MaxAlloc,           \* Max allocation unit size per step (e.g. 2)
    MaxSteps,           \* Max host resume cycles to explore (e.g. 4)
    AllowRestart,       \* FALSE = single-start host, TRUE = host may re-call start()
    FixResetHeapOnStart \* FALSE = pre-fix stepEntry, TRUE = reset $heap := HeapBase in start()

VARIABLES
    phase,              \* "init" | "in_start" | "waiting_host" | "host_alloced" | "in_resume" | "done" | "trapped"
    heap,               \* Current $heap pointer
    outMark,            \* Current $outMark global (initially 0 in Emit.hs)
    resumeNonNull,      \* Whether $resume global is non-null
    outRange,           \* [lo, hi] of last lowered output in linear memory (or <<0,0>>)
    inRange,            \* [lo, hi] of host-allocated input via cabi_realloc (or <<0,0>>)
    steps,              \* Number of completed transitions
    outputClobbered,    \* Did anything overwrite unread outRange?
    inputClobbered      \* Did anything overwrite unlifted inRange?

vars == <<phase, heap, outMark, resumeNonNull, outRange, inRange, steps,
          outputClobbered, inputClobbered>>

TypeOK ==
    /\ phase \in {"init", "in_start", "waiting_host", "host_alloced",
                  "in_resume", "done", "trapped"}
    /\ heap \in Nat
    /\ outMark \in Nat
    /\ resumeNonNull \in BOOLEAN
    /\ steps \in 0..MaxSteps
    /\ outputClobbered \in BOOLEAN
    /\ inputClobbered \in BOOLEAN

Init ==
    /\ phase = "init"
    /\ heap = HeapBase
    /\ outMark = 0
    /\ resumeNonNull = FALSE
    /\ outRange = <<0, 0>>
    /\ inRange = <<0, 0>>
    /\ steps = 0
    /\ outputClobbered = FALSE
    /\ inputClobbered = FALSE

Overlaps(r1, r2) ==
    /\ r1[1] < r1[2]
    /\ r2[1] < r2[2]
    /\ r1[1] < r2[2]
    /\ r2[1] < r1[2]

\* Host calls start()
StartBegin ==
    /\ (phase = "init" \/ (AllowRestart /\ phase \in {"done", "waiting_host"}))
    /\ heap' = IF FixResetHeapOnStart THEN HeapBase ELSE heap
    /\ outRange' = <<0, 0>>
    /\ inRange' = <<0, 0>>
    /\ phase' = "in_start"
    /\ UNCHANGED <<outMark, resumeNonNull, steps, outputClobbered, inputClobbered>>

\* Program performs a host import during start() or resume():
\* saves local $mark = $heap, allocates sz, then restores $heap = $mark
ImportCall(sz) ==
    /\ phase \in {"in_start", "in_resume"}
    /\ sz \in 1..MaxAlloc
    /\ UNCHANGED vars

\* Program finishes start() or resume() and executes `leaving`:
\*   sets $resume, sets $outMark := $heap, lowers output allocating outSz bytes
Leaving(isWaiting, outSz) ==
    /\ phase \in {"in_start", "in_resume"}
    /\ steps < MaxSteps
    /\ outSz \in 0..MaxAlloc
    /\ outMark' = heap
    /\ heap' = heap + outSz
    /\ outRange' = <<heap, heap + outSz>>
    /\ resumeNonNull' = isWaiting
    /\ phase' = IF isWaiting THEN "waiting_host" ELSE "done"
    /\ steps' = steps + 1
    /\ UNCHANGED <<inRange, outputClobbered, inputClobbered>>

\* Host reads output, then calls cabi_realloc to write next resume() argument
HostAllocInput(inSz) ==
    /\ phase = "waiting_host"
    /\ inSz \in 0..MaxAlloc
    /\ LET newIn == <<heap, heap + inSz>> IN
       /\ outputClobbered' = (outputClobbered \/ Overlaps(outRange, newIn))
       /\ inRange' = newIn
       /\ heap' = heap + inSz
       /\ phase' = "host_alloced"
    /\ UNCHANGED <<outMark, resumeNonNull, outRange, steps, inputClobbered>>

\* Host calls resume(arg)
ResumeCall ==
    /\ phase = "host_alloced"
    /\ IF ~resumeNonNull THEN
           /\ phase' = "trapped"
           /\ UNCHANGED <<heap, outMark, resumeNonNull, outRange, inRange, steps,
                          outputClobbered, inputClobbered>>
       ELSE
           /\ inputClobbered' = (inputClobbered \/ (inRange[2] > heap))
           /\ heap' = outMark
           /\ outRange' = <<0, 0>>
           /\ inRange' = <<0, 0>>
           /\ phase' = "in_resume"
           /\ UNCHANGED <<outMark, resumeNonNull, steps, outputClobbered>>

Next ==
    \/ StartBegin
    \/ \E sz \in 1..MaxAlloc : ImportCall(sz)
    \/ \E w \in BOOLEAN, sz \in 0..MaxAlloc : Leaving(w, sz)
    \/ \E sz \in 0..MaxAlloc : HostAllocInput(sz)
    \/ ResumeCall

Spec == Init /\ [][Next]_vars

(* ---- Invariants ---- *)
HeapNeverUnderflows == heap >= HeapBase
HeapBounded         == heap <= HeapBase + 2 * MaxAlloc
NoClobber           == ~outputClobbered /\ ~inputClobbered
NoTrap              == phase # "trapped"

Safety == HeapNeverUnderflows /\ HeapBounded /\ NoClobber /\ NoTrap

=============================================================================
