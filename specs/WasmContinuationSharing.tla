----------------------- MODULE WasmContinuationSharing -----------------------
(*
 * TLA+ model of handler/src/Compiler/Wasm/Runtime.hs:
 *   - $Mark { state, shared }
 *   - $capture(k, m): walks marks from nearest(k) down to m, setting shared := 1
 *   - $relink(cont, tail, replace, state):
 *       fast-path (replace = 0 /\ tail = mark.next): shares cont.head directly
 *       slow-path: copies frames from bottom up with shared := 0 on every copied mark
 *   - $hold(effect, v, next, k):
 *       if target mark has shared = 0: mutates mark.state := next IN PLACE
 *       else: copies frames down to mark via $relink with replace = 1, next
 *
 * Key question checked by TLC:
 *   Does mutating $Mark.$state in place when $shared = 0 EVER corrupt the
 *   observed state of any live captured continuation (multi-shot resume)?
 *
 * Toggle constant:
 *   FixMarkSharedOnCapture = TRUE  => faithful model of current Runtime.hs
 *   FixMarkSharedOnCapture = FALSE => sanity-check mutant: omit setting shared=1
 *                                     in $capture (proves the invariant has teeth)
 *)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    MaxMarks,                   \* Max allocated mark IDs (e.g. 4)
    Effects,                    \* Effect IDs, e.g. {1, 2}
    States,                     \* Possible handler state values, e.g. {1, 2}
    MaxConts,                   \* Max captured continuations kept alive (e.g. 2)
    FixMarkSharedOnCapture      \* TRUE = current Runtime.hs, FALSE = mutant without $capture marking

ASSUME MaxMarks \in Nat /\ MaxMarks >= 2

MarkIds == 1..MaxMarks

VARIABLES
    \* Next fresh mark ID to allocate
    nextId,
    \* Heap of allocated marks: [id -> [effect, state, shared]]
    marks,
    \* Active continuation stack: sequence of MarkIds (index 1 = top / innermost)
    active,
    \* Set of live captured continuations, each a record:
    \*   [stack |-> Seq(MarkIds), snap |-> [i \in 1..Len(stack) |-> expected state at capture]]
    \* (A captured continuation's logical semantics is immutable: its mark states
    \*  must remain equal to what they were at the instant it was captured!)
    conts,
    \* Fault flag: set if any captured continuation's mark state ever diverges from its snapshot
    corrupted

vars == <<nextId, marks, active, conts, corrupted>>

TypeOK ==
    /\ nextId \in 1..(MaxMarks + 1)
    /\ DOMAIN marks = 1..(nextId - 1)
    /\ \A i \in 1..Len(active) : active[i] \in DOMAIN marks
    /\ corrupted \in BOOLEAN

Init ==
    /\ nextId = 1
    /\ marks = [id \in {} |-> [effect |-> 1, state |-> 1, shared |-> FALSE]]
    /\ active = <<>>
    /\ conts = {}
    /\ corrupted = FALSE

\* Helper: find index of innermost mark in stack `s` matching effect `e` (0 if none)
FindEffect(s, e) ==
    LET idxs == {i \in 1..Len(s) : marks[s[i]].effect = e} IN
    IF idxs = {} THEN 0 ELSE CHOOSE i \in idxs : \A j \in idxs : i <= j

\* Helper: check if every captured continuation still sees its exact captured states
AllContsIntact(m) ==
    \A c \in conts :
        \A i \in 1..Len(c.stack) :
            m[c.stack[i]].state = c.snap[i]

\* Push a new handler mark onto the active stack (BMark)
PushMark(e, st) ==
    /\ nextId <= MaxMarks
    /\ LET id == nextId IN
       /\ nextId' = nextId + 1
       /\ marks' = [x \in DOMAIN marks \cup {id} |->
                      IF x = id THEN [effect |-> e, state |-> st, shared |-> FALSE]
                      ELSE marks[x]]
       /\ active' = <<id>> \o active
       /\ UNCHANGED <<conts, corrupted>>

\* Pop the top mark (normal return through return clause)
PopMark ==
    /\ Len(active) > 0
    /\ active' = Tail(active)
    /\ UNCHANGED <<nextId, marks, conts, corrupted>>

\* Capture continuation down to innermost mark for effect `e` ($perform with $inplace = 0)
\* Marks every mark in captured prefix [1..idx] as shared = TRUE (when FixMarkSharedOnCapture = TRUE)
Capture(e) ==
    /\ Cardinality(conts) < MaxConts
    /\ LET idx == FindEffect(active, e) IN
       /\ idx > 0
       /\ LET prefix == SubSeq(active, 1, idx)
              rest   == SubSeq(active, idx + 1, Len(active))
              prefixSet == {prefix[i] : i \in 1..Len(prefix)}
              newMarks ==
                  IF FixMarkSharedOnCapture THEN
                      [id \in DOMAIN marks |->
                          IF id \in prefixSet
                          THEN [marks[id] EXCEPT !.shared = TRUE]
                          ELSE marks[id]]
                  ELSE marks
              snap == [i \in 1..Len(prefix) |-> newMarks[prefix[i]].state]
          IN
          /\ marks' = newMarks
          /\ active' = rest
          /\ conts' = conts \cup {[stack |-> prefix, snap |-> snap]}
          /\ UNCHANGED <<nextId, corrupted>>

\* Resume a captured continuation via $relink(c, active, replace=0) (fast-path sharing
\* when tail matches, or copying onto active with shared := FALSE on copies)
ResumeShared(c) ==
    /\ c \in conts
    /\ Len(active) + Len(c.stack) <= MaxMarks
    \* Fast path: share frames directly (pushing c.stack onto active, keeping existing MarkIds)
    /\ active' = c.stack \o active
    /\ UNCHANGED <<nextId, marks, conts, corrupted>>

ResumeCopy(c, replace, newSt) ==
    /\ c \in conts
    /\ LET k == Len(c.stack) IN
       /\ nextId + k - 1 <= MaxMarks
       /\ LET newIds == [i \in 1..k |-> nextId + i - 1]
              newMarks == [id \in DOMAIN marks \cup {newIds[i] : i \in 1..k} |->
                              IF id \in DOMAIN marks THEN marks[id]
                              ELSE LET i == id - nextId + 1
                                       orig == marks[c.stack[i]] IN
                                   [effect |-> orig.effect,
                                    state  |-> IF replace /\ i = k THEN newSt ELSE orig.state,
                                    shared |-> FALSE]]
              newPrefix == [i \in 1..k |-> newIds[i]]
          IN
          /\ nextId' = nextId + k
          /\ marks' = newMarks
          /\ active' = newPrefix \o active
          /\ UNCHANGED <<conts, corrupted>>

\* $hold(e, v, nextSt, k): in-place state update on innermost mark for effect `e`
\*   - If mark.shared = FALSE: mutate mark.state := nextSt IN PLACE!
\*   - If mark.shared = TRUE:  copy prefix [1..idx] with shared := FALSE and bottom mark.state := nextSt
HoldInPlace(e, nextSt) ==
    /\ LET idx == FindEffect(active, e) IN
       /\ idx > 0
       /\ LET mId == active[idx] IN
          IF ~marks[mId].shared THEN
              \* In-place mutation!
              LET newMarks == [marks EXCEPT ![mId].state = nextSt] IN
              /\ marks' = newMarks
              /\ corrupted' = (corrupted \/ ~AllContsIntact(newMarks))
              /\ UNCHANGED <<nextId, active, conts>>
          ELSE
              \* Shared: copy frames [1..idx] with shared := FALSE, replacing mId's state
              /\ nextId + idx - 1 <= MaxMarks
              /\ LET newIds == [i \in 1..idx |-> nextId + i - 1]
                     newMarks == [id \in DOMAIN marks \cup {newIds[i] : i \in 1..idx} |->
                                     IF id \in DOMAIN marks THEN marks[id]
                                     ELSE LET i == id - nextId + 1
                                              orig == marks[active[i]] IN
                                          [effect |-> orig.effect,
                                           state  |-> IF i = idx THEN nextSt ELSE orig.state,
                                           shared |-> FALSE]]
                     newPrefix == [i \in 1..idx |-> newIds[i]]
                     rest == SubSeq(active, idx + 1, Len(active))
                 IN
                 /\ nextId' = nextId + idx
                 /\ marks' = newMarks
                 /\ active' = newPrefix \o rest
                 /\ corrupted' = (corrupted \/ ~AllContsIntact(newMarks))
                 /\ UNCHANGED conts

Next ==
    \/ \E e \in Effects, st \in States : PushMark(e, st)
    \/ PopMark
    \/ \E e \in Effects : Capture(e)
    \/ \E c \in conts : ResumeShared(c)
    \/ \E c \in conts, replace \in BOOLEAN, st \in States : ResumeCopy(c, replace, st)
    \/ \E e \in Effects, st \in States : HoldInPlace(e, st)

Spec == Init /\ [][Next]_vars

(* ---- Invariants ---- *)
\* 1. Every mark inside any live captured continuation is marked shared = TRUE.
CapturedMarksAreShared ==
    \A c \in conts :
        \A i \in 1..Len(c.stack) :
            marks[c.stack[i]].shared = TRUE

\* 2. No in-place $hold mutation ever alters the state seen by a captured continuation.
NoCapturedStateCorruption == ~corrupted

Safety == NoCapturedStateCorruption /\ CapturedMarksAreShared

=============================================================================
