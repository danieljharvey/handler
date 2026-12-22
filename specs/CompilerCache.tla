--------------------------- MODULE CompilerCache ---------------------------
(*
 * TLA+ model of handler/src/Compiler/Cache.hs:
 *   - lookupCache: open+read(key), then setModificationTime(key, now)
 *   - storeCache:  openBinaryTempFile("writing"), write, rename(tmp -> key), keepNewest
 *   - keepNewest:  listDirectory -> traverse getModificationTime -> sort -> removeFile(drop limit)
 *
 * Follows Hasura's TLA+ Spec-Driven Development toggle-constant pattern:
 *   FixIgnoreTempAndMissing = FALSE  => faithful model of current Cache.hs
 *   FixIgnoreTempAndMissing = TRUE   => proposed minimal fix:
 *       1. Skip "writing*" temp files in keepNewest
 *       2. Catch IOException per-file in getModificationTime instead of aborting traverse
 *)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Procs,                      \* Concurrent compiler processes, e.g. {"p1", "p2"}
    Keys,                       \* Cache keys, e.g. {"k1", "k2", "k3"}
    Limit,                      \* Eviction limit (5000 in code; 1 or 2 in model)
    MaxTime,                    \* Bounded logical clock ticks
    FixIgnoreTempAndMissing     \* FALSE = current Cache.hs, TRUE = proposed fix

ASSUME Limit \in Nat /\ Limit >= 1 /\ MaxTime \in Nat /\ MaxTime >= 1

(*
 * Every file in the cache directory is either:
 *   - a committed key file:   [kind |-> "key", name |-> k]
 *   - an in-flight temp file: [kind |-> "tmp", name |-> p]
 *)
KeyFile(k) == [kind |-> "key", name |-> k]
TmpFile(p) == [kind |-> "tmp", name |-> p]
AllFiles   == {KeyFile(k) : k \in Keys} \cup {TmpFile(p) : p \in Procs}

VARIABLES
    \* Disk state: subset of AllFiles currently present in cache dir
    disk,
    \* Modification time of each file currently on disk: [f \in disk |-> 0..MaxTime]
    mtime,
    \* Whether each committed key file holds valid (complete) bytes: [f \in disk |-> BOOLEAN]
    valid,
    \* Global logical clock
    clock,
    \* Per-process program counter
    pc,
    \* Per-process target key
    targetKey,
    \* Per-process snapshot from listDirectory in keepNewest
    snapNames,
    \* Per-process dated list accumulated during traverse getModificationTime
    datedMap,
    \* Per-process deletion list computed after sorting
    toDelete,
    \* Error/fault flags observed (for invariants)
    evictAborted,       \* keepNewest threw doesNotExistError during traverse getModificationTime
    tmpEvicted,         \* keepNewest deleted another process's active "writing*" temp file
    corruptRead         \* lookupCache observed an incomplete/corrupt file

vars == <<disk, mtime, valid, clock, pc, targetKey, snapNames, datedMap,
          toDelete, evictAborted, tmpEvicted, corruptRead>>

TypeOK ==
    /\ disk \subseteq AllFiles
    /\ DOMAIN mtime = disk
    /\ DOMAIN valid = disk
    /\ clock \in 0..MaxTime
    /\ pc \in [Procs -> {"idle", "writing", "written", "evict_list",
                         "evict_stat", "evict_del", "read_touch"}]
    /\ targetKey \in [Procs -> Keys]
    /\ evictAborted \in BOOLEAN
    /\ tmpEvicted \in BOOLEAN
    /\ corruptRead \in BOOLEAN

Init ==
    /\ disk = {}
    /\ mtime = [f \in {} |-> 0]
    /\ valid = [f \in {} |-> TRUE]
    /\ clock = 0
    /\ pc = [p \in Procs |-> "idle"]
    /\ targetKey = [p \in Procs |-> CHOOSE k \in Keys : TRUE]
    /\ snapNames = [p \in Procs |-> {}]
    /\ datedMap = [p \in Procs |-> [f \in {} |-> 0]]
    /\ toDelete = [p \in Procs |-> {}]
    /\ evictAborted = FALSE
    /\ tmpEvicted = FALSE
    /\ corruptRead = FALSE

\* Helper: restrict a function domain to S
Restrict(fn, S) == [x \in S |-> fn[x]]

\* Helper: add/update key x -> v in function fn
SetFn(fn, x, v) == [y \in DOMAIN fn \cup {x} |-> IF y = x THEN v ELSE fn[y]]

\* Helper: advance clock up to MaxTime
NextClock == IF clock < MaxTime THEN clock + 1 ELSE clock

(* ---- lookupCache ---- *)
\* Step 1: L.readFile path (atomic open+force of complete file, or miss)
LookupRead(p, k) ==
    /\ pc[p] = "idle"
    /\ IF KeyFile(k) \in disk THEN
           /\ corruptRead' = (corruptRead \/ ~valid[KeyFile(k)])
           /\ pc' = [pc EXCEPT ![p] = "read_touch"]
           /\ targetKey' = [targetKey EXCEPT ![p] = k]
       ELSE
           /\ UNCHANGED <<corruptRead, pc, targetKey>>
    /\ UNCHANGED <<disk, mtime, valid, clock, snapNames, datedMap,
                   toDelete, evictAborted, tmpEvicted>>

\* Step 2: setModificationTime path now (wrapped in try')
LookupTouch(p) ==
    /\ pc[p] = "read_touch"
    /\ LET f == KeyFile(targetKey[p]) IN
       IF f \in disk THEN
           /\ clock' = NextClock
           /\ mtime' = [mtime EXCEPT ![f] = NextClock]
       ELSE
           \* File was evicted between read and touch; try' ignores the error.
           /\ UNCHANGED <<clock, mtime>>
    /\ pc' = [pc EXCEPT ![p] = "idle"]
    /\ UNCHANGED <<disk, valid, targetKey, snapNames, datedMap,
                   toDelete, evictAborted, tmpEvicted, corruptRead>>

(* ---- storeCache ---- *)
\* Step 1: openBinaryTempFile dir "writing" (creates incomplete temp file in dir!)
StoreOpenTmp(p, k) ==
    /\ pc[p] = "idle"
    /\ TmpFile(p) \notin disk
    /\ LET tf == TmpFile(p) IN
       /\ clock' = NextClock
       /\ disk' = disk \cup {tf}
       /\ mtime' = SetFn(mtime, tf, NextClock)
       /\ valid' = SetFn(valid, tf, FALSE)
       /\ pc' = [pc EXCEPT ![p] = "writing"]
       /\ targetKey' = [targetKey EXCEPT ![p] = k]
    /\ UNCHANGED <<snapNames, datedMap, toDelete, evictAborted, tmpEvicted, corruptRead>>

\* Step 2: L.hPut handle made; hClose handle
StoreWriteClose(p) ==
    /\ pc[p] = "writing"
    /\ LET tf == TmpFile(p) IN
       IF tf \in disk THEN
           /\ valid' = [valid EXCEPT ![tf] = TRUE]
           /\ pc' = [pc EXCEPT ![p] = "written"]
       ELSE
           \* Temp file was deleted underneath us (by another process's keepNewest!)
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ UNCHANGED valid
    /\ UNCHANGED <<disk, mtime, clock, targetKey, snapNames, datedMap,
                   toDelete, evictAborted, tmpEvicted, corruptRead>>

\* Step 3: renameFile temporary (dir </> renderHash key)
StoreRename(p) ==
    /\ pc[p] = "written"
    /\ LET tf == TmpFile(p)
           kf == KeyFile(targetKey[p]) IN
       IF tf \in disk THEN
           LET newDisk == (disk \ {tf}) \cup {kf} IN
           /\ disk' = newDisk
           /\ mtime' = [f \in newDisk |-> IF f = kf THEN mtime[tf] ELSE mtime[f]]
           /\ valid' = [f \in newDisk |-> IF f = kf THEN valid[tf] ELSE valid[f]]
           /\ pc' = [pc EXCEPT ![p] = "evict_list"]
       ELSE
           \* renameFile fails (caught by try' in storeCache)
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ UNCHANGED <<disk, mtime, valid>>
    /\ UNCHANGED <<clock, targetKey, snapNames, datedMap,
                   toDelete, evictAborted, tmpEvicted, corruptRead>>

(* ---- keepNewest ---- *)
\* Step 4a: names <- listDirectory dir; when (length names > limit) ...
EvictList(p) ==
    /\ pc[p] = "evict_list"
    /\ LET listed == IF FixIgnoreTempAndMissing
                     THEN {f \in disk : f.kind = "key"}
                     ELSE disk IN
       IF Cardinality(listed) > Limit THEN
           /\ snapNames' = [snapNames EXCEPT ![p] = listed]
           /\ datedMap' = [datedMap EXCEPT ![p] = [f \in {} |-> 0]]
           /\ pc' = [pc EXCEPT ![p] = "evict_stat"]
       ELSE
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ UNCHANGED <<snapNames, datedMap>>
    /\ UNCHANGED <<disk, mtime, valid, clock, targetKey, toDelete,
                   evictAborted, tmpEvicted, corruptRead>>

\* Step 4b: traverse (\name -> (,) name <$> getModificationTime (dir </> name)) names
EvictStatOne(p) ==
    /\ pc[p] = "evict_stat"
    /\ LET remaining == snapNames[p] \ DOMAIN datedMap[p] IN
       IF remaining # {} THEN
           \E f \in remaining :
               IF f \in disk THEN
                   /\ datedMap' = [datedMap EXCEPT ![p] = SetFn(datedMap[p], f, mtime[f])]
                   /\ UNCHANGED <<pc, snapNames, toDelete, evictAborted>>
               ELSE
                   IF FixIgnoreTempAndMissing THEN
                       \* Ignore vanished file and continue
                       /\ snapNames' = [snapNames EXCEPT ![p] = snapNames[p] \ {f}]
                       /\ UNCHANGED <<pc, datedMap, toDelete, evictAborted>>
                   ELSE
                       \* Current Cache.hs: getModificationTime throws doesNotExistError,
                       \* aborting the entire keepNewest (caught by try' in storeCache)!
                       /\ evictAborted' = TRUE
                       /\ pc' = [pc EXCEPT ![p] = "idle"]
                       /\ snapNames' = [snapNames EXCEPT ![p] = {}]
                       /\ datedMap' = [datedMap EXCEPT ![p] = [x \in {} |-> 0]]
                       /\ UNCHANGED toDelete
       ELSE
           \* Done stat'ing: pick files to delete (everything except the Limit newest)
           LET dm == datedMap[p]
               files == DOMAIN dm
               \* Any subset of size |files| - Limit whose mtimes are <= all kept files
               \* models arbitrary tie-breaking in sortOn (Down . snd)
           IN
           IF Cardinality(files) <= Limit THEN
               /\ pc' = [pc EXCEPT ![p] = "idle"]
               /\ toDelete' = [toDelete EXCEPT ![p] = {}]
               /\ UNCHANGED <<snapNames, datedMap, evictAborted>>
           ELSE
               \E del \in SUBSET files :
                   /\ Cardinality(del) = Cardinality(files) - Limit
                   /\ \A d \in del, k \in (files \ del) : dm[d] <= dm[k]
                   /\ toDelete' = [toDelete EXCEPT ![p] = del]
                   /\ pc' = [pc EXCEPT ![p] = "evict_del"]
                   /\ UNCHANGED <<snapNames, datedMap, evictAborted>>
    /\ UNCHANGED <<disk, mtime, valid, clock, targetKey, tmpEvicted, corruptRead>>

\* Step 4c: forM_ ... (try (removeFile ...))
EvictDeleteOne(p) ==
    /\ pc[p] = "evict_del"
    /\ IF toDelete[p] # {} THEN
           \E f \in toDelete[p] :
               /\ IF f \in disk THEN
                      /\ disk' = disk \ {f}
                      /\ mtime' = Restrict(mtime, disk \ {f})
                      /\ valid' = Restrict(valid, disk \ {f})
                      /\ tmpEvicted' = (tmpEvicted \/ (f.kind = "tmp"))
                  ELSE
                      /\ UNCHANGED <<disk, mtime, valid, tmpEvicted>>
               /\ toDelete' = [toDelete EXCEPT ![p] = toDelete[p] \ {f}]
               /\ UNCHANGED pc
       ELSE
           /\ pc' = [pc EXCEPT ![p] = "idle"]
           /\ UNCHANGED <<disk, mtime, valid, toDelete, tmpEvicted>>
    /\ UNCHANGED <<clock, targetKey, snapNames, datedMap, evictAborted, corruptRead>>

Next ==
    \/ \E p \in Procs, k \in Keys : LookupRead(p, k)
    \/ \E p \in Procs : LookupTouch(p)
    \/ \E p \in Procs, k \in Keys : StoreOpenTmp(p, k)
    \/ \E p \in Procs : StoreWriteClose(p)
    \/ \E p \in Procs : StoreRename(p)
    \/ \E p \in Procs : EvictList(p)
    \/ \E p \in Procs : EvictStatOne(p)
    \/ \E p \in Procs : EvictDeleteOne(p)

Spec == Init /\ [][Next]_vars

(* ---- Invariants ---- *)
\* 1. A reader never observes a half-written/corrupt committed cache entry.
NoCorruptReads == ~corruptRead

\* 2. keepNewest never deletes another process's in-flight "writing*" temp file.
NoTmpFileEvicted == ~tmpEvicted

\* 3. keepNewest never aborts with doesNotExistError during traverse getModificationTime.
NoEvictionAbort == ~evictAborted

\* Combined safety invariant
Safety == NoCorruptReads /\ NoTmpFileEvicted /\ NoEvictionAbort

=============================================================================
