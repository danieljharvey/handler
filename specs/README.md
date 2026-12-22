# TLA+ specifications

Formal models for high-risk state machines in the compiler and WasmGC runtime, checked with TLC.

| Spec | Subsystem | Toggle constant | What it checks |
| --- | --- | --- | --- |
| `CompilerCache.tla` | `src/Compiler/Cache.hs` | `FixIgnoreTempAndMissing` | Concurrent `lookupCache`, `storeCache`, and `keepNewest` eviction: no corrupt reads, no eviction of active `"writing*"` temp files, and no `doesNotExistError` aborts during `getModificationTime`. |
| `WasmContinuationSharing.tla` | `src/Compiler/Wasm/Runtime.hs` | `FixMarkSharedOnCapture` | Copy-on-write safety of `$Mark.$shared` under `$capture`, `$relink` (shared and copy paths), and in-place `$hold` state updates. |
| `StepHeapLifecycle.tla` | `src/Compiler/Wasm/Emit.hs` (`stepEntry`) + `Host.hs` | `FixResetHeapOnStart` | Linear-memory bump-heap bounds, non-overlap between host output and `cabi_realloc` input, and heap reset when a host re-invokes `start()`. |

## Running TLC

With `tla2tools.jar` on the classpath:

```sh
# Green-gate checks (current code)
java -cp tla2tools.jar tlc2.TLC -workers auto -config specs/CompilerCache.cfg specs/CompilerCache.tla
java -cp tla2tools.jar tlc2.TLC -deadlock -workers auto -config specs/WasmContinuationSharing.cfg specs/WasmContinuationSharing.tla
java -cp tla2tools.jar tlc2.TLC -deadlock -workers auto -config specs/StepHeapLifecycle.cfg specs/StepHeapLifecycle.tla
```

Each spec also includes a `*_buggy.cfg` (or `*_mutant.cfg`) with its toggle constant set to `FALSE` to confirm that the invariants catch the pre-fix failure mode.
