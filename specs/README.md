# TLA+ specifications

Formal models for high-risk state machines in the compiler and WasmGC runtime, checked with TLC.

| Spec | Subsystem | Toggle constant | What it checks |
| --- | --- | --- | --- |
| `CompilerCache.tla` | `src/Compiler/Cache.hs` | `FixIgnoreTempAndMissing` | Concurrent `lookupCache`, `storeCache`, and `keepNewest` eviction: no corrupt reads, no eviction of active `"writing*"` temp files, and no `doesNotExistError` aborts during `getModificationTime`. |
| `WasmContinuationSharing.tla` | `src/Compiler/Wasm/Runtime.hs` | `FixMarkSharedOnCapture` | Copy-on-write safety of `$Mark.$shared` under `$capture`, `$relink` (shared and copy paths), and in-place `$hold` state updates. |
| `StepHeapLifecycle.tla` | `src/Compiler/Wasm/Emit.hs` (`stepEntry`) + `Host.hs` | `FixResetHeapOnStart` | Linear-memory bump-heap bounds, non-overlap between host output and `cabi_realloc` input, and heap reset when a host re-invokes `start()`. |

## Running TLC

The dev shell has TLC (`tlc`, from nixpkgs' `tlaplus`). Run every check:

```sh
just tla
```

Each spec runs with its own config, which must pass, and with its
`*_buggy.cfg` (or `*_mutant.cfg`), which sets its toggle constant to
`FALSE` and must fail: that confirms the invariants catch the failure the
fix prevents.
