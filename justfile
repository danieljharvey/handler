format: format-cases
	ormolu --mode inplace $(find . -name '*.hs')

# Rewrite every case file and every example in the layout Compiler.Print
# gives. A case that is meant to fail to parse has no tree to print, so it is
# left as it is.
#
# PrintSpec and ExamplesSpec fail while a file and its printed form differ,
# which is what sends you here.
format-cases:
	cabal build -v0 exe:compiler
	tmp=$(mktemp); printer=$(cabal list-bin -v0 exe:compiler); for file in $(find test/cases examples -name '*.hnd'); do "$printer" --format "$file" 2>/dev/null > "$tmp" && cp "$tmp" "$file"; done; rm "$tmp"

# watchexec reruns build-and-test when a source file changes.
watch:
	watchexec --clear --restart --debounce 200ms \
		--watch src --watch test --watch compiler.cabal \
		-- just build-and-test

# Build everything first, so warnings from app and src both show.
# Then run the tests. cabal prints the tasty output to the terminal.
build-and-test:
	cabal build all
	cabal test --test-show-details=direct

test:
	cabal test --test-show-details=direct

# Every warning, in one go.
#
# `cabal build` answers "Up to date" and prints nothing once a module is
# built, so a warning shows once and is then invisible. This asks GHC
# directly, so it says the same thing every time.
warnings:
	cabal exec -- ghc -Wall -fno-code -XGHC2024 -isrc $(find src -name '*.hs')

# Run one file on the reference machine, then run it again on every change.
#
# The binary is built first and then run directly. `cabal run` would hold the
# project lock for as long as the watch, which stops `just test` beside it.
watch-file file:
	cabal build -v0 exe:compiler
	$(cabal list-bin -v0 exe:compiler) --watch {{file}}

# Compile one file to a WasmGC module and print it.
wat file:
	cabal run -v0 compiler -- {{file}}

# Compile one file to the pieces a component needs, then build the component.
component file dir:
	cabal run -v0 compiler -- --component {{dir}} {{file}}
	wasm-tools parse {{dir}}/core.wat -o {{dir}}/core.wasm
	wasm-tools component embed {{dir}}/wit --world program \
		{{dir}}/core.wasm -o {{dir}}/embedded.wasm
	wasm-tools component new {{dir}}/embedded.wasm -o {{dir}}/component.wasm
	wasm-tools component wit {{dir}}/component.wasm

# Play snake in a terminal. The game is examples/snake, built as a component,
# turned into JavaScript by jco, and run by its host in Node.
snake:
	dir=$(mktemp -d); just component examples/snake/main.hnd "$dir" > /dev/null && jco transpile "$dir/component.wasm" --instantiation sync -o "$dir/js" > /dev/null && node examples/terminal-host.mjs "$dir/js"

# Play It Is The Egg in a terminal, the same way. The game is examples/egg.
egg:
	dir=$(mktemp -d); just component examples/egg/main.hnd "$dir" > /dev/null && jco transpile "$dir/component.wasm" --instantiation sync -o "$dir/js" > /dev/null && node examples/terminal-host.mjs "$dir/js"

# Serve It Is The Egg to a browser, with the original's pictures. jco's
# async output loads the game in a worker; see examples/egg/web/serve.mjs.
egg-web port="8080":
	dir=$(mktemp -d); just component examples/egg/browser.hnd "$dir" > /dev/null && jco transpile "$dir/component.wasm" --instantiation async -o "$dir/js" > /dev/null && node examples/egg/web/serve.mjs "$dir/js" {{port}}

# Play the platformer in a browser, the way egg-web plays the egg. The game
# is examples/platformer; see examples/platformer/README.md.
platformer-web port="8080":
	dir=$(mktemp -d); just component examples/platformer/browser.hnd "$dir" > /dev/null && jco transpile "$dir/component.wasm" --instantiation async -o "$dir/js" > /dev/null && node examples/platformer/web/serve.mjs "$dir/js" {{port}}

# Play It Is The Egg in a window, natively. The same component the browser
# plays, run by wasmtime and drawn by macroquad; see examples/egg/native.
egg-native:
	dir=$(mktemp -d); just component examples/egg/browser.hnd "$dir" > /dev/null && cargo run --release --manifest-path examples/egg/native/Cargo.toml -- "$dir/component.wasm" examples/egg/web

# Record the output of every case file that has none, or whose output changed.
# Read the diff before you accept it.
accept:
	cabal test --test-show-details=direct --test-option=--accept

# Regenerate the editor parser from tree-sitter-handler/grammar.js.
#
# src/parser.c is checked in, so this is only needed when the grammar
# changes. Everything it needs is in the dev shell.
grammar:
	cd tree-sitter-handler && tree-sitter generate

# The grammar has to read every case file the compiler reads, the files a
# case imports as well, and every example. A file the
# compiler rejects for its syntax is rejected here too, and there are four.
grammar-check:
	cd tree-sitter-handler && tree-sitter parse --quiet --stat $(find ../test/cases/passing ../examples -name '*.hnd')

# Check the TLA+ specifications in specs/ with TLC. Each must pass with its
# own config, and fail with its buggy one, which turns its fix off.
tla:
	#!/usr/bin/env bash
	set -uo pipefail
	cd specs
	failed=()
	check() {
	  local spec=$1 config=$2 want=$3 states
	  states=$(mktemp -d)
	  echo "== $config"
	  tlc -deadlock -workers auto -metadir "$states" -config "$config.cfg" "$spec.tla" > "$states/out.txt" 2>&1
	  local got=$?
	  grep -E 'No error has been found|is violated' "$states/out.txt" || tail -5 "$states/out.txt"
	  if [ "$want" = pass ] && [ $got -ne 0 ]; then failed+=("$config"); fi
	  if [ "$want" = fail ] && [ $got -eq 0 ]; then failed+=("$config (passed, so its invariants miss the bug)"); fi
	}
	check CompilerCache CompilerCache pass
	check CompilerCache CompilerCache_buggy fail
	check WasmContinuationSharing WasmContinuationSharing pass
	check WasmContinuationSharing WasmContinuationSharing_mutant fail
	check StepHeapLifecycle StepHeapLifecycle pass
	check StepHeapLifecycle StepHeapLifecycle_buggy fail
	if [ ${#failed[@]} -gt 0 ]; then echo "failed: ${failed[*]}"; exit 1; fi
	echo "every specification checks"

# Compile the parser Neovim loads, and install it with its queries.
#
# Only a C compiler is needed, because src/parser.c is checked in. Neovim
# picks the queries up from ~/.config/nvim/queries, which is on runtimepath.
nvim:
	mkdir -p ~/.local/share/nvim/site/parser ~/.config/nvim/queries/handler
	cc -shared -fPIC -O2 -I tree-sitter-handler/src \
		-o ~/.local/share/nvim/site/parser/handler.so \
		tree-sitter-handler/src/parser.c
	cp tree-sitter-handler/queries/*.scm ~/.config/nvim/queries/handler/

# Time the code we generate, and check every answer. See bench/run.mjs.
#
# `just bench --engine wasmtime` runs it under wasmtime instead of V8.
# `--save before.json` keeps the times and `--against before.json` compares.
bench *args:
	cabal build -v0 exe:compiler
	node --no-liftoff --no-warnings=ExperimentalWarning bench/run.mjs $(cabal list-bin -v0 exe:compiler) {{args}}

# Compare the code we generate now with the code a revision generated.
#
# Times drift between runs that are minutes apart, so a saved number from
# earlier is not a fair "before". This builds the revision in a worktree of
# its own and runs both, one straight after the other.
#
# `just bench-against HEAD --only loop,fib` compares two programs with the
# last commit. A size the revision fails on has no "before".
bench-against rev *args:
	#!/usr/bin/env bash
	set -euo pipefail
	dir=$(mktemp -d)
	git worktree add --quiet --detach "$dir/tree" {{rev}}
	trap 'git worktree remove --force "$dir/tree"' EXIT
	(cd "$dir/tree" && cabal build -v0 exe:compiler)
	before=$(cd "$dir/tree" && cabal list-bin -v0 exe:compiler)
	cabal build -v0 exe:compiler
	node --no-liftoff --no-warnings=ExperimentalWarning bench/run.mjs "$before" {{args}} --save "$dir/before.json" > /dev/null || true
	node --no-liftoff --no-warnings=ExperimentalWarning bench/run.mjs $(cabal list-bin -v0 exe:compiler) {{args}} --against "$dir/before.json"

# How much work an edit costs, at each depth of a program of many files.
# `just incremental --layers 16 --width 50` makes a bigger one. See
# bench/Incremental.hs.
incremental *args:
	cabal build -v0 exe:compiler bench:incremental --enable-benchmarks
	$(cabal list-bin -v0 bench:incremental --enable-benchmarks) --compiler $(cabal list-bin -v0 exe:compiler) {{args}}
