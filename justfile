format: format-cases
	ormolu --mode inplace $(find . -name '*.hs')

# Rewrite every case file in the layout Compiler.Print gives. A case that is
# meant to fail to parse has no tree to print, so it is left as it is.
#
# PrintSpec fails while a case file and its printed form differ, which is
# what sends you here.
format-cases:
	cabal build -v0 exe:compiler
	tmp=$(mktemp); printer=$(cabal list-bin -v0 exe:compiler); for file in $(find test/cases -name input.hnd); do "$printer" --format "$file" 2>/dev/null > "$tmp" && cp "$tmp" "$file"; done; rm "$tmp"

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

# Record the output of every case file that has none, or whose output changed.
# Read the diff before you accept it.
accept:
	cabal test --test-show-details=direct --test-option=--accept
