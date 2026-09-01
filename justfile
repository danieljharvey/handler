format:
	ormolu --mode inplace $(find . -name '*.hs')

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

# Compile one file to a WasmGC module and print it.
wat file:
	cabal run -v0 compiler -- {{file}}

# Record the output of every case file that has none, or whose output changed.
# Read the diff before you accept it.
accept:
	cabal test --test-show-details=direct --test-option=--accept
