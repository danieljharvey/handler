format:
	ormolu --mode inplace $(find . -name '*.hs')

# -isrc loads src/Compiler.hs as source, so saving it reloads too.
# Tests run through --test-shell, not in ghci: tasty reports by exit code,
# and calling exitWith inside ghci wedges the session.
watch:
	ghciwatch --command "cabal repl compiler-test --repl-options=-isrc" \
		--test-shell "cabal test --test-show-details=direct" \
		--watch src \
		--watch test \
		--poll 500ms
