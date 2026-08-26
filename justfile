format:
	ormolu --mode inplace $(find . -name '*.hs')

watch:
	ghciwatch --command "cabal repl compiler-test" \
		--test-ghci 'main'
