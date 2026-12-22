{
  description = "A language for writing VSTs";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs {
          inherit system;
          overlays = [  ];
        };
	ghc910 = pkgs.haskell.compiler.ghc910;

        # jco turns a component into JavaScript. nixpkgs does not package
        # it, so nix/jco pins one version from npm and its lock file pins
        # everything under it. Change the version there, run
        # `npm install --package-lock-only` in that directory, and put the
        # hash the build asks for here.
        jco = pkgs.buildNpmPackage {
          pname = "jco";
          version = "1.35.0";
          src = ./nix/jco;
          npmDepsHash = "sha256-vOuJLCWKHD7qBZKF4H9MP5i6IxZy49Hx2vssAVajZsY=";
          nodejs = pkgs.nodejs_24;
          dontNpmBuild = true;
          nativeBuildInputs = [ pkgs.makeWrapper ];
          installPhase = ''
            mkdir -p $out/lib $out/bin
            cp -r node_modules $out/lib/
            makeWrapper ${pkgs.nodejs_24}/bin/node $out/bin/jco \
              --add-flags $out/lib/node_modules/@bytecodealliance/jco/dist/jco.js
          '';
        };

        # The compiler, built by Nix from the cabal file with this nixpkgs' GHC 9.10
        # packages. Only the files the build reads are its source, so an edit to a
        # test or an example does not build it again. The tests need the dev shell's
        # tools, so `cabal test` runs them, not this build.
        hsLib = pkgs.haskell.lib.compose;
        # nixpkgs marks diagnose broken for its version bounds, but it builds with GHC 9.10.
        haskellPackages = pkgs.haskell.packages.ghc910.override {
          overrides = self: super: {
            diagnose = hsLib.markUnbroken (hsLib.doJailbreak super.diagnose);
          };
        };
        compiler = pkgs.lib.pipe
          (haskellPackages.callCabal2nix "compiler"
            (pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./compiler.cabal ./CHANGELOG.md ./LICENSE ./src ./app ./cbits
              ];
            })
            { })
          [ hsLib.dontCheck hsLib.dontHaddock hsLib.justStaticExecutables ];

      in
      {
        packages.default = compiler;
        packages.compiler = compiler;
        packages.jco = jco;

        devShells.default = pkgs.mkShell {
          packages = [
            ghc910
            pkgs.haskellPackages.cabal-install
            pkgs.watchexec
            pkgs.haskell-language-server
            pkgs.ormolu
            pkgs.just
            pkgs.git
            # The WasmGC backend. wasm-tools assembles and validates, and
            # wasmtime runs. Both are pinned here, so a check does not depend
            # on whatever is on PATH. The compiler also links libwasmtime,
            # to run a file's tests inside itself: this package brings its
            # headers and its library into the C compiler's flags. See
            # cbits/wasm_tests.c.
            pkgs.wasmtime
            pkgs.wasm-tools
            # wac links a component to the host that serves its imports.
            # wasm-tools compose did this before it was deprecated, and it
            # cannot link a component whose world declares a type.
            pkgs.wac-cli
            # jco turns a component into JavaScript, and Node runs it. Node
            # 22 is the first that runs WasmGC with no flag, and 20 refuses
            # it, so the major version is named here rather than left to
            # whatever nodejs means this year.
            pkgs.nodejs_24
            jco
            # The editor grammar. tree-sitter generates src/parser.c from
            # grammar.js, and a C compiler turns that into the parser Neovim
            # loads. See tree-sitter-handler.
            pkgs.tree-sitter
            # The model checker for the TLA+ specifications in specs/:
            # `just tla` runs them.
            pkgs.tlaplus
            # The Haskell zlib package asks pkg-config where the C library
            # is. Without this one, it finds the system's pkg-config, which
            # on Linux points at the system's libraries.
            pkgs.pkg-config
          ];
          # The language server's protocol library, lsp, depends on zlib,
          # which links the C library. See app/Server.hs. It is a build
          # input, so pkg-config finds it.
          buildInputs = [ pkgs.zlib ];
          # The C compiler finds libwasmtime through the flags the package
          # gives it, but GHCi loads it itself, and looks on this path. So
          # cabal repl, and the language server, can load the library.
          LIBRARY_PATH = "${pkgs.wasmtime.lib}/lib";
        };

        formatter = pkgs.nixpkgs-fmt;
      });
}
