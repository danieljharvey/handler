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

      in
      {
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
            # on whatever is on PATH.
            pkgs.wasmtime
            pkgs.wasm-tools
          ];
        };

        formatter = pkgs.nixpkgs-fmt;
      });
}
