# Optional peer-compiler environment for the IxCC benchmark comparisons
# (`../toolchains.json`, `comparison_package`). The root flake's checks never
# import it, and CI builds none of these compilers. x86-64 Linux only.
#
# The toolchains come from the nixpkgs revision the root `flake.lock` pins,
# so that GCC, Clang and GMP are those of the `lean-clang`, `clang-*` and
# `gcc-*` rows. Use it from the repository root, inside the root development
# shell (which provides Lean, Lake and the built `ixcc`):
#
#   nix develop --command nix-shell IxCC/benchmarks/comparisons/shell.nix --run '...'
#
# Every compiler is exported by absolute path (`BENCH_*`), and the runner
# reads only those variables, so the order of the two shells' `PATH`
# entries cannot change which compiler a row uses. OxCaml is not in nixpkgs:
# `oxcaml.sh` builds it into an opam root with the `opam` provided here.
let
  lock = builtins.fromJSON (builtins.readFile ../../../flake.lock);
  pinned = lock.nodes.nixpkgs.locked;
  nixpkgs = builtins.fetchTree {
    type = "github";
    inherit (pinned) owner repo rev narHash;
  };
  pkgs = import nixpkgs {
    system = "x86_64-linux";
    # CompCert's licence is non-commercial; nixpkgs marks it unfree.
    config.allowUnfreePredicate = p: pkgs.lib.getName p == "compcert";
  };
  lib = pkgs.lib;

  # OCaml 5 with flambda, so that `-O3` means what it says, and Zarith built
  # against it (the K5 twins use Zarith for `Nat`).
  ocamlPackages = pkgs.ocaml-ng.ocamlPackages_5_4.overrideScope (_: super: {
    ocaml = super.ocaml.override { flambdaSupport = true; };
  });

  # The CakeML bootstrap compiler pinned in `../toolchains.json`.
  cakeml = pkgs.stdenv.mkDerivation {
    pname = "cakeml-bootstrap";
    version = "3479";
    src = pkgs.fetchurl {
      url = "https://github.com/CakeML/cakeml/releases/download/v3479/cake-x64-64.tar.gz";
      sha256 = "e110bfcba19d6524ee4748608a67a275647445a048928cf623c2c9a973e31c9a";
    };
    makeFlags = [ "cake" "CC=${pkgs.gcc}/bin/gcc" ];
    installPhase = ''
      mkdir -p $out/bin $out/share/cakeml
      cp cake $out/bin/
      cp basis_ffi.c $out/share/cakeml/
      cp Makefile $out/share/cakeml/ 2>/dev/null || true
    '';
  };

  gmp = pkgs.gmp;
in
pkgs.mkShell {
  packages = [
    pkgs.gcc
    pkgs.clang
    pkgs.compcert
    gmp
    ocamlPackages.ocaml
    ocamlPackages.findlib
    ocamlPackages.zarith
    pkgs.koka
    cakeml
    pkgs.binutils
    pkgs.time
    pkgs.util-linux
    pkgs.jq
    # opam and what an OxCaml switch build needs (`oxcaml.sh`)
    pkgs.opam
    pkgs.autoconf
    pkgs.gnumake
    pkgs.m4
    pkgs.rsync
    pkgs.git
    pkgs.curl
    pkgs.patch
    pkgs.unzip
    pkgs.bzip2
    pkgs.which
    pkgs.pkg-config
  ];

  BENCH_GCC = "${pkgs.gcc}/bin/gcc";
  BENCH_GXX = "${pkgs.gcc}/bin/g++";
  BENCH_CLANG = "${pkgs.clang}/bin/clang";
  BENCH_CLANGXX = "${pkgs.clang}/bin/clang++";
  BENCH_CCOMP = "${pkgs.compcert}/bin/ccomp";
  BENCH_OCAMLFIND = "${ocamlPackages.findlib}/bin/ocamlfind";
  BENCH_OCAMLOPT = "${ocamlPackages.ocaml}/bin/ocamlopt";
  BENCH_CAKE = "${cakeml}/bin/cake";
  BENCH_CAKE_FFI = "${cakeml}/share/cakeml/basis_ffi.c";
  BENCH_KOKA = "${pkgs.koka}/bin/koka";
  BENCH_GMP_INCLUDE = "${lib.getDev gmp}/include";
  BENCH_GMP_LIB = "${lib.getLib gmp}/lib";
  BENCH_NIXPKGS = pinned.rev;
  BENCH_VERSIONS = builtins.toJSON {
    nixpkgs = pinned.rev;
    gcc = pkgs.gcc.version;
    clang = pkgs.clang.version;
    compcert = pkgs.compcert.version;
    ocaml = ocamlPackages.ocaml.version;
    ocaml_flambda = true;
    zarith = ocamlPackages.zarith.version;
    gmp = gmp.version;
    koka = pkgs.koka.version;
    cakeml = cakeml.version;
  };
  # The runner builds every row unhardened, like the existing rows.
  NIX_HARDENING_ENABLE = "";
}
