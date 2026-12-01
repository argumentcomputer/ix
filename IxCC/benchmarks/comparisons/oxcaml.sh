#!/usr/bin/env bash
# Build the OxCaml switch of the benchmark comparisons into DIR/opam, from
# pinned revisions of the OxCaml and default opam repositories (see
# ../toolchains.json, "oxcaml"). Run it inside comparisons/shell.nix, which
# provides opam and the build tools. The switch is `ox`; the runner finds
# the compiler at DIR/opam/ox/bin/ocamlfind.
#
#   nix-shell IxCC/benchmarks/comparisons/shell.nix --run \
#     'IxCC/benchmarks/comparisons/oxcaml.sh ~/runs/bench-peers/tools'
set -euo pipefail

DIR=$(realpath -m "${1:?usage: oxcaml.sh DIR [JOBS]}")
JOBS=${2:-16}
OX_REPO_REV=b55228f98b66180813286ab3b6719436efb29529       # oxcaml/opam-repository, 2026-11-25
DEFAULT_REPO_REV=884e666f91a4e452ae71c9f7512ca7681928366d  # ocaml/opam-repository, 2026-11-29
COMPILER=ocaml-variants.5.4.0+ox                           # resolves oxcaml-compiler.5.4.0-ox9

# The shell's own OCaml (the `ocaml` row's) sets these for nixpkgs' findlib;
# inside the switch they would send opam's installs into the Nix store.
unset OCAMLPATH OCAMLFIND_DESTDIR OCAMLFIND_CONF OCAMLFIND_LDCONF CAML_LD_LIBRARY_PATH
export OPAMROOT=$DIR/opam OPAMYES=1 OPAMCOLOR=never OPAMJOBS=$JOBS
export OPAMNODEPEXTS=1 OPAMCONFIRMLEVEL=unsafe-yes
mkdir -p "$DIR"

if [ ! -d "$DIR/ox-opam-repository/.git" ]; then
  git clone https://github.com/oxcaml/opam-repository.git "$DIR/ox-opam-repository"
fi
git -C "$DIR/ox-opam-repository" fetch -q origin
git -C "$DIR/ox-opam-repository" checkout -q --detach "$OX_REPO_REV"

if [ ! -f "$OPAMROOT/config" ]; then
  opam init --bare --disable-sandboxing --no-setup \
    default "git+https://github.com/ocaml/opam-repository.git#$DEFAULT_REPO_REV"
fi
opam option --global depext=false

if ! opam switch list --short | grep -qx ox; then
  opam switch create ox \
    --repos "ox=git+file://$DIR/ox-opam-repository#$OX_REPO_REV,default" \
    --packages "$COMPILER"
fi
opam install --switch ox ocamlfind zarith

{
  echo "{"
  echo "  \"ox_opam_repository\": \"$OX_REPO_REV\","
  echo "  \"default_opam_repository\": \"$DEFAULT_REPO_REV\","
  echo "  \"compiler\": \"$COMPILER\","
  echo "  \"packages\": \"$(opam list --switch ox --installed --columns=name,version --short \
        | tr -s ' ' '=' | tr '\n' ' ' | sed 's/ $//')\","
  echo "  \"ocamlopt_version\": \"$(opam exec --switch ox -- ocamlopt -version)\","
  echo "  \"config\": \"$(opam exec --switch ox -- ocamlopt -config | grep -E '^(flambda|flambda2|architecture)' | tr '\n' ';')\""
  echo "}"
} > "$DIR/oxcaml.json"
cat "$DIR/oxcaml.json"
