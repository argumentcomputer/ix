#!/usr/bin/env bash
# Build all 6 canonical multithreaded benchmarks across IxCC ThreadShell + peer compilers.
# Usage: ./build.sh [OUT_DIR] [REPO_ROOT]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${1:-$SCRIPT_DIR/build}"
REPO_ROOT="${2:-$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel 2>/dev/null || (cd "$SCRIPT_DIR/../../.." && pwd))}"

IX="${IX:-$REPO_ROOT/.lake/build/bin/ix}"
IXCC="${IXCC:-$REPO_ROOT/IxCC/.lake/build/bin/ixcc}"
LEANC="${LEANC:-$(command -v leanc || true)}"
OCAMLOPT="${OCAMLOPT:-$(command -v ocamlopt || true)}"

BENCHES=(mt_binarytrees mt_nqueens mt_chacha20 mt_blake3 mt_prime_count mt_mandelbrot)
mkdir -p "$OUT_DIR"/{bin/{ixcc-mt,clang,gcc,rust,ocaml,lean},ixcc}

NIX_HARDENING_ENABLE= gcc -O2 "$SCRIPT_DIR/harness/mt_measure.c" -o "$OUT_DIR/bin/mt_measure"

for b in "${BENCHES[@]}"; do
  echo "=== Building $b ==="
  command -v clang >/dev/null && NIX_HARDENING_ENABLE= clang -O3 -DNDEBUG -fomit-frame-pointer -pthread "$SCRIPT_DIR/src/c/${b}.c" -o "$OUT_DIR/bin/clang/${b}"
  command -v gcc   >/dev/null && NIX_HARDENING_ENABLE= gcc   -O3 -DNDEBUG -fomit-frame-pointer -pthread "$SCRIPT_DIR/src/c/${b}.c" -o "$OUT_DIR/bin/gcc/${b}"
  command -v rustc >/dev/null && rustc -C opt-level=3 "$SCRIPT_DIR/src/rust/${b}.rs" -o "$OUT_DIR/bin/rust/${b}"
  if [ -n "$OCAMLOPT" ] && [ -x "$OCAMLOPT" ]; then
    "$OCAMLOPT" -O3 "$SCRIPT_DIR/src/ocaml/${b}.ml" -o "$OUT_DIR/bin/ocaml/${b}"
  fi
  if command -v lean >/dev/null && [ -n "$LEANC" ]; then
    lean --root="$SCRIPT_DIR/src/lean" -c "$OUT_DIR/bin/lean/${b}.c" "$SCRIPT_DIR/src/lean/${b}.lean"
    NIX_HARDENING_ENABLE= "$LEANC" -O3 -DNDEBUG -fomit-frame-pointer -momit-leaf-frame-pointer "$OUT_DIR/bin/lean/${b}.c" -o "$OUT_DIR/bin/lean/${b}"
  fi
  if [ -x "$IX" ] && [ -x "$IXCC" ]; then
    (cd "$SCRIPT_DIR/src/lean" && "$IX" compile --no-build --consts worker --equations --word-equations \
      --out "$OUT_DIR/ixcc/${b}.ixe" --equations-out "$OUT_DIR/ixcc/${b}.equations.json" "${b}.lean" >/dev/null)
    "$IXCC" compile "$OUT_DIR/ixcc/${b}.ixe" --equations "$OUT_DIR/ixcc/${b}.equations.json" \
      --root worker -o "$OUT_DIR/ixcc/${b}.o" --rc on --opt
    (cd "$REPO_ROOT/IxCC" && lake env lean --run IxCCTests/Sys/ThreadWrap.lean \
      --obj "$OUT_DIR/ixcc/${b}.o" -o "$OUT_DIR/bin/ixcc-mt/${b}")
  fi
done
echo "=== Build complete in $OUT_DIR ==="
