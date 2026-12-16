#!/usr/bin/env bash
# End-to-end build, certificate verification, differential test, and benchmark
# script for the Option-A IxCK-x86 track.
#
# Zero edits to existing pins/manifests; writes all build artifacts under
# `${IXCK_X86_OUT:-/tmp/ixck-x86-out}` so the git worktree stays 100% clean.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
OUT_DIR="${IXCK_X86_OUT:-/tmp/ixck-x86-out}"
mkdir -p "$OUT_DIR"

IX_BIN="${IX_BIN:-$REPO_ROOT/.lake/build/bin/ix}"
IXCC_BIN="${IXCC_BIN:-$REPO_ROOT/IxCC/.lake/build/bin/ixcc}"
WORKERS="${IXCK_X86_WORKERS:-8}"

echo "=== [1/6] Build IxCK.Kernel.X86 (-DwarningAsError=true) ==="
lake -d "$REPO_ROOT/IxCK" build IxCK.Kernel.X86 -- -DwarningAsError=true

echo "=== [2/6] Build standalone leanc -O3 Lean baseline (IxckX86LeanBench) ==="
for mod in Table Arena Wire Checker; do
  (cd "$REPO_ROOT/IxCK" && lake env lean -c "$OUT_DIR/${mod}.c" "$REPO_ROOT/IxCK/Kernel/X86/${mod}.lean")
done
(cd "$REPO_ROOT/IxCK" && lake env lean -c "$OUT_DIR/IxckX86LeanBench.c" "$REPO_ROOT/tools/ixck-x86/IxckX86LeanBench.lean")
(cd "$REPO_ROOT/IxCK" && lake env leanc -O3 \
  "$OUT_DIR/Table.c" "$OUT_DIR/Arena.c" "$OUT_DIR/Wire.c" "$OUT_DIR/Checker.c" \
  "$OUT_DIR/IxckX86LeanBench.c" \
  -o "$OUT_DIR/ixck_x86_lean_bench")

echo "=== [3/6] Export 4-root Option-A closure via ix compile (AutoHints, zero sidecar) ==="
ROOTS="ixck_x86_env_empty,ixck_x86_env_add_batch,ixck_x86_check_batch,ixck_x86_selftest"
(cd "$REPO_ROOT/IxCC" && "$IX_BIN" compile --workers "$WORKERS" --no-build \
  --consts "$ROOTS" \
  --out "$OUT_DIR/ixck_x86_4roots.ixe" \
  "$REPO_ROOT/tools/ixck-x86/ExportEntry.lean")

echo "=== [4/6] Compile & Certify via ixcc --rc on --opt --replay-only + check-cert ==="
"$IXCC_BIN" compile "$OUT_DIR/ixck_x86_4roots.ixe" \
  --root ixck_x86_env_empty \
  --root ixck_x86_env_add_batch \
  --root ixck_x86_check_batch \
  --root ixck_x86_selftest \
  --rc on --opt --replay-only --stats \
  --emit-cert "$OUT_DIR/ixck_x86.cert" \
  -o "$OUT_DIR/ixck_x86.o"

"$IXCC_BIN" check-cert "$OUT_DIR/ixck_x86_4roots.ixe" \
  --root ixck_x86_env_empty \
  --root ixck_x86_env_add_batch \
  --root ixck_x86_check_batch \
  --root ixck_x86_selftest \
  --cert "$OUT_DIR/ixck_x86.cert" --stats

echo "=== [5/6] Link Option-A C/pthread harness ==="
cc -O3 -Wall -Wextra -Werror -pthread \
  "$REPO_ROOT/tools/ixck-x86/ixck_x86_harness.c" \
  "$OUT_DIR/ixck_x86.o" \
  -o "$OUT_DIR/ixck_x86_driver"

echo "=== [6/6] Differential Parity & Benchmarks (IxCC-x86 vs leanc -O3) ==="
for c in 0 1 2 3 5 6; do
  drv_out=$("$OUT_DIR/ixck_x86_driver" --selftest "$c")
  lean_out=$("$OUT_DIR/ixck_x86_lean_bench" --selftest "$c")
  echo "  case $c: $drv_out | $lean_out"
done
"$OUT_DIR/ixck_x86_driver" --bench-cases -t 1
"$OUT_DIR/ixck_x86_driver" --bench-cases -t 4
"$OUT_DIR/ixck_x86_lean_bench" --bench-cases

echo "=== [Bonus] Real Init + IxCK.X86 declarations differential check ==="
BLAKE_LIB="$REPO_ROOT/.lake/packages/Blake3/.lake/build/lib"
(cd "$REPO_ROOT" && lake env lean \
  --load-dynlib="$BLAKE_LIB/libBlake3_Blake3.so" \
  --load-dynlib="$BLAKE_LIB/libBlake3_Blake3Rust.so" \
  --run "$REPO_ROOT/tools/ixck-x86/DumpIxk1.lean" \
  "$OUT_DIR/ixck_x86_4roots.ixe" "$OUT_DIR/init_self.ixkc" 500)
"$OUT_DIR/ixck_x86_lean_bench" --env "$OUT_DIR/init_self.ixkc" --reps 1 --fuel 100000
