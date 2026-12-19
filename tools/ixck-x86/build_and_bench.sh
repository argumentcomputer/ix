#!/usr/bin/env bash
# End-to-end build, certificate verification, differential test, and benchmark
# script for the Option-A IxCK-x86 (`--nat-cells`) track.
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

echo "=== [1/6] Build IxCK.Experimental.X86 (-DwarningAsError=true) ==="
lake -d "$REPO_ROOT/IxCK" build IxCK.Experimental.X86 -- -DwarningAsError=true

echo "=== [2/6] Build standalone leanc -O3 Lean baseline (IxckX86LeanBench) ==="
for mod in Table Arena Wire Checker; do
  (cd "$REPO_ROOT/IxCK" && lake env lean -c "$OUT_DIR/${mod}.c" "$REPO_ROOT/IxCK/Experimental/X86/${mod}.lean")
done
(cd "$REPO_ROOT/IxCK" && lake env lean -c "$OUT_DIR/IxckX86LeanBench.c" "$REPO_ROOT/tools/ixck-x86/IxckX86LeanBench.lean")
(cd "$REPO_ROOT/IxCK" && lake env leanc -O3 \
  "$OUT_DIR/Table.c" "$OUT_DIR/Arena.c" "$OUT_DIR/Wire.c" "$OUT_DIR/Checker.c" \
  "$OUT_DIR/IxckX86LeanBench.c" \
  -o "$OUT_DIR/ixck_x86_lean_bench")

echo "=== [3/6] Export 4-root Option-A + BigNat closure via ix compile (AutoHints) ==="
cat > "$OUT_DIR/roots_natcells.consts" <<'EOF'
ixck_x86_env_empty
ixck_x86_env_add_batch
ixck_x86_check_batch
ixck_x86_selftest
IxCC.BigNat.NatEntry.add
IxCC.BigNat.NatEntry.sub
IxCC.BigNat.NatEntry.mul
IxCC.BigNat.NatEntry.div
IxCC.BigNat.NatEntry.mod
IxCC.BigNat.NatEntry.pow
IxCC.BigNat.NatEntry.beq
IxCC.BigNat.NatEntry.ble
IxCC.BigNat.NatEntry.blt
IxCC.BigNat.NatEntry.land
IxCC.BigNat.NatEntry.lor
IxCC.BigNat.NatEntry.xor
IxCC.BigNat.NatEntry.shiftLeft
IxCC.BigNat.NatEntry.shiftRight
IxCC.BigNat.NatEntry.pred
IxCC.BigNat.NatEntry.add_eqn
IxCC.BigNat.NatEntry.sub_eqn
IxCC.BigNat.NatEntry.mul_eqn
IxCC.BigNat.NatEntry.div_eqn
IxCC.BigNat.NatEntry.mod_eqn
IxCC.BigNat.NatEntry.pow_eqn
IxCC.BigNat.NatEntry.beq_eqn
IxCC.BigNat.NatEntry.ble_eqn
IxCC.BigNat.NatEntry.blt_eqn
IxCC.BigNat.NatEntry.land_eqn
IxCC.BigNat.NatEntry.lor_eqn
IxCC.BigNat.NatEntry.xor_eqn
IxCC.BigNat.NatEntry.shiftLeft_eqn
IxCC.BigNat.NatEntry.shiftRight_eqn
IxCC.BigNat.NatEntry.pred_eqn
IxCC.NatRep.toLimbs_zero_eqn
IxCC.NatRep.toLimbs_succ_eqn
IxCC.NatRep.ofLimbs_nil_eqn
IxCC.NatRep.ofLimbs_cons_eqn
EOF

(cd "$REPO_ROOT/IxCC" && "$IX_BIN" compile --no-build \
  --consts-file "$OUT_DIR/roots_natcells.consts" \
  --equations \
  -o "$OUT_DIR/ixck_x86_4roots.ixe" \
  "$REPO_ROOT/tools/ixck-x86/ExportEntry.lean")

echo "=== [4/6] Compile & Certify via ixcc --nat-cells --replay-only + check-cert ==="
"$IXCC_BIN" compile "$OUT_DIR/ixck_x86_4roots.ixe" \
  --root ixck_x86_env_empty \
  --root ixck_x86_env_add_batch \
  --root ixck_x86_check_batch \
  --root ixck_x86_selftest \
  --nat-cells --replay-only \
  --emit-cert "$OUT_DIR/ixck_x86.cert" \
  -o "$OUT_DIR/ixck_x86.o"

"$IXCC_BIN" check-cert "$OUT_DIR/ixck_x86_4roots.ixe" \
  --root ixck_x86_env_empty \
  --root ixck_x86_env_add_batch \
  --root ixck_x86_check_batch \
  --root ixck_x86_selftest \
  --nat-cells --cert "$OUT_DIR/ixck_x86.cert"

echo "=== [5/6] Link Option-A C/pthread harness (-DIXCC_NAT_CELLS) ==="
cc -O3 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS \
  "$REPO_ROOT/tools/ixck-x86/ixck_x86_harness.c" \
  "$OUT_DIR/ixck_x86.o" \
  -o "$OUT_DIR/ixck_x86_driver"

echo "=== [6/6] Differential Parity, PROT_READ mprotect Verification & Benchmarks ==="
for c in 0 1 2 3 4 5 6; do
  drv_out=$("$OUT_DIR/ixck_x86_driver" --selftest "$c")
  lean_out=$("$OUT_DIR/ixck_x86_lean_bench" --selftest "$c")
  echo "  case $c: $drv_out | $lean_out"
done
"$OUT_DIR/ixck_x86_driver" --verify-mprotect -t "$WORKERS" --reps 100 --boxed-w32
"$OUT_DIR/ixck_x86_driver" --bench-cases -t 1
"$OUT_DIR/ixck_x86_driver" --bench-cases -t "$WORKERS"
"$OUT_DIR/ixck_x86_lean_bench" --bench-cases
