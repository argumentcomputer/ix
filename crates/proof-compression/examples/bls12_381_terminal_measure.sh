#!/usr/bin/env bash
# Measure the real 381-bit BLS12-381 terminal pairing circuit
# (`PairingPure.entryTerminalPairingBLS12381Flat`) end to end on CPU:
#   Lean -> Ixon closure (`ix compile`) -> Formal Aiur (`ixcc-aiur --field bls12-381`)
#   -> stage schema (`native_plonk_prove --stage-only`) -> `ix-aiur-scs-v1`
#   (`plonk_export --bls12-381`) -> native PLONK prove/verify + Solidity export
#   (`native_plonk_prove`, known-trapdoor DEV SRS).
#
# Inputs: REPO (repository root, Lean/Lake/cargo already built), OUT (work dir),
# ARGS_FILE (147 comma-separated words from `bls12_381_terminal_args`),
# CARGO_TARGET_DIR (where `native_plonk_prove` was built).
# DEV SRS ONLY: the PLONK proving/verifying key comes from
# `Srs::unsafe_dev_setup`, NOT a ceremony. Do not deploy the exported verifier.
#
# Status (2026-11-30, 64-core CPU box), pairing-only entry
# (`ROOT=PairingPure.entryPairingCheckBLS12381Flat ARGS_SKIP=33`):
#   1. ix compile: ~20 s.
#   2. ixcc-aiur: ~2-3 min, <1 GB RSS. 76 chips, guess rewritten, world check ok;
#      FIR evaluates the real vector to 1.
#   3. stage: ~55 s, ~6 GB RSS. Rust execution with `--native-fq7-guess`; every guess
#      answer passes the in-circuit checker. Execution heights: 72.5M rows, 983M cells
#      (2^29.9); `mul_56`, `sub_borrow_56`, `check_u56` and `divmod_56` take 2^24 rows each.
#   4. plonk_export: stageOk, finalOk, linkOkF and betaOk all pass (4-7 min), but the
#      SCS needs about 4.42e9 wires (4,420,747,768 as run here; 4,418,850,480 without
#      `--link-blake3`), and the exporter then aborts with a stack overflow
#      while emitting gates. Even without that crash, more than 2^32 wires exceeds the
#      format's u32 wire ids, the BLS12-381 Fr 2-adic domain limit (2^32), and the Filecoin
#      SRS (2^28 - 2). Steps 4-5 cannot complete for this circuit.
# Full entry (`entryTerminalPairingBLS12381Flat`, with the BLAKE3 claim binding):
#   step 2 was still in the Aiur optimizer after >1 h at ~1 GB.
# Set STOP_AFTER=2 to stop after step 2, and SKIP_COMPILE=1 to reuse step 1.
set -euo pipefail
REPO=${REPO:?} OUT=${OUT:?} ARGS_FILE=${ARGS_FILE:?}
NPP=${CARGO_TARGET_DIR:?}/release/examples/native_plonk_prove
ROOT=${ROOT:-PairingPure.entryTerminalPairingBLS12381Flat}
ENTRY=CompressFinal::verify_v1
ARGS=$(tr -d '\r\n' < "$ARGS_FILE" | cut -d, -f$(( ${ARGS_SKIP:-0} + 1 ))-)
mkdir -p "$OUT"
cd "$REPO"
t() {
  local s; s=$(date +%s%N); "$@"
  echo "[time] $1 ${2:-}: $(( ($(date +%s%N) - s) / 1000000 )) ms" >&2
}

if [ -z "${SKIP_COMPILE:-}" ]; then
echo "== 1. ix compile (closure of $ROOT)"
t lake -d IxCCAiur env "$REPO/.lake/build/bin/ix" compile --no-build \
  IxCCAiur/Compression/PairingPure.lean --consts "$ROOT" \
  --out "$OUT/term.ixe" --equations-out "$OUT/term.equations.json" \
  --circuit-schedule-out "$OUT/term.schedule.json" \
  --circuit-guesses-out "$OUT/term.guesses.json"
fi

echo "== 2. ixcc-aiur (BLS12-381 Fr, guesses, BLAKE3 linked, assert-ok)"
t lake -d IxCCAiur exe ixcc-aiur "$OUT/term.ixe" --equations "$OUT/term.guesses.json" \
  --root "$ROOT" --field bls12-381 --typed --inline-fuse --field-lower \
  --enable-guesses --front-noinline --link-blake3 --schedule "$OUT/term.schedule.json" \
  --entry-name "$ENTRY" --assert-ok --skip-aiur-eval --args "$ARGS" \
  -o "$OUT/term.ixa" --advice-out "$OUT/term.advice.ixa" --stats

[ "${STOP_AFTER:-}" = 2 ] && exit 0
echo "== 3. stage schema (Rust execution of the real witness)"
t "$NPP" --stage-only --ixa "$OUT/term.ixa" --native-fq7-guess \
  --entry "$ENTRY" --args "$ARGS" --curve bls12-381 --out "$OUT/stage"

echo "== 4. plonk_export --bls12-381"
t lake -d MultiStark exe plonk_export "$OUT/term.ixa" "$OUT/stage/stage.json" \
  "$OUT/term.ixscs" --bls12-381

echo "== 5. native PLONK prove + verify + Solidity export (DEV SRS)"
t /usr/bin/time -v "$NPP" "$OUT/term.ixscs" --curve bls12-381 --ixa "$OUT/term.ixa" \
  --native-fq7-guess --entry "$ENTRY" --args "$ARGS" --out "$OUT/prove"
