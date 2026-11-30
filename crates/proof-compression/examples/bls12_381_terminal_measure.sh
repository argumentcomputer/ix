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
# Status (2026-11-30, 64-core CPU box): step 1 succeeds (about 25 s, 4,567
# constants). Step 2 does not finish. With `--enable-guesses`, ixcc-aiur's
# front end grows past 285 GB RSS in under 4 minutes while it reads the proof
# closure of the `fq7MulDivMod` guess (`fq7MulDivMod_sound` /
# `fq7MulDivMod_complete`). A single-`fq7Mul` entry also passes 60 GB. Without
# guesses, the front end finishes in 3 s / 348 MB, then refuses the 381-bit
# literal (>= 2^56), as designed. So no SCS or gate count is produced yet.
# Set STOP_AFTER=2 to stop after step 2 and SKIP_COMPILE=1 to reuse step 1.
set -euo pipefail
REPO=${REPO:?} OUT=${OUT:?} ARGS_FILE=${ARGS_FILE:?}
NPP=${CARGO_TARGET_DIR:?}/release/examples/native_plonk_prove
ROOT=PairingPure.entryTerminalPairingBLS12381Flat
ENTRY=CompressFinal::verify_v1
ARGS=$(tr -d '\r\n' < "$ARGS_FILE")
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
  --enable-guesses --link-blake3 --schedule "$OUT/term.schedule.json" \
  --entry-name "$ENTRY" --assert-ok --skip-aiur-eval --args "$ARGS" \
  -o "$OUT/term.ixa" --advice-out "$OUT/term.advice.ixa" --stats

[ "${STOP_AFTER:-}" = 2 ] && exit 0
echo "== 3. stage schema (Rust execution of the real witness)"
t "$NPP" --stage-only --ixa "$OUT/term.ixa" --advice "$OUT/term.advice.ixa" \
  --entry "$ENTRY" --args "$ARGS" --curve bls12-381 --out "$OUT/stage"

echo "== 4. plonk_export --bls12-381"
t lake -d MultiStark exe plonk_export "$OUT/term.ixa" "$OUT/stage/stage.json" \
  "$OUT/term.ixscs" --bls12-381

echo "== 5. native PLONK prove + verify + Solidity export (DEV SRS)"
t /usr/bin/time -v "$NPP" "$OUT/term.ixscs" --curve bls12-381 --ixa "$OUT/term.ixa" \
  --advice "$OUT/term.advice.ixa" --entry "$ENTRY" --args "$ARGS" --out "$OUT/prove"
