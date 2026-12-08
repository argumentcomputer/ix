#!/usr/bin/env bash
# Certified compiled-IxVM integration & fail-closed policy gate.
# Run from the repository root after building `ixcc-aiur`.
set -euo pipefail

driver=${IXCC_AIUR:-IxCCAiur/.lake/build/bin/ixcc-aiur}
fixtures=IxCCAiur/tests/general-certified-gate
gate_dir=IxCCAiur/tests/certified-ixvm-gate
output=$(mktemp -d)
trap 'rm -rf -- "$output"' EXIT

# 1. Lean fail-closed policy guards on CertifiedCutoverReport.
lake -d IxCCAiur env lean "$PWD/$gate_dir/PolicyCheck.lean"
echo 'CertifiedCutoverReport fail-closed guards passed'

# 2a. Certified `--preset ixvm` policy acceptance for `--const-fold` and `--inline-fuse`.
# On the non-IxVM `natCase` fixture, these must NOT fail `certifiedPolicyError?` (they proceed
# past certified policy validation to `--params-entry` compilation).
accept_policy_case() {
  local label=$1
  shift
  local out_pkg="$output/$label.ixa"
  local log="$output/$label.log"
  local rc=0
  "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
    --root natCase --certified-build --preset ixvm "$@" -o "$out_pkg" \
    > "$log" 2>&1 || rc=$?
  if grep -Eq 'certified build forbids --(const-fold|inline-fuse)' "$log"; then
    cat "$log" >&2
    echo "Unexpected certified policy refusal for $label (exit $rc)" >&2
    exit 1
  fi
  echo "policy accepted ($rc): $label"
}

accept_policy_case preset-ixvm-default
accept_policy_case const-fold --const-fold
accept_policy_case inline-fuse --inline-fuse
accept_policy_case const-fold-inline-fuse --const-fold --inline-fuse --row-cap 137438953472

# 2b. Fail-closed `ixcc-aiur --certified-build --preset ixvm` policy refusals.
refuse_case() {
  local label=$1
  shift
  local out_pkg="$output/$label.ixa"
  local log="$output/$label.log"
  local rc=0
  "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
    --root natCase --certified-build --preset ixvm "$@" -o "$out_pkg" \
    > "$log" 2>&1 || rc=$?
  if [[ $rc == 0 || -e "$out_pkg" || -e "$out_pkg.pin.json" ]]; then
    cat "$log" >&2
    echo "Expected fail-closed refusal for $label (exit $rc)" >&2
    exit 1
  fi
  echo "refused ($rc): $label"
}

refuse_case fuel-erase-100 --fuel-erase-min 100
refuse_case goldilocks-limb-add --goldilocks-limb-add
refuse_case field-lower-limb-add --field-lower --goldilocks-limb-add
refuse_case params-stream-entry --params-stream-entry
refuse_case partial-eval --partial-eval
refuse_case auto-vectorize --auto-vectorize
refuse_case enable-guesses --enable-guesses
refuse_case max-degree --max-degree 5

# Also verify `--certified-build --no-params-entry --params-stream-entry` is refused.
rc=0
"$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
  --root natCase --certified-build --no-params-entry --params-stream-entry \
  -o "$output/stream-no-params.ixa" > "$output/stream-no-params.log" 2>&1 || rc=$?
if [[ $rc == 0 || -e "$output/stream-no-params.ixa" || -e "$output/stream-no-params.ixa.pin.json" ]]; then
  cat "$output/stream-no-params.log" >&2
  echo "Expected fail-closed refusal for --no-params-entry --params-stream-entry (exit $rc)" >&2
  exit 1
fi
echo "refused ($rc): no-params-entry + params-stream-entry"

# 3. Positive certified pin emission check (fast fixture).
"$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
  --root natCase --args 5 --certified-build --no-params-entry \
  -o "$output/natCase.ixa" > "$output/natCase.log" 2>&1
if [[ ! -s "$output/natCase.ixa" || ! -s "$output/natCase.ixa.pin.json" ]] ||
   ! grep -Fq '"certified_build": true' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"certified_artifact": true' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"const_fold": false' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"inline_fuse": false' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"entry_index": 0' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"fuel_erase_min": 36028797018963968' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"row_cap": 549755813888' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"static_hfuel_ok": true' "$output/natCase.ixa.pin.json"; then
  cat "$output/natCase.log" >&2
  cat "$output/natCase.ixa.pin.json" >&2 || true
  echo 'Expected certified pin metadata on natCase.ixa.pin.json' >&2
  exit 1
fi
echo 'certified pin metadata emission passed'

# 4. Rust `crates/ixvm` certified pin & `--params-entry` ABI positive + negative-tamper suite.
cargo test --locked -p ixvm --features stark
echo 'crates/ixvm certified pin & ABI suite passed'
