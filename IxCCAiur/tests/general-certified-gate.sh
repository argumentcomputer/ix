#!/usr/bin/env bash
# Run from the repository root after building ixcc-aiur.
set -euo pipefail
driver=${IXCC_AIUR:-IxCCAiur/.lake/build/bin/ixcc-aiur}
fixtures=IxCCAiur/tests/general-certified-gate
output=$(mktemp -d)
trap 'rm -rf -- "$output"' EXIT

# 1. Unit check GeneralCertifiedReport fail-closed refusal guards.
lake -d IxCCAiur env lean "$PWD/$fixtures/Report.lean"

compile_default() {
  local root=$1
  local out_path=$2
  local log_path=$3
  "$driver" "$fixtures/$root.ixe" --equations "$fixtures/$root.equations.json" \
    --root "$root" --args 5 -o "$out_path" \
    > "$log_path" 2>&1
}

compile_explicit_certified() {
  local root=$1
  local out_path=$2
  local log_path=$3
  "$driver" "$fixtures/$root.ixe" --equations "$fixtures/$root.equations.json" \
    --root "$root" --args 5 --certified-build --no-params-entry -o "$out_path" \
    > "$log_path" 2>&1
}

# 2. Certified-by-default test (B-3 + B-5): bare flags must produce a certified package with groundCheck ok.
if ! compile_default natCase "$output/natCase.default.ixa" "$output/natCase.default.log" ||
   [[ ! -s "$output/natCase.default.ixa" ]] ||
   [[ ! -s "$output/natCase.default.ixa.pin.json" ]] ||
   ! grep -Fq '[CERTIFIED]' "$output/natCase.default.log" ||
   ! grep -Fq 'ground-check: ok' "$output/natCase.default.log" ||
   ! grep -Fq 'general-certified-checks: mandatoryOk=true' "$output/natCase.default.log" ||
   ! grep -Fq '"certified_build": true' "$output/natCase.default.ixa.pin.json" ||
   ! grep -Fq '"certified_artifact": true' "$output/natCase.default.ixa.pin.json" ||
   ! grep -Fq '"ground_check_ok": true' "$output/natCase.default.ixa.pin.json"; then
  cat "$output/natCase.default.log" >&2
  if [[ -f "$output/natCase.default.ixa.pin.json" ]]; then
    cat "$output/natCase.default.ixa.pin.json" >&2
  fi
  echo 'Expected default certified package for natCase' >&2
  exit 1
fi
echo 'natCase produced a certified package under default flags'

# 3. Explicit --certified-build --no-params-entry parity, --grounded-front, pin digest check & 1-byte tamper detection (B-8).
if ! compile_explicit_certified natCase "$output/natCase.explicit.ixa" "$output/natCase.explicit.log" ||
   ! cmp -s "$output/natCase.default.ixa" "$output/natCase.explicit.ixa"; then
  cat "$output/natCase.explicit.log" >&2
  echo 'Expected bit-for-bit identical package between default and explicit certified flags' >&2
  exit 1
fi

if ! "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
     --root natCase --args 5 --grounded-front -o "$output/natCase.grounded.ixa" \
     > "$output/natCase.grounded.log" 2>&1 ||
   [[ ! -s "$output/natCase.grounded.ixa" ]] ||
   ! grep -Fq 'ground-check: ok' "$output/natCase.grounded.log" ||
   ! grep -Fq '"ground_check_ok": true' "$output/natCase.grounded.ixa.pin.json"; then
  cat "$output/natCase.grounded.log" >&2
  echo 'Expected --grounded-front certified package for natCase' >&2
  exit 1
fi
echo 'natCase succeeded under explicit --grounded-front'

pin_digest=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["package_blake3"])' "$output/natCase.default.ixa.pin.json")
explicit_digest=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["package_blake3"])' "$output/natCase.explicit.ixa.pin.json")
if [[ -z "$pin_digest" || "$pin_digest" != "$explicit_digest" ]]; then
  echo "Pin package_blake3 mismatch: default=$pin_digest explicit=$explicit_digest" >&2
  exit 1
fi

# Verify pin digest matches actual package bytes and 1-byte tamper triggers digest-drift detection.
cp "$output/natCase.default.ixa" "$output/natCase.tampered.ixa"
python3 -c '
import sys
p = sys.argv[1]
data = bytearray(open(p, "rb").read())
data[-1] ^= 0x01
open(p, "wb").write(data)
' "$output/natCase.tampered.ixa"

cat <<EOF > "$output/CheckDigest.lean"
import IxCCAiur.Driver

def main : IO Unit := do
  let orig ← IO.FS.readBinFile "$output/natCase.default.ixa"
  let tamp ← IO.FS.readBinFile "$output/natCase.tampered.ixa"
  let dOrig := IxCC.AiurBackend.Driver.blake3Hex orig
  let dTamp := IxCC.AiurBackend.Driver.blake3Hex tamp
  let expected := "$pin_digest"
  if dOrig != expected then
    throw (IO.userError s!"package_blake3 mismatch: actual={dOrig} pin={expected}")
  if dTamp == expected then
    throw (IO.userError "digest-drift check failed: tampered package matched pinned digest")
EOF
lake -d IxCCAiur env lean --run "$output/CheckDigest.lean"
echo "natCase package_blake3 verified ($pin_digest) and 1-byte tamper detected"

# 4. Fail-closed refusal of uncertified passes without --uncertified.
for bad_flag in --inline-fuse --const-fold --skip-shape-check; do
  rc=0
  "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
    --root natCase --args 5 "$bad_flag" -o "$output/natCase.bad.$bad_flag.ixa" \
    > "$output/natCase.bad.$bad_flag.log" 2>&1 || rc=$?
  if [[ $rc != 1 || -e "$output/natCase.bad.$bad_flag.ixa" ]]; then
    cat "$output/natCase.bad.$bad_flag.log" >&2
    echo "Expected certified refusal for natCase with $bad_flag (exit $rc)" >&2
    exit 1
  fi
  echo "natCase with $bad_flag refused"
done

# 5. Fail-closed refusal on all four word fixtures under default certified mode.
for root in wordCase64 wordCase32 wordId64 wordCase64b; do
  rc=0
  compile_default "$root" "$output/$root.ixa" "$output/$root.log" || rc=$?
  if [[ $rc != 1 || -e "$output/$root.ixa" ]] ||
     ! grep -Eq 'ixcc-aiur: (grounded front check failed|ground-check failed closed|canonical shape check failed|--certified-build \(general\) failed closed on:).*no package written' "$output/$root.log"; then
    cat "$output/$root.log" >&2
    echo "Expected a default certified-build refusal for $root (exit $rc)" >&2
    exit 1
  fi
  echo "$root refused under default certified mode"
done

# 6. Explicit --typed --uncertified opt-out succeeds and stamps certified_build=false (B-3).
if ! "$driver" "$fixtures/wordCase64.ixe" --equations "$fixtures/wordCase64.equations.json" \
     --root wordCase64 --args 5 --typed --uncertified -o "$output/wordCase64.uncert.ixa" \
     > "$output/wordCase64.uncert.log" 2>&1 ||
   [[ ! -s "$output/wordCase64.uncert.ixa" ]] ||
   ! grep -Fq '[UNCERTIFIED]' "$output/wordCase64.uncert.log" ||
   ! grep -Fq '"certified_build": false' "$output/wordCase64.uncert.ixa.pin.json"; then
  cat "$output/wordCase64.uncert.log" >&2
  echo 'Expected explicit --typed --uncertified opt-out to succeed for wordCase64' >&2
  exit 1
fi
echo 'wordCase64 succeeded under explicit --typed --uncertified opt-out'
