#!/usr/bin/env bash
# Run from the repository root after building ixcc-aiur.
set -euo pipefail
driver=${IXCC_AIUR:-IxCCAiur/.lake/build/bin/ixcc-aiur}
fixtures=IxCCAiur/tests/general-certified-gate
output=$(mktemp -d)
trap 'rm -rf -- "$output"' EXIT

lake -d IxCCAiur env lean "$PWD/$fixtures/Report.lean"

compile() {
  local root=$1
  "$driver" "$fixtures/$root.ixe" --equations "$fixtures/$root.equations.json" \
    --root "$root" --args 5 --certified-build --no-params-entry -o "$output/$root.ixa" \
    > "$output/$root.log" 2>&1
}

if ! compile natCase || [[ ! -s "$output/natCase.ixa" ]] ||
   ! grep -Fq '[CERTIFIED]' "$output/natCase.log" ||
   ! grep -Fq 'general-certified-checks: mandatoryOk=true' "$output/natCase.log"; then
  cat "$output/natCase.log" >&2
  echo 'Expected a certified package for natCase' >&2
  exit 1
fi
echo 'natCase produced a certified package'

for root in wordCase64 wordCase32 wordId64 wordCase64b; do
  rc=0
  compile "$root" || rc=$?
  if [[ $rc != 1 || -e "$output/$root.ixa" ]] ||
     ! grep -Eq 'ixcc-aiur: (canonical shape check failed|--certified-build \(general\) failed closed on:).*no package written' "$output/$root.log"; then
    cat "$output/$root.log" >&2
    echo "Expected a certified-build refusal for $root (exit $rc)" >&2
    exit 1
  fi
  echo "$root refused"
done
