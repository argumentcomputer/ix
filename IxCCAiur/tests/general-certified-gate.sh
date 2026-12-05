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
if [[ ! -s "$output/natCase.ixa.pin.json" ]] ||
   ! grep -Fq '"row_cap": 549755813888' "$output/natCase.ixa.pin.json" ||
   ! grep -Fq '"static_hfuel_ok": true' "$output/natCase.ixa.pin.json"; then
  cat "$output/natCase.ixa.pin.json" >&2
  echo 'Expected S8-04 row_cap and static_hfuel_ok in natCase.ixa.pin.json' >&2
  exit 1
fi
echo 'natCase produced a certified package with S8-04 row_cap pin'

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

# S8-02 negative/positive controls: external --schedule contract & unauthenticated §7 CircuitMeta
cat > "$output/evil-sched-addr.json" <<'EOF'
{
  "format": "ixcc/circuit-schedule/1",
  "byAddress": {
    "0000000000000000000000000000000000000000000000000000000000000001": {
      "intrinsic": "blake3.hash"
    }
  }
}
EOF

cat > "$output/evil-sched-cfg.json" <<'EOF'
{
  "format": "ixcc/circuit-schedule/1",
  "aiurConfig": {
    "maxDegree": 5
  }
}
EOF

cat > "$output/good-sched-group.json" <<'EOF'
{
  "format": "ixcc/circuit-schedule/1",
  "groups": {
    "g0": []
  },
  "budget": {
    "maxChips": 64
  }
}
EOF

for tag in evil-sched-addr evil-sched-cfg; do
  rc=0
  "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
    --root natCase --args 5 --certified-build --no-params-entry \
    --schedule "$output/$tag.json" -o "$output/$tag.ixa" \
    > "$output/$tag.log" 2>&1 || rc=$?
  if [[ $rc != 1 || -e "$output/$tag.ixa" ]] ||
     ! grep -Fq 'rejects arbitrary --schedule' "$output/$tag.log"; then
    cat "$output/$tag.log" >&2
    echo "Expected --certified-build refusal for arbitrary --schedule ($tag, exit $rc)" >&2
    exit 1
  fi
  echo "S8-02 arbitrary --schedule refused ($tag)"
done

if ! "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
     --root natCase --args 5 --certified-build --no-params-entry \
     --schedule "$output/good-sched-group.json" -o "$output/good-sched-group.ixa" \
     > "$output/good-sched-group.log" 2>&1 ||
   [[ ! -s "$output/good-sched-group.ixa" ]] ||
   ! grep -Fq '[CERTIFIED]' "$output/good-sched-group.log"; then
  cat "$output/good-sched-group.log" >&2
  echo 'Expected certified grouping/budget --schedule to pass' >&2
  exit 1
fi
echo 'S8-02 certified grouping/budget --schedule accepted'

lake -d IxCCAiur env lean --run "$PWD/$fixtures/MakeSec7Fixture.lean" \
  "$PWD/$fixtures/natCase.ixe" \
  "$output/natCase-sec7-unauth.ixe" \
  "$output/wrong-allowlist.json" \
  "$output/non23-allowlist.json"

rc=0
"$driver" "$output/natCase-sec7-unauth.ixe" --equations "$fixtures/natCase.equations.json" \
  --root natCase --args 5 --certified-build --no-params-entry \
  -o "$output/sec7-unauth.ixa" > "$output/sec7-unauth.log" 2>&1 || rc=$?
if [[ $rc != 1 || -e "$output/sec7-unauth.ixa" ]] ||
   ! grep -Fq 'rejected unauthenticated §7/schedule intrinsic binding' "$output/sec7-unauth.log"; then
  cat "$output/sec7-unauth.log" >&2
  echo "Expected --certified-build refusal for unauthenticated §7 binding (exit $rc)" >&2
  exit 1
fi
echo 'S8-02 unauthenticated §7 CircuitMeta binding refused (empty allowlist)'

rc=0
"$driver" "$output/natCase-sec7-unauth.ixe" --equations "$fixtures/natCase.equations.json" \
  --root natCase --args 5 --certified-build --no-params-entry \
  --certified-bindings-allowlist "$output/wrong-allowlist.json" \
  -o "$output/sec7-wrong-al.ixa" > "$output/sec7-wrong-al.log" 2>&1 || rc=$?
if [[ $rc != 1 || -e "$output/sec7-wrong-al.ixa" ]] ||
   ! grep -Fq 'rejected unauthenticated §7/schedule intrinsic binding' "$output/sec7-wrong-al.log"; then
  cat "$output/sec7-wrong-al.log" >&2
  echo "Expected --certified-build refusal for wrong-address allowlist (exit $rc)" >&2
  exit 1
fi
echo 'S8-02 mismatched-address allowlist refused'

rc=0
"$driver" "$output/natCase-sec7-unauth.ixe" --equations "$fixtures/natCase.equations.json" \
  --root natCase --args 5 --certified-build --no-params-entry \
  --certified-bindings-allowlist "$output/non23-allowlist.json" \
  -o "$output/sec7-non23-al.ixa" > "$output/sec7-non23-al.log" 2>&1 || rc=$?
if [[ $rc != 1 || -e "$output/sec7-non23-al.ixa" ]] ||
   ! grep -Fq 'not one of the 23 certified bindings' "$output/sec7-non23-al.log"; then
  cat "$output/sec7-non23-al.log" >&2
  echo "Expected --certified-build refusal for non-23 allowlist entry (exit $rc)" >&2
  exit 1
fi
echo 'S8-02 non-23 allowlist entry refused'

# S8-04 negative/positive controls: --row-cap range & staticHfuelParametric pinning
for badcap in 0 549755813889; do
  rc=0
  "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
    --root natCase --args 5 --certified-build --no-params-entry \
    --row-cap "$badcap" -o "$output/bad-rowcap-$badcap.ixa" \
    > "$output/bad-rowcap-$badcap.log" 2>&1 || rc=$?
  if [[ $rc != 1 || -e "$output/bad-rowcap-$badcap.ixa" ]] ||
     ! grep -Fq 'requires 1 <= --row-cap <=' "$output/bad-rowcap-$badcap.log"; then
    cat "$output/bad-rowcap-$badcap.log" >&2
    echo "Expected --certified-build refusal for --row-cap $badcap (exit $rc)" >&2
    exit 1
  fi
  echo "S8-04 invalid --row-cap $badcap refused"
done

if ! "$driver" "$fixtures/natCase.ixe" --equations "$fixtures/natCase.equations.json" \
     --root natCase --args 5 --certified-build --no-params-entry \
     --row-cap 1048576 -o "$output/natCase-cap20.ixa" \
     > "$output/natCase-cap20.log" 2>&1 ||
   [[ ! -s "$output/natCase-cap20.ixa.pin.json" ]] ||
   ! grep -Fq '"row_cap": 1048576' "$output/natCase-cap20.ixa.pin.json" ||
   ! grep -Fq '"static_hfuel_ok": true' "$output/natCase-cap20.ixa.pin.json"; then
  cat "$output/natCase-cap20.log" >&2
  echo 'Expected --row-cap 1048576 to be pinned in natCase-cap20.ixa.pin.json' >&2
  exit 1
fi
echo 'S8-04 custom --row-cap 1048576 pinned cleanly'
