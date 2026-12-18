#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

OUT=${OUT:-/opt/dlami/nvme/ix-bench/e2e-compiled/ixvm-c}
OUT_ART=${OUT_ART:-$OUT/ixvm-c-317.ixa}
LOG=${LOG:-$OUT/compile-317.log}
mkdir -p "$OUT"

UPSTREAM_PINNED=${UPSTREAM_PINNED:-0}
EXPECTED_ROOT_ADDRESS=${EXPECTED_ROOT_ADDRESS:-}
PROFILE_ROWS=${PROFILE_ROWS:-}
HOT_ROW_THRESHOLD=${HOT_ROW_THRESHOLD:-160000}
COLD_ROW_THRESHOLD=${COLD_ROW_THRESHOLD:-20000}
AUTO_GROUP_MAX_MEMBERS=${AUTO_GROUP_MAX_MEMBERS:-64}

if [[ "$UPSTREAM_PINNED" == "1" ]]; then
  EXPECTED_ROOT_ADDRESS=$(jq -r .root_address tools/ixvm-c.pin.json)
  PROFILE_ROWS=${PROFILE_ROWS:-$PWD/tools/ixvm-c-pgo.json}
fi

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"

if [[ "${SKIP_LAKE_BUILD:-0}" != "1" ]]; then
  echo "=== [1/3] Build IxCK, ix-compile, IxCCAiur.IxVM.Schedule, and ixcc-aiur ==="
  lake build ix-compile
  lake -d IxCCAiur build IxCCAiur.IxVM.Schedule ixcc-aiur
fi

if [[ "${SKIP_EXPORT:-0}" != "1" ]]; then
  echo "=== [2/3] Export pureVerify-317.ixe (frontAutoCertified closure) ==="
  IXCC_LP=$(lake -d IxCCAiur env printenv LEAN_PATH)
  ROOT_LP=$(lake env printenv LEAN_PATH)
  MERGED_LP="${IXCC_LP}:${ROOT_LP}"

  /usr/bin/time -v env LEAN_PATH="$MERGED_LP" \
    /home/sam/repos/ix/.lake/build/bin/ix-compile \
    --no-build \
    IxCCAiur/IxCCAiur/IxVM/Schedule.lean \
    --consts IxCCAiur.IxVM.verify \
    --equations --word-equations \
    --out "$OUT/pureVerify-317.ixe"
fi

ALLOWLIST_BLAKE3=$(jq -r .certified_bindings_allowlist_blake3 tools/ixvm-c.pin.json)
ARGS=(
  "$OUT/pureVerify-317.ixe"
  --preset ixvm
  --certified-build
  --stream-elim
  --certified-bindings-allowlist "$PWD/tools/ixvm-c.certified-bindings.json"
  --certified-bindings-allowlist-digest "$ALLOWLIST_BLAKE3"
  --auto-group
  --auto-group-policy balanced
  --auto-group-max-members "$AUTO_GROUP_MAX_MEMBERS"
  --root IxCCAiur.IxVM.verify
  -o "$OUT_ART"
)

if [[ -n "$EXPECTED_ROOT_ADDRESS" ]]; then
  ARGS+=(--expected-root-address "$EXPECTED_ROOT_ADDRESS")
fi

if [[ -n "$PROFILE_ROWS" ]]; then
  echo "=== [3/3] Compile certified PGO ixvm-c (profile=$PROFILE_ROWS) ==="
  ARGS+=(
    --profile-rows "$PROFILE_ROWS"
    --hot-row-threshold "$HOT_ROW_THRESHOLD"
    --cold-row-threshold "$COLD_ROW_THRESHOLD"
  )
else
  echo "=== [3/3] Compile certified ixvm-c (static balanced auto-group, max-members=$AUTO_GROUP_MAX_MEMBERS; no --profile-rows) ==="
fi

/usr/bin/time -v /home/sam/repos/ix/IxCCAiur/.lake/build/bin/ixcc-aiur \
  "${ARGS[@]}" \
  > "$LOG" 2>&1
tail -n 35 "$LOG"

ACTUAL_ROOT=$(jq -r .root_address "${OUT_ART}.pin.json")
ACTUAL_PKG=$(jq -r .package_blake3 "${OUT_ART}.pin.json")
echo "built: artifact=$OUT_ART root_address=$ACTUAL_ROOT package_blake3=$ACTUAL_PKG"
if [[ "$UPSTREAM_PINNED" == "1" ]]; then
  EXPECTED_PKG=$(jq -r .package_blake3 tools/ixvm-c.pin.json)
  echo "upstream pin check: actual=$ACTUAL_PKG expected=$EXPECTED_PKG"
  if [[ "$ACTUAL_PKG" != "$EXPECTED_PKG" ]]; then
    echo "WARNING: $OUT_ART package_blake3 differs from tools/ixvm-c.pin.json" >&2
  fi
fi
