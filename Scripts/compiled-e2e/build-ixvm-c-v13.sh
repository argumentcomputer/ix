#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

if [[ -z "${LIBCLANG_PATH:-}" ]]; then
  exec nix develop --command bash "$0" "$@"
fi

E2E=/opt/dlami/nvme/ix-bench/e2e-compiled
OUT=${OUT:-$E2E/ixvm-c}
OUT_ART=${OUT_ART:-$OUT/ixvm-c-v13.ixa}
LOG=${LOG:-$OUT/compile-v13.log}
IXE=${IXE:-$OUT/pureVerify-317.ixe}
PROFILE_ROWS=${PROFILE_ROWS:-$OUT/pgo-ixvm-v13.json}
EXPECTED_ROOT_ADDRESS=${EXPECTED_ROOT_ADDRESS:-381959e21dbce4d1650d99e74d366034595ba2262a6ded9b8e38b39a8cd16bf6}
HOT_ROW_THRESHOLD=${HOT_ROW_THRESHOLD:-1000000}
COLD_ROW_THRESHOLD=${COLD_ROW_THRESHOLD:-125000}
AUTO_GROUP_MAX_MEMBERS=${AUTO_GROUP_MAX_MEMBERS:-64}
PROVER=${PROVER:-/home/sam/repos/ix/target/release/ix-prover}

if [[ ! -f "$IXE" ]]; then
  echo "error: missing $IXE (run build-ixvm-c-317.sh or export first)" >&2
  exit 1
fi
if [[ ! -f "$PROFILE_ROWS" ]]; then
  echo "error: missing $PROFILE_ROWS (run dump-ixvm-317-mathlib-pgo.sh first)" >&2
  exit 1
fi

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"

if [[ "${SKIP_LAKE_BUILD:-0}" != "1" ]]; then
  echo "=== [1/2] Build ixcc-aiur ==="
  lake -d IxCCAiur build ixcc-aiur
fi

ALLOWLIST_BLAKE3=$(jq -r .certified_bindings_allowlist_blake3 tools/ixvm-c.pin.json)
echo "=== [2/2] Compile certified ixvm-c-v13.ixa (profile=$PROFILE_ROWS) ==="
/usr/bin/time -v /home/sam/repos/ix/IxCCAiur/.lake/build/bin/ixcc-aiur \
  "$IXE" \
  --preset ixvm \
  --certified-build \
  --stream-elim \
  --certified-bindings-allowlist "$PWD/tools/ixvm-c.certified-bindings.json" \
  --certified-bindings-allowlist-digest "$ALLOWLIST_BLAKE3" \
  --expected-root-address "$EXPECTED_ROOT_ADDRESS" \
  --auto-group \
  --auto-group-policy balanced \
  --auto-group-max-members "$AUTO_GROUP_MAX_MEMBERS" \
  --profile-rows "$PROFILE_ROWS" \
  --hot-row-threshold "$HOT_ROW_THRESHOLD" \
  --cold-row-threshold "$COLD_ROW_THRESHOLD" \
  --max-hot-chips 200 \
  --root IxCCAiur.IxVM.verify \
  -o "$OUT_ART" \
  > "$LOG" 2>&1
tail -n 30 "$LOG"

"$PROVER" dump-vk "$OUT_ART" "$OUT/ixvm-c-v13.vk"
ACTUAL_ROOT=$(jq -r .root_address "${OUT_ART}.pin.json")
ACTUAL_PKG=$(jq -r .package_blake3 "${OUT_ART}.pin.json")
echo "VK_OK: artifact=$OUT_ART root_address=$ACTUAL_ROOT package_blake3=$ACTUAL_PKG"
