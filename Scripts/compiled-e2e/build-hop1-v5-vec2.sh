#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

SRC=/opt/dlami/nvme/ix-bench/e2e-compiled/hop1-v5
TIGHT=/opt/dlami/nvme/ix-bench/e2e-compiled/hop1-v5-tight
OUT=/opt/dlami/nvme/ix-bench/e2e-compiled/hop1-v5-vec2
rm -rf "$OUT"
mkdir -p "$OUT"

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"

IXCC_AIUR=/home/sam/repos/ix/IxCCAiur/.lake/build/bin/ixcc-aiur
IX_PROVER=/home/sam/repos/ix/target/release/ix-prover

cp "$SRC/closure.ixe" "$SRC/equations.json" "$SRC/schedule.json" "$SRC/allowlist.json" "$OUT/"
cp "$TIGHT/pgo-hop1-tight.json" "$OUT/pgo-hop1.json"

echo "=== Compile hop1-v5-vec2 (tight PGO + --vec-ungroup-narrow + max-lanes 2, max-total-width 128) ==="
(
  cd "$OUT"
  /usr/bin/time -v "$IXCC_AIUR" \
    closure.ixe \
    --equations equations.json \
    --root VerifierEntries.verifyCompressWrap \
    --certified-build \
    --recursive-entry \
    --no-params-entry \
    --certified-word-prims \
    --link-blake3 \
    --fuel-erase-min 36028797018963968 \
    --entry-name CompressWrap::verify_root \
    --field-lower \
    --no-inline-fuse \
    --goldilocks-limb-fast \
    --goldilocks-limb-add \
    --no-embedded-meta \
    --schedule schedule.json \
    --certified-bindings-allowlist allowlist.json \
    --check-enables \
    --stats \
    --profile-rows "$OUT/pgo-hop1.json" \
    --hot-row-threshold 150000 \
    --cold-row-threshold 15000 \
    --auto-group \
    --auto-group-policy shrink \
    --auto-group-max-members 32 \
    --vec-profile "$OUT/pgo-hop1.json" \
    --auto-vectorize \
    --vec-slot-mode streamed \
    --vec-max-width 64 \
    --vec-max-total-width 128 \
    --vec-ungroup-narrow \
    --vec-min-rows 500000 \
    --vec-max-lanes 2 \
    -o hop.ixa \
    > compile-vec2.log 2>&1
)
tail -n 25 "$OUT/compile-vec2.log"

lake -d IxCCAiur env lean --stdin << EOF
import Ix.Address.Pure
import Lean.Data.Json
#eval show IO Unit from do
  let pin ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "$OUT/hop.ixa.pin.json"))
  for flag in ["certified_build", "certified_artifact", "recursive_entry", "checked_enables"] do
    unless (pin.getObjValAs? Bool flag).toOption == some true do
      throw <| IO.userError s!"hop pin requires {flag}=true"
  let digest := toString (Address.blake3Pure (← IO.FS.readBinFile "$OUT/hop.ixa"))
  unless (pin.getObjValAs? String "package_blake3").toOption == some digest do
    throw <| IO.userError "package digest differs from compiler pin"
  IO.println s!"Pin verified OK: package_blake3={digest}"
EOF

(
  cd "$OUT"
  "$IX_PROVER" codegen hop.ixa hop1 Hop1 generated > codegen.json
)
cat "$OUT/codegen.json"
ls -lh "$OUT/hop.ixa" "$OUT/hop.ixa.pin.json"
