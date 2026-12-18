#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

MODE=${1:-all}
OUT=/opt/dlami/nvme/ix-bench/e2e-compiled/hop1-v5
mkdir -p "$OUT"

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"

IX_COMPILE=/home/sam/repos/ix/.lake/build/bin/ix-compile
IXCC_AIUR=/home/sam/repos/ix/IxCCAiur/.lake/build/bin/ixcc-aiur
IX_PROVER=/home/sam/repos/ix/target/release/ix-prover

if [[ "$MODE" != "--pass2-from-p1" ]]; then
cat > "$OUT/Hop.lean" << 'EOF'
import IxCCAiur.Compression.FastLookup
import IxCCAiur.Compression.FastLookupExtra
import IxCCAiur.Compression.FastBoolFacts
import IxCCAiur.Compression.StarkWireWords
import IxCCAiur.Compression.Blake3BlocksBlk
import IxCCAiur.Compression.GoldilocksEquations
import IxCCAiur.Compression.VerifierNodeShapes
import IxCCAiur.Compression.CompressWrapPure

set_option autoImplicit false
open scoped Ix.Circuit
open StarkWire

namespace VerifierEntries

@[circuit_noinline]
def verifyCompressWrap (reserved statement : Digest32Words) (vk claims proof : ByteList) : Nat :=
  CompressWrapPure.verifyRootBytesWithFloor 1
    reserved.w0 reserved.w1 reserved.w2 reserved.w3 reserved.w4 reserved.w5 reserved.w6 reserved.w7
    statement.w0 statement.w1 statement.w2 statement.w3
    statement.w4 statement.w5 statement.w6 statement.w7 vk claims proof

end VerifierEntries
EOF

SEEDS="VerifierEntries.verifyCompressWrap,CompressionGoldilocksEquations.u32OfBytesFast,CompressionFastLookup.sysNodeLookup_eq_trie,CompressionFastLookup.vkGet_eq_trie,CompressionFastLookup.extGlListLookup_eq_trie,CompressionFastLookupExtra.v6MerkleLeafHashChecked_eq_fused,CompressionFastLookupExtra.optAffListLookup_eq_trie,CompressionFastLookupExtra.pairInList_eq_trie,CompressionFastLookupExtra.natInList_eq_trie,CompressionFastLookupExtra.bucketUpdate1pt_eq_fused,CompressionFastLookupExtra.bucketUpdate2pt_eq_fused,CompressionFastLookupExtra.bucketUpdate3pt_eq_fused,CompressionFastLookupExtra.readU64LE_eq_fast,CompressionFastLookupExtra.readU64VecN_eq_unroll4,FastBoolFacts.verifyBatchWithFloor_eq_fused_v2,FastBoolFacts.zwoClose_eq_fast,FastBoolFacts.liftTags_eq_fast,FastBoolFacts.liftLeSums_eq_fast,FastBoolFacts.addPairsWith_eq_fast,FastBoolFacts.addCliquePairs_eq_fast,FastBoolFacts.addCrossPairs_eq_fast,FastBoolFacts.addZwoList_eq_fast,Blake3BlocksBlk.blake3HashBlocksFuel_eq_blk,VerifierNodeShapes.sysNodeHasS2_eq_stage2Flag,VerifierNodeShapes.buildAffs_eq_step,StarkWire.takeBlock64_eq_takeBlock64',StarkWire.takeU32Word_eq_takeU32Word',CompressionGoldilocksEquations.glNeg_eq_mul,CompressionGoldilocksEquations.glIsZero_eq_add,CompressionGoldilocksEquations.glEq_eq_add,CompressionGoldilocksEquations.glInv_eq_fermat,StarkWire.u32OfNatMod_eq,CompressionGoldilocksEquations.u32OfBytes_eq_fast"

echo "=== [1/4] Export hop1-v5 closure (1024-term cap + FastLookupExtra + lane 59/60) ==="
lake -d IxCCAiur env "$IX_COMPILE" \
  --no-build "$OUT/Hop.lean" \
  --consts "$SEEDS" \
  --equations --word-equations \
  --out "$OUT/closure.ixe" \
  --equations-out "$OUT/source-equations.json" \
  --circuit-schedule-out "$OUT/source-schedule.json"

echo "=== [2/4] Resolve StarkWire.glValBytes + prepare 31 overrides + 11 certified intrinsics ==="
GL_VAL_BYTES_ADDR=$(lake -d IxCCAiur env lean --stdin << EOF
import IxCC.Src.AutoHints
#eval show IO Unit from do
  let bytes ← IO.FS.readBinFile "$OUT/closure.ixe"
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv bytes bytes.size bytes.size bytes.size)
  let named ← IO.ofExcept (IxCC.Src.AutoHints.extractNamedMap env)
  match named["StarkWire.glValBytes"]? with
  | some a => IO.println a.toHex
  | none => throw (IO.userError "StarkWire.glValBytes not found in closure")
EOF
)
echo "StarkWire.glValBytes address: $GL_VAL_BYTES_ADDR"

python3 -I - "$OUT" "$GL_VAL_BYTES_ADDR" << 'PY'
import json, os, sys

out = sys.argv[1]
gl_val_addr = sys.argv[2].strip()

overrides = [
    ("CompressWrapPure.sysNodeLookup", "CompressionFastLookup.sysNodeLookup_eq_trie"),
    ("StarkWire.vkGet", "CompressionFastLookup.vkGet_eq_trie"),
    ("CompressWrapPure.extGlListLookup", "CompressionFastLookup.extGlListLookup_eq_trie"),
    ("StarkWire.v6MerkleLeafHashChecked", "CompressionFastLookupExtra.v6MerkleLeafHashChecked_eq_fused"),
    ("CompressWrapPure.optAffListLookup", "CompressionFastLookupExtra.optAffListLookup_eq_trie"),
    ("CompressWrapPure.pairInList", "CompressionFastLookupExtra.pairInList_eq_trie"),
    ("CompressWrapPure.natInList", "CompressionFastLookupExtra.natInList_eq_trie"),
    ("CompressWrapPure.bucketUpdate1pt", "CompressionFastLookupExtra.bucketUpdate1pt_eq_fused"),
    ("CompressWrapPure.bucketUpdate2pt", "CompressionFastLookupExtra.bucketUpdate2pt_eq_fused"),
    ("CompressWrapPure.bucketUpdate3pt", "CompressionFastLookupExtra.bucketUpdate3pt_eq_fused"),
    ("StarkWire.readU64LE", "CompressionFastLookupExtra.readU64LE_eq_fast"),
    ("StarkWire.readU64VecN", "CompressionFastLookupExtra.readU64VecN_eq_unroll4"),
    ("CompressWrapPure.verifyBatchWithFloor", "FastBoolFacts.verifyBatchWithFloor_eq_fused_v2"),
    ("CompressWrapPure.zwoClose", "FastBoolFacts.zwoClose_eq_fast"),
    ("CompressWrapPure.liftTags", "FastBoolFacts.liftTags_eq_fast"),
    ("CompressWrapPure.liftLeSums", "FastBoolFacts.liftLeSums_eq_fast"),
    ("CompressWrapPure.addPairsWith", "FastBoolFacts.addPairsWith_eq_fast"),
    ("CompressWrapPure.addCliquePairs", "FastBoolFacts.addCliquePairs_eq_fast"),
    ("CompressWrapPure.addCrossPairs", "FastBoolFacts.addCrossPairs_eq_fast"),
    ("CompressWrapPure.addZwoList", "FastBoolFacts.addZwoList_eq_fast"),
    ("StarkWire.blake3HashBlocksFuel", "Blake3BlocksBlk.blake3HashBlocksFuel_eq_blk"),
    ("StarkWire.sysNodeHasS2", "VerifierNodeShapes.sysNodeHasS2_eq_stage2Flag"),
    ("CompressWrapPure.buildAffs", "VerifierNodeShapes.buildAffs_eq_step"),
    ("StarkWire.takeBlock64", "StarkWire.takeBlock64_eq_takeBlock64'"),
    ("StarkWire.takeU32Word", "StarkWire.takeU32Word_eq_takeU32Word'"),
    ("StarkWire.glNeg", "CompressionGoldilocksEquations.glNeg_eq_mul"),
    ("StarkWire.glIsZero", "CompressionGoldilocksEquations.glIsZero_eq_add"),
    ("StarkWire.glEq", "CompressionGoldilocksEquations.glEq_eq_add"),
    ("StarkWire.glInv", "CompressionGoldilocksEquations.glInv_eq_fermat"),
    ("StarkWire.u32OfNatMod", "StarkWire.u32OfNatMod_eq"),
    ("StarkWire.u32OfBytes", "CompressionGoldilocksEquations.u32OfBytes_eq_fast"),
]
over_defs = {d for d, _ in overrides}
j = json.load(open(os.path.join(out, "source-equations.json")))
kept = [e for e in j["equations"] if e.get("definition") not in over_defs]
j["equations"] = [{"definition": d, "equation": eq} for d, eq in overrides] + kept
json.dump(j, open(os.path.join(out, "equations.json"), "w"), indent=1)

sched = json.load(open(os.path.join(out, "source-schedule.json")))
allowed_intr = {
    "blake3.compress",
    "field.mul",
    "field.add",
    "field.sub",
    "goldilocks.ext_add",
    "goldilocks.ext_sub",
    "goldilocks.ext_mul",
    "goldilocks.to_u64_bytes",
    "goldilocks.ro_fold2pt",
    "goldilocks.ro_fold3pt",
}
new_by_addr = {}
kept_intr = []
for k, v in sched.get("byAddress", {}).items():
    row = {}
    intr = v.get("intrinsic")
    if intr in allowed_intr:
        row["intrinsic"] = intr
        row["inline"] = "never"
        kept_intr.append((k, intr))
    elif v.get("inline") == "never":
        row["inline"] = "never"
    if row:
        new_by_addr[k] = row

new_by_addr[gl_val_addr] = {"intrinsic": "field.of_u64_bytes", "inline": "never"}
kept_intr.append((gl_val_addr, "field.of_u64_bytes"))
assert len(kept_intr) == 11, f"expected 11 certified intrinsics, got {kept_intr}"
json.dump({"format": "ixcc/circuit-schedule/1", "byFun": {}, "byAddress": new_by_addr},
          open(os.path.join(out, "schedule.json"), "w"), indent=1)
json.dump({"format": "ixcc-aiur-certified-bindings/1", "bindings": []},
          open(os.path.join(out, "allowlist.json"), "w"), indent=1)
print(f"Prepared {len(overrides)} overrides, {len(new_by_addr)} schedule entries, 11 certified intrinsics: {sorted(x[1] for x in kept_intr)}")
PY

echo "=== [3/4] Compile hop1-v5 Pass-1 (ungrouped, exact chip names + --check-enables) ==="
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
    -o pass1.ixa \
    > compile-pass1.log 2>&1
)
tail -n 30 "$OUT/compile-pass1.log"

(
  cd "$OUT"
  "$IX_PROVER" codegen pass1.ixa hop1 Hop1 generated-p1 > codegen-p1.json
)
cat "$OUT/codegen-p1.json"

if [[ "$MODE" == "--pass1-only" ]]; then
  echo "=== hop1-v5 Pass-1 complete ==="
  exit 0
fi
fi

PGO=${PGO_JSON:-"$OUT/pgo-hop1.json"}
if [[ ! -s "$PGO" ]]; then
  echo "ERROR: missing PGO profile $PGO" >&2
  exit 1
fi

echo "=== [4/4] Compile hop1-v5 Pass-2 (PGO shrink grouping, --check-enables) ==="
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
    --profile-rows "$PGO" \
    --hot-row-threshold 500000 \
    --cold-row-threshold 50000 \
    --auto-group \
    --auto-group-policy shrink \
    --auto-group-max-members 32 \
    --vec-profile "$PGO" \
    --auto-vectorize \
    --vec-slot-mode streamed \
    --vec-max-width 96 \
    --vec-max-total-width 512 \
    --vec-ungroup-narrow \
    --vec-min-rows 500000 \
    --vec-max-lanes 16 \
    -o hop.ixa \
    > compile-pass2.log 2>&1
)
tail -n 30 "$OUT/compile-pass2.log"

lake -d IxCCAiur env lean --stdin << EOF
import Ix.Address.Pure
import Lean.Data.Json
#eval show IO Unit from do
  let pin ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "$OUT/hop.ixa.pin.json"))
  for flag in ["certified_build", "certified_artifact", "recursive_entry", "checked_enables"] do
    unless (pin.getObjValAs? Bool flag).toOption == some true do
      throw <| IO.userError s!"hop pin requires {flag}=true"
  unless (pin.getObjValAs? String "format").toOption == some "ixcc-aiur-pin/1" &&
      (pin.getObjValAs? String "entry").toOption == some "CompressWrap::verify_root" &&
      (pin.getObjValAs? (List String) "roots").toOption == some ["VerifierEntries.verifyCompressWrap"] do
    throw <| IO.userError "hop pin has wrong format, entry, or roots"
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
ls -lh "$OUT/generated/native/hop1.rs" "$OUT/hop.ixa" "$OUT/hop.ixa.pin.json"
