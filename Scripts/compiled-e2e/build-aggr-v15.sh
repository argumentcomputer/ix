#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

if [[ -z "${LIBCLANG_PATH:-}" ]]; then
  exec nix develop --command bash "$0" "$@"
fi

E2E=/opt/dlami/nvme/ix-bench/e2e-compiled
V12="$E2E/aggr-v12-fixed"
V13="$E2E/aggr-v13"
OUT=${OUT:-$E2E/aggr-v15-stream8}
IXVM_ART=${IXVM_ART:-$E2E/ixvm-c/ixvm-c-v13.ixa}
PGO_JSON=${PGO_JSON:-$OUT/pgo-v15.json}
OVERRIDES_JSON=${OVERRIDES_JSON:-$V12/overrides.json}
AUTO_GROUP_POLICY=${AUTO_GROUP_POLICY:-shrink}
CERTIFIED=${CERTIFIED:-0}
PROVER=${PROVER:-/home/sam/repos/ix/target/release/ix-prover}

mkdir -p "$OUT"
cp -f "$V13/ixvm.vk" "$OUT/ixvm.vk"
cp -f "$V13/ixvm-tables.json" "$OUT/ixvm-tables.json"

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"

if [[ "${SKIP_LAKE_BUILD:-0}" != "1" ]]; then
  echo "=== [0/3] Build Stream8 modules and ixcc-aiur ==="
  lake -d IxCCAiur build \
    IxCCAiur.Compression.StarkWireStream8 \
    IxCCAiur.Compression.AggrSplitFixed8 \
    IxCCAiur.DirectByteRead8 \
    IxCCAiur.AggrStreamABI \
    IxCCAiur.Driver \
    IxCCAiur.CompilerCli \
    ixcc-aiur
fi

if [[ "${SKIP_EXPORT:-0}" != "1" ]]; then
echo "=== [1/3] Export aggr-v15 split8.ixe + schedule.json ==="
cat > "$OUT/Seed.lean" << "LEANEOF"
import IxCCAiur.Compression.AggrSplitFixed8
import IxCCAiur.Compression.StarkWireStream8
import IxCCAiur.Compression.AggrSplitFixed
import IxCCAiur.Compression.FixedIxvmPure
import IxCCAiur.Compression.AggrSplit
import IxCCAiur.Compression.FastLookup
import IxCCAiur.Compression.FastLookupExtra
import IxCCAiur.Compression.FastTiling2
import IxCCAiur.Compression.FastBoolFacts
import IxCCAiur.Compression.StarkWireWords
import IxCCAiur.Compression.Blake3BlocksBlk
import IxCCAiur.Compression.GoldilocksEquations
import IxCCAiur.Compression.VerifierNodeShapes
import IxCCAiur.Compression.AggrAxiomMerge
LEANEOF

SEEDS="AggrSplitFixed8.verify,AggrSplit.verifySameVk_eq_fast,CompressionGoldilocksEquations.u32OfBytesFast,CompressionFastLookup.sysNodeLookup_eq_trie,CompressionFastLookup.vkGet_eq_trie,CompressionFastLookup.extGlListLookup_eq_trie,CompressionFastLookupExtra.v6MerkleLeafHashChecked_eq_fused,CompressionFastLookupExtra.optAffListLookup_eq_trie,CompressionFastLookupExtra.pairInList_eq_trie,CompressionFastLookupExtra.natInList_eq_trie,CompressionFastTiling2.bucketUpdate1pt_eq_via_2pt,CompressionFastLookupExtra.bucketUpdate2pt_eq_fused,CompressionFastLookupExtra.bucketUpdate3pt_eq_fused,CompressionFastLookupExtra.readU64LE_eq_fast,CompressionFastLookupExtra.readU64VecN_eq_unroll4,StarkWire.takeBlock64_eq_takeBlock64',CompressionFastTiling2.blake3U64RowLoop_eq_flat,CompressionFastTiling2.takeU64BlockChecked_eq_fast,CompressionFastTiling2.oodComposition_eq_memo,CompressionFastTiling2.extScale_eq_extMul,CompressionFastTiling2.mmcsVerifyMulti_eq_digest32,FastBoolFacts.verifyBatchWithFloor_eq_fused_v2,FastBoolFacts.verifyChildBatchWithFloor_eq_fast,FastBoolFacts.verifyShapePairStructural_eq_shared_vk,FastBoolFacts.zwoClose_eq_fast,FastBoolFacts.liftTags_eq_fast,FastBoolFacts.liftLeSums_eq_fast,FastBoolFacts.addPairsWith_eq_fast,FastBoolFacts.addCliquePairs_eq_fast,FastBoolFacts.addCrossPairs_eq_fast,FastBoolFacts.addZwoList_eq_fast,Blake3BlocksBlk.blake3HashBlocksFuel_eq_blk,AggrEnvelope.streamFits_eq_blk,AggrEnvelope.takePayload_eq_blk,AggrEnvelope.byteListLen_eq_blk,AggrEnvelope.pathTableLookup_eq_trie,VerifierNodeShapes.sysNodeHasS2_eq_stage2Flag,VerifierNodeShapes.buildAffs_eq_step,AggrAxiomMerge.aggrAssertAxiomsMerge_eq_verify,StarkWire.takeU32Word_eq_takeU32Word',CompressionGoldilocksEquations.glNeg_eq_mul,CompressionGoldilocksEquations.glIsZero_eq_add,CompressionGoldilocksEquations.glEq_eq_add,CompressionGoldilocksEquations.glInv_eq_fermat,StarkWire.u32OfNatMod_eq,CompressionGoldilocksEquations.u32OfBytes_eq_fast"

IXCC_LP=$(lake -d IxCCAiur env printenv LEAN_PATH)
ROOT_LP=$(lake env printenv LEAN_PATH)
MERGED_LP="${IXCC_LP}:${ROOT_LP}"

env LEAN_PATH="$MERGED_LP" /home/sam/repos/ix/.lake/build/bin/ix-compile \
  --no-build "$OUT/Seed.lean" \
  --consts "$SEEDS" \
  --equations --word-equations \
  --out "$OUT/split.ixe" \
  --circuit-schedule-out "$OUT/source-schedule.json"

GL_VAL_BYTES_ADDR=$(lake -d IxCCAiur env lean --stdin << LEANEOF
import IxCC.Src.AutoHints
#eval show IO Unit from do
  let bytes ← IO.FS.readBinFile "$OUT/split.ixe"
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv bytes bytes.size bytes.size bytes.size)
  let named ← IO.ofExcept (IxCC.Src.AutoHints.extractNamedMap env)
  match named["StarkWire.glValBytes"]? with
  | some a => IO.println a.toHex
  | none => throw (IO.userError "StarkWire.glValBytes not found in closure")
LEANEOF
)

python3 -I - "$OUT" "$GL_VAL_BYTES_ADDR" << "PY"
import json, sys, os
out = sys.argv[1]
gl_val_addr = sys.argv[2].strip()
sched = json.load(open(os.path.join(out, "source-schedule.json")))
allowed_intr = {
    "blake3.compress", "field.mul", "field.add", "field.sub",
    "goldilocks.ext_add", "goldilocks.ext_sub", "goldilocks.ext_mul",
    "goldilocks.to_u64_bytes", "goldilocks.ro_fold2pt", "goldilocks.ro_fold3pt",
    "fixed_ixvm.meta", "fixed_ixvm.node", "fixed_ixvm.id", "fixed_ixvm.lookup",
    "fixed_ixvm.circuit", "fixed_ixvm.tlimb", "fixed_ixvm.prep_cap",
    "fixed_ixvm.weight", "fixed_ixvm.rom_width",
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
print("kept intrinsics:", len(kept_intr), sorted(i for _, i in kept_intr))
assert len(kept_intr) == 20, f"expected 20, got {kept_intr}"
json.dump({"format": "ixcc/circuit-schedule/1", "byFun": {}, "byAddress": new_by_addr},
          open(os.path.join(out, "schedule.json"), "w"), indent=1)
json.dump({"format": "ixcc-aiur-certified-bindings/1", "bindings": []},
          open(os.path.join(out, "allowlist.json"), "w"), indent=1)
PY
fi

ARGS=(
  "$OUT/split.ixe"
  --equation-overrides "$OVERRIDES_JSON"
  --no-embedded-meta
  --schedule "$OUT/schedule.json"
  --root AggrSplitFixed8.verify
  --aggr-split-fixed8-entry
  --ixvm-tables "$OUT/ixvm-tables.json"
  --certified-word-prims
  --link-blake3
  --field-lower
  --inline-fuse
  --goldilocks-limb-fast
  --goldilocks-limb-add
  --certified-bindings-allowlist "$OUT/allowlist.json"
  --auto-group
  --auto-group-policy "$AUTO_GROUP_POLICY"
  --auto-group-max-members 32
  -o "$OUT/envelope.ixa"
)
if [[ "$CERTIFIED" == "1" ]]; then
  ARGS+=(--certified-build)
else
  ARGS+=(--uncertified --certified-compile --front-noinline --max-hot-chips 48 --vec-max-chips 40 --fuel-erase-min 36028797018963968)
fi
if [[ -f "$PGO_JSON" ]]; then
  ARGS+=(
    --profile-rows "$PGO_JSON"
    --hot-row-threshold 500000
    --cold-row-threshold 50000
    --vec-profile "$PGO_JSON"
    --auto-vectorize
    --vec-slot-mode streamed
    --vec-max-width 96
    --vec-max-total-width 512
    --vec-ungroup-narrow
    --vec-min-rows 500000
    --vec-max-lanes 16
  )
fi

echo "=== [2/3] Compile aggr-v15-stream8 (certified=$CERTIFIED, pgo=$(test -f "$PGO_JSON" && echo yes || echo no)) ==="
/usr/bin/time -v systemd-run --user --scope -p MemoryMax=48G -p MemorySwapMax=0 -- \
  stdbuf -oL -eL /home/sam/repos/ix/IxCCAiur/.lake/build/bin/ixcc-aiur \
  "${ARGS[@]}" \
  > "$OUT/compile-v15.log" 2>&1
tail -n 30 "$OUT/compile-v15.log"

echo "=== [3/3] Dump VK + self-adm sidecar ==="
"$PROVER" dump-vk "$OUT/envelope.ixa" "$OUT/aggr.vk"
/home/sam/repos/ix/IxCCAiur/.lake/build/bin/fixed-ixvm-export --self-adm "$OUT/aggr.vk" "$OUT/envelope.ixa.self-adm.bin"
echo "VK_OK: artifact=$OUT/envelope.ixa size=$(stat -c%s "$OUT/envelope.ixa") self_adm=$(stat -c%s "$OUT/envelope.ixa.self-adm.bin")"
