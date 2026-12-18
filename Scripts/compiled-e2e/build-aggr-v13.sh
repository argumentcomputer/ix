#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

if [[ -z "${LIBCLANG_PATH:-}" ]]; then
  exec nix develop --command bash "$0" "$@"
fi

E2E=/opt/dlami/nvme/ix-bench/e2e-compiled
V12="$E2E/aggr-v12-fixed"
OUT=${OUT:-$E2E/aggr-v13}
IXVM_ART=${IXVM_ART:-$E2E/ixvm-c/ixvm-c-v13.ixa}
PGO_JSON=${PGO_JSON:-$OUT/pgo-v13-exact.json}
OVERRIDES_JSON=${OVERRIDES_JSON:-$V12/overrides.json}
AUTO_GROUP_POLICY=${AUTO_GROUP_POLICY:-shrink}
PROVER=${PROVER:-/home/sam/repos/ix/target/release/ix-prover}

mkdir -p "$OUT"
for f in "$IXVM_ART" "$PGO_JSON" "$OVERRIDES_JSON" "$PROVER"; do
  if [[ ! -f "$f" ]]; then
    echo "error: missing required file: $f" >&2
    exit 1
  fi
done

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"

if [[ "${SKIP_LAKE_BUILD:-0}" != "1" ]]; then
  echo "=== [0/3] Build ix-compile, FixedIxvm modules, fixed-ixvm-export, and ixcc-aiur ==="
  lake build ix-compile
  lake -d IxCCAiur build \
    IxCCAiur.Compression.FastBoolFacts \
    IxCCAiur.Compression.FixedIxvmPure \
    IxCCAiur.Compression.AggrSplitFixed \
    IxCCAiur.Compression.FixedIxvmExport \
    IxCCAiur.Compression.FastTiling2 \
    IxCCAiur.FixedIxvmLink \
    IxCCAiur.FixedIxvmLinkProof \
    IxCCAiur.CertifiedPassChain \
    IxCCAiur.Driver \
    IxCCAiur.CompilerCli \
    fixed-ixvm-export \
    ixcc-aiur
fi

echo "=== [1/3] Dump IxVM VK ($IXVM_ART) and export ixvm-tables.json ==="
if [[ ! -f "$OUT/ixvm.vk" || "${REUSE_VK:-0}" != "1" ]]; then
  "$PROVER" dump-vk "$IXVM_ART" "$OUT/ixvm.vk"
fi
/home/sam/repos/ix/IxCCAiur/.lake/build/bin/fixed-ixvm-export "$OUT/ixvm.vk" "$OUT/ixvm-tables.json"

echo "=== [2/3] Export fresh aggr-v13 split.ixe + schedule.json (20 certified intrinsics) ==="
cat > "$OUT/Seed.lean" << "LEANEOF"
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

SEEDS="AggrSplitFixed.verify,AggrSplit.verifySameVk_eq_fast,CompressionGoldilocksEquations.u32OfBytesFast,CompressionFastLookup.sysNodeLookup_eq_trie,CompressionFastLookup.vkGet_eq_trie,CompressionFastLookup.extGlListLookup_eq_trie,CompressionFastLookupExtra.v6MerkleLeafHashChecked_eq_fused,CompressionFastLookupExtra.optAffListLookup_eq_trie,CompressionFastLookupExtra.pairInList_eq_trie,CompressionFastLookupExtra.natInList_eq_trie,CompressionFastTiling2.bucketUpdate1pt_eq_via_2pt,CompressionFastLookupExtra.bucketUpdate2pt_eq_fused,CompressionFastLookupExtra.bucketUpdate3pt_eq_fused,CompressionFastLookupExtra.readU64LE_eq_fast,CompressionFastLookupExtra.readU64VecN_eq_unroll4,StarkWire.takeBlock64_eq_takeBlock64',CompressionFastTiling2.blake3U64RowLoop_eq_flat,CompressionFastTiling2.takeU64BlockChecked_eq_fast,CompressionFastTiling2.oodComposition_eq_memo,CompressionFastTiling2.extScale_eq_extMul,CompressionFastTiling2.mmcsVerifyMulti_eq_digest32,FastBoolFacts.verifyBatchWithFloor_eq_fused_v2,FastBoolFacts.verifyChildBatchWithFloor_eq_fast,FastBoolFacts.verifyShapePairStructural_eq_shared_vk,FastBoolFacts.zwoClose_eq_fast,FastBoolFacts.liftTags_eq_fast,FastBoolFacts.liftLeSums_eq_fast,FastBoolFacts.addPairsWith_eq_fast,FastBoolFacts.addCliquePairs_eq_fast,FastBoolFacts.addCrossPairs_eq_fast,FastBoolFacts.addZwoList_eq_fast,Blake3BlocksBlk.blake3HashBlocksFuel_eq_blk,AggrEnvelope.streamFits_eq_blk,AggrEnvelope.takePayload_eq_blk,AggrEnvelope.byteListLen_eq_blk,AggrEnvelope.pathTableLookup_eq_trie,VerifierNodeShapes.sysNodeHasS2_eq_stage2Flag,VerifierNodeShapes.buildAffs_eq_step,AggrAxiomMerge.aggrAssertAxiomsMerge_eq_verify,StarkWire.takeU32Word_eq_takeU32Word',CompressionGoldilocksEquations.glNeg_eq_mul,CompressionGoldilocksEquations.glIsZero_eq_add,CompressionGoldilocksEquations.glEq_eq_add,CompressionGoldilocksEquations.glInv_eq_fermat,StarkWire.u32OfNatMod_eq,CompressionGoldilocksEquations.u32OfBytes_eq_fast"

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
assert len(kept_intr) == 20, f"expected 20 (11 standard + 9 fixed_ixvm.*), got {kept_intr}"
json.dump({"format": "ixcc/circuit-schedule/1", "byFun": {}, "byAddress": new_by_addr},
          open(os.path.join(out, "schedule.json"), "w"), indent=1)
json.dump({"format": "ixcc-aiur-certified-bindings/1", "bindings": []},
          open(os.path.join(out, "allowlist.json"), "w"), indent=1)
PY

echo "=== [3/3] Compile certified aggr-v13 (policy=$AUTO_GROUP_POLICY, compiler default hot/vec caps) ==="
/usr/bin/time -v /home/sam/repos/ix/IxCCAiur/.lake/build/bin/ixcc-aiur \
  "$OUT/split.ixe" \
  --equation-overrides "$OVERRIDES_JSON" \
  --no-embedded-meta \
  --schedule "$OUT/schedule.json" \
  --root AggrSplitFixed.verify \
  --aggr-split-fixed-entry \
  --ixvm-tables "$OUT/ixvm-tables.json" \
  --certified-build \
  --certified-word-prims \
  --link-blake3 \
  --field-lower \
  --inline-fuse \
  --goldilocks-limb-fast \
  --goldilocks-limb-add \
  --certified-bindings-allowlist "$OUT/allowlist.json" \
  --profile-rows "$PGO_JSON" \
  --hot-row-threshold 500000 \
  --cold-row-threshold 50000 \
  --auto-group \
  --auto-group-policy "$AUTO_GROUP_POLICY" \
  --auto-group-max-members 32 \
  --vec-profile "$PGO_JSON" \
  --auto-vectorize \
  --vec-slot-mode streamed \
  --vec-max-width 96 \
  --vec-max-total-width 512 \
  --vec-ungroup-narrow \
  --vec-min-rows 500000 \
  --vec-max-lanes 16 \
  -o "$OUT/envelope.ixa" \
  > "$OUT/compile-v13.log" 2>&1
tail -n 30 "$OUT/compile-v13.log"

"$PROVER" dump-vk "$OUT/envelope.ixa" "$OUT/aggr.vk"
/home/sam/repos/ix/IxCCAiur/.lake/build/bin/fixed-ixvm-export --self-adm "$OUT/aggr.vk" "$OUT/envelope.ixa.self-adm.bin"
ACTUAL_PKG=$(jq -r .package_blake3 "$OUT/envelope.ixa.pin.json")
echo "VK_OK: artifact=$OUT/envelope.ixa package_blake3=$ACTUAL_PKG size=$(stat -c%s "$OUT/envelope.ixa") self_adm=$(stat -c%s "$OUT/envelope.ixa.self-adm.bin")"
