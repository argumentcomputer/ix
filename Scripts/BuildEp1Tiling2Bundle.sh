#!/usr/bin/env bash
# Reproducibly build a 5-hop `lean-tiling2-v1` Endpoint 1 compression bundle
# (`bundle.json`, hop `.ixa` packages, `layout.json`, `fixed.bin`, `tables.bin`)
# compatible with the pinned `aggregation-c` verifying key (`tools/formal-aiur.keys`)
# and CPU-provable on a 64-core / 512 GiB host without a GPU.
#
# Ladder shape (intermediate hops use W=12 => 16 narrow lookups <= 16
# `StarkVerifierOuterHop` vectorization lane bound; final outer Hop 5 is a single
# `2^23`-row shard at W=24, total `lb=4` LDEs ~286 GiB):
#   Hop 1 (wide):    `CompressWrap` (`compact`: lb=4, q=55, qpow=30, mla=3, lfp=8)
#                    Accepts any aggregate root (`aggregation-c`, `aggregation`, `CheckEnv`, `Catalog`).
#   Hop 2 (tiling2): `FixedHop(hop1_vk)`, W=12, 6 narrow shards, 53 wide units, 2 compact tables, `binary` FRI (lb=2).
#   Hop 3 (tiling2): `FixedHop(hop2_vk)`, W=12, 6 narrow shards, 12 wide units, 2 compact tables, `binary` FRI (lb=2).
#   Hop 4 (tiling2): `FixedHop(hop3_vk)`, W=12, 3 narrow shards,  2 wide units, 2 compact tables, `binary` FRI (lb=2) -> 15 KB VK / 3.2 MB proof.
#   Hop 5 (outer):   `FixedHop(hop4_vk)`, W=24, 1 narrow shard (<= 2^23), 41 wide units, 2 compact tables, `lb=4` profiles.
#
# Usage:
#   Scripts/BuildEp1Tiling2Bundle.sh --root-dir <ROOT_EXPORT_DIR> [--out-dir /tmp/ep1-tiling2-bundle] [--work-dir /tmp/ep1-tiling2-work] [--update-pins]
#
# Where `<ROOT_EXPORT_DIR>` contains `root-vk.bin`, `root-claims.bin`, and `root-proof.bin`
# exported from any 1-trace-shard `aggregation-c` root via:
#   cargo run --release --features parallel,aiur/native -p ix-prover --example export_root -- extract <ROOT_ADDR> <ROOT_EXPORT_DIR>

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROOT_DIR=""
OUT_DIR="/tmp/ep1-tiling2-bundle"
WORK_DIR="/tmp/ep1-tiling2-work"
UPDATE_PINS=0
CPU_FLAG="--cpu"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root-dir)
      ROOT_DIR="$2"
      shift 2
      ;;
    --out-dir)
      OUT_DIR="$2"
      shift 2
      ;;
    --work-dir)
      WORK_DIR="$2"
      shift 2
      ;;
    --gpu-device)
      CPU_FLAG="--device $2"
      shift 2
      ;;
    --update-pins)
      UPDATE_PINS=1
      shift
      ;;
    -h|--help)
      sed -n '2,22p' "$0"
      exit 0
      ;;
    *)
      echo "error: unknown argument '$1'" >&2
      exit 2
      ;;
  esac
done

if [[ -z "$ROOT_DIR" ]]; then
  echo "error: --root-dir <EXPORTED_ROOT_DIR> is required" >&2
  exit 2
fi

for f in root-vk.bin root-claims.bin root-proof.bin; do
  if [[ ! -f "$ROOT_DIR/$f" ]]; then
    echo "error: missing $ROOT_DIR/$f" >&2
    exit 2
  fi
done

STARK_EXPORT="$REPO_ROOT/MultiStark/.lake/build/bin/stark-export"
TILING_EXPORT2="$REPO_ROOT/MultiStark/.lake/build/bin/tiling_export2"
TILING2_SIZE="$REPO_ROOT/target/release/examples/tiling2_size"
KEY_PARITY="$REPO_ROOT/.lake/build/bin/key-parity"

echo "[ep1-tiling2] Building required Lean and Rust binaries..."
(cd "$REPO_ROOT" && lake build multiStark/stark-export multiStark/tiling_export2 key-parity)
(cd "$REPO_ROOT" && cargo build --release --features parallel,aiur/native -p stark-shrinker --example tiling2_size)

mkdir -p "$WORK_DIR" "$OUT_DIR"

# Deterministic conflict-free wide-unit lists for Hops 2, 3, 4, 5 (all verified against
# `chooseCarriers` channel exclusivity and `StarkVerifierOuterHop` <= 16 pull lanes).
HOP2_WIDE_JSON='["Blake3::compress","Blake3::g_function","Blake3::take_block","Blake3::take_u32","StarkHash::b3_w4_onto","StarkVerifier::b8_onto","SystemDeserialize::read_vk_u16","SystemDeserialize::read_vk_u8","UInt32::less_than_fields","SystemDeserialize::read_nodes_n","SystemDeserialize::read_node_ids_n","SystemDeserialize::node_deg","VkDigest::lookup_jumps","${\"name\":\"Lists::drop\",\"types\":[\"field\"]}","SystemDeserialize::node_tdeg","SystemDeserialize::plain_prefix_len","SystemDeserialize::args_max_deg","VkDigest::ids_onto","VkDigest::degree","VkDigest::node_onto","StarkHash::b3_dk_next_layer","StarkHash::b3_dk_hash_blocks","ProofDeserialize::read_u64_vec_n","ProofDeserialize::read_ext_vec_n","StarkVerifier::build_affs","StarkVerifier::aff_lookup_jumps","StarkVerifier::aff_terms_add","${\"name\":\"Lists::drop\",\"types\":[{\"named\":{\"args\":[],\"name\":\"SystemDeserialize::SysNode\"}}]}","StarkVerifier::circuit_lane_pulls_loop","StarkVerifier::scan_vbool_lite","StarkVerifier::collect_mul_factors","StarkVerifier::field_in_list","StarkVerifier::partition_aff_terms","StarkVerifier::collect_ancestors","StarkVerifier::pair_in_list","StarkVerifier::aff_terms_eq","StarkVerifier::score_mbool_peel","StarkVerifier::process_pair_dir","StarkVerifier::zwo_step_inner","StarkVerifier::try_lift_triple_perm","StarkVerifier::lift_tags_inner","${\"name\":\"Lists::concat\",\"types\":[\"field\"]}","Pcs::ext_row_onto","StarkVerifier::eval_at","StarkVerifier::logup_fingerprint","StarkVerifier::triple_mul","StarkHash::b3_rows_chunks","Pcs::select_rows","Pcs::select_rows_le","Mmcs::mmcs_compress","Pcs::ro_fold_2pt","Pcs::ro_fold_3pt","Pcs::bucket_update_1pt"]'
HOP3_WIDE_JSON='["Blake3::compress","Blake3::g_function","Blake3::take_u32","SystemDeserialize::read_nodes_n","VkDigest::lookup_jumps","ProofDeserialize::read_u64_vec_n","StarkVerifier::build_affs","StarkVerifier::aff_lookup_jumps","StarkHash::b3_rows_chunks","Pcs::select_rows","Pcs::ro_fold_2pt","Pcs::ro_fold_3pt"]'
HOP4_WIDE_JSON='["Blake3::g_function","Blake3::compress"]'
HOP5_WIDE_JSON='["Blake3::compress","Blake3::g_function","Blake3::take_block","Blake3::take_u32","SystemDeserialize::read_nodes_n","VkDigest::lookup_jumps","VkDigest::node_onto","StarkHash::b3_dk_next_layer","StarkHash::b3_dk_hash_blocks","ProofDeserialize::read_u64_vec_n","ProofDeserialize::read_ext_vec_n","ProofDeserialize::read_digest_vec_at_n","StarkVerifier::build_affs","StarkVerifier::aff_lookup_jumps","Pcs::ext_row_onto","StarkVerifier::eval_at","Mmcs::frontier_merge","StarkHash::b3_rows_chunks","Pcs::select_rows","Mmcs::frontier_level","Mmcs::mmcs_compress","Pcs::ro_fold_2pt","Pcs::ro_fold_3pt","Pcs::ro_fold_1pt","StarkVerifier::b8_onto","UInt32::less_than_fields","StarkVerifier::rev_onto","Pcs::exp_by_bits","Mmcs::frontier_split","Pcs::flatten_ext_list","${\"name\":\"Lists::drop\",\"types\":[\"field\"]}","StarkVerifier::logup_fingerprint","ProofDeserialize::read_count_at","StarkHash::b3_w4_onto","SystemDeserialize::read_vk_u8","StarkVerifier::triple_mul","SystemDeserialize::node_deg","VkDigest::degree","StarkVerifier::aff_terms_add","ProofDeserialize::read_u64_vec_vec_n","${\"name\":\"Lists::length\",\"types\":[\"field\"]}"]'

build_hop_input() {
  local optc_json="$1"
  local report_json="$2"
  local out_json="$3"
  local width="$4"
  local shards="$5"
  local headroom="$6"
  local wide_json="$7"
  python3 - "$optc_json" "$report_json" "$out_json" "$width" "$shards" "$headroom" "$wide_json" <<'PY'
import json, math, sys
optc_path, rep_path, out_path, W, S, H, wide_raw = sys.argv[1:]
W, S, H = int(W), int(S), int(H)
optc = json.load(open(optc_path))
rep = json.load(open(rep_path))
by_name = {c["chip"]: c["rows"] for c in rep["all_chips"]}
wide_set = set(json.loads(wide_raw))
out = dict(optc)
out["width"] = W
out["shards"] = S
out["wide"] = [
    {"chip": c["chip"], "cap": max(1, math.ceil(by_name[c["chip"]] * (100 + H) / 100))}
    for c in optc["circuits"] if c["chip"] in wide_set
]
out["circuits"] = [
    {"chip": c["chip"], "cap": max(1, (max(1, math.ceil(by_name[c["chip"]] * (100 + H) / 100)) + S - 1) // S)}
    for c in optc["circuits"] if c["chip"] not in wide_set
]
json.dump(out, open(out_path, "w"), indent=2)
PY
}

blake3_file() {
  "$KEY_PARITY" digest "$1" | sed -n 's/.*blake3 \([0-9a-f]\{64\}\).*/\1/p'
}

echo "[ep1-tiling2] Step 1/5: Export Hop 1 (CompressWrap) and prove compact witness..."
"$STARK_EXPORT" export-trace "$WORK_DIR/hop1-compress-wrap.ixa" --compress-wrap
"$STARK_EXPORT" export-trace "$WORK_DIR/stark-shrink-narrow.ixa" --stark-shrink-narrow
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$ROOT_DIR" \
  --hop1 "$WORK_DIR/hop1-compress-wrap.ixa" \
  --narrow "$WORK_DIR/stark-shrink-narrow.ixa" \
  --out-dir "$WORK_DIR/stage1-compact" \
  --hop-count 2 --intermediate-fri compact \
  --width 16 --shards 1 --headroom 20 $CPU_FLAG

echo "[ep1-tiling2] Step 2/5: Export, size, tile, and prove Hop 2 (FixedHop(hop1_vk), W=12, S=6, 53 wide, binary FRI)..."
"$STARK_EXPORT" export-trace "$WORK_DIR/hop2-fixed.ixa" \
  --fixed-hop "$WORK_DIR/stage1-compact/hop1/root-vk.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/stage1-compact/hop1" \
  --narrow "$WORK_DIR/hop2-fixed.ixa" \
  --out-dir "$WORK_DIR/hop2-size" \
  --hop-count 1 --width 16 --shards 1 --headroom 20 $CPU_FLAG
mkdir -p "$WORK_DIR/hop2-t2"
build_hop_input \
  "$WORK_DIR/hop2-size/outer-optc.input.json" \
  "$WORK_DIR/hop2-size/sizing-report.json" \
  "$WORK_DIR/hop2-t2/outer-optb.input.json" \
  12 6 5 "$HOP2_WIDE_JSON"
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop2-t2/outer-optb.input.json" \
  "$WORK_DIR/hop2-t2/layout.json" \
  "$WORK_DIR/hop2-t2/fixed.bin" \
  "$WORK_DIR/hop2-t2/tables.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/stage1-compact/hop1" \
  --narrow "$WORK_DIR/hop2-fixed.ixa" \
  --out-dir "$WORK_DIR/hop2-prove" \
  --hop-count 1 --width 16 --shards 1 --headroom 20 $CPU_FLAG \
  --prover-cache-dir none \
  --prove-tiling2 "$WORK_DIR/hop2-t2/layout.json,$WORK_DIR/hop2-t2/fixed.bin,$WORK_DIR/hop2-t2/tables.bin,binary"

echo "[ep1-tiling2] Step 3/5: Export, size, tile, and prove Hop 3 (FixedHop(hop2_vk), W=12, S=6, 12 wide, binary FRI)..."
"$STARK_EXPORT" export-trace "$WORK_DIR/hop3-fixed.ixa" \
  --fixed-hop "$WORK_DIR/hop2-prove/root-vk.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/hop2-prove" \
  --narrow "$WORK_DIR/hop3-fixed.ixa" \
  --out-dir "$WORK_DIR/hop3-size" \
  --hop-count 1 --width 16 --shards 1 --headroom 15 $CPU_FLAG
mkdir -p "$WORK_DIR/hop3-t2"
build_hop_input \
  "$WORK_DIR/hop3-size/outer-optc.input.json" \
  "$WORK_DIR/hop3-size/sizing-report.json" \
  "$WORK_DIR/hop3-t2/outer-optb.input.json" \
  12 6 10 "$HOP3_WIDE_JSON"
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop3-t2/outer-optb.input.json" \
  "$WORK_DIR/hop3-t2/layout.json" \
  "$WORK_DIR/hop3-t2/fixed.bin" \
  "$WORK_DIR/hop3-t2/tables.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/hop2-prove" \
  --narrow "$WORK_DIR/hop3-fixed.ixa" \
  --out-dir "$WORK_DIR/hop3-prove" \
  --hop-count 1 --width 16 --shards 1 --headroom 15 $CPU_FLAG \
  --prover-cache-dir none \
  --prove-tiling2 "$WORK_DIR/hop3-t2/layout.json,$WORK_DIR/hop3-t2/fixed.bin,$WORK_DIR/hop3-t2/tables.bin,binary"

echo "[ep1-tiling2] Step 4/6: Export, size, tile, and prove Hop 4 (FixedHop(hop3_vk), W=12, S=3, 2 wide, binary FRI)..."
"$STARK_EXPORT" export-trace "$WORK_DIR/hop4-fixed.ixa" \
  --fixed-hop "$WORK_DIR/hop3-prove/root-vk.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/hop3-prove" \
  --narrow "$WORK_DIR/hop4-fixed.ixa" \
  --out-dir "$WORK_DIR/hop4-size" \
  --hop-count 1 --width 16 --shards 1 --headroom 15 $CPU_FLAG
mkdir -p "$WORK_DIR/hop4-t2"
build_hop_input \
  "$WORK_DIR/hop4-size/outer-optc.input.json" \
  "$WORK_DIR/hop4-size/sizing-report.json" \
  "$WORK_DIR/hop4-t2/outer-optb.input.json" \
  12 3 10 "$HOP4_WIDE_JSON"
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop4-t2/outer-optb.input.json" \
  "$WORK_DIR/hop4-t2/layout.json" \
  "$WORK_DIR/hop4-t2/fixed.bin" \
  "$WORK_DIR/hop4-t2/tables.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/hop3-prove" \
  --narrow "$WORK_DIR/hop4-fixed.ixa" \
  --out-dir "$WORK_DIR/hop4-prove" \
  --hop-count 1 --width 16 --shards 1 --headroom 15 $CPU_FLAG \
  --prover-cache-dir none \
  --prove-tiling2 "$WORK_DIR/hop4-t2/layout.json,$WORK_DIR/hop4-t2/fixed.bin,$WORK_DIR/hop4-t2/tables.bin,binary"

echo "[ep1-tiling2] Step 5/6: Export, size, and tile Hop 5 outer (FixedHop(hop4_vk), W=24, S=1, <= 2^23, 41 wide)..."
"$STARK_EXPORT" export-trace "$WORK_DIR/hop5-fixed.ixa" \
  --fixed-hop "$WORK_DIR/hop4-prove/root-vk.bin"
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/hop4-prove" \
  --narrow "$WORK_DIR/hop5-fixed.ixa" \
  --out-dir "$WORK_DIR/hop5-size" \
  --hop-count 1 --width 16 --shards 1 --headroom 15 $CPU_FLAG
mkdir -p "$WORK_DIR/hop5-t2"
build_hop_input \
  "$WORK_DIR/hop5-size/outer-optc.input.json" \
  "$WORK_DIR/hop5-size/sizing-report.json" \
  "$WORK_DIR/hop5-t2/outer-optb.input.json" \
  24 1 5 "$HOP5_WIDE_JSON"
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop5-t2/outer-optb.input.json" \
  "$WORK_DIR/hop5-t2/layout.json" \
  "$WORK_DIR/hop5-t2/fixed.bin" \
  "$WORK_DIR/hop5-t2/tables.bin"

echo "[ep1-tiling2] Step 6/6: Assemble bundle in $OUT_DIR..."
cp "$WORK_DIR/hop1-compress-wrap.ixa" "$OUT_DIR/hop1-compress-wrap.ixa"
cp "$WORK_DIR/hop2-fixed.ixa" "$OUT_DIR/hop2-fixed.ixa"
cp "$WORK_DIR/hop2-t2/layout.json" "$OUT_DIR/hop2-layout.json"
cp "$WORK_DIR/hop2-t2/fixed.bin" "$OUT_DIR/hop2-fixed.bin"
cp "$WORK_DIR/hop2-t2/tables.bin" "$OUT_DIR/hop2-tables.bin"
cp "$WORK_DIR/hop3-fixed.ixa" "$OUT_DIR/hop3-fixed.ixa"
cp "$WORK_DIR/hop3-t2/layout.json" "$OUT_DIR/hop3-layout.json"
cp "$WORK_DIR/hop3-t2/fixed.bin" "$OUT_DIR/hop3-fixed.bin"
cp "$WORK_DIR/hop3-t2/tables.bin" "$OUT_DIR/hop3-tables.bin"
cp "$WORK_DIR/hop4-fixed.ixa" "$OUT_DIR/hop4-fixed.ixa"
cp "$WORK_DIR/hop4-t2/layout.json" "$OUT_DIR/hop4-layout.json"
cp "$WORK_DIR/hop4-t2/fixed.bin" "$OUT_DIR/hop4-fixed.bin"
cp "$WORK_DIR/hop4-t2/tables.bin" "$OUT_DIR/hop4-tables.bin"
cp "$WORK_DIR/hop5-fixed.ixa" "$OUT_DIR/hop5-fixed.ixa"
cp "$WORK_DIR/hop5-t2/layout.json" "$OUT_DIR/hop5-layout.json"
cp "$WORK_DIR/hop5-t2/fixed.bin" "$OUT_DIR/hop5-fixed.bin"
cp "$WORK_DIR/hop5-t2/tables.bin" "$OUT_DIR/hop5-tables.bin"

HOP1_B3="$(blake3_file "$OUT_DIR/hop1-compress-wrap.ixa")"
HOP2_B3="$(jq -r '.artifact_blake3' "$OUT_DIR/hop2-layout.json")"
HOP3_B3="$(jq -r '.artifact_blake3' "$OUT_DIR/hop3-layout.json")"
HOP4_B3="$(jq -r '.artifact_blake3' "$OUT_DIR/hop4-layout.json")"
HOP5_B3="$(jq -r '.artifact_blake3' "$OUT_DIR/hop5-layout.json")"

cat > "$OUT_DIR/bundle.json" <<JSON
{
  "version": 1,
  "hops": 5,
  "intermediate": [
    {
      "kind": "wide",
      "package": "hop1-compress-wrap.ixa",
      "package_blake3": "$HOP1_B3",
      "fri": "compact"
    },
    {
      "kind": "tiling2",
      "package": "hop2-fixed.ixa",
      "package_blake3": "$HOP2_B3",
      "fri": "binary",
      "layout_json": "hop2-layout.json",
      "fixed_bin": "hop2-fixed.bin",
      "tables_bin": "hop2-tables.bin",
      "lookup_group_size": 3
    },
    {
      "kind": "tiling2",
      "package": "hop3-fixed.ixa",
      "package_blake3": "$HOP3_B3",
      "fri": "binary",
      "layout_json": "hop3-layout.json",
      "fixed_bin": "hop3-fixed.bin",
      "tables_bin": "hop3-tables.bin",
      "lookup_group_size": 3
    },
    {
      "kind": "tiling2",
      "package": "hop4-fixed.ixa",
      "package_blake3": "$HOP4_B3",
      "fri": "binary",
      "layout_json": "hop4-layout.json",
      "fixed_bin": "hop4-fixed.bin",
      "tables_bin": "hop4-tables.bin",
      "lookup_group_size": 3
    }
  ],
  "outer": {
    "package": "hop5-fixed.ixa",
    "package_blake3": "$HOP5_B3",
    "layout_json": "hop5-layout.json",
    "fixed_bin": "hop5-fixed.bin",
    "tables_bin": "hop5-tables.bin"
  }
}
JSON

echo "[ep1-tiling2] Wrote $OUT_DIR/bundle.json:"
cat "$OUT_DIR/bundle.json"

if [[ "$UPDATE_PINS" -eq 1 ]]; then
  echo "[ep1-tiling2] Updating tools/ep1-tiling2/ and tools/formal-aiur.keys..."
  (cd "$REPO_ROOT" && IX_SHRINK_SPILL_DIR="${IX_SHRINK_SPILL_DIR:-none}" IX_SHRINK_PROVER_CACHE=none lake env lean --run Scripts/CheckFormalKeys.lean --update-tiling2 "$OUT_DIR")
fi
