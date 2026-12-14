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
#   Hop 2 (tiling2): `FixedHop(hop1_vk)`, W=12, 6 narrow shards, 55 wide units, 2 compact tables, `binary` FRI (lb=2).
#   Hop 3 (tiling2): `FixedHop(hop2_vk)`, W=12, 6 narrow shards, 12 wide units, 2 compact tables, `binary` FRI (lb=2).
#   Hop 4 (tiling2): `FixedHop(hop3_vk)`, W=12, 3 narrow shards,  2 wide units, 2 compact tables, `binary` FRI (lb=2) -> 15 KB VK / 3.2 MB proof.
#   Hop 5 (outer):   `FixedHop(hop4_vk)`, W=24, 1 narrow shard (<= 2^23), 44 wide units, 2 compact tables, `lb=4` profiles.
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
# Hops 2 and 5 also promote the collision-sized equality chips (`UInt64::eq`,
# `StarkVerifier::assert_same_limbs`, and `Pcs::insert_at` on Hop 5) to wide units so
# full `< 2^-136` joint-Chernoff + deterministic MMCS query bounds stay strictly inside
# the existing power-of-2 shard heights (`2^24 / 2^24 / 2^25 / 2^23`).
HOP2_WIDE_JSON='["Blake3::compress","Blake3::g_function","Blake3::take_block","Blake3::take_u32","StarkHash::b3_w4_onto","StarkVerifier::b8_onto","SystemDeserialize::read_vk_u16","SystemDeserialize::read_vk_u8","UInt32::less_than_fields","SystemDeserialize::read_nodes_n","SystemDeserialize::read_node_ids_n","SystemDeserialize::node_deg","VkDigest::lookup_jumps","${\"name\":\"Lists::drop\",\"types\":[\"field\"]}","SystemDeserialize::node_tdeg","SystemDeserialize::plain_prefix_len","SystemDeserialize::args_max_deg","VkDigest::ids_onto","VkDigest::degree","VkDigest::node_onto","StarkHash::b3_dk_next_layer","StarkHash::b3_dk_hash_blocks","ProofDeserialize::read_u64_vec_n","ProofDeserialize::read_ext_vec_n","StarkVerifier::build_affs","StarkVerifier::aff_lookup_jumps","StarkVerifier::aff_terms_add","${\"name\":\"Lists::drop\",\"types\":[{\"named\":{\"args\":[],\"name\":\"SystemDeserialize::SysNode\"}}]}","StarkVerifier::circuit_lane_pulls_loop","StarkVerifier::scan_vbool_lite","StarkVerifier::collect_mul_factors","StarkVerifier::field_in_list","StarkVerifier::partition_aff_terms","StarkVerifier::collect_ancestors","StarkVerifier::pair_in_list","StarkVerifier::aff_terms_eq","StarkVerifier::score_mbool_peel","StarkVerifier::process_pair_dir","StarkVerifier::zwo_step_inner","StarkVerifier::try_lift_triple_perm","StarkVerifier::lift_tags_inner","${\"name\":\"Lists::concat\",\"types\":[\"field\"]}","Pcs::ext_row_onto","StarkVerifier::eval_at","StarkVerifier::logup_fingerprint","StarkVerifier::triple_mul","StarkHash::b3_rows_chunks","Pcs::select_rows","Pcs::select_rows_le","Mmcs::mmcs_compress","Pcs::ro_fold_2pt","Pcs::ro_fold_3pt","Pcs::bucket_update_1pt","UInt64::eq","StarkVerifier::assert_same_limbs"]'
HOP3_WIDE_JSON='["Blake3::compress","Blake3::g_function","Blake3::take_u32","SystemDeserialize::read_nodes_n","VkDigest::lookup_jumps","ProofDeserialize::read_u64_vec_n","StarkVerifier::build_affs","StarkVerifier::aff_lookup_jumps","StarkHash::b3_rows_chunks","Pcs::select_rows","Pcs::ro_fold_2pt","Pcs::ro_fold_3pt"]'
HOP4_WIDE_JSON='["Blake3::g_function","Blake3::compress"]'
HOP5_WIDE_JSON='["Blake3::compress","Blake3::g_function","Blake3::take_block","Blake3::take_u32","SystemDeserialize::read_nodes_n","VkDigest::lookup_jumps","VkDigest::node_onto","StarkHash::b3_dk_next_layer","StarkHash::b3_dk_hash_blocks","ProofDeserialize::read_u64_vec_n","ProofDeserialize::read_ext_vec_n","ProofDeserialize::read_digest_vec_at_n","StarkVerifier::build_affs","StarkVerifier::aff_lookup_jumps","Pcs::ext_row_onto","StarkVerifier::eval_at","Mmcs::frontier_merge","StarkHash::b3_rows_chunks","Pcs::select_rows","Mmcs::frontier_level","Mmcs::mmcs_compress","Pcs::ro_fold_2pt","Pcs::ro_fold_3pt","Pcs::ro_fold_1pt","StarkVerifier::b8_onto","UInt32::less_than_fields","StarkVerifier::rev_onto","Pcs::exp_by_bits","Mmcs::frontier_split","Pcs::flatten_ext_list","${\"name\":\"Lists::drop\",\"types\":[\"field\"]}","StarkVerifier::logup_fingerprint","ProofDeserialize::read_count_at","StarkHash::b3_w4_onto","SystemDeserialize::read_vk_u8","StarkVerifier::triple_mul","SystemDeserialize::node_deg","VkDigest::degree","StarkVerifier::aff_terms_add","ProofDeserialize::read_u64_vec_vec_n","${\"name\":\"Lists::length\",\"types\":[\"field\"]}","UInt64::eq","StarkVerifier::assert_same_limbs","Pcs::insert_at"]'

build_hop_input() {
  local optc_json="$1"
  local report_json="$2"
  local out_json="$3"
  local width="$4"
  local shards="$5"
  local headroom="$6"
  local wide_json="$7"
  local prev_vk="$8"
  local prev_proof="$9"
  local ld_slack="${10}"
  python3 - "$optc_json" "$report_json" "$out_json" "$width" "$shards" "$headroom" "$wide_json" "$prev_vk" "$prev_proof" "$ld_slack" <<'PY'
import json, math, struct, sys

optc_path, rep_path, out_path, W, S, H, wide_raw, prev_vk_path, prev_proof_path, ld_slack = sys.argv[1:]
W, S, H, ld_slack = int(W), int(S), int(H), int(ld_slack)


def parse_vk(path):
    """Exact decoder for MultiStark SystemDeserialize::read_system (key layout 7)."""
    b = open(path, "rb").read()
    pos = 0

    def u8():
        nonlocal pos
        v = b[pos]
        pos += 1
        return v

    def u16():
        nonlocal pos
        v = struct.unpack_from("<H", b, pos)[0]
        pos += 2
        return v

    def u32():
        nonlocal pos
        v = struct.unpack_from("<I", b, pos)[0]
        pos += 4
        return v

    def u64():
        nonlocal pos
        v = struct.unpack_from("<Q", b, pos)[0]
        pos += 8
        return v

    proto_ver, ext_deg, fri_batching = u16(), u16(), u16()
    assert proto_ver == 7 and ext_deg == 3 and fri_batching == 1, (
        f"unexpected VK header ({proto_ver}, {ext_deg}, {fri_batching})"
    )
    pos += 32  # vk_digest
    lb, cap_h, lfp, mla, q, cpow, qpow, pin = [u16() for _ in range(8)]
    n_circ = u16()
    circuits = []
    for _ in range(n_circ):
        mw, pw, ph, md, k, ncount, _lplen = u16(), u16(), u32(), u16(), u8(), u16(), u16()
        for _ in range(ncount):
            tag = u8()
            if tag == 0:
                u16()
            elif tag == 1:
                u64()
            elif tag == 2:
                u8()
            elif tag in (3, 4, 5):
                pass
            elif tag in (6, 7, 8):
                u16()
                u16()
            elif tag in (9, 10, 11, 12, 13, 14, 15):
                u16()
            else:
                raise ValueError(f"unknown VK node tag {tag}")
        zcount = u16()
        pos += 2 * zcount
        lcount = u16()
        for _ in range(lcount):
            u16()
            ac = u16()
            pos += 2 * ac
        groups = (lcount + k - 1) // k if lcount > 0 else 0
        gslots = groups + (1 if groups == 0 else 0)
        s2w = 3 * gslots
        qd = 1 if md <= 2 else (1 << (md - 2).bit_length())
        qw = 3 * qd
        circuits.append(dict(mw=mw, pw=pw, ph=ph, s2w=s2w, qw=qw))
    commit_tag = u8()
    if commit_tag == 1:
        cn = u16()
        pos += 32 * cn
    prep_indices = [None if (v := u16()) == 65535 else v for _ in range(n_circ)]
    assert pos == len(b), f"VK parse ended at {pos} != {len(b)}"
    return dict(
        lb=lb, lfp=lfp, mla=mla, q=q,
        circuits=circuits, has_prep=(commit_tag == 1), prep_indices=prep_indices,
    )


def parse_proof_log_degrees(path):
    """Extract the first shard's (active, log_degrees) from a MultiStark Batch proof."""
    b = open(path, "rb").read()
    pos = 0

    def u64():
        nonlocal pos
        v = struct.unpack_from("<Q", b, pos)[0]
        pos += 8
        return v

    n_hdr = u64()
    assert n_hdr == 1, f"expected 1-shard previous hop proof, got {n_hdr}"
    n_act = u64()
    act = list(b[pos : pos + n_act])
    pos += n_act
    n_cap = u64()
    pos += 32 * n_cap
    n_ld = u64()
    lds = list(b[pos : pos + n_ld])
    pos += n_ld
    return act, lds


def fri_step_heights(log_gmax, lb, lfp, mla, rollin_heights):
    """Multi-arity FRI folding schedule stopping at every matrix roll-in height."""
    target = lb + lfp
    cur = log_gmax
    steps = []
    rh = set(rollin_heights)
    while cur > target:
        la = min(mla, cur - target)
        while la > 1 and any((cur - d) in rh for d in range(1, la)):
            la -= 1
        cur -= la
        steps.append((la, cur))
    return steps


def joint_chernoff_bound(q, H, W_by_h, bits=136):
    """Rigorous upper bound B with P(sum_h W[h] * K_h(I) >= B) < 2^-bits.

    For q i.i.d. uniform H-bit FRI query indices I = (x_0, ..., x_{q-1}), let
    K_h(I) = q - |unique top-h-bit prefixes of I|. Writing L_j for the longest
    common prefix of x_j with {x_0, ..., x_{j-1}} gives the exact identity
    sum_h W[h] K_h(I) = sum_{j=1}^{q-1} C(L_j) where C(L) = sum_{h<=L} W[h].
    Conditioned on the past, P(L_j >= h | past) <= min(1, j / 2^h), so C(L_j) is
    stochastically dominated by independent Y_j = C(Ltilde_j); minimizing the
    exponential moment over lambda > 0 yields a provable < 2^-bits tail bound.
    """
    C = [0] * (H + 1)
    acc = 0
    for h in range(H + 1):
        acc += W_by_h.get(h, 0)
        C[h] = acc
    if C[H] == 0:
        return 0
    dists = []
    for j in range(1, q):
        row = []
        for h in range(H + 1):
            p_ge_h = min(1.0, j / (1 << h))
            p_ge_next = 0.0 if h == H else min(1.0, j / (1 << (h + 1)))
            prob = p_ge_h - p_ge_next
            if prob > 0.0:
                row.append((C[h], prob))
        dists.append(row)
    target_ln = bits * math.log(2.0)

    def eval_B(lam):
        tot = target_ln
        for row in dists:
            m = max(lam * c for c, _ in row)
            s = sum(p * math.exp(lam * c - m) for c, p in row)
            tot += m + math.log(s)
        return tot / lam

    cmax = C[H]
    cmin = min(c for c in C if c > 0)
    lo_log = math.log(1e-6 / max(1, cmax))
    hi_log = math.log(200.0 / max(1, cmin))
    best_log, best_val = lo_log, float("inf")
    for i in range(201):
        lg = lo_log + (hi_log - lo_log) * i / 200
        v = eval_B(math.exp(lg))
        if v < best_val:
            best_val, best_log = v, lg
    a = best_log - 2.0 * (hi_log - lo_log) / 200
    b = best_log + 2.0 * (hi_log - lo_log) / 200
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(60):
        c1 = b - phi * (b - a)
        c2 = a + phi * (b - a)
        if eval_B(math.exp(c1)) < eval_B(math.exp(c2)):
            b = c2
        else:
            a = c1
    return math.ceil(eval_B(math.exp((a + b) / 2)))


def tree_nodes_det(q, H):
    return sum(min(q, 1 << lh) for lh in range(H))


def sort_stats(n):
    if n <= 1:
        return (1, 0, 0)
    a, b = (n + 1) // 2, n // 2
    s1, sp1, m1 = sort_stats(a)
    s2, sp2, m2 = sort_stats(b)
    return (1 + s1 + s2, (n // 2 + 1) + sp1 + sp2, (a + b + 1) + m1 + m2)


def compute_mmcs_query_bounds(vk_path, proof_path, obs_by_name, dyn_ld_slack):
    vk = parse_vk(vk_path)
    act, proof_lds = parse_proof_log_degrees(proof_path)
    q, lb, lfp, mla = vk["q"], vk["lb"], vk["lfp"], vk["mla"]
    min_dyn = max(1, lfp + 1) if lfp > 0 else 1
    active_circs = []
    ld_idx = 0
    for c, a, pi in zip(vk["circuits"], act, vk["prep_indices"]):
        if a:
            ld = proof_lds[ld_idx]
            ld_idx += 1
            eff_ld = int(math.log2(c["ph"])) if c["ph"] > 0 else max(min_dyn, ld - dyn_ld_slack)
            active_circs.append((c, eff_ld, pi))
    assert ld_idx == len(proof_lds)
    log_gmax = max(proof_lds) + lb
    lp = max((eff_ld + lb for _, eff_ld, pi in active_circs if pi is not None), default=0)
    # For dynamic-height Hop 1, assume worst-case binary roll-in steps at every height.
    rollin = (
        set(range(lb + lfp + 1, log_gmax + 1))
        if dyn_ld_slack > 0
        else set(eff_ld + lb for _, eff_ld, _ in active_circs)
    )
    steps = fri_step_heights(log_gmax, lb, lfp, mla, rollin)

    trees = [
        ("s1", log_gmax, [(eff_ld + lb, c["mw"]) for c, eff_ld, _ in active_circs]),
        ("s2", log_gmax, [(eff_ld + lb, c["s2w"]) for c, eff_ld, _ in active_circs]),
        ("q", log_gmax, [(eff_ld + lb, c["qw"]) for c, eff_ld, _ in active_circs]),
    ]
    if vk["has_prep"]:
        trees.append(
            ("prep", lp, [(eff_ld + lb, c["pw"]) for c, eff_ld, pi in active_circs if pi is not None])
        )
    for i, (la, lh) in enumerate(steps):
        trees.append((f"fri{i}", lh, [(lh, 3 * (1 << la))]))

    W_digest_eq, W_claims, W_limbs, W_u64 = {}, {}, {}, {}
    for _, H_t, mats in trees:
        W_digest_eq[H_t] = W_digest_eq.get(H_t, 0) + 1
        W_u64[H_t] = W_u64.get(H_t, 0) + 4
        for lde_lh, w in mats:
            W_claims[lde_lh] = W_claims.get(lde_lh, 0) + 1
            W_limbs[lde_lh] = W_limbs.get(lde_lh, 0) + (w + 1)
            W_u64[lde_lh] = W_u64.get(lde_lh, 0) + w

    # 136 bits per chip => union bound across 4 chips x 4 hops = 16 events < 2^-132 < 2^-128.
    base_digest = len(trees) + 4
    base_claims = 16
    base_limbs = 64
    base_u64 = 4 * base_digest + 64
    ub_digest = base_digest + joint_chernoff_bound(q, log_gmax, W_digest_eq, 136)
    ub_claims = base_claims + len(trees) * (q - 1) + joint_chernoff_bound(q, log_gmax, W_claims, 136)
    ub_limbs = base_limbs + joint_chernoff_bound(q, log_gmax, W_limbs, 136)
    ub_u64 = base_u64 + joint_chernoff_bound(q, log_gmax, W_u64, 136)

    # 100% deterministic worst-case bounds over all possible query index multisets.
    tot_select_le = sum(2 * (min(q, 1 << H_t) - 1) * (len(mats) + 1) for _, H_t, mats in trees)
    tot_fl = sum(tree_nodes_det(q, H_t) + H_t for _, H_t, _ in trees)
    tot_inj = sum(tree_nodes_det(q, H_t) for _, H_t, _ in trees)
    tot_comp = sum(
        tree_nodes_det(q, H_t) + sum(min(q, 1 << lh) for lh in set(lh for lh, _ in mats if lh < H_t))
        for _, H_t, mats in trees
    )
    tot_leaf_hash = sum(
        min(q, 1 << H_t) + sum(min(q, 1 << lh) for lh in set(lh for lh, _ in mats if lh < H_t))
        for _, H_t, mats in trees
    )
    tot_co = tot_inj
    tot_rd = tot_inj + len(trees)
    fs, fsp, fm = sort_stats(q)
    tot_fs, tot_fsp, tot_fm = len(trees) * fs, len(trees) * fsp, len(trees) * fm
    tot_ins = q * sum(1 << la for la, _ in steps)
    tot_bits = sum(min(q, 1 << lh) for lh in range(log_gmax + 1))

    delta_fm = max(0, tot_fm - obs_by_name.get("Mmcs::frontier_merge", 0))
    delta_comp = max(0, tot_comp - obs_by_name.get("Mmcs::mmcs_compress", 0))
    ub_lt = obs_by_name.get("UInt32::less_than_fields", 0) + delta_fm + 256
    ub_b3c = obs_by_name.get("Blake3::compress", 0) + delta_comp
    ub_b3g = obs_by_name.get("Blake3::g_function", 0) + 56 * delta_comp

    bounds = {
        "UInt64::eq": ub_u64,
        "StarkVerifier::assert_same_limbs": ub_limbs,
        "StarkVerifier::assert_same_claims": ub_claims,
        "StarkHash::digest_eq": ub_digest,
        "Pcs::select_rows_le": tot_select_le,
        "Mmcs::frontier_sort": tot_fs,
        "Mmcs::frontier_split": tot_fsp,
        "Mmcs::frontier_merge": tot_fm,
        "Mmcs::frontier_level": tot_fl,
        "Pcs::inject_maybe": tot_inj,
        "Pcs::compress_ordered": tot_co,
        "Mmcs::mmcs_compress": tot_comp,
        "ProofDeserialize::read_digest_vec_at_n": tot_rd,
        "Pcs::insert_at": tot_ins,
        "Pcs::bits_to_num": tot_bits,
        "Pcs::leaf_hash_at": tot_leaf_hash,
        "UInt32::less_than_fields": ub_lt,
        "Blake3::compress": ub_b3c,
        "Blake3::g_function": ub_b3g,
    }
    for ch, ub in bounds.items():
        obs = obs_by_name.get(ch, 0)
        if ub < obs:
            raise AssertionError(f"analytical bound bug for {ch}: ub={ub} < obs={obs}")
    return bounds


optc = json.load(open(optc_path))
rep = json.load(open(rep_path))
by_name = {c["chip"]: c["rows"] for c in rep["all_chips"]}
wide_set = set(json.loads(wide_raw))
mmcs_bounds = compute_mmcs_query_bounds(prev_vk_path, prev_proof_path, by_name, ld_slack)


def chip_total_cap(chip):
    base = max(1, math.ceil(by_name[chip] * (100 + H) / 100))
    return max(base, mmcs_bounds.get(chip, 0))


out = dict(optc)
out["width"] = W
out["shards"] = S
out["wide"] = [
    {"chip": c["chip"], "cap": chip_total_cap(c["chip"])}
    for c in optc["circuits"] if c["chip"] in wide_set
]
out["circuits"] = [
    {"chip": c["chip"], "cap": max(1, (chip_total_cap(c["chip"]) + S - 1) // S)}
    for c in optc["circuits"] if c["chip"] not in wide_set
]
json.dump(out, open(out_path, "w"), indent=2)
PY
}

assert_layout_places_le() {
  local label="$1"
  local layout_json="$2"
  local max_places="$3"
  local places
  places="$(jq -r '.places' "$layout_json")"
  echo "[ep1-tiling2] $label layout places: $places / $max_places (slack=$((max_places - places)))"
  if (( places > max_places )); then
    echo "error: $label layout places ($places) exceeds power-of-2 budget ($max_places)" >&2
    exit 1
  fi
}

blake3_file() {
  "$KEY_PARITY" digest "$1" | sed -n 's/.*blake3 \([0-9a-f]\{64\}\).*/\1/p'
}

echo "[ep1-tiling2] Step 1/6: Export Hop 1 (CompressWrap) and prove compact witness..."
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

echo "[ep1-tiling2] Step 2/6: Export, size, tile, and prove Hop 2 (FixedHop(hop1_vk), W=12, S=6, 55 wide, binary FRI)..."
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
  12 6 5 "$HOP2_WIDE_JSON" \
  "$WORK_DIR/stage1-compact/hop1/root-vk.bin" \
  "$WORK_DIR/stage1-compact/hop1/root-proof.bin" \
  1
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop2-t2/outer-optb.input.json" \
  "$WORK_DIR/hop2-t2/layout.json" \
  "$WORK_DIR/hop2-t2/fixed.bin" \
  "$WORK_DIR/hop2-t2/tables.bin"
assert_layout_places_le "Hop 2" "$WORK_DIR/hop2-t2/layout.json" 16777216
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/stage1-compact/hop1" \
  --narrow "$WORK_DIR/hop2-fixed.ixa" \
  --out-dir "$WORK_DIR/hop2-prove" \
  --hop-count 1 --width 16 --shards 1 --headroom 20 $CPU_FLAG \
  --prover-cache-dir none \
  --prove-tiling2 "$WORK_DIR/hop2-t2/layout.json,$WORK_DIR/hop2-t2/fixed.bin,$WORK_DIR/hop2-t2/tables.bin,binary"

echo "[ep1-tiling2] Step 3/6: Export, size, tile, and prove Hop 3 (FixedHop(hop2_vk), W=12, S=6, 12 wide, binary FRI)..."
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
  12 6 10 "$HOP3_WIDE_JSON" \
  "$WORK_DIR/hop2-prove/root-vk.bin" \
  "$WORK_DIR/hop2-prove/root-proof.bin" \
  0
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop3-t2/outer-optb.input.json" \
  "$WORK_DIR/hop3-t2/layout.json" \
  "$WORK_DIR/hop3-t2/fixed.bin" \
  "$WORK_DIR/hop3-t2/tables.bin"
assert_layout_places_le "Hop 3" "$WORK_DIR/hop3-t2/layout.json" 16777216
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
  12 3 10 "$HOP4_WIDE_JSON" \
  "$WORK_DIR/hop3-prove/root-vk.bin" \
  "$WORK_DIR/hop3-prove/root-proof.bin" \
  0
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop4-t2/outer-optb.input.json" \
  "$WORK_DIR/hop4-t2/layout.json" \
  "$WORK_DIR/hop4-t2/fixed.bin" \
  "$WORK_DIR/hop4-t2/tables.bin"
assert_layout_places_le "Hop 4" "$WORK_DIR/hop4-t2/layout.json" 33554432
# shellcheck disable=SC2086
"$TILING2_SIZE" \
  --root-dir "$WORK_DIR/hop3-prove" \
  --narrow "$WORK_DIR/hop4-fixed.ixa" \
  --out-dir "$WORK_DIR/hop4-prove" \
  --hop-count 1 --width 16 --shards 1 --headroom 15 $CPU_FLAG \
  --prover-cache-dir none \
  --prove-tiling2 "$WORK_DIR/hop4-t2/layout.json,$WORK_DIR/hop4-t2/fixed.bin,$WORK_DIR/hop4-t2/tables.bin,binary"

echo "[ep1-tiling2] Step 5/6: Export, size, and tile Hop 5 outer (FixedHop(hop4_vk), W=24, S=1, <= 2^23, 44 wide)..."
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
  24 1 5 "$HOP5_WIDE_JSON" \
  "$WORK_DIR/hop4-prove/root-vk.bin" \
  "$WORK_DIR/hop4-prove/root-proof.bin" \
  0
"$TILING_EXPORT2" --goldilocks \
  "$WORK_DIR/hop5-t2/outer-optb.input.json" \
  "$WORK_DIR/hop5-t2/layout.json" \
  "$WORK_DIR/hop5-t2/fixed.bin" \
  "$WORK_DIR/hop5-t2/tables.bin"
assert_layout_places_le "Hop 5" "$WORK_DIR/hop5-t2/layout.json" 8388608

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
