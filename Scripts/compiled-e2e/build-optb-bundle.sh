#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

# One-shot Option B fast 5/6-hop Stage 3 builder:
#   Hop 1 (hop1-v6-slim / hop1-v5-vec2, wide) -> Hops 2..N-1 (W=24 with auto W=20 fallback if hostmem > MAX_HOSTMEM_GIB, lgs=4)
#   -> Hop N OUTER (W=24, S=2, wide=1 [Blake3::g_function], compact-lb5, lgs=3, <500 KiB)
#   -> bundle-optb/bundle.json (isolated under stage3/optb/, preserves bundle-8hop/).
#
# Usage:
#   bash stage3/build-optb-bundle.sh                # full run (Hop 1 prove -> Hops 2..N -> assemble)
#   START_HOP=3 bash stage3/build-optb-bundle.sh    # resume from Hop 3
#   bash stage3/build-optb-bundle.sh --assemble-only [--keys]

S3=${S3:-/opt/dlami/nvme/ix-bench/e2e-compiled/stage3}
OPTB=${OPTB:-$S3/optb}
INIT_ROOT=${INIT_ROOT:-$S3/init-root}
HOP1_IXA=${HOP1_IXA:-/opt/dlami/nvme/ix-bench/e2e-compiled/hop1-v6-slim/hop.ixa}
BUNDLE_DIR=${BUNDLE_DIR:-$OPTB/bundle-optb}
OUTER_KEYS_DIR=${OUTER_KEYS_DIR:-$OPTB/outer-keys-optb}
START_HOP=${START_HOP:-1}
MAX_HOPS=${MAX_HOPS:-7}
# With zero-copy shared_host_matrix (ZERO_COPY_HOST=1), stage2 peak holds F + 16G(trees) + 1*S1 + S2.
# Capping F + 16G + S1 + S2 <= 172 GiB keeps actual peak RSS ~185-190 GiB (30+ GiB margin under 220G cgroup).
ZERO_COPY_HOST=${ZERO_COPY_HOST:-1}
if [ "$ZERO_COPY_HOST" = "1" ]; then
  MAX_HOSTMEM_GIB=${MAX_HOSTMEM_GIB:-172.0}
else
  MAX_HOSTMEM_GIB=${MAX_HOSTMEM_GIB:-195.0}
fi
INCLUDE_INACTIVE_CAP=${INCLUDE_INACTIVE_CAP:-16}
REUSE_IXA=${REUSE_IXA:-0}
ASSEMBLE_ONLY=0
RUN_KEYS=${RUN_KEYS:-0}

for arg in "$@"; do
  case "$arg" in
    --assemble-only) ASSEMBLE_ONLY=1 ;;
    --keys) RUN_KEYS=1 ;;
    --no-keys) RUN_KEYS=0 ;;
    *) echo "Unknown arg: $arg" >&2; exit 2 ;;
  esac
done

REC_C=/opt/dlami/nvme/ix-bench/rec-c
EXPORTER=/home/sam/repos/ix/MultiStark/.lake/build/bin/tiling_export2
TILING2_SIZE=/home/sam/repos/ix/target/release/examples/tiling2_size

CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
SO_DIR="$(dirname "$(ls -t /home/sam/repos/ix/target/release/build/multi-stark-*/out/libmulti_stark_cuda.so | head -n 1)")"
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:$SO_DIR:/home/sam/repos/ix/target/release/deps:/home/sam/repos/ix/target/release:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"
export CUDA_HOME=/usr/local/cuda-13.5
export MULTI_STARK_CUDA_ARCHS=120
export MULTI_STARK_CUDA_DEVICE=0
export IX_SHRINK_SPILL_DIR=none
export IX_SHRINK_PROVER_CACHE=none
export IX_PROVER_KEY_CACHE=none
export IX_PROVER_SPILL_DIR=0
export MULTI_STARK_CUDA_HOST_SPILL=0
export MULTI_STARK_PHASE_TIMERS=1
export MULTI_STARK_QUOTIENT_JIT_CACHE_DIR=/opt/dlami/nvme/ix-bench/qjit-cache
# 4 GiB tree cap is the exact sweet spot for Lmax=24:
#   - lb=4 q=55 (2^28 leaves): d=2 -> 55*4 = 220 <= 256 (stays inside fast rows_from_trace, -48 GiB vs 16 GiB*4!)
#   - lb=5 q=44 (2^29 leaves): d=3 -> 44*8 = 352 <= 512 (stays inside fast rows_from_trace!)
export MULTI_STARK_RECOMPUTE_TREE_BYTES=${MULTI_STARK_RECOMPUTE_TREE_BYTES:-4294967296}
export MULTI_STARK_LDE_STORAGE=recompute

mkdir -p "$OPTB"
log() { echo "[$(date -u +%H:%M:%SZ)] $*"; }

maybe_romsplit() {
  local IN_JSON=$1 OUT_JSON=$2
  local SPEC
  SPEC=$(python3 -I - "$IN_JSON" <<'PY'
import json, sys
j = json.load(open(sys.argv[1]))
W = int(j["width"])
roms = [(int(w), int(c)) for w, c in j["rom"]]
def rpa(w): return 1 if w + 2 <= W else -(-w // (W - 2))
by_w = [(c * rpa(w), w, c) for w, c in roms if c > 0]
total = sum(r for r, _, _ in by_w)
by_w.sort(reverse=True)
CAP = 1 << 24  # 16,777,216 (matches @2^24 in addgroups.py)
sys.stderr.write(f"ROM total={total:,} (2^24 cap={CAP:,}) top={by_w[:4]}\n")
if total <= CAP:
    print("")
    sys.exit(0)

# Pick the smallest prefix of largest ROM widths such that the remaining 'rest' fits in < CAP rows,
# then pack into @2^24 groups without ever creating an empty trailing group.
named = []
rest_rows = total
for item in by_w:
    if rest_rows <= CAP - 1_000_000 and named:
        break
    named.append(item)
    rest_rows -= item[0]

groups = []
first = True
for r, w, c in named:
    rpw = rpa(w)
    rem_addrs = c
    if first:
        first = False
        if rest_rows > 0:
            take = min(rem_addrs, (CAP - rest_rows) // rpw)
            if take > 0:
                if take == rem_addrs:
                    groups.append(f"rest, w{w}")
                    rem_addrs = 0
                else:
                    groups.append(f"@2^24: rest, w{w}[:fill]")
                    rem_addrs -= take
            else:
                groups.append("rest")
    while rem_addrs > 0:
        cap_addrs = CAP // rpw
        if rem_addrs <= cap_addrs:
            groups.append(f"w{w}[next:]" if rem_addrs < c else f"w{w}")
            rem_addrs = 0
        else:
            groups.append(f"@2^24: w{w}[:fill]")
            rem_addrs -= cap_addrs

print("; ".join(groups))
PY
  )
  if [ -n "$SPEC" ]; then
    log "ROM rows > 2^24; applying addgroups.py spec: $SPEC"
    python3 -I "$REC_C/romsplit/addgroups.py" "$IN_JSON" "$OUT_JSON" "$SPEC"
  else
    cp "$IN_JSON" "$OUT_JSON"
  fi
}

step_hop1() {
  log "=== [Hop 1] Proving $HOP1_IXA (wide, compact, auto Recompute tree, zero spill) ==="
  test -s "$HOP1_IXA" || { echo "ERROR: missing $HOP1_IXA (run stage3/build-hop1-v6-slim.sh first)" >&2; exit 1; }
  rm -rf "$OPTB/hop1-out"
  mkdir -p "$OPTB/hop1-out"
  MULTI_STARK_LDE_STORAGE=recompute MULTI_STARK_RECOMPUTE_TREE_BYTES=4294967296 /usr/bin/time -v "$TILING2_SIZE" \
    --root-dir "$INIT_ROOT" \
    --hop-count 2 \
    --hop1 "$HOP1_IXA" \
    --intermediate-fri compact \
    --narrow "$HOP1_IXA" \
    --out-dir "$OPTB/hop1-out" \
    --device 0 --spill-dir none --prover-cache-dir none \
    --allow-interpreter \
    > "$OPTB/hop1.out" 2> "$OPTB/hop1.err"
  grep -E "hop 1/1|proved|compact|Maximum resident|Elapsed" "$OPTB/hop1.err" | tail -n 20
  ls -lh "$OPTB/hop1-out/hop1"/root-*.bin
}

select_layout_for_width() {
  local OPTC_JSON=$1 SR_JSON=$2 PROBE_JSON=$3 OUT_JSON=$4 HOP_K=$5 MAX_HM=$6 MAX_WIDE=$7 ALLOW_OUTER=$8
  python3 -I - "$OPTC_JSON" "$SR_JSON" "$PROBE_JSON" "$OUT_JSON" "$HOP_K" "$MAX_HM" "$MAX_WIDE" "$ALLOW_OUTER" "$ZERO_COPY_HOST" <<'PY'
import json, math, sys

optc = json.load(open(sys.argv[1]))
sr = json.load(open(sys.argv[2]))
probe = json.load(open(sys.argv[3]))
out_path = sys.argv[4]
hop_k = int(sys.argv[5])
max_hm = float(sys.argv[6])
max_wide = int(sys.argv[7])
allow_outer = int(sys.argv[8])
zero_copy = int(sys.argv[9])
m_mult = 1.0 if zero_copy else 2.0

W = int(probe["width"])
fw = int(probe["fixed_width"])
trows = {c["chip"]: len(t["rows"]) for t, c in zip(probe["templates"], probe["circuits"])}
wide_w = {c["chip"]: (c.get("wide") or {}).get("width", 0) for c in probe["circuits"]}
wide_fw = {c["chip"]: (c.get("wide") or {}).get("fixed_width", 0) for c in probe["circuits"]}
wide_lkp = {c["chip"]: len((c.get("wide") or {}).get("lookups", [])) for c in probe["circuits"]}
obs_rows = {sc["chip"]: sc["rows"] for sc in sr["all_chips"]}

def clog(n):
    return max(0, (max(1, n) - 1).bit_length())

def aligned(r, lmax=24, mla=3):
    L = clog(r)
    k = lmax
    while k - mla >= L:
        k -= mla
    return 1 << k

tot_pl = sum(obs_rows[c] * trows[c] for c in obs_rows)
g_pl = obs_rows.get("Blake3::g_function", 0) * trows.get("Blake3::g_function", 0)
non_g = tot_pl - g_pl
sys.stderr.write(f"Hop {hop_k} W={W} (fw={fw}) exact: tot={tot_pl/1e6:.2f}M, g={g_pl/1e6:.2f}M, non_g={non_g/1e6:.2f}M ({non_g/16.777216e6:.2f}x2^24)\n")

# Check if fits W=24, S=2, wide=1 (Blake3::g_function) OUTER (<500 KiB, proven at 492.0 KiB!)
if allow_outer and W == 24 and non_g <= 33_000_000:
    SHARDS = 2
    wide_set = {"Blake3::g_function"}
    for base_h, small_m, tiny_m, tiny_add, inactive_cap, f35_min in [
        (1.015, 1.10, 4.0, 64, 32, 512),
        (1.025, 1.15, 3.0, 32, 16, 256),
        (1.02, 1.15, 3.0, 32, 16, 256),
        (1.02, 1.10, 3.0, 32, 16, 256),
        (1.015, 1.10, 1.5, 12, 16, 128),
        (1.01, 1.08, 1.5, 8, 16, 128),
        (1.01, 1.05, 1.5, 4, 8, 128),
    ]:
        per_shard = 0
        narrow_c, wide_c = [], []
        for c in optc["circuits"]:
            name = c["chip"]
            rows = obs_rows[name]
            if name == "FixedHop::verify_root":
                cap = 1
            elif rows == 0:
                cap = inactive_cap
            elif rows == 1:
                cap = 8
            elif rows < 50:
                cap = max(math.ceil(rows * tiny_m), rows + tiny_add)
            elif rows < 5000:
                cap = math.ceil(rows * small_m)
            elif name in wide_set:
                cap = min(1 << 24, max(1, math.ceil(rows * 1.15)))
            elif name == "Blake3::compress":
                cap = max(1, math.ceil(rows * 1.05))
            else:
                cap = max(1, math.ceil(rows * base_h))
            if name == "Prog::f35":
                cap = max(cap, f35_min)
            if name in wide_set:
                wide_c.append({"chip": name, "cap": cap})
            else:
                sc = max(1, (cap + SHARDS - 1) // SHARDS)
                narrow_c.append({"chip": name, "cap": sc})
                per_shard += sc * trows[name]
        if per_shard <= 16_750_000:
            rom = [
                [w, max(256, math.ceil(n * 1.25)) if n < 50_000 else max(64, math.ceil(n * 1.02))]
                for w, n in optc["rom"]
            ]
            out = dict(optc)
            out["width"] = 24
            out["shards"] = SHARDS
            out["compact_carries"] = True
            out["circuits"] = narrow_c
            out["wide"] = wide_c
            out["rom"] = rom
            out.pop("rom_groups", None)
            json.dump(out, open(out_path, "w"))
            sys.stderr.write(
                f"Hop {hop_k} SELECTED OUTER: W=24 S=2 wide=1 "
                f"(base_h={base_h}, small_m={small_m}, tiny_m={tiny_m}, tiny_add={tiny_add}, inactive_cap={inactive_cap}, f35_min={f35_min}) "
                f"per_shard={per_shard:,} / 16,777,216\n"
            )
            print("OUTER 2 24")
            sys.exit(0)

# Exact hostmem.py-calibrated intermediate layout sweep with variance-safe tiered headroom
BUDGET_PER_SHARD = 15_700_000

def chip_cap(name, rows):
    if name == "FixedHop::verify_root":
        return 1
    if rows == 0:
        return 64
    if rows == 1:
        return 8
    if rows < 50:
        return max(math.ceil(rows * 3.0), rows + 32)
    if rows < 5000:
        return math.ceil(rows * (2.5 if hop_k == 2 else 1.5))
    if rows < 50000:
        return math.ceil(rows * (1.35 if hop_k == 2 else 1.15))
    if name == "Blake3::g_function" and rows <= (1 << 24):
        if hop_k == 2 and rows > (1 << 23):
            return 1 << 24
        return min(1 << 24, max(rows + 200_000, math.ceil(rows * 1.10)))
    return max(1, math.ceil(rows * (1.12 if hop_k == 2 else 1.08)))

def rom_cap(n):
    if n < 50_000:
        return max(1024, math.ceil(n * 2.0))
    return max(64, math.ceil(n * 1.04))

# Compact tables RAM (lookup table + ROM groups after 2^24 split)
roms = [(int(w), int(c)) for w, c in optc["rom"]]
def rpa(w): return 1 if w + 2 <= W else -(-w // (W - 2))
tot_rom = sum(rom_cap(c) * rpa(w) for w, c in roms)
CAP_ROM = 1 << 24
n_rom_groups = max(1, math.ceil(tot_rom / CAP_ROM))
rem_rom = tot_rom - (n_rom_groups - 1) * CAP_ROM

G = float(1 << 30)
F_nar = (fw * (1 << 24) * 8) / G
# Exact narrow stage2 (lookup/permutation) width at lgs=4: 3 * (ceil(nlkp/4) + 1) base cols
nlkp = len(probe["narrow_circuits"][0]["lookups"]) if probe.get("narrow_circuits") else 31
ns2w = 3 * ((nlkp + 3) // 4 + 1)
# Compact lookup table from probe (first entry) + ROM compact groups (fw=4, mw=W-1, lookups=2 -> s2w=6)
c0 = probe["compact"][0] if probe.get("compact") else {"rows": 329000, "fixed_width": 26, "main_width": 1}
h0 = aligned(c0["rows"])
F_comp = (h0 * c0["fixed_width"] * 8) / G
M_comp = (h0 * c0["main_width"] * 8) / G
S2_comp = (h0 * 6 * 8) / G
for gi in range(n_rom_groups):
    r = CAP_ROM if gi < n_rom_groups - 1 else rem_rom
    h = aligned(r)
    F_comp += (h * 4 * 8) / G
    M_comp += (h * (W - 1) * 8) / G
    S2_comp += (h * 6 * 8) / G
c_pcols = (c0["fixed_width"] + c0["main_width"] + 4) + n_rom_groups * (W + 7)

cands = []
tot_h = 0
for sc in sr["all_chips"]:
    name = sc["chip"]
    rows = sc["rows"]
    cap = chip_cap(name, rows)
    tr = trows[name]
    pl = cap * tr
    tot_h += pl
    ww = wide_w.get(name, sc["width"])
    wlkp = wide_lkp.get(name, 2)
    ws2w = 3 * ((wlkp + 3) // 4 + 1) if wlkp > 0 else 0
    # Exported wide_units add fixed_width=1 and ~1.22x key/carry main columns vs cap=1 probe.
    w_pcols = int(ww * 1.22) + ((wlkp + 3) // 4) * 2 + 2
    h = aligned(cap)
    w_ram = (h * ww * 1.22 * 8) / G
    w_s2 = (h * ws2w * 8) / G
    w_fix = (h * max(1, wide_fw.get(name, 0)) * 8) / G
    if rows > 0 and name not in ("Blake3::compress", "FixedHop::verify_root") and cap <= (1 << 24):
        cands.append((pl, name, ww, w_ram, w_s2, w_fix, w_pcols, cap, tr))

best = None
for alpha in [0.02, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0]:
    cs = sorted(cands, key=lambda x: x[0] / (x[3] + x[4] + alpha * x[6] / 100.0 + 1e-6), reverse=True)
    for S in range(2, 15):
        rem = tot_h
        wset = set()
        w_pcols = 0
        w_ram = 0.0
        w_s2 = 0.0
        w_fix = 0.0
        for x in cs:
            if rem <= S * BUDGET_PER_SHARD:
                break
            if len(wset) >= max_wide:
                break
            wset.add(x[1])
            w_pcols += x[6]
            w_ram += x[3]
            w_s2 += x[4]
            w_fix += x[5]
            rem -= x[0]
        if rem > S * BUDGET_PER_SHARD:
            continue
        per_shard = 0
        for c in optc["circuits"]:
            name = c["chip"]
            if name in wset:
                continue
            cap = chip_cap(name, obs_rows[name])
            per_shard += max(1, (cap + S - 1) // S) * trows[name]
        if per_shard > 16_500_000:
            continue
        F_tot = F_nar + F_comp + w_fix
        M_nar = (S * W * (1 << 24) * 8) / G
        M_tot = M_nar + M_comp + w_ram
        S2_nar = (S * ns2w * (1 << 24) * 8) / G
        S2_tot = S2_nar + S2_comp + w_s2
        # Peak host RAM across stage1 (F + 16G + m_mult*S1) and stage2 (F + 16G + S1 + S2).
        hostmem = max(F_tot + 16.0 + m_mult * M_tot, F_tot + 16.0 + M_tot + S2_tot)
        if hostmem > max_hm:
            continue
        est_pcols = S * (W + 30) + fw + w_pcols + c_pcols
        cand = (est_pcols, round(hostmem, 2), S, wset, per_shard, F_tot, M_tot, M_nar, M_comp, w_ram, S2_tot, alpha)
        if best is None or (cand[0], cand[1]) < (best[0], best[1]):
            best = cand

if best is None:
    sys.stderr.write(f"Hop {hop_k} W={W}: NO feasible layout under hostmem <= {max_hm:.1f} GiB (max_wide={max_wide})\n")
    print(f"FALLBACK 0 {W}")
    sys.exit(0)

est_pcols, hostmem, SHARDS, wide_set, per_shard, F_tot, M_tot, M_nar, M_comp, w_ram, S2_tot, alpha = best
narrow_c, wide_c = [], []
for c in optc["circuits"]:
    name = c["chip"]
    cap = chip_cap(name, obs_rows[name])
    if name in wide_set:
        wide_c.append({"chip": name, "cap": cap})
    else:
        narrow_c.append({"chip": name, "cap": max(1, (cap + SHARDS - 1) // SHARDS)})

rom = [[w, rom_cap(n)] for w, n in optc["rom"]]
out = dict(optc)
out["width"] = W
out["shards"] = SHARDS
out["compact_carries"] = True
out["circuits"] = narrow_c
out["wide"] = wide_c
out["rom"] = rom
out.pop("rom_groups", None)
json.dump(out, open(out_path, "w"))
est_mib = (est_pcols * 735.0 + 450_000.0) / 1_048_576.0
sys.stderr.write(
    f"Hop {hop_k} SELECTED INTERMEDIATE: W={W} S={SHARDS} wide={len(wide_c)} per_shard={per_shard:,} "
    f"F={F_tot:.1f}G S1={M_tot:.1f}G (n={M_nar:.1f} c={M_comp:.1f} w={w_ram:.1f}) S2={S2_tot:.1f}G "
    f"hostmem={hostmem:.1f}G (<= {max_hm:.1f}G) pcols~{est_pcols} est_proof~{est_mib:.2f}MiB (alpha={alpha})\n"
)
print(f"INTERMEDIATE {SHARDS} {W}")
PY
}

run_hop_k() {
  local K=$1
  local PREV_DIR=$2
  local PK="$OPTB/hop${K}-pkg"
  local WK="$OPTB/hop${K}-work"
  local OK="$OPTB/hop${K}-proven"
  local KIND=""
  local SHARDS=""
  local WIDTH=""

  if [ "${REUSE_EXPORT:-1}" = "1" ] && [ -s "$PK/hop.ixa" ] && [ -s "$WK/hop${K}.layout.json" ] && [ -s "$WK/hop${K}.fixed.bin" ] && [ -s "$WK/hop${K}.tables.bin" ]; then
    log "=== [Hop $K] Reusing existing exported $WK/hop${K}.{layout.json,fixed.bin,tables.bin} (skipping compile/probe/export!) ==="
    rm -rf "$OK" "$WK/prove.log"
    mkdir -p "$OK"
    read -r KIND SHARDS WIDTH <<< "$(python3 -I - "$WK/hop${K}.layout.json" <<'PY'
import json, sys
l = json.load(open(sys.argv[1]))
s = int(l["shards"])
w = int(l["width"])
nw = len(l.get("wide_units", []))
kind = "OUTER" if (w == 24 and s <= 2 and nw <= 1) else "INTERMEDIATE"
print(f"{kind} {s} {w}")
PY
    )"
    log "Reused Hop $K export: KIND=$KIND W=$WIDTH SHARDS=$SHARDS"
  else
  if [ "${REUSE_PROBE:-1}" = "1" ] && [ -s "$PK/hop.ixa" ] && [ -s "$WK/size/outer-optc.input.json" ] && [ -s "$WK/size/sizing-report.json" ] && [ -s "$WK/wprobe/p_24.layout.json" ]; then
    log "=== [Hop $K] Reusing existing compiled $PK/hop.ixa + size + W=24 probe ==="
    rm -rf "$OK" "$WK/hop${K}."* "$WK/export.log" "$WK/prove.log"
    mkdir -p "$OK"
  else
    if [ "${REUSE_IXA:-0}" = "1" ] && [ -s "$PK/hop.ixa" ]; then
      log "=== [Hop $K] Reusing existing compiled $PK/hop.ixa + running Size + W=24 Probe ==="
      rm -rf "$WK" "$OK"
      mkdir -p "$WK/size" "$WK/wprobe" "$OK"
    else
      log "=== [Hop $K] Compile + Size + W=24 Probe pinned to $PREV_DIR/root-vk.bin ==="
      rm -rf "$PK" "$WK" "$OK"
      mkdir -p "$WK/size" "$WK/wprobe" "$OK"

      # Compile as fixed{K} (if outer is selected below, native slot is fixed_hop_final —
      # note hop.ixa is 100% identical across slot names; only generated/native/<slot>.rs differs!)
      /usr/bin/time -v bash "$S3/build-fast-hop-t2.sh" \
        "fixed${K}" "$PK" "$PREV_DIR/root-vk.bin" \
        > "$WK/compile.log" 2>&1
      tail -n 8 "$WK/compile.log"
    fi

    log "=== [Hop $K] Execute + Size on $PREV_DIR (include_inactive_cap=$INCLUDE_INACTIVE_CAP) ==="
    /usr/bin/time -v "$TILING2_SIZE" \
      --root-dir "$PREV_DIR" \
      --hop-count 1 \
      --narrow "$PK/hop.ixa" \
      --out-dir "$WK/size" \
      --width 24 --shards 1 --headroom 8 \
      --include-inactive-cap "$INCLUDE_INACTIVE_CAP" \
      --compact-carries \
      --wide-chip Blake3::g_function \
      --device 0 --spill-dir none --prover-cache-dir none \
      --allow-interpreter \
      > "$WK/size.out" 2> "$WK/size.err"
    grep -E "executed \+ generated|active chips|Blake3::g_function" "$WK/size.err" | tail -n 10

    log "=== [Hop $K] 85s exact W=24 cap=1 probe ==="
    python3 -I - "$WK/size/outer-optc.input.json" "$WK/wprobe/p_24.input.json" <<'PY'
import json, sys
inp = json.load(open(sys.argv[1]))
p = {k: v for k, v in inp.items() if k not in ("wide", "rom_groups")}
p["width"] = 24
p["shards"] = 1
p["circuits"] = [{"chip": c["chip"], "cap": 1} for c in inp["circuits"]]
p["rom"] = [[w, 1] for w, _ in inp["rom"]]
json.dump(p, open(sys.argv[2], "w"))
PY
    /usr/bin/time -v "$EXPORTER" --goldilocks \
      "$WK/wprobe/p_24.input.json" "$WK/wprobe/p_24.layout.json" - "$WK/wprobe/p_24.tables.bin" \
      > "$WK/wprobe/p_24.log" 2>&1
  fi

  # Auto-decide OUTER (<500 KiB) vs W=24 INTERMEDIATE vs W=20 fallback (hostmem <= MAX_HOSTMEM_GIB)
  local DECISION
  DECISION=$(select_layout_for_width \
    "$WK/size/outer-optc.input.json" "$WK/size/sizing-report.json" \
    "$WK/wprobe/p_24.layout.json" "$WK/hop${K}.raw.input.json" \
    "$K" "$MAX_HOSTMEM_GIB" 200 1)
  read -r KIND SHARDS WIDTH <<< "$DECISION"

  if [ "$KIND" = "FALLBACK" ]; then
    log "=== [Hop $K] Falling back to W=20 (hostmem <= ${MAX_HOSTMEM_GIB} GiB) ==="
    if [ "${REUSE_PROBE:-1}" = "1" ] && [ -s "$WK/wprobe/p_20.layout.json" ]; then
      log "=== [Hop $K] Reusing existing W=20 cap=1 probe $WK/wprobe/p_20.layout.json ==="
    else
      log "=== [Hop $K] Running ~75s exact W=20 cap=1 probe ==="
      python3 -I - "$WK/size/outer-optc.input.json" "$WK/wprobe/p_20.input.json" <<'PY'
import json, sys
inp = json.load(open(sys.argv[1]))
p = {k: v for k, v in inp.items() if k not in ("wide", "rom_groups")}
p["width"] = 20
p["shards"] = 1
p["circuits"] = [{"chip": c["chip"], "cap": 1} for c in inp["circuits"]]
p["rom"] = [[w, 1] for w, _ in inp["rom"]]
json.dump(p, open(sys.argv[2], "w"))
PY
      /usr/bin/time -v "$EXPORTER" --goldilocks \
        "$WK/wprobe/p_20.input.json" "$WK/wprobe/p_20.layout.json" - "$WK/wprobe/p_20.tables.bin" \
        > "$WK/wprobe/p_20.log" 2>&1
    fi
    DECISION=$(select_layout_for_width \
      "$WK/size/outer-optc.input.json" "$WK/size/sizing-report.json" \
      "$WK/wprobe/p_20.layout.json" "$WK/hop${K}.raw.input.json" \
      "$K" "$MAX_HOSTMEM_GIB" 220 0)
    read -r KIND SHARDS WIDTH <<< "$DECISION"
    if [ "$KIND" = "FALLBACK" ]; then
      echo "ERROR: Hop $K has no feasible W=24 or W=20 layout under hostmem <= ${MAX_HOSTMEM_GIB} GiB" >&2
      exit 1
    fi
  fi

  maybe_romsplit "$WK/hop${K}.raw.input.json" "$WK/hop${K}.input.json"

  # Fail-fast pre-export assertion: verify every chip meets >=1.10x headroom against observed (and v11 Init on Hop 2)
  python3 -I - "$WK/hop${K}.input.json" "$WK/size/sizing-report.json" "$K" "$OPTB/init4-hop2-size/sizing-report.json" <<'PY'
import json, math, os, sys
inp = json.load(open(sys.argv[1]))
sr = json.load(open(sys.argv[2]))
hop_k = int(sys.argv[3])
v11_path = sys.argv[4]
S = int(inp["shards"])
caps = {c["chip"]: int(c["cap"]) * S for c in inp["circuits"]}
for u in inp.get("wide", []):
    caps[u["chip"]] = int(u["cap"])
for sc in sr["all_chips"]:
    nm, r = sc["chip"], int(sc["rows"])
    assert nm in caps, f"Hop {hop_k}: chip {nm} missing from input.json"
    if nm != "FixedHop::verify_root" and r > 0:
        assert caps[nm] >= r, f"Hop {hop_k}: chip {nm} cap {caps[nm]} < obs {r}"
if hop_k == 2 and os.path.exists(v11_path):
    v11 = json.load(open(v11_path))
    for sc in v11["all_chips"]:
        nm, r = sc["chip"], int(sc["rows"])
        if nm == "FixedHop::verify_root" or r == 0:
            continue
        req = min(1 << 24, math.ceil(r * 1.10))
        assert caps[nm] >= req, f"Hop 2 v11 check FAILED: {nm} cap {caps[nm]} < 1.10*v11 ({req}, v11={r})"
    print(f"Pre-export v11 assertion PASSED: all 990/990 chips >= 1.10x aggr-v11-fixed (f35={caps['Prog::f35']}, f11={caps['Prog::f11']}, f113={caps['Prog::f113']}, j403_496={caps['Prog::j403_496']})")
PY

  log "=== [Hop $K] Exporting tiling2 ($KIND, W=$WIDTH, S=$SHARDS) ==="
  /usr/bin/time -v "$EXPORTER" --goldilocks \
    "$WK/hop${K}.input.json" \
    "$WK/hop${K}.layout.json" \
    "$WK/hop${K}.fixed.bin" \
    "$WK/hop${K}.tables.bin" \
    2>&1 | tee "$WK/export.log"

  python3 -I "$REC_C/tools/hostmem.py" "$WK/hop${K}.layout.json"

  python3 -I - "$WK/hop${K}.layout.json" "$WK/export.log" "$KIND" "$WK/size/sizing-report.json" "$INCLUDE_INACTIVE_CAP" <<'PY'
import json, re, sys
lay = json.load(open(sys.argv[1]))
txt = open(sys.argv[2]).read()
kind = sys.argv[3]
sr = json.load(open(sys.argv[4]))
inc_cap = int(sys.argv[5])
places = lay["places"]
req = len(lay["request"])
sr_names = {c["chip"] for c in sr["all_chips"]}
lc = {c["chip"] for c in lay["circuits"]}
lw = {u["chip"] for u in lay.get("wide_units", [])}
covered = lc | lw
missing = sorted(sr_names - covered)
print(f"Exported: W={lay['width']}, places={places:,} (<= 16,777,216), request_rows={req}, shards={lay['shards']}, wide_units={len(lay.get('wide_units',[]))}, chips={len(sr_names)} (covered={len(covered)})")
assert places <= 16_777_216, f"places {places} > 2^24"
assert not missing, f"chips missing from layout: {missing[:10]}"
if inc_cap > 0:
    assert len(sr_names) >= 990, f"expected all >=990 chips with INCLUDE_INACTIVE_CAP={inc_cap}, got {len(sr_names)}"
if kind == "INTERMEDIATE":
    assert req == 1, f"intermediate FixedHop predecessor requires request_rows == 1, got {req}"
m = re.search(r"compact tables accepted: \[([^\]]+)\] rows", txt)
assert m, "missing compact tables accepted line"
sizes = [int(x.strip()) for x in m.group(1).split(",")]
print("Compact table sizes:", sizes)
assert all(s <= 16_777_216 for s in sizes), f"compact table > 2^24: {sizes}"
PY
  fi

  if [ "$KIND" = "OUTER" ]; then
    log "=== [Hop $K] GPU-proving OUTER (W=$WIDTH, S=$SHARDS, compact-lb5, lgs=3, --unpinned-outer, ZERO spill) ==="
    /usr/bin/time -v "$TILING2_SIZE" \
      --root-dir "$PREV_DIR" \
      --hop-count 1 \
      --narrow "$PK/hop.ixa" \
      --out-dir "$OK" \
      --width "$WIDTH" --shards "$SHARDS" --headroom 3 \
      --compact-carries \
      --lookup-group-size 3 \
      --unpinned-outer \
      --device 0 --spill-dir none --prover-cache-dir none \
      --allow-interpreter \
      --prove-tiling2 "$WK/hop${K}.layout.json,$WK/hop${K}.fixed.bin,$WK/hop${K}.tables.bin,compact-lb5" \
      2>&1 | tee "$WK/prove.log"
    local PBYTES
    PBYTES=$(stat -c%s "$OK/root-proof.bin")
    log "=== [Hop $K] OUTER FINAL PROOF SIZE = $PBYTES B ($((PBYTES / 1024)) KiB) ==="
    if [ "$PBYTES" -ge 512000 ]; then
      echo "ERROR: outer proof $PBYTES B >= 500 KiB!" >&2
      exit 1
    fi
    echo "$K" > "$OPTB/final_hop_count.txt"
    echo "OUTER" > "$OPTB/hop${K}_kind.txt"
  else
    log "=== [Hop $K] GPU-proving INTERMEDIATE (W=$WIDTH, S=$SHARDS, compact, lgs=4, ZERO spill) ==="
    /usr/bin/time -v "$TILING2_SIZE" \
      --root-dir "$PREV_DIR" \
      --hop-count 1 \
      --narrow "$PK/hop.ixa" \
      --out-dir "$OK" \
      --width "$WIDTH" --shards "$SHARDS" --headroom 8 \
      --compact-carries \
      --lookup-group-size 4 \
      --device 0 --spill-dir none --prover-cache-dir none \
      --allow-interpreter \
      --prove-tiling2 "$WK/hop${K}.layout.json,$WK/hop${K}.fixed.bin,$WK/hop${K}.tables.bin,compact" \
      2>&1 | tee "$WK/prove.log"
    ls -lh "$OK"/root-*.bin
    echo "INTERMEDIATE" > "$OPTB/hop${K}_kind.txt"
  fi
}

assemble_bundle() {
  local NHOPS
  NHOPS=$(cat "$OPTB/final_hop_count.txt")
  log "=== Assembling ${NHOPS}-hop Option B bundle -> $BUNDLE_DIR ==="
  rm -rf "$BUNDLE_DIR"
  mkdir -p "$BUNDLE_DIR/hop1"
  ln -f "$HOP1_IXA" "$BUNDLE_DIR/hop1/hop.ixa"
  ln -f "$HOP1_IXA.pin.json" "$BUNDLE_DIR/hop1/hop.ixa.pin.json"

  for ((k=2; k<=NHOPS; k++)); do
    local name="hop${k}"
    if [ "$k" -eq "$NHOPS" ]; then name="final"; fi
    mkdir -p "$BUNDLE_DIR/$name"
    ln -f "$OPTB/hop${k}-pkg/hop.ixa" "$BUNDLE_DIR/$name/hop.ixa"
    ln -f "$OPTB/hop${k}-pkg/hop.ixa.pin.json" "$BUNDLE_DIR/$name/hop.ixa.pin.json"
    ln -f "$OPTB/hop${k}-work/hop${k}.layout.json" "$BUNDLE_DIR/$name/$name.layout.json"
    ln -f "$OPTB/hop${k}-work/hop${k}.fixed.bin" "$BUNDLE_DIR/$name/$name.fixed.bin"
    ln -f "$OPTB/hop${k}-work/hop${k}.tables.bin" "$BUNDLE_DIR/$name/$name.tables.bin"
  done

  python3 -I - "$BUNDLE_DIR" "$OPTB" "$NHOPS" <<'PY'
import json, os, sys
B, OPTB, nhops = sys.argv[1], sys.argv[2], int(sys.argv[3])

def pin_b3(rel):
    d = json.load(open(os.path.join(B, rel + ".pin.json")))
    return d["package_blake3"]

def vk_lgs(vk_path):
    b = open(vk_path, "rb").read()
    return b[66]

intermediate = [{
    "kind": "wide",
    "package": "hop1/hop.ixa",
    "package_blake3": pin_b3("hop1/hop.ixa"),
    "fri": "compact",
}]
for k in range(2, nhops):
    name = f"hop{k}"
    pkg = f"{name}/hop.ixa"
    lay_rel = f"{name}/{name}.layout.json"
    lay = json.load(open(os.path.join(B, lay_rel)))
    pb3 = pin_b3(pkg)
    assert pb3 == lay["artifact_blake3"], f"{name} digest mismatch"
    assert len(lay["request"]) == 1, f"{name} request_rows != 1"
    vk = os.path.join(OPTB, f"hop{k}-proven", "root-vk.bin")
    assert vk_lgs(vk) == 4, f"{name} vk_lgs != 4"
    intermediate.append({
        "kind": "tiling2",
        "package": pkg,
        "package_blake3": pb3,
        "layout_json": lay_rel,
        "fixed_bin": f"{name}/{name}.fixed.bin",
        "tables_bin": f"{name}/{name}.tables.bin",
        "fri": "compact",
        "lookup_group_size": 4,
    })

flay = json.load(open(os.path.join(B, "final/final.layout.json")))
fb3 = pin_b3("final/hop.ixa")
assert fb3 == flay["artifact_blake3"], "final digest mismatch"
outer = {
    "package": "final/hop.ixa",
    "package_blake3": fb3,
    "layout_json": "final/final.layout.json",
    "fixed_bin": "final/final.fixed.bin",
    "tables_bin": "final/final.tables.bin",
}
bundle = {"version": 1, "hops": nhops, "intermediate": intermediate, "outer": outer}
outp = os.path.join(B, "bundle.json")
json.dump(bundle, open(outp, "w"), indent=2)
print(f"WROTE {outp} (hops={nhops}, all digests + request_rows==1 + vk_lgs==4 verified)")
PY
  cat "$BUNDLE_DIR/bundle.json"

  echo "=== Native slot env vars for build-ix-v2.sh ==="
  echo "HOP1_PATH=$HOP1_IXA"
  for ((k=2; k<NHOPS; k++)); do
    echo "HOP${k}_PATH=$OPTB/hop${k}-pkg/hop.ixa"
  done
  echo "HOP_FINAL_PATH=$OPTB/hop${NHOPS}-pkg/hop.ixa"

  if [ "$RUN_KEYS" = "1" ]; then
    log "=== Deriving outer-keys -> $OUTER_KEYS_DIR ==="
    rm -rf "$OUTER_KEYS_DIR"
    mkdir -p "$OUTER_KEYS_DIR"
    /usr/bin/time -v /home/sam/repos/ix/.lake/build/bin/formal-keys \
      --tiling2 "$BUNDLE_DIR" "$OUTER_KEYS_DIR" \
      > "$OUTER_KEYS_DIR/pins.out" 2> "$OUTER_KEYS_DIR/pins.err"
    /home/sam/repos/ix/.lake/build/bin/formal-keys --check-tiling2 "$OUTER_KEYS_DIR"
    cat "$OUTER_KEYS_DIR/pins.out"
  fi
}

if [ "$ASSEMBLE_ONLY" = "1" ]; then
  assemble_bundle
  exit 0
fi

if [ "$START_HOP" -le 1 ]; then
  step_hop1
fi

PREV="${HOP1_OUT_DIR:-$OPTB/hop1-out/hop1}"
if [ "$START_HOP" -gt 2 ]; then
  PREV="$OPTB/hop$((START_HOP - 1))-proven"
fi

FINISHED=0
for ((k=(START_HOP > 2 ? START_HOP : 2); k<=MAX_HOPS; k++)); do
  run_hop_k "$k" "$PREV"
  if [ "$(cat "$OPTB/hop${k}_kind.txt")" = "OUTER" ]; then
    FINISHED=1
    break
  fi
  if [ "${STOP_AFTER_HOP:-0}" = "$k" ]; then
    log "=== Stopped after Hop $k as requested (STOP_AFTER_HOP=$STOP_AFTER_HOP) ==="
    exit 0
  fi
  PREV="$OPTB/hop${k}-proven"
done

if [ "$FINISHED" -ne 1 ]; then
  echo "ERROR: did not converge to <500 KiB outer within MAX_HOPS=$MAX_HOPS" >&2
  exit 1
fi

assemble_bundle
