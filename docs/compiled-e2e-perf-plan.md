# Compiled 3-Stage E2E Performance Status & Sub-1hr Mathlib Roadmap

Status snapshot for the 100% Lean-compiled 3-stage E2E pipeline (Stage 1 `ixvm-c` + Stage 2 `aggr` + Stage 3 7-hop `lean-tiling2-v1` shrinker) on `1× RTX PRO 6000 Blackwell` (`97.9 GiB` VRAM, `249 GiB` host RAM, `0` swap, `224.7 GiB` systemd `user-30033.slice` ceiling; runs capped at `MemoryMax=220G`, `MemorySwapMax=0`, zero disk spill).

## 1. Repository & Branch State

- **`ix`** (`/home/sam/repos/ix`, branch `perf/compiled-e2e-sync`, HEAD `4bad8f4b2`, clean, **not pushed**):
  - Rebased/merged with `origin/jcb/ixcc` up to `cf7fa81d0` (includes PR #712 and PR #713 soundness audit fixes `11de3a351` C1, `fd1472c1f` H1/M1–M9; keeps the `784c2b8` Lean `CertiFRI` pin + local Cargo `[patch]` to `/home/sam/repos/CertiFRI/multi-stark`).
  - Key local commits since `origin/jcb/ixcc`:
    - `4e99d37e9` — pure-Lean `FixedIxvmKey`, universal Stage 3, zero-copy & GPU perf wins
    - `3a55bcf05` — Tier-1 `ixvm-c` fixes, 3-phase `device_peak`, `ShardRows` cache, equation overrides
    - `9732f7726` — VRAM-scaled GPU cell defaults (`DEFAULT_DEVICE_CELLS = 2_000_000_000` in [planning.rs](../crates/aiur/src/trace/stark/planning.rs))
    - `784af25ce` — `self_vk_adm` in `allowed_blob` + tail-split `take4U64Checked`
    - `9789336e0` — reject unsegmented ROM circuits in `fixed-ixvm-export --self-adm`
    - `e788107a2` — merge `origin/jcb/ixcc` (`cf7fa81d0`) keeping local `CertiFRI` pin
    - `46aa95cee` — 1024-entry L1 hot cache in `QueryTable::lookup_or_start_fixed` ([query.rs](../crates/aiur/src/query.rs))
    - `4bad8f4b2` — `Stream8` (`Bytes8`) proof-stream ABI + branchless `readU64VecN8K1..K7` unroll4 ([StarkWireStream8.lean](../IxCCAiur/IxCCAiur/Compression/StarkWireStream8.lean), [AggrSplitFixed8.lean](../IxCCAiur/IxCCAiur/Compression/AggrSplitFixed8.lean), [DirectByteRead8.lean](../IxCCAiur/IxCCAiur/DirectByteRead8.lean), [AggrStreamABI.lean](../IxCCAiur/IxCCAiur/AggrStreamABI.lean), [BigNatLower.lean](../IxCCAiur/IxCCAiur/BigNatLower.lean), [CompilerCli.lean](../IxCCAiur/IxCCAiur/CompilerCli.lean), [aggregate.rs](../crates/ix-prover/src/aggregate.rs), [main.rs](../crates/stark-verifier-native/src/main.rs))
- **`CertiFRI`** (`/home/sam/repos/CertiFRI`, branch `perf/compiled-e2e-gpu`, HEAD `2605179`, clean, **not pushed**):
  - `1b4e3f8`, `d6d2813`, `637cc93`, `041a8a6`, `35a1e17` — zero-copy Recompute LDE, in-place block panels, GPU host pins, greedy partial holds, header-only scratch reserve fixes.
  - `2605179` — return `None` on lookup graph LDE OOM and clear sticky CUDA error (`21/21` `cuda::tests::recompute` passing; prevented `claim 13` crash on `Mathlib`).

## 2. Verified Benchmark Progression

All completed runs below passed full 3-stage proving, 7-hop compression, and `ix verify --aggregate --dev-keys --allow-uncertified-ixvm` with `RC=0`, `< 500 KiB` final proof, and `0` swap / `0` disk spill (`--max-ram 210`, `IX_SHRINK_SPILL_DIR=none`, `IX_SHRINK_PROVER_CACHE=none`, `RUSTFLAGS=-Ctarget-cpu=native`).

### `Init` (`s4`, `56,306` claimable constants)

| Run | Changes | Stage 1+2 | Stage 3 (7 hops) | Prove + Compress | Peak S1+S2 RSS | Proof Size |
|---|---|---:|---:|---:|---:|---:|
| `v11` | Baseline compiled + `FixedIxvmKey` | `22.15m` | `14.42m` | `36.57m` | — | `496.29 KiB` |
| `v13` | `self_vk_adm` + `ixvm-c-v13` + `optb-u5` | `13.40m` | `12.50m` | `25.90m` | — | `494.9 KiB` |
| `v14` | `2.0B` default + `CertiFRI 2605179` + `-Ctarget-cpu=native` + `hot_cache` | `13.18m` | `11.97m` | `25.15m` | `98.79 GiB` | `495.04 KiB` |
| `v15 r2` | `Stream8` (`Bytes8`) + fixed `f*_rofold_loop` PGO remap | `12.83m` | `11.82m` | `24.65m` | `95.13 GiB` | `496.29 KiB` |
| `v15b` | + `readU64VecN8Unroll4` | `12.70m` | `11.82m` | `24.52m` | — | — |
| **`v15c`** | **+ branchless `readU64VecN8K1..K7` (`4bad8f4b2`)** | **`12.12m`** | **`11.82m`** | **`23.93m`** | **`96.69 GiB`** | **`497.54 KiB`** |

`Init` `join 5` profile progression (`v13` → `v15c`):
- Total rows: **`214.4M → 122.55M` (`−42.8%`)**
- `readU64LE8`: `16.24M → 2.88M` (`−82.3%`); `readU64VecN8K6`: `2.98M` (99.3% of `BatchProof` `u64` vectors sit at non-zero byte offset `k = 6`)
- `<ROM:3>` dropped `~160M → 30.9M`; `<ROM:11>` dropped `20.5M → 7.1M` (`−65.1%`); `<ROM:4>` dropped `17.2M → 7.2M`
- `join 5`: exec `76.7s → 62.3s` (`−18.8%`), record `22.1 → 17.3 GiB` (`−21.7%`), cells `23.85B → 21.98B` (`12 → 11` shards, `−7.8%`)
- `Wrap 1`: `19.64B / 61.1s → 17.21B / 54.2s` (`−12.4%`)

### `Mathlib` (`s20`, `684,691` claimable constants)

| Run | Status | Stage 1+2 | Stage 3 (7 hops) | Prove + Compress | Verify | Peak RSS (S1+S2 / S3) | Proof Size |
|---|---|---:|---:|---:|---:|---:|---:|
| `v13` (`1.5B`, resumed) | First full 3-stage compiled `Mathlib` proof (`RC=0`) | `67.05m` (+`23.5m` cached) | `12.02m` | — | `9.75m` (`6.04 ms` STARK) | `183.56 / 212.38 GiB` | `498.1 KiB` |
| **`v14`** (`2.0B`, clean single-shot) | **Current best complete `Mathlib` (`RC=0`)** | **`80.47m`** | **`12.07m`** | **`92.53m`** | `9.40m` (`4.28 ms` STARK) | `207.37 / 212.36 GiB` | **`499.9 KiB`** |
| `v15c` (`2.0B`, stopped at +43m) | Partial join validation (`join 34` & `join 6` completed) | proj. `~65–68m` | proj. `~12m` | proj. `~76–80m` | — | — | — |

Partial `Mathlib v15c` join measurements before stopping:
- `join 34` (internal): `100.8s` exec, `26.7 GiB` record, `37.25B` cells (`19` sh), `60.4s` GPU (vs `v14` `~145s` / `~37 GiB` / `~42B` / `~75s`: `−28%` RAM, `−30%` exec, `−15%` GPU).
- `join 6`: `101.8s` exec, `25.7 GiB` record, `35.32B` cells (`18` sh), `57.1s` GPU.

### Exact Breakdown of Where Time Goes (`Mathlib v14` = `92.53m`, `v15c` ≈ `~78m`)

In `Mathlib v14` (`92.53m` prove+compress; GPU-active floor `64.72m`):
- **Stage 1 claims (20):** `23.77m` GPU (`917.5B` cells, `1.55 s/B`; `claim 13` alone took `333s` exec, `50.3 GiB` record, `63.3B` cells, `181.8s` GPU) + **`10.1m` (`608s`) claim-phase CPU-exec GPU idle** (avg claim exec `236s` / `37.7 GiB`, RAM-limited to `k ≈ 2.3` concurrent executors on `220 GiB`, never `k = 4`).
- **Stage 2 binary joins (19) + Discharge + Wrap:** `25.78m` GPU (`801.2B` cells, `1.93 s/B`) + `3.10m` D+W GPU + **`6.1m` (`366s`) serial depth-5 top-of-tree idle** (`join 18 → 36 → 37 → root`) + `1.2m` (`70s`) mid-tree idle. (`v15c` cuts join GPU `~−3–4m` and eases join RAM/exec by `~28–30%`, bringing Stage 1+2 to `~65–68m`.)
- **Stage 3 (7 hops):** `12.07m` (`701.9s` across Hops 1–7: Hop 1 `164s`, Hop 2 `182s`, Hop 3 `145s`, Hop 4 `58s`, Hop 5 `48s`, Hop 6 `38s`, Hop 7 `52s`).
- **Startup + framing:** `2.67m` (`160s`, first claim exec) + `2.40m` process framing.

## 3. Built Artifacts & NVMe Scripts

Stored under `/opt/dlami/nvme/ix-bench/e2e-compiled/` (`~33 GiB` free on `/opt/dlami/nvme`):
- Stage 1: `ixvm-c/ixvm-c-v13.ixa` (`479` fn / `500` prepared, `CERTIFIED`, predates PR #713 C1)
- Stage 2:
  - `aggr-v13/envelope.ixa` + `envelope.ixa.self-adm.bin` (`337 B`, `CERTIFIED`, `ByteList` ABI)
  - `aggr-v15c/envelope.ixa` + `envelope.ixa.self-adm.bin` (`335 B`, `ArtifactValid=true`, `--uncertified --certified-compile`, `Stream8` + `K1..K7`, `groups=69`, `vectorized=40`, `aggr.vk` `5.46 MB`)
  - `aggr-v15-dumps/aggr-1596912-{0..4}.ixi` (all 5 real `Init` aggregation invocations for fast `stark-verifier-native plan-native` profiling)
- Stage 3: `stage3/optb-u5/bundle-u5/bundle.json` (7 hops, universal over Stage 2 VK, rebuilt Hop 7 `Prog::f35=512`)
- Binary: `.lake/build/bin/ix` (currently linked with `ixvm-c-v13.ixa` + `aggr-v15c/envelope.ixa` + `optb-u5` + `CertiFRI 2605179` + `-Ctarget-cpu=native`)
- Key scripts: `build-aggr-v15.sh`, `stage3/relink-ix-v12.sh`, `run-e2e-v4.sh`, `run-init-v14.sh`, `run-init-v15c.sh`, `run-mathlib-v14.sh`, `run-mathlib-v15c.sh`.

## 4. Key Findings & Settled Dead Ends

1. **Binary join-tree shard-cascade threshold (`1.56B`):** Internal joins follow `cells ≈ 15.8B + 0.78B·(sL + sR)`. The fixed point `s* = 15.8 / (plan − 1.56)` converges only for `plan > 1.56B`. At `1.5B` (`v13`), shards diverged (`25 → 43 → 55 → 60`, `root = 80.6B / 354.6s`); at `2.0B` (`v14`), shards converged (`root = 25 sh / 49.8B / 127.5s`). Keep global `DEFAULT_DEVICE_CELLS = 2.0B`.
2. **`Blake3::compress` has no `2^21` padding cliff in production:** `planning.rs:1294` (`record_shape`) is only the legacy uniform path (`options.packing == Some(false)`). Production uses `plan_incremental` ([streaming.rs](../crates/aiur/src/trace/stark/streaming.rs)) with unpadded `record_rows` and `dyadic_split_with_min_cells` (`~0.1%` padding). `Blake3::compress` (`W=2382`, `2.28M` real rows on `Init join 5`) scales linearly with real opened-row bytes; it shrinks naturally when child proofs are fewer or narrower.
3. **`ExtGl` as native `Field` is poor ROI right now:** Goldilocks residues (`< 2^64 − 2^32 + 1`) intentionally exceed `BigNatLower`'s `2^56` `Field` cap, and `~11.5k` LOC of existing certified `BigNat*Proof`s assume the `Limbs` ABI. Changing it touches IxCC core + the trusted-externs ledger (`~12–15k` LOC) for only `~1.5–2.2m` GPU.
4. **`native-ixvm` claim exec is DRAM-latency bound:** `-Ctarget-cpu=native` (verified AVX-512 codegen) + `QueryTable` L1 `hot_cache` saved `0%` on `Mathlib` claim execution (`204 → 206s`, `268 → 268s`, `282 → 282s`) because execution stalls on random DRAM accesses into multi-GB `RowIndex`/`Memory` tables.
5. **Non-starters:** `Recompute`-everywhere on joins (`1.7×` slower/cell, `~104 GiB` workspace) and `IX_SHRINK_PROVER_CACHE` (`.lde` files are `22–46 GiB` each, exceeding remaining NVMe space).
6. **Compiler `--uncertified` pitfall:** Under `--uncertified --no-embedded-meta`, [CompilerCli.lean](../IxCCAiur/IxCCAiur/CompilerCli.lean) defaults `useFrontNoInline := embeddedSchedLoaded` (`false`), ignoring `schedule.json` `noinline` annotations and causing `poly-shape` to blow up past `210 GiB` RAM, and also leaves `certifiedCompile = false` and `vecMaxChips` uncapped. Always pass `--uncertified --certified-compile --front-noinline --max-hot-chips 48 --vec-max-chips 40 --fuel-erase-min 36028797018963968` and wrap `ixcc-aiur` in `MemoryMax=48G`.

## 5. Structural Roadmap to `< 60 min` (Target `< 55 min`)

From `~76–80m` (`v15c` projected), we need **`~20–25m`** of structural cuts (no workload-specific shard-sizing heuristics):

### Priority 1 — `k=4`-ary Joins (`Shape 19`: `19 → 7` joins, depth `5 → 3`) — **est. `−13 to −15m`**
- **Why:** Even after `Stream8`, binary aggregation pays `~35B` fixed per-join cost 19 times on `Mathlib s20` (`~22m` GPU + `~5m` depth-5 serial tail). Collapsing to 4-ary joins (`5` leaf4 + `1` internal4 + `1` root) removes 12 of 19 joins (`~47%` fewer join cells), cutting `~10–12m` GPU, `~3m` serial tail, and `~15m` join CPU exec-seconds.
- **Clean design:** Add Shape `19` (`aggr_join4`) verifying 4 children (each `Ixvm | Aggr` kind) whose accepted claim is the left-associative fold of the existing pair-merge. Soundness follows by applying the already-proved pair step 3 times (`AggregateSpec.lean` stays untouched).
- **Surface (~2.5–4k LOC Lean + ~500–700 LOC Rust):**
  - Lean: `Ix/Aggr/Protocol.lean` (Shape 19), `AggrSplitFixed8.lean` / `FixedIxvmPure.lean` (4-child dispatch, shared-VK optimization when all 4 children share `ixvm.vk` or `aggr.vk`), `AggrStreamABI.lean` + `DirectEntryOrd.lean` + `FixedIxvmLinkProof.lean` (extra proof/claim slots or packed stream).
  - Rust: `crates/ixon/src/shard.rs` (n-ary `AggNode` + `ixes` tag), `crates/aggregate-controller/src/{plan,streams}.rs`, `crates/ix-prover/src/aggregate.rs`, `ix verify` structural coverage.
  - Memory note: With `Stream8` (`~26 GiB` per binary join), a `leaf4` join record should be `~35–40 GiB` and an `internal4` record `~55–65 GiB`, comfortably fitting `220 GiB` with `k=2` or solo admission.

### Priority 2 — CertiFRI `s2` Lookup-Graph Partitioning + 1× Host Trace Retention — **est. `−4.5m` GPU**
- **Root cause (confirmed by `diag-spike-claim2` with `MULTI_STARK_CUDA_MEMORY_LOG=1`):**
  1. **Wide-shard `7.98s` spike (`active=228` in recompute tier):** `build_recomputable_ldes` (`/home/sam/repos/CertiFRI/multi-stark/src/cuda/pcs.rs:2029-2065`) stores non-tall (`< 2^20`) matrices as `CommittedLde::Stored` in host memory and drops their 1× trace `Arc`. `admits_graph` (`types.rs:3098-3105`) requires `has_resident_with_trace`, so `~180` tiny lookup jobs fall back to `graph=false` CPU execution (`0.04–0.14s` each instead of `0.002s` on GPU) even with `97 GiB` VRAM free.
     - **Fix (~40–60 LOC Rust):** Retain the 1× host trace `Arc` alongside the host LDE for non-recomputed matrices so the tiled GPU lookup-graph kernel admits them. Byte-identical proofs.
  2. **Tall-shard `9.4–17.3s` spike (~25 shards across `Mathlib`, `active=6..15`, height `2^23`):** `2^25` LDE height enters recompute tier unconditionally. In `diag` (unpipelined, `free=97.6 GB`), `lookup job 0` (`11.7 GB` output, `24.7 GB` target) runs `graph=true` in `0.60s` (`total s2 = 0.89s`). Under `--aggregate --lanes 1` (pipelined next-shard record + generator state resident), `free < 24.7 GB` causes `admit_lookup_job` (`types.rs:2486-2533`) to fall back to the cooperative CPU path (`9.4–17.3s`).
     - **Fix (~150 LOC CUDA + ~40 LOC Rust):** Partition `lookup_graph_lde_impl` temporary buffers (`deltas`, `messages`) over `p` sequential lookup-group slices into the same output LDE when `target > free` (`11.4 GB / p` scratch, so `job 0` fits in `~2–3 GB` free VRAM and runs in `~0.6–1.2s` instead of `9.4s`). Also add a `types.rs` unit test for the `96 GiB` / `40 GiB` state / `64 GB` LDE / `12 GB` output scenario, and optionally log `MULTI_STARK_CUDA_MEMORY_LOG=1` on one `--aggregate` run to verify `graph=true` on every tall shard.

### Priority 3 — Stage 1 `ixvm-c` Claim Exec & Trace Size — **est. `−6 to −10m`**
Stage 1 is now the single largest bucket (`~34m`: `24m` GPU + `10m` CPU-exec starvation on `20` claims). Concrete investigations:
1. **Tighten `ixvm-c` circuit grouping (`--max-hot-chips` / `--vec-max-chips`):** `ixvm-c-v13` emits `558–649` active circuits per claim shard vs `437–523` in `v12` (`+25%` wider opened rows). Tighter grouping shrinks **both** Stage 1 claim proving and `Blake3` `blake3U64RowLoop` hashing in every downstream leaf join. Zero proof work.
2. **Eliminate outlier claims (`claim 12/13/14` at `48–50 GiB` / `308–335s` exec / `59–63B` cells):** Rebalance the partitioner (`mathlib-f52-s20`) or move to uniform `s28–s32` shards **once `k=4`-ary joins land** (with `k=4`, `s32` only needs `8 + 2 + 1 = 11` joins instead of `31` binary joins!). Smaller, uniform `~25 GiB` / `~140s` claims let `k=3–4` executors run concurrently on `220 GiB` RAM, directly eliminating most of the `10.1m` claim-phase GPU idle and cutting `2.7m` startup time in half.
3. **Profile `native-ixvm` memory layout (`RowIndex` / `Memory`):** Attack the DRAM-latency bottleneck in `crates/aiur` / `ixvm-c` (e.g., compacting hot query table entries, reducing pointer indirection, or trimming top `ixvm-c` circuits on `claim 13`).

### Priority 4 — Stage 3 Compression (`12m → ~7–8m`, optional **est. `−4m`**)
- Hops 1–3 account for `~8.2m` (`164s + 182s + 145s`) of the `11.8–12.1m` total (`optb-u5`, 7 hops).
- Ideas: cut 7 hops → 5–6 hops if Hop 1/2 shrink faster (e.g. wider `tiling2` `W` or tuned `--lookup-group-size`), and profile `pack` (`22s` + `11s`) + `exec` (`65s` on Hop 1, `24s` on Hop 2).

## 6. Certification & Release Hygiene TODOs

Before cutting a production/certified release (do these once `< 60m` `Mathlib` is hit):
1. **Certify `Stream8` (`~1,700–1,900` LOC, 0 `sorry`, standard 3 axioms):**
   - [DirectByteRead8.lean](../IxCCAiur/IxCCAiur/DirectByteRead8.lean) (+~700 LOC): `Bytes8Ord.mono/nil`, `readBytes8_sound_N`, `readBlocks8_sound_N`, `readSlotBytes8_sound`, `readSlotBytes8_sound_of_check`, `Spine8Ord`, `spineOrd8_of_bytes8Ord` (mirroring [DirectByteRead.lean](../IxCCAiur/IxCCAiur/DirectByteRead.lean); un-private or copy the ~10 needed evaluation-inversion helpers).
   - New `RootValOk8.lean` (+~90 LOC): `valOk_spine8` (leave `HeapOrdered.SpineOrd` untouched).
   - `RecursiveFirInput.lean` (+~180 LOC): `Bytes8Layout`, `bytes8Ok`, `inputBytes8_sound`, `encodeBytes8`, `srcBytes8`, `sourceLayout8Ok` (verify `BigNatWholeProof.BTVRCtor` supports 8 inline scalars + 1 ptr for `cons8`).
   - `DirectEntryOrd.lean` (+~220 LOC): `directWrapper8`, `slotReads8_inv`, `directWrapper8_sound`, `slotBytes8_input`.
   - [FixedIxvmLinkProof.lean](../IxCCAiur/IxCCAiur/FixedIxvmLinkProof.lean) (+~880 LOC): `FixedFields8Spec`, `layoutForFixed8_spec` (with `b8IsPtr`), `resolveFixed8Layouts`, `fixed8InputsOk/_sound`, `directBridgeFixed8_sound`, `directEntryFixed8Ok/_goldilocks`, `fixed8SplitArgs_aligned`, and `checkFixedSplit8Certified_sound` (plus wiring `.envelopeSplitFixed8` in [CompilerCli.lean](../IxCCAiur/IxCCAiur/CompilerCli.lean) line 1862).
   - Rebuild `aggr` with `CERTIFIED=1` and replay all new/modified theorem modules with `lake env lean --run Scripts/KernelReplay.lean --worker <Module>`.
2. **Rebuild `ixvm-c` and `aggr` with PR #713 C1 (`11de3a351`):** `ixvm-c-v13.ixa` predates C1; rebuild both artifacts from current HEAD before claiming certified soundness.
3. **Upstream `CertiFRI` changes & rotate pins:** Push/merge `CertiFRI` `perf/compiled-e2e-gpu` (plus the Priority 2 `s2` fix), remove the local Cargo `[patch]` in `Cargo.toml`, update `Cargo.lock` / `lakefile.lean` / all 4 `lake-manifest.json`s, and rotate `tools/formal-aiur.keys` + `tools/ep1-tiling2/` so production runs drop `--dev-keys` and `--allow-uncertified-ixvm`.
4. **Run full verification gates:** `CheckDocs.lean --check-claim-policy`, `SourceHygiene.lean`, `CheckSharedLakePins.lean`, `CheckTcbDisjointness.lean`, `CheckNonVacuityWitnesses.lean --check`, `CheckClaimTheorems.lean`, and `CertiFRI` `cargo test`.

## 7. Cold-Start Artifact Reconstruction & Profiling Guide

The minimal reproducible build recipes, equation overrides, and PGO profiles are checked into [Scripts/compiled-e2e/](../Scripts/compiled-e2e/) (`~380 KB` total, zero binaries) so a fresh GPU host can reconstruct every artifact from git and immediately resume profiling.

### 7.1 Fresh GPU Host Setup
1. Clone both branches side by side (matching the local `[patch]` in `Cargo.toml`):
   - `/home/sam/repos/ix` on `perf/compiled-e2e-sync`
   - `/home/sam/repos/CertiFRI` on `perf/compiled-e2e-gpu`
2. Put scratch/regenerable caches on instance NVMe (`/opt/dlami/nvme/ix-bench/e2e-compiled/`) and create `qjit-cache/` (`MULTI_STARK_QUOTIENT_JIT_CACHE_DIR`) plus a symlink directory for the host CUDA driver libs (`cuda-driver-libs/` containing `libcuda.so.1`, `libnvidia-ptxjitcompiler.so.*`) if `nix develop` hides `/usr/lib/x86_64-linux-gnu`.
3. Build host binaries inside `nix develop`:
   ```bash
   nix develop --command lake build ix-compile
   nix develop --command env RUSTFLAGS="-Ctarget-cpu=native" \
     cargo build --release -p ix-prover --features cuda
   nix develop --command lake -d IxCCAiur build ixcc-aiur fixed-ixvm-export
   ```
4. Always wrap heavy runs in a `MemoryMax` cgroup with swap disabled (`systemd-run --user --scope -p MemoryMax=220G -p MemorySwapMax=0 -- ...` for `Mathlib`/`Init`, `MemoryMax=48G` for `ixcc-aiur`) and keep `IX_SHRINK_SPILL_DIR=none` and `IX_SHRINK_PROVER_CACHE=none`.

### 7.2 Rebuilding `.ixe` Environments & `.ixes` Shard Manifests
Export `Init` and `Mathlib` closures and generate balanced static shard manifests (`ix shard`, ~6s for `Init`, ~30s for `Mathlib`):
```bash
# Export .ixe closures (see docs/cli.md for `ix compile` / `ix-compile` flags)
# Partition into static DAG-closed shards:
ix shard /opt/dlami/nvme/ix-bench/init.ixe --shards 4 -o $E2E/shards/init-f52-s4-v12.ixes
ix shard /opt/dlami/nvme/ix-bench/mathlib.ixe --shards 20 -o $E2E/shards/mathlib-f52-s20-v12.ixes
```
*(When testing `k=4`-ary joins, also generate `s28` / `s32` manifests via `--shards 28` / `--shards 32`.)*

### 7.3 Rebuilding All 3 Compiled Stages & Relinking `ix`
All scripts live in `Scripts/compiled-e2e/` (seed `overrides.json` and `pgo/*.json` into `$E2E/` or override env vars):
1. **Stage 1 (`ixvm-c`, ~15–20 min):**
   - Run [build-ixvm-c-317.sh](../Scripts/compiled-e2e/build-ixvm-c-317.sh) to export `pureVerify-317.ixe` (note: update `EXPECTED_ROOT_ADDRESS` after PR #713 C1 rebuilds).
   - Run [build-ixvm-c-v13.sh](../Scripts/compiled-e2e/build-ixvm-c-v13.sh) using [pgo-ixvm-v13.json](../Scripts/compiled-e2e/pgo/pgo-ixvm-v13.json) to emit `ixvm-c-v13.ixa`, `.pin.json`, `.demand.json`, and `ixvm-c-v13.vk`.
   - Export `ixvm-tables.json` for Stage 2 fixed-key linking via `IxCCAiur/.lake/build/bin/fixed-ixvm-export`.
2. **Stage 2 (`aggr`, ~6 min per compile):**
   - **Certified `ByteList` (`aggr-v13`):** [build-aggr-v13.sh](../Scripts/compiled-e2e/build-aggr-v13.sh) with [overrides.json](../Scripts/compiled-e2e/overrides.json) and [pgo-v13-exact.json](../Scripts/compiled-e2e/pgo/pgo-v13-exact.json).
   - **`Stream8` (`aggr-v15c`):** [build-aggr-v15.sh](../Scripts/compiled-e2e/build-aggr-v15.sh) with [overrides.json](../Scripts/compiled-e2e/overrides.json) and [pgo-v15c.json](../Scripts/compiled-e2e/pgo/pgo-v15c.json).
   - **Important PGO remapping rule:** When Lean edits shift `Prog::f<id>` numbers, run pass 1 (`PGO_JSON=/nonexistent`, `~6m`) to write `envelope.ixa.names.json`, then remap **both** `Prog::f<id>` AND suffixed loop chips `Prog::f<id>_rofold_loop` (`roFold3ptChecked` / `roFold2ptChecked`) by base Lean name before pass 2. Dropping `*_rofold_loop` packs `roFold` into giant `27K`-node cold groups (`+8B` cells / `+32s` per join).
   - Both scripts automatically dump `aggr.vk` and the `<artifact>.self-adm.bin` sidecar (`fixed-ixvm-export --self-adm`).
3. **Stage 3 (7-hop `optb-u5` universal shrinker, ~45–60 min cold):**
   - Export Hop 1 closure with [build-hop1-v5.sh](../Scripts/compiled-e2e/build-hop1-v5.sh), then compile vectorized Hop 1 (`hop1-v5-vec2/hop.ixa`) with [build-hop1-v5-vec2.sh](../Scripts/compiled-e2e/build-hop1-v5-vec2.sh) + [pgo-hop1-tight.json](../Scripts/compiled-e2e/pgo/pgo-hop1-tight.json).
   - Run [build-optb-bundle.sh](../Scripts/compiled-e2e/build-optb-bundle.sh) (`HOP1_IXA=$E2E/hop1-v5-vec2/hop.ixa MAX_HOPS=7`) to generate Hops 2–7 and assemble `bundle-u5/bundle.json` + `outer-keys-u5/`. Because Hop 1 is universal over Stage 2's VK, Stage 3 does **not** need rebuilding when iterating on Stage 2 (`aggr`).
4. **Relink `ix` (~7 min) & Run E2E:**
   - Run `ART_PATH=... AGGR_PATH=... bash Scripts/compiled-e2e/relink-ix-v12.sh` (exports `RUSTFLAGS=-Ctarget-cpu=native`, links `libix_ffi_net.a` and `.lake/build/bin/ix`, and generates `.lake/build/formal-generated/`).
   - Run [run-init-v15c.sh](../Scripts/compiled-e2e/run-init-v15c.sh) (~24 min) or [run-mathlib-v15c.sh](../Scripts/compiled-e2e/run-mathlib-v15c.sh) via [run-e2e-v4.sh](../Scripts/compiled-e2e/run-e2e-v4.sh) inside `nix develop` + `MemoryMax=220G`.

### 7.4 Fast Profiling & Diagnostic Machinery (No Full E2E Needed)
- **Dump real aggregation `.ixi` inputs (`~3 min` via `Init`):**
  Set `IX_AGGR_DUMP_DIR=$E2E/aggr-dumps` during an `Init` run (or partial `Mathlib` run) to save every join/discharge/wrap invocation as `aggr-<pid>-<idx>.ixi` (`~170 MB` each).
- **1-minute `aggr` chip-row & cell-plan profiling (`stark-verifier-native plan-native`):**
  After `lake build ix` updates `.lake/build/formal-generated/`, build and run:
  ```bash
  nix develop --command env RUSTFLAGS="-Ctarget-cpu=native" \
    cargo build --release --features aggregation-compiled -p stark-verifier-native
  AIUR_TRACE_SHARD_MAX_CELLS=2000000000 \
  STARK_VERIFIER_PROFILE=$OUT/prof-join5.json \
    target/release/stark-verifier-native plan-native \
      $OUT/envelope.ixa $E2E/aggr-dumps/aggr-*-0.ixi $OUT/plan-join5.json
  ```
  - `prof-join5.json` (`{"functions": [{"name", "rows"}, ...]}`) gives exact per-chip logical rows (resolve `Prog::f<id>` via `envelope.ixa.names.json`).
  - `plan-join5.json` gives exact `stage1_cells`, `shards`, and `layout.memory_intervals` (`[width, start, end]` per ROM table).
- **Single-claim CUDA phase & VRAM-spike diagnostics (`~4–5 min`):**
  Run `ix prove env mathlib.ixe --ixes mathlib-f52-s20-v12.ixes --shards 2 --assume-binding --fresh --max-ram 210 --dev-keys --allow-uncertified-ixvm` with `MULTI_STARK_PHASE_TIMERS=1` and `MULTI_STARK_CUDA_MEMORY_LOG=1` (and a fresh `HOME` so cached shard proofs aren't reused).
  - Grep `lookup job\|lookup device path\|recompute-tier\|stage1_commit\|shard: active\|quotient single` to inspect exact GPU/CPU dispatch and VRAM headroom.
  - Note: unpipelined `--shards K` reproduces the `active=228` `build_recomputable_ldes` host-trace bug, whereas the `active=6` tall-shard `free < 24.7 GB` cooperative fallback only fires under pipelined `--aggregate --lanes 1`.
- **Fast `CertiFRI` CUDA unit tests (`~30s`):**
  ```bash
  nix develop --command cargo test --manifest-path /home/sam/repos/CertiFRI/Cargo.toml \
    -p multi-stark --features cuda --lib cuda::tests::recompute
  ```
- **Fast `QueryTable` unit tests (`~10s`):**
  ```bash
  nix develop --command cargo test -p aiur --features native --lib query::tests
  ```

