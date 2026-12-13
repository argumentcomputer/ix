# GPU Proving, Compression, and IxCCAiur Engineering Invariants

This document records hard-won performance, memory-safety, build-time, and soundness invariants for the `ix` GPU proving stack, `multi-stark` (`CertiFRI`), Endpoint 1 STARK compression (`lean-tiling2-v1`), and the `IxCCAiur` compiler.

---

## 1. GPU Proving & Memory Invariants

### 1.1 Never Export `MULTI_STARK_SPILL_DIR` Globally for Leaf / Aggregation Proving
- **Invariant:** Keep leaf (`IxVM`) and aggregation (`ix_aggr`) proving 100% VRAM-resident on 96+ GiB GPUs. Only pass a spill directory to the Endpoint 1 `lb=4` shrinker (`IX_SHRINK_SPILL_DIR`).
- **Why:** In `multi-stark`, setting `spill_dir = Some(...)` unconditionally routes `commit_main_streaming` and `accelerated_lookup_commit` through the disk-backed streaming path, disabling the VRAM-resident GPU lookup builder even when the entire trace fits in VRAM. On a 13.5B-cell Mathlib leaf shard (9 trace shards), a stray global `MULTI_STARK_SPILL_DIR` slowed `stark/lookup_construction` by **56×** (`0.29s → 16.4s/shard`) and total shard proving by **13.3×** (`14.6s → 194.9s`).
- **Rule:** Configure spill exclusively via `IX_SHRINK_SPILL_DIR` (which only applies to the Endpoint 1 shrinker), never via global `MULTI_STARK_SPILL_DIR` during `ix prove --aggregate`.

### 1.2 Keep `batch_pins` Device-Resident (Avoid Host Tile Thrash)
- **Invariant:** Generated traces (`TraceSource::Generated`) must evaluate stage-1 pinning (`z₀`) directly in VRAM via `write_device_rows` and the GPU barycentric kernels (`interpolate_chunk_tile_t` / `CudaFriWorkspace::interpolate_generated`), reusing one `CudaFriWorkspace` per distinct `(height, shift)`.
- **Why:** `multi_stark::pinning::evaluate_generated` on CPU fans Rayon threads across `512 KiB` (`PIN_TILE_CELLS = 1 << 16`) tiles, serializing on `DeviceTrace::write_rows` and transferring 600–800 GB/proof over PCIe D2H (`~56%` of total aggregate proving time). Moving `witness_pins` onto GPU cut `Init` `stark/batch_pins` **5.33×** (`112.7s → 21.1s`) and Mathlib leaf pinning to `~2.1s/claim`.
- **Fallback invariant:** On the host fallback path (`DeviceTrace::write_rows`), use an aligned host-chunk cache (`8 MiB` chunks, `max_slots >= 2 * rayon::current_num_threads()`, recycled `Vec<Val>` buffers, `MaybeUninit` downloads) to avoid FIFO eviction thrash and serialized `mmap`/`munmap` TLB shootdowns.

### 1.3 Single-Index Matrix Access on `CudaMmcsData::Hybrid`
- **Invariant:** Never index `self.mmcs.get_matrices(prover_data)[idx]` on a mixed VRAM/NVMe `CudaMmcsData::Hybrid` commitment. Always use single-index `self.mmcs.get_matrix(prover_data, idx)`.
- **Why:** `CudaMmcs::get_matrices` loops over all matrices in the commitment and calls `SpilledMatrix::read_all()` on every spilled sibling at once. Reading one small VRAM-resident wide unit next to 6 spilled `2^23` `lb=4` shards materialized `534.7 GiB` into host RAM and triggered instant cgroup OOM kills.

### 1.4 Always Respect Cgroup Memory Ceilings (v2 and v1)
- **Invariant:** Every RAM-budget and host-spill decision (`crates/record-pool/src/host.rs`, `crates/proof-compression/src/storage.rs`, `Ix/Aggr/Parameters.lean`, and `multi-stark/src/cuda/mod.rs` `host_memory_info`) must clamp `/proc/meminfo` `MemTotal` / `MemAvailable` against the minimum finite ancestor limit in `/proc/self/cgroup` (`memory.max` / `memory.current` for cgroup v2, `memory.limit_in_bytes` / `memory.usage_in_bytes` for cgroup v1).
- **Why:** In systemd scopes (`MemoryMax=220G`), Docker, and CI containers, `/proc/meminfo` reports full host RAM, causing Tier-2 GPU→host spills and record-pool admission to overshoot the cgroup cap and die with `SIGKILL` (`oom-kill`).
- **Glibc arena hygiene:** Call `ix_common::release_host_memory()` (`malloc_trim(0)`) between `proveLanes` and Endpoint 1 `shrink` so retained arenas do not artificially depress OS `MemAvailable` and trigger unnecessary NVMe spills.

### 1.5 Wire All Generated CUDA Trace Writers & Cache `DownloadTile`
- **Invariant:** Ensure every hot Aiur system (`ixvm`, `aggregation`, `verifier`) registers its compiled CUDA trace writers and reuses a cached `DownloadTile` under `write_rows_tile` instead of allocating per call.
- **Why:** Unwired `aggregation` writers forced joins onto the GPU bytecode interpreter (`~120s/join` vs `~22s/join`, a **5.3×** slowdown), and per-call `DownloadTile` allocation caused `2.83×` `cudaHostAlloc` churn.

### 1.6 Account for Non-Sharded `DeviceRecord` and Concurrent LDE Waves in Stage-1 VRAM Admission
- **Invariant:**
  1. `plan_stage1_retention` (`crates/aiur/src/trace/stark/streaming.rs`) must subtract any non-sharded `DeviceRecord` size (`!record.host_population.sharded()`) from its static `vram_limit` before deciding whether to retain full 4× Stage-1 shards across the challenge barrier.
  2. `multi-stark/src/cuda/witness.rs` (`commit_witness_evaluations`) must include `lde_bytes / 16` padding/fragmentation slack in `resident_footprint`, subtract `merkle_bytes` from `wave_headroom`, and divide `wave_size` by `max_workspace + max_new_unretained_source_bytes` (not `max_workspace` alone).
- **Why:** On large Mathlib claims (`17.6 GiB` non-sharded `DeviceRecord` on a `96 GiB` GPU), omitting `non_sharded_rec` from `vram_limit` retained a full 4× Stage-1 shard alongside the `17.6 GiB` record, leaving too little VRAM for `stage1_commit_header_only`; under-estimating per-wave unretained 1× traces and `sppark` column stride padding then caused `construct_resident` to launch concurrent waves straight into `CUDA generated trace LDE failed (2): out of memory` instead of reducing `wave_size` or falling back to `construct_bounded`.

---

## 2. Multi-Hop `lean-tiling2-v1` Compression Rules

### 2.1 `places` Expansion vs Naive `rows * ceil(width / W)`
- `tiling_export2` (`Periodic.lean`) emits one template row per arithmetic gate/span and per lookup/chunk (`places = Σ cap_i * len(templates[i].rows)`), which is **6–15×** larger than `rows * ceil(width / W)` on lookup-heavy chips (`Blake3::take_block`, `StarkHash::b3_rows_chunks`, `Pcs::rows_pop`). Always size shards against actual `probe.layout.json` `places`.

### 2.2 `chooseCarriers` Channel Exclusivity (`TilingExport2.lean`)
- Every lookup channel `(tag, sub)` referenced by a `"wide"` unit must remain present in at least one non-wide chip (`!wideIdx`). Promoting both ends of a 2-chip channel orphans it. Known mutually exclusive pairs in `StarkShrinkNarrow`:
  - `VkDigest::lookup_jumps` ↔ `VkDigest::drop_power`
  - `StarkHash::b3_rows_chunks` ↔ `Pcs::rows_pop`
  - `Pcs::ro_fold_3pt` ↔ `Pcs::bucket_update_3pt`
  - `Pcs::ro_fold_2pt` ↔ `Pcs::bucket_update_2pt`

### 2.3 Recursive Chunked Wide Units & `ProverKeyCache` Keys
- **Depth column:** Recursive wide chips with chunked receive/send (`> W - 2`) carry an extra `+1` depth field (`chip.depth.column.is_some()`). `callable_payload_len` in `tiling2_backend.rs` must include `+ usize::from(has_depth)` so trailing padding is trimmed accurately.
- **Cache key stability:** `retain_preprocessed` (`new_system` vs `new_system_without_preprocessed`) is hashed into `ProverKeyCache` keys (`cache.rs`). Changing it invalidates multi-100-GiB `.lde` caches and degrades Stage-2 `TraceBacking::Borrowed` throughput.
- **Preflight checks:** Always validate `bundle.json` (version, hops, referenced files) and `tools/formal-aiur.keys` shrinker pins *before* running `proveLanes`. Unify `IX_SHRINK_PROVER_CACHE` / `IX_PROVER_KEY_CACHE` and normalize disable tokens (`0`/`off`/`none`/`false`) so `"0"` is never treated as a directory path `./0`.

---

## 3. `IxCCAiur` Compiler, Circuit Structure & Soundness Invariants

### 3.1 Lean 4 Refcount-2 Array/HashMap Copy Traps
- **Invariant:** In hot FIR/Aiur passes (`PolyFunSpecialize`, `DeadFieldErase`, `SplitFastpath`), never mutate an `Array` or `Std.HashMap` field while the enclosing struct or array element still has refcount ≥ 2.
- **Rules:**
  1. Destructure structs (`let { parent, tag, children } := uf`) before calling `.set!` / `.push` on array fields.
  2. Never call a path-compressing `uf.find` and discard the updated state (`let (r, _) := uf.find id`) while `uf` remains live — provide a read-only zero-alloc `findRoot` plus one-pass `compressAll` and memoized cycle-guarded extraction (`extractAllSigs`).
  3. Replace `let m := arr[i]!; arr := arr.set! i (m.insert k v)` with `arr := arr.modify i (·.insert k v)`.
  4. Use `@[noinline] forceStage` barriers when timing pure stages (`IXCC_STAGE_TIMES=1`) so Lean's LCNF compiler does not sink one stage's evaluation inside a later stage's timer.
- **Impact:** Fixing these dropped `PolyFunSpecialize` (`polySpec`) **62.6×** (`99.9s → 1.60s`), `DeadFieldErase` **15.1×** (`30.8s → 2.0s`), `SplitFastpath` to `42ms`, and total `link-env` lowering **15.9×** (`135s → 8.5s`).

### 3.2 Always Use Parallel 32-Core `exportPreparedPlanTimedIO`
- Both `IxCCAiur/IxCCAiur/Driver.lean` (`compileTypedPackageCertifiedIO`) and `Aiur/Aiur/Trace/Export.lean` (`exportPlanParallelWithEncoding`) must delegate to `Aiur.Trace.exportPreparedPlanTimedIO` (parallel `Grouping.compile` + largest-first `IO.asTask` `checkChipEnables` + `Array`-backed `replays`) rather than single-threaded `exportPreparedPlanWithEncoding`.

### 3.3 Preventing False-Positive `BigNat` Taint (`PolyShapeInfer`)
- Exclude bounded-small `Nat` primitives (`0 < m && m <= natLimit56` for `.natMod`, `m < natLimit56` for `.natLand`) and dead non-field intrinsic bodies (e.g. `Blake3Linear`) when inferring polymorphic `BigNat` datatypes in `inferBigPolyDatas`. Otherwise a single `Option Nat` carrying `BigNat` welds onto small `Option Nat`s and propagates `BigNat` across `ByteList` and `DigestWords` (`blake3.hash_words` arity failure + `18.4×` variable bloat).

### 3.4 Cross-Repo Fail-Closed Pin Parity (`CertifiedBuild.lean` ↔ `Ix/Cli/FormalAiur.lean`)
- Whenever a new certified pass flag (`const_fold`, `join_point_inline`, `inline_fuse`) is added to `IxCCAiur/IxCCAiur/CertifiedBuild.lean` and `.ixa.pin.json`, `Ix/Cli/FormalAiur.lean` (`parseCompiledIxvmPinJson` and `checkStaticHfuelParametric`) **must** be updated in lockstep to:
  1. Parse the boolean key fail-closed (rejecting `null` or non-boolean values when present),
  2. Include its exact fuel/depth multiplier in `checkStaticHfuelParametric`, and
  3. Reject `true` under `allowUncertified = false` until every downstream end-to-end soundness theorem bridges the pass.

### 3.5 Cross-Shard `Quot` Basis Package Split (`ClaimVerify.lean`)
- `Quot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `Quot.sound`) is the only multi-record Lean basis package that can be split across shards by `ix shard` (all other basis packages are single `muts` blocks).
- When a shard assumes `Quot.mk`/`Quot.sound` on its frontier before visiting owned `Quot`, `buildAssumedSingletonCis` installs all 4 `BasisKind.quotK.declsA` idempotently; owned `Quot` in `buildOwnedDeclsAt` (`ClaimVerify.lean:7728`) therefore needs an `alreadyQuot` guard mirroring `alreadyPUnit` (`:7765`), or the shard partitioner must co-locate `Quot.*` in one shard.

### 3.6 `LookupGroupPolicy::FriAware`
- `Aiur/Aiur/MultiStarkSpec.lean` formally proves LogUp equivalence for `LookupGroupPolicy::FriAware`, and CertiFRI binds `lookupGroupSize` into `vk_digest`. Always include `LookupGroupPolicy` in prover/verifier cache keys (`SystemKey`) to prevent cross-policy cache aliasing.

---

## 4. Build & Verifier TCB Hygiene

- **Shared `nvcc` cache (`crates/aiur-tracegen/src/bundle.rs`):** Cache content-addressed `.o` / `.ptxas` files in `<target>/nvcc-cache` (overridable via `IX_NVCC_CACHE_DIR`) rather than Cargo's per-fingerprint `$OUT_DIR`, so Cargo fingerprint changes do not recompile hundreds of identical `.cu` trace writers.
- **Decouple `formal-generated/build.rs`:** Keep `aiur` behind the optional `emit` feature of `aiur-tracegen` (`default-features = false` in `formal-generated` `[build-dependencies]`) and set `[profile.release.package.formal-generated] codegen-units = 32` with monomorphic Goldilocks executors.
- **Zero Rust in the Verifier TCB:** Production verification always runs through the formally verified Lean verifier (`ix verify --aggregate`, never `--rust-verifier`), using the verify-only `.ixe` loader (`deEnvVerifiedForVerify`) and single-pass `inertUsers` check.
