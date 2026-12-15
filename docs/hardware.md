# Hardware Tiers and Resource Sizing (Ix 0.5)

Verification and proving have dramatically different hardware footprints. Verifying a proof or checking an environment with `ixck` runs on a standard laptop; proving whole libraries (such as Lean `Init`, `Std`, or `Mathlib`) is designed for GPU hosts with generous host RAM.

## 1. Reference Hardware Tiers

| Tier | Representative Hardware | Intended Workloads | Key Settings |
|---|---|---|---|
| **Tier 1: Reference GPU Prover** | 1–4× **96 GiB Blackwell GPU** (e.g. RTX PRO 6000 Blackwell), ≥ 256 GiB host RAM, fast NVMe | Whole-library sharded proving (`Init`, `Std`, `Mathlib`), aggregation, Endpoint 1 STARK shrinking (`--mode stark` / `--mode stark-zk`) | `AIUR_TRACE_SHARD_MAX_CELLS` defaults to `1500000000` (`1.5e9`) on a 96 GiB card (the default scales with VRAM, section 3); `2000000000` (`2.0e9`) is an opt-in reported at ~84.4 GiB peak / 11.2 GiB headroom on an earlier revision, `AIUR_GPU_TRACE=generated` or `compiled+generated` |
| **Tier 2: Mid-Range GPU Prover** | **48 GiB GPU** (e.g. L40S / RTX 6000 Ada / A6000), ≥ 128 GiB host RAM | Single-claim proving, medium libraries, smaller sharded runs | The default on a card under 90 GiB is `1000000000` (`1.0e9`). Whether that fits in 48 GiB has not been measured; lower `AIUR_TRACE_SHARD_MAX_CELLS` to `600000000`–`750000000` (`0.6e9`–`0.75e9`) if the device runs out of memory, and pass `--max-ram` matching host RAM less headroom |
| **Tier 3: CPU Verifier & Kernel Checker** | **8–16 GiB RAM**, 4+ CPU cores, no GPU | `ixck check`, `ix verify` (batch and shrunk Endpoint 1 STARKs), `ix margin verify`, small CPU proofs (`--jobs`) | CPU build (`lake build ixck` / `lake build ix`); no CUDA required |
| **Tier 4: Source Build Host** | **≥ 64 GiB RAM** (or ≥ 32 GiB RAM + fast swap), 8+ cores | Compiling `IxCK/Kernel/Binding/Witness.lean` (~56 GiB peak RSS) and cold `formal-codegen` (~15–30 min once per revision) | `lake exe cache get`, `LEAN_NUM_THREADS=4..6`, `CARGO_BUILD_JOBS=6` |

## 2. Verifier Footprint (CPU-Only)

- **`ixck check`** runs on the CPU. Full Mathlib includes unsafe inductives from the pinned Aesop and Batteries dependencies, which IxCK declines. Use [IxVM](../IxCK/Kernel.lean) for the claimable subset. For a local measurement run `ixck check input.ixe --workers 8 --bench-out timings.json` and report the CPU, worker count, revision and artifact. Whole-run `check-time` spans command entry to verdict, including input authentication. `peak-rss` is process peak resident memory in bytes when available. No full-Mathlib acceptance or memory estimate follows from a partial check.
- One [Init + Std measurement](../Benchmarks/Kernel/ixck-initstd.json) on a shared Xeon 6975P-C host with `--workers 8` took 195.314 s from checker command entry to verdict (196.39 s process wall time, 4,809,076 KiB peak RSS). Whole admission accepted 100,402 records, including 922 tier constants checked for typing only. Six tier axioms triggered exit 9. The separate reporting pass checked or read 97,054 records for 117,694 named subjects.
- **`ix verify` (Endpoint 1 `IXSTARK6` v3):** Pure CPU execution, verifying compact outer STARK proofs in well under a second (`< 150 ms` typical for Endpoint 1 Lean/Rust verification) with minimal RAM.
- **`ix margin verify`:** Verifies 257-byte canonical Merkle inclusion proofs (up to 8 BLAKE3-256 compressions) in microseconds and negligible memory.

## 3. Prover Memory and Sharding Controls

`ix shard split` and `ix prove env --aggregate` share a host-memory budget model (implemented in [the aggregation planner](../crates/aggregate-controller/src/plan.rs) and [the GPU trace code](../crates/aiur/src/trace/stark/gpu.rs)). The default budget is 80% of the smaller of physical memory and the static cgroup ceiling, when present. An explicit `--max-ram` sets the budget for the whole process.

| Setting | Default | Purpose |
|---|---|---|
| `AIUR_TRACE_SHARD_MAX_CELLS` | Scaled by device VRAM (`default_device_cells_for_vram` in `crates/aiur/src/trace/stark/planning.rs`): `1.0e9` below 90 GiB, `1.5e9` from 90 GiB to under 140 GiB or when VRAM is unknown, `2.0e9` at 140 GiB and above | Committed cells per CUDA trace shard at `log_blowup = 2`. On a 96 GiB card the default is `1.5e9`; `2000000000` (`2.0e9`) is an opt-in there (reported ~84.4 GiB peak / 11.2 GiB headroom on an earlier revision). The `1.0e9` default has not been measured on a 48 GiB card; `600000000`–`750000000` is the fallback if it does not fit. |
| `--max-ram <GiB>` | `0.8 × min(MemTotal, cgroup limit)` | Whole-process host memory budget shared across execution records and per-lane workspaces. Pass the same value to `ix shard split` and `ix prove env`. |
| `--lanes <N>` | Visible GPU count | Number of resident prover lanes (one per GPU by default). |
| `--jobs <N>` | — | Run CPU prover lanes (hosts without GPUs or CPU-only proving). |
| `--exec-jobs <N>` | `min(max(cores / lanes, 1), 3)` (`EXECUTIONS_PER_GPU = 3`) | Cap host execution threads per GPU lane; explicit `--exec-jobs N` overrides the default cap. |
| `--shard-rows <N>` | `0` (planner-chosen, capped at `2^23` on GPU) | Optional power-of-two cap on rows per circuit per trace shard. |
| `AIUR_RECORD_MAX_BYTES` | `128 GiB` | Per-claim execution record ceiling; claims exceeding this are automatically bisected and checkpointed. |
| `AIUR_GPU_TRACE` | `generated` (when CUDA is enabled; `compiled+generated` opt-in), else `cpu` | Stage-1 main-trace population mode: `cpu`, `generated`, `compiled`, or `compiled+generated`. |
| `AIUR_LANES_CACHE_DIR` | — | Persistent directory for completed shard proofs, join subtrees, and bisected partition checkpoints (enables resuming interrupted runs). |
| `--retention retain\|regenerate\|auto` | `auto` | Controls whether commitments are retained across prover rounds or regenerated to bound VRAM residency. |
| `--spill-dir <DIR>` / `IX_SHRINK_SPILL_DIR` | `~/.ix/cache/stark-spill` (for `lb >= 4` Endpoint 1 proving) | Directory for disk-backed Stage-1 LDE matrix spilling during `ix compress` (set `IX_SHRINK_SPILL_DIR=0`/`off`/`none` to disable auto-spilling; proofs are byte-identical). |
| `--gpu-device <N>` / `MULTI_STARK_CUDA_DEVICE` | `0` | Select a specific CUDA device for single-proof commands (`ix prove claim`, `ix compress`). |

## 4. Multi-GPU Proving Notes

- Always pair `--out-ixes <proven.ixes>` with `ix prove env --aggregate`: if any heavy leaf exceeds `AIUR_RECORD_MAX_BYTES` and is bisected, `--out-ixes` writes the updated partition required by `ix verify --aggregate --ixes`.
- **Host & VRAM hardening:** The controller pairs predicted-record admission with a live OS `VmRSS` safety guard (deferring additional concurrent executions when `VmRSS + predicted_record > host_limit`, while always allowing at least one active executor to prevent deadlock). On CUDA lanes, prover setup is serialized (`gpu_use`), cached CUDA memory pools are released cleanly on `Ixvm` ↔ `Aggr` switches, and `DeviceTrace::write_rows` fallback tiles are bounded to 64 MiB (`WRITE_ROWS_TILE_BYTES`).
- Keep `AIUR_LANES_CACHE_DIR` and `--spill-dir` on fast local NVMe storage; cache keys incorporate verifying keys and STARK parameters so stale proofs are never reused across parameter changes.
- The guide to multi-GPU scheduling and device trace population was removed in the documentation consolidation and has no replacement in this tree. The code is [the GPU trace module](../crates/aiur/src/trace/stark/gpu.rs), and the benchmark harness is described in [benchmarking.md](benchmarking.md).
