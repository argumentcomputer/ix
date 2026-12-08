# Hardware Tiers and Resource Sizing (Ix 0.5)

Verification and proving have dramatically different hardware footprints. Verifying a proof or checking an environment with `ixck` runs on a standard laptop; proving whole libraries (such as Lean `Init`, `Std`, or `Mathlib`) is designed for GPU hosts with generous host RAM.

## 1. Reference Hardware Tiers

| Tier | Representative Hardware | Intended Workloads | Key Settings |
|---|---|---|---|
| **Tier 1: Reference GPU Prover** | 1–4× **96 GiB Blackwell GPU** (e.g. RTX PRO 6000 Blackwell), ≥ 256 GiB host RAM, fast NVMe | Whole-library sharded proving (`Init`, `Std`, `Mathlib`), aggregation, Endpoint 1 STARK shrinking (`--stark` / `--stark-zk`) | Default `AIUR_TRACE_SHARD_MAX_CELLS=1500000000` (`1.5e9`, conservative 96 GiB headroom; `2000000000` / `2.0e9` opt-in validated at ~84.4 GiB peak / 11.2 GiB headroom), `AIUR_GPU_TRACE=generated` or `compiled+generated` |
| **Tier 2: Mid-Range GPU Prover** | **48 GiB GPU** (e.g. L40S / RTX 6000 Ada / A6000), ≥ 128 GiB host RAM | Single-claim proving, medium libraries, smaller sharded runs | Lower `AIUR_TRACE_SHARD_MAX_CELLS` to `600000000`–`750000000` (`0.6e9`–`0.75e9`), pass `--max-ram` matching host RAM less headroom |
| **Tier 3: CPU Verifier & Kernel Checker** | **8–16 GiB RAM**, 4+ CPU cores, no GPU | `ixck check`, `ix verify` (batch and shrunk Endpoint 1 STARKs), `ix margin verify`, small CPU proofs (`--jobs`) | CPU build (`lake build ixck` / `lake build ix`); no CUDA required |
| **Tier 4: Source Build Host** | **≥ 64 GiB RAM** (or ≥ 32 GiB RAM + fast swap), 8+ cores | Compiling `IxCK/Kernel/Binding/Witness.lean` (~56 GiB peak RSS) and cold `formal-codegen` (~15–30 min once per revision) | `lake exe cache get`, `LEAN_NUM_THREADS=4..6`, `CARGO_BUILD_JOBS=6` |

## 2. Verifier Footprint (CPU-Only)

- **`ixck check`:** Pure CPU execution. Small modules check in milliseconds; `Init`/`Std` check in seconds; full `Mathlib` checks comfortably within ~16 GiB RAM.
- **`ix verify` (Endpoint 1 `IXSTARK6` v3):** Pure CPU execution, verifying compact outer STARK proofs in well under a second (`< 150 ms` typical for Endpoint 1 Lean/Rust verification) with minimal RAM.
- **`ix margin verify`:** Verifies 257-byte canonical Merkle inclusion proofs (up to 8 BLAKE3-256 compressions) in microseconds and negligible memory.

## 3. Prover Memory and Sharding Controls

`ix shard` and `ix prove --aggregate` share a host-memory budget model (see [prover-resource-defaults.md](prover-resource-defaults.md) and [aiur-gpu-proving.md](aiur-gpu-proving.md)). By default the prover plans against `MemTotal` minus 20% and does **not** inspect cgroup limits; when running inside a container or systemd memory cap (`MemoryMax`), pass the same `--max-ram <GiB>` to both `ix shard` and `ix prove`.

| Setting | Default | Purpose |
|---|---|---|
| `AIUR_TRACE_SHARD_MAX_CELLS` | `1500000000` (`1.5e9`) in Rust planner (`planning.rs:23`, `lanes.rs:1495`) | Committed cells per CUDA trace shard at `log_blowup = 2`. `1.5e9` provides conservative 96 GiB VRAM headroom; `2000000000` (`2.0e9`) is a validated opt-in on 96 GiB Blackwell GPUs (~84.4 GiB peak / 11.2 GiB headroom); use `600000000`–`750000000` on 48 GiB GPUs. |
| `--max-ram <GiB>` | `0.8 × MemTotal` | Whole-process host memory budget shared across execution records and per-lane workspaces. Pass the same value to `ix shard` and `ix prove`. |
| `--lanes <N>` | Visible GPU count | Number of resident prover lanes (one per GPU by default). |
| `--jobs <N>` | — | Run CPU prover lanes (hosts without GPUs or CPU-only proving). |
| `--exec-jobs <N>` | `min(max(cores / lanes, 1), 3)` (`EXECUTIONS_PER_GPU = 3`) | Cap host execution threads per GPU lane; explicit `--exec-jobs N` overrides the default cap. |
| `--shard-rows <N>` | `0` (planner-chosen, capped at `2^23` on GPU) | Optional power-of-two cap on rows per circuit per trace shard. |
| `AIUR_RECORD_MAX_BYTES` | `128 GiB` | Per-claim execution record ceiling; claims exceeding this are automatically bisected and checkpointed. |
| `AIUR_GPU_TRACE` | `compiled+generated` (when compiled writers linked), else `cpu` | Stage-1 main-trace population mode: `cpu`, `generated`, `compiled`, or `compiled+generated`. |
| `AIUR_LANES_CACHE_DIR` | — | Persistent directory for completed shard proofs, join subtrees, and bisected partition checkpoints (enables resuming interrupted runs). |
| `--retention retain\|regenerate\|auto` | `auto` | Controls whether commitments are retained across prover rounds or regenerated to bound VRAM residency. |
| `--spill-dir <DIR>` / `IX_SHRINK_SPILL_DIR` | `~/.ix/cache/stark-spill` (for `lb >= 4` Endpoint 1 proving) | Directory for disk-backed Stage-1 LDE matrix spilling during `ix compress --stark` / `--stark-zk` (set `IX_SHRINK_SPILL_DIR=0`/`off`/`none` to disable auto-spilling; proofs are byte-identical). |
| `--gpu-device <N>` / `MULTI_STARK_CUDA_DEVICE` | `0` | Select a specific CUDA device for single-proof commands (`ix prove`, `ix compress --stark`). |

## 4. Multi-GPU Proving Notes

- Always pair `--out-ixes <proven.ixes>` with `ix prove --aggregate`: if any heavy leaf exceeds `AIUR_RECORD_MAX_BYTES` and is bisected, `--out-ixes` writes the updated partition required by `ix verify --aggregate --ixes`.
- **Host & VRAM hardening:** The controller pairs predicted-record admission with a live OS `VmRSS` safety guard (deferring additional concurrent executions when `VmRSS + predicted_record > host_limit`, while always allowing at least one active executor to prevent deadlock). On CUDA lanes, prover setup is serialized (`gpu_use`), cached CUDA memory pools are released cleanly on `Ixvm` ↔ `Aggr` switches, and `DeviceTrace::write_rows` fallback tiles are bounded to 64 MiB (`WRITE_ROWS_TILE_BYTES`).
- Keep `AIUR_LANES_CACHE_DIR` and `--spill-dir` on fast local NVMe storage; cache keys incorporate verifying keys and STARK parameters so stale proofs are never reused across parameter changes.
- For full multi-GPU scheduling, device trace population, and reproducible benchmark harness scripts, see [aiur-gpu-proving.md](aiur-gpu-proving.md).
