# Three-hop compression chain and Mathlib timing (2026-12-09, overnight)

Follow-up to `stark-pipeline-handoff-2026-12-09.md`. Nothing here is committed or pushed.

## Result

The chain after the aggregate root is now three hops instead of nine, with zero disk spill,
under a 240 GiB cgroup cap, and one layout set / one final VK for both Init and Mathlib.

| Hop | Shape | Preset | Output | Wall |
|---|---|---|---|---|
| 1 | compress-wrap wide verifier (`hop1-cw.ixa`) | balanced | 5.40 MiB | 33 s |
| 2 | pinned narrow, 12 shards at 2^24 rows + `Blake3::g_function` wide at 2^23 | compact | 1.19–1.20 MiB | 156 s |
| final | unpinned narrow, 1 shard at 2^25 rows (LDE 2^29) + `g_function` wide at 2^21 | compact | 473.3 KiB (484,693 B) on Init and on Mathlib | 77 s |

- Total from an aggregate root: 264 s on Init and on Mathlib. Peak host RAM 168 GiB.
- Hop 2 breakdown: setup 37 s (of which witness packing 21 s), proof phases 92 s (stage 2 23 s,
  quotient 32 s, FRI 37 s), the rest commits. Final hop: setup 30 s, proof phases 40 s.
- The final proof is decoded and verified by the tool; hop 1 and hop 2 are verified by the next
  hop's in-circuit verifier execution. Final VK is 3,004 B and identical for both inputs.
- Reproduce: `/opt/dlami/nvme/ix-bench/hopmin/chain3.sh <name> <aggregate-root-dir>`
  (outputs in `hopmin/chain3-<name>/{hop1,hop2,final}`, log in `hopmin/logs/chain3-<name>.*`).
  Layouts: `hopmin/hop2-v3/`, `hopmin/final-v3/`, built by `hopmin/layouts-v3.sh`.

## Why it works

The old chain was long because every `lb=4` hop kept the 16x LDE of every column in host RAM,
which capped a hop at roughly 30–40M narrow places. The prover now keeps only 1x traces and
regenerates LDE regions on the GPU, so a hop can hold ~190M places (hop 2) and a 2^25-row shard
(final). Proof bytes are identical to the stored-LDE path wherever both can run.

Prover changes (CertiFRI working tree `/home/sam/repos/CertiFRI`, uncommitted; frozen copies of
each step in `hopmin/CertiFRI-snap{6..11}`):

- Recompute tier for preprocessed, stage-1, stage-2 and quotient commitments
  (`src/cuda/recompute.rs`, `LdeStorage { Stored, Recompute, Auto }`,
  env `MULTI_STARK_LDE_STORAGE`); evicted LDEs are dropped instead of copied to host.
- No NTT larger than sppark's compiled 2^28 domain: every region is assembled from row blocks.
- Coset-by-coset quotient on the device; stage-2 lookup traces kept at 1x.
- FRI: reduction on alpha-combined columns, query rows by barycentric evaluation from 1x traces,
  Merkle trees kept whole when host memory allows (truncated with rehash otherwise).
- One shared host copy of a preprocessed table used by several circuits.
- Differential tests in `src/cuda/tests/recompute.rs` (stored vs recompute, byte-identical).

ix changes (uncommitted):

- `crates/stark-shrinker/src/tiling2_backend.rs`: narrow shards share one padded fixed table
  through `System::new_shared` (needs the CertiFRI changes above).
- `crates/stark-shrinker/examples/tiling2_size.rs`: `all_chips` in the sizing report; the
  unpinned path decodes and verifies the proof it wrote.
- `crates/ix-prover/src/fixed_ixvm_key.rs`: table layout updated to the Lean export
  (19 + 7n transcript limbs); `--fixed-ixvm-vk` previously failed at startup.

Measured on the old final hop (2 shards at 2^23): same 504,529 B proof, 60 s instead of 82 s,
32 GiB peak instead of 208 GiB.

## Layout capacity

Per-chip instance counts depend on the proof being verified. Most chips vary by 1–4 % between
Init and Mathlib, but `UInt64::eq`, `StarkVerifier::assert_same_limbs` and
`StarkVerifier::assert_same_claims` scale with the number of aggregated claims (82 vs 3,404
instances of `UInt64::eq`). The v3 layouts take the per-chip maximum over both inputs with 6 %
(hop 2) and 10 % (final) headroom and give those three chips 8x room (`hopmin/merge_caps.py`).
A corpus with many more claims than Mathlib's 64 shards needs the layouts re-sized; the failure
is a clean capacity error, not a bad proof.

## Mathlib end to end

Aggregate root, `ix prove --aggregate --max-ram 225 --exec-jobs 8 --fresh` over the 64-shard partition:

| Build | Root | GPU proving (64 claims + 66 aggregate proofs) |
|---|---|---|
| Earlier binary, default 3 executors | 3,284 s | 2,129 s |
| Earlier binary, 8 executors | 2,590 s | 1,154 + 970 s |
| Current tree (new prover), 8 executors | 2,660 s | 1,170 + 1,002 s |

- Single measured run on the committed tree (fresh aggregate, root export, three hops):
  3,014 s (50.2 min). Root 2,636 s in-process (2,746 s wall including start-up and exit),
  export 2 s, chain 265 s (31 + 156 + 77). Peak host RAM 220 GiB (root), 170 GiB (chain).
  The root hash is identical to the earlier runs. That run used layouts sized before the ROM
  capacities were merged over both inputs (final proof 482,837 B); the chain figures in the
  table above are from the current layouts. The previous
  figure was 3,711 s for the root plus a single-hop shrink.
- The root is GPU-bound. Outside proving there is ~100 s of start-up, ~150 s in the serial join
  chain at the top of the tree and ~146 s in the root step.
- 30 minutes needs less GPU work in the root: each join costs about as much as a leaf claim
  (11B cells to verify two children of 8–10 trace-shard proofs each).
- Larger trace shards do not help on this 97 GiB card: `AIUR_TRACE_SHARD_MAX_CELLS=2000000000`
  gives fewer shard proofs per claim (8 instead of 10) but 6–16 % slower claims with VRAM at its
  limit; 3e9 is clamped to 2.25e9 and is slower still.
- `--fixed-ixvm-vk` now starts, but the linked native aggregation executor does not match that
  artifact, so joins would execute in the interpreter; not measured.

Stage 2 on the leaf path: with `System::new` the preprocessed commitment keeps no trace, so the
device lookup path was bypassed and stage 2 ran on the host, nearly serial (claims took 117–166 s
instead of 18 s; base `4b10bfd` behaves the same, so the earlier binary was built from a
different tree). The prover now hands the circuit's own fixed table to the lookup kernel
(`CudaMmcsData::resident_with_trace_or`); claims are back to 11–19 s with identical proof bytes.

## Operational notes

- `lake build ix` does not notice changes in the CertiFRI path dependency; use
  `hopmin/rebuild-ix.sh`, which removes the cached Rust archives first. Build with `IX_CUDA=1`
  (`run-w4-build.sh`); without it the binary is CPU-only.
- `/opt/dlami/nvme/ix-stark-prover-keys` holds about 690 GiB of shrinker key cache.
