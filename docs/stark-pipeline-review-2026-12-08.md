# STARK proving pipeline review — 2026-12-08

Scope: the IxCC → Aiur → multi-stark → tiling2 recursive ladder → final verifier
pipeline on `ix` branch `perf/wave2-init` (HEAD `33afbfc6b`) and `CertiFRI`
branch `perf/mathlib-gpu` (HEAD `74dcc4f`), plus the uncommitted refactor of
`Aiur/Aiur/Library/Blake3Narrow.lean`.

Method: read-only. Nothing was built, tested or benchmarked. Four independent
reviewers each covered one area; items marked **(confirmed)** were re-checked
against the source a second time. Items marked *(reported)* rest on one
reviewer's reading. Performance numbers are the ones from the Hop 2 Mathlib
run; none were re-measured here.

## Verdict

- The Blake3Narrow refactor computes the same hash and no circuit-level
  soundness problem was found.
- It is **not covered by the formal refinement proofs** as they stand: they
  will fail to elaborate, and one theorem becomes false as stated.
- **No tiling2 ladder is pinned**, so `ix verify --aggregate --dev-keys`
  passing shows the ladder completes, not that it is sound.
- One real bug in committed code: `--prover-cache-dir none` does not turn the
  cache off.
- The CertiFRI zero-spill commit and the tiling2 pinning/padding commit have
  no soundness, ZK, completeness or memory-safety findings.

Recommendation: do not commit the refactor as-is. See "Next steps".

## 1. Blake3Narrow refactor

The change (uncommitted, `git diff Aiur/Aiur/Library/Blake3Narrow.lean`):

- `take_block`: the 64-deep nested match is replaced by `take_u32` →
  `take4_u32` → `take_block`, with new enums `U32Read` and `U32x4Read`.
- `compress`: seven inline rounds are replaced by a self-recursive
  `compress_rounds(state: [U32; 32], rem: Field) -> [U32; 16]`, called as
  `compress_rounds(s0, 6)`.

### 1.1 Functional equivalence (confirmed)

- `compress_rounds(s0, 6)` calls `compress_inner_j` seven times (`rem` = 6…0)
  with `permute_state` between rounds and none after the last, then returns
  words 0..15. The old code computed `s7 = compress_inner_j(s6)` and used only
  `s7[0..15]`. `Blake3.lean:515-521` matches.
- `take_block` returns `Short` if any of the 16 word reads is short, i.e.
  exactly when fewer than 64 bytes remain. `Full` returns the same
  little-endian word order and the tail after byte 63.
- `hash_blocks` still uses the original `input` on `Short`
  (`Blake3Narrow.lean:162-164`).

### 1.2 Circuit soundness *(reported)*

- **`match rem { 0 => …, _ => … }` is constraint-enforced.** The `0` arm uses
  `equalIndicator` (`Aiur/Aiur/Circuit/Compile.lean:76-82`): `eq` boolean,
  `rem*eq = 0`, `rem*inv = 1-eq`. The wildcard selector is
  `remaining*(1-test)` (`:329`, `:334`) and selectors sum to `enable` (`:306`).
- **Return binding.** The output is bound to the arm body by `constrainValue`
  (`:331`), and the receive payload includes the output words
  (`Aiur/Aiur/Tiling/PeriodicMixed.lean:298-301`).
- **Bogus rows.** A row with `rem` outside 0..6 is still a faithful
  evaluation and no lookup demands it: `compress` sends the constant 6 and the
  self-call sends `rem - 1`. A wrong `(state, rem) → out` row would need a
  callee row at depth `d-1`; cycles are excluded by the depth word together
  with the `characteristic` hypothesis (`PeriodicMixed.lean:912`).

### 1.3 Tiling2 (`mixed_heap_sound`) coverage *(reported)*

- The theorem requires of a wide unit only `wideIn`, `wideOk` (`checkMixed`)
  and `rowsW` (`PeriodicMixed.lean:902-903`, `925-926`). Nothing requires a
  wide unit to be a leaf or non-recursive. Recursion is handled by the depth
  words of `Depth.system cfg` (`Depth/Basic.lean:6-31`).
- So a self-recursive wide `compress_rounds` and a wide-to-wide call
  (`compress_rounds` → `g_function`) are both covered as stated.
- Witness generation handles self-calls: the unit's key map is built
  (`tiling2_backend.rs:3063`) before its key cells are filled (`:3263`).

Carrier situation (`chooseCarriers`, `TilingExport2.lean:535-567`):

| Layout | Channel | Carrier |
|---|---|---|
| `compress` narrow, `compress_rounds` wide | `compress_rounds` | Not needed; narrow `compress` sends on it. |
| same | `g_function` | Needed. Narrow `compress` no longer sends on it; `compress_channel_carrier` is the only non-wide sender and gets selected. |
| same | `add*_xor_rotr*` | `g_channel_carrier`, unchanged. |
| `compress` and `compress_rounds` both wide | `compress_rounds` | None exists. Export throws "no chip can carry channel" at `TilingExport2.lean:562` (confirmed site). Fails closed. |
| `compress_rounds` narrow | — | None needed. |

### 1.4 Formal proofs break

1. **New enums stop `StarkShrinkNarrowCore` elaborating (confirmed).**
   `emitNarrowWith` throws "NarrowRec metadata differs" unless
   `program.enums == MultiStarkSource.Recursion.enums`
   (`IxCCAiur/Compression/Refine/Outer/StarkShrinkNarrowCore.lean:85-90`).
   `Recursion` is built from `Blake3.lean` and has neither `U32Read` nor
   `U32x4Read`. `enum_eq_rec := rfl` (Core.lean:208),
   `prepare_narrow_to_rec_sameParams` (ObsPcsHelpers.lean:2048) and the
   `NarrowFixedHop` metadata check (FixedHopRefines.lean:2286) depend on it.
2. **Shared-facts check fails (confirmed).** Every function outside
   `narrowExcluded` must exist in `Recursion` with an identical body
   (`StarkShrinkNarrowObsPcsHelpers.lean:1516-1525`). `take_u32`, `take4_u32`,
   `compress_rounds` are "not in Recursion"; `take_block` and `compress`
   "differ". `narrowExcluded` (Core.lean:71-81) lists none of them.
3. **Excluding `compress` cascades *(reported)*.** `narrow_exprOk_all`
   (ObsPcsHelpers.lean:1689-1731) requires non-excluded bodies to call only
   non-excluded functions. `compress_init` is inline, so its callers follow:
   `next_layer`, `compress_layer`, `hash_blocks`, and `StarkHash::b3_dk_*` /
   `b3_rows_chunks` (StarkHash.lean:91,126,155,165,185,215), then probably the
   Mmcs/Transcript/Pcs callers up to the entry point. Places that assume
   `take_block` or `compress_init` are shared: ObsPcsHelpers.lean:2388-2526,
   2488, 2585; Refines.lean:58-84; FixedHopRefines.lean:2251.
4. **`narrow_blake3_hash_to_aggr` becomes false as stated.** It claims the same
   heap and the same call trace `cs` in `NarrowRec.W` and `Aggregate.W`
   (`StarkShrinkNarrowObsPcsHelpers.lean:2591`, statement confirmed). Traces
   include nested calls *(reported, via `transfer_tail_call`, :2104)*, and the
   new code adds one `compress_rounds` chain per `compress` and 4 `take4_u32`
   + 16 `take_u32` per `take_block`. Result and heap should still agree.

New lemmas needed:

- a transfer relating the narrow trace to the Aggregate trace with these calls
  erased, or one stated only on result and heap;
- `take_u32` / `take4_u32` obs lemmas: Ok iff at least 4 / 16 bytes, returning
  the tail;
- a `compress_rounds` invariant: `compress_rounds(s, k)` equals the first 16
  words of `k+1` rounds with `permute_state` between them, by induction on
  `k ≤ 6`;
- probably a lemma that the extra Blake3 calls carry no samples, for the users
  of `cs` in Refines.lean (`SampleBound fuel cs`, :3827-3988).

Unaffected: `Aggr/Closure.lean` and `Aggr/Inner.lean` (they list `Blake3.lean`
names), `FunctionGroups.lean` and `StarkShrink.lean` (wide program only), and
the `compiled-trace-v1` lines in `tools/formal-aiur.keys`.

Narrowest checks, not run:

1. `lake -d IxCCAiur build IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCore`
2. `… .StarkShrinkNarrowObsPcsHelpers`
3. `… .StarkShrinkNarrowRefines`, then `… .StarkShrinkNarrowFixedHopRefines`
4. Aiur-only typecheck: `lake -d MultiStark build MultiStark.StarkShrinkNarrowCheck`

### 1.5 Test gap *(reported)*

`crates/aiur/examples/library_check.rs:142-181` checks lengths 0, 1, 63, 64,
65, 128, 1023, 1024, 1025, 2048, 2049 against the `blake3` crate, but only for
`Blake3.lean` (`Aiur/Examples/LibraryChecks.lean:17-24`, `AiurTests/Blake3.lean`).
The only Narrow coverage is the `#[ignore]` env-gated gate at
`aiur_shrinker.rs:7154`. Cheapest fix: a Narrow variant of
`AiurBlake3Tests.benchmark` / `LibraryChecks` on
`Library.Blake3Narrow.Goldilocks.program`, run through `library_check`.

### 1.6 Stale comments

- `Blake3Narrow.lean:8-14`, `StarkShrinkNarrow.lean:24-27`: describe the copy
  as differing only in `g_function`.
- `Blake3Narrow.lean:361-365`: the carrier is now needed whenever
  `compress_rounds` is wide; its `from_field` / `xor` calls are redundant
  there.
- `tiling2_backend.rs:2571-2574`: "`compress` calling `g_function`".
- `StarkShrinkNarrowCore.lean:14-16`, `:71` ("18 modified/new").
- `docs/aiur-stark-shrinker-migration.md:209-212`.

## 2. Keys and what `--dev-keys` proves

- **No tiling2 ladder is pinned.** `tools/ep1-tiling2/manifest.json` has
  `"hops": 0` and empty `entries` (confirmed); `FormalTiling2Keys.lean` only
  embeds it. `tools/formal-aiur.keys` has no `lean-tiling2-v1` lines
  *(reported)*.
- Without `--dev-keys`, `AiurKeys::admit_header` → `pinned_digest_for` errors
  when there is no line (`aiur_shrinker.rs:542-560`, `602-631`); the bundled
  path fails too (`FormalAggregate.lean:1081`) *(reported)*.
- With `--dev-keys`, the outer VK and `--outer-meta` (the hop pins, i.e. every
  intermediate VK digest) come from the prover's output and their digest
  checks are skipped (`FormalAggregate.lean:875-893`,
  `ffi/src/shrinker.rs:997`). Only the root `expectedInnerVk` / claim is
  pinned (`FormalAggregate.lean:1046-1047`). A prover could supply a trivial
  outer circuit with hop pins chaining to the pinned aggregation key digest
  *(reported)*.
- This contradicts the "pinned 1..=8-hop" wording in
  `docs/key-provenance.md:94-108` and `docs/claims.md:47`.
- Every hop VK changes with the Blake3Narrow change, and `hops` is in the
  shrinker preimage (`aiur_shrinker.rs:1273-1305`), so going 8 → 5 hops
  changes it again. Regenerate pins bottom-up once, for the final
  configuration.

## 3. Parameters, binding, Fiat-Shamir *(reported)*

- **Per hop.** Hops before the last intermediate use `Parameters::DEFAULT`:
  lb=2, binary (`mla=1`, `lfp=0`), 128 queries, commit PoW 0, query PoW 20
  (`crates/aiur/src/trace/stark.rs:150`, `tiling2_size.rs:489,502`). The outer
  hop must be in `AIUR_PROFILES`: lb=4, mla=3, lfp=8, (q, qpow) ∈ {(58,28),
  (62,24), (55,30)} (`aiur_shrinker.rs:142`). All hops are Fp³, transparent.
- **Security.** (2,128,0,20) gives 142.24 bits Johnson, 106.8 unique-decoding,
  276 conjectured (`docs/stark-parameters.md:51-64, 481`). Every inner VK is
  checked in-circuit against ≥220 conjectured, ≥80 UD, ≥128 Johnson and the
  preset list (`StarkVerifierOuterHop.lean:1289-1339`). No hop runs below the
  floor; no CLI or env value reaches the verifier without one. End-to-end
  claim is 123 bits under `ChildKnowledgeAfter` (`docs/security.md:27`).
- **Preset mismatch.** The in-circuit check also admits lb=4 with
  `mla∈{1,2}`, `lfp∈{0,8}` (`StarkVerifierOuterHop.lean:1326-1337`), which the
  Rust profile set does not. Not determined whether CertiFRI's multi-arity
  theorems cover `mla∈{1,2}` at q=55/62.
- **Binding.** Each hop hashes the inner system bytes and asserts the result
  equals its `system_digest` public input (`Recursion.lean:20`,
  `CompressWrap.lean:27-35`); `read_system` re-derives the canonical circuit
  digest (`SystemDeserialize.lean:363-372`). The final verifier rebuilds the
  chain from the pinned aggregation key through the hop pins
  (`aiur_shrinker.rs:959`, `:4424`). Substitution is blocked only once the hop
  pins and outer VK are pinned (section 2).
- **Fiat-Shamir.** Native seed (`types.rs:3438-3469`, `system.rs:572-610`)
  matches in-circuit `seed_head` / `shape_body`
  (`SystemDeserialize.lean:388-396`). Preprocessed cap, headers, claims and
  messages are absorbed before challenges (`Transcript.lean:68-120`,
  `batch.rs:607-627`). LogUp challenge is in Fp³; rows × lookups is capped
  near 2^60 in-circuit (`StarkVerifierOuterHop.lean:699-826`).

## 4. Committed Rust changes (`33afbfc6b`, `9d9ed4beb`)

1. **Bug (confirmed): `--prover-cache-dir none` does not disable the cache.**
   The flag sets `None` (`tiling2_size.rs:269-275`), then `:332-333` replaces
   any `None` with `default_prover_cache_dir()`. With `IX_SHRINK_PROVER_CACHE`
   set, or on a machine where that default resolves, the cache stays on. Fix:
   a separate "explicitly off" state (`Option<Option<PathBuf>>` or a flag).
   Nit: the env value is not lowercased (`:139`), unlike the CLI value.
2. **Likely doubled 1× host RAM *(reported, not measured)*.**
   `tiling2_backend.rs:4096` does
   `Arc::try_unwrap(arc).unwrap_or_else(|a| (*a).clone())`. On the CUDA
   non-spill path the GPU LDE handle still holds the Arc
   (CertiFRI `cuda/mod.rs:1304-1350`), so this deep-clones every time. Fix:
   pass `TraceSource::Generated(Arc::new(ArcMatrixGenerator(arc)))`.
3. **Redundant work.** Pins go in with `from_commitment=false` (`:4105`), so
   the opening evaluates z0 again on the LDE (CertiFRI `prover.rs:1425-1445`).
4. **Trade-off.** Unaligned wide-chip heights add lower-arity FRI rounds:
   larger proof, costlier next hop.

Checked and found fine *(reported)*:

- **Pins** are absorbed into the transcript and opened against the stage-1 and
  preprocessed commitments (CertiFRI `verifier.rs:448-451`, `504-507`). A
  wrong pin is a `PinnedValuesMismatch` in the prover; completeness at worst.
- **Pointer dedup** keys borrow Arcs owned by `system.circuits` for the life
  of the map; no freed-pointer reuse.
- **512-column padding skip** flows through `target_heights` into the VK, and
  the verifier-side rebuild applies the same threshold
  (`aiur_shrinker.rs:3843`, `4022`). `PcsMultiArity.lean:835-893` accepts
  per-round arity 1..`max_log_arity`.
- **Early buffer drops**: nothing reads `layout_bytes`, `fixed_bytes` or
  `tables_bytes` afterwards.

## 5. CertiFRI `74dcc4f`, `49bb209`, `e2ea3ad` *(reported)*

No soundness, ZK, completeness or memory-safety bug. None of the three changes
alters proof bytes or the transcript.

- **Zero-copy bit reversal** (`cuda/pcs.rs:432-435`,
  `cuda/hiding_pcs.rs:729-732`): `coset_lde_batch` returns
  `BitReversedMatrixView<RowMajorMatrix>` and `.bit_reverse_rows()` on it
  returns the inner matrix; the removed `.to_row_major_matrix()` was an
  identity clone. The in-place canonicalisation writes to a freshly owned
  LDE, so no Arc-shared matrix is mutated. Hiding randomness is applied
  before this point; content dedup is only called on the non-hiding path.
- **`copy_from_host_slice`** (`cuda/mod.rs:1226-1266`): length checked in
  cells with `checked_mul` / `checked_add`; the C side
  (`kernels.cu:7839`) does `cudaMemcpyAsync` then `cudaStreamSynchronize`, so
  a pageable source is safe to drop on return. Nits: `self.output.add(..)` on
  a device pointer (`wrapping_add` avoids the UB question); large pageable
  copies skip the `staged_upload` pinned path.
- **CPU LDE fallback** in `construct_bounded` (`cuda/witness.rs:1026-1052`):
  same shift, `added_bits` and output order as `host_coset_lde_jobs`; results
  stored host-only, which the commit path supports; non-hiding only.
  - Perf: it fires only after the eviction loop (`:1016-1025`) has spilled
    every earlier resident LDE. Compare `needed` against free + evictable
    first and go straight to the fallback.
  - Robustness: host RAM is not budgeted, and the `matrix.clone()` at `:1035`
    is made even when the auxiliary GPU path succeeds.
  - Contract: for a `Generated` source the fallback calls `materialize()`;
    the trait docs should say `write_rows` must work.
- **Arc dedup**: preprocessed sharing is by full value equality; the LDE key
  is `(height, width, shift, blake3 of canonical words + dims)`. Under memory
  pressure, evicting a shared LDE rebuilds a host copy per slot, and
  `pcs.rs:973` `hm.clone()` deep-copies host-tier duplicates.
- **Prover cache** (`cache.rs:384`, `769`, `789-850`): `vk_digest` is
  recomputed from fresh circuits, but the preprocessed commitment root comes
  from cache metadata with an unkeyed check, and `.lde` is sample-hashed
  above 64 MiB. With pins, a tampered cache gives a failing proof; under
  `--dev-keys` it could give an accepted proof over forged fixed tables.

Tests (all `#[ignore]`, need a GPU, not run):

- `cuda::tests::witness::generated_sources_commit_like_host_matrices`
- `cuda::pcs::tests::concurrent_host_lde_jobs_match_serial_transforms`
- `cuda::tests::witness::gpu_dedup_identical_matrices_match_cpu`
- `cuda::tests::spill_streaming::cuda_spilled_pcs_open_matches_cpu_spilled_v6_and_verifies_v6zk`

No test makes the new `construct_bounded` fallback fire or exercises
`copy_from_host_slice`. Narrowest command:

```
cd ~/repos/CertiFRI/multi-stark && cargo test --features cuda --lib \
  cuda::tests::witness::generated_sources_commit_like_host_matrices -- --ignored --exact
```

## 6. Performance

Measured at Hop 2 (Mathlib, binary lb=2, zero spill), from the benchmark run:

| Metric | Old | Refactored |
|---|---|---|
| Proof size | 6,359,080 B | 4,192,900 B |
| VK size | 92,884 B | 38,902 B |
| Total wide width | ~3,100 cols (27 wide) | 1,031 cols (13 wide) |
| Peak RSS | 181.5 GiB | 177.0 GiB |
| Prove time | 148.9 s | 151.4 s |

The win is proof size, not prove time. If section 4 item 1 applied to these
runs, the "cache off" label on them is wrong.

Opportunities that keep security, none measured:

1. **Shrink the `compress_rounds` return.** Each call message is roughly 128
   state + `rem` + depth + 64 output words, which is why the narrow layout
   costs more rows than unrolled. Do the final XOR in the `rem = 0` arm and
   return `[U32; 8]`, or a `&[U32; 8]`. Passing message words by pointer
   gains nothing: they are permuted every round.
2. **`StarkHash::b3_rows_chunks`**: an 8-element `rows_pop8` fast path,
   keeping the per-element `gl_lt_p` check.
3. **Small hops after hop 1 at lb=4 / mla=3 (58 queries)** instead of binary
   128 queries, so the next hop verifies fewer, shorter Merkle paths. Both are
   admitted presets.
4. **`FixedHopKey` for every tiling2 hop after hop 1**, dropping in-circuit VK
   hashing while still asserting the digest against the pin.
5. Check whether `CompressWrap::verify_root` re-hashes system and claim bytes
   the recursion entry already hashes.

## 7. Next steps

1. Fix `--prover-cache-dir none` and re-run the Hop 2 comparison with the
   cache really off.
2. Rewrite `take_u32` / `take4_u32` without new enums if possible; that
   removes the first proof failure (1.4 item 1).
3. Decide whether ~2 MiB per hop justifies restating the trace-equality
   theorem and extending `narrowExcluded`. If yes, add the lemmas in 1.4.
4. Add the Blake3Narrow differential test (1.5) before any further circuit
   restructuring.
5. Once the hop count and circuit are final, pin the tiling2 ladder and verify
   without `--dev-keys`; fix the wording in `key-provenance.md` / `claims.md`
   until then.

## Not determined

- Whether CertiFRI's theorems cover `mla∈{1,2}` and the binary-lb2 tiling2
  intermediate shape at this ladder's heights.
- Whether the Lean `outerKeyChecksPinnedVk` floors the outer VK under
  `--dev-keys`.
- The actual hop count and parameters of the benchmark run; no driver script
  or ladder entries were found in `docs/ixcc-bench-results.md`.
