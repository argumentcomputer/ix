# C3-multistark-rust: multi-stark (CertiFRI 784c2b8) as a standalone protocol

Reviewer: C3-multistark-rust. Tree: `/home/sam/repos/CertiFRI.audit-05/multi-stark`, plus Plonky3 `3152b14a89067c83775a8076cc262ffc48a1fd7c` from `~/.cargo/git/checkouts/plonky3-7d8a3b21a665a86f/3152b14`. That checkout's HEAD is clean and is pure upstream. The `plonky3/` submodule is pinned to the same rev but is not initialized. Ix consumers checked: `/home/sam/repos/ix.audit-694/crates/{aiur,stark-key,stark-verifier-native}`.

Method: I read the source and nothing else. No builds or test runs.

## Findings

### C3-multistark-rust-1: `System::new` loads the preprocessed (fixed-table) commitment from an env-selected disk cache, and nothing ties that commitment to the fixed tables

- **Severity:** Medium
- **Confidence:**
  - the mechanism is confirmed in multi-stark;
  - that it reaches an Ix *verifier* is plausible but unproven.
- **Locations:**
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/system.rs:518-537` (`System::new`), `:549-560` (`new_without_preprocessed`) and `:579` (`new_with_optional_env_cache`)
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/cache.rs:101,237-240` (env var `MULTI_STARK_PREPROC_CACHE_DIR`)
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/cache.rs:126,768,1200` (meta "MAC" = unkeyed `blake3::derive_key(META_MAC_DOMAIN, payload)`)
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/cache.rs:937-947` (commit taken from `prep_meta.commit_roots`)
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/cache.rs:515-600` (`get_or_build`, caller-keyed)
- **What is wrong:**
  - Whenever `MULTI_STARK_PREPROC_CACHE_DIR` is set, `System::new` and `System::new_without_preprocessed` silently consult the disk cache.
  - On a content-keyed hit:
    - the circuits are recompiled and their `vk_digest` is compared, which is good;
    - but `system.preprocessed_commit` is taken from `prep_meta.commit_roots`.
  - That value is checked only for self-consistency:
    - the roots must equal the cap of the `.merkle` digest file;
    - the `.merkle` file must match a hash stored in meta;
    - meta must match an unkeyed BLAKE3 "MAC";
    - `.lde`/`.orig` are hashed against meta, but only by sampling in Auto mode.
  - No step recomputes the commitment from the preprocessed matrices, although those matrices are hashed into the cache key.
  - The caller-keyed `get_or_build` path goes further and trusts the circuits loaded from disk. It recomputes vk from those same loaded circuits.
- **Scenario:**
  1. A party who can write the cache directory precomputes the deterministic key for a known system. Examples: a shared NVMe or CI cache, or another local user.
  2. It writes a self-consistent entry (meta, merkle and lde) whose roots commit to different fixed tables, for example a different XOR/byte table or ROM.
  3. Any process that builds its verifying `System` through `System::new` while the env var is set now checks proofs against attacker-chosen fixed tables.
  4. The verifier transcript binds `preprocessed_commit`, so the prover and verifier agree on the substituted table, and false statements verify.
- **What I checked to refute it:**
  - The external-VK path in Ix, `stark-key`, decodes the commitment from VK bytes and constructs `System { .. }` directly. It also recomputes `vk_digest` and the degrees (`/home/sam/repos/ix.audit-694/crates/stark-key/src/lib.rs:1003-1050,1316-1322,1419`). So the standalone verifier is not exposed.
  - `Scripts/CheckVerifierLinkage.lean` asserts that the standalone binary has no `ProverKeyCache` symbols.
  - However, aiur `Backend`s build their systems with `System::new` (`crates/aiur/src/trace/stark/v7.rs:804,1238`, `zk.rs:179`, `wide.rs:1277,1309`, and `build_system_with_fri` in `stark.rs`) and verify with the same system (`v7.rs:1047,1110`, `stark.rs:2236,2350`, `stark-verifier-native/src/main.rs:240`).
  - I did not establish whether any production verify entry point runs with the env var set.
- **Fix direction:**
  - Never consult the env cache when constructing a system that will verify. For example, make the cache opt-in only on the prover-key path.
  - Alternatively, recompute the preprocessed commitment from the matrices on load. At minimum, verify the `.merkle` leaves against the full `.lde`.
  - Use a keyed MAC or local-only permissions, and document that the cache directory is a trust root.

### C3-multistark-rust-2: The verifier trusts `Circuit.max_constraint_degree` and `System.vk_digest` without recomputing them

- **Severity:** Low (boundary)
- **Confidence:** confirmed (code); impact plausible
- **Locations:**
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/system.rs:374-455` (`check_well_formed`: only bounds `max_constraint_degree <= u32::MAX>>2` at `:448`)
  - `:779-830` (`observe_shape` binds the struct's `vk_digest` field)
  - `:1070-1182` (`feed_vk_digest_bytes` excludes `graph.degrees`)
- **What is wrong:**
  - `check_well_formed` checks topology, index ranges and metadata, but it does not recompute the constraint degree from the graph.
  - `verify_*` does not recompute `vk_digest` from the circuits. A `System` assembled by hand from untrusted bytes can therefore carry an understated degree:
    - The quotient is then sized too small, which is a completeness failure.
    - The Schwartz–Zippel / DEEP error scales with the *real* degree, so the security budget would be computed against the wrong number.
  - A transcript `vk_digest` that does not match the circuits weakens Fiat–Shamir binding of the key.
- **What I checked to refute it:**
  - Inside the crate, `System::new`/`compile_circuit_spec` compute both values honestly.
  - Ix's external-VK decoder recomputes degrees and `vk_digest` and rejects mismatches (`/home/sam/repos/ix.audit-694/crates/stark-key/src/lib.rs:1003-1050,1316-1322`).
  - The exposure is therefore limited to third-party integrators who deserialize a `System` themselves.
- **Fix direction:** have `check_well_formed` (which the verifier already calls) recompute the degree and require `vk_digest == compute_vk_digest(circuits)`. Both are cheap.

### C3-multistark-rust-3: The hiding Merkle multiproof verifier is custom and has no negative tests for its pruned-proof consistency checks (Q9)

- **Severity:** Low (test gap; I found no bug)
- **Confidence:** confirmed
- **Locations:**
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/p3_adapter/zk.rs:506-590,591-810`
  - the BLAKE2b twin in `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/p3_adapter/v7_zk.rs`
  - test modules at `zk.rs:812+` and `v7_zk.rs:1519+`
- **What is wrong:**
  - For hiding configs (V6Zk, V7Zk), these functions replace upstream p3's pruned `verify_multi_batch`.
  - They re-implement the checks that defend against the pruned-multiproof forgery class: `InconsistentDuplicateOpenings`, `InconsistentGroupOpening`, `SiblingCountMismatch`, salt-group counts, `IndexOutOfBounds` and `WrongWidth`.
  - My reading of `zk.rs:591-810` found them correct:
    - leaves are deduplicated, and duplicates are compared in full;
    - group injections check every query that merges into a node;
    - the sibling count is exact;
    - the cap index is bounded;
    - sub-cap heights are pre-rejected via `verify_merkle_cap_len`.
  - However, nothing in `tests/` or the two in-file test modules exercises any of these error paths. Repo-wide grep for the variant names finds no test reference.
  - The tensor-FRI verifier also has no targeted tests for `OpeningPointMatchesQueryPoint`, `InvalidLogArity`, `FinalPolyLengthMismatch`, `UnconsumedReducedOpenings` or `CommitPhaseQueryCountMismatch` (`fri_batching.rs` tests at `:934+` cover only weights and the htensor cap). Generic tamper tests cover the final-poly value and sibling bytes only.
- **Fix direction:** add mutation tests for each `PrunedProofError` variant on the hiding MMCS, and for each tensor-FRI shape error.

### C3-multistark-rust-4: README and verifier module docs say the crate is "Not zero-knowledge" and quote obsolete security parameters

- **Severity:** Info (DOC-MISMATCH)
- **Confidence:** confirmed
- **Locations:**
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/README.md:44-52`
  - `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/verifier.rs:133-140,161-165`
- **What is wrong:**
  - Both say the protocol is "not zero-knowledge" and give `log_blowup=1, num_queries=100 → ~100 bits conjectured` as the example.
  - The crate ships hiding configs (`GoldilocksV6ZkConfig`, `v7_zk`) with salted leaves and randomizer columns, and Ix uses them.
  - The shipped presets (for example V7 inner `lb=3, q=174, qpow=28`) are stated as 128-bit targets.
  - The soundness discussion in `verifier.rs:62-71` (conjectured vs Johnson) is accurate. The ZK and parameter claims are stale.
- **Fix direction:** scope the "not ZK" warning to V5/V6, and refer to the per-preset security statements.

### C3-multistark-rust-5: V5 config omits the constraint system from the Fiat–Shamir transcript

- **Severity:** Info
- **Confidence:** confirmed
- **Locations:** `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/types.rs:3001-3185`, `system.rs:779-830` (V5 skips `vk_digest`)
- **What is wrong:**
  - The V5 seed is `multi-stark/v0` plus parameters, and `vk_digest` is not observed. For a fixed key this is fine.
  - If the circuits are chosen adaptively, V5 has the classic weak-Fiat–Shamir gap.
- **What I checked:** Ix uses V6, V6Zk, V7 and V7Zk, never V5. V6 and later bind `vk_digest` plus per-circuit shape.
- **Fix direction:** mark V5 as legacy and fixed-key only.

## Boundary assumptions

multi-stark leaves these to its caller. Ix must, and as far as I saw does, enforce each one:

1. **LogUp characteristic and row bound.**
   - Single proofs and unpinned batches have no row or multiplicity bound.
   - `batch_row_budget` defaults to `None` and is applied only when pinning is on (`batch.rs:811-812`).
   - Ix enforces `MAX_BATCH_ROWS = 2^39` and a lookup budget below p in `check_system_shape_with_weights` (`ix.audit-694/crates/aiur/src/trace/stark.rs:425-560`) and in v7 `validate_v7_preamble_with_admission`.
2. **Fingerprint prefix-freeness.**
   - `β + Σ argᵢγⁱ` collides under trailing zeros (documented at `lookup.rs:56-58` and `verifier.rs:103-105`).
   - Channel and arity tags must fix the arity.
   - The BLAKE3 AIR does this: every channel starts with `(ns, 4, k, …)` and has a fixed arity per k.
3. **Batch message policy.**
   - With pinning on, `verify_batch` accepts any message multiset that balances the sum.
   - Callers must use `verify_batch_statement` with their expected messages. Ix v7 does this (`v7.rs:1110`).
4. **Pinning versus unpinned multi-shard.**
   - Unpinned multi-shard batches are accepted. V6Zk has no pinning at all.
   - The L^K list-decoding caveat is documented in `batch.rs`. Ix policy (`stark-key/src/security.rs`) decides which modes are admissible.
5. **Trusted verifying key.**
   - The verifier trusts `System`: circuits, `preprocessed_commit` and the derived metadata (see finding -2).
   - Ix `stark-key` recomputes `vk_digest` and degrees, and the commitment comes from the VK. See finding -1 for the one path where it comes from disk instead.
6. **FRI arity schedule.**
   - The per-round `log_arity ∈ [1, max_log_arity]` is chosen by the prover, as upstream does.
   - Soundness accounting must use `max_log_arity`. CertiFRI's bounds are stated that way.
7. **Hiding.** The randomness for salts and randomizers comes from `getrandom` per commitment, so ZK depends on the OS CSPRNG. The preprocessed salt seed is deterministic and public by design, because fixed tables are public.

## Verified sound

**Transcript completeness and order (single).** Each step below happens before anything that depends on it is sampled:
1. seed;
2. shape plus `vk_digest`;
3. bitmap;
4. preprocessed commitment;
5. stage-1 commitment;
6. `log_degrees`;
7. length-prefixed claims;
8. β, then γ, each observed back;
9. stage-2 commitment;
10. accumulators;
11. α;
12. quotient commitment;
13. ζ;
14. all opened values, observed in the PCS before the FRI batching challenges;
15. per-round commitments and arity;
16. final poly;
17. PoW;
18. queries.

**Transcript order (batch).** Everything sampled after a step depends on it:
1. preamble headers, all length-prefixed, observed before z0;
2. every shard's pins, absorbed before β and γ;
3. a per-shard fork keyed by the shard index;
4. header == proof binding (`verify_shard_with`);
5. Σ residuals plus the messages accumulator = 0.

**Domain separation:**
- distinct derive_key contexts for Single and Batch, and for v6 and v6-zk (`domain_blake3.rs`);
- distinct BLAKE2b personal tags for v7 and v7-zk;
- the v7 seed tags `multi-stark/v7` and `multi-stark/v7-zk` are not prefixes of each other once the parameters that follow are taken into account. The challenger absorbs `round_id ‖ state ‖ buf` and squeezes in counter mode under separate domains (`domain_blake2b.rs:380-500`);
- V6 seeds are prefix-free because D ∈ {2,3} is observed first;
- the parameters and the pinning flag are inside the seed.

**Challenger details:**
- `observe(Val)` uses the canonical u64;
- sampling rejects values ≥ p;
- grinding uses the same bytes in prover and verifier;
- PoW at 0 bits requires a zero witness (`pow_witnesses_admissible`).

**Commitment shapes:**
- exact cap root counts are checked before observation (stage 1, stage 2, quotient, preprocessed, FRI rounds);
- the HeightBelowCap equivalent, `verify_merkle_cap_len` → `CapMismatch`, runs on every MMCS verify path: SpillableMmcs, CudaMmcs, hiding (zk and v7_zk), spill_zk, CUDA hiding and blake2b;
- upstream p3 pruned `verify_multi_batch` at 3152b14 has duplicate and group consistency checks, and the wrapper enforces the exact root count.

**Shape checks in `verify_shape`, all done before any indexing:**
- `log_degree` is bounded by `max_log_degree`, `usize::BITS` and the quotient domain;
- quotient degree ≤ blowup;
- the ZK minimum height;
- opening counts and widths;
- the accumulator count;
- `debug_assert`s at `verifier.rs:676,693` are backed by these shape checks.

**OOD point:**
- ζ ≠ 0;
- ζⁿ ≠ 1 for every active height, including inactive preprocessed domains;
- the pinning point z0 ≠ 0 and lies off every trace domain and off the committed coset.

**FRI:**
- `num_queries` and the final-poly length come from the parameters, not from the proof;
- the reduced opening at the blowup height must be zero;
- `OpeningPointMatchesQueryPoint`;
- tensor weights are `col ⊗ open`, with the challenge count capped at ≤ 32.

**Encoding:**
- Goldilocks serde rejects values ≥ p;
- `Proof`/`BatchProof::from_bytes` reject trailing bytes;
- bincode uses fixint.

**LogUp:**
- the cyclic accumulator with a wrap-step Δ injection is gauge-free;
- a zero denominator forces mult = 0, and that case is within the N/|F| term;
- the claims accumulator returns `None` on a zero denominator (tested in `verifier/challenge_tests.rs`).

**BLAKE3 AIR (`src/blake3_air.rs:540-831`), Q7.** I re-derived it against the BLAKE3 G function:
- **Byte rotations:** rotr16 = byte shift 2; rotr12 = nibble recombination `hi[i+1] + 16·lo[i+2]`; rotr8 = byte shift 1; rotr7 = `hi3[i] + 2·lo3[i+1]`.
- **Carries:** 3-input carries ∈ {0,1,2} and 2-input carries ∈ {0,1} are exact for p > 4·2³².
- **Range checks:** every byte used at byte level is range-checked by a table. The a/c words are used only at word level, and on row 0 they come from preprocessed CV/IV or from range-checked obuf.
- **Diagonal rounds:** the slot routing gives exactly the diagonal G inputs (0,5,10,15) and so on.
- **Compression setup:**
  - init binds CV, IV[0..4], counter lo/hi, block_len and flags from the preprocessed columns;
  - the output is s[0..8] ⊕ s[8..16], which is the 32-byte CV/digest;
  - padding bytes are constrained to zero;
  - message words are bound via the m[0] bijection over 16 rows.
- **Lookup interface:**
  - the input and digest byte buses share the channel but use disjoint preprocessed offsets;
  - the parent-CV bus is on a separate channel tag;
  - a mandatory activation claim prevents the circuit from being omitted.
- **Usage:** Ix's aiur does not use this AIR. It is referenced only from `plonkish` and from examples and proof-compression.

**Other robustness checks:**
- The `unsafe` in `eval.rs:134-152` is guarded by `check_well_formed` plus asserts.
- The CUDA verifier delegates to the same CPU verifier.

**Dependencies (`deny.toml`):**
- git sources are restricted to Plonky3 and the argumentcomputer org;
- two advisory ignores (`paste` unmaintained, `bincode` unmaintained), neither of which is a vulnerability;
- the Plonky3 pin is exact.

## Coverage

**Read fully or for all verifier-relevant parts:**
- `verifier.rs`, `config.rs`, `batch.rs` (up to line 1110), `pinning.rs`, `lookup.rs` (key parts), `system.rs` (290-1182);
- `cache.rs` (load paths), `prover.rs` (transcript and serde);
- `types.rs`: the challenger and the V5, V6 and V6Zk configs;
- `p3_adapter/{challenger,domain_blake3,cap,fri_batching,zk}.rs`;
- `domain_blake2b.rs` (challenger and v7 seed), the `v7_zk.rs` seed and salt;
- the spill/CUDA verify wrappers, `blake3_air.rs` (constraints);
- upstream p3 mmcs pruned verify;
- `deny.toml`;
- the test inventory.

**Not reviewed, or only skimmed:**
- the CUDA kernels and the CUDA prover;
- most of `prover.rs` and witness generation, which matter for completeness and ZK leakage only;
- the `plonkish` module and gadgets;
- `blake3_simd.rs` (70 `unsafe`, used for hashing on both prover and verifier paths, not audited);
- the spill mmap `unsafe`;
- the `v7_zk.rs` hiding verifier (assumed to mirror `zk.rs`, not checked line by line);
- `examples/` and `benches/`;
- `Cargo.lock`, beyond the source restrictions;
- whether production Ix verify entry points run with `MULTI_STARK_PREPROC_CACHE_DIR` set, which is what finding -1's reachability depends on.
