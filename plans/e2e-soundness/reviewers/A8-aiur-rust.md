# A8-aiur-rust: Rust Aiur implementation (AIR construction, lookups, memory, keys, verify side)

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b`; multi-stark: `/home/sam/repos/CertiFRI.audit-05/multi-stark` @ `784c2b8`.
Static review only; nothing was built or run.

## Summary of the verify architecture (what matters for triage)

- Default `ix verify` (`Ix/Cli/BatchVerifier.lean:166-207`, `Mode.lean`): the Lean verifier
  decides on `(key bytes, claims, proof)`. The Rust verifier (`rs_formal_system_verify` ->
  `ix_prover::tools::verify` -> `System::verify` -> `Backend::verify_batch`) and the pure-Lean
  production verifier must also accept. A check that exists in *either* Rust or Lean is enforced
  on this path. The Rust verifier alone decides only under `--rust-verifier` (which prints that no
  theorem covers the acceptance) and in `Mode.internal`, the self-check that prove/aggregate run on
  their own output.
- The Rust verifier does **not** decode the pinned key. `System::prepare`
  (`crates/ix-prover/src/system.rs:402-433`) rebuilds the `System` from the `.ixa` plan
  (`Backend::for_batch_verification_with_lookup_group_policy`) and serializes it
  (`verifying_key_bytes`). Lean binds those bytes to `tools/formal-aiur.keys`
  (`FormalKeys.check`/`checkCompiledIxvm`, `Ix/Cli/FormalKeys.lean:614-621`) and binds the entry
  index separately (`checkEntry`; the key does not fix it). The fixed tables are tied in by
  `BatchVerifier.checkFixed` over `system.fixedSource`.
- The key bytes (`crates/stark-key/src/lib.rs`, layout v7) contain the full compiled constraint DAG
  of every circuit: nodes, zero roots, lookups (multiplicity node and argument nodes),
  main/preprocessed widths, preprocessed height, lookup group size, the combined max degree
  (re-derived and checked on decode), cap_height, the 5 FRI parameters, the stage-1 pinning flag
  (must be 1), the circuit count, the preprocessed Merkle cap and the preprocessed indices.
  `vk_digest` covers only the circuits. The parameters are seeded into the transcript, and the
  BLAKE3 pin covers every byte. Not in the key: the entry function index (pinned separately), row
  weights (derived from circuits), row_cap (from the authenticated `.pin.json`), and circuit names.
- The constraints of function chips and groups come from the Lean-exported `.ixa` trace section
  (`crates/aiur/src/artifact.rs:46-62`). Rust only wraps them, adding the activation/multiplicity
  gate, CALL tags, ROM access lookups, the ROM chips (`rom.rs`) and the fixed-table chips
  (`tables.rs`). CI enforces byte parity between Rust-derived keys and the Lean re-implementation
  `Ix.FormalKeyLean` for ixvm-a/verifier/aggregation, and for ixvm-c and aggregation-c with
  `IX_REQUIRE_IXVM_C_PARITY=1` (`.github/workflows/ci.yml:1502-1507`,
  `Scripts/CheckFormalKeys.lean:2441-2500`). So the AIR in the pinned key is what Lean's
  `FormalKeyLean` computes. Whether those constraints are semantically sound is A7's question.

## Findings

### A8-aiur-rust-1: Admission does not reject CALL-channel "sends" whose multiplicity is not provably non-negative, and the static analyser behind the 2^63 send budget has no semantic soundness theorem
- Severity: Low (`DOC-MISMATCH`). This is a boundary issue: nothing exploitable was shown at the pinned keys.
- Confidence: plausible (the code reading is confirmed; whether it matters depends on Lean-side chip facts I did not verify).
- Locations:
  `crates/aiur/src/trace/stark/batch.rs:3534-3611` (`circuit_row_weight_with`),
  `:3310-3378` (`circuit_has_unsegmented_rom_pull_with`),
  `:938-946` (BoolAnalysis docstring: "mathematically guaranteed"),
  `Ix/Cert/MultiStark/AdmissionSpec.lean:21-32` ("mathematically blocking Goldilocks wraparound";
  "zero-`sorry` … algebraic soundness theorems"), `:1823` (`provenNonnegUpperBound?`).
- What happens:
  - A lookup on channel CALL (or a dynamic tag) whose multiplicity BoolAnalysis cannot bound as a
    non-negative value at most 2^24 is counted as a receive lane (`lane_pulls += 1`). That only
    raises the circuit's row weight; it is not rejected.
  - The ROM-channel equivalent marks the key `has_unsegmented_rom`, which only restricts proofs to
    one shard (`validate_preamble_with_admission`, `batch.rs:3784-3789`).
  - If a chip's call or memory `enable` could be negative on some row (for example a padding row
    where branch selectors are constrained only under `activation`), that row acts as a
    *receive*. It would supply a fabricated `(f, args, result)` fact, or a second ROM payload for
    an address, which a genuine caller's push then cancels.
  - The Rust and Lean admission layers do not exclude this for CALL. It is excluded only if the
    Lean-generated chip constraints make every send multiplicity non-negative on every row.
  - Separately, the weighted 2^39 row bound and the derived "2^63 executed send budget" (docs, and
    the `MAX_ROW_SEND_SUM` comments) rest on BoolAnalysis's claimed upper bounds being correct.
    I found no theorem that a value BoolAnalysis bounds by `ub` lies in `[0, ub]` on every row
    satisfying `zeros`. Searched: `AdmissionSpec.lean` (theorems at 2262-3039 are arithmetic
    helpers and spec equalities) and `IxCCAiur/.../StarkVerifier/BoundsNonneg.lean`, whose
    `*_refines` theorems are circuit-to-spec refinements, not semantic soundness. The docstrings
    state this guarantee as a mathematical fact.
- What would refute it:
  - `guardedMemo_soundness_133` (`Ix/Cert/Security/GuardedField.lean:333`) takes a `ProgramLink`
    certificate and concludes integer `checkMemo` with `rom.Valid`. If that certificate
    independently proves send multiplicities are non-negative and bounded on every row, the
    end-to-end theorem does not depend on BoolAnalysis and this reduces to a comment/doc
    overstatement.
  - A7 should confirm that every exported chip's `send.enable` and `memory.enable` is boolean on
    all rows (not only under `activation`).
- Fix direction: reject (instead of up-weighting) any non-receive CALL/ROM lookup whose
  multiplicity is not proven non-negative, at least for pinned production keys. Alternatively,
  prove BoolAnalysis sound, or soften the docstrings.

### A8-aiur-rust-2: The Rust verifier evaluates an in-memory `System` rebuilt from `.ixa`, not the decoded pinned key; key serialization takes commitment/FRI parameters separately from `system.config`
- Severity: Info. It affects only `--rust-verifier` and `Mode.internal`; on the default path Lean decides on the bytes.
- Confidence: confirmed (by reading the code).
- Locations: `crates/ix-prover/src/system.rs:402-433,497-512`; `crates/stark-key/src/lib.rs:553-680`
  (`try_to_bytes_named(system, commitment_parameters, fri_parameters, …)` writes the caller's
  cp/fp, not `system.config`'s); `crates/aiur/src/trace/stark/batch.rs:5431-5470`
  (`verifying_key_bytes_with_fri` intentionally re-encodes the same system under other FRI
  parameters).
- What happens:
  - The statement "Rust verifies against the pinned key" holds only because, in
    `assemble_with_fri_and_pinning` (`crates/aiur/src/trace/stark.rs:1355-1500`), the same cp/fp
    feed both `GoldilocksBlake3V6Config` and the stored fields serialized into the key.
  - Nothing in `try_to_bytes_named` checks that the written parameters equal
    `system.config.{log_blowup,cap_height,fri_parameters}`.
  - A future code path that sets `self.fri_parameters` differently from the config would let a
    key-digest pin pass while the Rust verifier ran under other parameters. The Lean path would
    disagree and reject; under `--rust-verifier` it would not.
- Refutation check: I verified that the current construction is consistent and that pinning flag,
  circuits and preprocessed cap come from `system` itself.
- Fix direction:
  - Assert `cp/fp == system.config` in `try_to_bytes_named` (except in the explicit `_with_fri`
    re-encoder).
  - Or have `System::verify` verify against `stark_key::from_bytes(self.key)`.

### A8-aiur-rust-3: The `rom.rs` comment says closure messages "tile [0, N)", but no verifier requires a zero start or contiguity
- Severity: Info (`DOC-MISMATCH`, comment only).
- Confidence: confirmed (by reading the code).
- Locations: `crates/aiur/src/trace/stark/rom.rs:166-168`;
  `crates/aiur/src/trace/stark/batch.rs:3853-3893` (Rust policy);
  `Ix/Cert/MultiStark/PinnedProductionVerifier.lean:124-157` (Lean `checkClosurePairs`, same policy).
- What happens:
  - Both verifiers accept any sorted, non-overlapping intervals `[a, b)` with `a < b` per width.
    Gaps and nonzero starts are allowed.
  - The security property actually needed holds regardless: each `(width, address)` appears in at
    most one active ROM row. That is all `Aiur.WidthROM.Valid` (`Aiur/Aiur/Memory/Partition.lean:16-18`)
    requires, and pointer values are prover-chosen in any case.
  - The proof of this property is my analysis below ("Verified sound", item 3). It relies on the
    weighted row bound to exclude address wrap-around. Nobody should cite the comment's stronger
    "tiles [0, N)" as an invariant.
- Fix direction: correct the comment.

No Critical, High or Medium findings in this scope.

## Boundary assumptions (for cross-checking other reports)

1. **Lean chip constraints (A7):**
   - Every exported chip/group `send.enable`, memory `enable` and grouped selector is boolean (or
     a bounded non-negative value) on **all** rows, including padding and inactive rows.
   - Every receive row with nonzero multiplicity satisfies the function's semantics. Rust adds
     only `(1 − activation)·mult = 0` (`grouping.rs:66-68, 101-106`), which forces `mult = 0`
     unless `activation = 1`, but does not make `activation` boolean.
   - Dynamic channel tags must stay below 16 (MEMSEG), which BoolAnalysis checks statically
     (`batch.rs:3235-3283`).
2. **multi-stark (C2/C3):**
   - `verify_batch_statement` checks that per-shard proof `active`/`log_degrees` equal the header.
     Rust `validate_preamble` validates only the header shapes.
   - LogUp with `lookup_group_size = k` is sound for the k encoded in the key.
   - Stage-1 pin shape checks; canonical Goldilocks serde. I confirmed p3 at
     `3152b14…/goldilocks/src/goldilocks.rs:33-63` rejects non-canonical encodings.
   - Verifier constraint folding covers every computed constraint (the `debug_assert` at
     `verifier.rs:676,693` is not load-bearing for folding).
3. **Lean CLI (A-CLI reviewers):** the pinned-key and entry-index checks run before
   `BatchVerifier.check` in every mode, including `--rust-verifier`. I saw this for the ixvm-c and
   ixvm-a paths (`checkCompiledIxvmIdentity`, `checkPinnedIxvmSystem`) but did not trace every route.
4. **Pure-Lean `--ixvm-vk` path:** none of the Rust checks run there, so the Lean equivalents
   (`messagesOk`, `batchRowsOkWithCap`, `keyHasUnsegmentedRom`, forbidden MEMSEG) must stand
   alone. I compared `messagesOk`/`checkClosurePairs` with Rust and found them equivalent
   (`PinnedVerifier.lean:795-806`).
5. **Single-shard unsegmented-ROM keys:** `has_unsegmented_rom` keys (vector ROM, wide stage,
   witness-valued preprocessed) are only limited to one shard. Their ROM functionality must come
   from per-key Lean arguments, not from this adapter.

## Verified sound

1. **Q1, key codec** (`stark-key/src/lib.rs:822-1430`):
   - Rejects non-canonical `ConstBig`, out-of-range public/column indices and non-topological node
     ids.
   - Re-derives per-node degrees and the combined max degree; checks quotient fit for every
     `k ≤ 32`.
   - Recomputes `vk_digest` and checks it.
   - Enforces preprocessed index rank and Merkle cap root count; requires the pinning flag = 1 and
     the security floor; requires all bytes consumed.
   - `VerifyingKey::decode_with_bounds` (`batch.rs:258-278`) additionally requires
     `cap_height == 0`, so the Merkle-cap `HeightBelowCap` lead does not apply to inner Aiur keys.
2. **Q2/Q3, ROM chip constraints** (`rom.rs:140-285`), scalar and vectorized:
   - `active` is boolean; `count·(1−active) = 0`; active rows form a prefix within the row and
     across rows.
   - Consecutive addresses (step 1 or K) under `IsTransition·active_next`.
   - Per-row MEMSEG push(addr)/pull(addr+s) telescopes to one `[start, end)` edge per shard and
     width.
   - Together with the batch policy (pairs `−1`/`+1`, MEMSEG tag, known width, `a < b`, sorted
     and non-overlapping, at most shards × widths pairs; no non-ROM circuit can emit MEMSEG; row
     bound 2^39 ≪ p): every address of a width is covered by at most one active row, and
     wrap-around through p cannot be balanced because batch edges only go backward and
     forward motion is at most 2^39.
   - Unsegmented mode requires `IsFirstRow·addr = 0` and one shard.
   - `circuit_memseg_width` recognizes ROM circuits only with the exact lookup set and all
     constraints (`batch.rs:729-935`).
3. **Fixed tables** (`tables.rs`): rows are preprocessed and committed in the key; padding
   duplicates row 0; an empty map forces multiplicity 0; table values are validated below the
   modulus at artifact decode.
4. **Q4, batch statement** (`batch.rs:3766-3896`, `3918-3966`):
   - Claims must equal the expected claim exactly.
   - Messages are admitted by the closure policy and then passed verbatim to
     `verify_batch_statement`.
   - CALL/ROM messages cannot be injected through batch messages (tag must be 16, length 3).
   - Forbidden MEMSEG rejected; multi-shard rejected on unsegmented-ROM keys.
   - Every Aiur verify entry point passes through `validate_preamble*` or is single-shard by
     construction: `Backend::verify_batch`/`verify_normalized`, `VerifyingKey::verify*`,
     `WideBackend::verify_batch`, `v7` batch/single, `Backend::verify`, `verify_one_shard_pinned`
     (one shard, no messages), `ZkBackend::verify`, `WideOuterBackend::verify_claim`
     (`check_outer_shape` + single proof).
5. **Q5, arithmetic and caps:**
   - `validate_preamble` bounds `log ≤ max_log_degree` before `1u128 << log`; uses u128 sums;
     checks weighted rows against `MAX_BATCH_ROWS = 2^39`; requires `Σ height·max(lookups,1) + claims < p`.
   - `check_row_budget` checks log heights before `row_sums`, which saturates (`pow2` via
     `checked_shl`).
   - `batch_proof_trace_rows_weighted` (`crates/ixvm/src/pin.rs:1005-1086`) checks `log ≤ 39`
     before the shift and uses `checked_mul`/`checked_add` in u128.
   - `check_shape_for_with_weights` uses checked u64 arithmetic.
   - `System::verify` runs `check_proof_row_cap` (C6-weighted, program row cap, default 2^39)
     before verification.
   - `IX_AIUR_PIN`/unsigned pins can only tighten the cap (`with_tighter_row_cap`; the pin
     itself must be in `[1, 2^39]`).
   - Args are decoded canonically (`field.rs:112-123`); proof bytes must re-encode identically
     (`system.rs:505-507`, `tools.rs:110-119`); the proof size cap is 256 MiB.
6. **Q3, commit 19a63082d:**
   - Only witness and execution-record representations change (memory/query compaction,
     `DynamicChunks` storage, narrowed u32 ROM rows, learned index sizes).
   - `rom.rs` changes are confined to `Rom::witness`; `append_circuits` (constraints) and
     `planning.rs` changes are prover-side layout.
   - "Dynamic u32 chunks" is memory storage chunking, not a range decomposition.
   - No key-generating file changed after the last key-pin commit `e4e7b9ca1`. Checked
     `git log e4e7b9ca1..HEAD` over rom/tables/grouping/lookup_groups/stark.rs/batch.rs/stark-key/
     artifact/trace/bytecode: only 19a63082d and ddeb9aee6 (native codegen; no circuit change).
     The pins therefore need no regeneration.
7. **Q6:**
   - Commit 3772dda3b (VerifyParams scoping, fast-exit ch8 extraction) and `lazy_assumed`
     `verify_demand_parity` are prover-side request binding and execution; the proof is still
     verified by the circuit.
   - No `ix verify` acceptance rests on native or interpreter execution; `System.check` is used
     only for `execute` mode.
8. **Q7:** GPU population is prover-only. CPU-side self-checks with verifier relevance (row/lookup
   field budget) are re-enforced by the verifier. I found no `debug_assert` on a Rust verifier path
   in stark-key or `batch.rs`.
9. **Q8:**
   - `panic = "abort"` in both dev and release (`Cargo.toml:44-48`). The FFI maps `Err` to Lean
     `IO` errors (`crates/ffi/src/formal.rs:52-59`), and `BatchVerifier.check` treats any Rust
     error as rejection or disagreement.
   - The one `unsafe` near this code (`trace/stark.rs:100`, Goldilocks slice reinterpretation)
     is prover-side.

## Coverage

- **Read in depth:**
  - `trace/stark/rom.rs`, `tables.rs`, `grouping.rs`.
  - `batch.rs`: `validate_preamble*`, `verify_with_admission…`, `VerifyingKey`, `SystemAdmission`,
    `circuit_memseg_width`, forbidden-MEMSEG / unsegmented-ROM / row-weight functions;
    BoolAnalysis only partially.
  - `trace/stark.rs`: `build_system*`, `assemble…`, `check_shape*`, `verify*`, `build_claim`.
  - `stark-key/src/lib.rs` (encode/decode), `stark-key/src/batch.rs`, `admission.rs`
    (`check_batch`, `check_row_budget`, `row_sums`).
  - `ix-prover/src/system.rs` (prepare/verify), `tools.rs` (verify).
  - `ffi/src/formal.rs`; `ixvm/src/pin.rs` row-cap functions.
  - Diffs of 19a63082d (all non-query/memory files fully; memory/query/chunks skimmed for
    constraint impact) and 3772dda3b (`tools.rs` part).
  - Lean `BatchVerifier.lean`, `messagesOk`/`checkClosurePairs`, `FormalKeys.check`.
- **Skimmed:** `wide.rs` (outer verify shape), `v7.rs`/`zk.rs` verify entries,
  `lookup_groups.rs` (retune only), `chunks.rs`, `aiur-tracegen`, `formal-generated`,
  `ixvm-native` headers, CI key-parity wiring.
- **Not reviewed:**
  - BoolAnalysis internals (about 2,000 lines) for correctness of each pattern.
  - `security.rs` (FRI floors, htensor metrics) beyond call sites.
  - `admission.rs` numeric/pinning budget formulas versus CertiFRI.
  - `query.rs`/`memory.rs`/`native.rs`/`execute*.rs`/`gpu.rs` internals: prover-side only, so
    completeness at most.
  - `trace/plan.rs`, `depth.rs` witness fill.
  - `stark-verifier`, `stark-shrinker` and `ffi/shrinker.rs` outer verification (other
    reviewers).
  - The semantic soundness of Lean-exported chip constraints (A7).
  - Whether the pinned ixvm-c key actually passes BoolAnalysis with weight 1 for single-lane
    chips. That needs building and was not run.
