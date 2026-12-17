# C2-certifri-diff: differential review, CertiFRI Lean verifier vs Rust multi-stark verifier

Trees:
- CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ `784c2b8` (Lean + `multi-stark/`).
- Ix `/home/sam/repos/ix.audit-694` @ `3772dda3b`, for call sites only.
- Plonky3 @ `3152b14a89067c83775a8076cc262ffc48a1fd7c` (`~/.cargo/git/checkouts/plonky3-7d8a3b21a665a86f/3152b14`).

Abbreviations: `R:` = `/home/sam/repos/CertiFRI.audit-05/multi-stark/src/`, `L:` = `/home/sam/repos/CertiFRI.audit-05/`.

## Findings

### C2-certifri-diff-1: Rust FRI verifier accepts any prover-chosen per-round arity schedule and round count; Lean accepts only the canonical schedule (EP1 multi-arity)

- **Severity:** Medium (`--rust-verifier` on outer EP1 / any multi-arity Rust verification). Tagged DOC-MISMATCH: the EP1 "133-bit joint multi-arity PCS RBR" bound cited at `/home/sam/repos/ix.audit-694/crates/stark-shrinker/src/compact_codec.rs:68` is derived for the canonical schedule only.
- **Confidence:** the difference is confirmed (both sides read). The security loss is plausible: it is a union-bound argument, and I did not compute it exactly.
- **Locations:**
  - Rust:
    - `R:p3_adapter/fri_batching.rs:416-440`: the round count is `proof.commit_phase_commits.len()`, and each `log_arity` is read from the proof and only range-checked to `1..=max_log_arity`.
    - `R:p3_adapter/fri_batching.rs:467-490`: the only global constraint is `sum(log_arities) + log_blowup + log_final_poly_len == max LDE height`.
    - `R:p3_adapter/fri_batching.rs:522-524`: the arities are observed only after every beta and after the final polynomial.
  - Rust codec:
    - `/home/sam/repos/ix.audit-694/crates/stark-shrinker/src/compact_codec.rs:1041-1045` and `:1247-1251` apply the same range-only rule.
  - Lean:
    - `L:CertiFri/MultiArity.lean:125` defines `scheduleOfShape`.
    - `L:CertiFri/MultiArity.lean:740-745`: `verifyFromTensorMultiArity` always uses `scheduleOfShape`.
    - `L:CertiFri/MultiArity.lean:656-686`: `shapeOkMultiArity` requires `o.logArity == arities[i]` and `commitPhaseCommits.size == rounds`.
    - `L:CertiFriP3/Compact.lean:181-186`: `aritiesOk` admits the same set as Rust at decode time, and the verifier then narrows it.
- **What is wrong:**
  - The prover commits round roots and receives `beta_i` after each one. The Merkle tree's leaf width, which is the arity, is interpreted only at query time.
  - So the prover can pick the whole schedule (number of rounds and their arities) after seeing all betas and the final polynomial, and before the query indices.
  - EP1 has `commit_proof_of_work_bits = 0` (`compact_codec.rs:85-86`), so per-round commit grinding does not price this choice.
  - Worked example: at `lb=4, lfpl=8`, a log-degree-23 trace gives a total log-reduction of 15. The number of compositions of 15 into parts in {1,2,3} is 5768, about 2^12.5.
  - This union bound applies to the commit-phase error. The Lean RBR analysis (`docs/verified-128-bit-stark-design.md:2400`, `scheduleOfShape`) fixes the schedule and does not pay for it.
- **Scenario:**
  - The attacker produces an EP1 outer proof whose `commit_phase_openings[i].log_arity` sequence differs from `foldSchedule(distinctLogHeights)`.
  - The adversary picks it adaptively among the valid compositions.
  - `ix verify --rust-verifier` accepts it. `checkOuter` returns early in Rust mode (`/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:511-515`), and the Rust path enforces only the range and sum rules.
  - The Lean verifier would reject it.
- **Default path:** not affected. `Mode.lean` runs the Lean verifier, which decides, so Lean's rejection wins.
- **v6 inner (arity 2):** not affected. `max_log_arity = 1` forces a unique schedule.
- **Pinned multi-arity profiles:** also affected if deployed with `maxLogArity > 1`. CertiFRI has a `pinnedThreeShard8ary` fixture, `L:CertiFriTest/Stark/V6Bytes.lean:398`. I did not confirm that any shipped pinned key uses arity > 2.
- **Refutation attempts:**
  - Searched `fri_batching.rs`, `spill.rs:2281-2312` and the ix compact codec for a canonical-schedule check. Found none.
  - The `log_arities` value feeds only sibling-count checks, `fold_query` and `commit_phase` dimensions.
  - Each Merkle opening is checked against `width = 2^a`. That binds a schedule once the queries are answered, not before the betas.
  - The `GlobalMaxHeightMismatch` check binds only the sum.
  - Refuting evidence would be a Rust check that `log_arities == fold_schedule(heights, lfh, max_log_arity)`, or a soundness bound that already union-bounds over schedules.
- **Fix:** in `verify_fri_with_batching_inner`, recompute the canonical schedule from the opened-matrix heights and reject any other. Alternatively, observe each round's arity before sampling its beta, and re-derive the bound. Apply the same in the ix compact codec decoder.

### C2-certifri-diff-2: Lean transparent `zetaOk` omits Rust's "zeta outside inactive fixed-trace domain" check

- **Severity:** Info. Lean accepts strictly more, but the excluded event has probability about `#circuits · 2^maxLogDegree / p^3`, and the opened value "feeds no constraint" (Rust comment).
- **Confidence:** confirmed.
- **Locations:**
  - Rust `R:verifier.rs:512-528` returns `InvalidChallenge` when `zeta^(2^prep_log_degree) == 1` for an inactive circuit with a fixed trace.
  - Lean `L:CertiFri/Stark/Verifier.lean:441-445` (`zetaOk`) covers active circuits only.
  - The Lean hiding verifier does include the check: `zetaOkZk`, `L:CertiFri/Stark/VerifierZk.lean:332-337`. That makes the transparent omission an inconsistency rather than a design choice.
- **Scenario:** a transcript where zeta lands in an inactive circuit's fixed-trace subgroup is rejected by Rust and accepted by Lean. This is a completeness/consistency difference on the Lean side and not exploitable: the opening is still checked by FRI, and the point is not one of the excluded coset points, because the `z != x` check is present on both sides.
- **Fix:** add the same conjunct to the transparent `zetaOk` (and the pinned path) for exact parity.

### C2-certifri-diff-3: TODO.md §1 is stale in both directions

- **Severity:** Info, tagged DOC-MISMATCH (the doc understates the code; no over-claim).
- **Confidence:** confirmed.
- **Location:** `L:TODO.md` §1.
- **Stale statements:**
  - "There is no decoder for multi-stark's proof format": false. Bincode decoders exist in `L:CertiFriP3/Wire.lean` (e.g. `shardProof` :989, `pinnedBatch` :1037, `decodeKey` :840, `Key.check` :833), in `WireBatch.lean`, and in the compact decoder `L:CertiFriP3/Compact.lean:218-260` (with a re-encode canonicity check, :291-297).
  - "the opening proof folds by two only": false. `L:CertiFri/MultiArity.lean` and `verifyFromTensorMultiArity` exist and are selected by `Profile.multiArity`.
  - "accepts five v6 batch proofs": the fixture set has grown. `V6Bytes.lean` defines `groupedPrep`, `singleNoPrep`, `prepFirst`, `twoShard`, `memsegTwoShard`, `pinnedThreeShard`, `pinnedThreeShard8ary`, `ep1Balanced` and `ep1Compact`, plus mutants.
  - "run the compiled Lean verifier as the check ... in production": done in ix. `Mode.lean` is the default and decides; Rust runs as a cross-check (`/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:1-37`).
- **Still accurate:**
  - Nothing is proved about the Rust code.
  - `--rust-verifier` is Rust-only, and ix prints `rustOnlyNotice`.
  - `validate_preamble` is not modelled in CertiFRI. ix adds a `messagesOk` (`/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/PinnedVerifier.lean:948`), which I did not review.
- **Effect:** finding -1 shows the Rust and Lean verifiers still differ for multi-arity, so the §1 item "Rust verifier is not the Lean verifier" remains open in substance.
- **Fix:** rewrite §1 to the current state, and list the known Rust-accepts/Lean-rejects deltas (finding -1).

### C2-certifri-diff-4: Lean-stricter differences (completeness only; one line each)

- **Severity:** Low (completeness).
- **Confidence:** confirmed.
- Rejection sampling: Lean gives up after 256 rejections (`L:CertiFriP3/Challenger.lean`, `rejectionFuel`); Rust loops unbounded (`R:types.rs:98-280`). The probability of hitting the limit is about 2^-8192.
- PoW bits: Lean `KeyParams.ok` caps `pow ≤ 32` (Wire.lean), while Rust admits `< 64` (`R:p3_adapter/fri_batching.rs:249-264`). A key with 33..63 PoW bits is accepted by Rust and rejected by Lean.
- Cap height: Lean requires `capHeight = 0` (`Key.buildSystem`, `L:CertiFriP3/Wire.lean:881`; `cap1`, :938). Rust supports any cap through `expected_merkle_cap_roots`. Keys with cap > 0 are accepted by Rust only.
- Omitted openings: Lean always expects 2 openings for main, stage 2 and fixed traces (`L:CertiFri/Stark/Verifier.lean:139-167`). Rust allows `omit_*` configurations, which are off in `GoldilocksV6Config` (`R:types.rs:4374-4430`).
- Pinned trailing bytes: Lean `pinnedBatch` always reads the pinned vector. Rust `BatchProof::from_bytes` (`R:batch.rs:326`) treats empty trailing bytes as "no pins". After `pinsOk` / `shard_pins_shape_ok` the outcome is equivalent under pinning.

### C2-certifri-diff-5: Byte tamper tests are Lean-only boolean rejections, with no Rust differential and no check attribution

- **Severity:** Info.
- **Confidence:** confirmed.
- **Location:** `L:CertiFriTest/Stark/V6Bytes.lean:178-195` and `:476-506`.
- **Detail:**
  - The mutants (byte flips at fixed offsets, truncation, swapped pinned blocks) assert only that the Lean verifier returns `false`.
  - Several mutants ("truncated proof", "proof last byte", possibly "proof byte 12") are rejected by the decoder or the canonical-length checks, not by a cryptographic check.
  - No test runs the Rust verifier on the same mutants. So the suite does not test differential agreement on malformed inputs.
  - There is no mutant with a non-canonical FRI arity schedule. That mutant would have exposed -1: Lean rejects, Rust accepts.
- **Fix:** add a Rust-side differential harness over the same mutants plus a schedule-permutation mutant, and make each test assert which check rejects.

## Boundary assumptions

- **Messages.** The Lean byte verifiers take the expected claims and messages as inputs and check `carriesStatement` (`L:CertiFriP3/VerifyBytes.lean:403-422`). Which messages are admissible is ix's job:
  - in Lean: `messagesOk`, `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/PinnedVerifier.lean:948`;
  - in Rust: `validate_preamble`.
  - Rust `verify_batch_statement` (`R:batch.rs:1082`) checks equality only, not multiplicities. Lean `statementAdmitted` is profile-optional.
- **Key admissibility.** The soundness hypotheses rest on `Key.check` (`L:CertiFriP3/Wire.lean:833`) and the ix-side `keyOk` / `batchRowsOk` / `powWitnessesOk` (PinnedVerifier.lean:947-949). Rust relies on `check_well_formed` (`R:system.rs:495`) and `verify_preamble_headers` (`R:batch.rs:652`).
- **Merkle cap-height leads.** These are moot for Lean because cap 0 is enforced. The Rust verifier relies on p3 / `SpillableMmcs::verify_multi_batch` (`R:p3_adapter/spill.rs:1885`) and `validate_commitment_cap`. If any shipped key used cap > 0, only Rust would accept it, and the `HeightBelowCap` guard would then matter on the Rust side; I did not verify that guard.
- **Recursive (Aiur in-circuit) verifier.** Out of scope here. Whether it enforces a canonical arity schedule (-1) and the zeta-inactive check (-2) must be checked by the in-circuit reviewers.
- **`MULTI_STARK_SPILL_DIR`.** Affects only the prover side (`R:types.rs` config); it was not seen to change verification.

## Verified sound

All of the following are equal between Lean and Rust unless noted.

- **Transcript preamble:**
  - `v6Seed` (`L:CertiFriP3/VerifyBytes.lean:81-86`) equals `build_v6_challenger_seed` (`R:types.rs:4119`).
  - `v6BatchInit` (:90-92) equals `observe_shape` (`R:system.rs:779-818`).
  - `shapeMessage` / `batchFirstMessage` (`L:CertiFri/Stark/Verifier.lean:185-226`) equal `preamble_challenger` (`R:batch.rs:603`).
- **Challenge order:**
  - pinning point `z0`, then the flattened pinned values (no lengths), then the lookup challenges, each absorbed back (`L:CertiFri/Stark/Pinned.lean:105,220-237`; `Verifier.lean:230-234`);
  - then stage-2 commit, accumulators, alpha, quotient commit, zeta (`Verifier.lean:255-259` vs `R:verifier.rs:407-426`);
  - shard index absorbed per shard; header == proof (`R:batch.rs:919`).
- **Pinning:** `shardPinsOk` / `pinsOk` equal `shard_pins_shape_ok` (`R:pinning.rs:296`). `pinningPointOk` equals `pinning_point_ok` (`R:pinning.rs:315`) for non-zk.
- **Shape and bounds:**
  - `k ≤ maxLogDegree` and `k + log2 q ≤ maxLogDegree`;
  - `maxLogDegree` is `32 − lb` pinned and `31 − lb` unpinned on both sides;
  - `qdeg ≤ 2^lb` (Lean in `Key.check`, Rust in `verify_shape`, `R:verifier.rs:728`);
  - quotient width `qdeg·3`; inactive fixed trace has 1 opening.
- **Constraint check at zeta:**
  - quotient reassembly basis `Σ (ζ^n)^i chunk_i` (`Verifier.lean:386-391` vs `R:verifier.rs:694-701`);
  - selectors and `inj_norm = (n·g)^-1` for non-zk (`Verifier.lean:368-428` vs `R:verifier.rs:575-590`);
  - zeta ≠ 0, and zeta not in any active trace domain;
  - `fingerprint` / `messagesAccumulator` reject zero denominators; residual sum = 0.
- **Tensor batching:** weights, challenge count, sampling order (columns, then openings), tensor cap 32 (`L:CertiFri/TensorBatching.lean`, `Verifier.lean:487-492` vs `R:p3_adapter/fri_batching.rs:326-415`).
- **FRI:**
  - Transcript order: commit, then `check_witness`, then beta per round; final polynomial; arities; query PoW; indices from `sample_bits(log_max_height)`.
  - Query checks:
    - `z ≠ x`;
    - reduced openings at height `lb` must be zero;
    - roll-in `β^(2^a)·ro`;
    - final-polynomial Horner at `g^rev(idx)`;
    - commit-phase dimensions `(2^a, n − cum)` (`L:CertiFri/Verifier.lean:500-740`, `MultiArity.lean:517-745` vs `R:p3_adapter/fri_batching.rs:516-702`).
  - Spill verifier: observes all opened values before FRI (`R:p3_adapter/spill.rs:2281-2312`); Lean `openingClaims` absorption matches.
- **Merkle:**
  - p3 `verify_batch_pruned` (`merkle-tree/src/mmcs/mod.rs:450-757`): sorted-unique restore, exact sibling count, duplicate-row agreement (`InconsistentDuplicateOpenings`), group-member injected-row agreement (`InconsistentGroupOpening`), widths, index < max height, cap index.
  - Lean `restorePaths` + per-query `verifyOpening` (`L:CertiFriP3/Pruned.lean:144-168`, `L:CertiFri/Merkle.lean:292-308`) checks every query's own rows along a full path. Disagreeing duplicate or group rows therefore fail unless the hash collides. Equivalent up to collisions; no Lean-accepts gap.
- **Decoding:**
  - Goldilocks canonical (< p) on both sides;
  - strict `option`/`bool` tags; u64 lengths; `Some(empty)` fixed round rejected;
  - field order of `Proof` / `FriProof` matches `R:prover.rs:215`;
  - pow witnesses canonical (`powWitnessesCanonical` vs `pow_witnesses_admissible`);
  - `check_witness` at 0 bits is a no-op on both sides.
- **Compact codec:** Lean `compactProof` layout and `aritiesOk` match ix `decode_v6`'s range rules, and Lean adds the re-encode canonicity check.

## Coverage

- **Read in depth:**
  - Lean `CertiFriP3/VerifyBytes.lean`, `Wire.lean` (decoders, key check), `Challenger.lean`, `Pruned.lean`, `Compact.lean`;
  - Lean `CertiFri/Stark/Verifier.lean`, `Pinned.lean`, `CertiFri/Verifier.lean` (FRI), `MultiArity.lean` (schedule, shape, query), `TensorBatching.lean`, `Merkle.lean` (`verifyOpening[s]`);
  - Rust `verifier.rs` (`verify_after_challenges_pinned`, `verify_shape`), `batch.rs` (preamble, transcript, shard, statement), `pinning.rs`, `types.rs` (V6 config, challenger, seed), `p3_adapter/fri_batching.rs` (all), `spill.rs` verify / `verify_multi_batch`;
  - p3 pruned Merkle verify.
- **Variant (i) v6 pinned batch:** steps 1-6 compared line by line (see Verified sound).
- **Variant (ii) EP1 compact multi-arity:** steps 1-6 compared; found -1. The single-proof transcript (`challenger3V6Single`, `v6SingleInit`, `Compact.lean:316-320`) was compared only at the init-state level, not op by op against `System::verify_multiple_claims` (`R:verifier.rs:227`).
- **Variant (iii) v6-zk:** skimmed only.
  - Read `VerifyBytesZk.lean` structure (:1-60, :230-290), `zetaOkZk`, and `minLogDegree` / acc-mask presence in `VerifierZk.lean`.
  - Not compared line by line against Rust `spill_zk.rs` / zk verify:
    - salted leaf hashing;
    - randomizer / mask matrix openings;
    - `inj_norm` with `use_zk_acc_mask`;
    - `zk_shift` in height bounds;
    - the `min_log_degree` formula vs `minZkLogDegree`;
    - the hiding Merkle codec.
  - This variant should be treated as unreviewed by this report.
- **Tests (step 7):** read `V6Bytes.lean` mutant lists. Did not read `MultiStark.lean`, `V6ZkBytes.lean`, the fuzz harnesses or the vector generators.
- **Not reviewed:**
  - ix `messagesOk` / `batchRowsOk`;
  - the Aiur in-circuit verifier;
  - the `Weak` verifier variants (`VerifyBytesWeak.lean`, `VerifyBytesPinnedWeak.lean`, which drop the quotient-domain bound): which callers use them, and whether a theorem covers them;
  - Rust `HeightBelowCap` for cap > 0.
