# R4-zk-ep1-diff: v6-zk hiding verifier and EP1 compact single-proof multi-arity verifier

Reviewer: R4-zk-ep1-diff (round 2).
Trees:
- CertiFRI `/home/sam/repos/CertiFRI.audit-05` at 784c2b8.
- Ix `/home/sam/repos/ix.audit-694` at 3772dda3b.
- Plonky3 at 3152b14a.

Builds on C1, C2, C3 and A11. Read-only; nothing was built or run.

Paths are abbreviated as follows:
- `ms/` is `CertiFRI.audit-05/multi-stark/src/`.
- `CF/` is `CertiFRI.audit-05/CertiFri/`.
- `P3/` is `CertiFRI.audit-05/CertiFriP3/`.
- `ix/` is `ix.audit-694/`.

## Findings

No Critical, High or Medium findings. In both variants, every core step of the Rust verifier is matched by the Lean verifier, or Lean is stricter. The only material Rust-over-Lean acceptance is the free arity schedule, already filed as C2-1. It is cross-referenced here, not re-filed.

### R4-1: Lean `ZkKey.paramsOk` admits a log LDE height up to 32, Rust caps it at 31
- **Severity:** Low (completeness only). **Confidence:** high.
- **Locations:**
  - `P3/WireZk.lean`, `ZkKey.paramsOk` (`minLog + 1 + lb <= 32`).
  - `ms/types.rs:5124-5133` (`V6_ZK_MAX_LOG_LDE_HEIGHT = 31`, `v6_zk_max_log_degree = 30 - lb`).
  - `ix/crates/stark-shrinker/src/tiling2_backend.rs:5522-5666`.
- **What is wrong:** a key with `minLog + 1 + lb = 32` passes Lean's key decode but is rejected by Rust. `ZkKey.toSystem` still caps `maxLogDegree = 30 - lb` (C1). So no proof Lean accepts has a height Rust rejects for soundness reasons. The two sides only disagree on a degenerate key where `minLog = maxLog + 1`, which makes the key unusable. Lean's `shapeOkZk` then rejects every proof under it.
- **Refutation attempt:** I looked for a proof that Lean accepts and Rust rejects at k = 31 - lb. The Lean `shapeOkZk` check `k <= maxLogDegree` rules it out.
- **Fix:** use `<= 31` in `paramsOk` for parity.

### R4-2: the Rust zk outer-VK decoder skips `admitted_budget`
- **Severity:** Info. **Confidence:** high.
- **Locations:**
  - `ix/crates/stark-shrinker/src/tiling2_backend.rs` around lines 5440-5518 (transparent path: calls `admitted_budget`).
  - The same file, lines 5522-5666 (zk path: no such call).
- **What is wrong:** the transparent decoder bounds the admitted proof budget, but the zk decoder does not. It relies on:
  - `check_outer_numeric_admission(true)`;
  - the `W_R == 4`, `lb >= 3`, PoW and min-log-degree checks;
  - the key being pinned by digest.
- On `ix verify`, Lean's `outerZkKeyCheckPinnedVk` (`ix/Ix/Cert/MultiStark/OuterCompact.lean:1202-1229`) runs `ZkKeyChecks.sysOk` / `numericOkZk` and is ANDed with the Rust result. So this is not exploitable there.
- **Fix:** call the zk analogue of `admitted_budget`, or document why it is not needed.

### R4-3: DOC-MISMATCH items
- **Severity:** Info. **Confidence:** high.
- **(a) Salt length comment.** `ix/crates/stark-shrinker/src/compact_codec.rs`: the doc comment of `read_salt` says "16 bytes". The code reads 32, matching `ZK_LEAF_SALT_BYTES = 32` (`ms/p3_adapter/zk.rs`) and Lean `saltLen = 32` (`P3/DomainSep.lean:1078`).
- **(b) Shape disclosure under `--stark-zk`.** `ix/crates/stark-shrinker/src/aiur_shrinker.rs:41-46` says outer-shape disclosure is off by default "including under `--stark-zk`". In fact `AiurShrinkerOptions::default` sets `fixed_outer_shape_zk: true` (:1059-1064, :1223-1240).
- **(c) Hop-4 log blowup in the bundle script.** The header of `ix/Scripts/BuildEp1Tiling2Bundle.sh:10-16` describes Hop 4 as "`lb=4` profiles ... ~471 KiB". The pinned hop-4 keys are the six lb5 presets: `tools/ep1-tiling2/manifest.json` and `outer-stark-*-lb5.vk`.
- **(d) Lb5 htensor citation.** `ix/crates/stark-key/src/security.rs:1130-1143`: lb5 presets fall back to `PROVED_HTENSOR_LOG_CAP_V6`, whose docstring cites the lb=2 v6 theorem. All three caps equal `PROVED_HTENSOR_LOG_CAP_TIER2 = 64`, so the value is right. Only the citation is misleading.
- **Fix:** update the comments.

### R4-4: no tamper coverage for the hiding-specific compact fields, and no lb5 fixture
- **Severity:** Low (test gap). **Confidence:** high.
- **Locations:**
  - `CertiFriTest/Stark/CompactZk.lean:93-104`.
  - `CertiFriTest/Stark/Compact.lean:139-179`.
  - `CertiFriTest/vectors/stark/v6-zk-compact/{balanced,ultra,fast}`.
- **What is tested:**
  - The zk compact tamper set has 8 tampers × 3 fixtures: version, padding bit, first lookup sum, middle byte, last byte, trailing byte, truncation, empty.
  - The transparent EP1 compact set has 10 tampers × 6 fixtures × 2 encodings.
- **What is missing:**
  - None targets a salt, the hiding group count (> 64 or ≠ the number of height groups), a per-group salt count, the arity bytes (a non-canonical but range-valid schedule, the C2-1 surface), the randomizer or mask openings, or a value plus p inside a salted opening.
  - All three zk compact fixtures are lb4. The pinned `--stark-zk` outer keys are lb5, so the lb5 hiding presets (`HidingPreset.*Lb5`) are checked only by the `ZkKeyChecks` key tests (`CertiFriTest/Stark/ZkKeyChecks.lean:85-94`), never by a proof vector.
  - This extends C3-3, which found no negative tests for the Rust hiding Merkle verifier.
- **Why it matters little for soundness:** the Lean decoder re-encodes and compares, and `hidingMmcs` checks the salt counts exactly. The gap is in regression detection, not in the logic.
- **Fix:** add these tampers, plus an lb5 zk compact fixture, including a range-valid non-canonical arity schedule that Lean must reject.

### Cross-reference: C2-1 (prover-chosen arity schedule)
I confirmed C2-1 in the single-proof path:
- **Rust:** `ms/p3_adapter/fri_batching.rs:424-440, 467-491, 681-699` accepts any schedule that meets all of these:
  - each arity is in `1..=mla`;
  - the arities sum to `n - lb - lfpl`;
  - every input height is consumed (otherwise `UnconsumedReducedOpenings`).
- **Lean:** `CF/MultiArity.lean:656-686, 740-745` (`shapeOkMultiArity` with `scheduleOfShape`) accepts only the canonical schedule. `P3/Compact.lean:183-187` (`aritiesOk`) is a codec range check only; the verifier then compares `o.logArity == a` against `scheduleOfShape`.
- **On `ix verify`:** Lean and Rust are ANDed (A11), so Lean's rejection decides.
- **Elsewhere:** the Rust-only paths accept non-canonical schedules. Those paths are the Rust API and the in-circuit FixedHop verifier, if it mirrors Rust. Lean's theorem does not cover such proofs, although the arities are absorbed into the transcript on both sides (`fri_batching.rs:522-524`, `MultiArity.lean:544-546`).

## Part A: v6-zk step table

`same` means semantically identical, or identical up to hash collisions.

| # | Step | Rust | Lean | Verdict |
|---|---|---|---|---|
| A1 | Leaf salt: 32 bytes, appended after the row's canonical u64 LE values, no length prefix | `ms/p3_adapter/zk.rs` (`ZK_LEAF_SALT_BYTES`, `hash_leaf_rows_with_salt`) | `P3/VerifyBytesZk.lean` (`saltedEntriesBytes`), `P3/WireZk.lean` (`salt`), `P3/DomainSep.lean:1078` | same |
| A2 | Salts are not absorbed into the transcript | `ms/p3_adapter/spill_zk.rs:1613-1659` observes only opened values | `CF/Stark/VerifierZk.lean`: transcript built from `firstMessage`/`secondMessage`, no salts | same |
| A3 | Bincode hiding multiproof `vec(vec salt)` followed by pruned paths | `zk.rs` `HidingMultiProof` | `P3/WireZk.lean` `hidingPaths` | same |
| A4 | Multiproof checks: index bounds, widths, exact salt count per height group, duplicate openings, exact sibling count, cap match | `zk.rs:591-810` (explicit frontier walk, `InconsistentGroupOpening`) | `CF/Stark/VerifierZk.lean:521-538` (`hidingMmcs`: salt group count and per-group `saltNodes` count) over `P3/Pruned.lean` (`restorePaths`, a full per-query path check) | same up to collisions. Lean's approach is stronger (every query checked along its own full path). |
| A5 | Height groups: tallest first, the salt matrix modelled as width 1 per group | `zk.rs` `height_groups_tallest_first` (stable descending), `open_hiding_multi_salts` (`level <= proof_levels`) | `saltGroups` tallest first, `saltNodes` ascending distinct `idx >>> level` | same |
| A6 | Compact hiding codec: `u16` group count <= 64; per group a `u32` salt count, then a `u32` sibling count and the hashes; re-encode check; trailing bytes rejected | `ix/crates/stark-shrinker/src/compact_codec.rs` `read_hiding_multi`, `finish`; `decode_v6_zk` (:1204-1317) | `P3/CompactZk.lean` `compactHiding`, `verifyCompactZkBytesOf` (decode, `zkSingleWireOk`, re-encode as bincode, `verifyBytesZkSingleOf`) | same |
| A7 | Field canonicity (values < p) | `compact_codec.rs` `read_val` | Lean decoders (re-encode equality) | same |
| A8 | Height shift +1 for every committed matrix (LDE at 2N·2^lb) | `ms/verifier.rs:728-1160` (`zk_shift`); `spill_zk.rs:1613-1659` doubles each domain | `CF/Stark/VerifierZk.lean:217-251` (`openingClaimsZk` uses `k+1`); `P3/CompactZk.lean` `ldeShift 1` | same |
| A9 | `min_log_degree = log2(nextPow2(q·2^max(a,1) + 2d))` | `zk.rs:173` `min_zk_log_degree` | `CF/Stark/VerifierZk.lean:62` `minZkLogDegree`; `WireZk.paramsOk` checks the key's value | same |
| A10 | `max_log_degree = 30 - lb` | `ms/types.rs:5124-5133` | `ZkKey.toSystem` (`buildSystem (32-2-lb)`) | same (key bound differs, see R4-1) |
| A11 | `q_zk = nextPow2(max(mcd,1))`; quotient slices `2·q_zk`; quotient width `2q·d` | `ms/verifier.rs:688-692`; `system.rs:354` | `VerifierZk.lean:95-99`; `CompactZk.lean` `quotientWidth` | same |
| A12 | `q_zk <= 2^lb`; `k+1+log2 q <= 32` | `verifier.rs` `verify_shape` | `shapeOkZk` (:156-191) | same |
| A13 | Opened-value lengths: main, stage-2 and prep 2 points each; quotient 1 point; inactive fixed 1 point | `verify_shape` (V6Zk config never omits next-row openings) | `shapeOkZk`, `CompactZk.compactShape` | same |
| A14 | Randomizer: `W_R >= 4` (Ix pins `== 4`), appended to the quotient commit on `max_domain`, opened at ζ | `verifier.rs:477-484`; `tiling2_backend.rs:5522+` (`W_R == 4`) | `openingClaimsZk` (randomizer on `maxLog+1`); `paramsOk` (`W_R >= 4`) | same |
| A15 | Mask `U`: present iff more than one circuit is active, width `(n-1)·d`, on `min_domain`, appended to the stage-2 commit | `verifier.rs:469-476` | `shapeOkZk` (stage2 = n + mask), `openingClaimsZk` | same |
| A16 | Seed `"multi-stark/v6-zk"` followed by u64s: D, modulus tag, param, batching tag, salt len, `W_R`, minLog, lb, cap, lfpl, mla, q, commit pow, query pow | `ms/types.rs:5165-5198` | `P3/VerifyBytesZk.lean:148-154` `v6ZkSeed` | same |
| A17 | BLAKE3 derive_key domains for leaf, compress, single, batch and vk | `ms/types.rs` `GoldilocksV6ZkConfig` | `P3/DomainSep.lean` `.v6ZkSingle` etc. | same |
| A18 | Single-proof init absorbs `[3, 2, vkDigest]` | `ms/verifier.rs:227-312` | `P3/VerifyBytesZkSingle.lean` `v6ZkSingleInit` | same |
| A19 | Observe order: no zk-only observes beyond the seed and domains; PCS observes opened values in claim order (mask after stage-2 values, randomizer after quotient values) | `verifier.rs:355-724`, `spill_zk.rs:1613-1659` | `firstMessage` → `lookupChallenges` → `secondMessage` → `mainChallenges` → `openingClaimsZk` order | same |
| A20 | The randomizer enters the tensor FRI batch as an ordinary matrix with challenge-derived weights | `fri_batching.rs` (`open_inputs_with_schedule`) | `verifyTensorZk`/`MultiArityZk` (:380-401) via `verifyClaimsFromTensor[MultiArity]` | same |
| A21 | Quotient recomposition from `2q` slices with ζ^N powers | `verifier.rs:688-720` | `constraintsOkZk` via `constraintsOk sys.hidingView` (`maxConstraintDegree := zkSlices+1` is read only by `quotientDegree`) | same |
| A22 | LogUp boundary: masked mode injects on the first row with norm `n^-1`; unmasked mode uses the last row with `(n·g)^-1` | `verifier.rs:584-588, 638-662` | `VerifierZk.lean:268-303` (`maskedDeltaScaled`, `circuitOkMasked`) | same |
| A23 | ζ ≠ 0; ζ outside every active domain; ζ outside every inactive fixed domain | `verifier.rs:512-538` | `zetaOkZk` (:332-337) | same (transparent `zetaOk` lacks the inactive check, C2-2) |
| A24 | Last accumulator = 0 | `verifier.rs` | `residual == 0` in `verifyTensorZk` | same |
| A25 | Stage-1 pinning rejected under zk | `verifier.rs:227-312`; `tiling2_backend.rs:4210-4212` | `WireZk.paramsOk` (`!stage1Pinning`); `verifyBytesZkSingleOf` (`!zk \|\| pinning -> false`) | same |
| A26 | Inactive fixed trace taller than the tallest active trace | `compact_codec.rs` `check_inactive_fixed_height` (Rust only) | absent; the strict profile instead requires every fixed table to be active (`fixedActiveOk`) | differs. Lean is stricter under strict; under non-strict, Lean accepts and relies on `zetaOkZk`. Not a soundness gap. |
| A27 | Tensor cap: `h <= 32` and `kCol + kOpen <= 32` | `fri_batching.rs:~395-406`; Ix `check_shard_htensor_cap` | `CF/Stark/Verifier.lean:487` `tensorCapOk` (inside `checkAfterChallenges...Zk`) | same. Lean's own check implies the 2^64 volume, so the htensor hypothesis is discharged by the verifier, not by Ix. |

### Soundness statement: `ix/Ix/Cert/MultiStark/OuterZkSound.lean`

**Main theorem.** `outerVerify_zk_strict_sound_pinnedVk` (:245-270) is the variant `ix verify` actually exercises. It has these hypotheses:
- `h`: `outerAcceptsStrict true profile key claims proof`. This is the Lean verifier evaluated at verify time.
- `hk`: `outerZkKeyCheckPinnedVk profile key`, the Lean key check at verify time (`OuterCompact.lean:1202-1229`).
- `hdec`, `hsys`: the key decodes and builds a system. Both follow from `hk`.
- `hT`: `fixedTraceOkZk sys T`. Not checked at verify time.
- `hRoot`: `preprocessedCommit = #[fixedRootZk sys T]`. Not checked at verify time.

It concludes that some profile `P` exists with `outerProfileStrict true profile = some P` and `P.verifyCompactZkBytes ...`, and that `OuterZkSoundImported P key k sys T` holds. That last statement bounds the extraction failure probability by
`(5M + SQ)·(3/4)/2^128 + 3(12M + SQ + NT)^2 / 2^257 + hybridLoss`.

**123.7-bit corollaries.** `outerZkSoundImportedBits_123_7_of_check` (:273-311) needs `shards = 1`, discharged by `outerProfileStrict_shards_eq_one`. Its other numeric premises are discharged inside the proof:
- NT <= 2^34, from `fixedTraceOkZk`;
- numQueries < 2^16, from the key wire check;
- SQ <= 2(2NT + byteBatchQueries).

The non-pinned `outerVerify_zk_sound` (:75) uses the non-strict `outerAccepts` with live `fixed` bytes. It is not the `ix verify` path.

**Where each hypothesis is discharged:**
- **4-hop (`--stark-zk`, lb5 keys):**
  - `h` and `hk` are evaluated by `checkOuter` (`ix/Ix/Cli/BatchVerifier.lean:440-600`).
  - `hT` and `hRoot` are offline obligations, disclosed in `outerZkNotice` ("under the fixed-root hypothesis"). They are reproducible through `tools/ep1-tiling2-caps/README.md` (`KeyDiffTiling2.lean caps --zk`).
  - The keys themselves are pinned by BLAKE3 in `tools/ep1-tiling2/manifest.json`.
- **1-hop:** per A11, the pinned keys exist only for lb4. The same theorem applies with the same split: `h` and `hk` live, `hT` and `hRoot` offline.
- **Hops 1-3:** in both ladders these are transparent. No zk theorem covers them, and none needs to: their soundness is the transparent hop verifier plus FixedHop trust (A11-ep1-1, A11-ep1-7).

### Prover hiding hygiene
- **Fresh randomness.** Witness salts, trace blinding `b`, interleaved random rows, the randomizer and the mask all come from OS `getrandom`:
  - `ms/p3_adapter/zk.rs` `random_seed`, `csprng_field_vec`;
  - `ms/types.rs` `sample_zk_base_randomness`;
  - `ms/prover.rs:1125, 1145`.
- **Seed per commit.** Each commit draws its own seed: `spill_zk.rs:847-959` (`commit`), `:1128-1227` (`commit_streaming_inner`, `blind_rows=true`), and `commit_ldes`. There is no reachable fixed or test seed in the release path.
- **Preprocessed salts.** They come from the public seed `derive_key("multi-stark/v6-zk/preprocessed-salt", ...)` and are not blinded. This is by design, since fixed tables are public.
- **Tree reuse.** `retained_tree` (`prover.rs:795-954`) is reused only within one proof's two-round flow.
- **GPU parity.** The CUDA `hiding_pcs.rs` and `hiding_mmcs.rs` use `random_seed()` for witnesses and `preprocessed_salt_seed` for fixed tables.
- **Spill files.** These are unlinked temp files (`spill.rs:101-195`) and hold plaintext witness LDEs while the prover runs. Operational only.
- **Intermediate proofs not exported.** Transparent hop 1-3 proofs stay in memory. `rs_stark_shrinker_shrink_aiur_tiling2` (`ix/crates/ffi/src/shrinker.rs:530-748`) returns only the envelope and prints only report metrics to stderr. The prover cache (`IX_SHRINK_PROVER_CACHE`, `IX_PROVER_KEY_CACHE`) holds only public circuits and preprocessed trees.

## Part B: EP1 compact single-proof multi-arity step table

| # | Step | Rust | Lean | Verdict |
|---|---|---|---|---|
| B1 | Codec order: version, bitmap, log degrees, accumulators, 3 caps, OOD rounds (s1, s2, quotient, prep), `u8` R and R arities, commits, pows, query pow, final poly, input batches, FRI steps | `compact_codec.rs:999-1110` | `P3/Compact.lean:221-259` | same |
| B2 | Omitted or recomputed fields: only lengths and counts, all derived from key + bitmap + heights; no semantic value is recomputed | `compute_layout` (:289-397) | `Key.compactShape`, `ZkKey.compactShape` | same |
| B3 | `capHeight == 0`, non-empty active set, final poly of length `2^lfpl`, `numQueries` rows per input batch, `2^la - 1` siblings per step | `compact_codec.rs` | `compactProof` (:221-259) | same |
| B4 | Arity rule in the codec: range only, `la <= remaining`, ending at `lb + lfpl` | `compact_codec.rs:1041-1052, 1247-1257` | `aritiesOk` (:183-187) | same at the codec level. Lean's verifier then requires `scheduleOfShape` (C2-1). |
| B5 | Canonical re-encode, trailing bytes, canonical values | `tiling2_backend.rs:5817-5882`, `Cursor::finish` | `decodeCompactWith` (re-encode equality) | same |
| B6 | Single-proof transcript: seed; D, modulus tag, vkDigest; circuit count and per-circuit shape; bitmap; prep commit; stage-1 commit; log degrees; length-prefixed claims; β, γ; stage-2 commit; accumulators; α; quotient commit; ζ; opened values; FRI | `verifier.rs:227-724`, `system.rs:779-818` | `CF/Stark/Verifier.lean:176-260` (`firstMessage` … `mainChallenges`), `P3/Compact.lean` `v6SingleInit` | same |
| B7 | FRI tail: tensor schedule sample; per round observe commit, PoW, β; final poly; arities as base elements; query PoW; `numQueries` indices of `n` bits | `fri_batching.rs:409-536` | `MultiArity.lean:549-564`, `finalMessageMulti` (:544-546) | same |
| B8 | Fold of `2^a` evaluations | Plonky3 `fri/src/two_adic_pcs.rs:108-131` (Lagrange at β over `g_{lh+la}^{rev(idx,lh)} · ω^i`, bit-reversed), called from `fri_batching.rs:669-675` | `foldRowMulti` (:498-504): `a` binary passes `foldRow` with β, β², …, each pairing bit-reversed neighbours `2r, 2r+1` at x = `domainPoint n cur (2(g·2^a + r))` | same (the standard identity; Plonky3's own comment at :163-167 states it) |
| B9 | Placing the folded value and siblings: folded value at `idx % 2^a`, siblings in ascending slot order | `fri_batching.rs:652-664` | `placeRowMulti` (:483-488), `idxInGroup = (index >>> cum) % 2^a` | same |
| B10 | Roll-in of an input at the folded height with weight `β^(2^a)` | `fri_batching.rs:681-684` (`exp_power_of_2(log_arity)`) | `foldChainMulti` (:529-530) (`fieldPowTwo beta a * ros[i+1]`); `ros[r]` at level `cumLogArity r` | same |
| B11 | Final poly check: Horner at `g_n^{rev(idx>>S, n)}` (Rust) vs `g_n^{2^S · rev(idx>>S, n-S)}` (Lean) | `fri_batching.rs:570-576` | `checkQueryTensorMulti` (:634-636) | same: `rev_n(v) = rev_{n-S}(v)·2^S` for `v < 2^{n-S}` |
| B12 | Minimum height: every matrix needs `logDegree + lb >= lb + lfpl`, i.e. `logDegree >= 8` | implicit: a lower roll-in is never consumed, giving `UnconsumedReducedOpenings` (:694-699), plus `FinalFoldHeightMismatch` | explicit in `shapeOkMultiArity` (:663-664) | same |
| B13 | Commit-phase Merkle: width `2^a`, height `2^(n - cum_{i+1})`, index `idx >> cum_{i+1}` | `fri_batching.rs:579-604` | `commitChecksMulti` (:641-653) | same |
| B14 | Global height = `sum(arities) + lb + lfpl` = max input height; `<= TWO_ADICITY` | `fri_batching.rs:467-491` | `scheduleValid` + `n <= twoAdicity` (:665-666) | same |
| B15 | `check_all_preprocessed_active` | `tiling2_backend.rs:3913, 5817-5882` | `outerAcceptsStrict` (`rejectInactivePreprocessed` → `fixedActiveOk`) | same |
| B16 | `check_shard_htensor_cap` | Ix Rust; `security.rs:1130-1143` (all profiles map to 2^64) | `tensorCapOk` (`kCol+kOpen <= 32`, `h <= 32`) | same; Lean is at least as strict |
| B17 | Single shard: the compact codec encodes one `Proof`; Rust uses the single-claims verifier `verify_multiple_claims` | `tiling2_backend.rs:5817-5882` | `outerBounds.shards = 1`; `outerProfile[Strict]_shards_eq_one`; `singleCheck = preambleChecks(oneShardBatch) && verifySingle` | same |
| B18 | Stage-1 pinning is disabled for the outer proof | `verify_multiple_claims` rejects pinning systems | `verifyCompactSingleBytes` / `paramsOk` | same. With one proof there is no cross-shard stage-1 adaptivity for pinning to remove, so the single-proof transcript binds stage 1 before β and γ directly. |

### Hop shard counts and theorem coverage
Sources: `tools/ep1-tiling2/outer-meta.json`, `manifest.json`, `tools/ep1-tiling2-caps/README.md` (the "What each file determines" table) and `Scripts/BuildEp1Tiling2Bundle.sh:12-16, 467-553`.

| Hop | Kind | Shards | Profile | Pinning |
|---|---|---|---|---|
| 1 | wide CompressWrap | 1 | compact lb4 | n/a (wide) |
| 2 | tiling2, W=12 | 6 narrow shards (312 circuits, 55 wide) | compact lb4, lgs 4 | stage-1 pinned |
| 3 | tiling2, W=12 | 5 narrow shards (304 circuits, 7 wide) | compact lb4, lgs 4 | stage-1 pinned |
| 4 (outer) | W=20 | 1 shard | six lb5 profiles (3 transparent + 3 zk) | unpinned |

- **Multi-shard lb5 hops:** the ladder has none. Hops 2 and 3 are multi-shard at lb4, pinned. They are verified only inside the next hop's FixedHop circuit, so no native Lean or Rust verifier and no CertiFRI theorem runs on them at `ix verify`. Their coverage is FixedHop trust (A11-ep1-1).
- **Lb5 pinned theorems:** `CertiFriTest/Stark/PinnedPresetHypotheses.lean:114-116` explicitly records "no pinned theorem at compact400KBBalancedLb5 / ultraCompact400KBZkLb5 / compact400KBFastLb5". So any future multi-shard lb5 hop would be uncovered.
- **The outer lb5 hop:** it is single-shard. It is covered by the one-shard theorems (transparent) or by `outerVerify_zk_strict_sound_pinnedVk` (zk).

### Tests (CertiFriTest)
- **Transparent EP1 compact** (`Stark/Compact.lean`):
  - 6 fixtures: balanced, ultra and fast, each with and without a fixed table, all lb4.
  - Checks: roundtrip, decoder rejection of 5 non-canonical forms, and acceptance by both the single-proof and one-shard verifiers.
  - 10 tampers × 2 encodings: version, padding, lookup sum, stage-1 commitment, middle, last, trailing, truncated, value plus p, empty.
- **Bincode EP1 vectors:** `vectors/stark/v6-bytes/{ep1_balanced, ep1_compact, ep1_ultra_one_shard, ...}`, used by `Stark/V6Bytes.lean`.
- **Hiding compact** (`Stark/CompactZk.lean`):
  - 3 lb4 fixtures.
  - Checks: roundtrip, decoder rejection of 4 forms, acceptance, 8 tampers, rejection under the wrong FRI preset, the nonzero commit-PoW case, and preset hypotheses.
- **Hiding bincode:** `vectors/stark/v6-zk-bytes/` (single, three_circuit, three_circuit_8ary, two_shard, ultra) and `v6-zk-single/` (4), used by `V6ZkBytes.lean` / `V6ZkSingle.lean`, plus about 25 `V6Zk*` shape and level oracle files.
- **Gaps:** see R4-4. No salt, group-count, arity-schedule or randomizer/mask tampers, and no lb5 proof vector for either variant.

## Boundary assumptions
- **Fixed-root hypotheses.** `hT` and `hRoot` (fixed-root correctness of the pinned zk keys) are offline. They are disclosed in the notice and reproducible through `KeyDiffTiling2.lean caps --zk`.
- **Imported FRI/STARK bound.** `OuterZkSoundImported` is an imported bound: the list-decoding ε of (3/4)/2^128 and `hybridLoss` come from CertiFRI theory (C1). I did not re-derive 123.7 bits.
- **Hiding.** The hiding property (zero knowledge) has no formal statement. Hiding rests on the prover hygiene described above; Lean covers only soundness.
- **Hash collisions.** The Lean `restorePaths` model is equivalent to Rust's explicit group-consistency checks only up to hash collisions. Those are in the bound's birthday term.
- **Hops 1-3 in zk mode.** They are transparent; their witness proofs are hidden only through the terminal zk proof (A11-ep1-7, disclosed).

## Verified sound
- The v6-zk wire, shape, transcript, algebra and multiproof steps A1-A25 and A27 are the same in Rust and Lean. A26 is stricter in Lean under the strict profile.
- The EP1 compact single-proof codec, transcript, multi-arity fold, roll-in, final poly, minimum height and commit-phase checks, B1-B18, are the same, except for the arity schedule, where Lean is stricter (C2-1).
- The htensor cap is enforced by the Lean verifier itself (`tensorCapOk`), so it does not rest on Ix's Rust-only check, including for lb5.
- The outer path is single-shard on both sides and stage-1 pinning is rejected on both.
- The hiding randomness is fresh OS CSPRNG output per commit, on CPU and GPU. No intermediate proofs or witnesses are exported.

## Coverage
Read in full or at the relevant ranges:
- **CertiFRI Lean:** `CF/Stark/VerifierZk.lean`, `CF/MultiArity.lean`, `CF/Stark/Verifier.lean` (message and check sections).
- **CertiFRI P3:** `P3/WireZk.lean`, `WireZkSingle.lean`, `VerifyBytesZk.lean`, `VerifyBytesZkSingle.lean`, `CompactZk.lean`, `Compact.lean`, `Pruned.lean`, `ZkKeyChecks.lean`, `CF/Stark/AdmissibleZk.lean` (`numericOkZk`).
- **multi-stark Rust:** `ms/verifier.rs:200-1160`, `ms/types.rs:5124-5599`, `ms/config.rs:240-380`, `ms/system.rs` (shape and quotient), `ms/p3_adapter/zk.rs`, `spill_zk.rs`, `fri_batching.rs:400-702`, `ms/prover.rs:795-1150`, the CUDA hiding PCS/MMCS (by grep).
- **Plonky3:** `fold_row`.
- **Ix Rust:** `compact_codec.rs`, `tiling2_backend.rs` (VK decoders, compact verifier, prove_batch_packed), `stark-key/security.rs`, `aiur_shrinker.rs` (options and docs), `ffi/shrinker.rs`.
- **Ix Lean:** `OuterCompact.lean`, `OuterZkSound.lean`, `OuterZkCompact.lean`, `Cli/BatchVerifier.lean`.
- **Pins and scripts:** `tools/ep1-tiling2/*.json`, `tools/ep1-tiling2-caps/README.md`, `Scripts/BuildEp1Tiling2Bundle.sh`.
- **Tests:** `CertiFriTest/Stark/{Compact, CompactZk}.lean`, and the vector directory listings.

Not covered:
- the in-circuit FixedHop verifier's mirror of the zk or multi-arity checks (out of scope; A11);
- `CompactWeak.lean`, `KeygenZk.lean` internals;
- the CertiFRI proofs of the zk soundness theorems (C1);
- the `V6Zk*` oracle test files, beyond their names.

The 123.7-bit figure was not re-derived.
