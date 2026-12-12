# Where the deployed in-circuit verifier accepts what CertiFRI rejects

The recursion and aggregation programs verify child batch proofs in circuit with the Aiur
verifier under `MultiStark/MultiStark/Modules/` (`StarkVerifier.lean`, `Pcs.lean`,
`Transcript.lean`, `ProofDeserialize.lean`, `Aggregation.lean`). The soundness theorems the
recursion statements cite are about CertiFRI's pinned byte-level verifier
`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`. `docs/recursion-soundness.md` §8 lists the
runnable checks (`WireBridge.MirrorRunnableFull`) that the bridge
`verifyBatchBytesPinned_of_mirrorRunnable` needs beyond mirror acceptance, and says that some of
them are not made by the deployed circuit. This note takes each such check, says what the deployed
circuit does instead, whether a proof the circuit accepts can fail it, and whether CertiFRI's
soundness argument needs it.

Line numbers refer to the files at this commit; CertiFRI paths are those of the pinned packages
`.lake/packages/certifri` and `.lake/packages/certifri-proofs`. "Proved" means a Lean theorem without `sorry` or
extra axioms (`propext`, `Classical.choice`, `Quot.sound` only). "Argument" means a precise
reason given here, not checked by Lean.

## Summary

The table separates proved implications from arguments about differences in
acceptance. These arguments do not establish a reduction for every accepted proof.

**Release `0.5.0` live verifier & refinement status:**
- `ix verify` now runs `OuterCompact.outerAcceptsStrict` (`rejectInactivePreprocessed := true`)
  and `OuterCompact.outerClaimOkTiling2Checked` (development `1..=8`-hop `lean-tiling2-v1` via `--outer-vk`,
  `--outer-vk-digest`, `--outer-meta`, `--outer-meta-digest`) live in Lean (`Ix/Cli/BatchVerifierLean.lean`), alongside
  CertiFRI pinned at `d2ea2677`.
- Direct source refinements of all three narrow outer shrinker circuits
  (`MultiStark.StarkShrinkNarrow.{recursionProgram,compressWrapProgram,FixedHopKey.program}`) to
  the lenient (`verifyMultiStarkProofPureF`) and strict fuel-64 (`verifyMultiStarkProofPure` /
  `CompressWrapPure.verifyRootBytes`) mirrors are proved in
  `IxCCAiur/IxCCAiur/Compression/Refine/Outer/StarkShrinkNarrow{,CompressWrap,FixedHop}Refines.lean` and
  recorded in the [compiled theorem closure manifest](../Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt).
  The strict results retain their fuel and layout conditions. The one-hop
  `compiled-trace-v1` configurations have release pins. The narrow multi-hop path
  needs a separate key bundle and has no committed shrinker pins.
- Rows 7, 8, and 10 below (`proofLayoutOk`, `pcsLayoutOk`, `inputLayoutOk`) are closed as derived
  facts of mirror acceptance and key checks (see [Rows 7, 8 and 10 closed](#rows-7-8-and-10-closed)).

Three remaining structural differences between the deployed circuit and CertiFRI's strict verifier
stay explicitly documented:

* **Closed by a proved lemma under the deployed consumers' own checks.** CertiFRI's claims bound
  (`preambleClaimsOk`): every deployed consumer pins at most one claim per child batch, and then
  the bound follows from mirror acceptance, `decodeKey` and `keyOk`
  (`WireBridge.preambleClaimsOk_of_claimsAtMostOne`), except for the claim's length, which is a
  property of the key (row 2).
* **Closed by targeting CertiFRI's weak verifier.** The quotient-domain conjunct of
  `Stark.shapeOk` (row 4) is reachable (traces of `2^29` and `2^30` rows) but completeness-only:
  CertiFRI (`d2ea2677`) proves soundness and knowledge soundness for the pinned verifier without it
  (`Profile.verifyBytesPinnedWeak`), and the bridge reaches that verifier
  (`verifyBatchBytesPinnedWeak_of_strictDerived`). An extraction hypothesis stated with
  CertiFRI's weak acceptance holds for children with such traces.
* **Challenger buffer bounds & unbounded rejection-sampling loop (rows 11–12).** The deployed
  circuit enforces no explicit `< 2^40` stream-length cap (derived in `WireBridge.TranscriptBuffers`
  for strict compiler-facing entries) and uses an unbounded `Transcript::ch_sample_field`
  rejection loop (`OuterMirrorLenientHolds`), whereas CertiFRI caps rejection sampling at `256`
  words (`SampleBound 256` / mirror `SampleBound 64`, per-draw failure `≤ 2^-8192` / `2^-2048` in
  the ROM).

## The table

| # | Difference (CertiFRI check) | Deployed behaviour | Reachable? | Soundness-relevant? | Evidence | Fix for the compiled mirror |
|---|---|---|---|---|---|---|
| 1 | At most one claim per shard (`preambleClaimsOk`, `Admissible.preambleCoveredOk` with `bounds.claims = 1`) | No per-shard bound: `claims_acc` folds every claim of a header (`StarkVerifier.lean:478-485`); the batch's claims are the concatenation of the headers' claims (`batch_claims`, `:1358-1365`) and must equal the claims bytes (`verify_batch_at`, `:1392-1398`) | For a batch alone, yes (`WireBridge.preambleCoveredOk_two_claims`). Not under a deployed consumer: the aggregator takes exactly one claim per child (`aggr_only_claim`, `Aggregation.lean:677-681`), and the root's claims bytes are bound by digest (`CompressWrap.lean:24-38`, `Recursion.lean:27`, `:31`) to the one-claim serialization `ix verify` computes (`Ix/Cli/FormalAggregate.lean:68`, `:137`) | Only for the size of the error term, not for which statement is proved: the shard a claim sits in does not enter the check (one global LogUp sum, `verify_shards` `StarkVerifier.lean:1324-1337`, `:1388`), and every claim is in the claims bytes. In CertiFRI `B.claims` enters only the item counts of the numeric bounds (`itemBound`, `rowItemBound`, `boundsMax`, `CertiFri/Stark/Admissible.lean:202-251`) | **Proved**: `WireBridge.preambleClaimsOk_of_claimsAtMostOne` (`IxCCAiur/IxCCAiur/Compression/WireBridge/StrictEntry.lean`): mirror acceptance, `decodeKey kb = some k`, `keyOk k` and claims bytes holding no claim or one claim no longer than the key's longest lookup message give `preambleClaimsOk k a.batch.preamble` | `claimsAtMostOneOk` (same file), checked in `verifyRootBytesStrict` |
| 2 | Claim length `≤ max 3 (maxLookupLen k)` (same check) | No bound: `fingerprint_vals` reads any length (`StarkVerifier.lean:469-476`); the aggregator fixes the child claim's length to `10` (IxVM) or `18` (aggregation) (`Aggregation.lean:719`, `:725`) | Only if the key's longest lookup message is shorter than the claim the consumer pins, a property of the pinned key | No, if the key has a lookup message at least as long as the claim: an Aiur claim is a function-channel message that the entry function's circuit provides, so the honest key has such a lookup. A claim longer than every provided message balances only by a collision of fingerprints (Schwartz–Zippel in the fingerprint challenge, degree the claim length) | **Executed per key**: `KeyBounds.claimLenOk` (`Ix/Cert/MultiStark/KeyBoundsCore.lean`, spec `claimLenOk_spec`); `key-parity bounds` (compiled) finds `maxLookupLen 163` on the IxVM, verifier and aggregation keys computed from the sources, so `claimLenOk` holds at `10` and `18` | Closed for those keys by the per-key check; `claimsAtMostOneOk` in the strict entries checks the same length against `messageLenMax` (`= max 3 (maxLookupLen k)`, `messageLenMax_eq_maxLookupLen`) |
| 3 | At most `2^16` shards, `2 · 2^16` messages of at most `max 3 (maxLookupLen k)` words (rest of the same check) | `assert_shard_count_ok` (`StarkVerifier.lean:682-690`, `1 ≤ n ≤ 2^16`); `assert_closure_pairs_n` (`:1049-1081`, fewer than `2^16` pairs of 3-word messages) | No | — | **Proved**, as part of `preambleClaimsOk_of_claimsAtMostOne` (from `verifyBatchWithFloor_parts`, `assertClosurePairs_len`, `assertClosurePairs_args`) | none |
| 4 | Quotient domain `k + log₂ qd ≤ maxLogDegree = 32 − logBlowup` per active circuit (`Stark.shapeOk`, `CertiFri/Stark/Verifier.lean:161`) | Only `k < 32` (`StarkVerifier.lean:427`), `k ≤ 32` (`log_degree_ok`, `:656-664`), and `k + logBlowup ≤ log_gmax ≤ 32` (`heights_fit`, `Pcs.lean:388-394`, `:987-988`); the batch row bound is `2^39` (`at_most_row_bound`, `StarkVerifier.lean:861-865`) | Yes, for traces of `2^29` and `2^30` rows on the source keys (`logBlowup 2`, largest quotient degree `4`) | **Completeness-only.** CertiFRI 04ebc3a proves the pinned soundness and knowledge-soundness theorems, with the same bounds and conclusions, for `Profile.verifyBytesPinnedWeak` (`shapeOkWeak`: `k ≤ maxLogDegree` in place of the quotient-domain bound; `CertiFriProofs/P3/VerifyBytesPinnedWeak.lean`, `VerifyBytesPinnedWeakExtract.lean`) | **Proved**: `WireBridge.verifyBatchBytesPinnedWeak_of_strictDerived` (`StrictDerived.lean`): the strict entry with the weak shape check (`verifyRootBytesStrictDerivedWeak`) gives `Pinned.verifyBatchBytesPinnedWeak` under `decodeKey`, `keyOk` and `programKeyBoundsOk`; the bridge is proved for `shapeOkWith qlog`, every `qlog` | Closed: target the weak verifier; no circuit change needed |
| 5 | The other conjuncts of `Stark.shapeOk` | Enforced: one bit per circuit (`StarkVerifier.lean:1277-1278`), an active circuit (`:1273`, `:1281`), one log-degree, row group and accumulator per active circuit (`:1274-1276`, `:1281`, `:1287`), widths of the opened rows (`:441-446`, quotient `:459-461`), fixed height (`:450`), every circuit with a fixed trace active (`select_active_circuits` `:504`, `select_active_prep` `:516`), no fixed rows left over (`ood_loop` `:416-420`); the commitment/fixed-circuit correspondence is a key property (`readSystem`'s `trailerOk`, `keyOk`) | No | — | The circuit checks are cited; `WireBridge.Canonical` proves the fixed-round part for the mirror (`oodLoop_eq_zero_of_ranked`); the full conjunct is not derived in Lean | Restate each as a mirror-side check and derive `Stark.shapeOk` from it and the decoder relation |
| 6 | Tensor challenge cap `kCol + kOpen ≤ 32`, `logMaxHeight ≤ 32` (`tensorCapOk`, `CertiFri/Stark/Verifier.lean:487-492`) | Counts computed and used without a cap (`Pcs.lean:963-977`); `log_gmax ≤ 32` (`:987`). On the aggregation key: widest matrix `821`, `97` circuits, `10 + 10` challenges | Only through the key: `kCol` is `tensorNumChallenges` of the widest opened row, whose widths are pinned to the key's (row 5), and `kOpen` of the openings per height, at most `5 + pinning + 2 + pinning` per active circuit (`openings_at_height`, `Pcs.lean:188-212`) | CertiFRI uses the cap for its tensor-batching proximity bound (`tensor_le_of_tensorCapOk`, `Proofs/CertiFriProofs/P3/ByteQueries.lean:1013`). It is a key property | **Proved**: `KeyBounds.tensorCapOk_of_keyOk` (`Ix/Cert/MultiStark/KeyBounds.lean`): a shard passing `Stark.shapeOk` with claimed values at `z₀` of its bitmap's layout, under an admissible system passing the per-key `tensorKeyOk` (widest matrix and `9` openings per circuit within `32` challenges; `maxLogDegree + logBlowup ≤ 32`), passes `tensorCapOk`. `ix verify`'s key check runs `tensorKeyOk` (`FixedTables.programKeyBoundsOk` in `programKeyCheck`, spec `programKeyCheck_bounds`). `WireBridge.verifyBatchBytesPinned_of_strictKeyed` drops the per-shard cap from the strict entry | Closed: per-key check |
| 7 | One input batch per commitment and one row per matrix at every query (`proofLayoutOk`, `WireBridge/ClaimsLayout.lean:33`) | Enforced on the circuit's own decoded proof: `3 + prep_count` input openings (`Pcs.lean:951`); rows walked in lockstep with the matrices (§8, `inputWidthsOk`) | No proof the circuit accepts fails it unless the mirror and CertiFRI decode the opening proof differently; they are related field by field (`FriRel`, `PinnedBatchRel`) | — | Argument from `FriRel` and `inputWidthsOk`; the composition is not proved | Derive from `FriRel`, `shardMirrorShapeOk` and the input-opening count |
| 8 | Transcript layout of the claimed values and the two tensor counts (`pcsLayoutOk`, `WireBridge/PcsRun.lean:59`) | The circuit absorbs every opened value it later reads, stage 1 (with the values at `z₀` appended), stage 2, quotient and fixed, before sampling any tensor challenge (`Pcs.lean:937-958`, then `:974-975`); it computes `max_w` and `max_open` from those rows (`:963-971`). A weight list that runs out makes a pattern match fail (`bucket_update_*`, `Pcs.lean:440-513`; `ro_fold_*`, `:287ff`), so an undercount rejects, never leaves a value unweighted | Only if the two orders or counts differ on some shape; both are deterministic functions of the decoded proof, equal on the three fixtures | No for the circuit: every value the PCS check reads is bound by the transcript before the challenges, and the shape that fixes the concatenation is absorbed earlier (headers: active bits and log-degrees, `header_onto`, `StarkVerifier.lean:541-549`). A disagreement would make CertiFRI's challenges differ (a completeness gap of CertiFRI against the circuit) | Argument; fixtures by evaluation (`MirrorFixture`, `#guard`) | Prove the identity of the absorbed bytes and the counts from the decoders |
| 9 | The fixed batch has a matrix (`inputLayoutOk`, `batchDims … size ≠ 0`, `WireBridge/PcsInput.lean:217`) | A key with a fixed commitment has a circuit with a fixed trace (`readSystem`'s `trailerOk`); every such circuit is active (`StarkVerifier.lean:504`, `:516`); `ood_loop` reads one fixed row group for it (`:386-402`) | No | The empty batch would leave the fixed commitment unopened; it cannot occur in an accepted shard | **Proved** for the mirror: `WireBridge.oodLoop_eq_zero_of_ranked` and `verifyRootBytesWithFloor_canonical` (`WireBridge/Canonical.lean`). The PCS-arguments-level statement in §8 ("the mirror accepts an empty fixed batch") holds for `pcsFriVerify` alone, not for the shard verifier | none |
| 10 | The rest of `inputLayoutOk`: CertiFRI's commitments are the mirror's caps, the heights and the tallest height agree, opened rows have the matrices' widths, `8 · Σ widths ≤ 1024 · 2^64` | Caps from the key and the proof (`opt_commit_cap`, `StarkVerifier.lean:103`, `:1288`); heights from the log-degrees (`heights_all`, `heights_prep`, `Pcs.lean:996`, `:1008-1011`); widths pinned (row 5); row sizes bounded by the key's widths (at most `96` for a quotient row) | No proof the circuit accepts fails it unless the decoders disagree (as row 7) | — | Argument; not proved | Derive from `PinnedBatchRel`, `SysKeyRel` and the width checks |
| 11 | The four challenger buffers at most `1024 · 2^64` bytes (`RunnableChecks.firstSize`, `pinnedSize`, `bufSize`; `pcsBufferOk`) | Not checked; the buffers are byte lists built in circuit (`Transcript.lean`) | Argument that it is not: each buffer is a linear function of the decoded byte lengths, and every byte the circuit absorbs is a list cell of its execution; with at most `2^32` rows per committed trace (Goldilocks two-adicity) and a fixed number of traces, a buffer of `2^74` bytes cannot occur. This assumes one list cell per memory-table row | No: the bound only keeps BLAKE3's block counter in range in CertiFRI's transcript model | Argument. Not derivable at the mirror level: the pure mirror reads byte lists of any length, so a bound needs either a circuit assertion or a model of the circuit's trace heights | The strict Lean entries check all four bounds. The compiler-facing entries in `VerifierEntries` enforce canonical bytes and lengths below `2^40` on the key, claims, and proof streams. `WireBridge.TranscriptBuffers` proves all four bounds for a full decoded batch under the listed shape and tensor assumptions. `rangeSizes_of_streamsFit` treats separate preamble and shard-proof streams for pinned range leaves. |
| 12 | Rejection sampling stops after 256 rejected words (CertiFRI) / 64 (mirror) | No fuel: `ch_sample_field` resamples until a canonical word (`Transcript.lean:42-48`) | Only when a FS output has at least 64 (mirror) or 256 (CertiFRI) consecutive non-canonical words; each word is non-canonical with probability `(2^32 − 1)/2^64 < 2^-32` under a random oracle, so at most `Q · 2^-2048` (resp. `Q · 2^-8192`) over `Q` oracle queries | No: a resampled value is still the hash output's first canonical word, so the challenge distribution is the same as CertiFRI's on the event it covers | Argument (`docs/recursion-soundness.md` §8, "Sampling fuel") | Cap at 256 rejections in circuit to match CertiFRI exactly, or leave it: the event is negligible |
| 13 | `zetaOk`, `pinningPointOk`, `shardMirrorShapeOk`, `witnessBytesOk`, `openedBytesOk` | Enforced: `ζ ≠ 0` and nonzero vanishing (`StarkVerifier.lean:1298`, `:147-157`); `z₀` off every trace domain and committed coset (`:1203-1219`, `:1305`); widths, depth, constant final polynomial, binary schedule (`Pcs.lean:950-954`, `:987-1011`, `StarkVerifier.lean:1228-1230`); bytes of words (`read_u64_at`, `ProofDeserialize.lean:113-119`) | No | — | Citations; §8 | Add each to the mirror as a check (`ShapeChecks.lean` states the shape checks) |

## Attack search

Each candidate below was traced to a check that stops it.

* **Unbound claimed values.** If the circuit sampled too few tensor weights (a smaller `max_w` or
  `max_open` than CertiFRI's), some column or opening could carry no weight and its claimed value
  would be free. It cannot: the weights are consumed by destructuring a list
  (`let &Lists::Node::Cons(w, wr) = col_ws`, `Pcs.lean:287ff`; `open_ws` in `bucket_update_*`,
  `:440-513`), so running out fails the circuit.
* **Claims outside the statement.** Extra claims in a shard are still in the claims bytes
  (`batch_claims` and `assert_same_claims`, `StarkVerifier.lean:1358-1398`), which the consumer
  pins: one claim in the aggregator (`Aggregation.lean:677-681`), the digest of one serialized
  claim at the root.
* **Fixed columns not opened against the key's commitment.** An inactive circuit with a fixed
  trace is rejected (`StarkVerifier.lean:504`, `:516`), and a key with a fixed commitment has a
  fixed circuit, so the fixed batch is opened whenever the key commits to one (row 9).
* **Transcript ambiguity.** Counts precede every variable-length list absorbed
  (`claims_onto`, `messages_onto`, `header_onto`, `StarkVerifier.lean:525-570`).

## What the compiled mirror must add

`WireBridge.verifyRootBytesStrict` (`IxCCAiur/IxCCAiur/Compression/WireBridge/StrictEntry.lean`) is the
target. It is the mirror's root verifier, `claimsAtMostOneOk` on the mirror's own decoded claims
and key, and the remaining runnable checks (`restRunnableB`: `MirrorFixture.fullAtB` without the
claims bound). `verifyBatchBytesPinned_of_strict` proves that its acceptance, with
`decodeKey kb = some k` and `Pinned.keyOk k`, gives `Pinned.verifyBatchBytesPinned kb cb pb =
true`. It accepts the three fixtures and rejects a changed claimed value (`#guard`).

`restRunnableB` still evaluates CertiFRI's decoder. For a compiled program each of its conjuncts
must become a check on the mirror's objects with a lemma back to CertiFRI's, in this order of
work:

1. row 4: none; the bridge targets CertiFRI's weak verifier, whose shape check is the bound the
   circuit makes (`verifyBatchBytesPinnedWeak_of_strictDerived`);
2. rows 2 and 6: key-level checks at admission, run once per pinned key;
3. rows 5 and 13: restate the checks the circuit already makes in the mirror (`ShapeChecks.lean`
   has the shape checks) and derive `Stark.shapeOk`, `zetaOk`, `pinningPointOk`;
4. rows 7, 8 and 10: prove the decoder identities from `PinnedBatchRel`, `SysKeyRel` and `FriRel`;
5. row 11: a stream-length assertion, or the trace-height argument as a lemma;
6. row 12: a 256-rejection cap in `ch_sample_field`, if exact agreement with CertiFRI is wanted.

After 1–5, "strict mirror accepts ⇒ `verifyBatchBytesPinned` accepts" needs only `decodeKey` and
`keyOk`, and an honest-style child accepted by the circuit is accepted by CertiFRI except on the
negligible sampling event of row 12.

## Status after the per-key checks

`WireBridge.verifyBatchBytesPinned_of_strictKeyed` (`IxCCAiur/IxCCAiur/Compression/WireBridge/StrictKeyed.lean`)
takes, beyond acceptance of `verifyRootBytesStrictKeyed`, only key-level hypotheses: `decodeKey`,
`Pinned.keyOk` and `FixedTables.programKeyBoundsOk`, which `ix verify`'s key check runs (it is part
of `programKeyCheck`). Rows 1, 3, 6 and 9 are derived facts; row 2 is a per-key check that holds on
the source keys. The per-proof conditions that remain in `verifyRootBytesStrictKeyed`, against
what the deployed circuit does:

| Remaining per-proof condition | Deployed circuit | What closes it |
|---|---|---|
| `claimsAtMostOneOk` | performs the equivalent in every consumer (one claim of `10` or `18` words) plus `maxLookupLen ≥ 18` per key | a lemma from the consumer's claim check; not written |
| `Stark.shapeOk`, quotient-domain conjunct (row 4) | does not check it for `k ∈ {29, 30}` | closed: the weak strict entry checks `shapeOkWeak`, and CertiFRI's soundness holds for the weak verifier |
| `Stark.shapeOk`, other conjuncts; `zetaOk`, `pinningPointOk`, `shardMirrorShapeOk`, `witnessBytesOk`, `openedBytesOk` (rows 5, 13) | performs them | mirror-side checks and lemmas back to CertiFRI; not written |
| `proofLayoutOk`, `pcsLayoutOk`, `inputLayoutOk` (rows 7, 8, 10) | performs the layout on its own decoded proof | decoder identities; not proved. `WireBridge.Canonical.queryLoop_len` already gives one row per active circuit (trace batches) and per fixed height (fixed batch) at every query, the mirror half of `proofLayoutOk` |
| four challenger-buffer bounds (row 11) | **lacks** them | circuit assertion on the stream length |

So the deployed circuit lacks exactly one thing the bridge needs: a bound on the transcript
buffers. (The quotient-domain comparison is not needed once the bridge targets CertiFRI's weak
verifier.) Everything else it
performs, and the gap to CertiFRI there is unproved decoder bookkeeping, not a missing check.

The keys `Ix.FormalKeyLean.formalKey` computes from the sources and the keys the Rust build
exports (`formal-keys --export`) are byte-equal for the IxVM, verifier and aggregation programs,
and so are their fixed sources; `tools/formal-aiur.keys` pins these keys. On them, compiled
(`key-parity keycheck`): `programKeyCheckCore` (CertiFRI's `keyChecksPinnedImported .binary … false
true` with the fixed root recomputed from the program's fixed tables) is `true` in about 6 s per
key, `programKeyBoundsOk` is `true`, and `claimLenOk` holds at `10` (IxVM) and `18`
(aggregation). `ix verify` runs all three as `ConsumerKeyCheck.consumerKeyCheck`, with the claim
length of the consumer.

## Row 11. Challenger buffer bounds

`VerifierEntries.verifyRecursive` and `verifyAggregation` check the private key, claims,
and proof streams that enter batch verification. Each stream must contain canonical
bytes and have length below `2^40`. The aggregation entry also checks the range-key,
preamble and shard-proof streams separately.

For full batches, `WireBridge.TranscriptBuffers` derives the four model bounds from
the actual bincode decodes. `firstSize_of_streamsFit` covers the initialization
message, `pinnedSize_of_streamsFit` the values opened at the pinning point, and
`shardSize_of_streamsFit` the per-shard commitment and accumulators.
`pcsBufferOk_of_streamsFit` additionally uses the existing proof shape, fixed-trace,
pin width and tensor checks to bound the openings, final polynomial and folding rounds.
Each conclusion bounds the corresponding buffer by `1024 · 2^64` bytes.
For pinned range leaves, `rangeSizes_of_streamsFit` charges each buffer to the bytes
of the corresponding stream at the global shard index. `rangeWire_of_leaf` extracts
the typed values and complete consumption from an accepted shape-10 invocation.
The mirror's header and shard canonicality checks remain hypotheses. A production
compiled entry must implement the same input guards.

## Rows 7, 8 and 10 closed

The three layout identities are derived facts of the mirror's acceptance and the key checks,
given CertiFRI's shape check of the shard (a check the deployed circuit performs, row 5):

* `proofLayoutOk_of_root` (`IxCCAiur/IxCCAiur/Compression/WireBridge/ProofLayoutDerived.lean`);
* `pcsLayoutOk_shardClaims` (`PcsLayoutDerived.lean`): the mirror absorbs CertiFRI's claimed
  values byte for byte in CertiFRI's order, and its tensor counts are CertiFRI's;
* `inputLayoutOk_of_root` (`InputLayoutDerived.lean`), which also takes `shardMirrorShapeOk` and
  `pcsBufferOk`; the row-size bound comes from the transcript bound.

No counterexample exists to any of them. `WireBridge.verifyRootBytesStrictDerived`
(`StrictDerived.lean`) drops the three from the per-shard checks;
`verifyBatchBytesPinned_of_strictDerived` needs only `decodeKey`, `keyOk` and
`programKeyBoundsOk`. The per-proof checks it still makes are `claimsAtMostOneOk`, the buffer
bounds (row 11, which the deployed circuit lacks), `Stark.shapeOk`, `zetaOk`, `pinningPointOk`,
`shardMirrorShapeOk` and the byte checks. Its weak form `verifyRootBytesStrictDerivedWeak` checks
`Stark.shapeOkWeak` in place of `Stark.shapeOk` and gives `Pinned.verifyBatchBytesPinnedWeak`
(`verifyBatchBytesPinnedWeak_of_strictDerived`); its per-proof checks are then exactly those the
deployed circuit makes, and the buffer bounds.

## A child the aggregator accepts

`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted` (`ChildWeak.lean`): the aggregator's
child check (`aggrVerifyChildBytes`, i.e. `RunChain.ChildAcceptedInCircuit` unfolded) and its
one-claim check of `len` words, with `decodeKey`, `keyOk`, `programKeyBoundsOk` and
`claimLenOk k len` on the key and `restDerivedBQ (fun _ => 0)` (the per-shard checks the deployed
circuit makes, and the buffer bounds), give `Pinned.verifyBatchBytesPinnedWeak`.
`claimsAtMostOneOk_of_onlyClaim` (`ConsumerClaims.lean`) derives the strict entry's claims
condition from the one-claim check and `claimLenOk`.
