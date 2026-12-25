import IxCCAiur.Compression.Oracle.Wb.OuterHopMultiG
import IxCCAiur.Compression.Oracle.Wb.FixedChildDomainG
import IxCCAiur.Compression.WireBridge.OuterHopAccept
import IxCCAiur.Compression.WireBridge.OuterHopWeak
import IxCCAiur.Compression.WireBridge.OuterHopWireBridge
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeak

/-! # Oracle-Parametric Outer-Hop Acceptance, Weak Bridge, and Multi-Arity Wire Bridge (`WireBridgeG.OuterHopWeak`)

Lifts every `.v6Batch`-oracle-touching declaration across `WireBridge.OuterHopAccept`,
`WireBridge.OuterHopWeak`, and `WireBridge.OuterHopWireBridge` from concrete Protocol `v6` keyed
BLAKE3 to an arbitrary keyed byte oracle `G : CompressWrapPureG.ByteOracleFn`
(`Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`), targeting
`Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOfWith qlog G`, `Profile.verifyBytesPinnedWeakOf G`, and
`Profile.verifyBytesPinnedOf G`. Unkeyed outer `blake3HashBytes` and `computeStatementDigest`
checks remain concrete.

## Reuse and Boundary

All hash-free definitions and lemmas are reused directly from `WireBridge.*` without duplication:
* `WireBridge.OuterHopBudget` (via `OuterHopAccept`): `outerSegProfile`, `outerSegProfileBalanced`,
  `outerTiling2Profile`, `outerTiling2ProfileBalanced`, `outerSegBounds`, `outerTiling2BoundsAt`,
  `outerRowsBudget`, `rowsBudgetOfPreset`, `outerRowBudgetOk_bridge`,
  `stage1Pinning_of_toPinnedSystem`, `mirror_pinning_of_toPinnedSystem`, and related profile lemmas.
* `WireBridge.OuterHopWeak`: `OuterQuotientDomainOk`, `shapeOkWith_of_weak`, `shapeOkWeak_of_with`,
  `shapeOk_of_weak`, `commitStepListLen_le_sum_arities`, and `OuterPcsMirrorShape`.
* `WireBridge.OuterHopWireBridge`: `profile_multiArity_eq_of_fri`, `batchCanonicalScheduleOk`,
  `batchCanonicalScheduleOk_iff`, `shardCanonicalScheduleOk_of_batch`, and
  `rootCanonicalScheduleOk`.
* `WireBridge.ChildWeak`: only the hash-free `private` helper lemmas via `open private`.

Oracle-parametric lemmas are reused directly from `WireBridgeG` (`AcceptG`, `CoreSpec`, `Struct`,
`EntryBuffers`, `OuterHopMulti`, `FixedChild`, and `TranscriptG`). Every `G`-parametric declaration
takes `(G : ByteOracleFn)` as its explicit first parameter, with zero section `variable`s.

## Contents

1. **Outer-hop pinned byte-level acceptance (`WireBridge.OuterHopAccept`):** entry-point
   equivalences (`verifyRootBytesG_of_core`, `verifyBatchBytesCoreG_of_root`), `Pinned.keyOk`-free
   residual/alignment/key-circuit lemmas (`residual_of_root_outerG`, `prepAligned_of_root_outerG`,
   `keyCircuits_of_root_outerG`), pre-PCS and PCS obligation bundles (`OuterShardPrePcsQG`,
   `OuterShardPcsOkG`, `OuterBatchPrePcsQG`, `OuterBatchPcsOkG`, `outerBatchPcsOkG_multiArity`,
   `OuterBatchPrePcsG`), and general/profile-specialized acceptance theorems
   (`verifyBatchPinnedOfWith_of_root_outerG`, `verifyBytesPinnedOfWith_of_root_outerG`,
   `verifyBytesPinnedOf_of_root_outerG`, `verifyBytesPinnedOfWith_of_root_presetG`, and the `seg`,
   `segBalanced`, `tiling2`, `tiling2Balanced` variants).
2. **Outer-hop mirror-to-pinned weak bridge (`WireBridge.OuterHopWeak`):**
   `shapeOkWeak_of_verifyShard_outerG`, `verifyCommitMultiG_steps_spec`,
   `outerPcsMirrorShape_of_verifyShardG`, `OuterShardFactsG`, `OuterShardFactsG.toWeak`,
   `outerPrePcs_and_facts_of_root_streamsFitG`, `outerPrePcs_and_facts_of_rootG`,
   `outerQuotientDomainOk_weak_of_rootG`, and the callback-parametric `verifyBytesPinned*Of_of_*G`
   bridges for general roots, `outerSegProfile`, `outerTiling2Profile`, `verifyBatchBytesCoreG 1`,
   and `verifyMultiStarkProofPureG`.
3. **Closed multi-arity outer-hop wire bridge (`WireBridge.OuterHopWireBridge`):**
   `inputLayoutOk_of_outerShardFactsG`, `verifyClaimsFromTensorMultiArity_of_outerShardFactsG`,
   `outerShardPcsOkG_of_facts`, and all 21 closed multi-arity entry-point theorems
   (`verifyBytesPinned{OfWith,WeakOf,Of}_of_outerRoot_multiG`, `_seg_`, `_segBalanced_`,
   `_tiling2_`, `_tiling2Balanced_`, `_of_outerCore_multiG`, and
   `_of_outerRecursionEntry_multiG`), keeping `rootCanonicalScheduleOk kb pb = true` explicit.
4. **`keyedDigest` recovery checks and inline `#print axioms` guards.**
-/

set_option autoImplicit false

namespace WireBridgeG.OuterHopWeak

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG RecursionEntryPure WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Ix.Cert.MultiStark

open private WireBridge.cw_readBatchProof_bytesOk WireBridge.cw_toPinnedSystem_maxLogDegree
  WireBridge.cw_toPinnedSystem_prepCommit_isNone WireBridge.cw_ite_one_nat
  WireBridge.cw_oodLoop_lengths WireBridge.cw_oodLoop_openedWidths
  WireBridge.cw_rankedCount_eq_filter_isSome WireBridge.cw_rowsOk_of_extListListRel_two
  WireBridge.cw_prepRows_extRel_ranked WireBridge.cw_oodLoop_shapeAt
  WireBridge.cw_natInList_of_mem' WireBridge.cw_openedRoundLen_eq'
  WireBridge.cw_mem_zipIdx_spec WireBridge.CwOpened3Widths
  WireBridge.cw_appendPinRows_opened3Widths WireBridge.cw_queryLoop_rowWidths
  WireBridge.cw_queryLoop_logGmax_mem WireBridge.cw_pinningPointOk_of_pinnedOpenings
  WireBridge.cw_streamsFit_nil_of_sizeLt WireBridge.cw_bitListListLen_dropIndexBits'
  from IxCCAiur.Compression.WireBridge.ChildWeak

/-! ## Section 1: Outer-Hop Pinned Byte-Level Acceptance (`WireBridge.OuterHopAccept`) -/

/-- An accepting run of `verifyBatchBytesCoreG G` is an accepting run of
`verifyRootBytesWithFloorG G` with zero reserved words and the concrete statement digest of `kb`
and `cb` (lifts `WireBridge.verifyRootBytes_of_core`). -/
theorem verifyRootBytesG_of_core (G : ByteOracleFn) {ef : Nat} {kb cb pb : ByteList}
    (h : verifyBatchBytesCoreG G ef kb cb pb = 1) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 :=
  CoreSpec.verifyRootBytesG_of_core G h

/-- Any accepting run of `verifyRootBytesWithFloorG G` accepts `verifyBatchBytesCoreG G`
(lifts `WireBridge.verifyBatchBytesCore_of_root`). -/
theorem verifyBatchBytesCoreG_of_root (G : ByteOracleFn)
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (h : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    verifyBatchBytesCoreG G ef kb cb pb = 1 :=
  CoreSpec.verifyBatchBytesCoreG_of_root G h

/-- Residual sum vanishes for any accepted root batch under oracle `G` with
`k.toPinnedSystem = some S`, without requiring `Pinned.keyOk`
(lifts `WireBridge.residual_of_root_outer`). -/
theorem residual_of_root_outerG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S)
    (hfirst : ((AcceptG.challenger3V6BatchOf G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((AcceptG.challenger3V6BatchOf G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64) :
    (a.batch.proofs.foldl (fun total proof => total + residual proof)
      (messagesAccumulator (lcOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.1
        (msgsOf a)).2 == 0) = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  have htot := verifyBatchWithFloorG_total G hvb
  obtain ⟨-, -, -, hbch, hmacc, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hmacc hshs hbch htot
  obtain ⟨-, hlch, hfch, -⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch
  have hm := (messagesAcc_bridge hlch hfch hrelB.1.2.1 hmacc).2
  have hsum := verifyShardsG_lastAcc G _ _ _ _ _ _ _ _ _ a.batch.proofs.toList _ hrelB.1.2.2 hm.symm
    hshs
  rw [(toF3_eq_zero_iff _).mpr htot, Array.foldl_toList] at hsum
  rw [GoldilocksExt3.beq_iff_toModel, GoldilocksExt3.toModel_zero]
  exact hsum.symm

/-- Fixed-row alignment `PrepAligned` for every shard of an accepted root batch under oracle `G`
with `k.toPinnedSystem = some S`, without requiring `Pinned.keyOk`
(lifts `WireBridge.prepAligned_of_root_outer`). -/
theorem prepAligned_of_root_outerG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      PrepAligned (readSystem (ofBytes kb.data.toList)).val S p P := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have hidx : LRel IdxRel (optIdxListToList (readSystem (ofBytes kb.data.toList)).val.prepIndices)
      S.preprocessedIndices.toList := by
    rw [(toPinnedSystem_fields hS).2]; exact hrel.2.2.2
  intro i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP'] at hP1; cases hP1
  exact prepAligned_of_parts hrank hidx (verifyShardG_ood G hok).2.1 hPrel.1
    hPrel.2.2.2.2.2.2.2.2.1

/-- Key-circuit shape bounds extracted from `decodeKey` and the mirror's production security floor
under oracle `G`, without requiring `Pinned.keyOk`
(lifts `WireBridge.keyCircuits_of_root_outer`). -/
theorem keyCircuits_of_root_outerG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) :
    ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33 := by
  obtain ⟨hrel, -, -, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  exact keyCircuits_of_check (decodeKey_check hk)
    (OuterHopMulti.verifyBatchG_keyLogBlowup_le G hrel hvb).1

/-- Per-shard obligations prior to the PCS tensor check under oracle `G`
(lifts `WireBridge.OuterShardPrePcsQ`). -/
structure OuterShardPrePcsQG (G : ByteOracleFn) (qlog : Circuit Goldilocks → Nat)
    (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : ((AcceptG.challenger3V6BatchOf G).observeAll
    ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true

/-- Per-shard PCS tensor acceptance under oracle `G` for `verifyClaimsFromTensorMultiArity`
(when `ma = true`) or `verifyClaimsFromTensor` (when `ma = false`)
(lifts `WireBridge.OuterShardPcsOk`). -/
def OuterShardPcsOkG (G : ByteOracleFn) (ma : Bool) (sys : System Goldilocks Digest)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop :=
  (if ma then
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pinsA)
        P.openingProof
    else
      verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pinsA)
        P.openingProof)
    = true

/-- Batch-level pre-PCS obligations for an outer-hop pinned batch under oracle `G`
(lifts `WireBridge.OuterBatchPrePcsQ`). -/
structure OuterBatchPrePcsQG (G : ByteOracleFn) (qlog : Circuit Goldilocks → Nat)
    (k : Key) (sys : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Prop where
  firstSize : ((AcceptG.challenger3V6BatchOf G).observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((AcceptG.challenger3V6BatchOf G).observeAll (zOfG G (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    OuterShardPrePcsQG G qlog sys P (a.pinned.getD i #[])
      (zOfG G (v6BatchInit k) sys a).1 (lcOfG G (v6BatchInit k) sys a).2.2 i

/-- Batch-level PCS obligation across all shards under oracle `G`, dispatching on `ma`
(lifts `WireBridge.OuterBatchPcsOk`). -/
def OuterBatchPcsOkG (G : ByteOracleFn) (ma : Bool) (k : Key) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    OuterShardPcsOkG G ma sys P (a.pinned.getD i #[])
      (zOfG G (v6BatchInit k) sys a).1 (lcOfG G (v6BatchInit k) sys a).2.2 i

/-- Construct `OuterBatchPcsOkG G true` from a direct `verifyClaimsFromTensorMultiArity` lemma
under oracle `G` (lifts `WireBridge.outerBatchPcsOk_multiArity`). -/
theorem outerBatchPcsOkG_multiArity (G : ByteOracleFn) {k : Key} {sys : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (h : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k sys a i) P).state sys.fri
        (WireBridgeG.shardClaimsG G k sys a i P) P.openingProof = true) :
    OuterBatchPcsOkG G true k sys mb a :=
  fun i p P hp hP => by
    simpa [OuterShardPcsOkG, WireBridgeG.shardStateG, WireBridgeG.shardClaimsG] using h i p P hp hP

/-- `OuterBatchPrePcsQG` instantiated at the shipped `Stark.quotientLog`. -/
abbrev OuterBatchPrePcsG (G : ByteOracleFn) := OuterBatchPrePcsQG G Stark.quotientLog

/-- **CertiFRI's pinned batch verifier for an arbitrary profile `P`, `qlog`, and oracle `G`**,
without `Pinned.keyOk`, given `OuterBatchPrePcsQG` and `OuterBatchPcsOkG G P.multiArity`
(lifts `WireBridge.verifyBatchPinnedWith_of_root_outer`). -/
theorem verifyBatchPinnedOfWith_of_root_outerG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {a : PinnedBatch} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hob : OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : OuterBatchPcsOkG G P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    ByteOracle.verifyBatchPinnedOfWith qlog P.multiArity .v6Batch G (v6BatchInit k) S a = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨hn0, hn65, hplen, hbch, hmacc, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨hpins1, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hmacc hshs hbch
  obtain ⟨-, hlch, hfch, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hob.firstSize hob.pinnedSize hbch
  have hHlen : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := by
    rw [hrelB.1.1.length_eq, Array.length_toList]
  have hPlen : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hK := keyCircuits_of_root_outerG G hacc hk
  have hprepAll := prepAligned_of_root_outerG G hacc hk ha hS
  have hres := residual_of_root_outerG G hacc hk ha hS hob.firstSize hob.pinnedSize
  rw [profile_verifyBatchPinnedOfWith]
  refine verifyBatchPinnedOf_of_parts G _ _ _ _ ?_ ?_ ?_ ?_ ?_ hres
  · rw [← hHlen, ← shardHeaderListLen_eq]; exact hn0
  · rw [← hHlen, ← hPlen, ← shardHeaderListLen_eq, ← shardProofListLen_eq, hplen]
  · refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine Struct.verifyShardsWithFloorG_headers G _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _
      _ _ hne0
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShardG_ood G hok
    rw [hact]; exact hlen
  · exact (messagesAcc_bridge hlch hfch hrelB.1.2.1 hmacc).1
  · intro i H P' hH hP'
    have hH' : a.batch.preamble.headers.toList[i]? = some H := by rw [Array.getElem?_toList]; exact hH
    have hP'' : a.batch.proofs.toList[i]? = some P' := by rw [Array.getElem?_toList]; exact hP'
    obtain ⟨hiA, -⟩ := List.getElem?_eq_some_iff.mp hH'
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [hHlen]; simpa using hiA
    have hip : i < (shardProofListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := by
      rw [← shardProofListLen_eq, hplen, shardHeaderListLen_eq]; exact hih
    obtain ⟨H', hH1, hHrel⟩ := lrel_getElem_some hrelB.1.1 (List.getElem?_eq_getElem hih)
    obtain ⟨P'', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 (List.getElem?_eq_getElem hip)
    rw [hH'] at hH1; rw [hP''] at hP1; cases hH1; cases hP1
    have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih)
      (List.getElem?_eq_getElem hip)
    rw [Nat.zero_add] at hok
    have hpElem := List.getElem?_eq_getElem hip
    have hobi := hob.shards i _ _ hpElem hP'
    have hpcsi := hpcs i _ _ hpElem hP'
    have hprepi := hprepAll i _ _ hpElem hP'
    have hsh : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      omega
    exact shardOkPinned_of_verifyShardG G _ hrel hS hok hHrel hPrel hlch hfch hch hsh hobi.bufSize
      hK hprepi hobi.shape hobi.zeta hobi.pinPoint hobi.tensorCap hpcsi

/-- **General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyRootBytesWithFloorG G 1`**, at
an arbitrary pinned profile `P` satisfying `KeyChecks.pinnedGateOk P S = true` and
`P.statementChecks = false`, without requiring `Pinned.keyOk`
(lifts `WireBridge.verifyBytesPinnedWith_of_root_outer`). -/
theorem verifyBytesPinnedOfWith_of_root_outerG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPcsOkG G P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hgate
  obtain ⟨⟨hzk, hst1⟩, hfri⟩ := hgate
  obtain ⟨hrel, ⟨cs, hcs, hcrel⟩, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb hsame
  obtain ⟨hrows, hbud, hlog⟩ := Struct.verifyBatchG_rowChecks G hvb
  obtain ⟨hpairs, -⟩ := Struct.verifyBatchG_messageChecks G hvb
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  have hcl : Cryptix.CertiFRI.P3.batchClaims a.batch = cs := by
    refine batchClaims_eq hrelB.1.1 hcrel ?_
    rw [← verifyBatchWithFloorG_claims G hvb]
    exact (assertSameClaims_eq_one_iff _ _).mp hsame
  obtain ⟨input, lch, fch, z0, acc, hsh⟩ := verifyBatchWithFloorG_shards G hvb
  have hfix : Admissible.fixedActiveOk S a.batch.preamble = true :=
    Struct.fixedActiveOk_of_verifyShardsG G hrel hS hrelB.1.1 hsh
  have hpow : P.powWitnessesCanonical a.batch = true :=
    powWitnessesCanonical_of_powWitnessesOk hS hfri
      (powWitnessesOk_bridge hrel hrelB.1.2.2 (Struct.verifyBatchG_pow G hvb))
  have hrb : Admissible.rowBudgetOk S P.bounds a.batch.preamble = true := by
    refine outerRowBudgetOk_bridge hrel hS hrelB.1.1 hrows hbud hlog ?_ hBlookup
    rw [hrel.1.1, hrel.1.2.2.2.2.1]; exact hBrows
  have hpre : P.pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true,
      Bool.or_eq_true]
    exact ⟨⟨hcov a ha, Or.inr hfix, hpow⟩, hrb⟩
  have hcore := verifyBatchPinnedOfWith_of_root_outerG G (P := P) hacc hk ha hS (hob a ha)
    (hpcs a ha)
  unfold Profile.verifyBytesPinnedOfWith
  simp only [hzk, hst1, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hk, hS, hfri,
    ne_eq, not_true_eq_false, hcs, hdm, ha, hpre, hcore, carriesStatement, hcl, decide_true,
    Profile.statementAdmitted, hstmt, Bool.not_false, Bool.true_or, Bool.and_self]

/-- **Strong `Profile.verifyBytesPinnedOf G` from `verifyRootBytesWithFloorG G 1`** (at the shipped
`qlog = Stark.quotientLog`, lifting `WireBridge.verifyBytesPinned_of_root_outer`). -/
theorem verifyBytesPinnedOf_of_root_outerG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsG G k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPcsOkG G P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true := by
  rw [Profile.verifyBytesPinnedOf_eq_with]
  exact verifyBytesPinnedOfWith_of_root_outerG G (qlog := Stark.quotientLog) hacc hk hS hgate hstmt
    hBrows hBlookup hcov hob hpcs

/-- Preset-indexed variant of `verifyBytesPinnedOfWith_of_root_outerG` for
`pre ∈ {binary, balanced, ultraZk}` (lifts `WireBridge.verifyBytesPinnedWith_of_root_preset`). -/
theorem verifyBytesPinnedOfWith_of_root_presetG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {pre : Preset}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpre : pre.pinned = true) (hfriP : pre.friOk P = true)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hBrows : outerRowsBudget pre.listBound ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPcsOkG G P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true := by
  have hfri : S.fri = P.fri := by
    simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, decide_eq_true_eq] at hgate
    exact hgate.2
  have hfk := toPinnedSystem_fri hS
  have hlb : k.params.logBlowup = P.fri.logBlowup := by rw [← hfri, hfk]; rfl
  have hnq : k.params.numQueries = P.fri.numQueries := by rw [← hfri, hfk]; rfl
  refine verifyBytesPinnedOfWith_of_root_outerG G hacc hk hS hgate hstmt ?_ hBlookup hcov hob hpcs
  rw [hlb, hnq, rowsBudgetOfPreset_eq_of_preset hpre hfriP]
  exact hBrows

private theorem verifyBytesPinnedOfWith_segCoreG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {pre : Preset}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {P : Profile}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpre : pre.pinned = true) (hfriP : pre.friOk P = true) (hfriS : S.fri = P.fri)
    (hzk : P.zk = false) (hst1 : P.stage1Pinning = true) (hstmt : P.statementChecks = false)
    (hB : P.bounds = outerSegBounds k S pre.listBound) (hma : P.multiArity = true)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨a, ha, hrelB, hmsg, hrows, -, -, hpol⟩ :=
    OuterHopMulti.verifyRootBytesWithFloorG_outerPolicy G hacc hk hpin hnomem hunsegOk hwt
  obtain ⟨hrel, -, -, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb hsame
  rw [verifyBatchWithFloorG_claims G hvb] at hsame
  have hone' : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (CompressWrapPure.batchClaims (readBatchProof 1 (ofBytes pb.data.toList)).val.headers) = 1 := by
    rwa [(assertSameClaims_eq_one_iff _ _).mp hsame]
  have hgate : KeyChecks.pinnedGateOk P S = true := by
    simp [KeyChecks.pinnedGateOk, hzk, hst1, hfriS]
  refine ⟨verifyBytesPinnedOfWith_of_root_presetG G hacc hk hS hpre hfriP hgate hstmt
    (by rw [hB]; exact Nat.le_refl _) (by rw [hB]; exact Nat.le_refl _) ?_ hob ?_,
    hpol, a, ha, hmsg, hrows⟩
  · intro a' ha'; rw [ha] at ha'; cases ha'
    rw [hB]
    exact OuterHopMulti.preambleCoveredOk_segG G hrel hvb hrelB.1.1 hrelB.1.2.1 hone'
  · intro a' ha'
    rw [hma]
    exact outerBatchPcsOkG_multiArity G (fun i p P' hp hP' => hpcs a' i p P' ha' hp hP')

/-- **Segmented outer hop (`outerSegProfile k S`, `Preset.ultraZk`, `L = 10`) under oracle `G`**,
parametric in `qlog` and a multi-arity PCS tensor acceptance lemma
(lifts `WireBridge.verifyBytesPinnedWith_seg_of_root`). -/
theorem verifyBytesPinnedOfWith_seg_of_rootG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb =
        true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_segCoreG G (pre := .ultraZk) (P := outerSegProfile k S) hacc hk hS rfl
    (outerSegProfile_friOk k S) hfriS rfl rfl rfl rfl (outerSegProfile_multiArity k S)
    hnomem hunsegOk hwt hone hob hpcs

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`)
(lifts `WireBridge.verifyBytesPinned_seg_of_root`). -/
theorem verifyBytesPinnedOf_seg_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsG G k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_seg_of_rootG G (qlog := Stark.quotientLog) hacc hk hS hfriS hnomem
    hunsegOk hwt hone hob hpcs

/-- Segmented outer hop (`outerSegProfileBalanced k S`, `Preset.balanced`, `L = 8`) under oracle
`G`, parametric in `qlog` (lifts `WireBridge.verifyBytesPinnedWith_segBalanced_of_root`). -/
theorem verifyBytesPinnedOfWith_segBalanced_of_rootG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_segCoreG G (pre := .balanced) (P := outerSegProfileBalanced k S) hacc hk
    hS rfl (outerSegProfileBalanced_friOk k S) hfriS rfl rfl rfl rfl
    (outerSegProfileBalanced_multiArity k S) hnomem hunsegOk hwt hone hob hpcs

private theorem verifyBytesPinnedOfWith_tiling2CoreG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {pre : Preset}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {P : Profile}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpre : pre.pinned = true) (hfriP : pre.friOk P = true) (hfriS : S.fri = P.fri)
    (hzk : P.zk = false) (hst1 : P.stage1Pinning = true) (hstmt : P.statementChecks = false)
    (hB : P.bounds = outerTiling2BoundsAt k S pre.listBound) (hma : P.multiArity = true)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Wire.encodeMessages #[]) pb = true ∧
      P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb hsame
  rw [verifyBatchWithFloorG_claims G hvb] at hsame
  have hone' : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (CompressWrapPure.batchClaims (readBatchProof 1 (ofBytes pb.data.toList)).val.headers) = 1 := by
    rwa [(assertSameClaims_eq_one_iff _ _).mp hsame]
  obtain ⟨hcovA, hs1, hm0⟩ :=
    OuterHopMulti.preambleCoveredOk_tiling2G G (S := S) (L := pre.listBound) hrel hvb hrelB.1.1
      hrelB.1.2.1 hone' hmk hrom hempty
  have hgate : KeyChecks.pinnedGateOk P S = true := by
    simp [KeyChecks.pinnedGateOk, hzk, hst1, hfriS]
  have hpm : P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true := by
    refine verifyBytesPinnedOfWith_of_root_presetG G hacc hk hS hpre hfriP hgate hstmt
      (by rw [hB]; exact Nat.le_refl _)
      (by rw [hB]; exact lookupRowsBudget_aiur_le_tiling2 k S) ?_ hob ?_
    · intro a' ha'; rw [ha] at ha'; cases ha'; rwa [hB]
    · intro a' ha'; rw [hma]
      exact outerBatchPcsOkG_multiArity G (fun i p P' hp hP' => hpcs a' i p P' ha' hp hP')
  have hemp : P.verifyBytesPinnedOfWith qlog G kb cb (Wire.encodeMessages #[]) pb = true := by
    rwa [← proofMessagesBytes_eq_empty ha hm0]
  exact ⟨hemp, hpm, a, ha, hs1, hm0⟩

/-- **Pinned tiling2 outer hop (`outerTiling2Profile k S`, `Preset.ultraZk`, `L = 10`) under oracle
`G`**, parametric in `qlog` and a multi-arity PCS tensor acceptance lemma
(lifts `WireBridge.verifyBytesPinnedWith_tiling2_of_root`). -/
theorem verifyBytesPinnedOfWith_tiling2_of_rootG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinnedOfWith qlog G kb cb (Wire.encodeMessages #[]) pb =
        true ∧
      (outerTiling2Profile k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2CoreG G (pre := .ultraZk) (P := outerTiling2Profile k S) hacc hk
    hS rfl (outerTiling2Profile_friOk k S) hfriS rfl rfl rfl rfl
    (outerTiling2Profile_multiArity k S) hmk hrom hempty hone hob hpcs

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerTiling2Profile k S` (`Preset.ultraZk`,
`L = 10`) (lifts `WireBridge.verifyBytesPinned_tiling2_of_root`). -/
theorem verifyBytesPinnedOf_tiling2_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsG G k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinnedOf G kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2_of_rootG G (qlog := Stark.quotientLog) hacc hk hS hfriS hmk hrom
    hempty hone hob hpcs

/-- Pinned tiling2 outer hop (`outerTiling2ProfileBalanced k S`, `Preset.balanced`, `L = 8`) under
oracle `G`, parametric in `qlog`
(lifts `WireBridge.verifyBytesPinnedWith_tiling2Balanced_of_root`). -/
theorem verifyBytesPinnedOfWith_tiling2Balanced_of_rootG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQG G qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedOfWith qlog G kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2CoreG G (pre := .balanced) (P := outerTiling2ProfileBalanced k S)
    hacc hk hS rfl (outerTiling2ProfileBalanced_friOk k S) hfriS rfl rfl rfl rfl
    (outerTiling2ProfileBalanced_multiArity k S) hmk hrom hempty hone hob hpcs

/-! ## Section 2: Outer-Hop Mirror-to-Pinned Weak Bridge (`WireBridge.OuterHopWeak`) -/

/-- Every shard accepted by `verifyShardWithFloorG G 1` satisfies `Stark.shapeOkWith (fun _ => 0)`,
without requiring `Pinned.keyOk` (lifts `WireBridge.shapeOkWeak_of_verifyShard_outer`). -/
theorem shapeOkWeak_of_verifyShard_outerG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {S : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) (hkc : k.check = true)
    (hrank : OptIdxRanked 0 m.prepIndices)
    (htr : ∀ c, m.prepCommit = .someCommit c → rankedCount m.prepIndices ≠ 0)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hfa : FixedActive S P.active) :
    Stark.shapeOkWith (fun _ => 0) S P = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0 pins).ok = 1 from hok)
  obtain ⟨hsc, hsp, -, -, hood, -⟩ := verifyShardG_ood G hok
  have hlb4 : k.params.logBlowup ≤ 4 := by
    rw [← hrel.1.1]; exact (OuterHopMulti.verifyShardG_floorParams G hok).2.2.2.2.1
  have hK := keyCircuits_of_check hkc hlb4
  obtain ⟨hsysc, hsysi⟩ := toPinnedSystem_fields hS
  obtain ⟨hbl, -⟩ := fixedActive_of_select _ _ _ _ _ _ hrel.2.1 hrel.2.2.2 hP.1 hsc hsp
  have hactSize : P.active.size = S.circuits.size := by
    rw [hsysc, Array.size_map, ← Array.length_toList, hbl, Array.length_toList]
  have hsel := select_rel m.circuits p.active k.circuits.toList P.active.toList 0
    (by simpa using hrel.2.1) hP.1 hsc
  rw [← activeIndices_eq] at hsel
  have hactLen : sysCircuitListLen (selectActiveCircuits m.circuits p.active).circuits =
      (activeIndices P.active).length := by
    rw [sysCircuitListLen_eq, hsel.length_eq, List.length_map]
  obtain ⟨hldLen, haccLen, hs1Len, hs2Len, hqLen, hprepLen⟩ :=
    WireBridge.cw_oodLoop_lengths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  have hPacc : P.intermediateAccumulators.size = (activeIndices P.active).length := by
    rw [← extListRel_len hP.2.2.2.2.1, haccLen, hactLen]
  have hPld : P.logDegrees.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.1.length_eq, ← natListLen_eq, hldLen, hactLen]
  have hPs1 : P.stage1Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.1.length_eq, WireBridge.cw_openedRoundLen_eq', hs1Len,
      hactLen]
  have hPs2 : P.stage2Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.2.length_eq, WireBridge.cw_openedRoundLen_eq', hs2Len,
      hactLen]
  have hPq : P.quotientOpened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.1.length_eq, WireBridge.cw_openedRoundLen_eq', hqLen,
      hactLen]
  have hactNE : (activeIndices P.active).isEmpty = false := by
    have hpos : (activeIndices P.active).length ≠ 0 := by
      rw [← hactLen, ← haccLen]; exact hsa.numCircuits_pos
    cases hact : activeIndices P.active with
    | nil => simp [hact] at hpos
    | cons _ _ => rfl
  have hcircNE : S.circuits.size ≠ 0 := by
    intro hz
    have ha0 : P.active.size = 0 := hactSize.trans hz
    have : activeIndices P.active = [] := by simp [activeIndices, ha0]
    simp [this] at hactNE
  have hnumPrep : rankedCount m.prepIndices =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [hsysi]; exact WireBridge.cw_rankedCount_eq_filter_isSome m.prepIndices k.preprocessedIndices.toList
      hrel.2.2.2
  have hselRank : rankedCount (selectActivePrep m.prepIndices p.active).prepIndices =
      rankedCount m.prepIndices :=
    selectActivePrep_rankedCount m.prepIndices p.active (by rw [hsp]; decide)
  have hcommitEq : S.preprocessedCommit.isNone =
      ((S.preprocessedIndices.toList.filter Option.isSome).length == 0) := by
    rw [WireBridge.cw_toPinnedSystem_prepCommit_isNone hS, ← hnumPrep]
    rcases hsa.prep_presence_match with ⟨hmc, hpo⟩ | ⟨c, -, hmc, -⟩
    · have hkn : k.preprocessedCommit = none := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rfl
        | some _ => rw [hkp] at hc; exact absurd hc id
      rw [hpo] at hprepLen
      rw [hkn, ← hselRank, hprepLen]; rfl
    · have hks : ∃ cap, k.preprocessedCommit = some cap := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rw [hkp] at hc; exact absurd hc id
        | some cap => exact ⟨cap, rfl⟩
      obtain ⟨cap, hkp⟩ := hks
      have hne0 := htr c hmc
      rw [hkp]; simp [hne0]
  have hPprep : P.preprocessedOpened.size =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [← hnumPrep, ← hselRank]
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed =>
      rw [hpo] at hprepLen hprel; simp [PrepRel] at hprel; rw [hprel, hprepLen]; rfl
    | somePreprocessed r =>
      rw [hpo] at hprepLen hprel; simp only [PrepRel] at hprel
      rw [← Array.length_toList, ← hprel.length_eq, WireBridge.cw_openedRoundLen_eq', hprepLen]
  have hmaxD : S.maxLogDegree = 32 - m.params.logBlowup := by
    rw [WireBridge.cw_toPinnedSystem_maxLogDegree hS, toPinnedSystem_fri hS, hrel.1.1]; rfl
  have hshapeAt := WireBridge.cw_oodLoop_shapeAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.stage1Opened P.stage2Opened
    P.quotientOpened P.logDegrees 0 hood hsel
    (by simpa using hP.2.2.2.2.2.1) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.1)
    (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.2) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.1)
  have hidxRel : LRel IdxRel (optIdxListToList m.prepIndices) S.preprocessedIndices.toList := by
    rw [hsysi]; exact hrel.2.2.2
  have hoOpt : OptAt p.preprocessedOpened (P.preprocessedOpened.toList.drop 0) := by
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r => rw [hpo] at hprel; simpa [OptAt, PrepRel, RoundRel] using hprel
  unfold Stark.shapeOkWith
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcircNE, hactSize⟩, hactNE⟩, hPld⟩, hcommitEq⟩, hPprep⟩, hPs1⟩, hPs2⟩,
    hPq⟩, hPacc⟩, ?_⟩, ?_⟩
  · intro ci hci
    cases hpi : S.preprocessedIndices.getD ci none with
    | none => simp
    | some _ => simp [hfa ci hci (by simp [hpi])]
  · intro pair hmem
    rcases pair with ⟨ci, pos⟩
    obtain ⟨hposLt, hgetEq⟩ := WireBridge.cw_mem_zipIdx_spec hmem
    have hciLtK : ci < k.circuits.size := by
      have := lt_of_mem_activeIndices' (List.mem_of_getElem? hgetEq)
      rw [hactSize, hsysc, Array.size_map] at this; exact this
    have hkcGet : ((activeIndices P.active).map fun i => k.circuits.toList.getD i default).getD pos
        default = k.circuits.getD ci default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hgetEq, Option.map_some, Option.getD_some,
        ← array_getD_eq_toList]
    have hSc : S.circuits.getD ci default = (k.circuits.getD ci default).toCircuit := by
      rw [hsysc, circuits_getD_map hciLtK]
    have hKci : (k.circuits.getD ci default).maxConstraintDegree ≤ 33 := by
      apply (hK (k.circuits.getD ci default) ?_).2.2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hciLtK, Option.getD_some]
      exact Array.getElem_mem_toList hciLtK
    obtain ⟨hph, hs1ok, hs2ok, hqok, hprok, hpw0, hpw1⟩ := hshapeAt pos (by simpa using hposLt)
    simp only [Nat.zero_add, hkcGet] at hph hs1ok hs2ok hqok hprok hpw0 hpw1
    have hkle : P.logDegrees.getD pos 0 ≤ S.maxLogDegree := by
      have hposP : pos < P.logDegrees.size := hPld ▸ hposLt
      have hkmem : P.logDegrees.getD pos 0 ∈ natListToList p.logDegrees := by
        rw [lrel_eq hP.2.2.2.2.2.1, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hposP, Option.getD_some]
        exact Array.getElem_mem_toList hposP
      have hfit := hsa.pcs_accepted.heights_fit _ (WireBridge.cw_natInList_of_mem' hkmem)
      have hle32 := hsa.pcs_accepted.logGmax_le_32
      omega
    have hdeg3 : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
    have hqdEq : (k.circuits.getD ci default).toCircuit.quotientDegree =
        quotientDegreeOf (k.circuits.getD ci default).maxConstraintDegree := by
      simp only [KeyCircuit.toCircuit]; exact (quotientDegreeOf_eq hKci).symm
    refine ⟨⟨⟨⟨⟨⟨hkle, hkle⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hSc]; simp only [KeyCircuit.toCircuit, Bool.or_eq_true, beq_iff_eq]; exact hph
    · rw [hSc]; exact hs1ok
    · rw [hSc]; exact hs2ok
    · cases hpi : S.preprocessedIndices.getD ci none with
      | none => simp
      | some slot =>
        simp only [Option.isNone_some, Bool.false_or]
        have hgetCi : (activeList P.active.toList).getD pos 0 = ci := by
          rw [← activeIndices_eq_activeList, List.getD_eq_getElem?_getD, hgetEq]; rfl
        have hposAL : pos < (activeList P.active.toList).length := by
          rwa [← activeIndices_eq_activeList]
        have hselEq := sel_prepRowsAt m.prepIndices p.active P.active.toList p.preprocessedOpened
          pos hsp hP.1 hposAL
        rw [hgetCi] at hselEq
        have hpiL : S.preprocessedIndices.toList.getD ci none = some slot := by
          rw [← array_getD_eq_toList]; exact hpi
        have hpreRel := WireBridge.cw_prepRows_extRel_ranked P.preprocessedOpened m.prepIndices
          S.preprocessedIndices.toList 0 p.preprocessedOpened ci hrank hidxRel hoOpt
          (hselEq ▸ hprok) slot hpiL
        have hrowsEq : preprocessedRows S P ci = P.preprocessedOpened.getD slot #[] := by
          simp [preprocessedRows, hpi]
        rw [hrowsEq, hSc]
        exact WireBridge.cw_rowsOk_of_extListListRel_two hpreRel (by rw [← hselEq, hpw0]; rfl)
          (by rw [← hselEq, hpw1]; rfl)
    · rw [hSc, hdeg3, hqdEq]; exact hqok

/-- Step-arity and sibling-count invariant enforced by `verifyCommitMultiG G`
(lifts `WireBridge.verifyCommitMulti_steps_spec`). -/
theorem verifyCommitMultiG_steps_spec (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 1 →
      ∀ st ∈ commitStepListToList steps,
        1 ≤ st.logArity ∧ st.logArity ≤ maxLogArity ∧
          extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _, _, h => by simp [commitStepListToList] at h
  | .cons st srest, comms, allRows, indices, logCur, maxLogArity, h, x, hx => by
    cases comms with
    | nil => simp [verifyCommitMultiG] at h
    | cons _ crest =>
      unfold verifyCommitMultiG at h
      dsimp only at h
      obtain ⟨hla, h⟩ := WireBridge.cw_ite_one_nat h
      obtain ⟨hsib, h⟩ := WireBridge.cw_ite_one_nat h
      obtain ⟨-, h⟩ := WireBridge.cw_ite_one_nat h
      obtain ⟨-, h⟩ := WireBridge.cw_ite_one_nat h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, gt_iff_lt,
        Nat.not_lt] at hla
      have hsib' : extGlListListLen st.siblingValues = bitListListLen indices := by
        simpa [bne_iff_ne] using hsib
      simp only [commitStepListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by omega, hla.1.2, hsib'⟩
      · have ih := verifyCommitMultiG_steps_spec G srest crest _
          (dropIndexBits indices st.logArity) (logCur - st.logArity) maxLogArity h x hx
        rwa [WireBridge.cw_bitListListLen_dropIndexBits'] at ih

/-- Every shard accepted by `verifyShardWithFloorG G 1` under pinning satisfies
`OuterPcsMirrorShape`, for arbitrary `logFinalPolyLen` and `maxLogArity`
(lifts `WireBridge.outerPcsMirrorShape_of_verifyShard`). -/
theorem outerPcsMirrorShape_of_verifyShardG (G : ByteOracleFn) {m : SysKey}
    (hpin : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0 pins).ok = 1) :
    OuterPcsMirrorShape m p := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0 pins).ok = 1 from hok)
  obtain ⟨-, -, -, -, hood, -⟩ := verifyShardG_ood G hok
  have hnq : 0 < m.params.numQueries := (OuterHopMulti.verifyShardG_floorParams G hok).2.2.2.2.2.1
  obtain ⟨hw1, hw2, hwQ, hwP⟩ := WireBridge.cw_oodLoop_openedWidths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  set ac := selectActiveCircuits m.circuits p.active
  set ap := selectActivePrep m.prepIndices p.active
  set po := pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
    ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened
  have hpo1 : (pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).ok = 1 := by
    simpa [po, hpin] using hsa.pinned_openings_ok
  have hpoStage1 : WireBridge.CwOpened3Widths (keyMainWidths ac.circuits) po.stage1 := by
    change WireBridge.CwOpened3Widths _ (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).stage1
    rw [hpin]
    unfold pinnedOpenings at hpo1 ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 ⊢
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp]
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 ⊢
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0]
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 ⊢
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10]
          have h3 := WireBridge.cw_appendPinRows_opened3Widths (keyMainWidths ac.circuits) p.stage1Opened
            sp.mains hw1 (by rw [hs1]; simpa [beq_iff_eq] using hs10)
          rw [hs1] at h3
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => exact h3
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r =>
            simp only [hpr] at hpo1 ⊢
            split at hpo1
            · cases hpo1
            · rename_i hpr0; rw [ite_eq_right hpr0]; exact h3
  have hpoPrep : ∀ r, po.prepOpt = .somePreprocessed r →
      WireBridge.CwOpened3Widths (keyPrepWidths ac.circuits ap.prepIndices) r := by
    intro r hr
    change (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).prepOpt =
      .somePreprocessed r at hr
    rw [hpin] at hr
    unfold pinnedOpenings at hpo1 hr
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 hr
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp] at hr
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 hr
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0] at hr
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 hr
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10] at hr
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => simp [hpr, hfx] at hr
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r0 =>
            simp only [hpr] at hpo1 hr hwP
            split at hpo1
            · cases hpo1
            · rename_i hpr0
              rw [ite_eq_right hpr0] at hr; cases hr
              exact WireBridge.cw_appendPinRows_opened3Widths _ r0 sp.fixeds hwP
                (by simpa [beq_iff_eq] using hpr0)
  have hpcs := hsa.pcs_accepted
  have hraw := hpcs.raw_accepted
  rw [hpin] at hraw
  unfold pcsFriVerifyG at hraw
  dsimp only at hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  cases hio : p.openingProof.inputOpenings with
  | nil => simp [hio] at hraw
  | cons boS1 io1 =>
  cases io1 with
  | nil => simp [hio] at hraw
  | cons boS2 io2 =>
  cases io2 with
  | nil => simp [hio] at hraw
  | cons boQ io3 =>
  simp only [hio] at hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨hpck, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨hqloop, hcomm⟩ := WireBridge.cw_ite_one_nat hraw
  have hqloopNe := hqloop
  simp only [beq_iff_eq] at hqloopNe
  have hsteps := verifyCommitMultiG_steps_spec G _ _ _ _ _ _ hcomm
  have hsteps' : ∀ st ∈ commitStepListToList p.openingProof.commitPhaseOpenings,
      1 ≤ st.logArity ∧ st.logArity ≤ m.params.maxLogArity ∧
        extGlListListLen st.siblingValues = m.params.numQueries := by
    intro st hst
    simpa only [Struct.bitListListLen_sampleQueryIndicesG] using hsteps st hst
  have hpoEq : pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup ac.circuits ap.prepIndices pins
      p.stage1Opened p.preprocessedOpened = po := by simp [po, hpin]
  have hlogEq : sumNatList (extractStepArities p.openingProof.commitPhaseOpenings) +
      (m.params.logBlowup + m.params.logFinalPolyLen) =
      (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0 := by
    apply Nat.le_antisymm
    · apply le_foldr_max
      cases hnq' : m.params.numQueries with
      | zero => omega
      | succ n' =>
        simp only [hnq', sampleQueryIndicesG] at hqloopNe
        exact WireBridge.cw_queryLoop_logGmax_mem hqloopNe
    · apply foldr_max_le
      intro h hm
      rw [natListToList_heightsAll] at hm
      obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hm
      exact hpcs.heights_fit ld (WireBridge.cw_natInList_of_mem' hld)
  have hwidths : inputWidthsOk (keyMainWidths ac.circuits) (keyStage2Widths ac.circuits)
      (keyQuotientWidths ac.circuits) (keyPrepWidths ac.circuits ap.prepIndices)
      p.openingProof.inputOpenings = true := by
    rw [hpoEq] at hqloopNe hpck
    obtain ⟨hrw1, hrw2, hrwQ, hrwP⟩ := WireBridge.cw_queryLoop_rowWidths _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hpoStage1 hw2 hwQ hpoPrep _ _ _ _ _ _ hqloopNe
    rw [hio]
    cases hpo' : po.prepOpt with
    | noPreprocessed =>
      cases io3 with
      | nil => simp [inputWidthsOk, hrw1, hrw2, hrwQ]
      | cons _ _ => simp [hpo'] at hpck
    | somePreprocessed round =>
      cases io3 with
      | nil => simp [hpo'] at hpck
      | cons boP io4 =>
        cases io4 with
        | nil =>
          have h4 := hrwP round hpo'
          simp only [hpo'] at h4
          simp [inputWidthsOk, hrw1, hrw2, hrwQ, h4]
        | cons _ _ => simp [hpo'] at hpck
  have hstepLe := commitStepListLen_le_sum_arities _ (fun st hst => (hsteps' st hst).1)
  have hle32 := hpcs.logGmax_le_32
  exact
    { inputWidths := hwidths
      finalPolyLen := hpcs.finalPoly_len
      commitPowCount := hpcs.commitPow_count
      commitOpenCount := hpcs.commitOpen_count
      stepsArity := hsteps'
      logGmaxEq := hlogEq
      logGmaxLe32 := hle32
      commitStepsLe32 := by omega }

/-- All derived per-shard mirror and CertiFRI invariants for shard `i` of an accepted outer-hop
batch under oracle `G` (lifts `WireBridge.OuterShardFacts`). -/
structure OuterShardFactsG (G : ByteOracleFn) (qlog : Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch)
    (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop where
  keyRel : SysKeyRel m k
  keyCheck : k.check = true
  toPinned : k.toPinnedSystem = some S
  pinning : m.params.pinning = 1
  ranked : OptIdxRanked 0 m.prepIndices
  fixedOk : S.FixedOk
  batchRel : PinnedBatchRel mb a
  headerAt : (shardHeaderListToList mb.headers)[i]? = some h
  proofAt : (shardProofListToList mb.proofs)[i]? = some p
  certProofAt : a.batch.proofs[i]? = some P
  shardLt : i < 2 ^ 32
  shardRel : ShardRel p P
  shardOk : (verifyShardWithFloorG G 1 m h i p
    (batchChallengesG G m mb.headers mb.messages mb.pinned).input
    (batchChallengesG G m mb.headers mb.messages mb.pinned).lch
    (batchChallengesG G m mb.headers mb.messages mb.pinned).fch
    (batchChallengesG G m mb.headers mb.messages mb.pinned).z0
    (nextPins (restPinsN mb.pinned i))).ok = 1
  pcsArgsAccepts : Struct.PcsArgs.AcceptsG G (Struct.mirrorShardArgsG G m mb i p)
  batchChalRel : ChallengerRel
    { input := (batchChallengesG G m mb.headers mb.messages mb.pinned).input, output := .nil }
    (lcOfG G (v6BatchInit k) S a).2.2
  z0Rel : ExtRel (batchChallengesG G m mb.headers mb.messages mb.pinned).z0
    (zOfG G (v6BatchInit k) S a).1
  firstSize : ((AcceptG.challenger3V6BatchOf G).observeAll (v6BatchInit k)
    (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((AcceptG.challenger3V6BatchOf G).observeAll (zOfG G (v6BatchInit k) S a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shardBufSize : ((AcceptG.challenger3V6BatchOf G).observeAll
    (WireBridgeG.shardStateG G k S a i) (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  pcsBuffer : pcsBufferOk (mainChallenges (AcceptG.challenger3V6BatchOf G)
    (WireBridgeG.shardStateG G k S a i) P).state
    S.fri (WireBridgeG.shardClaimsG G k S a i P) P.openingProof = true
  shapeOk : Stark.shapeOkWith qlog S P = true
  zetaOk : zetaOk P (mainChallenges (AcceptG.challenger3V6BatchOf G)
    (WireBridgeG.shardStateG G k S a i) P).zeta = true
  pinningPoint : pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1 = true
  shardPins : Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true
  fixedActive : FixedActive S P.active
  tensorCap : tensorCapOk S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P)) = true
  proofLayout : proofLayoutOk (claimShape (WireBridgeG.shardClaimsG G k S a i P))
    P.openingProof = true
  claimsShape : claimsShapeOk S.fri P.logDegrees (WireBridgeG.shardClaimsG G k S a i P)
    P.openingProof = true
  pcsLayout : pcsLayoutOk (Struct.mirrorShardArgsG G m mb i p) S.fri
    (WireBridgeG.shardClaimsG G k S a i P) = true
  witnessBytes : witnessBytesOk p.openingProof = true
  openedBytes : openedBytesOk p.openingProof = true
  mirrorShape : OuterPcsMirrorShape m p
  friRel : FriRel p.openingProof P.openingProof

/-- Weaken `OuterShardFactsG G qlog` to `OuterShardFactsG G (fun _ => 0)`. -/
theorem OuterShardFactsG.toWeak (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P) :
    OuterShardFactsG G (fun _ => 0) k m S mb a i h p P :=
  { f with shapeOk := shapeOkWeak_of_with f.shapeOk }

/-- Discharge `OuterBatchPrePcsQG G qlog` and per-shard `OuterShardFactsG G qlog` from
`verifyRootBytesWithFloorG G 1`, `streamsFit`, system admissibility/main-width/tensor-key checks,
and `OuterQuotientDomainOk qlog` (lifts `WireBridge.outerPrePcs_and_facts_of_root_streamsFit`). -/
theorem outerPrePcs_and_facts_of_root_streamsFitG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) .nil (ofBytes pb.data.toList) = true)
    (ha : decodeBatchPinned pb = some a)
    (hqdom : ∀ (i : Nat) (P' : Wire.ShardProof), a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P') :
    let m := (readSystem (ofBytes kb.data.toList)).val
    let mb := (readBatchProof 1 (ofBytes pb.data.toList)).val
    OuterBatchPrePcsQG G qlog k S mb a ∧
      ∀ (i : Nat) (p : StarkWire.ShardProof) (P' : Wire.ShardProof),
        (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P' →
        ∃ h, OuterShardFactsG G qlog k m S mb a i h p P' := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hfixed, hheight, -⟩ := Stark.System.admissible_sound hadm
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  have hfirst := EntryBuffers.firstSize_of_streamsFitG G hk hS ha hfit
  have hpinned := EntryBuffers.pinnedSize_of_streamsFitG G hk hS ha hfit
  have hbch' := hbch
  rw [hbeq] at hbch'
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch'
  rw [← hbeq] at hz0 hch
  have hrank := (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hne := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hfacts : ∀ (i : Nat) (p : StarkWire.ShardProof) (P' : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      ∃ h, OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' := by
    intro i p P' hp hP'
    have hip : i < (shardProofListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
      (List.getElem?_eq_some_iff.mp hp).1
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hip
    have hsh : i < 2 ^ 32 := by
      rw [shardHeaderListLen_eq] at hn65; omega
    have hh := List.getElem?_eq_getElem hih
    set h := (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers)[i]'hih
    obtain ⟨P'', hP'', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
    rw [Array.getElem?_toList, hP'] at hP''; cases hP''
    have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne i h p hh hp
    rw [Nat.zero_add] at hok
    have hsa := CoreSpec.verifyShardG_core_sound G
      (show (verifyShardG G _ _ _ _ _ _ _ _ _).ok = 1 from hok)
    obtain ⟨hpins, hfa⟩ := FixedChild.pins_fixedActive_of_fixedG G hrel (decodeKey_check hk) hS hp1
      hrelB hbch hh hp hP' hok
    have hshapeW := shapeOkWeak_of_verifyShard_outerG G hrel hS (decodeKey_check hk) hrank htr hok
      hPrel hfa
    have hshape := shapeOkWith_of_weak hshapeW (hqdom i P' hP')
    have hmshape := outerPcsMirrorShape_of_verifyShardG G hp1 hok
    obtain ⟨hwit, hopen⟩ := WireBridge.cw_readBatchProof_bytesOk hba1 p (List.mem_of_getElem? hp)
    have hbuf := EntryBuffers.shardSize_of_streamsFitG G i hk hS ha (Array.mem_of_getElem? hP') hfit
    have hcount : (activeIndices P'.active).length ≤ P'.logDegrees.size := by
      unfold Stark.shapeOkWith at hshapeW
      simp only [Bool.and_eq_true, beq_iff_eq] at hshapeW; omega
    have hzeta := FixedChild.zetaOk_of_verifyShardG G hok hPrel hch hsh hbuf hcount
    have hpp : pinningPointOk S.fri.logBlowup P' (zOfG G (v6BatchInit k) S a).1 = true := by
      have hpo := hsa.pinned_openings_ok
      rw [hp1] at hpo
      have hlb : S.fri.logBlowup = (readSystem (ofBytes kb.data.toList)).val.params.logBlowup := by
        rw [toPinnedSystem_fri hS, hrel.1.1]; rfl
      rw [hlb]
      exact pinningPointOk_bridge hz0 (lrel_eq hPrel.2.2.2.2.2.1) hcount
        (WireBridge.cw_pinningPointOk_of_pinnedOpenings hpo)
    have htc : tensorCapOk S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')) = true :=
      KeyBounds.tensorCapOk_of_keyOk S P' htb hshapeW hfixed hheight _ _ _ hpins
    have hpcsBuf := EntryBuffers.pcsBufferOk_of_streamsFitG G hk hS ha hP' hfit hshapeW hfixed
      hpins htc
    have hlay : proofLayoutOk (claimShape (WireBridgeG.shardClaimsG G k S a i P'))
        P'.openingProof = true :=
      Struct.proofLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel
        (pins_rel hrelB.2 i) hshape hpins hfa _ _
    have hcl := claimsShapeOk_of_layoutWith hshape hfixed hpins hfa hlay
    have hpcsLay : pcsLayoutOk (Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri
        (WireBridgeG.shardClaimsG G k S a i P') = true :=
      Struct.pcsLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hp1 hmw hok hPrel
        (pins_rel hrelB.2 i) hshape hpins hfa _ _
    exact ⟨h,
      { keyRel := hrel, keyCheck := decodeKey_check hk, toPinned := hS, pinning := hp1
        ranked := hrank, fixedOk := hfixed, batchRel := hrelB, headerAt := hh, proofAt := hp
        certProofAt := hP', shardLt := hsh, shardRel := hPrel, shardOk := hok
        pcsArgsAccepts := hsa.pcs_accepted.raw_accepted
        batchChalRel := hch, z0Rel := hz0, firstSize := hfirst, pinnedSize := hpinned
        shardBufSize := hbuf, pcsBuffer := hpcsBuf, shapeOk := hshape, zetaOk := hzeta
        pinningPoint := hpp, shardPins := hpins, fixedActive := hfa, tensorCap := htc
        proofLayout := hlay, claimsShape := hcl, pcsLayout := hpcsLay
        witnessBytes := hwit, openedBytes := hopen, mirrorShape := hmshape
        friRel := hPrel.2.2.2.2.2.2.1 }⟩
  exact ⟨⟨hfirst, hpinned, fun i p P' hp hP' => by
    have ⟨_, hf⟩ := hfacts i p P' hp hP'
    exact ⟨hf.shardBufSize, hf.shapeOk, hf.zetaOk, hf.pinningPoint, hf.tensorCap⟩⟩, hfacts⟩

/-- Size-bound convenience wrapper (`kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`)
(lifts `WireBridge.outerPrePcs_and_facts_of_root`). -/
theorem outerPrePcs_and_facts_of_rootG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hqdom : ∀ (i : Nat) (P' : Wire.ShardProof), a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P') :
    let m := (readSystem (ofBytes kb.data.toList)).val
    let mb := (readBatchProof 1 (ofBytes pb.data.toList)).val
    OuterBatchPrePcsQG G qlog k S mb a ∧
      ∀ (i : Nat) (p : StarkWire.ShardProof) (P' : Wire.ShardProof),
        (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P' →
        ∃ h, OuterShardFactsG G qlog k m S mb a i h p P' :=
  outerPrePcs_and_facts_of_root_streamsFitG G hacc hk hS hadm hmw htb
    (WireBridge.cw_streamsFit_nil_of_sizeLt hkb hpb) ha hqdom

/-- **General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyRootBytesWithFloorG G 1`**,
discharging every pre-PCS shard obligation and supplying `OuterShardFactsG G qlog` to the PCS
tensor bridge (lifts `WireBridge.verifyBytesPinnedWith_of_outerRoot`). -/
theorem verifyBytesPinnedOfWith_of_outerRootG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOfWith_of_root_outerG G hacc hk hS hgate hstmt hBrows hBlookup hcov
    (fun a ha => (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a ha i p P' hp hP' => by
      obtain ⟨h, f⟩ := (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact hpcs a i h p P' ha f)

/-- For `qlog = fun _ => 0`, `OuterQuotientDomainOk` holds unconditionally on every shard of an
accepted outer-hop root batch under oracle `G`
(lifts `WireBridge.outerQuotientDomainOk_weak_of_root`). -/
theorem outerQuotientDomainOk_weak_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    {a : PinnedBatch} (ha : decodeBatchPinned pb = some a)
    {i : Nat} {P' : Wire.ShardProof} (hP' : a.batch.proofs[i]? = some P') :
    OuterQuotientDomainOk (fun _ => 0) S P' := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hP'' : a.batch.proofs.toList[i]? = some P' := by rw [Array.getElem?_toList]; exact hP'
  have hiA : i < a.batch.proofs.toList.length := (List.getElem?_eq_some_iff.mp hP'').1
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := by
    rw [hrelB.1.2.2.length_eq]; exact hiA
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hip
  have hp := List.getElem?_eq_getElem hip
  have hh := List.getElem?_eq_getElem hih
  obtain ⟨Q, hQ, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [hP''] at hQ; cases hQ
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne i _ _ hh hp
  rw [Nat.zero_add] at hok
  obtain ⟨-, hfa⟩ := FixedChild.pins_fixedActive_of_fixedG G hrel (decodeKey_check hk) hS hp1 hrelB
    hbch hh hp hP' hok
  have hrank := (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1; rw [hc] at ht; exact rankedCount_of_trailerOk ht
  have hw := shapeOkWeak_of_verifyShard_outerG G hrel hS (decodeKey_check hk) hrank htr hok hPrel
    hfa
  intro ci pos hget
  unfold Stark.shapeOkWith at hw
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.add_zero] at hw
  exact (hw.2 (ci, pos) (List.mem_zipIdx_iff_getElem?.mpr hget)).1.1.1.1.1.1

/-- **Weak `Profile.verifyBytesPinnedWeakOf G` from `verifyRootBytesWithFloorG G 1`** (zero
quotient-domain hypothesis, lifting `WireBridge.verifyBytesPinnedWeak_of_outerRoot`). -/
theorem verifyBytesPinnedWeakOf_of_outerRootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G (fun _ => 0) k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedWeakOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOfWith_of_outerRootG G (qlog := fun _ => 0) hacc hk hS hgate hstmt hadm hmw htb
    hkb hpb hBrows hBlookup hcov
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_rootG G hacc hk hS ha hP') hpcs

/-- **Strong `Profile.verifyBytesPinnedOf G` from `verifyRootBytesWithFloorG G 1`**, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit
(lifts `WireBridge.verifyBytesPinned_of_outerRoot`). -/
theorem verifyBytesPinnedOf_of_outerRootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOfWith_of_outerRootG G (qlog := Stark.quotientLog) hacc hk hS hgate hstmt hadm
    hmw htb hkb hpb hBrows hBlookup hcov
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hpcs

/-- Segmented outer hop (`outerSegProfile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloorG G 1`, parametric in `qlog` and a multi-arity PCS tensor bridge consuming
`OuterShardFactsG G qlog` (lifts `WireBridge.verifyBytesPinnedWith_seg_of_outerRoot`). -/
theorem verifyBytesPinnedOfWith_seg_of_outerRootG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb =
        true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_seg_of_rootG G hacc hk hS hfriS hnomem hunsegOk hwt hone
    (fun a ha => (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨h, f⟩ := (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact hpcs a i h p P' ha f)

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`)
(lifts `WireBridge.verifyBytesPinned_seg_of_outerRoot`). -/
theorem verifyBytesPinnedOf_seg_of_outerRootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_seg_of_outerRootG G (qlog := Stark.quotientLog) hacc hk hS hfriS hadm
    hmw htb hkb hpb hnomem hunsegOk hwt hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hpcs

/-- Pinned tiling2 outer hop (`outerTiling2Profile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloorG G 1`, parametric in `qlog` and a multi-arity PCS tensor bridge consuming
`OuterShardFactsG G qlog` (lifts `WireBridge.verifyBytesPinnedWith_tiling2_of_outerRoot`). -/
theorem verifyBytesPinnedOfWith_tiling2_of_outerRootG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinnedOfWith qlog G kb cb (Wire.encodeMessages #[]) pb =
        true ∧
      (outerTiling2Profile k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2_of_rootG G hacc hk hS hfriS hmk hrom hempty hone
    (fun a ha => (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨h, f⟩ := (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact hpcs a i h p P' ha f)

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerTiling2Profile k S` (`Preset.ultraZk`,
`L = 10`) (lifts `WireBridge.verifyBytesPinned_tiling2_of_outerRoot`). -/
theorem verifyBytesPinnedOf_tiling2_of_outerRootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (AcceptG.challenger3V6BatchOf G)
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          (WireBridgeG.shardStateG G k S a i) P').state S.fri
        (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinnedOf G kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2_of_outerRootG G (qlog := Stark.quotientLog) hacc hk hS hfriS hadm
    hmw htb hkb hpb hmk hrom hempty hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hpcs

/-- General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyBatchBytesCoreG G 1`
(lifts `WireBridge.verifyBytesPinnedWith_of_outerCore`). -/
theorem verifyBytesPinnedOfWith_of_outerCoreG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOfWith_of_outerRootG G (verifyRootBytesG_of_core G hacc) hk hS hgate hstmt hadm
    hmw htb hkb hpb hBrows hBlookup hcov hqdom hpcs

/-- General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyMultiStarkProofPureG G`, also
recording the concrete packed BLAKE3 digest equalities for `kb` and `cb`
(lifts `WireBridge.verifyBytesPinnedWith_of_outerRecursionEntry`). -/
theorem verifyBytesPinnedOfWith_of_outerRecursionEntryG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, hcore⟩ := (EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc
  exact ⟨verifyBytesPinnedOfWith_of_outerCoreG G hcore hk hS hgate hstmt hadm hmw htb hkb hpb
    hBrows hBlookup hcov hqdom hpcs, hs, hcl⟩

/-- Strong `Profile.verifyBytesPinnedOf G` from `verifyBatchBytesCoreG G 1`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit
(lifts `WireBridge.verifyBytesPinned_of_outerCore`). -/
theorem verifyBytesPinnedOf_of_outerCoreG (G : ByteOracleFn)
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOf_of_outerRootG G (verifyRootBytesG_of_core G hacc) hk hS hgate hstmt hadm hmw
    htb hkb hpb hBrows hBlookup hcov hqdom hpcs

/-- Strong `Profile.verifyBytesPinnedOf G` from `verifyMultiStarkProofPureG G`, also recording the
concrete packed BLAKE3 digest equalities for `kb` and `cb`
(lifts `WireBridge.verifyBytesPinned_of_outerRecursionEntry`). -/
theorem verifyBytesPinnedOf_of_outerRecursionEntryG (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFactsG G Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
        (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, hcore⟩ := (EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc
  exact ⟨verifyBytesPinnedOf_of_outerCoreG G hcore hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom hpcs, hs, hcl⟩

/-! ## Section 3: Closed Multi-Arity Outer-Hop Wire Bridge (`WireBridge.OuterHopWireBridge`) -/

open Cryptix.CertiFRI.Exec.Stark in
/-- Derive `inputLayoutOk` directly from `OuterShardFactsG G qlog`, generalizing
`inputLayoutOk_of_shardG` from `shardMirrorShapeOk` (`logFinalPolyLen = 0`, `maxLogArity = 1`) to
arbitrary `logFinalPolyLen` and `maxLogArity` via `OuterPcsMirrorShape`
(lifts `WireBridge.inputLayoutOk_of_outerShardFacts`). -/
theorem inputLayoutOk_of_outerShardFactsG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P') :
    inputLayoutOk (Struct.mirrorShardArgsG G m mb i p) S.fri
      (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true := by
  let bc := batchChallengesG G m mb.headers mb.messages mb.pinned
  let pinsM := nextPins (restPinsN mb.pinned i)
  let pins := a.pinned.getD i #[]
  let ζ := (mainChallenges (AcceptG.challenger3V6BatchOf G)
    (WireBridgeG.shardStateG G k S a i) P').zeta
  let z0 := (zOfG G (v6BatchInit k) S a).1
  have hrel := f.keyRel
  have hchk := f.keyCheck
  have hs := f.toPinned
  have hrank := f.ranked
  have hfixed := f.fixedOk
  have hp1 := f.pinning
  have hok := f.shardOk
  have hP := f.shardRel
  have hpr : ExtListListRel pinsM pins := pins_rel f.batchRel.2 i
  have hshape := f.shapeOk
  have hpins := f.shardPins
  have hfa := f.fixedActive
  have hlay := f.proofLayout
  have hbuf := f.pcsBuffer
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 := by
    have hlb4 : k.params.logBlowup ≤ 4 := by
      rw [← hrel.1.1]
      exact (OuterHopMulti.verifyShardG_floorParams G hok).2.2.2.2.1
    intro kc hkc
    exact (keyCircuits_of_check hchk hlb4 kc hkc).2.2
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m h i p bc.input bc.lch bc.fch bc.z0 pinsM).ok = 1 from hok)
  obtain ⟨hsc, hsp, -⟩ := Struct.verifyShardG_select G hok
  have hpo := hsa.pinned_openings_ok
  rw [hp1] at hpo
  obtain ⟨-, hnone, hsome⟩ := pinnedOpenings_parts hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hcl := f.claimsShape
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  have hshapeEq := claimShape_openingClaimsPinnedWith S P' hshape hfixed ζ z0 pins hpins
  have hdeg : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  rw [hdeg] at hshapeEq
  have hlb : S.fri.logBlowup = m.params.logBlowup := by
    rw [toPinnedSystem_fri hs, hrel.1.1]
    rfl
  have hLD : natListToList p.logDegrees = P'.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  obtain ⟨hasz, hldsz, -, -⟩ := shapeOk_facts hshape
  have htl := toList_openingClaimsPinned S P' ζ z0 pins
  have hsize3 : (openingClaimsPinned S P' ζ z0 pins).size =
      3 + ((openingClaimsPinned S P' ζ z0 pins).toList.drop 3).length := by
    have := congrArg List.length htl
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] at this
    omega
  have hAprep : (Struct.mirrorShardArgsG G m mb i p).prepOpt =
      (pinnedOpenings 1 bc.z0 p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt := by
    show (pinnedOpenings m.params.pinning _ _ _ _ _ _ _ _).prepOpt = _
    rw [hp1]
  have hmax : (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0 =
      (Struct.mirrorShardArgsG G m mb i p).logGmax :=
    f.mirrorShape.logGmaxEq.symm
  have hn : logMaxHeight S.fri.logBlowup (claimShape (openingClaimsPinned S P' ζ z0 pins)) =
      (Struct.mirrorShardArgsG G m mb i p).logGmax := by
    rw [hlb, logMaxHeight_eq hsd, hmax]
  have hall : ∀ x ∈ natListToList p.logDegrees,
      x + m.params.logBlowup ≤ (Struct.mirrorShardArgsG G m mb i p).logGmax := by
    intro x hx
    rw [← hmax, natListToList_heightsAll]
    exact le_foldr_max (List.mem_map_of_mem hx)
  have hprepD : prepDepth (Struct.mirrorShardArgsG G m mb i p) ≤
      (Struct.mirrorShardArgsG G m mb i p).logGmax := by
    show heightsMax (heightsPrep p.logDegrees m.params.logBlowup
      (selectActivePrep m.prepIndices p.active).prepIndices) ≤ _
    rw [heightsMax_eq_foldr, natListToList_heightsPrep]
    refine foldr_max_le fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hall y (prepLds_mem _ _ y hy)
  have hcount : (openingClaimsPinned S P' ζ z0 pins).size =
      3 + prepCount (Struct.mirrorShardArgsG G m mb i p).prepOpt := by
    rw [hsize3, hAprep]
    rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨_, r, -, hpp⟩
    · have h3 : (openingClaimsPinned S P' ζ z0 pins).toList.drop 3 = [] := by
        have hfix' := hFix
        rw [hnone hpp] at hfix'
        exact hfix'
      rw [h3, hnone hpp]
      rfl
    · obtain ⟨-, hpo'⟩ := hsome r hpp
      have hfix' := hFix
      rw [hpo'] at hfix'
      obtain ⟨_, _, h3, -⟩ := hfix'
      rw [h3, hpo']
      rfl
  have hio : P'.openingProof.inputOpenings.size = (openingClaimsPinned S P' ζ z0 pins).size := by
    have hl := hlay
    simp only [proofLayoutOk, Bool.and_eq_true, beq_iff_eq] at hl
    rw [hl.1]
    simp [claimShape]
    rfl
  have hne : (activeIndices P'.active).length ≠ 0 := by
    have hcl' := hcl
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcl'
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (claimShape (openingClaimsPinned S P' ζ z0 pins)).flatten := by
      cases hh : (claimShape (openingClaimsPinned S P' ζ z0 pins)).flatten with
      | nil => rw [hh] at hfl; simp at hfl
      | cons x _ => exact ⟨x, List.mem_cons_self⟩
    have h1 := hsd.1 x hx
    rw [hLD] at h1
    have hpos := List.length_pos_of_mem h1
    rw [Array.length_toList] at hpos
    omega
  have hF := hP.2.2.2.2.2.2.1
  have hW := (inputWidthsOk_spec _ _ _ _ _).mp f.mirrorShape.inputWidths
  change inputLayoutOk (Struct.mirrorShardArgsG G m mb i p) S.fri
    (openingClaimsPinned S P' ζ z0 pins) P'.openingProof = true
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hcount, hn⟩, hprepD⟩, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, (openingClaimsPinned S P' ζ z0 pins)[b]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hb⟩
  obtain ⟨o, ho⟩ : ∃ o, P'.openingProof.inputOpenings[b]? = some o :=
    ⟨_, Array.getElem?_eq_getElem (hio ▸ hb)⟩
  rw [hc, ho]
  show batchLayoutOk _ _ _ b c o = true
  obtain ⟨bo, hbo, hrelo⟩ := LRel.getElem?_some_right hF.2.2.1
    (show P'.openingProof.inputOpenings.toList[b]? = some o by rw [Array.getElem?_toList]; exact ho)
  obtain ⟨w, hwb, hwo⟩ : ∃ w,
      [keyMainWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits,
        keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices][b]? = some w ∧
        OpeningWidths bo w := by
    rcases hW with hW | hW
    · obtain ⟨w, hw1, hw2⟩ := LRel.getElem?_some hW hbo
      refine ⟨w, ?_, hw2⟩
      have hb3 : b < 3 := by simpa using (List.getElem?_eq_some_iff.mp hw1).1
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals simpa using hw1
    · exact LRel.getElem?_some hW hbo
  have hcomm : ∀ {j : Nat} {c' : CommitmentOpening GoldilocksExt3 Digest},
      (openingClaimsPinned S P' ζ z0 pins)[j]? = some c' → j < 3 →
      c'.commitment = [P'.stage1Commit, P'.stage2Commit, P'.quotientCommit].getD j default := by
    intro j c' hjc hj
    rw [← Array.getElem?_toList, htl] at hjc
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hjc
      subst hjc
      rfl
  obtain rfl | rfl | rfl | rfl | h4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b := by omega
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.1
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_widths, keyMainWidths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.mainWidth) fun _ _ _ hcRel =>
        hcRel.1
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.1
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_widths, keyStage2Widths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.stage2Width)
        fun _ _ _ hcRel => hcRel.2.2.2.2.2.2.2.2.2
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.2.1
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_widths, keyQuotientWidths_eq]
      refine selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.quotientDegree * 3)
        fun x y hy hcRel => ?_
      rw [hcRel.2.2.2.1, quotientDegreeOf_eq (hK y hy)]
      show _ = (max y.maxConstraintDegree 2 - 1).nextPowerOfTwo * 3
      omega
  · rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨cm, r, hmc, hpp⟩
    · exfalso
      rw [hcount, hAprep, hnone hpp] at hb
      simp [prepCount] at hb
    obtain ⟨happ, hpo'⟩ := hsome r hpp
    have hfix' := hFix
    rw [hpo'] at hfix'
    obtain ⟨c4, fl, h3, hmat, hlds, hround⟩ := hfix'
    obtain ⟨dg, hdg, hcm⟩ : ∃ dg, S.preprocessedCommit = some dg ∧
        cm = .cons (digestBytesOf dg) .nil := by
      have hcr := hrel.2.2.1
      rw [hmc] at hcr
      rcases (pinnedSystem_spec hs).2 with ⟨hk0, -⟩ | ⟨_, dg, hk0, hcap, hsys⟩
      · rw [hk0] at hcr; exact hcr.elim
      · rw [hk0] at hcr
        refine ⟨dg, hsys, ?_⟩
        simp only [CommitRel, hcap] at hcr
        cases cm with
        | nil => simp [digestBytesListToList, LRel] at hcr
        | cons x rest =>
          cases rest with
          | cons _ _ => simp [digestBytesListToList, LRel] at hcr
          | nil =>
            simp only [digestBytesListToList, LRel, DigestRel, and_true] at hcr
            rw [hcr]
    have hcc : c = c4 := by
      have h0 : ((openingClaimsPinned S P' ζ z0 pins).toList.drop 3)[0]? = some c := by
        rw [List.getElem?_drop]
        simpa using hc
      rw [h3] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0.symm
    subst hcc
    have hc4 : c.commitment = dg := by
      have hd := drop3_openingClaimsPinned P' ζ z0 pins hdg
      rw [h3] at hd
      simp only [List.cons.injEq, and_true] at hd
      rw [hd]
    have hfl : fl ≠ [] := by
      intro h0
      rw [h0] at hround
      have hr0 : r ≠ .nil := by
        rintro rfl
        have hsh' := hshape
        unfold Stark.shapeOkWith at hsh'
        simp only [Bool.and_eq_true, beq_iff_eq] at hsh'
        have hcommitEq : S.preprocessedCommit.isNone =
            ((S.preprocessedIndices.toList.filter Option.isSome).length == 0) :=
          hsh'.1.1.1.1.1.1.1.2
        have hPprep : P'.preprocessedOpened.size =
            (S.preprocessedIndices.toList.filter Option.isSome).length :=
          hsh'.1.1.1.1.1.1.2
        have hprel := hP.2.2.2.2.2.2.2.2.1
        rw [hpp] at hprel
        have hsz0 : P'.preprocessedOpened.size = 0 := by
          cases hpl : P'.preprocessedOpened.toList with
          | nil => rw [← Array.length_toList, hpl]; rfl
          | cons _ _ => simp only [PrepRel, RoundRel, openedRoundToList, hpl, LRel] at hprel
        rw [hdg, Option.isNone_some, ← hPprep, hsz0] at hcommitEq
        cases hcommitEq
      have hne' := appendPinRows_round_ne hr0 happ
      cases hh : openedRoundToList (appendPinRows r (splitPins
          (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices pinsM).fixeds).round with
      | nil => exact hne' hh
      | cons _ _ => rw [hh] at hround; exact hround
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · show optCommitCap m.prepCommit = _
      rw [hmc, hc4]
      exact hcm
    · rw [claimShape_getD hc, batchDims_size, List.length_map, hmat, List.length_map]
      exact fun h0 => hfl (List.eq_nil_of_length_eq_zero h0)
    · rw [claimShape_getD hc, batchDims_heights, List.map_map, hmat, List.map_map]
      show _ = natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)
      rw [natListToList_heightsPrep, hlds, List.map_map, hlb]
      rfl
    · show (natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)).foldr max 0 =
          heightsMax (heightsPrep p.logDegrees m.params.logBlowup
            (selectActivePrep m.prepIndices p.active).prepIndices)
      exact (heightsMax_eq_foldr _).symm
    · rw [hshapeEq, starkShapePinned_getD3 _ _ _ _ hdg, batchDims_widths, fixedShapesPinned_widths,
        certSel_range_eq_active S hasz hfa, keyPrepWidths_eq,
        activeSel_eq hrel hchk hs hP.1 hsc hsp, List.filterMap_map]
      rfl
  · exfalso
    have : prepCount (Struct.mirrorShardArgsG G m mb i p).prepOpt ≤ 1 := by
      cases (Struct.mirrorShardArgsG G m mb i p).prepOpt <;> simp [prepCount]
    omega

/-- Multi-arity tensor PCS acceptance for one shard under oracle `G` directly from
`OuterShardFactsG G qlog` and `shardCanonicalScheduleOk`
(lifts `WireBridge.verifyClaimsFromTensorMultiArity_of_outerShardFacts`). -/
theorem verifyClaimsFromTensorMultiArity_of_outerShardFactsG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G)
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        (WireBridgeG.shardStateG G k S a i) P').state S.fri
      (WireBridgeG.shardClaimsG G k S a i P') P'.openingProof = true :=
  OuterHopMulti.verifyClaimsFromTensorMultiArity_of_mirror_pinnedG G f.keyRel f.keyCheck f.toPinned
    f.ranked f.fixedOk f.pinning f.shardOk f.shardRel f.batchChalRel f.shardLt f.shardBufSize
    f.z0Rel (pins_rel f.batchRel.2 i) f.shapeOk f.shardPins f.fixedActive hc f.tensorCap
    f.claimsShape f.pcsLayout f.witnessBytes (pcsBufferOkMulti_of_scheduleOfShape f.pcsBuffer)
    (inputLayoutOk_of_outerShardFactsG G f) f.openedBytes

/-- **Per-shard PCS obligation (`OuterShardPcsOkG G P.multiArity`) from `OuterShardFactsG G qlog`
and `shardCanonicalScheduleOk`** (uniform over `1 ≤ m.params.maxLogArity ≤ 3`, lifting
`WireBridge.outerShardPcsOk_of_facts`). -/
theorem outerShardPcsOkG_of_facts (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    {P : Profile}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true)
    (hma : P.multiArity = decide (1 < k.params.maxLogArity)) :
    OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
      (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i := by
  have hma' : P.multiArity = (Pinned.aiurProfile k).multiArity := hma
  rw [OuterShardPcsOkG, hma']
  exact OuterHopMulti.pcs_of_mirror_pinned_multiG G f.keyRel f.keyCheck f.toPinned f.ranked
    f.fixedOk f.pinning f.shardOk f.shardRel f.batchChalRel f.shardLt f.shardBufSize f.z0Rel
    (pins_rel f.batchRel.2 i) f.shapeOk f.shardPins f.fixedActive hc f.tensorCap f.claimsShape
    f.pcsLayout f.witnessBytes (pcsBufferOkMulti_of_scheduleOfShape f.pcsBuffer)
    (inputLayoutOk_of_outerShardFactsG G f) f.openedBytes

private theorem outerShardPcsOkG_of_gate (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {kb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) (hgate : KeyChecks.pinnedGateOk P S = true)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (a : PinnedBatch) (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
    (P' : Wire.ShardProof) (_ : decodeBatchPinned pb = some a)
    (f : OuterShardFactsG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P') :
    OuterShardPcsOkG G P.multiArity S P' (a.pinned.getD i #[])
      (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i := by
  have hfri : P.fri = S.fri := by
    simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, decide_eq_true_eq] at hgate
    exact hgate.2.symm
  exact outerShardPcsOkG_of_facts G f (shardCanonicalScheduleOk_of_batch hcan f.proofAt)
    (profile_multiArity_eq_of_fri hS hfri)

/-! ### Closed general outer-root bridges (`verifyRootBytesWithFloorG G 1`) -/

/-- **General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyRootBytesWithFloorG G 1`**,
uniform over `1 ≤ maxLogArity ≤ 3`, with the PCS callback discharged given
`rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWith_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOfWith_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOfWith_of_outerRootG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom (outerShardPcsOkG_of_gate G hS hgate hcan)

/-- **Weak `Profile.verifyBytesPinnedWeakOf G` from `verifyRootBytesWithFloorG G 1`**, uniform over
`1 ≤ maxLogArity ≤ 3`, with no quotient-domain bound and the PCS callback discharged from
`rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWeak_of_outerRoot_multi`). -/
theorem verifyBytesPinnedWeakOf_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWeakOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWeakOf_of_outerRootG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov (outerShardPcsOkG_of_gate G hS hgate hcan)

/-- **Strong `Profile.verifyBytesPinnedOf G` from `verifyRootBytesWithFloorG G 1`**, uniform over
`1 ≤ maxLogArity ≤ 3`, assuming `ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active
circuit and `rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinned_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOf_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOf_of_outerRootG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov hqdom (outerShardPcsOkG_of_gate G hS hgate hcan)

/-! ### Closed `outerSegProfile` and `outerSegProfileBalanced` bridges -/

/-- Segmented outer hop (`outerSegProfile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloorG G 1`, parametric in `qlog`, with the PCS callback discharged from
`rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWith_seg_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOfWith_seg_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfile k S).verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb =
        true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_seg_of_outerRootG G hacc hk hS hfriS hadm hmw htb hkb hpb hnomem hunsegOk
    hwt hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFactsG G f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Weak `Profile.verifyBytesPinnedWeakOf G` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`)
(lifts `WireBridge.verifyBytesPinnedWeak_seg_of_outerRoot_multi`). -/
theorem verifyBytesPinnedWeakOf_seg_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfile k S).verifyBytesPinnedWeakOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_seg_of_outerRoot_multiG G (qlog := fun _ => 0) hacc hk hS hfriS hadm hmw
    htb hkb hpb hnomem hunsegOk hwt hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_rootG G hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`)
(lifts `WireBridge.verifyBytesPinned_seg_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOf_seg_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfile k S).verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOf_seg_of_outerRootG G hacc hk hS hfriS hadm hmw htb hkb hpb hnomem hunsegOk hwt
    hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFactsG G f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Segmented outer hop (`outerSegProfileBalanced k S`, `Preset.balanced`, `L = 8`) from
`verifyRootBytesWithFloorG G 1`, parametric in `qlog`
(lifts `WireBridge.verifyBytesPinnedWith_segBalanced_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOfWith_segBalanced_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_segBalanced_of_rootG G hacc hk hS hfriS hnomem hunsegOk hwt hone
    (fun a ha => (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨_, f⟩ := (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact verifyClaimsFromTensorMultiArity_of_outerShardFactsG G f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt))

/-- Weak `Profile.verifyBytesPinnedWeakOf G` for `outerSegProfileBalanced k S`
(`Preset.balanced`, `L = 8`)
(lifts `WireBridge.verifyBytesPinnedWeak_segBalanced_of_outerRoot_multi`). -/
theorem verifyBytesPinnedWeakOf_segBalanced_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedWeakOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedOfWith_segBalanced_of_outerRoot_multiG G (qlog := fun _ => 0) hacc hk hS hfriS
    hadm hmw htb hkb hpb hnomem hunsegOk hwt hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_rootG G hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerSegProfileBalanced k S`
(`Preset.balanced`, `L = 8`)
(lifts `WireBridge.verifyBytesPinned_segBalanced_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOf_segBalanced_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true := by
  rw [Profile.verifyBytesPinnedOf_eq_with]
  exact verifyBytesPinnedOfWith_segBalanced_of_outerRoot_multiG G (qlog := Stark.quotientLog) hacc
    hk hS hfriS hadm hmw htb hkb hpb hnomem hunsegOk hwt hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hcan

/-! ### Closed `outerTiling2Profile` and `outerTiling2ProfileBalanced` bridges -/

/-- Pinned tiling2 outer hop (`outerTiling2Profile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloorG G 1`, parametric in `qlog`, with the PCS callback discharged from
`rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWith_tiling2_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOfWith_tiling2_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2Profile k S).verifyBytesPinnedOfWith qlog G kb cb (Wire.encodeMessages #[]) pb =
        true ∧
      (outerTiling2Profile k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2_of_outerRootG G hacc hk hS hfriS hadm hmw htb hkb hpb hmk hrom
    hempty hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFactsG G f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Weak `Profile.verifyBytesPinnedWeakOf G` for `outerTiling2Profile k S`
(`Preset.ultraZk`, `L = 10`)
(lifts `WireBridge.verifyBytesPinnedWeak_tiling2_of_outerRoot_multi`). -/
theorem verifyBytesPinnedWeakOf_tiling2_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2Profile k S).verifyBytesPinnedWeakOf G kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedWeakOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2_of_outerRoot_multiG G (qlog := fun _ => 0) hacc hk hS hfriS hadm
    hmw htb hkb hpb hmk hrom hempty hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_rootG G hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerTiling2Profile k S`
(`Preset.ultraZk`, `L = 10`)
(lifts `WireBridge.verifyBytesPinned_tiling2_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOf_tiling2_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2Profile k S).verifyBytesPinnedOf G kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOf_tiling2_of_outerRootG G hacc hk hS hfriS hadm hmw htb hkb hpb hmk hrom hempty
    hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFactsG G f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Pinned tiling2 outer hop (`outerTiling2ProfileBalanced k S`, `Preset.balanced`, `L = 8`) from
`verifyRootBytesWithFloorG G 1`, parametric in `qlog`
(lifts `WireBridge.verifyBytesPinnedWith_tiling2Balanced_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOfWith_tiling2Balanced_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedOfWith qlog G kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedOfWith qlog G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2Balanced_of_rootG G hacc hk hS hfriS hmk hrom hempty hone
    (fun a ha => (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨_, f⟩ := (outerPrePcs_and_facts_of_rootG G hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact verifyClaimsFromTensorMultiArity_of_outerShardFactsG G f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt))

/-- Weak `Profile.verifyBytesPinnedWeakOf G` for `outerTiling2ProfileBalanced k S`
(`Preset.balanced`, `L = 8`)
(lifts `WireBridge.verifyBytesPinnedWeak_tiling2Balanced_of_outerRoot_multi`). -/
theorem verifyBytesPinnedWeakOf_tiling2Balanced_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedWeakOf G kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedWeakOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedOfWith_tiling2Balanced_of_outerRoot_multiG G (qlog := fun _ => 0) hacc hk hS
    hfriS hadm hmw htb hkb hpb hmk hrom hempty hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_rootG G hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinnedOf G` for `outerTiling2ProfileBalanced k S`
(`Preset.balanced`, `L = 8`)
(lifts `WireBridge.verifyBytesPinned_tiling2Balanced_of_outerRoot_multi`). -/
theorem verifyBytesPinnedOf_tiling2Balanced_of_outerRoot_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedOf G kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedOf G kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] := by
  rw [Profile.verifyBytesPinnedOf_eq_with]
  exact verifyBytesPinnedOfWith_tiling2Balanced_of_outerRoot_multiG G (qlog := Stark.quotientLog)
    hacc hk hS hfriS hadm hmw htb hkb hpb hmk hrom hempty hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hcan

/-! ### Closed `verifyBatchBytesCoreG G 1` and `verifyMultiStarkProofPureG G` bridges -/

/-- General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyBatchBytesCoreG G 1`, with the PCS
callback discharged from `rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWith_of_outerCore_multi`). -/
theorem verifyBytesPinnedOfWith_of_outerCore_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOfWith_of_outerCoreG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom (outerShardPcsOkG_of_gate G hS hgate hcan)

/-- Weak `Profile.verifyBytesPinnedWeakOf G` from `verifyBatchBytesCoreG G 1`, with no
quotient-domain bound and the PCS callback discharged from `rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWeak_of_outerCore_multi`). -/
theorem verifyBytesPinnedWeakOf_of_outerCore_multiG (G : ByteOracleFn)
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWeakOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWeakOf_of_outerRoot_multiG G (verifyRootBytesG_of_core G hacc) hk hS hgate hstmt
    hadm hmw htb hkb hpb hBrows hBlookup hcov hcan

/-- Strong `Profile.verifyBytesPinnedOf G` from `verifyBatchBytesCoreG G 1`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit and
`rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinned_of_outerCore_multi`). -/
theorem verifyBytesPinnedOf_of_outerCore_multiG (G : ByteOracleFn)
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedOf_of_outerCoreG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov hqdom (outerShardPcsOkG_of_gate G hS hgate hcan)

/-- General `Profile.verifyBytesPinnedOfWith qlog G` from `verifyMultiStarkProofPureG G`, recording
the concrete packed BLAKE3 digest equalities for `kb` and `cb`, with the PCS callback discharged
from `rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWith_of_outerRecursionEntry_multi`). -/
theorem verifyBytesPinnedOfWith_of_outerRecursionEntry_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedOfWith qlog G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd :=
  verifyBytesPinnedOfWith_of_outerRecursionEntryG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
    hBrows hBlookup hcov hqdom (outerShardPcsOkG_of_gate G hS hgate hcan)

/-- Weak `Profile.verifyBytesPinnedWeakOf G` from `verifyMultiStarkProofPureG G`, recording the
concrete packed BLAKE3 digest equalities for `kb` and `cb`, with no quotient-domain bound and the
PCS callback discharged from `rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinnedWeak_of_outerRecursionEntry_multi`). -/
theorem verifyBytesPinnedWeakOf_of_outerRecursionEntry_multiG (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWeakOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, hcore⟩ := (EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc
  exact ⟨verifyBytesPinnedWeakOf_of_outerCore_multiG G hcore hk hS hgate hstmt hadm hmw htb hkb hpb
    hBrows hBlookup hcov hcan, hs, hcl⟩

/-- Strong `Profile.verifyBytesPinnedOf G` from `verifyMultiStarkProofPureG G`, recording the
concrete packed BLAKE3 digest equalities for `kb` and `cb`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit and
`rootCanonicalScheduleOk kb pb = true`
(lifts `WireBridge.verifyBytesPinned_of_outerRecursionEntry_multi`). -/
theorem verifyBytesPinnedOf_of_outerRecursionEntry_multiG (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedOf G kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd :=
  verifyBytesPinnedOf_of_outerRecursionEntryG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom (outerShardPcsOkG_of_gate G hS hgate hcan)

/-! ## Section 4: `keyedDigest` Recovery Checks -/

private theorem mirrorShardArgsG_keyedDigest (m : SysKey) (mb : StarkWire.BatchProof) (i : Nat)
    (p : StarkWire.ShardProof) :
    Struct.mirrorShardArgsG keyedDigest m mb i p = mirrorShardArgs m mb i p := by
  unfold Struct.mirrorShardArgsG mirrorShardArgs Struct.shardPcsArgsG shardPcsArgs
  simp only [batchChallengesG_keyedDigest, shardFiatShamirG_keyedDigest]

theorem outerShardPcsOkG_keyedDigest (ma : Bool) (sys : System Goldilocks Digest)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) :
    OuterShardPcsOkG keyedDigest ma sys P pinsA z0 s shard =
      OuterShardPcsOk ma sys P pinsA z0 s shard := by
  unfold OuterShardPcsOkG OuterShardPcsOk AcceptG.v6InputMmcsOf AcceptG.v6FriMmcsOf
    v6InputMmcs v6FriMmcs
  rw [ByteOracle.baseHasherOf_keyedDigest, ByteOracle.ext3HasherOf_keyedDigest]
  rfl

theorem outerBatchPcsOkG_keyedDigest (ma : Bool) (k : Key) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) :
    OuterBatchPcsOkG keyedDigest ma k sys mb a = OuterBatchPcsOk ma k sys mb a := by
  unfold OuterBatchPcsOkG OuterBatchPcsOk
  simp only [outerShardPcsOkG_keyedDigest, zOfG_keyedDigest, lcOfG_keyedDigest]

theorem outerShardPrePcsQG_keyedDigest_iff (qlog : Circuit Goldilocks → Nat)
    (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) :
    OuterShardPrePcsQG keyedDigest qlog sys P pinsA z0 s shard ↔
      OuterShardPrePcsQ qlog sys P pinsA z0 s shard :=
  ⟨fun f => ⟨f.bufSize, f.shape, f.zeta, f.pinPoint, f.tensorCap⟩,
   fun f => ⟨f.bufSize, f.shape, f.zeta, f.pinPoint, f.tensorCap⟩⟩

theorem outerShardFactsG_keyedDigest_iff (qlog : Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch)
    (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) :
    OuterShardFactsG keyedDigest qlog k m S mb a i h p P ↔
      OuterShardFacts qlog k m S mb a i h p P := by
  have haccEq : Struct.PcsArgs.AcceptsG keyedDigest (Struct.mirrorShardArgsG keyedDigest m mb i p) =
      (mirrorShardArgs m mb i p).Accepts := by
    rw [mirrorShardArgsG_keyedDigest]
    exact EntryBuffers.pcsAcceptsG_keyedDigest _
  have hshEq : (verifyShardWithFloorG keyedDigest 1 m h i p
      (batchChallengesG keyedDigest m mb.headers mb.messages mb.pinned).input
      (batchChallengesG keyedDigest m mb.headers mb.messages mb.pinned).lch
      (batchChallengesG keyedDigest m mb.headers mb.messages mb.pinned).fch
      (batchChallengesG keyedDigest m mb.headers mb.messages mb.pinned).z0
      (nextPins (restPinsN mb.pinned i))).ok =
    (verifyShardWithFloor 1 m h i p
      (batchChallenges m mb.headers mb.messages mb.pinned).input
      (batchChallenges m mb.headers mb.messages mb.pinned).lch
      (batchChallenges m mb.headers mb.messages mb.pinned).fch
      (batchChallenges m mb.headers mb.messages mb.pinned).z0
      (nextPins (restPinsN mb.pinned i))).ok := by
    simp only [batchChallengesG_keyedDigest, verifyShardWithFloorG_keyedDigest]
  constructor
  · intro f
    exact
      { keyRel := f.keyRel, keyCheck := f.keyCheck, toPinned := f.toPinned, pinning := f.pinning
        ranked := f.ranked, fixedOk := f.fixedOk, batchRel := f.batchRel, headerAt := f.headerAt
        proofAt := f.proofAt, certProofAt := f.certProofAt, shardLt := f.shardLt
        shardRel := f.shardRel, shardOk := hshEq ▸ f.shardOk
        pcsArgsAccepts := haccEq ▸ f.pcsArgsAccepts
        batchChalRel := by
          simpa only [batchChallengesG_keyedDigest, lcOfG_keyedDigest] using f.batchChalRel
        z0Rel := by simpa only [batchChallengesG_keyedDigest, zOfG_keyedDigest] using f.z0Rel
        firstSize := f.firstSize, pinnedSize := f.pinnedSize, shardBufSize := f.shardBufSize
        pcsBuffer := f.pcsBuffer, shapeOk := f.shapeOk, zetaOk := f.zetaOk
        pinningPoint := f.pinningPoint, shardPins := f.shardPins, fixedActive := f.fixedActive
        tensorCap := f.tensorCap, proofLayout := f.proofLayout, claimsShape := f.claimsShape
        pcsLayout := by
          simpa only [mirrorShardArgsG_keyedDigest, WireBridgeG.shardClaimsG_keyedDigest] using
            f.pcsLayout
        witnessBytes := f.witnessBytes, openedBytes := f.openedBytes, mirrorShape := f.mirrorShape
        friRel := f.friRel }
  · intro f
    exact
      { keyRel := f.keyRel, keyCheck := f.keyCheck, toPinned := f.toPinned, pinning := f.pinning
        ranked := f.ranked, fixedOk := f.fixedOk, batchRel := f.batchRel, headerAt := f.headerAt
        proofAt := f.proofAt, certProofAt := f.certProofAt, shardLt := f.shardLt
        shardRel := f.shardRel, shardOk := hshEq.symm ▸ f.shardOk
        pcsArgsAccepts := haccEq.symm ▸ f.pcsArgsAccepts
        batchChalRel := by
          simpa only [batchChallengesG_keyedDigest, lcOfG_keyedDigest] using f.batchChalRel
        z0Rel := by simpa only [batchChallengesG_keyedDigest, zOfG_keyedDigest] using f.z0Rel
        firstSize := f.firstSize, pinnedSize := f.pinnedSize, shardBufSize := f.shardBufSize
        pcsBuffer := f.pcsBuffer, shapeOk := f.shapeOk, zetaOk := f.zetaOk
        pinningPoint := f.pinningPoint, shardPins := f.shardPins, fixedActive := f.fixedActive
        tensorCap := f.tensorCap, proofLayout := f.proofLayout, claimsShape := f.claimsShape
        pcsLayout := by
          simpa only [mirrorShardArgsG_keyedDigest, WireBridgeG.shardClaimsG_keyedDigest] using
            f.pcsLayout
        witnessBytes := f.witnessBytes, openedBytes := f.openedBytes, mirrorShape := f.mirrorShape
        friRel := f.friRel }

/-! ## Section 5: Axiom Checks -/

/-- info: 'WireBridgeG.OuterHopWeak.verifyBytesPinnedOf_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedOf_of_outerRoot_multiG

/-- info: 'WireBridgeG.OuterHopWeak.verifyBytesPinnedWeakOf_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWeakOf_of_outerRoot_multiG

/-- info: 'WireBridgeG.OuterHopWeak.verifyBytesPinnedOf_seg_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedOf_seg_of_outerRoot_multiG

/-- info: 'WireBridgeG.OuterHopWeak.verifyBytesPinnedOf_tiling2_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedOf_tiling2_of_outerRoot_multiG

/-- info: 'WireBridgeG.OuterHopWeak.verifyBytesPinnedOf_of_outerRecursionEntry_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedOf_of_outerRecursionEntry_multiG

end WireBridgeG.OuterHopWeak
