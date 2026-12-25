import IxCCAiur.Compression.WireBridge.OuterHopBudget
import IxCCAiur.Compression.WireBridge.RecursionEntry
import Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

/-! # Outer-hop pinned byte-level acceptance (`WireBridge.OuterHopAccept`)

Generalizes `WireBridge.Accept` and `WireBridge.AcceptBatch` from `Pinned.aiurProfile` (and its
`Pinned.keyOk` gate) to arbitrary pinned profiles `P : Profile` — in particular `outerSegProfile`
and `outerTiling2Profile` (plus their `Preset.balanced` counterparts) — producing both the
`qlog`-parametric `P.verifyBytesPinnedWith qlog` and the strong `P.verifyBytesPinned`
(`qlog = Stark.quotientLog`), parametric in the multi-arity PCS tensor acceptance lemma
`verifyClaimsFromTensorMultiArity`.

Key design points:

* **No `Pinned.keyOk`**: `k.params.stage1Pinning = true` is obtained directly from
  `k.toPinnedSystem = some S`, `k.params.logBlowup ≤ 4` from `verifyBatchWithFloor 1`
  (`verifyBatch_keyLogBlowup_le`), and the circuit-shape obligation (`GraphEarlier`,
  `1 ≤ lookupGroupSize`, `maxConstraintDegree ≤ 33`) from `decodeKey_check` via
  `keyCircuits_of_check`.
* **Automatic residual and fixed-row alignment**: `residual_of_root_outer` and
  `prepAligned_of_root_outer` discharge both obligations without `Pinned.keyOk`.
* **Unified mirror entry points**: `verifyRootBytes_of_core` and `verifyBatchBytesCore_of_root`
  connect `verifyBatchBytesCore 1`, `verifyRootBytesWithFloor 1`, and
  `verifyMultiStarkProofPure` (preserving packed BLAKE3 digest equalities).
* **Profile specializations**: `verifyBytesPinnedWith_seg_of_root` /
  `verifyBytesPinned_seg_of_root` (also concluding `Pinned.batchPolicyOk`, `messagesOk`, and
  `batchRowsOk`) and `verifyBytesPinnedWith_tiling2_of_root` /
  `verifyBytesPinned_tiling2_of_root` (concluding `headers.size = 1`, `messages = #[]`, and
  acceptance at both `Pinned.proofMessagesBytes pb` and `Wire.encodeMessages #[]`), plus
  `Preset.balanced` variants.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark

/-! ## Entry-point equivalence (`verifyBatchBytesCore` ↔ `verifyRootBytesWithFloor`) -/

/-- An accepting run of `verifyBatchBytesCore` is an accepting run of `verifyRootBytesWithFloor`
with zero reserved words and the statement digest of `kb` and `cb` (definitionally matching
`MirrorAccepts` at `ef = 1` on `ofBytes`). -/
theorem verifyRootBytes_of_core {ef : Nat} {kb cb pb : ByteList}
    (h : verifyBatchBytesCore ef kb cb pb = 1) :
    verifyRootBytesWithFloor ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [verifyRootBytesWithFloor_stmt_eq_entry]
  exact verifyMultiStarkProofWithFloor_eq_one_iff.mpr ⟨rfl, rfl, h⟩

/-- Any accepting run of `verifyRootBytesWithFloor` accepts `verifyBatchBytesCore`. -/
theorem verifyBatchBytesCore_of_root
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (h : verifyRootBytesWithFloor ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    verifyBatchBytesCore ef kb cb pb = 1 := by
  unfold verifyRootBytesWithFloor at h
  dsimp only at h
  split_ifs at h
  unfold verifyBatchBytesCore
  rename_i _ _ hs hc hb hv
  simp [hs, hc, hb, hv, h]

/-! ## Residual, fixed-row alignment, and key-circuit shapes without `Pinned.keyOk` -/

/-- Residual sum vanishes for any accepted root batch with `k.toPinnedSystem = some S`, without
requiring `Pinned.keyOk`. -/
theorem residual_of_root_outer
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S)
    (hfirst : (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64) :
    (a.batch.proofs.foldl (fun total proof => total + residual proof)
      (messagesAccumulator (lcOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.1
        (msgsOf a)).2 == 0) = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hba1 hvb
  have htot := verifyBatchWithFloor_total hvb
  obtain ⟨-, -, -, hbch, hmacc, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hmacc hshs hbch htot
  obtain ⟨-, hlch, hfch, -⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch
  have hm := (messagesAcc_bridge hlch hfch hrelB.1.2.1 hmacc).2
  have hsum := verifyShards_lastAcc _ _ _ _ _ _ _ _ _ a.batch.proofs.toList _ hrelB.1.2.2 hm.symm
    hshs
  rw [(toF3_eq_zero_iff _).mpr htot, Array.foldl_toList] at hsum
  rw [GoldilocksExt3.beq_iff_toModel, GoldilocksExt3.toModel_zero]
  exact hsum.symm

/-- Fixed-row alignment `PrepAligned` for every shard of an accepted root batch with
`k.toPinnedSystem = some S`, without requiring `Pinned.keyOk`. -/
theorem prepAligned_of_root_outer
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      PrepAligned (readSystem (ofBytes kb.data.toList)).val S p P := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hvb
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
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP'] at hP1; cases hP1
  exact prepAligned_of_parts hrank hidx (verifyShard_ood hok).2.1 hPrel.1
    hPrel.2.2.2.2.2.2.2.2.1

/-- Key-circuit shape bounds extracted from `decodeKey` and the mirror's production security floor,
without requiring `Pinned.keyOk`. -/
theorem keyCircuits_of_root_outer
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) :
    ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33 := by
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  exact keyCircuits_of_check (decodeKey_check hk) (verifyBatch_keyLogBlowup_le hrel hvb).1

/-! ## Multi-arity outer-hop shard and batch obligations -/

/-- Per-shard obligations prior to the PCS tensor check (and excluding `PrepAligned`, which is
discharged automatically by `prepAligned_of_root_outer`). -/
structure OuterShardPrePcsQ (qlog : Circuit Goldilocks → Nat)
    (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true

/-- Per-shard PCS tensor acceptance for `verifyClaimsFromTensorMultiArity` (when `ma = true`) or
`verifyClaimsFromTensor` (when `ma = false`). -/
def OuterShardPcsOk (ma : Bool) (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop :=
  (if ma then
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
          P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
          (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pinsA) P.openingProof
    else
      verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
          P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
          (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pinsA) P.openingProof)
    = true

/-- Batch-level pre-PCS obligations for an outer-hop pinned batch: the two preamble challenger
buffers and `OuterShardPrePcsQ` at every shard. (`residual` and `PrepAligned` are derived from
mirror acceptance.) -/
structure OuterBatchPrePcsQ (qlog : Circuit Goldilocks → Nat)
    (k : Key) (sys : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Prop where
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    OuterShardPrePcsQ qlog sys P (a.pinned.getD i #[])
      (zOf (v6BatchInit k) sys a).1 (lcOf (v6BatchInit k) sys a).2.2 i

/-- Batch-level PCS obligation across all shards, dispatching on `ma`. -/
def OuterBatchPcsOk (ma : Bool) (k : Key) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    OuterShardPcsOk ma sys P (a.pinned.getD i #[])
      (zOf (v6BatchInit k) sys a).1 (lcOf (v6BatchInit k) sys a).2.2 i

/-- Construct `OuterBatchPcsOk true` from a direct `verifyClaimsFromTensorMultiArity` lemma
(the exact signature produced by a multi-arity PCS tensor bridge). -/
theorem outerBatchPcsOk_multiArity {k : Key} {sys : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (h : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k sys a i) P).state sys.fri
        (shardClaims k sys a i P) P.openingProof = true) :
    OuterBatchPcsOk true k sys mb a :=
  fun i p P hp hP => by simpa [OuterShardPcsOk, shardState, shardClaims] using h i p P hp hP

/-- `OuterBatchPrePcsQ` instantiated at the shipped `Stark.quotientLog`. -/
abbrev OuterBatchPrePcs := OuterBatchPrePcsQ Stark.quotientLog

/-! ## General profile acceptance (`verifyBatchPinnedWith`, `verifyBytesPinnedWith`, `verifyBytesPinned`) -/

/-- **CertiFRI's pinned batch verifier for an arbitrary profile `P` and `qlog`**, without
`Pinned.keyOk`, given `OuterBatchPrePcsQ` and `OuterBatchPcsOk P.multiArity`. -/
theorem verifyBatchPinnedWith_of_root_outer {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {a : PinnedBatch} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hob : OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : OuterBatchPcsOk P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBatchPinnedWith qlog (v6BatchInit k) S a = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hba1 hvb
  obtain ⟨hn0, hn65, hplen, hbch, hmacc, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨hpins1, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hmacc hshs hbch
  obtain ⟨-, hlch, hfch, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hob.firstSize hob.pinnedSize hbch
  have hHlen : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := by
    rw [hrelB.1.1.length_eq, Array.length_toList]
  have hPlen : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hK := keyCircuits_of_root_outer hacc hk
  have hprepAll := prepAligned_of_root_outer hacc hk ha hS
  have hres := residual_of_root_outer hacc hk ha hS hob.firstSize hob.pinnedSize
  rw [profile_verifyBatchPinnedWith]
  refine verifyBatchPinned_of_parts _ _ _ _ ?_ ?_ ?_ ?_ ?_ hres
  · rw [← hHlen, ← shardHeaderListLen_eq]; exact hn0
  · rw [← hHlen, ← hPlen, ← shardHeaderListLen_eq, ← shardProofListLen_eq, hplen]
  · refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine verifyShardsWithFloor_headers _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne0
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShard_ood hok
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
    have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih)
      (List.getElem?_eq_getElem hip)
    rw [Nat.zero_add] at hok
    have hpElem := List.getElem?_eq_getElem hip
    have hobi := hob.shards i _ _ hpElem hP'
    have hpcsi := hpcs i _ _ hpElem hP'
    have hprepi := hprepAll i _ _ hpElem hP'
    have hsh : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      omega
    exact shardOkPinned_of_verifyShard _ hrel hS hok hHrel hPrel hlch hfch hch hsh hobi.bufSize hK
      hprepi hobi.shape hobi.zeta hobi.pinPoint hobi.tensorCap hpcsi

/-- **General `Profile.verifyBytesPinnedWith qlog` from `verifyRootBytesWithFloor 1`**, at an
arbitrary pinned profile `P` satisfying `KeyChecks.pinnedGateOk P S = true` and
`P.statementChecks = false`, without requiring `Pinned.keyOk`. -/
theorem verifyBytesPinnedWith_of_root_outer {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPcsOk P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hgate
  obtain ⟨⟨hzk, hst1⟩, hfri⟩ := hgate
  obtain ⟨hrel, ⟨cs, hcs, hcrel⟩, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb hsame
  obtain ⟨hrows, hbud, hlog⟩ := verifyBatch_rowChecks hvb
  obtain ⟨hpairs, -⟩ := verifyBatch_messageChecks hvb
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  have hcl : Cryptix.CertiFRI.P3.batchClaims a.batch = cs := by
    refine batchClaims_eq hrelB.1.1 hcrel ?_
    rw [← verifyBatchWithFloor_claims hvb]
    exact (assertSameClaims_eq_one_iff _ _).mp hsame
  obtain ⟨input, lch, fch, z0, acc, hsh⟩ := verifyBatchWithFloor_shards hvb
  have hfix : Admissible.fixedActiveOk S a.batch.preamble = true :=
    fixedActiveOk_of_verifyShards hrel hS hrelB.1.1 hsh
  have hpow : P.powWitnessesCanonical a.batch = true :=
    powWitnessesCanonical_of_powWitnessesOk hS hfri
      (powWitnessesOk_bridge hrel hrelB.1.2.2 (verifyBatch_pow hvb))
  have hrb : Admissible.rowBudgetOk S P.bounds a.batch.preamble = true := by
    refine outerRowBudgetOk_bridge hrel hS hrelB.1.1 hrows hbud hlog ?_ hBlookup
    rw [hrel.1.1, hrel.1.2.2.2.2.1]; exact hBrows
  have hpre : P.pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true,
      Bool.or_eq_true]
    exact ⟨⟨hcov a ha, Or.inr hfix, hpow⟩, hrb⟩
  have hcore := verifyBatchPinnedWith_of_root_outer (P := P) hacc hk ha hS (hob a ha) (hpcs a ha)
  unfold Profile.verifyBytesPinnedWith
  simp only [hzk, hst1, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hk, hS, hfri,
    ne_eq, not_true_eq_false, hcs, hdm, ha, hpre, hcore, carriesStatement, hcl, decide_true,
    Profile.statementAdmitted, hstmt, Bool.not_false, Bool.true_or, Bool.and_self]

/-- **Strong `Profile.verifyBytesPinned` from `verifyRootBytesWithFloor 1`** (at the shipped
`qlog = Stark.quotientLog`). -/
theorem verifyBytesPinned_of_root_outer
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcs k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPcsOk P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true := by
  rw [Profile.verifyBytesPinned_eq_with]
  exact verifyBytesPinnedWith_of_root_outer (qlog := Stark.quotientLog) hacc hk hS hgate hstmt
    hBrows hBlookup hcov hob hpcs

/-- Preset-indexed variant of `verifyBytesPinnedWith_of_root_outer` for
`pre ∈ {binary, balanced, ultraZk}`. -/
theorem verifyBytesPinnedWith_of_root_preset {qlog : Circuit Goldilocks → Nat} {pre : Preset}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpre : pre.pinned = true) (hfriP : pre.friOk P = true)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hBrows : outerRowsBudget pre.listBound ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPcsOk P.multiArity k S (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true := by
  have hfri : S.fri = P.fri := by
    simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, decide_eq_true_eq] at hgate
    exact hgate.2
  have hfk := toPinnedSystem_fri hS
  have hlb : k.params.logBlowup = P.fri.logBlowup := by rw [← hfri, hfk]; rfl
  have hnq : k.params.numQueries = P.fri.numQueries := by rw [← hfri, hfk]; rfl
  refine verifyBytesPinnedWith_of_root_outer hacc hk hS hgate hstmt ?_ hBlookup hcov hob hpcs
  rw [hlb, hnq, rowsBudgetOfPreset_eq_of_preset hpre hfriP]
  exact hBrows

/-! ## Specializations to `outerSegProfile` and `outerTiling2Profile` -/

private theorem verifyBytesPinnedWith_segCore {qlog : Circuit Goldilocks → Nat} {pre : Preset}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {P : Profile}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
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
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨a, ha, hrelB, hmsg, hrows, -, -, hpol⟩ :=
    verifyRootBytesWithFloor_outerPolicy hacc hk hpin hnomem hunsegOk hwt
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb hsame
  rw [verifyBatchWithFloor_claims hvb] at hsame
  have hone' : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (CompressWrapPure.batchClaims (readBatchProof 1 (ofBytes pb.data.toList)).val.headers) = 1 := by
    rwa [(assertSameClaims_eq_one_iff _ _).mp hsame]
  have hgate : KeyChecks.pinnedGateOk P S = true := by
    simp [KeyChecks.pinnedGateOk, hzk, hst1, hfriS]
  refine ⟨verifyBytesPinnedWith_of_root_preset hacc hk hS hpre hfriP hgate hstmt
    (by rw [hB]; exact Nat.le_refl _) (by rw [hB]; exact Nat.le_refl _) ?_ hob ?_,
    hpol, a, ha, hmsg, hrows⟩
  · intro a' ha'; rw [ha] at ha'; cases ha'
    rw [hB]
    exact preambleCoveredOk_seg hrel hvb hrelB.1.1 hrelB.1.2.1 hone'
  · intro a' ha'
    rw [hma]
    exact outerBatchPcsOk_multiArity (fun i p P' hp hP' => hpcs a' i p P' ha' hp hP')

/-- **Segmented outer hop (`outerSegProfile k S`, `Preset.ultraZk`, `L = 10`)**, parametric in
`qlog` and a multi-arity PCS tensor acceptance lemma. Also concludes `Pinned.batchPolicyOk`,
`Pinned.messagesOk`, and `Pinned.batchRowsOk`. -/
theorem verifyBytesPinnedWith_seg_of_root {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_segCore (pre := .ultraZk) (P := outerSegProfile k S) hacc hk hS rfl
    (outerSegProfile_friOk k S) hfriS rfl rfl rfl rfl (outerSegProfile_multiArity k S)
    hnomem hunsegOk hwt hone hob hpcs

/-- Strong `Profile.verifyBytesPinned` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`). -/
theorem verifyBytesPinned_seg_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcs k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_seg_of_root (qlog := Stark.quotientLog) hacc hk hS hfriS hnomem hunsegOk
    hwt hone hob hpcs

/-- Segmented outer hop (`outerSegProfileBalanced k S`, `Preset.balanced`, `L = 8`), parametric in
`qlog`. -/
theorem verifyBytesPinnedWith_segBalanced_of_root {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb)
        pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_segCore (pre := .balanced) (P := outerSegProfileBalanced k S) hacc hk hS rfl
    (outerSegProfileBalanced_friOk k S) hfriS rfl rfl rfl rfl
    (outerSegProfileBalanced_multiArity k S) hnomem hunsegOk hwt hone hob hpcs

private theorem verifyBytesPinnedWith_tiling2Core {qlog : Circuit Goldilocks → Nat} {pre : Preset}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {P : Profile}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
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
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    P.verifyBytesPinnedWith qlog kb cb (Wire.encodeMessages #[]) pb = true ∧
      P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb hsame
  rw [verifyBatchWithFloor_claims hvb] at hsame
  have hone' : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (CompressWrapPure.batchClaims (readBatchProof 1 (ofBytes pb.data.toList)).val.headers) = 1 := by
    rwa [(assertSameClaims_eq_one_iff _ _).mp hsame]
  obtain ⟨hcovA, hs1, hm0⟩ :=
    preambleCoveredOk_tiling2 (S := S) (L := pre.listBound) hrel hvb hrelB.1.1 hrelB.1.2.1 hone'
      hmk hrom hempty
  have hgate : KeyChecks.pinnedGateOk P S = true := by
    simp [KeyChecks.pinnedGateOk, hzk, hst1, hfriS]
  have hpm : P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true := by
    refine verifyBytesPinnedWith_of_root_preset hacc hk hS hpre hfriP hgate hstmt
      (by rw [hB]; exact Nat.le_refl _)
      (by rw [hB]; exact lookupRowsBudget_aiur_le_tiling2 k S) ?_ hob ?_
    · intro a' ha'; rw [ha] at ha'; cases ha'; rwa [hB]
    · intro a' ha'; rw [hma]
      exact outerBatchPcsOk_multiArity (fun i p P' hp hP' => hpcs a' i p P' ha' hp hP')
  have hemp : P.verifyBytesPinnedWith qlog kb cb (Wire.encodeMessages #[]) pb = true := by
    rwa [← proofMessagesBytes_eq_empty ha hm0]
  exact ⟨hemp, hpm, a, ha, hs1, hm0⟩

/-- **Pinned tiling2 outer hop (`outerTiling2Profile k S`, `Preset.ultraZk`, `L = 10`)**,
parametric in `qlog` and a multi-arity PCS tensor acceptance lemma. Concludes single-shard
(`headers.size = 1`), zero messages (`messages = #[]`), and acceptance at both
`Wire.encodeMessages #[]` and `Pinned.proofMessagesBytes pb`. -/
theorem verifyBytesPinnedWith_tiling2_of_root {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinnedWith qlog kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedWith qlog kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2Core (pre := .ultraZk) (P := outerTiling2Profile k S) hacc hk hS rfl
    (outerTiling2Profile_friOk k S) hfriS rfl rfl rfl rfl (outerTiling2Profile_multiArity k S)
    hmk hrom hempty hone hob hpcs

/-- Strong `Profile.verifyBytesPinned` for `outerTiling2Profile k S` (`Preset.ultraZk`,
`L = 10`). -/
theorem verifyBytesPinned_tiling2_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcs k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinned kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2_of_root (qlog := Stark.quotientLog) hacc hk hS hfriS hmk hrom
    hempty hone hob hpcs

/-- Pinned tiling2 outer hop (`outerTiling2ProfileBalanced k S`, `Preset.balanced`, `L = 8`),
parametric in `qlog`. -/
theorem verifyBytesPinnedWith_tiling2Balanced_of_root {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hob : ∀ a, decodeBatchPinned pb = some a →
      OuterBatchPrePcsQ qlog k S (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a i p P', decodeBatchPinned pb = some a →
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedWith qlog kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedWith qlog kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2Core (pre := .balanced) (P := outerTiling2ProfileBalanced k S)
    hacc hk hS rfl (outerTiling2ProfileBalanced_friOk k S) hfriS rfl rfl rfl rfl
    (outerTiling2ProfileBalanced_multiArity k S) hmk hrom hempty hone hob hpcs

end WireBridge
