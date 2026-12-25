import IxCCAiur.Compression.WireBridge.AcceptCore
import IxCCAiur.Compression.WireBridge.MmcsHash

/-! # One shard of CertiFRI's pinned batch verifier from the mirror's (`WireBridge.AcceptShard`)

`shardOkPinned_of_verifyShard`: when the mirror's `verifyShardWithFloor` accepts a shard, CertiFRI's
`shardOkPinned` accepts the related header and shard proof, given the conjuncts of
`checkAfterChallengesPinned` that read the opening proof and the shape of the proof:

* `shapeOk` (the proof's shape against the system);
* `zetaOk`, `pinningPointOk` and `tensorCapOk`;
* the PCS check `verifyClaimsFromTensorMultiArity` (or `verifyClaimsFromTensor`) on
  `openingClaimsPinned`;

and the hypotheses of `constraintsOk_of_verifyShard`. The rest is the mirror's: the header's
bitmap, stage-1 commitment and log heights are the proof's (`verifyShard_ood`, with
`bits_unique`, `capRel_unique` and `lrelEq_unique`), the claims' lookup sum is defined
(`claimsAcc_bridge`), and the constraint checks hold (`constraintsOk_of_verifyShard`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

theorem bits_unique : ∀ {ns : List Nat} {a b : List Bool}, LRel BitRel ns a → LRel BitRel ns b →
    a = b
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => absurd h id
  | [], [], _ :: _, _, h => absurd h id
  | _ :: _, [], _, h, _ => absurd h id
  | _ :: _, _ :: _, [], _, h => absurd h id
  | _ :: _, x :: _, y :: _, ha, hb => by
    have hxy : x = y := by
      have h := ha.1.symm.trans hb.1
      cases x <;> cases y <;> simp_all
    rw [hxy, bits_unique ha.2 hb.2]

theorem lrelEq_unique : ∀ {ns : List Nat} {a b : List Nat}, LRel Eq ns a → LRel Eq ns b → a = b
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => absurd h id
  | [], [], _ :: _, _, h => absurd h id
  | _ :: _, [], _, h, _ => absurd h id
  | _ :: _, _ :: _, [], _, h => absurd h id
  | _ :: _, _ :: _, _ :: _, ha, hb => by
    rw [← ha.1, ← hb.1, lrelEq_unique ha.2 hb.2]

theorem capRel_unique {l : DigestBytesList} {a b : Digest} (ha : CapRel l a) (hb : CapRel l b) :
    a = b := by
  unfold CapRel at ha hb
  rw [ha] at hb
  exact digestBytesOf_injective (DigestBytesList.cons.inj hb).1

/-- **One shard.** If the mirror's `verifyShardWithFloor` accepts the shard `p` with header
`header`, CertiFRI's `shardOkPinned` accepts the related header `H` and proof `P` from a
challenger state related to the mirror's, given the shape and opening-proof conjuncts and the
hypotheses of `constraintsOk_of_verifyShard`. -/
theorem shardOkPinned_of_verifyShard (ma : Bool) {e : Nat} {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e m header shard p input lch fch z0m pins).ok = 1)
    {H : Stark.ShardHeader Goldilocks Digest} (hH : HeaderRel header H)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma z0 : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hprep : ∀ j, j < (activeIndices P.active).length →
      (prepRowsAt p.preprocessedOpened (selectActivePrep m.prepIndices p.active).prepIndices j).ok
        ≠ 0 →
      LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prep
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 0 #[]) ∧
        LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prepNext
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 1 #[]))
    {pinsA : Array (Array GoldilocksExt3)}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hzeta : zetaOk P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      = true)
    (hpp : pinningPointOk sys.fri.logBlowup P z0 = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pinsA)) = true)
    (hpcs : (if ma then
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
      = true) :
    shardOkPinnedWith qlog ma v6InputMmcs v6FriMmcs challenger3V6Batch sys s beta gamma z0 shard H
      pinsA P = true := by
  obtain ⟨-, -, -, hca, -, hact, hs1, hld, -⟩ := verifyShard_ood hok
  obtain ⟨hacc1, hacc2⟩ := claimsAcc_bridge hb hg hH.2.2.2 hca
  have hcons := constraintsOk_of_verifyShard hrel hs hok hP hb hg hch hsh hsz hacc2.symm hK hprep
  have hA : H.active = P.active := by
    apply Array.ext'
    have h1 := hH.1
    rw [hact] at h1
    exact bits_unique h1 hP.1
  have hS : H.stage1Commit = P.stage1Commit := by
    have h1 := hH.2.1
    rw [hs1] at h1
    exact capRel_unique h1 hP.2.1
  have hL : H.logDegrees = P.logDegrees := by
    apply Array.ext'
    have h1 := hH.2.2.1
    rw [hld] at h1
    exact lrelEq_unique h1 hP.2.2.2.2.2.1
  unfold shardOkPinnedWith checkAfterChallengesPinned
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨hshape, hA⟩, hS⟩, hL⟩, hacc1, ⟨⟨⟨⟨hzeta, hpp⟩, htc⟩, hpcs⟩, hcons⟩⟩

end WireBridge
