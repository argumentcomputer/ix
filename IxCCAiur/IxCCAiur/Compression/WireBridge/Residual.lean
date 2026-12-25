import IxCCAiur.Compression.WireBridge.AcceptBatch

/-! # The sum of the residuals from the root verifier (`WireBridge.Residual`)

CertiFRI's batch verifier checks that the messages' lookup sum plus the residual of every proof
(the last of its intermediate accumulators, `residual`) is zero. The mirror's `verifyBatchWithFloor`
starts `verifyShardsWithFloor` from the messages' lookup sum `messagesAcc`, adds the last
intermediate accumulator of every accepted shard (`lastAcc`), and rejects unless the total is zero
(`extIsZero`). `residual_of_root` transports that check through the decoders: both sums agree in
the field model (`toF3`, `GoldilocksExt3.toModel`), and `toModel` is injective.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

private theorem ite_batch_ne_zero' {c : Prop} [Decidable c] {a : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else a).ok ≠ 0) :
    ¬ c ∧ a.ok ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

/-- An accepted mirror batch ends its shard loop with a zero lookup sum. -/
theorem verifyBatchWithFloor_total {ef : Nat} {sys : SysKey} {batch : StarkWire.BatchProof}
    (h : (verifyBatchWithFloor ef sys batch).ok ≠ 0) :
    extIsZero (verifyShardsWithFloor ef sys batch.headers batch.proofs batch.pinned 0
        (batchChallenges sys batch.headers batch.messages batch.pinned).input
        (batchChallenges sys batch.headers batch.messages batch.pinned).lch
        (batchChallenges sys batch.headers batch.messages batch.pinned).fch
        (batchChallenges sys batch.headers batch.messages batch.pinned).z0
        (messagesAcc extZero batch.messages
          (batchChallenges sys batch.headers batch.messages batch.pinned).lch
          (batchChallenges sys batch.headers batch.messages batch.pinned).fch).lastAcc).lastAcc
      = 1 := by
  unfold verifyBatchWithFloor at h
  dsimp +zetaHave only at h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨_, h⟩ := ite_batch_ne_zero' h
  obtain ⟨ht, _⟩ := ite_batch_ne_zero' h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at ht
  exact (WireBridge.extIsZero_zero_or_one _).resolve_left ht.2

theorem ite_bad_lastAcc {c : Prop} [Decidable c] {t : VerifyShardOut} {L : ExtGl}
    (h : t.ok = 1 → t.lastAcc = L) :
    (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1 →
      (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).lastAcc = L := by
  by_cases hc : c
  · rw [ite_eq_left hc]; intro h0; cases h0
  · rw [ite_eq_right hc]; exact h

/-- An accepted shard returns the last of its intermediate accumulators. -/
theorem verifyShardWithFloor_lastAcc {e : Nat} {sys : SysKey} {header : StarkWire.ShardHeader}
    {shard : Nat} {proof : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e sys header shard proof input lch fch z0 pins).ok = 1) :
    (verifyShardWithFloor e sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs := by
  revert hok
  unfold verifyShardWithFloor
  dsimp only
  repeat refine ite_bad_lastAcc ?_
  intro _
  rfl

/-- The mirror's `lastAcc` is CertiFRI's last element, zero for an empty list. -/
theorem lastAcc_bridge :
    ∀ (xs : ExtGlList) (l : List GoldilocksExt3), LRel ExtRel (extGlListToList xs) l →
      toF3 (lastAcc xs) = GoldilocksExt3.toModel (l.getLast?.getD 0)
  | .nil, [], _ => by
    rw [lastAcc, toF3_extZero]; simp [GoldilocksExt3.toModel_zero]
  | .nil, _ :: _, h => by simp [extGlListToList, LRel] at h
  | .cons _ _, [], h => by simp [extGlListToList, LRel] at h
  | .cons x .nil, [a], h => by
    rw [lastAcc]; exact toF3_of_extRel h.1
  | .cons _ .nil, _ :: _ :: _, h => by simp [extGlListToList, LRel] at h
  | .cons _ (.cons y rest), [_], h => by simp [extGlListToList, LRel] at h
  | .cons _ (.cons y rest), _ :: b :: l, h => by
    rw [lastAcc]
    · rw [lastAcc_bridge (.cons y rest) (b :: l) h.2, List.getLast?_cons_cons]
    · intro hc; cases hc

/-- The residual of a related proof in the field model. -/
theorem residual_bridge {p : StarkWire.ShardProof} {P : Wire.ShardProof} (h : ShardRel p P) :
    toF3 (lastAcc p.intermediateAccs) = GoldilocksExt3.toModel (Stark.residual P) := by
  unfold Stark.residual
  rw [lastAcc_bridge _ _ h.2.2.2.2.1, Array.getLast?_toList]

/-- **The shard loop's sum**: an accepted run of `verifyShardsWithFloor` from `acc` returns, in the
field model, `acc` plus the residuals of the related CertiFRI proofs. -/
theorem verifyShards_lastAcc {e : Nat} {sys : SysKey} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl) (Ps : List Wire.ShardProof) (s : GoldilocksExt3),
      LRel ShardRel (shardProofListToList proofs) Ps → toF3 acc = GoldilocksExt3.toModel s →
      (verifyShardsWithFloor e sys headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      toF3 (verifyShardsWithFloor e sys headers proofs pinned shard input lch fch z0 acc).lastAcc =
        GoldilocksExt3.toModel (Ps.foldl (fun total proof => total + Stark.residual proof) s)
  | .nil, .nil, _, _, _, _, _, _, _, [], _, _, hs, _ => by
    rw [verifyShardsWithFloor]; exact hs
  | .nil, .nil, _, _, _, _, _, _, _, _ :: _, _, h, _, _ => by
    simp [shardProofListToList, LRel] at h
  | .nil, .cons _ _, _, _, _, _, _, _, _, _, _, _, _, hok => by
    rw [verifyShardsWithFloor] at hok; cases hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, hok => by
    rw [verifyShardsWithFloor] at hok; cases hok
  | .cons _ _, .cons _ _, _, _, _, _, _, _, _, [], _, h, _, _ => by
    simp [shardProofListToList, LRel] at h
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, P :: Ps, s, hrel, hs,
      hok => by
    rw [verifyShardsWithFloor] at hok ⊢
    dsimp only at hok ⊢
    split at hok
    · cases hok
    rename_i hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    have hr1 : (verifyShardWithFloor e sys h shard p input lch fch z0 (nextPins pinned)).ok = 1 :=
      (verifyShardWithFloor_ok_zero_or_one _ _ _ _ _ _ _ _ _ _).resolve_left (by simpa using hr)
    have hs' : toF3 (extAdd acc
        (verifyShardWithFloor e sys h shard p input lch fch z0 (nextPins pinned)).lastAcc) =
        GoldilocksExt3.toModel (s + Stark.residual P) := by
      rw [toF3_extAdd, verifyShardWithFloor_lastAcc hr1, hs, residual_bridge hrel.1,
        GoldilocksExt3.toModel_add]
    rw [List.foldl_cons]
    exact verifyShards_lastAcc hrest prest _ _ _ _ _ _ _ Ps _ hrel.2 hs' hok

/-- **CertiFRI's residual check from the root verifier**: if the mirror's root verifier accepts the
bytes `kb`, `cb`, `pb` and CertiFRI decodes them to a key `k` passing `Pinned.keyOk`, its system
`S` and a batch `a`, then the messages' lookup sum plus the residuals of `a`'s proofs is zero.
The hypotheses `hfirst`, `hpinned` bound the challenger buffers of the preamble, as in
`BatchObligations`. -/
theorem residual_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hfirst : (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64) :
    (a.batch.proofs.foldl (fun total proof => total + residual proof)
      (messagesAccumulator (lcOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.1
        (msgsOf a)).2 == 0) = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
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

end WireBridge
