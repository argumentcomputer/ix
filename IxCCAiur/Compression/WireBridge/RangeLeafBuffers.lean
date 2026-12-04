import IxCCAiur.Compression.WireBridge.TranscriptBuffers

/-! # Transcript inputs of an accepted pinned range leaf -/

namespace WireBridge.TranscriptBuffers

private theorem bytes_of_guard (s : StarkWire.ByteList)
    (h : VerifierEntries.streamFits s VerifierEntries.streamLimit = true) :
    ∃ bs : List UInt8, ofBytes bs = s := by
  have hc := ((VerifierEntries.inputFits_iff s).mp h).2
  clear h
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons b rest ih =>
    obtain ⟨hb, ht⟩ := hc
    obtain ⟨tail, he⟩ := ih ht
    exact ⟨b.toUInt8 :: tail, by simp [ofBytes, he, Nat.toUInt8, Nat.mod_eq_of_lt hb]⟩

private theorem passGuard {c : Prop} [Decidable c] {v : Nat} (h : (if c then 0 else v) = 1) :
    ¬c ∧ v = 1 := by
  by_cases hc : c <;> simp_all

open StarkWire AggregatePure in
/-- A guarded, accepted pinned range leaf supplies the parser premises from the streams on
its own witness. The remaining input conditions are the mirror-to-CertiFRI canonicality
conditions for the decoded headers and local shard proofs. -/
theorem rangeWire_of_leaf {ap : AllowedParams} {outClaim : Digest32Words} {w : AggrStepWitness}
    (hfit : VerifierEntries.aggrStreamsFit w = true)
    (hpin : (readSystem w.rangeVkBytes).val.params.pinning = 1)
    (hok : verifyShapeRangeLeaf 1 ap outClaim w = 1) :
    let rng := aggrParseRange w.outputBytes
    let n := glValBytes rng.hi - glValBytes rng.lo
    let pre := aggrCheckPreamble rng.batchDigest 1 w.rangePreambleBytes
    let ps := readShardProofVecN (readCount w.rangeShardProofsBytes).rest n
    (∀ h ∈ shardHeaderListToList pre.headers, HeaderOk h) →
    (∀ p ∈ shardProofListToList ps.val, ShardOk p) →
    ∃ pb sb a, ofBytes pb = w.rangePreambleBytes ∧ ofBytes sb = w.rangeShardProofsBytes ∧
      RangeWire pb sb a ∧
      LRel HeaderRel (shardHeaderListToList pre.headers) a.batch.preamble.headers.toList ∧
      LRel MessageRel (batchMessageListToList pre.messages) a.batch.preamble.messages.toList ∧
      RoundRel pre.pinned a.pinned ∧ LRel ShardRel (shardProofListToList ps.val) a.batch.proofs.toList := by
  dsimp only
  intro hH hP
  simp only [VerifierEntries.aggrStreamsFit, VerifierEntries.streamsFit, Bool.and_eq_true] at hfit
  obtain ⟨pb, hpb⟩ := bytes_of_guard _ hfit.2.1.2
  obtain ⟨sb, hsb⟩ := bytes_of_guard _ hfit.2.2
  unfold verifyShapeRangeLeaf at hok
  obtain ⟨_, hok⟩ := passGuard hok
  generalize hs : readSystem w.rangeVkBytes = sys at hok hpin
  obtain ⟨_, hok⟩ := passGuard hok
  obtain ⟨_, hok⟩ := passGuard hok
  generalize hr : aggrParseRange w.outputBytes = rng at hok hH hP ⊢
  obtain ⟨_, hok⟩ := passGuard hok
  rw [hpin] at hok
  generalize hpre : aggrCheckPreamble rng.batchDigest 1 w.rangePreambleBytes = pre at hok hH ⊢
  obtain ⟨hpre0, hok⟩ := passGuard hok
  obtain ⟨_, hok⟩ := passGuard hok
  obtain ⟨_, hok⟩ := passGuard hok
  generalize hn : glValBytes rng.hi - glValBytes rng.lo = n at hok hP ⊢
  generalize hcnt : readCount w.rangeShardProofsBytes = cnt at hok hP ⊢
  obtain ⟨hcnt0, hok⟩ := passGuard hok
  generalize hps : readShardProofVecN cnt.rest n = ps at hok hP ⊢
  obtain ⟨hps0, hok⟩ := passGuard hok
  simp only [hn, hps] at hok hps0 hcnt0
  cases he : ps.rest with
  | cons _ _ => rw [he] at hok; cases hok
  | nil =>
    clear hok
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hcnt0
    simp only [beq_iff_eq] at hpre0 hps0
    have preEq : aggrCheckPreamble rng.batchDigest 1 (ofBytes pb) = pre := by rw [hpb, hpre]
    have cntEq : readCount (ofBytes sb) = cnt := by rw [hsb, hcnt]
    have psEq : readShardProofVecN (readCount (ofBytes sb)).rest n = ps := by rw [cntEq, hps]
    obtain ⟨a, hw, hrel⟩ := rangeWire_of_readers rng.batchDigest pb sb n
      (by rw [preEq]; exact hpre0) (by rw [preEq]; exact hH)
      (by rw [cntEq]; exact hcnt0.1) (by rw [cntEq]; exact hcnt0.2)
      (by rw [psEq]; exact hps0) (by rw [psEq]; exact he) (by rw [psEq]; exact hP)
    rw [preEq, psEq] at hrel
    exact ⟨pb, sb, a, hpb, hsb, hw, hrel⟩

end WireBridge.TranscriptBuffers
