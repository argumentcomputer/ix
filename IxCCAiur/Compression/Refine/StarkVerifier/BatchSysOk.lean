import IxCCAiur.Compression.Refine.StarkVerifier.BatchShardLeaf

/-! # An accepted key has the bounds of `SysOk` (`Refine.StarkVerifier.BatchSysOk`)

`StarkWire.readSystem` reads every parameter, the circuit count and each circuit's widths as a
little-endian `u16` (two bytes, each below `256`), so they are below `2^16`; it accepts the
pinning flag only when it is `0` or `1`; it reads exactly as many circuits and preprocessed
indices as the count says. Hence `sysOk_of_readSystem : (readSystem kb).ok = 1 →
SysOk (readSystem kb).val`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open StarkWire

/-! ## Little-endian reads are bounded -/

theorem readLeNatAux_val_lt' : ∀ (rem : Nat) (s : ByteList) (shift acc : Nat), acc < shift →
    (readLeNatAux rem s shift acc).val < shift * 256 ^ rem
  | 0, s, shift, acc, h => by simpa [readLeNatAux] using h
  | rem + 1, .nil, shift, acc, h => by
    simp only [readLeNatAux]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  | rem + 1, .cons b rest, shift, acc, h => by
    simp only [readLeNatAux]
    split
    · have ih := readLeNatAux_val_lt' rem rest (shift * 256) (acc + b * shift) (by
        have : b * shift ≤ 255 * shift := Nat.mul_le_mul_right _ (by omega)
        omega)
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ rem) 256, ← Nat.mul_assoc]
      exact ih
    · exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

theorem readU16LE_val_lt' (s : ByteList) : (readU16LE s).val < 2 ^ 16 := by
  have := readLeNatAux_val_lt' 2 s 1 0 (by omega)
  simpa [readU16LE_eq_readLeNatAux] using this

theorem readU16Limb_val_lt (s : ByteList) : (readU16Limb s).val < 65536 := by
  have := readLeNatAux_val_lt' 2 s 1 0 (by omega)
  simpa [readU16Limb_eq_readLeNatAux] using this

/-! ## The readers -/

theorem readSysParams_ok {s : ByteList} (h : (readSysParams s).ok ≠ 0) :
    let p := (readSysParams s).val
    p.logBlowup < 2 ^ 16 ∧ p.capHeight < 2 ^ 16 ∧ p.logFinalPolyLen < 2 ^ 16 ∧
      p.maxLogArity < 2 ^ 16 ∧ p.numQueries < 2 ^ 16 ∧ p.commitPowBits < 2 ^ 16 ∧
      p.queryPowBits < 2 ^ 16 ∧ p.pinning < 2 := by
  unfold readSysParams at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> simp_all [readU16Limb_val_lt]

theorem readNodeIdsN_len : ∀ (n : Nat) (s : ByteList), (readNodeIdsN s n).ok ≠ 0 →
    (readNodeIdsN s n).val.toL.length = n
  | 0, s, _ => by simp [readNodeIdsN, NatList.toL]
  | n + 1, s, h => by
    simp only [readNodeIdsN, beq_iff_eq] at h ⊢
    split
    · simp_all
    · rename_i hc
      have h' : (readNodeIdsN (readU16LE s).rest n).ok ≠ 0 := by simpa [hc] using h
      simp [NatList.toL, readNodeIdsN_len n _ h']

theorem readSysLookup_ok {s : ByteList} (h : (readSysLookup s).ok ≠ 0) :
    (readSysLookup s).val.args.toL.length < 2 ^ 16 := by
  unfold readSysLookup at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · simp at h
  · simp at h
  · rw [readNodeIdsN_len _ _ h]
    exact readU16LE_val_lt' _

theorem readSysLookupsN_ok : ∀ (n : Nat) (s : ByteList), (readSysLookupsN s n).ok ≠ 0 →
    (lookupsL (readSysLookupsN s n).val).length = n ∧
      ∀ lk ∈ lookupsL (readSysLookupsN s n).val, lk.args.toL.length < 2 ^ 16
  | 0, s, _ => by simp [readSysLookupsN, lookupsL]
  | n + 1, s, h => by
    simp only [readSysLookupsN, beq_iff_eq] at h ⊢
    split
    · simp_all
    · rename_i hc
      have h' : (readSysLookupsN (readSysLookup s).rest n).ok ≠ 0 := by simpa [hc] using h
      obtain ⟨ih1, ih2⟩ := readSysLookupsN_ok n (readSysLookup s).rest h'
      refine ⟨by simp [lookupsL, ih1], ?_⟩
      intro lk hm
      simp only [lookupsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readSysLookup_ok hc
      · exact ih2 lk hm

theorem readSysCircuit_ok {s : ByteList} (h : (readSysCircuit s).ok ≠ 0) :
    (readSysCircuit s).val.mainWidth < 2 ^ 16 ∧ (readSysCircuit s).val.prepWidth < 2 ^ 16 ∧
      (lookupsL (readSysCircuit s).val.lookups).length < 2 ^ 16 ∧
      ∀ lk ∈ lookupsL (readSysCircuit s).val.lookups, lk.args.toL.length < 2 ^ 16 := by
  unfold readSysCircuit at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  all_goals first | (simp at h; done) | skip
  all_goals
    dsimp only
    simp only [Bool.or_eq_true, beq_iff_eq, Nat.mul_eq_zero, not_or] at h2
    obtain ⟨l1, l2⟩ := readSysLookupsN_ok _ _ h2.1.2
    refine ⟨readU16Limb_val_lt _, readU16Limb_val_lt _, ?_, l2⟩
    rw [l1]
    exact readU16LE_val_lt' _

theorem readSysCircuitsN_ok : ∀ (n : Nat) (s : ByteList), (readSysCircuitsN s n).ok ≠ 0 →
    (circuitsL (readSysCircuitsN s n).val).length = n ∧
      ∀ c ∈ circuitsL (readSysCircuitsN s n).val, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧
        (lookupsL c.lookups).length < 2 ^ 16 ∧
        ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16
  | 0, s, _ => by simp [readSysCircuitsN, circuitsL]
  | n + 1, s, h => by
    simp only [readSysCircuitsN, beq_iff_eq] at h ⊢
    split
    · simp_all
    · rename_i hc
      have h' : (readSysCircuitsN (readSysCircuit s).rest n).ok ≠ 0 := by simpa [hc] using h
      obtain ⟨ih1, ih2⟩ := readSysCircuitsN_ok n (readSysCircuit s).rest h'
      refine ⟨by simp [circuitsL, ih1], ?_⟩
      intro c hm
      simp only [circuitsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readSysCircuit_ok hc
      · exact ih2 c hm

theorem readOptIdxN_ok : ∀ (n : Nat) (s : ByteList) (hc cnt : Nat),
    (readOptIdxN s hc n cnt).ok ≠ 0 → (optIdxsL (readOptIdxN s hc n cnt).val).length = n
  | 0, s, hc, cnt, _ => by simp [readOptIdxN, optIdxsL]
  | n + 1, s, hc, cnt, h => by
    simp only [readOptIdxN, beq_iff_eq, Bool.and_eq_true] at h ⊢
    split
    · simp_all
    · rename_i h1
      split
      · rename_i h2
        have h' : (readOptIdxN (readU16LE s).rest hc n cnt).ok ≠ 0 := by simpa [h1, h2] using h
        simp [optIdxsL, readOptIdxN_ok n _ hc cnt h']
      · rename_i h2
        split
        · rename_i h3
          have h' : (readOptIdxN (readU16LE s).rest hc n (cnt + 1)).ok ≠ 0 := by
            have h2' : ¬ cnt = 65535 := h3.2 ▸ h2
            simpa [h1, h2, h2', h3] using h
          simp [optIdxsL, readOptIdxN_ok n _ hc (cnt + 1) h']
        · simp_all

/-- **An accepted key has the bounds of `SysOk`.** -/
theorem sysOk_of_readSystem {kb : ByteList} (hok : (readSystem kb).ok = 1) :
    SysOk (readSystem kb).val := by
  revert hok
  unfold readSystem
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · simp
  · split <;> simp
  · split
    · simp
    · intro _
      unfold SysOk
      dsimp only
      have hP : (readSysParams (readDigest (readU16LE (readU16LE (readU16LE kb).rest).rest).rest).rest).ok ≠ 0 :=
        fun e => h1 (by simp [e])
      simp only [beq_iff_eq, Nat.mul_eq_zero, not_or] at h2
      have hC := h2.1.1
      have hI := h2.2
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := readSysParams_ok hP
      obtain ⟨c1, c2⟩ := readSysCircuitsN_ok _ _ hC
      have i1 := readOptIdxN_ok _ _ _ 0 hI
      refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, ?_, ?_, fun c hc => ⟨(c2 c hc).1, (c2 c hc).2.1⟩,
        fun c hc => (c2 c hc).2.2.1, fun c hc => (c2 c hc).2.2.2⟩
      · rw [c1]; exact readU16Limb_val_lt _
      · rw [i1, c1]

end Refine.StarkVerifier
