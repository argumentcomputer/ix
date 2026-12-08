import IxCCAiur.Compression.Refine.StarkVerifier.OodRep
import IxCCAiur.Compression.Refine.Rep.Wire

/-! # Discharging the out-of-domain side conditions (`Refine.StarkVerifier`)

* `oodKeyOk_of_trailer`: well-formed circuits whose fixed-trace indices pass the key reader's
  trailer check (`trailerShapeOk`) satisfy `OodKeyOk`;
* `oodKeyOk_select`: selecting a shard's active circuits and indices (`selectActiveCircuits`,
  `selectActivePrep`) keeps `OodKeyOk`;
* `roundShort_of_ok`, `prepShort_of_ok`: rounds the proof reader accepts (`OpenedRoundOk`,
  `PrepOptOk`, row lengths below `2^32`) are short;
* `readU16LE_val_lt`: the key reader's `u16` fields are below `2^16`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open StarkWire CompressWrapPure

theorem readLeNatAux_val_lt : ∀ (rem : Nat) (s : ByteList) (shift acc : Nat), acc < shift →
    (readLeNatAux rem s shift acc).val < shift * 256 ^ rem
  | 0, s, shift, acc, h => by simp [readLeNatAux]; exact h
  | rem + 1, .nil, shift, acc, h => by
    simp only [readLeNatAux]
    have : 0 < shift * 256 ^ (rem + 1) := Nat.mul_pos (by omega) (by positivity)
    exact this
  | rem + 1, .cons b rest, shift, acc, h => by
    simp only [readLeNatAux]
    split
    · have ih := readLeNatAux_val_lt rem rest (shift * 256) (acc + b * shift) (by
        have : b * shift ≤ 255 * shift := Nat.mul_le_mul_right _ (by omega)
        omega)
      calc _ < shift * 256 * 256 ^ rem := ih
        _ = shift * 256 ^ (rem + 1) := by ring
    · exact Nat.mul_pos (by omega) (by positivity)

theorem readU16LE_val_lt (s : ByteList) : (readU16LE s).val < 2 ^ 16 := by
  have := readLeNatAux_val_lt 2 s 1 0 (by omega)
  simpa [readU16LE_eq_readLeNatAux] using this

/-- **Selecting the active circuits keeps the out-of-domain loop's key conditions**: the
circuits and fixed-trace indices `selectActiveCircuits` and `selectActivePrep` keep are kept in
pairs. -/
theorem oodKeyOk_select : ∀ (cs : SysCircuitList) (is : OptIdxList) (active : NatList),
    OodKeyOk cs is → (selectActiveCircuits cs active).ok = 1 →
    (selectActivePrep is active).ok = 1 →
    OodKeyOk (selectActiveCircuits cs active).circuits (selectActivePrep is active).prepIndices
  | .nil, _, active, _, hc, _ => by
    cases active with
    | nil => simp [selectActiveCircuits, OodKeyOk]
    | cons _ _ => simp [selectActiveCircuits] at hc
  | .cons c cs, .nil, active, _, hc, hp => by
    cases active with
    | nil => simp [selectActiveCircuits] at hc
    | cons b as => simp [selectActivePrep] at hp
  | .cons c cs, .cons p ps, .nil, _, hc, _ => by simp [selectActiveCircuits] at hc
  | .cons c cs, .cons p ps, .cons b as, hk, hc, hp => by
    obtain ⟨hw, hpi, hrest⟩ := hk
    simp only [selectActiveCircuits, selectActivePrep] at hc hp ⊢
    by_cases hb : b = 0
    · subst hb
      by_cases hph : c.prepHeight = 0
      · cases p with
        | noIdx =>
          simp only [hph, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            at hc hp ⊢
          exact oodKeyOk_select cs ps as hrest hc hp
        | someIdx _ => simp at hp
      · simp [hph] at hc
    · have hb' : (b == 0) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hc hp ⊢
      exact ⟨hw, hpi, oodKeyOk_select cs ps as hrest hc hp⟩

theorem oodKeyOk_of_trailer : ∀ (cs : SysCircuitList) (is : OptIdxList),
    (∀ c ∈ cs.toL, CircuitWf c) → trailerShapeOk cs is = 1 → OodKeyOk cs is
  | .nil, _, _, _ => by simp [OodKeyOk]
  | .cons c cs, .nil, _, h => by simp [trailerShapeOk] at h
  | .cons c cs, .cons i is, hw, h => by
    have hc : CircuitWf c := hw c (by simp [SysCircuitList.toL])
    have hrest : ∀ c' ∈ cs.toL, CircuitWf c' := fun c' hc' => hw c' (by simp [SysCircuitList.toL, hc'])
    by_cases hph : c.prepHeight = 0
    · cases i with
      | noIdx =>
        simp [trailerShapeOk, hph] at h
        exact ⟨hc, .inl rfl, oodKeyOk_of_trailer cs is hrest h⟩
      | someIdx j => simp [trailerShapeOk, hph] at h
    · cases i with
      | noIdx => simp [trailerShapeOk, hph] at h
      | someIdx j =>
        simp [trailerShapeOk, hph] at h
        exact ⟨hc, .inr hph, oodKeyOk_of_trailer cs is hrest h⟩

/-! ## The proof reader bounds the opened rows -/

theorem extVecOk_short {row : ExtGlList} (h : Refine.ExtVecOk row) : extGlListLen row < p := by
  have := h.2
  unfold p
  have : (2 : Nat) ^ 32 < Aiur.Library.U32.Goldilocks.modulus := by decide
  omega

theorem mem_rows_ok : ∀ {m : ExtGlListList} {row : ExtGlList}, Refine.ExtListListAll m →
    row ∈ m.toL → Refine.ExtVecOk row
  | .nil, _, _, hm => by simp [ExtGlListList.toL] at hm
  | .cons x rest, row, ⟨hx, hr⟩, hm => by
    simp only [ExtGlListList.toL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hx
    · exact mem_rows_ok hr hm

theorem mem_round_ok : ∀ {r : OpenedRound} {m : ExtGlListList}, Refine.OpenedRoundAll r →
    m ∈ r.toL → Refine.ExtVecVecOk m
  | .nil, _, _, hm => by simp [OpenedRound.toL] at hm
  | .cons x rest, m, ⟨hx, hr⟩, hm => by
    simp only [OpenedRound.toL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hx
    · exact mem_round_ok hr hm

/-- **An opened round the proof reader accepts is short.** -/
theorem roundShort_of_ok {r : OpenedRound} (h : Refine.OpenedRoundOk r) : RoundShort r :=
  fun _ hm _ hrow => extVecOk_short (mem_rows_ok (mem_round_ok h.1 hm).1 hrow)

theorem prepShort_of_ok {po : PreprocessedOpt} (h : Refine.PrepOptOk po) : PrepShort po := by
  cases po with
  | noPreprocessed => trivial
  | somePreprocessed r => exact roundShort_of_ok h

end Refine.StarkVerifier
