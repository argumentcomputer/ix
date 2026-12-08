import IxCCAiur.Compression.Refine.StarkVerifier.BatchShardLeaf
import IxCCAiur.Compression.Refine.Pcs.OpenSide

/-! # Mirror-side facts of the shard verifier (`Refine.StarkVerifier.BatchShardMirror`)

Facts about `verifyShardWithFloor`'s helpers alone, used to match the deployed
`StarkVerifier::verify_shard`'s checks with the mirror's:

* the selected circuits of an accepted selection are as many as the active flags that are set
  (`selectActiveCircuits_len`), and those are at most the number of flags (`countOnes_le`);
* the deployed key checks (`UInt32::less_than_fields` on the parameters and on the three
  soundness sums) are the mirror's parameter checks and `checkSecurityFloor`
  (`checkSecurityFloor_of`);
* `pinnedOpenings` is the pair of rounds `pinStage1`/`pinPrep` the PCS opens, without pinning and,
  under pinning, when `z₀` is usable, the pins split and they fit the rounds
  (`pinnedOpenings_unpinned`, `pinnedOpenings_pinned`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open StarkWire CompressWrapPure
open Refine.Pcs (pinStage1 pinPrep PinsFit)

/-! ## Active circuits -/

theorem countOnes_le : ∀ A : NatList, assertBits A = 1 → countOnes A ≤ natListLen A
  | .nil, _ => by simp [countOnes, natListLen]
  | .cons b rest, h => by
    simp only [assertBits] at h
    split at h
    · rename_i hb
      have := countOnes_le rest h
      simp only [countOnes, natListLen]
      simp only [Bool.or_eq_true, beq_iff_eq] at hb
      omega
    · simp at h

theorem selectActiveCircuits_len : ∀ (C : SysCircuitList) (A : NatList),
    assertBits A = 1 → (selectActiveCircuits C A).ok = 1 →
    sysCircuitListLen (selectActiveCircuits C A).circuits = countOnes A
  | .nil, .nil, _, _ => by simp [selectActiveCircuits, sysCircuitListLen, countOnes]
  | .nil, .cons _ _, _, h => by simp [selectActiveCircuits] at h
  | .cons _ _, .nil, _, h => by simp [selectActiveCircuits] at h
  | .cons c crest, .cons b arest, hb, h => by
    have hb' : (b = 0 ∨ b = 1) ∧ assertBits arest = 1 := by
      simp only [assertBits] at hb
      split at hb
      · rename_i hb01
        simp only [Bool.or_eq_true, beq_iff_eq] at hb01
        exact ⟨hb01, hb⟩
      · simp at hb
    obtain ⟨hb01, hrest⟩ := hb'
    rcases hb01 with rfl | rfl
    · by_cases hph : c.prepHeight = 0
      · simp only [selectActiveCircuits, hph] at h ⊢
        simp only [beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_eq_true,
          ite_false] at h ⊢
        rw [selectActiveCircuits_len crest arest hrest h]
        simp [countOnes]
      · simp [selectActiveCircuits, hph] at h
    · simp only [selectActiveCircuits] at h ⊢
      simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false] at h ⊢
      simp only [sysCircuitListLen, countOnes]
      rw [selectActiveCircuits_len crest arest hrest h]

/-! ## The security floor -/

/-- The deployed key checks of `verify_shard` (as natural-number inequalities) make
`checkSecurityFloor` accept. -/
theorem checkSecurityFloor_of {P : SysParams} (h1 : 0 < P.logBlowup) (h4 : P.logBlowup < 5)
    (hnq : 0 < P.numQueries) (hcp : P.commitPowBits < 33) (hqp : P.queryPowBits < 33)
    (h220 : 219 < P.logBlowup * P.numQueries + P.queryPowBits)
    (hud : 79999 < (match P.logBlowup with
        | 1 => 415 | 2 => 678 | 3 => 830 | _ => 912) * P.numQueries + 1000 * P.queryPowBits)
    (hj : 127999 < (500 * P.logBlowup - 45) * P.numQueries + 1000 * P.queryPowBits)
    (hPreset : (if P.pinning == 1 then (isInnerProvedPreset P || isOuterPinnedProvedPreset P)
        else (isInnerProvedPreset P || isOuterUnpinnedProvedPreset P)) = true) :
    checkSecurityFloor P = 1 := by
  unfold checkSecurityFloor
  dsimp +zetaHave only
  have ha : (decide (P.logBlowup < 1) || decide (P.logBlowup > 4)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hb : ¬ (P.numQueries < 1) := by omega
  have hc : (decide (P.commitPowBits > 32) || decide (P.queryPowBits > 32)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hd : ¬ (P.logBlowup * P.numQueries + P.queryPowBits < 220) := by omega
  have he : ¬ ((if P.logBlowup == 1 then 415 else if P.logBlowup == 2 then 678
      else if P.logBlowup == 3 then 830 else 912) * P.numQueries + 1000 * P.queryPowBits < 80000) := by
    have hlb : P.logBlowup = 1 ∨ P.logBlowup = 2 ∨ P.logBlowup = 3 ∨ P.logBlowup = 4 := by omega
    rcases hlb with h | h | h | h
    · rw [h] at hud ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hud ⊢; omega
    · rw [h] at hud ⊢; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hud ⊢; omega
    · rw [h] at hud ⊢; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hud ⊢; omega
    · rw [h] at hud ⊢; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hud ⊢; omega
  have hf : ¬ ((500 * P.logBlowup - 45) * P.numQueries + 1000 * P.queryPowBits < 128000) := by omega
  simp only [ha, hb, hc, hd, he, hf, Bool.false_eq_true, ↓reduceIte]
  by_cases hpin : (P.pinning == 1) = true
  · simp only [hpin, ↓reduceIte] at hPreset ⊢
    simp [hPreset]
  · simp only [hpin, Bool.false_eq_true, ↓reduceIte] at hPreset ⊢
    simp [hPreset]

/-! ## The rounds the PCS opens -/

theorem pinnedOpenings_unpinned {pinning : Nat} (hp : pinning ≠ 1) (z0 : ExtGl) (lds : NatList)
    (lb : Nat) (C : SysCircuitList) (I : OptIdxList) (pins : ExtGlListList) (s1 : OpenedRound)
    (po : PreprocessedOpt) (mp fp : ExtGlListList) :
    pinnedOpenings pinning z0 lds lb C I pins s1 po =
      { ok := 1, stage1 := pinStage1 pinning s1 mp, prepOpt := pinPrep pinning po fp } := by
  simp [pinnedOpenings, pinStage1, pinPrep, hp]

theorem pinnedOpenings_pinned {z0 : ExtGl} {lds : NatList} {lb : Nat} {C : SysCircuitList}
    {I : OptIdxList} {pins : ExtGlListList} {s1 : OpenedRound} {po : PreprocessedOpt}
    (hpt : pinningPointOk z0 lds lb = 1) (hsp : (splitPins C I pins).ok = 1)
    (hfit : PinsFit s1 po (splitPins C I pins).mains (splitPins C I pins).fixeds) :
    pinnedOpenings 1 z0 lds lb C I pins s1 po =
      { ok := 1, stage1 := pinStage1 1 s1 (splitPins C I pins).mains,
        prepOpt := pinPrep 1 po (splitPins C I pins).fixeds } := by
  obtain ⟨h1, h2⟩ := hfit
  cases po with
  | noPreprocessed =>
    simp only at h2
    simp [pinnedOpenings, pinStage1, pinPrep, hpt, hsp, h1, h2]
  | somePreprocessed r =>
    simp only at h2
    simp [pinnedOpenings, pinStage1, pinPrep, hpt, hsp, h1, h2]

end Refine.StarkVerifier
