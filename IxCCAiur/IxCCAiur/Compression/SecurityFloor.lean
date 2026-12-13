import IxCCAiur.Compression.CompressWrapPure
/-! Every supported FRI parameter tuple satisfies the arithmetic security thresholds. -/

open StarkWire CompressWrapPure
open scoped Ix.Circuit
namespace CompressionSecurityFloor

/-- Restrict the fast preset to unpinned rounds. -/
@[circuit_noinline] def approvedPreset (p : SysParams) : Bool :=
  if p.pinning == 1 then isInnerProvedPreset p || isOuterPinnedProvedPreset p
  else isInnerProvedPreset p || isOuterUnpinnedProvedPreset p

private theorem inner_floor (p : SysParams) (hi : isInnerProvedPreset p = true) :
    checkSecurityFloor p = 1 := by
  have hin := hi
  simp only [isInnerProvedPreset, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
  obtain ⟨⟨⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, hn⟩, hc⟩, hq⟩ := hin
  have hn1 : ¬ p.numQueries < 1 := by omega
  have hc32 : ¬ p.commitPowBits > 32 := by omega
  have hld : ¬ 2 * p.numQueries + 20 < 220 := by omega
  have hud : ¬ 678 * p.numQueries + 1000 * 20 < 80000 := by omega
  have hj : ¬ (500 * 2 - 45) * p.numQueries + 1000 * 20 < 128000 := by omega
  simp [checkSecurityFloor, hb, hq, hn1, hc32, hld, hud, hj, hi]

private theorem outer_floor (p : SysParams) (h : isOuterUnpinnedProvedPreset p = true)
    (hp : p.pinning = 1 → isOuterPinnedProvedPreset p = true) : checkSecurityFloor p = 1 := by
  have ho := h
  simp only [isOuterUnpinnedProvedPreset, isOuterPinnedProvedPreset, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at ho
  rcases ho with ⟨⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, hc⟩, ⟨hn, hq⟩ | ⟨hn, hq⟩⟩ | ⟨⟨⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, hc⟩, hn⟩, hq⟩ <;>
    by_cases pin : p.pinning = 1 <;> simp [checkSecurityFloor, hb, hc, hn, hq, h, pin, hp]

theorem checkSecurityFloor_eq_preset (p : SysParams) :
    checkSecurityFloor p = if approvedPreset p then 1 else 0 := by
  by_cases i : isInnerProvedPreset p = true
  · simp [inner_floor p i, approvedPreset, i]
  by_cases pin : p.pinning = 1
  · by_cases b : isOuterPinnedProvedPreset p = true
    · have u : isOuterUnpinnedProvedPreset p = true := by simp [isOuterUnpinnedProvedPreset, b]
      simp [outer_floor p u (fun _ => b), approvedPreset, pin, b]
    · simp [approvedPreset, pin, i, b, checkSecurityFloor]
  · by_cases u : isOuterUnpinnedProvedPreset p = true
    · simp [outer_floor p u (fun h => False.elim (pin h)), approvedPreset, pin, u]
    · simp [approvedPreset, pin, i, u, checkSecurityFloor]

private def flag (b : Bool) : Nat := if b then 1 else 0

private theorem flag_pos (b : Bool) : 0 < flag b ↔ b = true := by cases b <;> decide

private theorem mul_pos (a b : Nat) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
  simp only [Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff]

private theorem add_pos (a b : Nat) : 0 < a+b ↔ 0 < a ∨ 0 < b := by omega

/-- Independent field comparisons make a positive score exactly when a preset matches. -/
@[circuit_noinline] def presetScore (p : SysParams) : Nat :=
  let inner := flag (p.logBlowup == 2) * flag (p.logFinalPolyLen == 0) *
    flag (p.maxLogArity == 1) * flag (decide (128 ≤ p.numQueries)) *
    flag (decide (p.commitPowBits ≤ 32)) * flag (p.queryPowBits == 20)
  let outerCommon := flag (p.logBlowup == 4) * flag (p.logFinalPolyLen == 8) *
    flag (p.maxLogArity == 3) * flag (p.commitPowBits == 0)
  let balanced := flag (p.numQueries == 58) * flag (p.queryPowBits == 28)
  let compact := flag (p.numQueries == 55) * flag (p.queryPowBits == 30)
  let fast := flag (p.numQueries == 62) * flag (p.queryPowBits == 24) * flag (p.pinning != 1)
  flag (p.capHeight == 0) * (inner + outerCommon * (balanced + compact + fast))

theorem checkSecurityFloor_eq_score (p : SysParams) :
    checkSecurityFloor p = if 0 < presetScore p then 1 else 0 := by
  rw [checkSecurityFloor_eq_preset]
  have h : approvedPreset p = true ↔ 0 < presetScore p := by
    unfold approvedPreset
    by_cases pin : p.pinning = 1 <;>
      simp only [presetScore, mul_pos, add_pos, flag_pos,
        isInnerProvedPreset, isOuterPinnedProvedPreset, isOuterUnpinnedProvedPreset,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        bne_iff_ne, pin, ↓reduceIte] <;> grind
  simp only [h]

end CompressionSecurityFloor
