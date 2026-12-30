/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Core
import IxFP.Spec.IEEE.Theory.Tininess
import IxFP.Spec.IEEE.Policy

/-!
# The fast rounding core under a policy

`Fast.roundCoreWith C t et fl rm neg c j` rounds `(-1)^neg · c · 2^j` like
`roundCore`, with the policy's rounding choices as arguments: the tininess
rule `t`, whether an exact tiny result raises underflow (`et`, the policy's
`exactTinyUnderflow`), and output flushing `fl` (the policy's
`flushOutput` for the format).  With tininess after rounding, `et = false`
and no flushing it *is* `roundCore`, by definition
(`roundCoreWith_afterRounding`).  Otherwise it adds the fixed-width
tininess test `tinyCore` to `roundCore`'s result.

`tinyCore_eq` proves `tinyCore` equal to the reference tininess
`Ref.tinyWith` for both rules, and `roundCoreWith_eq` proves
`roundCoreWith` equal to `Policy.roundBits` for every policy and every
format with `Fast.Good f`.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Tininess of `(-1)^neg · c · 2^j` (`0 < c < 2^63`) under the rule `t`:
before rounding, `⌊log₂⌋ < emin`; after rounding, also not rounding up to
`2^emin` at the unbounded exponent. -/
@[inline] def tinyCore (C : Consts) (t : Tininess) (rm : RoundingMode) (neg : Bool) (c : UInt64)
    (j : Int) : Bool :=
  let L := (log2U c).toNat
  let E : Int := L + j
  match t with
  | .beforeRounding => decide (E < C.emin)
  | .afterRounding => decide (E < C.emin) && !(E == C.emin - 1 && (normRound C rm neg c L).1 == C.twoP)

/-- `roundCore` under a policy's rounding choices (see the module
documentation). -/
@[inline] def roundCoreWith (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags)
    (rm : RoundingMode) (neg : Bool) (c : UInt64) (j : Int) : UInt64 × Flags :=
  match t, et, fl with
  | .afterRounding, false, none => roundCore C rm neg c j
  | t, et, fl =>
    let r := roundCore C rm neg c j
    let tiny := tinyCore C t rm neg c j
    match fl with
    | some g => if tiny then (if neg then C.signBit else 0, g) else (r.1, { r.2 with underflow := false })
    | none => (r.1, { r.2 with underflow := (et || (r.2.precision && !r.2.overflow)) && tiny })

/-- With tininess after rounding, no underflow for exact tiny results and no
flushing, `roundCoreWith` is `roundCore`. -/
theorem roundCoreWith_afterRounding (C : Consts) (rm : RoundingMode) (neg : Bool) (c : UInt64) (j : Int) :
    roundCoreWith C .afterRounding false none rm neg c j = roundCore C rm neg c j := rfl

variable {f : Format}

/-- **The fixed-width tininess test equals the reference one.** -/
theorem tinyCore_eq (f : Format) (hf : Good f) (t : Tininess) (rm : RoundingMode) (neg : Bool)
    (c : UInt64) (j : Int) (hc : 0 < c.toNat) (hc63 : c.toNat < 2 ^ 63) :
    tinyCore (Consts.of f) t rm neg c j = Ref.tinyWith t f rm neg c.toNat 1 j := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c.toNat
  have hL63 : Nat.log2 c.toNat < 63 := (Nat.log2_lt (Nat.ne_of_gt hc)).2 hc63
  have hlog := log2_c c.toNat j hc
  unfold tinyCore Ref.tinyWith
  simp only [toNat_log2U, hlog, Consts.of_emin, Consts.of_fb, normRound]
  obtain ⟨L, hLdef⟩ : ∃ L, Nat.log2 c.toNat = L := ⟨_, rfl⟩
  simp only [hLdef] at hL1 hL2 hL63 ⊢
  cases t
  · rfl
  have hfb := hf.fb_le
  have hp := hf.p_eq
  have hN := shiftRoundInt_spec rm neg c ((L : Int) - f.fracBits) hc hc63 (by
    intro h
    have e : (-((L : Int) - f.fracBits)).toNat = f.fracBits - L := by lia
    rw [e]
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (f.fracBits - L))
    rw [← Nat.pow_add] at this
    have : 2 ^ (L + 1 + (f.fracBits - L)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
    lia)
  have hNlo := quot_ge c.toNat L (-((L : Int) - f.fracBits)) f.fracBits hL1 (by lia)
  have hNhi := quot_lt c.toNat L (-((L : Int) - f.fracBits)) f.p hL2 (by lia)
  have hNb := roundDiv_le_succ rm neg (scale c.toNat 1 (-((L : Int) - f.fracBits))).1
    (scale c.toNat 1 (-((L : Int) - f.fracBits))).2
  rw [hN] at hNb
  have ex : j - ((L : Int) + j - f.fracBits) = -((L : Int) - f.fracBits) := by lia
  simp only [ex, hN]
  generalize shiftRoundInt rm neg c ((L : Int) - f.fracBits) = r at hN hNb
  have hr1 : r.1.toNat ≤ 2 ^ f.p := by simp only at hNb; lia
  have hm1 : 2 ^ f.fracBits ≤ r.1.toNat := Nat.le_trans hNlo hNb.1
  by_cases hE : f.emin ≤ (L : Int) + j
  · have h0 : decide ((L : Int) + j < f.emin) = false := by simp; lia
    rw [h0, Bool.false_and]
    split
    · have : 2 ^ (f.emin - ((L : Int) + j - f.fracBits)).toNat ≤ 2 ^ f.fracBits :=
        Nat.pow_le_pow_right (by decide) (by lia)
      rw [eq_comm, decide_eq_false_iff_not]; lia
    · rfl
  · have hQu : (L : Int) + j - f.fracBits < f.emin := by lia
    have h0 : decide ((L : Int) + j < f.emin) = true := by simp; lia
    rw [h0, Bool.true_and, ite_eq_left hQu]
    rw [beq_toNat r.1, twoP_toNat hf]
    by_cases h1 : (L : Int) + j = f.emin - 1
    · have e : (f.emin - (↑L + j - ↑f.fracBits)).toNat = f.p := by lia
      have h1' : ((L : Int) + j == f.emin - 1) = true := by simp [h1]
      rw [e, h1', Bool.true_and]
      rcases Nat.lt_or_eq_of_le hr1 with h | h
      · have h' : (r.1.toNat == 2 ^ f.p) = false := by simp; lia
        rw [h']; simp [h]
      · rw [h]; simp
    · have : 2 ^ (f.p + 1) ≤ 2 ^ (f.emin - (↑L + j - ↑f.fracBits)).toNat :=
        Nat.pow_le_pow_right (by decide) (by lia)
      have : 2 ^ (f.p + 1) = 2 * 2 ^ f.p := by rw [Nat.pow_succ]; lia
      have h1' : ((L : Int) + j == f.emin - 1) = false := by simp [h1]
      rw [h1', Bool.false_and, Bool.not_false, eq_comm, decide_eq_true_iff]
      have : 0 < 2 ^ f.p := Nat.two_pow_pos _
      lia

/-- **`roundCoreWith` at a policy's choices is the policy's rounding**, for
every policy: bits and flags of `Policy.roundBits` at `(-1)^neg · c · 2^j`. -/
theorem roundCoreWith_eq (P : Policy) (f : Format) (hf : Good f) (rm : RoundingMode) (neg : Bool)
    (c : UInt64) (j : Int) (hc : 0 < c.toNat) (hc63 : c.toNat < 2 ^ 63) :
    (BitVec.ofNat f.width
        (roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg c j).1.toNat,
      (roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg c j).2) =
      P.roundBits f rm (Value.signRat neg * ((c.toNat : Rat) / (1 : Nat)) * 2 ^ j) := by
  have hcore := roundCore_eq f hf rm neg c j hc hc63
  have hR := round_eq f rm neg c.toNat 1 j Nat.one_pos
  have hT : ∀ t, tinyCore (Consts.of f) t rm neg c j =
      isTinyWith t f rm (Value.signRat neg * ((c.toNat : Rat) / (1 : Nat)) * 2 ^ j) := fun t =>
    (tinyCore_eq f hf t rm neg c j hc hc63).trans (tinyWith_eq t f rm neg c.toNat 1 j Nat.one_pos hc)
  have hpos : 0 < ((c.toNat : Rat) / (1 : Nat)) * 2 ^ j := by
    have : (0 : Rat) < (c.toNat : Rat) := by exact_mod_cast hc
    have h2 := RatPow.two_zpow_pos j
    have e : ((c.toNat : Rat) / (1 : Nat)) = c.toNat := by grind
    rw [e]; exact Rat.mul_pos this h2
  have hsign : decide (Value.signRat neg * ((c.toNat : Rat) / (1 : Nat)) * 2 ^ j < 0) = neg := by
    rw [Rat.mul_assoc]
    cases neg
    · simp only [Value.signRat]; simp only [Bool.false_eq_true, ite_false, Rat.one_mul]
      exact decide_eq_false (by grind)
    · simp only [Value.signRat, ite_true]
      exact decide_eq_true (by grind)
  have hq0 : decide (Value.signRat neg * ((c.toNat : Rat) / (1 : Nat)) * 2 ^ j ≠ 0) = true := by
    rw [Rat.mul_assoc]
    apply decide_eq_true
    cases neg <;> simp only [Value.signRat] <;> grind
  generalize Value.signRat neg * ((c.toNat : Rat) / (1 : Nat)) * 2 ^ j = q at hR hT hsign hq0
  unfold Ref.roundBits at hcore
  rw [hR] at hcore
  have h1 := congrArg Prod.fst hcore
  have h2 := congrArg Prod.snd hcore
  simp only at h1 h2
  unfold Policy.roundBits Policy.round Policy.isTiny
  rw [roundWith_eq]
  generalize P.tininess = t at *
  generalize P.exactTinyUnderflow = et
  generalize P.flushOutput f = fl
  have hz : ∀ s : Bool, (encode (Value.zero s) : Bits f) =
      BitVec.ofNat f.width (if s then (Consts.of f).signBit else 0).toNat := by
    intro s
    cases s <;> simp [encode_eq_encodeFields, encodeFields, Value.zero, ofFields_eq, signBit_toNat hf]
  have hx : (round f rm q).2 = { (round f rm q).2 with
      underflow := (round f rm q).2.precision && !(round f rm q).2.overflow &&
        isTinyWith .afterRounding f rm q } := by
    rw [isTinyWith, ← round_underflow]
  rcases fl with _ | g
  · cases t <;> cases et
    · simp only [roundCoreWith, hq0, Bool.false_and, Bool.false_or, Bool.cond_false, h1, h2, ← hT]
    · simp only [roundCoreWith, hq0, Bool.true_and, Bool.true_or, h1, h2, ← hT]
      cases tinyCore (Consts.of f) .beforeRounding rm neg c j <;> simp
    · simp only [roundCoreWith, hq0, Bool.false_and, Bool.cond_false, h1]
      rw [Prod.mk.injEq]; exact ⟨rfl, h2.trans hx⟩
    · simp only [roundCoreWith, hq0, Bool.true_and, Bool.true_or, h1, h2, ← hT]
      cases tinyCore (Consts.of f) .afterRounding rm neg c j <;> simp
  · have hq0' : q ≠ 0 := of_decide_eq_true hq0
    simp only [roundCoreWith, ← hT, hsign]
    cases ht : tinyCore (Consts.of f) t rm neg c j
    · simp only [Bool.false_eq_true, ite_false, and_false, h1, h2, Bool.and_false]
    · simp [hq0', hz]

end Fast
end IEEEFloat
