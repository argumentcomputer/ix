/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.RoundCorrect
import IxFP.Spec.IEEE.Spec.Generic

/-!
# The tininess rule affects only the underflow flag

`roundWith t f rm q` has the value of `round f rm q`, and the same flags
except underflow, which is raised exactly when the result is inexact, did not
overflow, and is tiny under `t` (`roundWith_eq`).  So the characterisation
and uniqueness theorems of `round` (`IEEEFloat.Theory.Characterisation`)
describe `roundWith t` too, and for `t = .afterRounding` this is `round`
itself (`roundWith_afterRounding`).

`Ref.roundWith t` is the reference (exact `Nat`/`Int`) implementation,
with tininess before rounding computed as `⌊log₂ |q|⌋ < emin`, proved equal
to `roundWith t` (`Ref.roundWith_eq`).
-/

namespace IEEEFloat

theorem roundWith_eq (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) :
    roundWith t f rm q =
      ((round f rm q).1, { (round f rm q).2 with
        underflow := (round f rm q).2.precision && !(round f rm q).2.overflow &&
          isTinyWith t f rm q }) := by
  unfold round roundWith
  split
  · rfl
  · simp only []
    repeat' split
    all_goals simp

/-- The value of `roundWith t` is that of `round`. -/
theorem roundWith_fst (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) :
    (roundWith t f rm q).1 = (round f rm q).1 := by
  rw [roundWith_eq]

/-- The underflow flag of `round` (tininess after rounding). -/
theorem round_underflow (f : Format) (rm : RoundingMode) (q : Rat) :
    (round f rm q).2.underflow =
      ((round f rm q).2.precision && !(round f rm q).2.overflow && isTiny f rm q) := by
  have := congrArg (fun r => r.2.underflow) (roundWith_eq .afterRounding f rm q)
  simpa [roundWith_afterRounding, isTinyWith] using this

/-- The flags of `roundWith t` other than underflow are those of `round`. -/
theorem roundWith_snd (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) :
    (roundWith t f rm q).2 = { (round f rm q).2 with
      underflow := (round f rm q).2.precision && !(round f rm q).2.overflow &&
        isTinyWith t f rm q } := by
  rw [roundWith_eq]

/-- **Tininess before rounding**: `roundWith .beforeRounding` raises
underflow exactly when the result is inexact, does not overflow, and the
exact value is below `2^emin` in magnitude. -/
theorem roundWith_beforeRounding_underflow (f : Format) (rm : RoundingMode) (q : Rat) :
    (roundWith .beforeRounding f rm q).2.underflow =
      ((round f rm q).2.precision && !(round f rm q).2.overflow &&
        decide ((if q < 0 then -q else q) < (2 : Rat) ^ f.emin)) := by
  rw [roundWith_eq]; rfl

theorem roundBitsWith_eq (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) :
    roundBitsWith t f rm q =
      ((roundBits f rm q).1, { (roundBits f rm q).2 with
        underflow := (roundBits f rm q).2.precision && !(roundBits f rm q).2.overflow &&
          isTinyWith t f rm q }) := by
  simp only [roundBitsWith, roundBits_def, roundWith_eq]

namespace Ref

open RatPow

/-- Tininess of `(-1)^neg · n/d · 2^k` (`n, d > 0`) under the rule `t`, in
exact integer arithmetic. -/
def tinyWith (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) :
    Bool :=
  match t with
  | .afterRounding =>
    let E := log2 n d k
    let Qu := E - f.fracBits
    if Qu < f.emin then
      let (Nu, Du) := scale n d (k - Qu)
      (roundDiv rm neg Nu Du).1 < 2 ^ (f.emin - Qu).toNat
    else false
  | .beforeRounding => decide (log2 n d k < f.emin)

/-- Reference rounding with the tininess rule `t`. -/
def roundWith (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) :
    Value f × Flags :=
  let (v, fl) := Ref.round f rm neg n d k
  (v, { fl with underflow := fl.precision && !fl.overflow && (n != 0 && tinyWith t f rm neg n d k) })

def roundBitsWith (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) :
    Bits f × Flags :=
  let (v, fl) := roundWith t f rm neg n d k
  (encode v, fl)

theorem isTinyBefore_eq (f : Format) (neg : Bool) (n d : Nat) (k : Int) (hd : 0 < d) (hn : 0 < n) :
    isTinyBefore f (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) = decide (log2 n d k < f.emin) := by
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  have hapos : 0 < (n : Rat) / d * 2 ^ k := by
    have := Rat.mul_lt_mul_of_pos_right hpos hk; grind
  rw [Rat.mul_assoc]
  have habs : isTinyBefore f (Value.signRat neg * ((n : Rat) / d * 2 ^ k)) =
      decide ((n : Rat) / d * 2 ^ k < (2 : Rat) ^ f.emin) := by
    unfold isTinyBefore
    generalize (n : Rat) / d * 2 ^ k = a at hapos ⊢
    cases neg
    · have : ¬ (a < 0) := fun h => by grind
      simp [Value.signRat, this]
    · have : -1 * a < 0 := by grind
      have e : -(-1 * a) = a := by grind
      simp only [Value.signRat, ite_true, this, e]
  rw [habs, log2_eq n d k hn hd]
  have hs := floorLog2_spec hapos
  simp only [decide_eq_decide]
  constructor
  · intro h
    false_or_by_contra; rename_i hc
    have := two_zpow_le (show f.emin ≤ floorLog2 ((n : Rat) / d * 2 ^ k) by lia)
    grind
  · intro h
    have := two_zpow_le (show floorLog2 ((n : Rat) / d * 2 ^ k) + 1 ≤ f.emin by lia)
    grind

theorem roundWith_eq (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat)
    (k : Int) (hd : 0 < d) :
    Ref.roundWith t f rm neg n d k =
      IEEEFloat.roundWith t f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  rw [IEEEFloat.roundWith_eq, ← round_eq f rm neg n d k hd]
  unfold Ref.roundWith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Ref.round]
  have hn' : (n != 0) = true := by simp; lia
  simp only [hn', Bool.true_and]
  congr 3
  cases t
  · simp [tinyWith, isTinyWith, isTinyBefore_eq f neg n d k hd hn]
  · simp only [tinyWith, isTinyWith, isTiny_eq f rm neg n d k hd hn]

/-- The reference tininess test is the specification's, for both rules. -/
theorem tinyWith_eq (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat)
    (k : Int) (hd : 0 < d) (hn : 0 < n) :
    tinyWith t f rm neg n d k = isTinyWith t f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  cases t
  · simp [tinyWith, isTinyWith, isTinyBefore_eq f neg n d k hd hn]
  · simp only [tinyWith, isTinyWith, isTiny_eq f rm neg n d k hd hn]

theorem roundBitsWith_eq (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat)
    (k : Int) (hd : 0 < d) :
    Ref.roundBitsWith t f rm neg n d k =
      IEEEFloat.roundBitsWith t f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  simp only [Ref.roundBitsWith, IEEEFloat.roundBitsWith, roundWith_eq t f rm neg n d k hd]

end Ref

end IEEEFloat
