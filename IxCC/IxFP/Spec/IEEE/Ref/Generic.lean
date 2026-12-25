/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.BasicCorrect
import IxFP.Spec.IEEE.Theory.Tininess

/-!
# The reference implementation, generic in a policy

The operations of `IEEEFloat.Spec.Generic` with every finite computation in
exact `Int`/`Nat` arithmetic, for every policy `P`: the same unpacking, NaN
processing and special-value case split, then the exact result as
`±n/d · 2^k` rounded by `Ref.roundP P` (the policy's tininess rule, exact
tiny underflow and output flushing, in integer arithmetic), and the square
root by `Ref.sqrtPosP P`.

`Ref.add_eq_spec` and the rest prove each one equal to the generic specification
for every policy, format and rounding mode.
-/

namespace IEEEFloat
namespace Ref

open RatPow

/-! ## Rounding under a policy -/

/-- Reference rounding with the tininess rule `t`: `Ref.round` after
rounding (by definition, so the x86 instance is `Ref.round`), `roundWith`
before. -/
def roundT (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) :
    Value f × Flags :=
  match t with
  | .afterRounding => Ref.round f rm neg n d k
  | .beforeRounding => roundWith .beforeRounding f rm neg n d k

theorem roundT_eq (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) :
    roundT t f rm neg n d k = IEEEFloat.roundWith t f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  cases t
  · exact roundWith_eq .beforeRounding f rm neg n d k hd
  · exact round_eq f rm neg n d k hd

variable (P : Policy) (f : Format) (rm : RoundingMode)

/-- Is `(-1)^neg · n/d · 2^k` nonzero and tiny under the policy's rule? -/
def tinyP (neg : Bool) (n d : Nat) (k : Int) : Bool :=
  n != 0 && tinyWith P.tininess f rm neg n d k

/-- `Policy.round` of `(-1)^neg · n/d · 2^k`, in integer arithmetic. -/
def roundP (neg : Bool) (n d : Nat) (k : Int) : Value f × Flags :=
  match P.flushOutput f with
  | none =>
    let r := roundT P.tininess f rm neg n d k
    bif P.exactTinyUnderflow && tinyP P f rm neg n d k then (r.1, { r.2 with underflow := true })
    else r
  | some fl =>
    if tinyP P f rm neg n d k = true then (Value.zero neg, fl) else roundT P.tininess f rm neg n d k

/-- `roundP`, then encode. -/
def roundBitsP (neg : Bool) (n d : Nat) (k : Int) : Bits f × Flags :=
  let (v, fl) := roundP P f rm neg n d k
  (encode v, fl)

/-- Round the exact value `s · 2^k` under the policy; an exact zero gets
sign `zs`. -/
def finiteIntP (s : Int) (k : Int) (zs : Bool) : Bits f × Flags :=
  if s = 0 then (encode (Value.zero zs), {}) else roundBitsP P f rm (s < 0) s.natAbs 1 k

theorem tinyP_eq (neg : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    tinyP P f rm neg n d k = P.isTiny f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  unfold tinyP Policy.isTiny
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : Value.signRat neg * (((0 : Nat) : Rat) / d) * 2 ^ k = 0 := by simp [Rat.div_def]
    rw [h0]; simp
  · have hpos : 0 < (n : Rat) / d * 2 ^ k := by
      have := Rat.mul_lt_mul_of_pos_right (natDiv_pos hn hd) (two_zpow_pos k); grind
    obtain ⟨hq0, -, -⟩ := signed_facts neg hpos
    have hn' : (n != 0) = true := by simp; lia
    rw [hn', Bool.true_and, tinyWith_eq P.tininess f rm neg n d k hd hn, Rat.mul_assoc]
    simp [hq0]

theorem roundP_eq (neg : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    roundP P f rm neg n d k = P.round f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  have hT := tinyP_eq P f rm neg n d k hd
  have hR := roundT_eq P.tininess f rm neg n d k hd
  unfold roundP Policy.round
  rcases hfl : P.flushOutput f with _ | fl
  · simp only [hR, hT]
  · simp only [hR]
    unfold Policy.isTiny at hT
    by_cases ht : tinyP P f rm neg n d k = true
    · have h' := ht
      rw [hT] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp [Rat.div_def] at h'
        · exact hn
      have hpos : 0 < (n : Rat) / d * 2 ^ k := by
        have := Rat.mul_lt_mul_of_pos_right (natDiv_pos hn hd) (two_zpow_pos k); grind
      obtain ⟨-, hneg, -⟩ := signed_facts neg hpos
      rw [← Rat.mul_assoc] at hneg
      rw [ite_eq_left h', hneg]; simp only [ht, ite_true]
    · have h' : ¬ (Value.signRat neg * ((n : Rat) / d) * 2 ^ k ≠ 0 ∧
          isTinyWith P.tininess f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) = true) := by
        intro h; apply ht; rw [hT]; simp [h.1, h.2]
      simp only [ht, h', Bool.false_eq_true, ite_false]

theorem roundBitsP_eq (neg : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    roundBitsP P f rm neg n d k = P.roundBits f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  simp only [roundBitsP, Policy.roundBits, roundP_eq P f rm neg n d k hd]

theorem finiteIntP_eq (s k : Int) (zs : Bool) :
    finiteIntP P f rm s k zs = P.finite f rm ((s : Rat) * 2 ^ k) zs := by
  unfold finiteIntP Policy.finite
  have hk := two_zpow_pos k
  by_cases hs : s = 0
  · subst hs; simp
  · have hq : (s : Rat) * 2 ^ k ≠ 0 := by
      intro h
      have : (s : Rat) = 0 := by
        have := Rat.mul_div_cancel (a := (s : Rat)) (two_zpow_ne_zero k)
        rw [h] at this; grind
      exact hs (by exact_mod_cast this)
    simp only [hs, hq, ite_false]
    rw [roundBitsP_eq P f rm _ _ _ _ Nat.one_pos]
    congr 1
    have : (s.natAbs : Rat) = if s < 0 then -(s : Rat) else s := by
      split
      · rename_i h
        have : ((s.natAbs : Int) : Rat) = ((-s : Int) : Rat) := by congr 1; lia
        rw [Rat.intCast_natCast] at this; rw [this, Rat.intCast_neg]
      · rename_i h
        have : ((s.natAbs : Int) : Rat) = (s : Rat) := by congr 1; lia
        rw [Rat.intCast_natCast] at this; exact this
    rw [this]
    by_cases h : s < 0 <;> simp [h, Value.signRat] <;> grind

/-- Rounding `±p · 2^k` with a zero check, under the policy. -/
theorem roundBitsP_or_zero_eq (s : Bool) (p : Nat) (k : Int) :
    (if p = 0 then (encode (Value.zero s : Value f), ({} : Flags)) else roundBitsP P f rm s p 1 k) =
      P.finite f rm (Value.signRat s * p * 2 ^ k) s := by
  unfold Policy.finite
  by_cases hp : p = 0
  · subst hp; simp
  · have hk := two_zpow_pos k
    have hq : Value.signRat s * p * 2 ^ k ≠ 0 := by
      have : (0 : Rat) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases s <;> simp [Value.signRat] <;> grind
    simp only [hp, hq, ite_false]
    rw [roundBitsP_eq P f rm _ _ _ _ Nat.one_pos]
    congr 2; grind

theorem div_coreP (x y : Value f) (hy : y.sig ≠ 0) :
    (if x.sig = 0 then (encode (Value.zero (x.sign != y.sign) : Value f), ({} : Flags))
      else roundBitsP P f rm (x.sign != y.sign) x.sig y.sig (x.qexp - y.qexp)) =
      P.finite f rm (x.rat / y.rat) (x.sign != y.sign) := by
  unfold Policy.finite
  rw [rat_div_rat x y hy]
  by_cases hx : x.sig = 0
  · simp [hx, Rat.div_def]
  · have hk := two_zpow_pos (x.qexp - y.qexp)
    have hq : Value.signRat (x.sign != y.sign) * ((x.sig : Rat) / (y.sig : Rat)) *
        2 ^ (x.qexp - y.qexp) ≠ 0 := by
      have := natDiv_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases (x.sign != y.sign) <;> simp [Value.signRat] <;> grind
    simp only [hx, hq, ite_false]
    rw [roundBitsP_eq P f rm _ _ _ _ (Nat.pos_of_ne_zero hy)]

/-! ## Square root under a policy -/

/-- Tininess of the square root of `sig · 2^qexp` (`sig > 0`) under the
rule `t`, in integer arithmetic (as `Spec.sqrtTiny`). -/
def sqrtTinyI (t : Tininess) (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) : Bool :=
  match t with
  | .afterRounding =>
    let Qu := Int.fdiv (log2 sig 1 qexp) 2 - f.fracBits
    decide (Qu < f.emin) && decide ((sqrtChoose rm sig qexp Qu).1 < 2 ^ (f.emin - Qu).toNat)
  | .beforeRounding => decide (log2 sig 1 qexp < 2 * f.emin)

/-- `Spec.sqrtPosWith` in integer arithmetic: `Ref.sqrtPos` after rounding
(by definition). -/
def sqrtPosWithI (t : Tininess) (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) :
    Bits f × Flags :=
  match t with
  | .afterRounding => sqrtPos f rm sig qexp
  | .beforeRounding =>
    let r := sqrtPos f rm sig qexp
    (r.1, { r.2 with underflow := r.2.precision && sqrtTinyI .beforeRounding f rm sig qexp })

/-- `Spec.sqrtPosP` of `sig · 2^qexp`, in integer arithmetic. -/
def sqrtPosP (sig : Nat) (qexp : Int) : Bits f × Flags :=
  match P.flushOutput f with
  | none =>
    let r := sqrtPosWithI P.tininess f rm sig qexp
    bif P.exactTinyUnderflow && sqrtTinyI P.tininess f rm sig qexp then
      (r.1, { r.2 with underflow := true })
    else r
  | some fl =>
    if sqrtTinyI P.tininess f rm sig qexp then (Spec.zero f false, fl)
    else sqrtPosWithI P.tininess f rm sig qexp

theorem sqrtTinyI_eq (t : Tininess) (sig : Nat) (qexp : Int) (hs : 0 < sig) :
    sqrtTinyI t f rm sig qexp = Spec.sqrtTiny t f rm ((sig : Rat) * 2 ^ qexp) := by
  have hx1 : (sig : Rat) * 2 ^ qexp = (sig : Rat) / ((1 : Nat) : Rat) * 2 ^ qexp := by
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  have hL := log2_eq sig 1 qexp hs Nat.one_pos
  rw [← hx1] at hL
  have hxpos : (0 : Rat) < (sig : Rat) * 2 ^ qexp := by
    have : (0 : Rat) < sig := by exact_mod_cast hs
    have := Rat.mul_lt_mul_of_pos_right this (two_zpow_pos qexp); grind
  cases t
  · -- before rounding: `x < 4^emin` iff `⌊log₂ x⌋ < 2·emin`
    unfold sqrtTinyI Spec.sqrtTiny
    rw [hL]
    have hs2 := floorLog2_spec hxpos
    simp only [decide_eq_decide]
    constructor
    · intro h
      have := two_zpow_le (show floorLog2 ((sig : Rat) * 2 ^ qexp) + 1 ≤ 2 * f.emin by lia)
      grind
    · intro h
      false_or_by_contra; rename_i hc
      have := two_zpow_le (show 2 * f.emin ≤ floorLog2 ((sig : Rat) * 2 ^ qexp) by lia)
      grind
  · unfold sqrtTinyI Spec.sqrtTiny
    have hE : Int.fdiv (floorLog2 ((sig : Rat) * 2 ^ qexp)) 2 = Int.fdiv (log2 sig 1 qexp) 2 := by
      rw [hL]
    rw [sqrt_tiny_eq f rm sig qexp hs _ hE, ← hL, sqrtChoose_eq]

theorem sqrtPosWithI_eq (t : Tininess) (sig : Nat) (qexp : Int) (hs : 0 < sig) :
    sqrtPosWithI t f rm sig qexp = Spec.sqrtPosWith t f rm ((sig : Rat) * 2 ^ qexp) := by
  cases t
  · unfold sqrtPosWithI
    rw [sqrtPos_eq f rm sig qexp hs]
    have := sqrtTinyI_eq f rm .beforeRounding sig qexp hs
    simp only [this]
    rfl
  · exact sqrtPos_eq f rm sig qexp hs

theorem sqrtPosP_eq (sig : Nat) (qexp : Int) (hs : 0 < sig) :
    sqrtPosP P f rm sig qexp = Spec.sqrtPosP P f rm ((sig : Rat) * 2 ^ qexp) := by
  unfold sqrtPosP Spec.sqrtPosP
  rw [sqrtPosWithI_eq f rm _ sig qexp hs, sqrtTinyI_eq f rm _ sig qexp hs]
  rfl

/-! ## The operations -/

open Spec (inf zero sumZeroSign)

/-- Addition `a + b` (as `Spec.add P`). -/
def add (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (inf f s, {}) else P.invalid f
    | .inf s, _ => (inf f s, P.denormalFlag f [b])
    | _, .inf t => (inf f t, P.denormalFlag f [a])
    | x, y =>
      let (s, k) := sumExact f x y
      let (r, fl) := finiteIntP P f rm s k (sumZeroSign f rm x y)
      (r, fl ||| P.denormalFlag f [a, b])

/-- Subtraction `a - b` (as `Spec.sub P`). -/
def sub (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s != t then (inf f s, {}) else P.invalid f
    | .inf s, _ => (inf f s, P.denormalFlag f [b])
    | _, .inf t => (inf f (!t), P.denormalFlag f [a])
    | x, y =>
      let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
      let (s, k) := sumExact f x y'
      let (r, fl) := finiteIntP P f rm s k (sumZeroSign f rm x y')
      (r, fl ||| P.denormalFlag f [a, b])

/-- Multiplication `a * b` (as `Spec.mul P`). -/
def mul (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then P.invalid f else (inf f s, P.denormalFlag f [b])
    | x, .inf _ => if x.isZero then P.invalid f else (inf f s, P.denormalFlag f [a])
    | x, y =>
      let p := x.sig * y.sig
      let (r, fl) := if p = 0 then (encode (Value.zero s), {})
        else roundBitsP P f rm s p 1 (x.qexp + y.qexp)
      (r, fl ||| P.denormalFlag f [a, b])

/-- Division `a / b` (as `Spec.div P`). -/
def div (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, .inf _ => P.invalid f
    | .inf _, _ => (inf f s, P.denormalFlag f [b])
    | _, .inf _ => (zero f s, P.denormalFlag f [a])
    | x, y =>
      if y.isZero then
        if x.isZero then P.invalid f else (inf f s, { divByZero := true })
      else
        let (r, fl) := if x.sig = 0 then (encode (Value.zero s), {})
          else roundBitsP P f rm s x.sig y.sig (x.qexp - y.qexp)
        (r, fl ||| P.denormalFlag f [a, b])

/-- Square root (as `Spec.sqrt P`). -/
def sqrt (a : Bits f) : Bits f × Flags :=
  P.unpack1 a fun a =>
  match P.nan.nan1 a with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (inf f false, {})
    | .inf true => P.invalid f
    | x =>
      if x.isZero then (a, {})
      else if x.sign then P.invalid f
      else let (r, fl) := sqrtPosP P f rm x.sig x.qexp; (r, fl ||| P.denormalFlag f [a])

/-- Fused multiply-add `x * y + z` (as `Spec.fma P`). -/
def fma (x y z : Bits f) : Bits f × Flags :=
  P.unpack3 x y z fun x y z =>
  let vx := decode x
  let vy := decode y
  let vz := decode z
  let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
  match P.nan.nan3 x y z with
  | some r =>
    bif P.fmaZeroInfQNaN && zeroInf && z.isQNaN && !x.isNaN && !y.isNaN then P.invalid f else r
  | none =>
    if zeroInf then P.invalid f else
    let ps := vx.sign != vy.sign
    if vx.isInf || vy.isInf then
      if vz.isInf && vz.sign != ps then P.invalid f
      else (inf f ps, P.denormalFlag f [x, y, z])
    else if vz.isInf then (inf f vz.sign, P.denormalFlag f [x, y, z])
    else
      let p : Int := (if ps then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
      let kp := vx.qexp + vy.qexp
      let k := min kp vz.qexp
      let s := p * 2 ^ (kp - k).toNat + sint f vz * 2 ^ (vz.qexp - k).toNat
      let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
      let (r, fl) := finiteIntP P f rm s k zs
      (r, fl ||| P.denormalFlag f [x, y, z])

/-- Conversion between formats (as `Spec.convert P`). -/
def convert (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  match P.convertHook rm src dst a with
  | some r => r
  | none =>
  P.unpack1 a fun a =>
  match decode a with
  | .nan _ _ => P.nan.convert src dst a
  | .inf s => (encode (Value.inf s), {})
  | x =>
    let (r, fl) := if x.sig = 0 then (encode (Value.zero x.sign), {})
      else roundBitsP P dst rm x.sign x.sig 1 x.qexp
    (r, fl ||| P.denormalValue x)

/-- Integer to float (as `Spec.ofInt P`). -/
def ofInt (n : Int) : Bits f × Flags := finiteIntP P f rm n 0 false

/-- `v` rounded to an integer in mode `rm`, in integer arithmetic: the
magnitude `sig · 2^qexp` is `N / D` (`scale`), rounded by `roundDiv`. -/
def roundIntI (v : Value f) : Int :=
  let (N, D) := scale v.sig 1 v.qexp
  let n := (roundDiv rm v.sign N D).1
  if v.sign then -(n : Int) else n

/-- Is the finite value `v` an integer (is `sig · 2^qexp` integral)? -/
def isIntI (v : Value f) : Bool :=
  let (N, D) := scale v.sig 1 v.qexp
  N % D == 0

/-- `Spec.toIntRound?` in integer arithmetic. -/
def toIntRoundI? (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := roundIntI f rm (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

/-- Float to a `w`-bit integer (`signed` or not), rounding in mode `rm` (as
`Spec.toInt P`). -/
def toInt (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  P.unpack1 a fun a =>
  match toIntRoundI? f rm (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a with
  | none => P.intInvalid signed w a
  | some t => (BitVec.ofInt w t, { precision := !isIntI f (decode a) })

/-! ## Equal to the generic specification -/

theorem add_eq_spec (a b : Bits f) : add P f rm a b = Spec.add P f rm a b := by
  unfold add Spec.add
  congr 1; funext a b
  cases P.nan.nan2 a b with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [finiteIntP_eq, sumExact_val]

theorem sub_eq_spec (a b : Bits f) : sub P f rm a b = Spec.sub P f rm a b := by
  unfold sub Spec.sub
  congr 1; funext a b
  cases P.nan.nan2 a b with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [finiteIntP_eq, sumExact_val, rat_finite_not, Rat.sub_eq_add_neg] <;>
      simp [Value.rat, Value.toRat?]

theorem mul_eq_spec (a b : Bits f) : mul P f rm a b = Spec.mul P f rm a b := by
  unfold mul Spec.mul
  congr 1; funext a b
  cases P.nan.nan2 a b with
  | some r => rfl
  | none =>
    simp only
    rw [← decode_sign a, ← decode_sign b]
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [roundBitsP_or_zero_eq, rat_mul_rat]

/-- Division needs the NaN rules to handle a NaN divisor (the reference
divides by the divisor's significand); every architecture's do. -/
theorem div_eq_spec (hN : ∀ a b : Bits f, P.nan.nan2 a b = none → b.isNaN = false) (a b : Bits f) :
    div P f rm a b = Spec.div P f rm a b := by
  unfold div Spec.div
  congr 1; funext a b
  cases hp : P.nan.nan2 a b with
  | some r => rfl
  | none =>
    have hb : (decode b).isNaN = false := by
      have := hN a b hp
      unfold Bits.isNaN at this; exact this
    simp only
    rw [← decode_sign a, ← decode_sign b]
    generalize decode a = x at *
    generalize decode b = y at *
    cases y with
    | nan => simp [Value.isNaN] at hb
    | inf => cases x <;> rfl
    | finite s be m =>
      cases x <;> simp only
      all_goals
        split
        · rfl
        · rename_i hz
          rw [div_coreP P f rm _ _ (sig_ne_zero_of_not_isZero (by simpa using hz))]

/-- The square root needs the NaN rules to handle a NaN operand (as
`div_eq_spec`). -/
theorem sqrt_eq_spec (hN : ∀ a : Bits f, P.nan.nan1 a = none → a.isNaN = false) (a : Bits f) :
    sqrt P f rm a = Spec.sqrt P f rm a := by
  unfold sqrt Spec.sqrt
  congr 1; funext a
  cases hp : P.nan.nan1 a with
  | some r => rfl
  | none =>
    have ha : (decode a).isNaN = false := by
      have := hN a hp
      unfold Bits.isNaN at this; exact this
    simp only
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩
    · simp only
      split
      · rfl
      · rename_i hz
        split
        · rfl
        · rename_i hsg
          have hsig := sig_ne_zero_of_not_isZero (f := f) (s := s) (be := be) (m := m)
            (by simpa using hz)
          rw [sqrtPosP_eq P f rm _ _ (Nat.pos_of_ne_zero hsig)]
          have : s = false := by simpa [Value.sign] using hsg
          subst this
          rw [rat_eq]
          simp [Value.sign, Value.signRat]
    · rfl
    · rfl
    · simp [Value.isNaN] at ha

theorem fma_eq_spec (x y z : Bits f) : fma P f rm x y z = Spec.fma P f rm x y z := by
  unfold fma Spec.fma
  congr 1; funext x y z
  cases P.nan.nan3 x y z with
  | some r => rfl
  | none =>
    simp only [finiteIntP_eq, fma_sum_val, fma_p_zero]

theorem convert_eq_spec (src dst : Format) (a : Bits src) :
    convert P rm src dst a = Spec.convert P rm src dst a := by
  unfold convert Spec.convert
  cases P.convertHook rm src dst a with
  | some r => rfl
  | none =>
    simp only
    congr 1; funext a
    generalize decode a = x
    cases x with
    | nan => rfl
    | inf => rfl
    | finite s be m => simp only [roundBitsP_or_zero_eq, ← rat_eq]

theorem ofInt_eq_spec (n : Int) : ofInt P f rm n = Spec.ofInt P f rm n := by
  unfold ofInt Spec.ofInt
  rw [finiteIntP_eq, Rat.zpow_zero, Rat.mul_one]

/-! ## Float to integer -/

theorem roundIntI_eq (v : Value f) : roundIntI f rm v = Spec.roundInt f rm v := by
  have hD := scale_den_pos v.sig 1 v.qexp Nat.one_pos
  have hx := scale_val v.sig 1 v.qexp Nat.one_pos
  rw [show ((v.sig : Nat) : Rat) / ((1 : Nat) : Rat) = (v.sig : Rat) by grind] at hx
  have hrat := rat_eq v
  cases rm
  case towardZero =>
    show _ = Spec.truncate f v
    rw [← truncate_eq_spec]
    unfold roundIntI Ref.truncate
    have h0 : ∀ N D, (roundDiv .towardZero v.sign N D).1 = N / D := fun _ _ => rfl
    simp only [h0]
    unfold scale
    by_cases hq : 0 ≤ v.qexp <;> simp [hq]
  all_goals
    unfold roundIntI Spec.roundInt
    simp only [roundDiv_fst _ _ _ _ hD, hx]
    have e1 : ∀ s p : Rat, -((-1) * s * p) = s * p := by intros; grind
    have e2 : ∀ s p : Rat, 1 * s * p = s * p := by intros; grind
    cases hs : v.sign <;> simp only [hs, Value.signRat, ite_true, Bool.false_eq_true, ite_false] at hrat ⊢ <;>
      rw [hrat] <;> (try simp only [e1, e2]) <;> rfl

theorem isIntI_iff (v : Value f) :
    ((roundIntI f rm v : Int) : Rat) = v.rat ↔ isIntI f v = true := by
  have hD := scale_den_pos v.sig 1 v.qexp Nat.one_pos
  have hx := scale_val v.sig 1 v.qexp Nat.one_pos
  rw [show ((v.sig : Nat) : Rat) / ((1 : Nat) : Rat) = (v.sig : Rat) by grind] at hx
  have hrat := rat_eq v
  have key := roundDiv_exact_iff rm v.sign (scale v.sig 1 v.qexp).1 _ hD
  rw [hx] at key
  unfold roundIntI isIntI
  simp only [beq_iff_eq]
  rw [← key, hrat]
  cases v.sign <;> simp only [Value.signRat, Rat.intCast_natCast, Rat.intCast_neg, ite_true,
    Bool.false_eq_true, ite_false] <;> constructor <;> intro h <;> grind

theorem toIntRoundI?_eq (lo hi : Int) (a : Bits f) :
    toIntRoundI? f rm lo hi a = Spec.toIntRound? f rm lo hi a := by
  unfold toIntRoundI? Spec.toIntRound?
  simp only [roundIntI_eq]
  cases decode a <;> simp only

theorem toInt_eq_spec (signed : Bool) (w : Nat) (a : Bits f) :
    toInt P f rm signed w a = Spec.toInt P f rm signed w a := by
  unfold toInt Spec.toInt
  congr 1
  funext a
  rw [toIntRoundI?_eq]
  split
  · rename_i h; rw [h]
  · rename_i t h
    rw [h]
    have ht : t = Spec.roundInt f rm (decode a) := by
      unfold Spec.toIntRound? at h
      split at h
      · simp only at h; split at h
        · cases h; rfl
        · cases h
      · cases h
    subst ht
    have := isIntI_iff f rm (decode a)
    rw [roundIntI_eq] at this
    cases hi : isIntI f (decode a) <;> simp_all

end Ref
end IEEEFloat
