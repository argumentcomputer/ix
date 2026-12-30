/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.Basic
import IxFP.Spec.IEEE.Ref.RoundCorrect

/-!
# Reference implementation: correctness of the architecture-neutral helpers

The exact integer forms of values, exact sums, products and quotients, the
square-root choice, truncation and comparison of the reference
implementation, proved against their rational counterparts.
-/

/-!
# Correctness of the reference implementation

The reference implementation (`IEEEFloat.Ref`) computes in exact `Nat`/`Int`
arithmetic; here it is proved equal to the rational specification.
-/

namespace IEEEFloat
namespace Ref
open RatPow

variable {f : Format}

theorem signRat_mul_signRat (s t : Bool) :
    Value.signRat s * Value.signRat t = Value.signRat (s != t) := by
  cases s <;> cases t <;> simp [Value.signRat] <;> grind

theorem rat_eq (v : Value f) : v.rat = Value.signRat v.sign * v.sig * 2 ^ v.qexp := by
  cases v <;> simp [Value.rat, Value.toRat?, Value.sig, Value.sign]

theorem rat_eq_sint (v : Value f) : v.rat = (sint f v : Rat) * 2 ^ v.qexp := by
  rw [rat_eq]; unfold sint; cases v.sign <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind

theorem decode_sign (a : Bits f) : (decode a).sign = a.sign := by
  simp only [decode_eq_decodeFields, decodeFields]; split
  · split <;> rfl
  · rfl

theorem finiteInt_eq (f : Format) (rm : RoundingMode) (s k : Int) (zs : Bool) :
    finiteInt f rm s k zs = Spec.finite f rm ((s : Rat) * 2 ^ k) zs := by
  unfold finiteInt Spec.finite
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
    rw [roundBits_eq f rm _ _ _ _ Nat.one_pos]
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

theorem sumExact_val (x y : Value f) :
    ((sumExact f x y).1 : Rat) * 2 ^ (sumExact f x y).2 = x.rat + y.rat := by
  unfold sumExact
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, rat_eq_sint x, rat_eq_sint y]
  have e : ∀ q : Int, Min.min x.qexp y.qexp ≤ q →
      ((2 : Int) : Rat) ^ (q - Min.min x.qexp y.qexp).toNat * 2 ^ Min.min x.qexp y.qexp = 2 ^ q := by
    intro q hq
    rw [Rat.intCast_ofNat, ← Rat.zpow_natCast, Int.toNat_of_nonneg (by lia), ← two_zpow_add]
    congr 1; lia
  have e1 := e x.qexp (Int.min_le_left _ _)
  have e2 := e y.qexp (Int.min_le_right _ _)
  rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, e1, e2]

theorem rat_finite_not (s : Bool) (be m : Nat) :
    (Value.finite (!s) be m : Value f).rat = -(Value.finite s be m : Value f).rat := by
  simp only [rat_eq, Value.sign, Value.sig, Value.qexp]
  cases s <;> simp [Value.signRat] <;> grind

/-- Rounding `±p · 2^k` with a zero check, as the reference `mul`/`convert` do. -/
theorem roundBits_or_zero_eq (f : Format) (rm : RoundingMode) (s : Bool) (p : Nat) (k : Int) :
    (if p = 0 then (encode (Value.zero s : Value f), ({} : Flags)) else roundBits f rm s p 1 k) =
      Spec.finite f rm (Value.signRat s * p * 2 ^ k) s := by
  unfold Spec.finite
  by_cases hp : p = 0
  · subst hp; simp
  · have hk := two_zpow_pos k
    have hq : Value.signRat s * p * 2 ^ k ≠ 0 := by
      have : (0 : Rat) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases s <;> simp [Value.signRat] <;> grind
    simp only [hp, hq, ite_false]
    rw [roundBits_eq f rm _ _ _ _ Nat.one_pos]
    congr 2; grind

theorem rat_mul_rat (x y : Value f) :
    x.rat * y.rat = Value.signRat (x.sign != y.sign) * ((x.sig * y.sig : Nat) : Rat) *
      2 ^ (x.qexp + y.qexp) := by
  rw [rat_eq, rat_eq, ← signRat_mul_signRat, Rat.natCast_mul, two_zpow_add]
  grind

theorem sig_ne_zero_of_not_isZero {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).isZero = false) : (Value.finite s be m : Value f).sig ≠ 0 := by
  simp only [Value.isZero, Value.cls] at h
  simp only [Value.sig]
  split <;> split at h <;> (try split at h) <;> simp_all <;> lia

theorem rat_div_rat (x y : Value f) (hy : y.sig ≠ 0) :
    x.rat / y.rat = Value.signRat (x.sign != y.sign) * ((x.sig : Rat) / (y.sig : Rat)) *
      2 ^ (x.qexp - y.qexp) := by
  rw [rat_eq, rat_eq, ← signRat_mul_signRat, two_zpow_sub]
  have : (y.sig : Rat) ≠ 0 := by exact_mod_cast hy
  have := two_zpow_ne_zero y.qexp
  cases x.sign <;> cases y.sign <;> simp [Value.signRat] <;> grind

theorem div_core (f : Format) (rm : RoundingMode) (x y : Value f) (hy : y.sig ≠ 0) :
    (if x.sig = 0 then (encode (Value.zero (x.sign != y.sign) : Value f), ({} : Flags))
      else roundBits f rm (x.sign != y.sign) x.sig y.sig (x.qexp - y.qexp)) =
      Spec.finite f rm (x.rat / y.rat) (x.sign != y.sign) := by
  unfold Spec.finite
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
    rw [roundBits_eq f rm _ _ _ _ (Nat.pos_of_ne_zero hy)]

end Ref
end IEEEFloat

namespace IEEEFloat
namespace Ref
open RatPow

variable {f : Format}

theorem pow_shift (q k : Int) (h : k ≤ q) :
    ((2 ^ (q - k).toNat : Int) : Rat) * 2 ^ k = 2 ^ q := by
  rw [Rat.intCast_pow, Rat.intCast_ofNat, ← Rat.zpow_natCast, Int.toNat_of_nonneg (by lia),
    ← two_zpow_add]
  congr 1; lia

theorem fma_sum_val (vx vy vz : Value f) :
    let p : Int := (if vx.sign != vy.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
    let kp := vx.qexp + vy.qexp
    let k := Min.min kp vz.qexp
    ((p * 2 ^ (kp - k).toNat + sint f vz * 2 ^ (vz.qexp - k).toNat : Int) : Rat) * 2 ^ k =
      vx.rat * vy.rat + vz.rat := by
  intro p kp k
  have e1 := pow_shift kp k (Int.min_le_left _ _)
  have e2 := pow_shift vz.qexp k (Int.min_le_right _ _)
  have hp : vx.rat * vy.rat = (p : Rat) * 2 ^ kp := by
    rw [rat_mul_rat]
    simp only [p]
    cases (vx.sign != vy.sign) <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind
  rw [hp, rat_eq_sint vz]
  simp only [p, Rat.intCast_add, Rat.intCast_mul]
  generalize ((2 ^ (kp - k).toNat : Int) : Rat) = A at *
  generalize ((2 ^ (vz.qexp - k).toNat : Int) : Rat) = B at *
  generalize (vx.sign != vy.sign) = b
  cases b <;> simp <;> rw [Rat.add_mul, Rat.mul_assoc _ A, Rat.mul_assoc _ B, e1, e2]

theorem fma_p_zero (vx vy : Value f) :
    ((if vx.sign != vy.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int) = 0) ↔
      vx.rat * vy.rat = 0 := by
  rw [rat_mul_rat]
  have hk := two_zpow_pos (vx.qexp + vy.qexp)
  generalize vx.sig * vy.sig = P
  generalize (vx.sign != vy.sign) = b
  constructor
  · intro h
    have : P = 0 := by
      cases b <;> simp at h <;> lia
    rw [this]; simp
  · intro h
    have : P = 0 := by
      false_or_by_contra
      rename_i hne
      have : (0 : Rat) < ((P : Nat) : Rat) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases b <;> simp [Value.signRat] at h <;> grind
    rw [this]; simp

theorem floor_sig_pow (sig : Nat) (q : Int) :
    ((sig : Rat) * 2 ^ q).floor =
      ((if 0 ≤ q then sig * 2 ^ q.toNat else sig / 2 ^ (-q).toNat : Nat) : Int) := by
  split
  · rename_i h
    rw [← two_zpow_toNat h, ← Rat.natCast_mul, ← Rat.intCast_natCast, Rat.floor_intCast]
  · rename_i h
    have e : (sig : Rat) * 2 ^ q = (sig : Rat) / ((2 ^ (-q).toNat : Nat) : Rat) := by
      rw [two_zpow_toNat (by lia), Rat.zpow_neg, Rat.div_def, Rat.inv_inv]
    rw [e, floor_natDiv _ _ (Nat.two_pow_pos _)]

theorem truncate_eq_spec (f : Format) (v : Value f) : Ref.truncate f v = Spec.truncate f v := by
  unfold Ref.truncate Spec.truncate
  rw [rat_eq]
  have e1 : -(Value.signRat true * (v.sig : Rat) * 2 ^ v.qexp) = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]; grind
  have e2 : Value.signRat false * (v.sig : Rat) * 2 ^ v.qexp = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]
  cases v.sign <;> simp only [e1, e2, floor_sig_pow] <;> simp

theorem toInt?_eq_spec (f : Format) (lo hi : Int) (a : Bits f) :
    Ref.toInt? f lo hi a = Spec.toInt? f lo hi a := by
  unfold Ref.toInt? Spec.toInt?
  rw [truncate_eq_spec]
  generalize decode a = v
  cases v <;> rfl

theorem floor_sig_pow_exact (sig : Nat) (q : Int) :
    (((sig : Rat) * 2 ^ q).floor : Rat) = (sig : Rat) * 2 ^ q ↔
      (0 ≤ q || sig % 2 ^ (-q).toNat = 0) = true := by
  rw [floor_sig_pow]
  split
  · rename_i h
    simp only [h, decide_true, Bool.true_or, iff_true]
    rw [Rat.intCast_natCast, Rat.natCast_mul, two_zpow_toNat h]
  · rename_i h
    simp only [h, decide_false, Bool.false_or, decide_eq_true_eq]
    have hD : 0 < 2 ^ (-q).toNat := Nat.two_pow_pos _
    have e : (sig : Rat) * 2 ^ q = (sig : Rat) / ((2 ^ (-q).toNat : Nat) : Rat) := by
      rw [two_zpow_toNat (by lia), Rat.zpow_neg, Rat.div_def, Rat.inv_inv]
    rw [e, Rat.intCast_natCast, natDiv_decomp _ _ hD, ← div_eq_zero_iff' _ _ hD]
    grind

theorem truncate_exact_iff (f : Format) (v : Value f) :
    ((Spec.truncate f v : Int) : Rat) = v.rat ↔
      (0 ≤ v.qexp || v.sig % 2 ^ (-v.qexp).toNat = 0) = true := by
  rw [← floor_sig_pow_exact]
  unfold Spec.truncate
  rw [rat_eq]
  have e1 : -(Value.signRat true * (v.sig : Rat) * 2 ^ v.qexp) = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]; grind
  have e2 : Value.signRat false * (v.sig : Rat) * 2 ^ v.qexp = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]
  cases v.sign
  · simp only [e2]; simp
  · simp only [e1]
    simp [Value.signRat]
    constructor <;> intro h <;> grind

end Ref
end IEEEFloat

namespace IEEEFloat
namespace Ref
open RatPow

variable {f : Format}

theorem rat_eq_shift (v : Value f) (k : Int) (h : k ≤ v.qexp) :
    v.rat = ((sint f v * 2 ^ (v.qexp - k).toNat : Int) : Rat) * 2 ^ k := by
  rw [Rat.intCast_mul, Rat.mul_assoc, pow_shift _ _ h, rat_eq_sint]

theorem rat_lt_iff_shift (x y : Value f) :
    x.rat < y.rat ↔
      sint f x * 2 ^ (x.qexp - Min.min x.qexp y.qexp).toNat <
        sint f y * 2 ^ (y.qexp - Min.min x.qexp y.qexp).toNat := by
  rw [rat_eq_shift x _ (Int.min_le_left _ _), rat_eq_shift y _ (Int.min_le_right _ _),
    Rat.mul_lt_mul_right (two_zpow_pos _), Rat.intCast_lt_intCast]

private theorem rat_lt_iff_shift' (x y : Value f) :
    y.rat < x.rat ↔
      sint f y * 2 ^ (y.qexp - Min.min x.qexp y.qexp).toNat <
        sint f x * 2 ^ (x.qexp - Min.min x.qexp y.qexp).toNat := by
  rw [rat_eq_shift x _ (Int.min_le_left _ _), rat_eq_shift y _ (Int.min_le_right _ _),
    Rat.mul_lt_mul_right (two_zpow_pos _), Rat.intCast_lt_intCast]

theorem cmp_eq_spec (f : Format) (a b : Bits f) : Ref.cmp f a b = Spec.cmp f a b := by
  unfold Ref.cmp Spec.cmp
  generalize decode a = x
  generalize decode b = y
  rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩ <;> rcases y with ⟨s', be', m'⟩ | (_ | _) | ⟨s', m'⟩ <;>
    simp only [Value.isNaN, Value.isInf, ← rat_lt_iff_shift, ← rat_lt_iff_shift'] <;> simp

end Ref
end IEEEFloat

namespace IEEEFloat
namespace Ref
open RatPow

variable {f : Format}

theorem le_natSqrt {k n : Nat} (h : k * k ≤ n) : k ≤ Nat.sqrt n := by
  false_or_by_contra
  rename_i hc
  have h1 : Nat.sqrt n + 1 ≤ k := by lia
  have h2 := Nat.mul_le_mul h1 h1
  have h3 := Nat.lt_succ_sqrt n
  simp only [Nat.succ_eq_add_one] at h3
  lia

/-- The reference square-root choice at quantum `2^Q` computes the specification's, scaled. -/
theorem sqrtChoose_eq (rm : RoundingMode) (sig : Nat) (qexp Q : Int) :
    Spec.sqrtChoose rm ((sig : Rat) * 2 ^ qexp) Q =
      (((sqrtChoose rm sig qexp Q).1 : Rat) * 2 ^ Q, (sqrtChoose rm sig qexp Q).2) := by
  have hD := scale_den_pos sig 1 (qexp - 2 * Q) Nat.one_pos
  have hv := scale_val sig 1 (qexp - 2 * Q) Nat.one_pos
  have hQ := two_zpow_pos Q
  have h2Q : (2 : Rat) ^ (2 * Q) = 2 ^ Q * 2 ^ Q := by
    rw [← two_zpow_add]; congr 1; lia
  have hx : (sig : Rat) * 2 ^ qexp / 2 ^ (2 * Q) =
      ((scale sig 1 (qexp - 2 * Q)).1 : Rat) / (scale sig 1 (qexp - 2 * Q)).2 := by
    rw [hv, two_zpow_sub]; have := two_zpow_pos (2 * Q); grind
  unfold Spec.sqrtChoose Spec.sqrtCandidates sqrtChoose
  simp only
  rw [hx, floor_natDiv _ _ hD, Int.toNat_natCast]
  generalize scale sig 1 (qexp - 2 * Q) = ND at hD hv hx
  obtain ⟨N, D⟩ := ND
  simp only at hD hv hx ⊢
  generalize Nat.sqrt (N / D) = m
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  -- the value is `N / D * 4^Q`
  have hxv : (sig : Rat) * 2 ^ qexp = (N : Rat) / D * (2 ^ Q * 2 ^ Q) := by
    rw [← h2Q, ← hx]; have := two_zpow_pos (2 * Q); grind
  rw [hxv]
  have hex : ((m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) = (N : Rat) / D * (2 ^ Q * 2 ^ Q)) ↔
      m * m * D = N := by
    have e : (m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) = ((m * m : Nat) : Rat) * (2 ^ Q * 2 ^ Q) := by
      rw [Rat.natCast_mul]; grind
    rw [e]
    have hQQ : (0 : Rat) < 2 ^ Q * 2 ^ Q := by
      have := Rat.mul_lt_mul_of_pos_right hQ hQ; grind
    constructor
    · intro h
      have h' : ((m * m : Nat) : Rat) = (N : Rat) / D := by
        have := congrArg (· / (2 ^ Q * 2 ^ Q)) h
        rwa [Rat.mul_div_cancel (by grind), Rat.mul_div_cancel (by grind)] at this
      have : ((m * m * D : Nat) : Rat) = (N : Rat) := by
        rw [Rat.natCast_mul, h', Rat.div_mul_cancel (by grind)]
      exact_mod_cast this
    · intro h
      have : ((m * m : Nat) : Rat) = (N : Rat) / D := by
        rw [← h, Rat.natCast_mul (m * m), Rat.mul_div_cancel (by grind)]
      rw [this]
  have hnear : ((N : Rat) / D * (2 ^ Q * 2 ^ Q) <
      ((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
        (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2)) ↔
      4 * N < (2 * m + 1) * (2 * m + 1) * D := by
    have hP : (0 : Rat) < 2 ^ Q * 2 ^ Q := by
      have := Rat.mul_lt_mul_of_pos_right hQ hQ; grind
    have e : ((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
        (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2) =
        (((2 * m + 1) * (2 * m + 1) : Nat) : Rat) / 4 * (2 ^ Q * 2 ^ Q) := by
      simp only [Rat.natCast_mul, Rat.natCast_add]
      grind
    rw [e, Rat.mul_lt_mul_right hP, Rat.div_lt_iff hD']
    generalize (2 * m + 1) * (2 * m + 1) = c
    rw [← Rat.natCast_lt_natCast (a := 4 * N)]
    have e1 : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by rw [Rat.natCast_mul]; rfl
    have e2 : ((c * D : Nat) : Rat) = (c : Rat) * (D : Rat) := Rat.natCast_mul _ _
    rw [e1, e2]
    grind
  simp only [hex, hnear]
  cases rm <;> simp only <;> (repeat' split) <;> simp_all [Rat.natCast_add]

theorem sqrtChoose_fst_ge (rm : RoundingMode) (sig : Nat) (qexp Q : Int) :
    Nat.sqrt ((scale sig 1 (qexp - 2 * Q)).1 / (scale sig 1 (qexp - 2 * Q)).2) ≤
      (sqrtChoose rm sig qexp Q).1 := by
  unfold sqrtChoose
  generalize scale sig 1 (qexp - 2 * Q) = ND
  obtain ⟨N, D⟩ := ND
  simp only
  cases rm <;> simp only <;> (repeat' split) <;> lia

theorem sqrt_tiny_eq (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) (hs : 0 < sig)
    (E : Int) (hE : Int.fdiv (floorLog2 ((sig : Rat) * 2 ^ qexp)) 2 = E) :
    (decide (E - (f.fracBits : Int) < f.emin) &&
      decide ((sqrtChoose rm sig qexp (E - f.fracBits)).1 < 2 ^ (f.emin - (E - f.fracBits)).toNat)) =
      decide (((sqrtChoose rm sig qexp (E - f.fracBits)).1 : Rat) * 2 ^ (E - (f.fracBits : Int)) <
        2 ^ f.emin) := by
  generalize hQu : E - (f.fracBits : Int) = Qu
  generalize hru : (sqrtChoose rm sig qexp Qu).1 = ru
  have hQ := two_zpow_pos Qu
  by_cases h : Qu < f.emin
  · simp only [h, decide_true, Bool.true_and, decide_eq_decide]
    constructor
    · intro h'
      have : (ru : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by exact_mod_cast h'
      rw [two_zpow_toNat (by lia), two_zpow_sub, Rat.lt_div_iff hQ] at this; exact this
    · intro h'
      have : (ru : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by
        rw [two_zpow_toNat (by lia), two_zpow_sub, Rat.lt_div_iff hQ]; exact h'
      exact_mod_cast this
  · simp only [h, decide_false, Bool.false_and, false_eq_decide_iff]
    intro hlt
    have hxpos : (0 : Rat) < (sig : Rat) * 2 ^ qexp := by
      have : (0 : Rat) < sig := by exact_mod_cast hs
      have := Rat.mul_lt_mul_of_pos_right this (two_zpow_pos qexp); grind
    have hL := (floorLog2_spec hxpos).1
    have h2E : 2 * E ≤ floorLog2 ((sig : Rat) * 2 ^ qexp) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hE; lia
    have hx2E : (2 : Rat) ^ (2 * E) ≤ (sig : Rat) * 2 ^ qexp :=
      Rat.le_trans (two_zpow_le h2E) hL
    have hD := scale_den_pos sig 1 (qexp - 2 * Qu) Nat.one_pos
    have hv := scale_val sig 1 (qexp - 2 * Qu) Nat.one_pos
    have hge : ((2 ^ f.fracBits * 2 ^ f.fracBits : Nat) : Rat) ≤
        ((scale sig 1 (qexp - 2 * Qu)).1 : Rat) / (scale sig 1 (qexp - 2 * Qu)).2 := by
      rw [hv, Rat.natCast_mul, natCast_two_pow, ← two_zpow_add,
        show ((f.fracBits : Nat) : Int) + ((f.fracBits : Nat) : Int) = 2 * E - 2 * Qu by lia,
        two_zpow_sub, two_zpow_sub, show ((1 : Nat) : Rat) = 1 from rfl]
      have := Rat.mul_le_mul_of_nonneg_right hx2E
        (Rat.le_of_lt (Rat.inv_pos.mpr (two_zpow_pos (2 * Qu))))
      simp only [Rat.div_def] at this ⊢
      grind
    have h1 := le_natSqrt (natDiv_ge_of_le hD hge)
    have h2 := sqrtChoose_fst_ge rm sig qexp Qu
    rw [hru] at h2
    have h3 : ((2 ^ f.fracBits : Nat) : Rat) ≤ ru := by exact_mod_cast (Nat.le_trans h1 h2)
    rw [natCast_two_pow] at h3
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hQ)
    rw [← two_zpow_add] at h4
    have h5 : (2 : Rat) ^ f.emin ≤ 2 ^ ((f.fracBits : Nat) + Qu : Int) := two_zpow_le (by lia)
    grind

theorem sqrtPos_eq (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) (hs : 0 < sig) :
    Ref.sqrtPos f rm sig qexp = Spec.sqrtPos f rm ((sig : Rat) * 2 ^ qexp) := by
  have hx1 : (sig : Rat) * 2 ^ qexp = (sig : Rat) / ((1 : Nat) : Rat) * 2 ^ qexp := by
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  have hL := log2_eq sig 1 qexp hs Nat.one_pos
  rw [← hx1] at hL
  unfold Ref.sqrtPos Spec.sqrtPos
  simp only [sqrtChoose_eq, ← hL]
  generalize hE : Int.fdiv (log2 sig 1 qexp) 2 = E
  rw [roundBits_eq f rm _ _ _ _ Nat.one_pos]
  have hL' : Int.fdiv (floorLog2 ((sig : Rat) * 2 ^ qexp)) 2 = E := by rw [← hL]; exact hE
  rw [sqrt_tiny_eq f rm sig qexp hs E hL']
  have e : ∀ (r : Nat) (Q : Int),
      Value.signRat false * ((r : Rat) / ((1 : Nat) : Rat)) * 2 ^ Q = (r : Rat) * 2 ^ Q := by
    intro r Q; simp [Value.signRat, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  rw [e]

end Ref
end IEEEFloat
