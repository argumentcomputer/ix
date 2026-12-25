/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Classes
import IxFP.Word.IEEEFast.RoundP

/-!
# Fast comparison

On non-NaN encodings the numerical order is the order of the sign-magnitude
integers `±(bexp · 2^fb + frac)` (both zeros map to `0`, infinities to
`±(maxBExp · 2^fb)`).  `cmpKeyB` compares these keys in any format
(`cmpKeyB_eq`); `cmpU` compares them on `UInt64` words, and `cmpU_eq` proves
it equal to `Ref.cmp`.
-/

namespace IEEEFloat
namespace Fast

open Ref

section
variable {f : Format}

/-- The encoding without its sign bit. -/
@[inline] def magU (C : Consts) (u : UInt64) : UInt64 := u &&& (C.signBit - 1)

/-- The sign-magnitude key. -/
@[inline] def keyU (C : Consts) (u : UInt64) : Int :=
  if signU C u then -((magU C u).toNat : Int) else ((magU C u).toNat : Int)

/-- The comparison on the `Int` keys (the specification of `cmpU`). -/
def cmpK (C : Consts) (ua ub : UInt64) : Spec.Cmp :=
  if isNaNU C ua || isNaNU C ub then .unordered else
  let ka := keyU C ua
  let kb := keyU C ub
  if ka < kb then .lt else if kb < ka then .gt else .eq

/-- The key offset by `2^63`, an order-preserving `UInt64` (`2^63 + keyU`):
binary64 magnitudes do not fit the small-integer range of `Int`, so the
`Int` keys would allocate. -/
@[inline] def okeyU (C : Consts) (u : UInt64) : UInt64 :=
  if signU C u then 0x8000000000000000 - magU C u else 0x8000000000000000 + magU C u

def cmpU (C : Consts) (ua ub : UInt64) : Spec.Cmp :=
  if isNaNU C ua || isNaNU C ub then .unordered else
  let ka := okeyU C ua
  let kb := okeyU C ub
  if ka < kb then .lt else if kb < ka then .gt else .eq

@[inline] def isSubU (C : Consts) (u : UInt64) : Bool := bexpU C u == 0 && fracU C u != 0

theorem magU_toNat (hf : Good f) (a : Bits f) :
    (magU (Consts.of f) a.toNat.toUInt64).toNat = a.bexp * 2 ^ f.fracBits + a.frac := by
  unfold magU
  have h1 : (1 : UInt64).toNat ≤ (Consts.of f).signBit.toNat := by
    rw [signBit_toNat hf]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, sub_toNat_of_le _ _ h1, signBit_toNat hf, toU_toNat hf]
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_add,
    Nat.mul_comm (2 ^ f.e), Nat.mod_mul]
  unfold Bits.bexp Bits.frac
  rw [Nat.mul_comm]; lia

theorem isSubU_eq (hf : Good f) (a : Bits f) :
    isSubU (Consts.of f) a.toNat.toUInt64 = a.isSubnormal := by
  unfold isSubU
  rw [beq_zero, bne_zero, bexpU_toNat hf, fracU_toNat hf]
  by_cases h : a.bexp = 0
  · have hne : a.bexp ≠ f.maxBExp := by
      have := Bits.zero_ne_maxBExp (f := f) (by have := hf.e2; lia); lia
    rw [isSubnormal_of_finite (decode_finite hne), h]
  · have hb : (a.bexp == 0) = false := by simp [h]
    rw [hb, Bool.false_and]
    unfold Bits.isSubnormal; simp only [decode_eq_decodeFields, decodeFields]
    split
    · split <;> simp only [Value.isSubnormal, Value.cls] <;> (try split) <;> decide
    · simp only [Value.isSubnormal, Value.cls, h, ite_false]
      decide

/-- The scaled significand `sig · 2^(max be 1 - 1)`: a strictly increasing
function of `be · 2^fb + fr`. -/
def scaledSig (fb be fr : Nat) : Nat := (if be = 0 then fr else 2 ^ fb + fr) * 2 ^ (max be 1 - 1)

private theorem scaledSig_lt (fb be fr : Nat) (h : fr < 2 ^ fb) :
    scaledSig fb be fr < 2 ^ fb * 2 ^ be := by
  unfold scaledSig
  by_cases h0 : be = 0
  · subst h0; simp; lia
  · simp only [h0, ite_false]
    have : max be 1 - 1 + 1 = be := by lia
    calc (2 ^ fb + fr) * 2 ^ (max be 1 - 1) < (2 ^ fb * 2) * 2 ^ (max be 1 - 1) :=
          Nat.mul_lt_mul_of_pos_right (by lia) (Nat.two_pow_pos _)
      _ = 2 ^ fb * 2 ^ be := by rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one, this]

private theorem scaledSig_ge (fb be fr : Nat) (h : be ≠ 0) : 2 ^ fb * 2 ^ (be - 1) ≤ scaledSig fb be fr := by
  unfold scaledSig
  simp only [h, ite_false]
  rw [show max be 1 - 1 = be - 1 by lia]
  exact Nat.mul_le_mul_right _ (by lia)

theorem scaledSig_mono (fb be1 fr1 be2 fr2 : Nat) (h1 : fr1 < 2 ^ fb) (h2 : fr2 < 2 ^ fb)
    (h : be1 * 2 ^ fb + fr1 < be2 * 2 ^ fb + fr2) : scaledSig fb be1 fr1 < scaledSig fb be2 fr2 := by
  rcases Nat.lt_trichotomy be1 be2 with hb | hb | hb
  · have hl := scaledSig_lt fb be1 fr1 h1
    have hg := scaledSig_ge fb be2 fr2 (by lia)
    have : 2 ^ fb * 2 ^ be1 ≤ 2 ^ fb * 2 ^ (be2 - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by lia))
    lia
  · subst hb
    have : fr1 < fr2 := by lia
    unfold scaledSig
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos _)
    split <;> lia
  · exfalso
    have : be2 * 2 ^ fb + 2 ^ fb ≤ be1 * 2 ^ fb := by
      have := Nat.mul_le_mul_right (2 ^ fb) (show be2 + 1 ≤ be1 by lia)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    lia

theorem scaledSig_zero (fb be fr : Nat) : scaledSig fb be fr = 0 ↔ be * 2 ^ fb + fr = 0 := by
  unfold scaledSig
  have := Nat.two_pow_pos (max be 1 - 1)
  have := Nat.two_pow_pos fb
  constructor
  · intro h
    rcases Nat.mul_eq_zero.1 h with h | h
    · split at h
      · subst_vars; lia
      · lia
    · lia
  · intro h
    have hb : be = 0 := by
      rcases Nat.eq_zero_or_pos be with hb | hb
      · exact hb
      · have := Nat.mul_le_mul_right (2 ^ fb) hb; lia
    subst hb; simp at h; simp [h]

theorem signed_cmp (s1 s2 : Bool) (M1 M2 g1 g2 : Nat) (hlt : M1 < M2 → g1 < g2)
    (hgt : M2 < M1 → g2 < g1) (heq : M1 = M2 → g1 = g2) (_z1 : g1 = 0 ↔ M1 = 0)
    (z2 : g2 = 0 ↔ M2 = 0) :
    ((if s1 then -(g1 : Int) else g1) < (if s2 then -(g2 : Int) else g2) ↔
      (if s1 then -(M1 : Int) else M1) < (if s2 then -(M2 : Int) else M2)) := by
  rcases Nat.lt_trichotomy M1 M2 with h | h | h
  · have := hlt h
    cases s1 <;> cases s2 <;> simp <;> lia
  · have := heq h
    subst h
    cases s1 <;> cases s2 <;> simp <;> lia
  · have := hgt h
    cases s1 <;> cases s2 <;> simp <;> lia

/-- `Ref.cmp`'s scaled integers, multiplied by a common power of two, are the
signed scaled significands. -/
theorem sint_scale (s : Bool) (be fr B : Nat) (q2 : Int) (hq2 : q2 = (B : Int) - f.bias - f.fracBits)
    (hm : 1 ≤ min (max be 1) B) :
    Ref.sint f (Value.finite s be fr : Value f) *
        2 ^ ((Value.finite s be fr : Value f).qexp -
          min (Value.finite s be fr : Value f).qexp q2).toNat * 2 ^ (min (max be 1) B - 1)
      = (if s then -(scaledSig f.fracBits be fr : Int) else (scaledSig f.fracBits be fr : Int)) := by
  have ht : ((Value.finite s be fr : Value f).qexp -
      min (Value.finite s be fr : Value f).qexp q2).toNat = max be 1 - min (max be 1) B := by
    simp only [Value.qexp]; lia
  rw [ht]
  have hp : (2 : Int) ^ (max be 1 - min (max be 1) B) * 2 ^ (min (max be 1) B - 1)
      = ((2 ^ (max be 1 - 1) : Nat) : Int) := by
    rw [← Int.pow_add, show max be 1 - min (max be 1) B + (min (max be 1) B - 1) = max be 1 - 1 by lia]
    simp
  unfold Ref.sint scaledSig
  simp only [Value.sign, Value.sig]
  rw [Int.mul_assoc, hp]
  cases s <;> simp [Int.neg_mul]

theorem mag_lt_inf (a : Bits f) (h : a.bexp ≠ f.maxBExp) :
    a.bexp * 2 ^ f.fracBits + a.frac < f.maxBExp * 2 ^ f.fracBits := by
  have hb := Bits.bexp_lt a
  have hfr := Bits.frac_lt a
  have : a.bexp + 1 ≤ f.maxBExp := by unfold Format.maxBExp at *; lia
  have := Nat.mul_le_mul_right (2 ^ f.fracBits) this
  rw [Nat.add_mul, Nat.one_mul] at this; lia

theorem keyU_eq (hf : Good f) (a : Bits f) :
    keyU (Consts.of f) a.toNat.toUInt64 =
      if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)
      else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int) := by
  unfold keyU; rw [signU_eq hf, magU_toNat hf]

private theorem okeyU_toNat (hf : Good f) (u : UInt64) :
    ((okeyU (Consts.of f) u).toNat : Int) = 2 ^ 63 + keyU (Consts.of f) u := by
  have hm : (magU (Consts.of f) u).toNat < 2 ^ 63 := by
    unfold magU
    have h1 : (1 : UInt64).toNat ≤ (Consts.of f).signBit.toNat := by
      rw [signBit_toNat hf]; exact Nat.one_le_two_pow
    rw [UInt64.toNat_and, sub_toNat_of_le _ _ h1]
    have := Nat.and_le_right (n := u.toNat) (m := (Consts.of f).signBit.toNat - (1 : UInt64).toNat)
    have := hf.two_pow_e_fb
    rw [signBit_toNat hf] at *
    simp only [UInt64.toNat_one] at *
    lia
  unfold okeyU keyU
  split
  · rw [sub_toNat_of_le _ _ (by simp; lia)]; simp; lia
  · rw [add_toNat_of_lt _ _ (by simp; lia)]; simp

private theorem cmpU_cmpK (hf : Good f) (ua ub : UInt64) :
    cmpU (Consts.of f) ua ub = cmpK (Consts.of f) ua ub := by
  unfold cmpU cmpK
  have ha := okeyU_toNat hf ua
  have hb := okeyU_toNat hf ub
  simp only [UInt64.lt_iff_toNat_lt]
  have e1 : ((okeyU (Consts.of f) ua).toNat < (okeyU (Consts.of f) ub).toNat) =
      (keyU (Consts.of f) ua < keyU (Consts.of f) ub) := by
    apply propext; lia
  have e2 : ((okeyU (Consts.of f) ub).toNat < (okeyU (Consts.of f) ua).toNat) =
      (keyU (Consts.of f) ub < keyU (Consts.of f) ua) := by
    apply propext; lia
  simp only [e1, e2]

/-- The sign-magnitude key of an encoding, in any format. -/
def keyB (a : Bits f) : Int :=
  if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)
  else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)

/-- The comparison on the keys of the encodings, in any format. -/
def cmpKeyB (a b : Bits f) : Spec.Cmp :=
  if a.isNaN || b.isNaN then .unordered else
  let ka := keyB a
  let kb := keyB b
  if ka < kb then .lt else if kb < ka then .gt else .eq

/-- The key comparison is `Ref.cmp`, in any format with at least two
exponent bits. -/
theorem cmpKeyB_eq (he : 2 ≤ f.e) (a b : Bits f) : cmpKeyB a b = Ref.cmp f a b := by
  unfold cmpKeyB keyB Ref.cmp
  simp only [Bits.isNaN]
  by_cases hn : ((decode a).isNaN || (decode b).isNaN) = true
  · simp only [hn, ite_true]
  simp only [hn, Bool.false_eq_true, ite_false]
  have hfa := Bits.frac_lt a
  have hfb := Bits.frac_lt b
  -- classify `a` and `b`
  have cls : ∀ c : Bits f, (decode c).isNaN = false →
      (c.bexp = f.maxBExp ∧ c.frac = 0 ∧ decode c = .inf c.sign) ∨
      (c.bexp ≠ f.maxBExp ∧ decode c = .finite c.sign c.bexp c.frac) := by
    intro c hc
    by_cases h : c.bexp = f.maxBExp
    · left
      have : c.frac = 0 := by
        simp only [decode_eq_decodeFields, decodeFields] at hc; simp only [h, ite_true] at hc
        cases h0 : c.frac
        · rfl
        · simp [h0, Value.isNaN] at hc
      refine ⟨h, this, ?_⟩
      simp only [decode_eq_decodeFields, decodeFields]; simp [h, this]
    · right; exact ⟨h, decode_finite h⟩
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
  rcases cls a hn.1 with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha3⟩ <;>
    rcases cls b hn.2 with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb3⟩
  · -- both infinite
    rw [ha3, hb3, ha1, ha2, hb1, hb2]
    have : 0 < f.maxBExp * 2 ^ f.fracBits := by
      have := he
      have : 2 ^ 1 ≤ 2 ^ f.e := Nat.pow_le_pow_right (by decide) (by lia)
      unfold Format.maxBExp; exact Nat.mul_pos (by lia) (Nat.two_pow_pos _)
    simp only [Value.isInf, Nat.add_zero]
    generalize f.maxBExp * 2 ^ f.fracBits = I at *
    have h1 : ¬ (I : Int) < -I := by lia
    have h2 : -(I : Int) < I := by lia
    cases a.sign <;> cases b.sign <;> simp [h1, h2]
  · -- `a` infinite, `b` finite
    rw [ha3, hb3, ha1, ha2]
    have := mag_lt_inf b hb1
    simp only [Value.isInf, Nat.add_zero]
    generalize f.maxBExp * 2 ^ f.fracBits = I at *
    generalize b.bexp * 2 ^ f.fracBits + b.frac = M at *
    have h1 : -(I : Int) < M := by lia
    have h2 : -(I : Int) < -M := by lia
    have h3 : (M : Int) < I := by lia
    have h4 : -(M : Int) < I := by lia
    have h5 : ¬ (I : Int) < M := by lia
    have h6 : ¬ (I : Int) < -M := by lia
    have h7 : ¬ (M : Int) < -I := by lia
    have h8 : ¬ -(M : Int) < -I := by lia
    cases a.sign <;> cases b.sign <;> simp [h1, h2, h3, h4, h5, h6]
  · -- `a` finite, `b` infinite
    rw [ha3, hb3, hb1, hb2]
    have := mag_lt_inf a ha1
    simp only [Value.isInf, Nat.add_zero]
    generalize f.maxBExp * 2 ^ f.fracBits = I at *
    generalize a.bexp * 2 ^ f.fracBits + a.frac = M at *
    have h1 : -(I : Int) < M := by lia
    have h2 : -(I : Int) < -M := by lia
    have h3 : (M : Int) < I := by lia
    have h4 : -(M : Int) < I := by lia
    have h5 : ¬ (I : Int) < M := by lia
    have h6 : ¬ (I : Int) < -M := by lia
    have h7 : ¬ (M : Int) < -I := by lia
    have h8 : ¬ -(M : Int) < -I := by lia
    cases a.sign <;> cases b.sign <;> simp [h1, h2, h3, h4, h7, h8]
  · -- both finite
    rw [ha3, hb3]
    simp only [Value.isInf, Int.lt_irrefl, ite_false, Bool.false_eq_true]
    have hm : 1 ≤ min (max a.bexp 1) (max b.bexp 1) := by lia
    have e1 := sint_scale (f := f) a.sign a.bexp a.frac (max b.bexp 1)
      (Value.finite b.sign b.bexp b.frac : Value f).qexp rfl hm
    have e2 := sint_scale (f := f) b.sign b.bexp b.frac (max a.bexp 1)
      (Value.finite a.sign a.bexp a.frac : Value f).qexp rfl (by rw [Nat.min_comm]; exact hm)
    rw [Int.min_comm, Nat.min_comm] at e2
    have hP : (0 : Int) < 2 ^ (min (max a.bexp 1) (max b.bexp 1) - 1) := Int.pow_pos (by decide)
    have L := fun x y : Int => (Int.mul_lt_mul_right (b := x) (c := y) hP)
    have sc := signed_cmp a.sign b.sign (a.bexp * 2 ^ f.fracBits + a.frac)
      (b.bexp * 2 ^ f.fracBits + b.frac) (scaledSig f.fracBits a.bexp a.frac)
      (scaledSig f.fracBits b.bexp b.frac)
      (scaledSig_mono _ _ _ _ _ hfa hfb) (scaledSig_mono _ _ _ _ _ hfb hfa)
      (fun h => by
        have h1 : a.bexp = b.bexp := by
          have := congrArg (· / 2 ^ f.fracBits) h
          rwa [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hfa,
            Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hfb,
            Nat.add_zero, Nat.add_zero] at this
        have h2 : a.frac = b.frac := by rw [h1] at h; lia
        rw [h1, h2])
      (scaledSig_zero _ _ _) (scaledSig_zero _ _ _)
    have sc' := signed_cmp b.sign a.sign (b.bexp * 2 ^ f.fracBits + b.frac)
      (a.bexp * 2 ^ f.fracBits + a.frac) (scaledSig f.fracBits b.bexp b.frac)
      (scaledSig f.fracBits a.bexp a.frac)
      (scaledSig_mono _ _ _ _ _ hfb hfa) (scaledSig_mono _ _ _ _ _ hfa hfb)
      (fun h => by
        have h1 : b.bexp = a.bexp := by
          have := congrArg (· / 2 ^ f.fracBits) h
          rwa [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hfb,
            Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hfa,
            Nat.add_zero, Nat.add_zero] at this
        have h2 : b.frac = a.frac := by rw [h1] at h; lia
        rw [h1, h2])
      (scaledSig_zero _ _ _) (scaledSig_zero _ _ _)
    have hlt : Ref.sint f (Value.finite a.sign a.bexp a.frac : Value f) *
          2 ^ ((Value.finite a.sign a.bexp a.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat <
        Ref.sint f (Value.finite b.sign b.bexp b.frac : Value f) *
          2 ^ ((Value.finite b.sign b.bexp b.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat ↔
        (if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int) else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)) < (if b.sign then -((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int) else ((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int)) := by
      rw [← L, e1, e2]; exact sc
    have hgt : Ref.sint f (Value.finite b.sign b.bexp b.frac : Value f) *
          2 ^ ((Value.finite b.sign b.bexp b.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat <
        Ref.sint f (Value.finite a.sign a.bexp a.frac : Value f) *
          2 ^ ((Value.finite a.sign a.bexp a.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat ↔
        (if b.sign then -((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int) else ((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int)) < (if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int) else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)) := by
      rw [← L, e1, e2]; exact sc'
    simp only [hlt, hgt]

theorem cmpU_eq (hf : Good f) (a b : Bits f) :
    cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = Ref.cmp f a b := by
  rw [cmpU_cmpK hf, ← cmpKeyB_eq hf.e2]
  unfold cmpK cmpKeyB
  rw [isNaNU_eq hf, isNaNU_eq hf, keyU_eq hf, keyU_eq hf]
  rfl

/-- `roundCoreWith` at a policy's choices, on the fields of a finite nonzero
operand, is the policy's rounding of its value. -/
theorem roundCoreWith_fin (P : Policy) (hf : Good f) (rm : RoundingMode) (s : Bool) (a : Bits f)
    (hd : decode a = .finite a.sign a.bexp a.frac) (hnz : a.bexp ≠ 0 ∨ a.frac ≠ 0) :
    (BitVec.ofNat f.width (roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm s
          (sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64))
          (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64))).1.toNat,
        (roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm s
          (sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64))
          (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64))).2) =
      Ref.roundBitsP P f rm s (decode a).sig 1 (decode a).qexp := by
  have hm := sigU_toNat hf a a.sign
  have hml := sigU_lt hf a
  have hq := qexpU_eq hf a a.sign
  rw [← hd] at hm hq
  have h0 : 0 < (decode a).sig := by
    rw [hd]; simp only [Value.sig]; have := Nat.two_pow_pos f.fracBits; split <;> lia
  have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  rw [← hm, ← hq]
  exact roundCoreWith_eqP P f hf rm s _ _ (by rw [hm]; exact h0)
    (by have : 2 ^ 53 < 2 ^ 63 := by decide
        lia)
end

end Fast
end IEEEFloat
