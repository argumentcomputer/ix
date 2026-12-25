/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import Init.Data.UInt.Log2
import Init.Data.Fin.Log2
import IxFP.Word.IEEEFast.Round
import IxFP.Word.IEEEFast.Log2

/-!
# The fast rounding core

`Fast.roundCore C rm neg c j` rounds `(-1)^neg · c · 2^j` (with
`0 < c < 2^63` a `UInt64`) to the format described by the constants `C`,
returning the encoding (as a `UInt64`) and the flags.  It covers every
case: normal results, the carry into the next binade, overflow, subnormal
results with tininess after rounding, and results far below the smallest
subnormal.  `roundCore_eq` proves it equal to `Ref.roundBits` for every
format with `2 ≤ e ≤ 11` and `3 ≤ p ≤ 53` (`Fast.Good`).
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- The formats the fast code handles: the encoding fits in 64 bits and a
significand with two extra bits fits comfortably in 63. -/
structure Good (f : Format) : Prop where
  e2 : 2 ≤ f.e
  p3 : 3 ≤ f.p
  e11 : f.e ≤ 11
  p53 : f.p ≤ 53

theorem good_binary32 : Good Format.binary32 := ⟨by decide, by decide, by decide, by decide⟩
theorem good_binary64 : Good Format.binary64 := ⟨by decide, by decide, by decide, by decide⟩
theorem good_binary16 : Good Format.binary16 := ⟨by decide, by decide, by decide, by decide⟩
theorem good_bfloat16 : Good Format.bfloat16 := ⟨by decide, by decide, by decide, by decide⟩

/-- `Good f`, decided. -/
instance (f : Format) : Decidable (Good f) :=
  if h : 2 ≤ f.e ∧ 3 ≤ f.p ∧ f.e ≤ 11 ∧ f.p ≤ 53 then isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else isFalse fun g => h ⟨g.e2, g.p3, g.e11, g.p53⟩

/-- Precomputed constants of a format. -/
structure Consts where
  fb : Nat
  fbU : UInt64
  emin : Int
  maxQ : Int
  /-- `f.bias + f.fracBits`, for unpacking exponents. -/
  biasFb : Int
  /-- `2^fb` -/
  hidden : UInt64
  /-- `e + fb`, the position of the sign bit -/
  sgnSh : UInt64
  /-- `2^p` -/
  twoP : UInt64
  /-- `2^fb - 1` -/
  fracMask : UInt64
  /-- `2^e - 1` -/
  maxBE : UInt64
  /-- `2^(e + fb)` -/
  signBit : UInt64
  /-- `(2^e - 1) · 2^fb`: the positive infinity. -/
  infBits : UInt64
  /-- the largest finite positive encoding -/
  maxFin : UInt64

def Consts.of (f : Format) : Consts where
  fb := f.fracBits
  fbU := f.fracBits.toUInt64
  emin := f.emin
  maxQ := f.maxQuantumExp
  biasFb := (f.bias : Int) + f.fracBits
  hidden := (2 ^ f.fracBits).toUInt64
  sgnSh := (f.e + f.fracBits).toUInt64
  twoP := (2 ^ f.p).toUInt64
  fracMask := (2 ^ f.fracBits - 1).toUInt64
  maxBE := (2 ^ f.e - 1).toUInt64
  signBit := (2 ^ (f.e + f.fracBits)).toUInt64
  infBits := ((2 ^ f.e - 1) * 2 ^ f.fracBits).toUInt64
  maxFin := ((2 ^ f.e - 1) * 2 ^ f.fracBits - 1).toUInt64

/-- The rounding decision of `Ref.roundDiv` from the truncation `t` and the
comparisons of the remainder: `lt` (`2r < D`), `gt` (`D < 2r`), `z`
(`r = 0`). -/
@[inline] def pick (rm : RoundingMode) (neg : Bool) (t : UInt64) (lt gt z : Bool) : UInt64 :=
  match rm with
  | .nearestEven => if lt then t else if gt then t + 1 else if t % 2 = 0 then t else t + 1
  | .nearestAway => if lt then t else t + 1
  | .towardZero => t
  | .up => if z || neg then t else t + 1
  | .down => if z || !neg then t else t + 1
  | .odd => if z || t % 2 = 1 then t else t + 1

/-- Round `c / 2^sh` (`sh ≥ 1`, `0 < c < 2^63`) to an integer; also report
inexactness.  Shifts of 64 or more see only a nonzero value below half. -/
@[inline] def shiftRound (rm : RoundingMode) (neg : Bool) (c : UInt64) (sh : Nat) : UInt64 × Bool :=
  if sh < 64 then
    let s := sh.toUInt64
    let t := c >>> s
    let r := c &&& ((1 <<< s) - 1)
    let half : UInt64 := 1 <<< (s - 1)
    (pick rm neg t (r < half) (half < r) (r == 0), r != 0)
  else (pick rm neg 0 true false false, true)

/-- Round `c / 2^sh` for any integer `sh`; a nonpositive `sh` is an exact
left shift. -/
@[inline] def shiftRoundInt (rm : RoundingMode) (neg : Bool) (c : UInt64) (sh : Int) : UInt64 × Bool :=
  if sh ≤ 0 then (c <<< (-sh).toNat.toUInt64, false) else shiftRound rm neg c sh.toNat

/-- Round `c` (with `L = log₂ c`) to `fb + 1` significant bits. -/
@[inline] def normRound (C : Consts) (rm : RoundingMode) (neg : Bool) (c : UInt64) (L : Nat) :
    UInt64 × Bool :=
  shiftRoundInt rm neg c ((L : Int) - C.fb)

/-- The encoding of the overflow result (`overflowValue`). -/
@[inline] def overflowBits (C : Consts) (rm : RoundingMode) (neg : Bool) : UInt64 :=
  match rm with
  | .nearestEven | .nearestAway => if neg then C.signBit + C.infBits else C.infBits
  | .towardZero | .odd => if neg then C.signBit + C.maxFin else C.maxFin
  | .up => if neg then C.signBit + C.maxFin else C.infBits
  | .down => if neg then C.signBit + C.infBits else C.maxFin

/-- Round `(-1)^neg · c · 2^j` (`0 < c < 2^63`). -/
def roundCore (C : Consts) (rm : RoundingMode) (neg : Bool) (c : UInt64) (j : Int) :
    UInt64 × Flags :=
  let L := (log2U c).toNat
  let E : Int := L + j
  let sgn : UInt64 := if neg then C.signBit else 0
  if C.emin ≤ E then
    let r := normRound C rm neg c L
    let m := r.1
    let inex := r.2
    let mQ : UInt64 × Int := if m = C.twoP then (C.hidden, E - C.fb + 1) else (m, E - C.fb)
    if C.maxQ < mQ.2 then (overflowBits C rm neg, { overflow := true, precision := true })
    else
      (sgn + ((mQ.2 - (C.emin - C.fb) + 1).toNat.toUInt64 <<< C.fbU) + (mQ.1 - C.hidden),
        { precision := inex })
  else
    let r := shiftRoundInt rm neg c (C.emin - C.fb - j)
    let inex := r.2
    let tiny := !(E == C.emin - 1 && (normRound C rm neg c L).1 == C.twoP)
    (sgn + r.1, { precision := inex, underflow := inex && tiny })

/-! ## Correctness -/

theorem pick_spec (rm : RoundingMode) (neg : Bool) (t : UInt64) (N D : Nat)
    (ht : t.toNat = N / D) (ht1 : t.toNat + 1 < 2 ^ 64) :
    (pick rm neg t (decide (2 * (N % D) < D)) (decide (D < 2 * (N % D))) (decide (N % D = 0))).toNat
      = (roundDiv rm neg N D).1 := by
  have h1 : (t + 1).toNat = N / D + 1 := by
    rw [UInt64.toNat_add, ht]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by lia)]
  have h2 : (t % 2 = 0) ↔ N / D % 2 = 0 := by
    rw [← ht, ← UInt64.toNat_inj, UInt64.toNat_mod]; simp
  have h3 : (t % 2 = 1) ↔ N / D % 2 = 1 := by
    rw [← ht, ← UInt64.toNat_inj, UInt64.toNat_mod]; simp
  unfold pick roundDiv
  cases rm <;> simp only [decide_eq_true_eq, Bool.or_eq_true] <;>
    (repeat' split) <;> simp_all <;> lia

theorem beq_toNat (x y : UInt64) : (x == y) = (x.toNat == y.toNat) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun h' => h (UInt64.toNat_inj.1 h')
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h' => absurd h' h, fun h' => absurd h' this⟩
theorem beq_zero (x : UInt64) : (x == 0) = (x.toNat == 0) := by
  rw [beq_toNat]; rfl
theorem bne_zero (x : UInt64) : (x != 0) = (x.toNat != 0) := by
  simp only [bne, beq_zero]

theorem toNat_toUInt64_of_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64, Nat.mod_eq_of_lt h]

theorem two_pow_toUInt64 (k : Nat) (hk : k < 64) : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, toNat_toUInt64_of_lt (by lia)]
  simp only [UInt64.toNat_one]
  rw [Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]

private theorem shiftRound_spec (rm : RoundingMode) (neg : Bool) (c : UInt64) (sh : Nat)
    (hc : 0 < c.toNat) (hc63 : c.toNat < 2 ^ 63) (hsh : 0 < sh) :
    (shiftRound rm neg c sh).1.toNat = (roundDiv rm neg c.toNat (2 ^ sh)).1 ∧
      (shiftRound rm neg c sh).2 = (roundDiv rm neg c.toNat (2 ^ sh)).2 := by
  have hD : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hsnd : (roundDiv rm neg c.toNat (2 ^ sh)).2 = (c.toNat % 2 ^ sh != 0) := by
    unfold roundDiv; cases rm <;> rfl
  unfold shiftRound
  split
  · rename_i hlt
    simp only
    have hs : sh.toUInt64.toNat = sh := toNat_toUInt64_of_lt (by lia)
    have ht : (c >>> sh.toUInt64).toNat = c.toNat / 2 ^ sh := by
      rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    have hp := two_pow_toUInt64 sh hlt
    have hm : ((1 : UInt64) <<< sh.toUInt64 - 1).toNat = 2 ^ sh - 1 := by
      rw [UInt64.toNat_sub_of_le, hp]; · rfl
      rw [UInt64.le_iff_toNat_le, hp]; simp; exact Nat.one_le_two_pow
    have hr : (c &&& ((1 : UInt64) <<< sh.toUInt64 - 1)).toNat = c.toNat % 2 ^ sh := by
      rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hh : ((1 : UInt64) <<< (sh.toUInt64 - 1)).toNat = 2 ^ (sh - 1) := by
      have : sh.toUInt64 - 1 = (sh - 1).toUInt64 := by
        apply UInt64.toNat_inj.1
        rw [UInt64.toNat_sub_of_le, hs, toNat_toUInt64_of_lt (by lia)]; · rfl
        rw [UInt64.le_iff_toNat_le, hs]; simp; lia
      rw [this, two_pow_toUInt64 _ (by lia)]
    have e2 : 2 ^ sh = 2 * 2 ^ (sh - 1) := by rw [← Nat.pow_succ']; congr 1; lia
    have hlt' : decide (c &&& ((1 : UInt64) <<< sh.toUInt64 - 1) < (1 : UInt64) <<< (sh.toUInt64 - 1)) =
        decide (2 * (c.toNat % 2 ^ sh) < 2 ^ sh) := by
      simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
    have hgt' : decide ((1 : UInt64) <<< (sh.toUInt64 - 1) < (c &&& ((1 : UInt64) <<< sh.toUInt64 - 1))) =
        decide (2 ^ sh < 2 * (c.toNat % 2 ^ sh)) := by
      simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
    have hz : ((c &&& ((1 : UInt64) <<< sh.toUInt64 - 1)) == 0) = decide (c.toNat % 2 ^ sh = 0) := by
      rw [beq_zero, hr]; rfl
    have hnz : ((c &&& ((1 : UInt64) <<< sh.toUInt64 - 1)) != 0) = (c.toNat % 2 ^ sh != 0) := by
      rw [bne_zero, hr]
    refine ⟨?_, by rw [hsnd, hnz]⟩
    have := pick_spec rm neg (c >>> sh.toUInt64) c.toNat (2 ^ sh) ht (by
      rw [ht]; have := Nat.div_le_self c.toNat (2 ^ sh); lia)
    rw [← this, hlt', hgt', hz]
  · rename_i hge
    have hlt : c.toNat < 2 ^ sh := Nat.lt_of_lt_of_le hc63 (Nat.pow_le_pow_right (by decide) (by lia))
    have hdiv : c.toNat / 2 ^ sh = 0 := Nat.div_eq_of_lt hlt
    have hmod : c.toNat % 2 ^ sh = c.toNat := Nat.mod_eq_of_lt hlt
    have e2 : 2 ^ sh = 2 * 2 ^ (sh - 1) := by rw [← Nat.pow_succ']; congr 1; lia
    have h63 : 2 ^ 63 ≤ 2 ^ (sh - 1) := Nat.pow_le_pow_right (by decide) (by lia)
    have := pick_spec rm neg 0 c.toNat (2 ^ sh) (by simp [hdiv]) (by simp)
    rw [hmod] at this
    have d1 : decide (2 * c.toNat < 2 ^ sh) = true := by simp; lia
    have d2 : decide (2 ^ sh < 2 * c.toNat) = false := by simp; lia
    have d3 : decide (c.toNat = 0) = false := by simp; lia
    rw [d1, d2, d3] at this
    refine ⟨this, ?_⟩
    rw [hsnd, hmod]; simp; lia

theorem roundDiv_one (rm : RoundingMode) (neg : Bool) (N : Nat) :
    roundDiv rm neg N 1 = (N, false) := by
  unfold roundDiv; cases rm <;> simp [Nat.mod_one]

theorem shl_toNat (c : UInt64) (k : Nat) (hk : k < 64) (h : c.toNat * 2 ^ k < 2 ^ 64) :
    (c <<< k.toUInt64).toNat = c.toNat * 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, toNat_toUInt64_of_lt (by lia), Nat.mod_eq_of_lt hk,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem shiftRoundInt_spec (rm : RoundingMode) (neg : Bool) (c : UInt64) (sh : Int)
    (hc : 0 < c.toNat) (hc63 : c.toNat < 2 ^ 63) (hb : sh ≤ 0 → c.toNat * 2 ^ (-sh).toNat < 2 ^ 64) :
    roundDiv rm neg (scale c.toNat 1 (-sh)).1 (scale c.toNat 1 (-sh)).2 =
      ((shiftRoundInt rm neg c sh).1.toNat, (shiftRoundInt rm neg c sh).2) := by
  unfold shiftRoundInt
  rw [scale_eq]
  split
  · rename_i h
    have e : (-(-sh)).toNat = 0 := by lia
    rw [e, Nat.pow_zero, Nat.mul_one, roundDiv_one]
    have hk : (-sh).toNat < 64 := by
      false_or_by_contra; rename_i hk
      have := hb h
      have : 2 ^ 64 ≤ 2 ^ (-sh).toNat := Nat.pow_le_pow_right (by decide) (by lia)
      have := Nat.mul_le_mul hc this; lia
    rw [shl_toNat c _ hk (hb h)]
  · rename_i h
    have e1 : (-sh).toNat = 0 := by lia
    have e2 : (-(-sh)).toNat = sh.toNat := by lia
    rw [e1, e2, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    have := shiftRound_spec rm neg c sh.toNat hc hc63 (by lia)
    simp only; rw [this.1, this.2]

/-! ### Format facts -/

section
variable {f : Format}

theorem Good.fb_le (hf : Good f) : f.fracBits ≤ 52 := by
  have := hf.p53; unfold Format.fracBits; lia
theorem Good.p_eq (hf : Good f) : f.p = f.fracBits + 1 := by
  have := hf.p3; unfold Format.fracBits; lia
theorem Good.e_fb (hf : Good f) : f.e + f.fracBits ≤ 63 := by
  have := hf.p53; have := hf.e11; unfold Format.fracBits; lia
theorem Good.two_pow_e_fb (hf : Good f) : 2 ^ (f.e + f.fracBits) ≤ 2 ^ 63 :=
  Nat.pow_le_pow_right (by decide) hf.e_fb

theorem lt64_of_le63 {n : Nat} (h : n ≤ 2 ^ 63) : n < 2 ^ 64 := by
  have : 2 ^ 63 < 2 ^ 64 := by decide
  lia

theorem pow_lt_pow64 {k : Nat} (hk : k ≤ 63) : 2 ^ k < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by lia)

theorem hidden_toNat (hf : Good f) : (Consts.of f).hidden.toNat = 2 ^ f.fracBits :=
  toNat_toUInt64_of_lt (pow_lt_pow64 (by have := hf.fb_le; lia))
theorem twoP_toNat (hf : Good f) : (Consts.of f).twoP.toNat = 2 ^ f.p :=
  toNat_toUInt64_of_lt (pow_lt_pow64 (by have := hf.p53; lia))
theorem fbU_toNat (hf : Good f) : (Consts.of f).fbU.toNat = f.fracBits :=
  toNat_toUInt64_of_lt (by have := hf.fb_le; lia)
theorem signBit_toNat (hf : Good f) : (Consts.of f).signBit.toNat = 2 ^ (f.e + f.fracBits) :=
  toNat_toUInt64_of_lt (pow_lt_pow64 hf.e_fb)

theorem infBits_lt : (2 ^ f.e - 1) * 2 ^ f.fracBits < 2 ^ (f.e + f.fracBits) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := f.e); lia)
    (Nat.two_pow_pos _)
theorem infBits_toNat (hf : Good f) :
    (Consts.of f).infBits.toNat = (2 ^ f.e - 1) * 2 ^ f.fracBits :=
  toNat_toUInt64_of_lt (Nat.lt_trans (infBits_lt) (pow_lt_pow64 hf.e_fb))
private theorem maxFin_toNat (hf : Good f) :
    (Consts.of f).maxFin.toNat = (2 ^ f.e - 1) * 2 ^ f.fracBits - 1 :=
  toNat_toUInt64_of_lt (by have := infBits_lt (f := f); have := pow_lt_pow64 hf.e_fb; lia)

theorem add_toNat_of_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_toNat_of_le (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub_of_le]; exact UInt64.le_iff_toNat_le.2 h

theorem sgn_toNat (hf : Good f) (neg : Bool) :
    (if neg then (Consts.of f).signBit else 0).toNat = if neg then 2 ^ (f.e + f.fracBits) else 0 := by
  cases neg <;> simp [signBit_toNat hf]

theorem sgn_le (neg : Bool) : (if neg then 2 ^ (f.e + f.fracBits) else 0) ≤ 2 ^ (f.e + f.fracBits) := by
  cases neg <;> simp

/-- Packing sign, biased exponent and fraction. -/
private theorem pack_toNat (hf : Good f) (neg : Bool) (be : Nat) (fr : UInt64) (hbe : be < 2 ^ f.e)
    (hfr : fr.toNat < 2 ^ f.fracBits) :
    ((if neg then (Consts.of f).signBit else 0) + (be.toUInt64 <<< (Consts.of f).fbU) + fr).toNat
      = (if neg then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + fr.toNat := by
  have h1 : be * 2 ^ f.fracBits + 2 ^ f.fracBits ≤ 2 ^ (f.e + f.fracBits) := by
    rw [Nat.pow_add, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hbe
  have h2 := hf.two_pow_e_fb
  have h3 := sgn_le (f := f) neg
  have hbe64 : be < 2 ^ 64 := Nat.lt_of_lt_of_le hbe (Nat.pow_le_pow_right (by decide)
    (by have := hf.e11; lia))
  have hsh : (be.toUInt64 <<< (Consts.of f).fbU).toNat = be * 2 ^ f.fracBits := by
    have hfb64 : f.fracBits % 64 = f.fracBits := Nat.mod_eq_of_lt (by have := hf.fb_le; lia)
    have hlt : be * 2 ^ f.fracBits < 2 ^ 64 := by
      have := pow_lt_pow64 hf.e_fb; lia
    rw [UInt64.toNat_shiftLeft, fbU_toNat hf, toNat_toUInt64_of_lt hbe64, hfb64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hlt]
  rw [add_toNat_of_lt, add_toNat_of_lt, sgn_toNat hf, hsh]
  · rw [sgn_toNat hf, hsh]; lia
  · rw [add_toNat_of_lt, sgn_toNat hf, hsh]
    · lia
    · rw [sgn_toNat hf, hsh]; lia

private theorem packSub_toNat (hf : Good f) (neg : Bool) (m : UInt64) (hm : m.toNat ≤ 2 ^ f.fracBits) :
    ((if neg then (Consts.of f).signBit else 0) + m).toNat
      = (if neg then 2 ^ (f.e + f.fracBits) else 0) + m.toNat := by
  have h2 := hf.two_pow_e_fb
  have h3 := sgn_le (f := f) neg
  have h4 : 2 ^ f.fracBits * 2 ≤ 2 ^ (f.e + f.fracBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ f.e)]
    have h22 : 2 ≤ 2 ^ f.e := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hf.e2)
    exact Nat.mul_le_mul_left _ h22
  rw [add_toNat_of_lt, sgn_toNat hf]; rw [sgn_toNat hf]; lia

theorem ofFields_eq (s : Bool) (be m : Nat) :
    (Bits.ofFields s be m : Bits f) =
      BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m) :=
  rfl

private theorem overflowBits_eq (hf : Good f) (rm : RoundingMode) (neg : Bool) :
    BitVec.ofNat f.width (overflowBits (Consts.of f) rm neg).toNat = encode (overflowValue f rm neg) := by
  have hi := infBits_lt (f := f)
  have h2 := hf.two_pow_e_fb
  have hfb := Nat.two_pow_pos f.fracBits
  have hpos : 1 ≤ 2 ^ f.e - 1 := by
    have : 2 ≤ 2 ^ f.e := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hf.e2)
    lia
  have hm : 2 ^ f.fracBits ≤ (2 ^ f.e - 1) * 2 ^ f.fracBits := by
    have := Nat.mul_le_mul_right (2 ^ f.fracBits) hpos; lia
  have e1 : ((Consts.of f).signBit + (Consts.of f).infBits).toNat =
      2 ^ (f.e + f.fracBits) + (2 ^ f.e - 1) * 2 ^ f.fracBits := by
    rw [add_toNat_of_lt, signBit_toNat hf, infBits_toNat hf]
    rw [signBit_toNat hf, infBits_toNat hf]; lia
  have e2 : ((Consts.of f).signBit + (Consts.of f).maxFin).toNat =
      2 ^ (f.e + f.fracBits) + ((2 ^ f.e - 1) * 2 ^ f.fracBits - 1) := by
    rw [add_toNat_of_lt, signBit_toNat hf, maxFin_toNat hf]
    rw [signBit_toNat hf, maxFin_toNat hf]; lia
  have e3 : (2 ^ f.e - 1 - 1) * 2 ^ f.fracBits + (2 ^ f.fracBits - 1) =
      (2 ^ f.e - 1) * 2 ^ f.fracBits - 1 := by
    rw [Nat.sub_mul, Nat.one_mul]; lia
  unfold overflowBits overflowValue
  cases rm <;> cases neg <;>
    simp only [encode_eq_encodeFields, encodeFields, ofFields_eq, Value.maxFinite, Format.maxBExp, e1, e2, infBits_toNat hf,
      maxFin_toNat hf, ite_true, ite_false, Bool.false_eq_true] <;>
    (try congr 1) <;> lia

@[simp] theorem Consts.of_fb : (Consts.of f).fb = f.fracBits := rfl
@[simp] theorem Consts.of_emin : (Consts.of f).emin = f.emin := rfl
@[simp] theorem Consts.of_maxQ : (Consts.of f).maxQ = f.maxQuantumExp := rfl
@[simp] theorem Consts.of_biasFb : (Consts.of f).biasFb = (f.bias : Int) + f.fracBits := rfl

end

theorem quot_ge (c L : Nat) (s : Int) (b : Nat) (hc : 2 ^ L ≤ c) (h : (b : Int) ≤ L + s) :
    2 ^ b ≤ (scale c 1 s).1 / (scale c 1 s).2 := by
  rw [scale_eq]; simp only [Nat.one_mul]
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
  calc 2 ^ (b + (-s).toNat) ≤ 2 ^ (L + s.toNat) := Nat.pow_le_pow_right (by decide) (by lia)
    _ = 2 ^ L * 2 ^ s.toNat := Nat.pow_add _ _ _
    _ ≤ c * 2 ^ s.toNat := Nat.mul_le_mul_right _ hc

theorem quot_lt (c L : Nat) (s : Int) (b : Nat) (hc : c < 2 ^ (L + 1)) (h : (L : Int) + 1 + s ≤ b) :
    (scale c 1 s).1 / (scale c 1 s).2 < 2 ^ b := by
  rw [scale_eq]; simp only [Nat.one_mul]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  calc c * 2 ^ s.toNat < 2 ^ (L + 1) * 2 ^ s.toNat :=
        Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _)
    _ = 2 ^ (L + 1 + s.toNat) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (b + (-s).toNat) := Nat.pow_le_pow_right (by decide) (by lia)

theorem lor_one (t : Nat) : t ||| 1 = t + (1 - t % 2) := by
  have h := Nat.div_add_mod t 2
  have : t ||| 1 = 2 * (t / 2) + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have : (2 * (t / 2) + 1) / 2 = t / 2 := by lia
      simp [this]
  lia

theorem toNat_log2 (c : UInt64) : c.log2.toNat = Nat.log2 c.toNat := by rfl

theorem roundDiv_le_succ (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    N / D ≤ (roundDiv rm neg N D).1 ∧ (roundDiv rm neg N D).1 ≤ N / D + 1 := by
  rcases roundDiv_fst_cases rm neg N D with h | h <;> lia

/-- **The rounding core equals the reference rounding.** -/
theorem roundCore_eq (f : Format) (hf : Good f) (rm : RoundingMode) (neg : Bool) (c : UInt64)
    (j : Int) (hc : 0 < c.toNat) (hc63 : c.toNat < 2 ^ 63) :
    (BitVec.ofNat f.width (roundCore (Consts.of f) rm neg c j).1.toNat,
      (roundCore (Consts.of f) rm neg c j).2) = Ref.roundBits f rm neg c.toNat 1 j := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c.toNat
  have hL63 : Nat.log2 c.toNat < 63 := (Nat.log2_lt (Nat.ne_of_gt hc)).2 hc63
  have hlog := log2_c c.toNat j hc
  have hc0 : c.toNat ≠ 0 := Nat.ne_of_gt hc
  unfold roundCore Ref.roundBits Ref.round
  simp only [toNat_log2U, hlog, hc0, ite_false, Consts.of_fb, Consts.of_emin, Consts.of_maxQ,
    normRound]
  obtain ⟨L, hLdef⟩ : ∃ L, Nat.log2 c.toNat = L := ⟨_, rfl⟩
  simp only [hLdef] at hL1 hL2 hL63 ⊢
  have hfb := hf.fb_le
  have hp := hf.p_eq
  have hemin : f.emin ≤ f.maxQuantumExp + f.fracBits := by
    unfold Format.emin Format.maxQuantumExp Format.emax Format.bias
    have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by have := hf.e2; lia)
    lia
  -- the rounding at the unbounded quantum `L + j - fb`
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
  generalize shiftRoundInt rm neg c ((L : Int) - f.fracBits) = r at hN hNb
  have ex : j - ((L : Int) + j - f.fracBits) = -((L : Int) - f.fracBits) := by lia
  by_cases hE : f.emin ≤ (L : Int) + j
  · -- normal binade
    have hQ : f.quantumExp ((L : Int) + j) = (L : Int) + j - f.fracBits := by
      unfold Format.quantumExp; rw [Int.max_eq_left hE]
    simp only [hE, ite_true, hQ, ex, hN]
    simp only at hNb
    have htw : (r.1 = (Consts.of f).twoP) ↔ r.1.toNat = 2 ^ f.p := by
      rw [← UInt64.toNat_inj, twoP_toNat hf]
    have hd : ∀ (m : Nat) (Q : Int), 2 ^ f.fracBits ≤ m → f.emin ≤ Q + f.fracBits →
        decide (m < 2 ^ (f.emin - Q).toNat) = false := by
      intro m Q hm hQ'
      simp only [decide_eq_false_iff_not, Nat.not_lt]
      have : (f.emin - Q).toNat ≤ f.fracBits := by lia
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) hm
    have hm1 : 2 ^ f.fracBits ≤ r.1.toNat := Nat.le_trans hNlo hNb.1
    have hpp : 2 ^ f.fracBits ≤ 2 ^ f.p := Nat.pow_le_pow_right (by decide) (by lia)
    have hbe : ∀ Q : Int, Q ≤ f.maxQuantumExp → (Q - (f.emin - f.fracBits) + 1).toNat < 2 ^ f.e := by
      intro Q hQ'
      simp only [Format.maxQuantumExp, Format.emax, Format.emin, Format.bias] at hQ' ⊢
      have h1 : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by
        rw [← Nat.pow_succ']; congr 1; have := hf.e2; lia
      have : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
      lia
    have hsnd : ∀ b : Bool, ({ precision := r.2, underflow := r.2 && b } : Flags) = { precision := r.2 } →
        True := fun _ _ => trivial
    clear hsnd
    by_cases hcar : r.1.toNat = 2 ^ f.p
    · have h' : r.1 = (Consts.of f).twoP := htw.2 hcar
      simp only [ite_eq_left h', hcar, ite_true]
      by_cases hov : f.maxQuantumExp < ↑L + j - ↑f.fracBits + 1
      · simp only [hov, ite_true]; rw [overflowBits_eq hf]
      · simp only [hov, ite_false, hd (2 ^ f.p) ((L : Int) + j - f.fracBits) hpp (by lia), ite_self, Bool.and_false, Nat.lt_irrefl,
          encode_eq_encodeFields, encodeFields, ofFields_eq, Nat.sub_self, UInt64.sub_self]
        rw [pack_toNat hf neg _ 0 (hbe _ (by lia)) (by simp; exact Nat.two_pow_pos _)]
        simp
    · have h' : ¬ r.1 = (Consts.of f).twoP := fun h => hcar (htw.1 h)
      simp only [ite_eq_right h', hcar, ite_false]
      by_cases hov : f.maxQuantumExp < ↑L + j - ↑f.fracBits
      · simp only [hov, ite_true]; rw [overflowBits_eq hf]
      · have hlt : ¬ r.1.toNat < 2 ^ f.fracBits := by lia
        have h2p : 2 ^ f.p = 2 * 2 ^ f.fracBits := by rw [hp, Nat.pow_succ]; lia
        simp only [hov, ite_false, hd r.1.toNat ((L : Int) + j - f.fracBits) hm1 (by lia),
          ite_self, Bool.and_false, hlt, encode_eq_encodeFields, encodeFields, ofFields_eq]
        have hfr : (r.1 - (Consts.of f).hidden).toNat = r.1.toNat - 2 ^ f.fracBits := by
          rw [sub_toNat_of_le, hidden_toNat hf]; rw [hidden_toNat hf]; exact hm1
        rw [pack_toNat hf neg _ _ (hbe _ (by lia)) (by rw [hfr]; lia), hfr]
  · have hQ : f.quantumExp ((L : Int) + j) = f.emin - f.fracBits := by
      unfold Format.quantumExp; rw [Int.max_eq_right (by lia)]
    have ex2 : j - (f.emin - f.fracBits) = -(f.emin - f.fracBits - j) := by lia
    have hS := shiftRoundInt_spec rm neg c (f.emin - f.fracBits - j) hc hc63 (by
      intro h
      have e : (-(f.emin - f.fracBits - j)).toNat = (j - (f.emin - f.fracBits)).toNat := by lia
      rw [e]
      have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (j - (f.emin - f.fracBits)).toNat)
      rw [← Nat.pow_add] at this
      have : 2 ^ (L + 1 + (j - (f.emin - f.fracBits)).toNat) ≤ 2 ^ 64 :=
        Nat.pow_le_pow_right (by decide) (by lia)
      lia)
    have hShi := quot_lt c.toNat L (-(f.emin - f.fracBits - j)) f.fracBits hL2 (by lia)
    have hSb := roundDiv_le_succ rm neg (scale c.toNat 1 (-(f.emin - f.fracBits - j))).1
      (scale c.toNat 1 (-(f.emin - f.fracBits - j))).2
    rw [hS] at hSb
    simp only at hSb
    generalize shiftRoundInt rm neg c (f.emin - f.fracBits - j) = rs at hS hSb
    simp only [hE, ite_false, hQ, ex, ex2, hS, hN]
    have hpp : 2 ^ f.fracBits < 2 ^ f.p := Nat.pow_lt_pow_right (by decide) (by lia)
    have hcar : ¬ rs.1.toNat = 2 ^ f.p := by lia
    have hov : ¬ f.maxQuantumExp < f.emin - f.fracBits := by lia
    have hQu : (L : Int) + j - f.fracBits < f.emin := by lia
    simp only [hcar, hov, hQu, ite_false, ite_true]
    have hr1 : r.1.toNat ≤ 2 ^ f.p := by simp only at hNb; lia
    have htiny : decide (r.1.toNat < 2 ^ (f.emin - (↑L + j - ↑f.fracBits)).toNat) =
        !((L : Int) + j == f.emin - 1 && r.1 == (Consts.of f).twoP) := by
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
        rw [h1']; simp; lia
    rw [htiny]
    have hpk := packSub_toNat hf neg rs.1 (by lia)
    by_cases hsm : rs.1.toNat < 2 ^ f.fracBits
    · simp only [hsm, ite_true, hpk]
      simp [encode_eq_encodeFields, encodeFields, ofFields_eq]
    · have he : rs.1.toNat = 2 ^ f.fracBits := by lia
      simp only [hpk, he]
      simp [encode_eq_encodeFields, encodeFields, ofFields_eq]

end Fast
end IEEEFloat
