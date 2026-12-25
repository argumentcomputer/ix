/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
Adapted from lean-hardware-float (Apache-2.0, Lean FRO, LLC):
X86Float/C/NaNRel.lean and X86Float/Theory/QuietNaN.lean.
-/

import IxFP.Spec.IEEE.C.Basic
import IxFP.Spec.IEEE.C.NaNRel
import IxFP.Spec.X86.Theory.ClassTables
import IxFP.Spec.IEEE.Theory.Representable

/-!
# `NaNRel` / `~_qNaN` Equivalence, Congruence, and `noSNaN` Ingress Theorems

Defines `NaNRel` (alias `QNaNEq`, denoted `~_qNaN` conceptually) over `Bits f`
and proves:

* Equivalence (`refl`, `symm`, `trans`) and `isNaN_eq` / `eq_of_not_isNaN`.
* Arithmetic & conversion congruence at `x86Policy` for:
  `add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `convert`, `min`, `max`.
* Comparison & float-to-int invariance:
  `cmp`, `comi` (bits + flags), `ucomi` (bits), `lt`, `le`, `eq` (bits),
  `unordered` (bits), `toInt?`, `cvtt` (bits + flags).
* Arithmetic / conversion never emit signaling NaNs:
  `add_isSNaN`, `sub_isSNaN`, `mul_isSNaN`, `div_isSNaN`, `sqrt_isSNaN`,
  `fma_isSNaN`, `convert_isSNaN`.
* Explicit `noSNaN` ingress theorems for sign-bit operations:
  `neg`, `abs`, and `copysign` do **NOT** quiet an input `sNaN`
  (`isSNaN_neg`, `isSNaN_abs`, `isSNaN_copysign`), and preserve `noSNaN`
  and `NaNRel` when `sNaN` is excluded at ingress (`neg_noSNaN`, `abs_noSNaN`,
  `copysign_noSNaN`, `NaNRel.neg`, `NaNRel.abs`, `NaNRel.copysign_arg1`).
* Counterexamples proving `copysign` arg2, `signbit`, `add` flags, and
  `ucomi` flags do NOT respect `NaNRel`.
-/

namespace IxFP
namespace Spec

open IEEEFloat X86Float

/-- Payload- and sign-agnostic NaN equivalence (`~_qNaN`): bit-equal, or both NaNs. -/
abbrev NaNRel {f : Format} (a b : Bits f) : Prop := IEEEFloat.C.NaNRel a b

/-- `noSNaN` ingress predicate: `a` is not a signaling NaN. -/
def noSNaN {f : Format} (a : Bits f) : Prop := a.isSNaN = false

instance {f : Format} (a : Bits f) : Decidable (noSNaN a) :=
  inferInstanceAs (Decidable (_ = false))

namespace NaNRel

variable {f : Format} {a a' b b' c c' : Bits f}

theorem refl (a : Bits f) : NaNRel a a := IEEEFloat.C.NaNRel.refl a
theorem symm (h : NaNRel a b) : NaNRel b a := IEEEFloat.C.NaNRel.symm h
theorem trans (h1 : NaNRel a b) (h2 : NaNRel b c) : NaNRel a c :=
  IEEEFloat.C.NaNRel.trans h1 h2

theorem isNaN_eq (h : NaNRel a b) : a.isNaN = b.isNaN := IEEEFloat.C.NaNRel.isNaN_eq h

theorem eq_of_not_isNaN (h : NaNRel a b) (ha : a.isNaN = false) : a = b :=
  IEEEFloat.C.NaNRel.eq_of_not_isNaN h ha

/-! ## `noSNaN` & Non-Quieting Sign-Bit Theorems -/

/-- `Bits.isQNaN` equals `isNaN && !isSNaN`. -/
theorem isQNaN_eq (a : Bits f) : a.isQNaN = (a.isNaN && !a.isSNaN) := by
  unfold Bits.isQNaN Bits.isNaN Bits.isSNaN
  generalize decode a = v
  cases v with
  | nan s m => simp only [Value.isQNaN, Value.isSNaN, Value.isNaN, Value.cls]; split <;> rfl
  | inf s => rfl
  | finite s be m =>
    simp only [Value.isQNaN, Value.isSNaN, Value.isNaN, Value.cls]
    split <;> (try split) <;> rfl

theorem isQNaN_of_noSNaN {a : Bits f} (hn : a.isNaN = true) (hs : noSNaN a) :
    a.isQNaN = true := by
  rw [isQNaN_eq, hn, hs]; rfl

theorem isSNaN_of_isQNaN {a : Bits f} (h : a.isQNaN = true) : noSNaN a := by
  unfold noSNaN
  rw [isQNaN_eq] at h
  cases hs : a.isSNaN <;> simp_all

theorem isSNaN_encode {v : Value f} (hv : v.Valid) (hn : v.isNaN = false) :
    noSNaN (encode v) := by
  unfold noSNaN Bits.isSNaN
  rw [decode_encode hv]
  cases v with
  | nan _ _ => cases hn
  | inf _ => rfl
  | finite _ _ _ => simp only [Value.isSNaN, Value.cls]; split <;> (try split) <;> rfl

private theorem copysign_testBit (x y : Bits f) (i : Nat) (hi : i < f.width - 1) :
    (IEEEFloat.C.copysign x y).toNat.testBit i = x.toNat.testBit i := by
  have hsm : (Bits.signMask f).toNat = 2 ^ (f.width - 1) := by
    unfold Bits.signMask Format.width Format.fracBits
    have h1 : f.e + (f.p - 1) = 1 + f.e + (f.p - 1) - 1 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), h1]
  have hlt_w : i < f.width := by omega
  have hne : f.width - 1 ≠ i := by omega
  unfold IEEEFloat.C.copysign
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_not,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, hsm, Nat.testBit_two_pow]
  have hnot_tb : ((2 ^ f.width - 1 - 2 ^ (f.width - 1)).testBit i) = true := by
    have h2 : 2 ^ f.width = 2 * 2 ^ (f.width - 1) := by
      have hw : f.width = (f.width - 1) + 1 := by omega
      exact hw ▸ (Nat.pow_succ 2 (f.width - 1)).trans (Nat.mul_comm _ _)
    have h1 : 2 ^ f.width - 1 - 2 ^ (f.width - 1) = 2 ^ (f.width - 1) - 1 := by omega
    rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  simp [hne, hnot_tb]

private theorem copysign_bexp (x y : Bits f) :
    (IEEEFloat.C.copysign x y).bexp = x.bexp := by
  unfold Bits.bexp
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hi : i < f.e
  · simp [hi, copysign_testBit x y (f.fracBits + i) (by unfold Format.width; omega)]
  · simp [hi]

private theorem copysign_frac (x y : Bits f) :
    (IEEEFloat.C.copysign x y).frac = x.frac := by
  unfold Bits.frac
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < f.fracBits
  · simp [hi, copysign_testBit x y i (by unfold Format.width; omega)]
  · simp [hi]

/-- `copysign` preserves `bexp` and `frac`, so it does NOT quiet an input `sNaN`! -/
theorem isNaN_copysign (x y : Bits f) : (IEEEFloat.C.copysign x y).isNaN = x.isNaN := by
  unfold Bits.isNaN
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, copysign_bexp, copysign_frac]
  split <;> (try split) <;> rfl

/-- `copysign x y` preserves `sNaN` status of `x` identically (does NOT quiet `sNaN`). -/
theorem isSNaN_copysign (x y : Bits f) : (IEEEFloat.C.copysign x y).isSNaN = x.isSNaN := by
  unfold Bits.isSNaN
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, copysign_bexp, copysign_frac]
  split <;> (try split) <;> rfl

/-- `neg` does NOT quiet an input `sNaN`! -/
theorem isSNaN_neg (a : Bits f) : (IEEEFloat.Spec.neg f a).isSNaN = a.isSNaN :=
  IEEEFloat.Spec.isSNaN_neg a

/-- `abs` does NOT quiet an input `sNaN`! -/
theorem isSNaN_abs (a : Bits f) : (IEEEFloat.Spec.abs f a).isSNaN = a.isSNaN := by
  unfold Bits.isSNaN
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields,
    IEEEFloat.Spec.bexp_abs, IEEEFloat.Spec.frac_abs]
  split <;> (try split) <;> rfl

/-- Under `noSNaN` ingress, `neg` preserves `noSNaN`. -/
theorem neg_noSNaN {a : Bits f} (ha : noSNaN a) : noSNaN (IEEEFloat.Spec.neg f a) := by
  unfold noSNaN at *; rw [isSNaN_neg]; exact ha

/-- Under `noSNaN` ingress, `abs` preserves `noSNaN`. -/
theorem abs_noSNaN {a : Bits f} (ha : noSNaN a) : noSNaN (IEEEFloat.Spec.abs f a) := by
  unfold noSNaN at *; rw [isSNaN_abs]; exact ha

/-- Under `noSNaN` ingress on `x`, `copysign x y` preserves `noSNaN`. -/
theorem copysign_noSNaN {x y : Bits f} (hx : noSNaN x) : noSNaN (IEEEFloat.C.copysign x y) := by
  unfold noSNaN at *; rw [isSNaN_copysign]; exact hx

/-- Under `noSNaN` ingress, `neg` preserves `NaNRel` and never emits `sNaN`. -/
theorem neg_congr_noSNaN (ha : NaNRel a a') (hs : noSNaN a) (hs' : noSNaN a') :
    NaNRel (IEEEFloat.Spec.neg f a) (IEEEFloat.Spec.neg f a') ∧
      noSNaN (IEEEFloat.Spec.neg f a) ∧ noSNaN (IEEEFloat.Spec.neg f a') :=
  ⟨IEEEFloat.C.NaNRel.map₁ (IEEEFloat.Spec.neg f)
      (fun x h => by rw [IEEEFloat.Spec.isNaN_neg]; exact h) ha,
   neg_noSNaN hs, neg_noSNaN hs'⟩

/-- Under `noSNaN` ingress, `abs` preserves `NaNRel` and never emits `sNaN`. -/
theorem abs_congr_noSNaN (ha : NaNRel a a') (hs : noSNaN a) (hs' : noSNaN a') :
    NaNRel (IEEEFloat.Spec.abs f a) (IEEEFloat.Spec.abs f a') ∧
      noSNaN (IEEEFloat.Spec.abs f a) ∧ noSNaN (IEEEFloat.Spec.abs f a') :=
  ⟨IEEEFloat.C.NaNRel.map₁ (IEEEFloat.Spec.abs f)
      (fun x h => by rw [IEEEFloat.Spec.isNaN_abs]; exact h) ha,
   abs_noSNaN hs, abs_noSNaN hs'⟩

/-- Under `noSNaN` ingress on arg1 (fixed sign source `y`), `copysign` preserves `NaNRel`. -/
theorem copysign_arg1_congr_noSNaN (ha : NaNRel a a') (y : Bits f)
    (hs : noSNaN a) (hs' : noSNaN a') :
    NaNRel (IEEEFloat.C.copysign a y) (IEEEFloat.C.copysign a' y) ∧
      noSNaN (IEEEFloat.C.copysign a y) ∧ noSNaN (IEEEFloat.C.copysign a' y) :=
  ⟨IEEEFloat.C.NaNRel.map₁ (fun x => IEEEFloat.C.copysign x y)
      (fun x h => by rw [isNaN_copysign]; exact h) ha,
   copysign_noSNaN hs, copysign_noSNaN hs'⟩

/-! ## Arithmetic Results Are NaNs When Any Operand Is -/

section NaNResults

variable (hf : f.WF) (rm : RoundingMode)
include hf

theorem add_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (IEEEFloat.Spec.add x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.add_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem add_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (IEEEFloat.Spec.add x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.add_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact add_isNaN_left hf rm a b ha

theorem sub_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (IEEEFloat.Spec.sub x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.sub_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem sub_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (IEEEFloat.Spec.sub x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.sub_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact sub_isNaN_left hf rm a b ha

theorem mul_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (IEEEFloat.Spec.mul x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.mul_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem mul_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (IEEEFloat.Spec.mul x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.mul_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact mul_isNaN_left hf rm a b ha

theorem div_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (IEEEFloat.Spec.div x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.div_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem div_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (IEEEFloat.Spec.div x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.div_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact div_isNaN_left hf rm a b ha

theorem sqrt_isNaN (a : Bits f) (ha : a.isNaN = true) :
    (IEEEFloat.Spec.sqrt x86Policy f rm a).1.isNaN = true := by
  rw [SSE.sqrt_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem fma_isNaN (x y z : Bits f) (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    (IEEEFloat.Spec.fma x86Policy f rm x y z).1.isNaN = true := by
  rw [SSE.fma_table]; simp only [h, ite_true]
  apply Bits.isNaN_quiet hf
  split
  · assumption
  · split
    · assumption
    · simp_all

end NaNResults

/-! ## `NaNRel` Congruence Theorems for `{+, -, *, /, sqrt, fma, fcvt}` -/

section Congruence

variable (hf : f.WF) (rm : RoundingMode)
include hf

theorem add (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (IEEEFloat.Spec.add x86Policy f rm a b).1 (IEEEFloat.Spec.add x86Policy f rm a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (IEEEFloat.Spec.add x86Policy f rm a b).1)
    (add_isNaN_left hf rm) (add_isNaN_right hf rm) ha hb

theorem sub (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (IEEEFloat.Spec.sub x86Policy f rm a b).1 (IEEEFloat.Spec.sub x86Policy f rm a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (IEEEFloat.Spec.sub x86Policy f rm a b).1)
    (sub_isNaN_left hf rm) (sub_isNaN_right hf rm) ha hb

theorem mul (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (IEEEFloat.Spec.mul x86Policy f rm a b).1 (IEEEFloat.Spec.mul x86Policy f rm a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (IEEEFloat.Spec.mul x86Policy f rm a b).1)
    (mul_isNaN_left hf rm) (mul_isNaN_right hf rm) ha hb

theorem div (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (IEEEFloat.Spec.div x86Policy f rm a b).1 (IEEEFloat.Spec.div x86Policy f rm a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (IEEEFloat.Spec.div x86Policy f rm a b).1)
    (div_isNaN_left hf rm) (div_isNaN_right hf rm) ha hb

theorem sqrt (ha : NaNRel a a') :
    NaNRel (IEEEFloat.Spec.sqrt x86Policy f rm a).1 (IEEEFloat.Spec.sqrt x86Policy f rm a').1 :=
  IEEEFloat.C.NaNRel.map₁ (fun a => (IEEEFloat.Spec.sqrt x86Policy f rm a).1)
    (sqrt_isNaN hf rm) ha

theorem fma (ha : NaNRel a a') (hb : NaNRel b b') (hc : NaNRel c c') :
    NaNRel (IEEEFloat.Spec.fma x86Policy f rm a b c).1
      (IEEEFloat.Spec.fma x86Policy f rm a' b' c').1 :=
  IEEEFloat.C.NaNRel.map₃ (fun a b c => (IEEEFloat.Spec.fma x86Policy f rm a b c).1)
    (fun a b c h => fma_isNaN hf rm a b c (by simp [h]))
    (fun a b c h => fma_isNaN hf rm a b c (by simp [h]))
    (fun a b c h => fma_isNaN hf rm a b c (by simp [h])) ha hb hc

end Congruence

theorem convert (src dst : Format) (hdst : dst.WF) (rm : RoundingMode) {a a' : Bits src}
    (ha : NaNRel a a') :
    NaNRel (IEEEFloat.Spec.convert x86Policy rm src dst a).1
      (IEEEFloat.Spec.convert x86Policy rm src dst a').1 :=
  IEEEFloat.C.NaNRel.map₁ (fun a => (IEEEFloat.Spec.convert x86Policy rm src dst a).1)
    (fun a h => by rw [SSE.convert_table]; simp [h]; exact NaN.convert_isNaN src dst hdst a) ha

/-! ## Comparisons & `cvtt` Invariance -/

private theorem cmpDenormal_nan_l (a a' b : Bits f) (ha : a.isNaN = true) (ha' : a'.isNaN = true) :
    SSE.cmpDenormal f a b = SSE.cmpDenormal f a' b := by
  unfold SSE.cmpDenormal; simp [ha, ha']

private theorem cmpDenormal_nan_r (a b b' : Bits f) (hb : b.isNaN = true) (hb' : b'.isNaN = true) :
    SSE.cmpDenormal f a b = SSE.cmpDenormal f a b' := by
  unfold SSE.cmpDenormal; simp [hb, hb']

theorem cmp (ha : NaNRel a a') (hb : NaNRel b b') :
    IEEEFloat.Spec.cmp f a b = IEEEFloat.Spec.cmp f a' b' :=
  IEEEFloat.C.NaNRel.cmp ha hb

theorem cmpDenormal (ha : NaNRel a a') (hb : NaNRel b b') :
    SSE.cmpDenormal f a b = SSE.cmpDenormal f a' b' :=
  IEEEFloat.C.NaNRel.eq₂ (SSE.cmpDenormal f) cmpDenormal_nan_l cmpDenormal_nan_r ha hb

theorem comi (ha : NaNRel a a') (hb : NaNRel b b') :
    IEEEFloat.Spec.compare x86Policy f true a b =
      IEEEFloat.Spec.compare x86Policy f true a' b' := by
  rw [SSE.compare_signaling, SSE.compare_signaling, cmp ha hb, cmpDenormal ha hb,
    ha.isNaN_eq, hb.isNaN_eq]

theorem ucomi (ha : NaNRel a a') (hb : NaNRel b b') :
    (IEEEFloat.Spec.compare x86Policy f false a b).1 =
      (IEEEFloat.Spec.compare x86Policy f false a' b').1 :=
  cmp ha hb

theorem lt (ha : NaNRel a a') (hb : NaNRel b b') :
    IEEEFloat.Spec.lt x86Policy f a b = IEEEFloat.Spec.lt x86Policy f a' b' := by
  rw [SSE.lt_cmp, SSE.lt_cmp, cmp ha hb, cmpDenormal ha hb, ha.isNaN_eq, hb.isNaN_eq]

theorem le (ha : NaNRel a a') (hb : NaNRel b b') :
    IEEEFloat.Spec.le x86Policy f a b = IEEEFloat.Spec.le x86Policy f a' b' := by
  rw [SSE.le_cmp, SSE.le_cmp, cmp ha hb, cmpDenormal ha hb, ha.isNaN_eq, hb.isNaN_eq]

theorem eq (ha : NaNRel a a') (hb : NaNRel b b') :
    (IEEEFloat.Spec.eq x86Policy f a b).1 = (IEEEFloat.Spec.eq x86Policy f a' b').1 := by
  rw [SSE.eq_cmp, SSE.eq_cmp, cmp ha hb]

theorem unordered (ha : NaNRel a a') (hb : NaNRel b b') :
    (IEEEFloat.Spec.unordered x86Policy f a b).1 =
      (IEEEFloat.Spec.unordered x86Policy f a' b').1 := by
  rw [SSE.unordered_cmp, SSE.unordered_cmp, cmp ha hb]

theorem toInt? (lo hi : Int) (ha : NaNRel a a') :
    IEEEFloat.Spec.toInt? f lo hi a = IEEEFloat.Spec.toInt? f lo hi a' :=
  IEEEFloat.C.NaNRel.toInt? lo hi ha

theorem cvtt (w : Nat) (ha : NaNRel a a') :
    IEEEFloat.Spec.toInt x86Policy f .towardZero true w a =
      IEEEFloat.Spec.toInt x86Policy f .towardZero true w a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  · simp only [SSE.toInt_eq_toInt?]
    have hnan : ∀ x : Bits f, x.isNaN = true →
        IEEEFloat.Spec.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) x = none := by
      intro x hx
      unfold IEEEFloat.Spec.toInt?
      have : (decode x).isNaN = true := hx
      cases hd : decode x <;> simp_all [Value.isNaN]
    rw [hnan a h, hnan a' h']

/-! ## Arithmetic & Conversion Never Emit `sNaN` -/

section NeverSNaN

variable (hf : f.WF) (rm : RoundingMode)
include hf

omit hf in
private theorem inf_noSNaN (s : Bool) : noSNaN (IEEEFloat.Spec.inf f s) := by
  unfold noSNaN Bits.isSNaN; rw [IEEEFloat.Spec.decode_inf]; rfl

private theorem zero_noSNaN (s : Bool) : noSNaN (IEEEFloat.Spec.zero f s) := by
  unfold noSNaN Bits.isSNaN; rw [IEEEFloat.Spec.decode_zero hf]; rfl

private theorem roundBits_noSNaN (q : Rat) : noSNaN (roundBits f rm q).1 := by
  show noSNaN (encode (round f rm q).1)
  by_cases hq : q = 0
  · subst hq; rw [IEEEFloat.round_zero]; exact zero_noSNaN hf false
  · have C := IEEEFloat.Grid.round_cases hf rm hq
    rcases IEEEFloat.Grid.rat_lt_or_le f.maxFiniteRat (IEEEFloat.Grid.rmag f rm (decide (q < 0)) q.abs) with h | h
    · rw [C.1 h]
      unfold overflowValue
      have hmax_v : ∀ s : Bool, (Value.maxFinite f s).Valid := by
        intro s; unfold Value.maxFinite Value.Valid Format.maxBExp
        have hpos : 0 < 2 ^ f.e := Nat.two_pow_pos _
        have hfp : 0 < 2 ^ f.fracBits := Nat.two_pow_pos _
        have he2 : 2 ≤ 2 ^ f.e := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ f.e by have := hf.1; omega)
          simpa using this
        exact ⟨by omega, by omega⟩
      have hmax_noSNaN : ∀ s : Bool, noSNaN (encode (Value.maxFinite f s)) :=
        fun s => isSNaN_encode (hmax_v s) rfl
      cases rm
      · exact inf_noSNaN _
      · exact inf_noSNaN _
      · cases decide (q < 0)
        · exact inf_noSNaN _
        · exact hmax_noSNaN _
      · cases decide (q < 0)
        · exact hmax_noSNaN _
        · exact inf_noSNaN _
      · exact hmax_noSNaN _
      · exact hmax_noSNaN _
    · obtain ⟨be, m, h1, h2, _⟩ := C.2 h
      rw [h1]
      exact isSNaN_encode h2 rfl

private theorem finite_noSNaN (q : Rat) (zs : Bool) :
    noSNaN (IEEEFloat.Spec.finite f rm q zs).1 := by
  unfold IEEEFloat.Spec.finite
  split
  · exact zero_noSNaN hf zs
  · exact roundBits_noSNaN hf rm q

private theorem invalid_noSNaN : noSNaN (NaN.invalid f).1 :=
  isSNaN_of_isQNaN (NaN.default_spec hf).1

private theorem quiet_noSNaN {x : Bits f} (hx : x.isNaN = true) : noSNaN (NaN.quiet x) :=
  Bits.isSNaN_quiet hf hx

local macro "noSNaN_row" : tactic => `(tactic| ((try dsimp only); first
  | with_reducible exact quiet_noSNaN ‹Format.WF _› ‹_›
  | with_reducible exact invalid_noSNaN ‹Format.WF _›
  | with_reducible exact inf_noSNaN _
  | with_reducible exact zero_noSNaN ‹Format.WF _› _
  | with_reducible exact finite_noSNaN ‹Format.WF _› _ _ _
  | with_reducible exact roundBits_noSNaN ‹Format.WF _› _ _))

theorem add_noSNaN (a b : Bits f) : noSNaN (IEEEFloat.Spec.add x86Policy f rm a b).1 := by
  rw [SSE.add_table]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      repeat' split
      all_goals noSNaN_row
    · simp only [Bool.false_eq_true, ite_false, ite_true]; exact quiet_noSNaN hf hb
  · simp only [ite_true]; exact quiet_noSNaN hf ha

theorem sub_noSNaN (a b : Bits f) : noSNaN (IEEEFloat.Spec.sub x86Policy f rm a b).1 := by
  rw [SSE.sub_table]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      repeat' split
      all_goals noSNaN_row
    · simp only [Bool.false_eq_true, ite_false, ite_true]; exact quiet_noSNaN hf hb
  · simp only [ite_true]; exact quiet_noSNaN hf ha

theorem mul_noSNaN (a b : Bits f) : noSNaN (IEEEFloat.Spec.mul x86Policy f rm a b).1 := by
  rw [SSE.mul_table]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      repeat' split
      all_goals noSNaN_row
    · simp only [Bool.false_eq_true, ite_false, ite_true]; exact quiet_noSNaN hf hb
  · simp only [ite_true]; exact quiet_noSNaN hf ha

theorem div_noSNaN (a b : Bits f) : noSNaN (IEEEFloat.Spec.div x86Policy f rm a b).1 := by
  rw [SSE.div_table]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      repeat' split
      all_goals noSNaN_row
    · simp only [Bool.false_eq_true, ite_false, ite_true]; exact quiet_noSNaN hf hb
  · simp only [ite_true]; exact quiet_noSNaN hf ha

theorem sqrt_noSNaN (a : Bits f) : noSNaN (IEEEFloat.Spec.sqrt x86Policy f rm a).1 := by
  rw [SSE.sqrt_table]
  cases ha : a.isNaN
  · simp only [Bool.false_eq_true, ite_false]
    split
    · split
      · with_reducible exact invalid_noSNaN hf
      · with_reducible exact inf_noSNaN _
    · split
      · dsimp only; exact Bits.isSNaN_of_not_isNaN ha
      · split
        · with_reducible exact invalid_noSNaN hf
        · dsimp only [IEEEFloat.Spec.sqrtPos]; with_reducible exact roundBits_noSNaN hf rm _
  · simp only [ite_true]; exact quiet_noSNaN hf ha

theorem fma_noSNaN (x y z : Bits f) : noSNaN (IEEEFloat.Spec.fma x86Policy f rm x y z).1 := by
  rw [SSE.fma_table]; simp only
  split
  · apply Bits.isSNaN_quiet hf
    split
    · assumption
    · split
      · assumption
      · simp_all
  · repeat' split
    all_goals noSNaN_row

end NeverSNaN

theorem convert_noSNaN (src dst : Format) (hdst : dst.WF) (rm : RoundingMode) (a : Bits src) :
    noSNaN (IEEEFloat.Spec.convert x86Policy rm src dst a).1 := by
  rw [SSE.convert_table]
  split
  · exact isSNaN_of_isQNaN (NaN.convert_isQNaN src dst hdst a).1
  · split
    · exact inf_noSNaN _
    · exact finite_noSNaN hdst rm _ _

/-! ## Explicit Counterexamples & Non-Quieting Witnesses -/

/-- `neg` on an `sNaN` keeps it signaling (`0x7F800001 → 0xFF800001`). -/
theorem neg_preserves_sNaN_f32 :
    (IEEEFloat.Spec.neg Format.binary32 0x7F80_0001#32).isSNaN = true := by decide

/-- `abs` on a negative `sNaN` keeps it signaling (`0xFF800001 → 0x7F800001`). -/
theorem abs_preserves_sNaN_f32 :
    (IEEEFloat.Spec.abs Format.binary32 0xFF80_0001#32).isSNaN = true := by decide

/-- `copysign` on an `sNaN` keeps it signaling (`copysign(sNaN, -1.0)` is signaling). -/
theorem copysign_preserves_sNaN_f32 :
    (IEEEFloat.C.copysign (f := Format.binary32) 0x7F80_0001#32 0xBF80_0000#32).isSNaN = true := by
  decide

/-- `copysign x y` with a NaN sign source `y` breaks `NaNRel`. -/
theorem copysign_arg2_counterexample :
    ¬ NaNRel (f := Format.binary64)
      (IEEEFloat.C.copysign (f := Format.binary64) 0x3FF0_0000_0000_0000#64 0x7FF8_0000_0000_0000#64)
      (IEEEFloat.C.copysign (f := Format.binary64) 0x3FF0_0000_0000_0000#64 0xFFF8_0000_0000_0000#64) := by
  rintro (h | ⟨h1, _⟩)
  · revert h; decide
  · revert h1; decide

/-- `signbit` distinguishes related NaNs. -/
theorem signbit_counterexample :
    IEEEFloat.C.signbit (f := Format.binary64) 0x7FF8_0000_0000_0000#64 ≠
      IEEEFloat.C.signbit (f := Format.binary64) 0xFFF8_0000_0000_0000#64 := by
  decide

/-- Arithmetic invalid flag distinguishes related quiet and signaling NaNs. -/
theorem add_flags_counterexample :
    (IEEEFloat.Spec.add x86Policy Format.binary64 .nearestEven
      0x7FF8_0000_0000_0000#64 0#64).2 ≠
    (IEEEFloat.Spec.add x86Policy Format.binary64 .nearestEven
      0x7FF0_0000_0000_0001#64 0#64).2 := by
  decide

/-- `ucomis*` invalid flag distinguishes related quiet and signaling NaNs. -/
theorem ucomi_flags_counterexample :
    (IEEEFloat.Spec.compare x86Policy Format.binary64 false
      0x7FF8_0000_0000_0000#64 0#64).2 ≠
    (IEEEFloat.Spec.compare x86Policy Format.binary64 false
      0x7FF0_0000_0000_0001#64 0#64).2 := by
  decide

end NaNRel

end Spec
end IxFP
