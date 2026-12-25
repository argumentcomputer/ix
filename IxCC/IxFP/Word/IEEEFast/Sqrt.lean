/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.Unpack
import IxFP.Spec.IEEE.Ref.Generic

/-!
# Fast square root, under any policy

Digit-by-digit (two bits at a time) restoring integer square root on
`UInt64`.  The radicand `N = A · 4^z` (`A < 2^54`) of up to 108 bits is fed
two bits at a time from `A`, then zeros; the state is the root `m` of the
prefix consumed so far and the remainder `rem = prefix - m²`, which never
exceeds `2m` and so stays far below `2^64`.  The root is then chosen by
direction from `(m, rem)`: exactness is `rem = 0`, and the nearest root is
`m` iff `rem ≤ m` (equivalently `4N < (2m+1)²`).

The kernel `sqrtFinW` handles a positive finite nonzero operand whose root
has exponent at least `emin` (`sqrtExpOk`); there the root is never tiny,
so the policy's tininess rule, exact-tiny underflow and output flushing do
not matter (`sqrtPosP_of_normal`: `Ref.sqrtPosP P` is `Ref.sqrtPos`
there), and the kernel uses `roundCore` for every policy.  `sqrtFinW_spec`
proves it equal to `Ref.sqrt P` there, for every policy whose NaN rules
select nothing for a non-NaN operand and an operand that input flushing
leaves alone; `sqrtUP_eq` proves the policy-generic operation `sqrtUP`
(the kernel when `sqrtGuard` holds, `Ref.sqrt P` otherwise) equal to
`Ref.sqrt P`.  The x86 `X86Float.Fast.sqrtU` is the kernel with the
denormal flag under the x86 guard.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Process bit pairs `i - 1, …, 0` of `N = A · 4^z`. -/
def sqrtLoop (A : UInt64) (z : Nat) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, m, r => (m, r)
  | i + 1, m, r =>
    let b : UInt64 := if z ≤ i then (A >>> (2 * (i - z)).toUInt64) &&& 3 else 0
    let r' := 4 * r + b
    let t := 4 * m + 1
    if t ≤ r' then sqrtLoop A z i (2 * m + 1) (r' - t) else sqrtLoop A z i (2 * m) r'

/-- The loop invariant: `m` is the integer square root of `M` and `r` the remainder. -/
def SqrtInv (M m r : Nat) : Prop := m * m ≤ M ∧ M < (m + 1) * (m + 1) ∧ M = m * m + r

theorem sqrt_step (M m r b : Nat) (hb : b < 4) (h : SqrtInv M m r) :
    (4 * m + 1 ≤ 4 * r + b → SqrtInv (4 * M + b) (2 * m + 1) (4 * r + b - (4 * m + 1))) ∧
    (¬ 4 * m + 1 ≤ 4 * r + b → SqrtInv (4 * M + b) (2 * m) (4 * r + b)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hc => ⟨?_, ?_, ?_⟩, fun hc => ⟨?_, ?_, ?_⟩⟩
  · subst h3; grind
  · have : M + 1 ≤ (m + 1) * (m + 1) := h2
    grind
  · subst h3; grind
  · subst h3; grind
  · grind
  · subst h3; grind

theorem sqrtInv_bound {M m r : Nat} (h : SqrtInv M m r) (hM : M < 2 ^ 108) :
    m < 2 ^ 54 ∧ r ≤ 2 * m := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · false_or_by_contra; rename_i hc
    have : 2 ^ 54 * 2 ^ 54 ≤ m * m := Nat.mul_le_mul (by lia) (by lia)
    have : (2 : Nat) ^ 54 * 2 ^ 54 = 2 ^ 108 := by rw [← Nat.pow_add]
    lia
  · grind

theorem pow4 (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [Nat.pow_mul]

/-- The bit pair fed at index `i`. -/
theorem pair_eq (A : UInt64) (z i : Nat) (hi : i < z + 32) :
    ((if z ≤ i then (A >>> (2 * (i - z)).toUInt64) &&& 3 else 0 : UInt64)).toNat =
      A.toNat * 4 ^ z / 4 ^ i % 4 := by
  split
  · rename_i h
    have e : A.toNat * 4 ^ z / 4 ^ i = A.toNat / 4 ^ (i - z) := by
      have : 4 ^ i = 4 ^ z * 4 ^ (i - z) := by rw [← Nat.pow_add]; congr 1; lia
      rw [this, Nat.mul_comm, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
    rw [e, UInt64.toNat_and, UInt64.toNat_shiftRight]
    rw [show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, pow4, toNat_toUInt64_of_lt (by lia),
      Nat.mod_eq_of_lt (show 2 * (i - z) < 64 by lia)]
  · rename_i h
    have : 4 ^ z = 4 ^ i * 4 ^ (z - i) := by rw [← Nat.pow_add]; congr 1; lia
    rw [this, ← Nat.mul_assoc, Nat.mul_comm _ (4 ^ i), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have : 4 ^ (z - i) = 4 * 4 ^ (z - i - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    rw [this]; simp [Nat.mul_left_comm]

theorem mul_add_toNat (k a b : UInt64) (h : k.toNat * a.toNat + b.toNat < 2 ^ 64) :
    (k * a + b).toNat = k.toNat * a.toNat + b.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (a := k.toNat * a.toNat) (by lia),
    Nat.mod_eq_of_lt h]

theorem mul_toNat' (k a : UInt64) (h : k.toNat * a.toNat < 2 ^ 64) :
    (k * a).toNat = k.toNat * a.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem div_four_succ (N i : Nat) : N / 4 ^ i = 4 * (N / 4 ^ (i + 1)) + N / 4 ^ i % 4 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ _).symm

theorem sqrtLoop_spec (A : UInt64) (z N : Nat) (hN : N = A.toNat * 4 ^ z) (hNb : N < 2 ^ 108) :
    ∀ i, i ≤ z + 27 → ∀ m r : UInt64, SqrtInv (N / 4 ^ i) m.toNat r.toNat →
      SqrtInv N (sqrtLoop A z i m r).1.toNat (sqrtLoop A z i m r).2.toNat := by
  intro i
  induction i with
  | zero => intro _ m r h; simpa [sqrtLoop] using h
  | succ i ih =>
    intro hi m r h
    have hM : N / 4 ^ (i + 1) < 2 ^ 108 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hNb
    obtain ⟨hm, hr⟩ := sqrtInv_bound h hM
    have hb := pair_eq A z i (by lia)
    rw [← hN] at hb
    have hb4 : N / 4 ^ i % 4 < 4 := Nat.mod_lt _ (by decide)
    have e := div_four_succ N i
    have st := sqrt_step _ _ _ _ hb4 h
    rw [← e] at st
    generalize hbU : (if z ≤ i then (A >>> (2 * (i - z)).toUInt64) &&& 3 else 0 : UInt64) = bU at hb
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hr' : (4 * r + bU).toNat = 4 * r.toNat + N / 4 ^ i % 4 := by
      rw [mul_add_toNat, h4, hb]; rw [h4, hb]; lia
    have ht : (4 * m + 1).toNat = 4 * m.toNat + 1 := by
      rw [mul_add_toNat, h4, h1]; rw [h4, h1]; lia
    simp only [sqrtLoop, hbU]
    split
    · rename_i hc
      rw [UInt64.le_iff_toNat_le, hr', ht] at hc
      apply ih (by lia)
      have e1 : (2 * m + 1).toNat = 2 * m.toNat + 1 := by
        rw [mul_add_toNat, h2, h1]; rw [h2, h1]; lia
      have e2 : (4 * r + bU - (4 * m + 1)).toNat = 4 * r.toNat + N / 4 ^ i % 4 - (4 * m.toNat + 1) := by
        rw [sub_toNat_of_le _ _ (by rw [hr', ht]; exact hc), hr', ht]
      rw [e1, e2]; exact st.1 hc
    · rename_i hc
      rw [UInt64.le_iff_toNat_le, hr', ht] at hc
      apply ih (by lia)
      have e1 : (2 * m).toNat = 2 * m.toNat := by rw [mul_toNat', h2]; rw [h2]; lia
      rw [e1, hr']; exact st.2 hc

theorem sqrt_of_inv {N m r : Nat} (h : SqrtInv N m r) : Nat.sqrt N = m := by
  obtain ⟨h1, h2, _⟩ := h
  have a := le_natSqrt h1
  have b := Nat.sqrt_le N
  false_or_by_contra; rename_i hc
  have : (m + 1) * (m + 1) ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul (by lia) (by lia)
  lia

/-- The root chosen by direction from `m = ⌊√N⌋` and `rem = N - m²`. -/
@[inline] def sqrtPick (rm : RoundingMode) (m rem : UInt64) : UInt64 :=
  if rem == 0 then m else
  match rm with
  | .nearestEven | .nearestAway => if rem ≤ m then m else m + 1
  | .towardZero | .down => m
  | .up => m + 1
  | .odd => if m % 2 = 1 then m else m + 1

theorem sqrtPick_eq (rm : RoundingMode) (sig : Nat) (qexp Q : Int) (N : Nat) (mU rU : UInt64)
    (hs : scale sig 1 (qexp - 2 * Q) = (N, 1)) (hinv : SqrtInv N mU.toNat rU.toNat)
    (hm : mU.toNat < 2 ^ 54) :
    (sqrtPick rm mU rU).toNat = (sqrtChoose rm sig qexp Q).1 ∧
      (sqrtChoose rm sig qexp Q).2 = (rU == 0) := by
  have hsq := sqrt_of_inv hinv
  obtain ⟨_, _, h3⟩ := hinv
  have h1 : (mU + 1).toNat = mU.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by lia)]
  have hz : (rU == 0) = decide (rU.toNat = 0) := by rw [beq_zero]; rfl
  have hex : (mU.toNat * mU.toNat = N) ↔ rU.toNat = 0 := by lia
  have hnear : (4 * N < (2 * mU.toNat + 1) * (2 * mU.toNat + 1)) ↔ rU.toNat ≤ mU.toNat := by
    subst h3; constructor <;> intro h <;> grind
  have hodd : (mU % 2 = 1) ↔ mU.toNat % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
  unfold sqrtChoose sqrtPick
  rw [hs]
  simp only [Nat.div_one, Nat.mul_one, hsq, hz]
  refine ⟨?_, by simp [hex]⟩
  by_cases h0 : rU.toNat = 0
  · simp [h0, hex.2 h0]
  · have : ¬ mU.toNat * mU.toNat = N := fun h => h0 (hex.1 h)
    simp only [h0, this, decide_false, ite_false, Bool.false_eq_true]
    cases rm <;> simp only [hnear, UInt64.le_iff_toNat_le, hodd] <;> (try split) <;> simp_all

theorem sqrtPick_le (rm : RoundingMode) (m rem : UInt64) :
    (sqrtPick rm m rem).toNat ≤ m.toNat + 1 := by
  have h1 : (m + 1).toNat ≤ m.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_refl _)
  unfold sqrtPick
  split
  · lia
  · cases rm <;> simp only <;> (try split) <;> lia

/-! ## No tininess at or above `emin` -/

section
variable {f : Format}

/-- The root of `sig · 2^qexp` at quantum `2^(E - fracBits)`, `E = ⌊log₂/2⌋`,
has at least `p` bits. -/
theorem sqrtChoose_ge_normal (rm : RoundingMode) (sig : Nat) (qexp : Int) (hs : 0 < sig) :
    2 ^ f.fracBits ≤
      (sqrtChoose rm sig qexp (Int.fdiv (log2 sig 1 qexp) 2 - f.fracBits)).1 := by
  have hge := sqrtChoose_fst_ge rm sig qexp (Int.fdiv (log2 sig 1 qexp) 2 - f.fracBits)
  refine Nat.le_trans (le_natSqrt ?_) hge
  rw [log2_c _ _ hs, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hs)
  generalize Nat.log2 sig = L at hL1
  rw [← Nat.pow_add, scale_eq]
  generalize hk : qexp - 2 * (((L : Int) + qexp) / 2 - f.fracBits) = k
  have hk2 : 2 * f.fracBits ≤ (L : Int) + k := by lia
  by_cases h0 : 0 ≤ k
  · have e : (-k).toNat = 0 := by lia
    rw [e, Nat.pow_zero, Nat.mul_one, Nat.div_one]
    have := Nat.mul_le_mul_right (2 ^ k.toNat) hL1
    rw [← Nat.pow_add] at this
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) this
  · have e : k.toNat = 0 := by lia
    rw [e, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
      ← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hL1

/-- **No tininess at or above `emin`**: when `⌊log₂ (sig · 2^qexp) / 2⌋ ≥
emin`, the square root under any policy is `Ref.sqrtPos` (the tininess rule,
exact-tiny underflow and output flushing see nothing tiny). -/
theorem sqrtPosP_of_normal (P : Policy) (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int)
    (hs : 0 < sig) (hE : f.emin ≤ Int.fdiv (log2 sig 1 qexp) 2) :
    sqrtPosP P f rm sig qexp = sqrtPos f rm sig qexp := by
  have hm := sqrtChoose_ge_normal (f := f) rm sig qexp hs
  have hlt : decide ((sqrtChoose rm sig qexp (Int.fdiv (log2 sig 1 qexp) 2 - f.fracBits)).1 <
      2 ^ (f.emin - (Int.fdiv (log2 sig 1 qexp) 2 - f.fracBits)).toNat) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hm
  have hfd : Int.fdiv (log2 sig 1 qexp) 2 = log2 sig 1 qexp / 2 :=
    Int.fdiv_eq_ediv_of_nonneg _ (by decide)
  have hT : ∀ t, sqrtTinyI t f rm sig qexp = false := by
    intro t; cases t
    · simp only [sqrtTinyI, decide_eq_false_iff_not]; lia
    · simp only [sqrtTinyI, hlt, Bool.and_false]
  have hU : (sqrtPos f rm sig qexp).2.underflow = false := by
    simp only [sqrtPos, hlt, Bool.and_false]
  have hW : ∀ t, sqrtPosWithI t f rm sig qexp = sqrtPos f rm sig qexp := by
    intro t; cases t
    · simp only [sqrtPosWithI, hT, Bool.and_false]
      generalize sqrtPos f rm sig qexp = r at hU
      obtain ⟨r1, ⟨_, _, _, _, _, _⟩⟩ := r
      simp only at hU; simp [hU]
    · rfl
  unfold sqrtPosP
  rcases P.flushOutput f with _ | fl
  · simp only [hW, hT, Bool.and_false, Bool.cond_false]
  · simp only [hW, hT, Bool.false_eq_true, ite_false]

/-- The policy's denormal flag of one finite operand, from the fields. -/
theorem denormalFlag_finite1 (P : Policy) {a : Bits f} {s : Bool}
    (hda : decode a = .finite s a.bexp a.frac) :
    P.denormalFlag f [a] = { denormal := P.denormalOperand && (a.bexp == 0 && a.frac != 0) } := by
  unfold Policy.denormalFlag
  cases P.denormalOperand
  · rfl
  · simp [Spec.denormalFlag, isSubnormal_of_finite hda]

end

/-! ## The kernel -/

/-- The square root of the finite nonzero encoding `ua` has exponent at
least `emin` (so it is never tiny): `⌊(⌊log₂ sig⌋ + qexp) / 2⌋ ≥ emin`. -/
@[inline] def sqrtExpOk (C : Consts) (ua : UInt64) : Bool :=
  let be := bexpU C ua
  decide (C.emin ≤ (((log2U (sigU C be (fracU C ua))).toNat : Int) + qexpU C be) / 2)

/-- The fast-path guard of `sqrtUP`: a finite nonzero operand that input
flushing leaves alone (`fastGuard1`), positive, with a root at or above
`emin` (`sqrtExpOk`). -/
@[inline] def sqrtGuard (P : Policy) (f : Format) (C : Consts) (ua : UInt64) : Bool :=
  fastGuard1 P f C ua && !signU C ua && sqrtExpOk C ua

/-- Fast square root of the encoding `ua` (in `UInt64`), for a positive
finite nonzero operand whose root has exponent at least `emin`
(`sqrtExpOk`): the digit loop, then `roundCore`.  `dn`: raise the denormal
flag for a subnormal operand. -/
@[inline] def sqrtFinW (C : Consts) (dn : Bool) (rm : RoundingMode) (ua : UInt64) :
    UInt64 × Flags :=
  let be := bexpU C ua
  let sig := sigU C be (fracU C ua)
  let qx := qexpU C be
  let E : Int := (((log2U sig).toNat : Int) + qx) / 2
  let Q := E - C.fb
  let s := (qx - 2 * Q).toNat
  let z := s / 2
  let res := sqrtLoop (sig <<< (s % 2).toUInt64) z (z + 27) 0 0
  let r := sqrtPick rm res.1 res.2
  ((roundCore C rm false r Q).1,
    ({ precision := !(res.2 == 0) } : Flags) ||| { denormal := dn && be == 0 })

/-- Square root under the policy `P` on encodings in `UInt64`: the kernel
when `sqrtGuard` holds, the reference `Ref.sqrt P` otherwise. -/
@[inline] def sqrtUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (ua : UInt64) :
    UInt64 × Flags :=
  if sqrtGuard P f C ua then sqrtFinW C P.denormalOperand rm ua
  else
    let r := Ref.sqrt P f rm (BitVec.ofNat _ ua.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

section
variable {f : Format}

/-- **The square-root kernel is the reference**, for every policy whose
NaN rules select nothing for a non-NaN operand, on a positive finite
nonzero operand with a root at or above `emin` that input flushing leaves
alone. -/
theorem sqrtFinW_spec (P : Policy) (hN : ∀ a : Bits f, a.isNaN = false → P.nan.nan1 a = none)
    (hf : Good f) (rm : RoundingMode) (a : Bits f)
    (h1 : finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) = true)
    (h2 : signU (Consts.of f) a.toNat.toUInt64 = false)
    (hE : sqrtExpOk (Consts.of f) a.toNat.toUInt64 = true)
    (hk : unflushedU P f (bexpU (Consts.of f) a.toNat.toUInt64) = true) :
    (BitVec.ofNat f.width (sqrtFinW (Consts.of f) P.denormalOperand rm a.toNat.toUInt64).1.toNat,
      (sqrtFinW (Consts.of f) P.denormalOperand rm a.toNat.toUInt64).2) = Ref.sqrt P f rm a := by
  unfold sqrtFinW
  unfold sqrtExpOk at hE
  simp only [decide_eq_true_eq] at hE
  simp only
  obtain ⟨hdec, hbe, hnz⟩ := finNZ_spec hf a h1
  have hsg : a.sign = false := by rw [← signU_eq hf]; exact h2
  rw [hsg] at hdec
  have hsigN := sigU_toNat hf a false
  have hqx := qexpU_eq hf a false
  have hsl := sigU_lt hf a
  have hsub := subn_eq hf a hnz
  generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
    (fracU (Consts.of f) a.toNat.toUInt64) = sig at hsigN hsl hE ⊢
  generalize qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) = qx at hqx hE ⊢
  have hzr := isZero_of_finite hdec
  rw [hdec] at hzr
  have hpos : 0 < sig.toNat := by
    rw [hsigN]; simp only [Value.sig]; have := Nat.two_pow_pos f.fracBits; split <;> lia
  unfold Ref.sqrt
  rw [unpack1_keep P _ a (keep_of_unflushed P hf a hk), hN a (isNaN_of_finite hdec)]
  have hz' : (a.bexp == 0 && a.frac == 0) = false := by
    rcases hnz with h | h <;> simp [h]
  simp only [hdec, hzr, hz', Value.sign, Bool.false_eq_true, ite_false, ← hsigN, ← hqx]
  rw [sqrtPosP_of_normal P f rm _ _ hpos (by
    rw [log2_c _ _ hpos, Int.fdiv_eq_ediv_of_nonneg _ (by decide), ← toNat_log2U]
    simpa only [Consts.of_emin] using hE)]
  unfold Ref.sqrtPos
  rw [log2_c _ _ hpos, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  rw [toNat_log2U] at hE ⊢
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 sig.toNat = L := ⟨_, rfl⟩
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hpos)
  have hL2 := @Nat.lt_log2_self sig.toNat
  simp only [hL] at hE hL1 hL2 ⊢
  simp only [Consts.of_fb, Consts.of_emin] at hE ⊢
  generalize hEd : ((L : Int) + qx) / 2 = E at hE ⊢
  have hQ : f.quantumExp E = E - f.fracBits := by
    unfold Format.quantumExp; rw [Int.max_eq_left hE]
  simp only [hQ]
  have hLp : L < f.p := by rw [← hL]; exact (Nat.log2_lt (Nat.ne_of_gt hpos)).2 hsl
  have hfb := hf.fb_le
  have hp := hf.p_eq
  have hE2 : 2 * E ≤ (L : Int) + qx ∧ (L : Int) + qx ≤ 2 * E + 1 := by lia
  generalize hsd : (qx - 2 * (E - (f.fracBits : Int))).toNat = s
  have hs1 : (s : Int) = qx - 2 * (E - f.fracBits) := by lia
  have hslo : 2 * f.fracBits ≤ L + s := by lia
  have hshi : L + s ≤ 2 * f.fracBits + 1 := by lia
  have hscale : scale sig.toNat 1 (qx - 2 * (E - f.fracBits)) = (sig.toNat * 2 ^ s, 1) := by
    rw [scale_eq]
    have : (-(qx - 2 * (E - (f.fracBits : Int)))).toNat = 0 := by lia
    rw [hsd, this]
  have hA : (sig <<< (s % 2).toUInt64).toNat = sig.toNat * 2 ^ (s % 2) := by
    apply shl_toNat sig _ (by lia)
    have : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
    have : 2 ^ (s % 2) ≤ 2 := by
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
    have := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl ‹2 ^ f.p ≤ 2 ^ 53›)) this
    lia
  have hA54 : (sig <<< (s % 2).toUInt64).toNat < 2 ^ 54 := by
    rw [hA]
    have : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
    have : 2 ^ (s % 2) ≤ 2 := by
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
    have := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_lt_of_le hsl ‹2 ^ f.p ≤ 2 ^ 53›) this
      (by decide)
    lia
  have hNA : sig.toNat * 2 ^ s = (sig <<< (s % 2).toUInt64).toNat * 4 ^ (s / 2) := by
    rw [hA, pow4, Nat.mul_assoc, ← Nat.pow_add]; congr 2; lia
  have hNlt : sig.toNat * 2 ^ s < 2 ^ 108 := by
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos s)
    rw [← Nat.pow_add] at this
    have : 2 ^ (L + 1 + s) ≤ 2 ^ 108 := Nat.pow_le_pow_right (by decide) (by lia)
    lia
  have hNge : 2 ^ (2 * f.fracBits) ≤ sig.toNat * 2 ^ s := by
    have := Nat.mul_le_mul_right (2 ^ s) hL1
    rw [← Nat.pow_add] at this
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hslo) this
  have hinit : SqrtInv (sig.toNat * 2 ^ s / 4 ^ (s / 2 + 27)) (0 : UInt64).toNat (0 : UInt64).toNat := by
    have : sig.toNat * 2 ^ s / 4 ^ (s / 2 + 27) = 0 := by
      apply Nat.div_eq_of_lt
      rw [hNA, Nat.pow_add, Nat.mul_comm (4 ^ (s / 2))]
      exact Nat.mul_lt_mul_of_pos_right (by rw [pow4]; exact hA54) (Nat.pow_pos (by decide))
    rw [this]; simp [SqrtInv]
  have hinv := sqrtLoop_spec _ _ _ hNA hNlt (s / 2 + 27) (Nat.le_refl _) 0 0 hinit
  generalize sqrtLoop (sig <<< (s % 2).toUInt64) (s / 2) (s / 2 + 27) 0 0 = res at hinv ⊢
  have hmb := sqrtInv_bound hinv hNlt
  obtain ⟨hpk, hex⟩ := sqrtPick_eq rm sig.toNat qx (E - f.fracBits) _ res.1 res.2 hscale hinv hmb.1
  have hge := sqrtChoose_fst_ge rm sig.toNat qx (E - f.fracBits)
  rw [hscale, Nat.div_one, sqrt_of_inv hinv] at hge
  have hm2 : 2 ^ f.fracBits ≤ res.1.toNat := by
    false_or_by_contra; rename_i hc
    have h1 := hinv.2.1
    have : (res.1.toNat + 1) * (res.1.toNat + 1) ≤ 2 ^ f.fracBits * 2 ^ f.fracBits :=
      Nat.mul_le_mul (by lia) (by lia)
    rw [← Nat.pow_add, show f.fracBits + f.fracBits = 2 * f.fracBits by lia] at this
    lia
  have hle := sqrtPick_le rm res.1 res.2
  have hcore := roundCore_eq f hf rm false (sqrtPick rm res.1 res.2) (E - f.fracBits)
    (by rw [hpk]; have := Nat.two_pow_pos f.fracBits; lia) (by have := sqrtPick_le rm res.1 res.2; have := hmb.1; lia)
  rw [hpk] at hcore
  rw [hpk] at hle
  generalize sqrtChoose rm sig.toNat qx (E - f.fracBits) = R at hcore hex hge hle ⊢
  have htiny : decide (R.1 < 2 ^ (f.emin - (E - f.fracBits)).toNat) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    have : (f.emin - (E - f.fracBits)).toNat ≤ f.fracBits := by lia
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (Nat.le_trans hm2 hge)
  have hc1 := congrArg Prod.fst hcore
  simp only at hc1
  refine Prod.ext hc1 ?_
  simp only [htiny, Bool.and_false, hex, denormalFlag_finite1 P hdec, hsub]

/-- **Square root under any policy with lawful NaN rules**: `sqrtUP` is
`Ref.sqrt P`. -/
theorem sqrtUP_eq (P : Policy) (hN : P.nan.Lawful) (hf : Good f) (rm : RoundingMode) (a : Bits f) :
    (BitVec.ofNat f.width (sqrtUP P f (Consts.of f) rm a.toNat.toUInt64).1.toNat,
      (sqrtUP P f (Consts.of f) rm a.toNat.toUInt64).2) = Ref.sqrt P f rm a := by
  unfold sqrtUP
  by_cases hg : sqrtGuard P f (Consts.of f) a.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    simp only [sqrtGuard, fastGuard1, Bool.and_eq_true, Bool.not_eq_true'] at hg
    exact sqrtFinW_spec P (fun a h => hN.nan1_none a h) hf rm a hg.1.1.1 hg.1.2 hg.2 hg.1.1.2
  · rw [ite_eq_right hg]
    rw [toU_toNat hf, ofNat_toNat_bits, toNat_toUInt64_of_lt (toNat_lt64 hf _), ofNat_toNat_bits]

/-- **No square root is tiny** in a format whose fraction is at most `-emin`
bits wide (binary16, binary32, binary64): every finite nonzero operand
passes `sqrtExpOk` (stated for every encoding).  The smallest one,
`2^(emin - fracBits)`, has the root `2^((emin - fracBits) / 2) ≥ 2^emin`. -/
theorem sqrtExpOk_of (hf : Good f) (hr : (f.fracBits : Int) ≤ -f.emin) (a : Bits f) :
    sqrtExpOk (Consts.of f) a.toNat.toUInt64 = true := by
  unfold sqrtExpOk
  simp only [Consts.of_emin]
  rw [toNat_log2U, sigU_toNat hf a false, qexpU_eq hf a false]
  simp only [Value.sig, Value.qexp]
  have he : f.emin = 1 - (f.bias : Int) := rfl
  suffices h : f.emin - f.fracBits ≤
      ((Nat.log2 (if a.bexp = 0 then a.frac else 2 ^ f.fracBits + a.frac) : Nat) : Int) +
        (((max a.bexp 1 : Nat) : Int) - f.bias - f.fracBits) by lia
  by_cases hb : a.bexp = 0
  · rw [ite_eq_left hb, hb]
    have : max 0 1 = 1 := rfl
    rw [this]; lia
  · rw [ite_eq_right hb]
    have hl : f.fracBits ≤ Nat.log2 (2 ^ f.fracBits + a.frac) :=
      (Nat.le_log2 (by have := Nat.two_pow_pos f.fracBits; lia)).2 (by lia)
    lia

end

end Fast
end IEEEFloat
