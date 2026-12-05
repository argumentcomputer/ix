import IxMP.Nat.DivSmall
import IxMP.Nat.Proof.DivLimb
import IxMP.Nat.Proof.Small
import IxMP.Mpn.Proof.Div
import IxMP.Mpn.Proof.Shift

/-!
# The straight-line divisions by a limb (`IxMP.Nat.Proof.DivSmall`)

`divW_modW : DivModOk x.toNat d.toNat (divW x d).toNat (modW x d).toNat` for every limb `d ≠ 0`:
one limb by the word division, two limbs by `div21_step` (the reciprocal step of
`IxMP.Mpn.div_limb` on the normalized divisor, undone by `div_scaled`), other sizes by
`divLimb_modLimb`.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem toNat_push1 (w : UInt64) :
    (ofLimbs ((Array.emptyWithCapacity 1).push w)).toNat = w.toNat := by
  rw [toNat_ofLimbs, toList_push_empty, natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero, Nat.add_zero]

/-- A natural of one limb is that limb. -/
theorem toNat_limb0 (x : Natural) (h : x.limbs.size = 1) :
    x.toNat = (x.limbs[0]'(by omega)).toNat := by
  unfold toNat
  have e : natOfWindow x.limbs 0 x.limbs.size = natOfWindow x.limbs 0 1 :=
    congrArg (natOfWindow x.limbs 0) h
  rw [natOfLimbs_toList, e, natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero,
    limbAt_of_lt (show 0 < x.limbs.size by omega)]

/-- The normalization of a non-zero limb: `d <<< clz d` is `d * 2^clz d`, at least `2^63`. -/
theorem clz_norm (d : UInt64) (hd : 0 < d.toNat) :
    (IxMP.Word.clz d).toNat < 64 ∧
    (d <<< IxMP.Word.clz d).toNat = d.toNat * 2 ^ (IxMP.Word.clz d).toNat ∧
    2 ^ 63 ≤ d.toNat * 2 ^ (IxMP.Word.clz d).toNat := by
  have hD : d.toNat ≠ 0 := by omega
  have hs : (IxMP.Word.clz d).toNat = 63 - Nat.log2 d.toNat := by
    rw [IxMP.Word.clz_toNat, ite_eq_right hD]
  have hL : Nat.log2 d.toNat < 64 := (Nat.log2_lt hD).mpr (UInt64.toNat_lt d)
  have h1 := Nat.log2_self_le hD
  have h2 := Nat.lt_log2_self (n := d.toNat)
  generalize Nat.log2 d.toNat = L at hs hL h1 h2
  have hs64 : (IxMP.Word.clz d).toNat < 64 := by omega
  have hlo : 2 ^ 63 ≤ d.toNat * 2 ^ (63 - L) := by
    have := Nat.mul_le_mul_right (2 ^ (63 - L)) h1
    rwa [← Nat.pow_add, show L + (63 - L) = 63 by omega] at this
  have hhi : d.toNat * 2 ^ (63 - L) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide) : 0 < 2 ^ (63 - L))
    rwa [← Nat.pow_add, show L + 1 + (63 - L) = 64 by omega] at this
  refine ⟨hs64, ?_, by rw [hs]; exact hlo⟩
  rw [IxMP.Word.toNat_shl _ _ hs64, hs, Nat.mod_eq_of_lt hhi]

/-- The arithmetic of `div21_step` with the products as atoms. -/
theorem div21_arith (QDP R r1P Y XPm XP B : Nat)
    (e : QDP + R = (r1P + Y) * B + XPm) (h : XPm + B * Y = XP) :
    QDP + R = r1P * B + XP := by
  rw [Nat.add_mul, Nat.mul_comm Y B] at e
  omega

/-- The arithmetic of the two-limb quotient with the products as atoms. -/
theorem div2_arith (QD R R1 X0 Q1D X1 B : Nat) (e1 : QD + R = R1 * B + X0) (hdm : Q1D + R1 = X1) :
    QD + B * Q1D + R = X0 + B * X1 := by
  subst hdm
  rw [Nat.mul_add, Nat.mul_comm R1 B] at *
  omega

/-- **Two limbs by one, the low step**: `r1 2^64 + x0` (with `r1 < d`) divided by `d` through the
normalized divisor `d <<< s` and its reciprocal. -/
theorem div21_step (d r1 x0 s : UInt64) (hs : s = IxMP.Word.clz d) (hd : 0 < d.toNat)
    (hr : r1.toNat < d.toNat) :
    (Mpn.divQ (d <<< s) (Mpn.recip (d <<< s)) ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s)))
        (x0 <<< s)).toNat * d.toNat +
      (Mpn.divR (d <<< s) (Mpn.recip (d <<< s)) ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s)))
        (x0 <<< s) >>> s).toNat = r1.toNat * 2 ^ 64 + x0.toNat ∧
    (Mpn.divR (d <<< s) (Mpn.recip (d <<< s)) ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s)))
        (x0 <<< s) >>> s).toNat < d.toNat := by
  obtain ⟨hs64, hdn, hnorm⟩ := clz_norm d hd
  rw [← hs] at hs64 hdn hnorm
  have hdl := UInt64.toNat_lt (d <<< s)
  have hP : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
  obtain ⟨hlx, hlb⟩ := Mpn.lshift_limb x0.toNat 0 s.toNat (UInt64.toNat_lt x0) hs64 hP
  rw [Nat.add_zero, Nat.add_zero] at hlx
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hlx
  have hr1P : r1.toNat * 2 ^ s.toNat + 2 ^ s.toNat ≤ d.toNat * 2 ^ s.toNat := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hr
  have hhi : ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s))).toNat =
      r1.toNat * 2 ^ s.toNat + x0.toNat / 2 ^ (64 - s.toNat) := by
    rw [UInt64.toNat_add, IxMP.Word.toNat_shl _ _ hs64, Mpn.toNat_shlOut _ _ hs64,
      Nat.mod_eq_of_lt (show r1.toNat * 2 ^ s.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo : (x0 <<< s).toNat = x0.toNat * 2 ^ s.toNat % 2 ^ 64 := IxMP.Word.toNat_shl _ _ hs64
  obtain ⟨hv1, hv2⟩ := Mpn.recip_spec (d <<< s) (by rw [hdn]; exact hnorm)
  obtain ⟨e, eR⟩ := Mpn.div_limb (d <<< s) (Mpn.recip (d <<< s))
    ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s))) (x0 <<< s) (by rw [hdn]; exact hnorm) hv1 hv2
    (by rw [hhi, hdn]; omega)
  rw [hhi, hlo, hdn] at e
  rw [hdn] at eR
  rw [IxMP.Word.toNat_shr _ _ hs64]
  generalize (Mpn.divQ (d <<< s) (Mpn.recip (d <<< s)) ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s)))
    (x0 <<< s)).toNat = Q at e ⊢
  generalize (Mpn.divR (d <<< s) (Mpn.recip (d <<< s)) ((r1 <<< s) + ((x0 >>> 1) >>> (63 - s)))
    (x0 <<< s)).toNat = R at e eR ⊢
  have e2 : Q * (d.toNat * 2 ^ s.toNat) + R = (r1.toNat * 2 ^ 64 + x0.toNat) * 2 ^ s.toNat := by
    rw [Nat.add_mul, Nat.mul_right_comm r1.toNat (2 ^ 64) (2 ^ s.toNat)]
    exact div21_arith _ _ _ _ _ _ _ e hlx
  exact div_scaled _ _ _ _ _ hP e2 eR

/-- **The straight-line divisions by a limb are Lean's division with remainder.** -/
theorem divW_modW (x : Natural) (d : UInt64) (hd : 0 < d.toNat) :
    DivModOk x.toNat d.toNat (divW x d).toNat (modW x d).toNat := by
  unfold divW modW
  by_cases h1 : x.limbs.size = 1
  · rw [dite_eq_left h1, dite_eq_left h1]
    dsimp only
    rw [toNat_push1, toNat_push1, toNat_limb0 x h1, UInt64.toNat_div, UInt64.toNat_mod]
    right
    exact ⟨hd, Nat.div_add_mod' _ _, Nat.mod_lt _ hd⟩
  rw [dite_eq_right h1, dite_eq_right h1]
  by_cases h2 : x.limbs.size = 2
  · rw [dite_eq_left h2, dite_eq_left h2]
    dsimp only
    have hx : x.toNat = (x.limbs[0]'(by omega)).toNat + 2 ^ 64 * (x.limbs[1]'(by omega)).toNat := by
      unfold toNat
      rw [natOfLimbs_size2 x.limbs h2, limbAt_of_lt (show 0 < x.limbs.size by omega),
        limbAt_of_lt (show 1 < x.limbs.size by omega)]
    rw [hx]
    generalize x.limbs[0]'(by omega) = x0
    generalize x.limbs[1]'(by omega) = x1
    rw [toNat_ofLimbs, toList_push2, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_nil, toNat_push1,
      UInt64.toNat_div]
    have hr1 : (x1 % d).toNat < d.toNat := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt _ hd
    obtain ⟨e1, e2⟩ := div21_step d (x1 % d) x0 _ rfl hd hr1
    right
    refine ⟨hd, ?_, e2⟩
    rw [UInt64.toNat_mod] at e1
    have hdm := Nat.div_add_mod' x1.toNat d.toNat
    generalize (Mpn.divR (d <<< IxMP.Word.clz d) (Mpn.recip (d <<< IxMP.Word.clz d))
      ((x1 % d <<< IxMP.Word.clz d) + ((x0 >>> 1) >>> (63 - IxMP.Word.clz d)))
      (x0 <<< IxMP.Word.clz d) >>> IxMP.Word.clz d).toNat = R at e1 ⊢
    generalize (Mpn.divQ (d <<< IxMP.Word.clz d) (Mpn.recip (d <<< IxMP.Word.clz d))
      ((x1 % d <<< IxMP.Word.clz d) + ((x0 >>> 1) >>> (63 - IxMP.Word.clz d)))
      (x0 <<< IxMP.Word.clz d)).toNat = Q at e1 ⊢
    generalize x1.toNat / d.toNat = Q1 at hdm ⊢
    generalize x1.toNat % d.toNat = R1 at hdm e1
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    exact div2_arith _ _ _ _ _ _ _ e1 hdm
  · rw [dite_eq_right h2, dite_eq_right h2]
    exact divLimb_modLimb x d

theorem toNat_divW (x : Natural) (d : UInt64) (hd : 0 < d.toNat) :
    (divW x d).toNat = x.toNat / d.toNat :=
  (divModOk_iff.mp (divW_modW x d hd)).1

theorem toNat_modW (x : Natural) (d : UInt64) (hd : 0 < d.toNat) :
    (modW x d).toNat = x.toNat % d.toNat :=
  (divModOk_iff.mp (divW_modW x d hd)).2

end IxMP.Natural
