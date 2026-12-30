import IxMP.Mpn.Hgcd
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.MulFast
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.Lehmer
import IxMP.Nat.Proof.Gcd

/-!
# Soundness of checked half-GCD (`IxMP.Mpn.Proof.Hgcd`)

Proves `gcd_of_hgcdApply` and `toNat_gcdFast` unconditionally: `hgcd` is treated as an untrusted
oracle whose matrix is checked for `det = ±1` and non-negative application before use.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec
open IxMP.Natural

private theorem hgcdMatOk_spec (m : HgcdMat) (h : hgcdMatOk m = true) :
    if m.even then m.m00.toNat * m.m11.toNat = m.m01.toNat * m.m10.toNat + 1
    else m.m01.toNat * m.m10.toNat = m.m00.toNat * m.m11.toNat + 1 := by
  unfold hgcdMatOk at h
  dsimp only at h
  by_cases he : m.even = true
  · rw [ite_eq_left he] at h ⊢
    rw [beq_eq] at h
    have e := of_decide_eq_true h
    rw [toNat_mulFast, toNat_add, toNat_mulFast, toNat_ofNat] at e
    exact e
  · rw [ite_eq_right he] at h ⊢
    rw [beq_eq] at h
    have e := of_decide_eq_true h
    rw [toNat_mulFast, toNat_add, toNat_mulFast, toNat_ofNat] at e
    exact e

/-- **`hgcdApply` preserves `Nat.gcd`** unconditionally whenever `ok = true`. -/
theorem gcd_of_hgcdApply (m : HgcdMat) (x y : Natural) (h : (hgcdApply m x y).ok = true) :
    Nat.gcd (hgcdApply m x y).a.toNat (hgcdApply m x y).b.toNat = Nat.gcd x.toNat y.toNat := by
  unfold hgcdApply at h ⊢
  by_cases hid : (m.m01.limbs.size = 0 && m.m10.limbs.size = 0) = true
  · rw [ite_eq_left hid]
  · rw [ite_eq_right hid] at h ⊢
    by_cases hok : hgcdMatOk m = true
    · rw [show (!hgcdMatOk m) = false by rw [hok]; rfl, ite_eq_right (by decide : ¬ false = true)]
        at h ⊢
      dsimp only at h ⊢
      have hdet := hgcdMatOk_spec m hok
      by_cases he : m.even = true
      · rw [ite_eq_left he] at h hdet ⊢
        by_cases hbd : (Natural.ble (mulFast m.m01 y) (mulFast m.m11 x) &&
            Natural.ble (mulFast m.m10 x) (mulFast m.m00 y)) = true
        · rw [ite_eq_left hbd]
          rw [Bool.and_eq_true] at hbd
          have hb1 := hbd.1
          have hb2 := hbd.2
          rw [ble_eq] at hb1 hb2
          have h1 := of_decide_eq_true hb1
          have h2 := of_decide_eq_true hb2
          rw [toNat_mulFast, toNat_mulFast] at h1 h2
          rw [toNat_sub, toNat_sub, toNat_mulFast, toNat_mulFast, toNat_mulFast, toNat_mulFast]
          have hdet' : m.m11.toNat * m.m00.toNat = m.m01.toNat * m.m10.toNat + 1 := by
            rw [Nat.mul_comm m.m11.toNat m.m00.toNat]; exact hdet
          rw [Nat.mul_comm m.m11.toNat x.toNat, Nat.mul_comm m.m01.toNat y.toNat,
            Nat.mul_comm m.m00.toNat y.toNat, Nat.mul_comm m.m10.toNat x.toNat]
          rw [Nat.mul_comm m.m01.toNat y.toNat, Nat.mul_comm m.m11.toNat x.toNat] at h1
          rw [Nat.mul_comm m.m10.toNat x.toNat, Nat.mul_comm m.m00.toNat y.toNat] at h2
          exact gcd_unimodular x.toNat y.toNat m.m11.toNat m.m01.toNat m.m10.toNat m.m00.toNat
            hdet' h1 h2
        · rw [ite_eq_right hbd] at h
          exact Bool.noConfusion h
      · rw [ite_eq_right he] at h hdet ⊢
        by_cases hbd : (Natural.ble (mulFast m.m11 x) (mulFast m.m01 y) &&
            Natural.ble (mulFast m.m00 y) (mulFast m.m10 x)) = true
        · rw [ite_eq_left hbd]
          rw [Bool.and_eq_true] at hbd
          have hb1 := hbd.1
          have hb2 := hbd.2
          rw [ble_eq] at hb1 hb2
          have h1 := of_decide_eq_true hb1
          have h2 := of_decide_eq_true hb2
          rw [toNat_mulFast, toNat_mulFast] at h1 h2
          rw [toNat_sub, toNat_sub, toNat_mulFast, toNat_mulFast, toNat_mulFast, toNat_mulFast]
          have hdet' : m.m01.toNat * m.m10.toNat = m.m11.toNat * m.m00.toNat + 1 := by
            rw [Nat.mul_comm m.m11.toNat m.m00.toNat]; exact hdet
          rw [Nat.mul_comm m.m01.toNat y.toNat, Nat.mul_comm m.m11.toNat x.toNat,
            Nat.mul_comm m.m10.toNat x.toNat, Nat.mul_comm m.m00.toNat y.toNat]
          rw [Nat.mul_comm m.m11.toNat x.toNat, Nat.mul_comm m.m01.toNat y.toNat] at h1
          rw [Nat.mul_comm m.m00.toNat y.toNat, Nat.mul_comm m.m10.toNat x.toNat] at h2
          have hg := gcd_unimodular y.toNat x.toNat m.m01.toNat m.m11.toNat m.m00.toNat m.m10.toNat
            hdet' h1 h2
          rwa [Nat.gcd_comm y.toNat x.toNat] at hg
        · rw [ite_eq_right hbd] at h
          exact Bool.noConfusion h
    · rw [show (!hgcdMatOk m) = true by
          cases hb : hgcdMatOk m with
          | false => rfl
          | true => exact absurd hb hok,
        ite_eq_left rfl] at h
      exact Bool.noConfusion h

private theorem log2_mod_lt' {a b : Nat} (hle : b ≤ a) (hb : 2 ≤ b) :
    Nat.log2 (a % b) < Nat.log2 a := by
  have hlt_b : a % b < b := Nat.mod_lt a (by omega)
  have hmul : 2 * (a % b) ≤ a := by
    have hq := Nat.div_add_mod a b
    have hq1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hbm : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hq1
    omega
  by_cases hr : a % b = 0
  · rw [hr, Nat.log2_zero]
    have h2le : 2 ^ 1 ≤ a := by omega
    have := (Nat.le_log2 (by omega)).mpr h2le
    omega
  · have hl := Nat.log2_self_le hr
    have hlt : 2 ^ (Nat.log2 (a % b) + 1) ≤ a := by
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have := (Nat.le_log2 (by omega)).mpr hlt
    omega

private theorem log2_le_size (x : Natural) : Nat.log2 x.toNat ≤ x.limbs.size * 64 := by
  by_cases h0 : x.toNat = 0
  · rw [h0, Nat.log2_zero]; exact Nat.zero_le _
  · have hlt : x.toNat < 2 ^ (x.limbs.size * 64) := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact toNat_lt x
    exact Nat.le_of_lt ((Nat.log2_lt h0).mpr hlt)

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · rw [ha, Nat.log2_zero]; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem toNat_limb0_eq (y : Natural) (h : y.limbs.size = 1) :
    y.toNat = (y.limbs[0]'(by omega)).toNat := by
  have ht : y.limbs.toList = [y.limbs[0]'(by omega)] := by
    apply List.ext_getElem
    · rw [Array.length_toList]; exact h
    · intro i hi1 hi2
      have hi0 : i = 0 := by
        simp only [List.length_singleton] at hi2
        omega
      subst hi0
      rw [Array.getElem_toList]
      rfl
  unfold Natural.toNat
  rw [ht, natOfLimbs, natOfLimbs, Nat.mul_zero, Nat.add_zero]

/-- **`gcdFastFuel` computes `Nat.gcd`** when `y ≤ x` and `log2 x + log2 y < fuel`. -/
theorem toNat_gcdFastFuel : ∀ (fuel : Nat) (x y : Natural),
    y.toNat ≤ x.toNat → Nat.log2 x.toNat + Nat.log2 y.toNat < fuel →
    (gcdFastFuel x y fuel).toNat = Nat.gcd x.toNat y.toNat
  | 0, x, y, _, hf => by omega
  | fuel + 1, x, y, hle, hf => by
    have heu : 2 ≤ y.limbs.size →
        (gcdFastFuel y (Natural.mod x y) fuel).toNat = Nat.gcd x.toNat y.toNat := by
      intro h2
      have h0 : ¬ y.limbs.size = 0 := by omega
      have hyge : 2 ≤ y.toNat := by
        have hg := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
        have hp : (2 ^ 64) ^ 1 ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        unfold Natural.toNat
        omega
      have hmlt := mod_lt_of_size x y h0
      have hlog : Nat.log2 (Natural.mod x y).toNat < Nat.log2 x.toNat := by
        rw [toNat_mod]; exact log2_mod_lt' hle hyge
      rw [toNat_gcdFastFuel fuel y (Natural.mod x y) (Nat.le_of_lt hmlt) (by omega), toNat_mod,
        Nat.gcd_comm x.toNat y.toNat, Nat.gcd_rec y.toNat x.toNat,
        Nat.gcd_comm (x.toNat % y.toNat) y.toNat]
    rw [gcdFastFuel]
    by_cases h0 : y.limbs.size = 0
    · rw [ite_eq_left h0, toNat_eq_zero_of_size y h0, Nat.gcd_zero_right]
    rw [ite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1]
      have hpos := toNat_pos_of_size y h0
      rw [toNat_limb0_eq y h1] at hpos ⊢
      exact toNat_gcdLimb x _ hpos
    rw [dite_eq_right h1]
    have hy2 : 2 ≤ y.limbs.size := by omega
    by_cases hthr : y.limbs.size < hgcdThreshold
    · rw [ite_eq_left hthr]
      exact toNat_gcd x y
    rw [ite_eq_right hthr]
    by_cases hs : x.limbs.size ≤ y.limbs.size + 1
    · rw [ite_eq_left hs]
      dsimp only
      by_cases hok : (hgcdApply (hgcd (x.limbs.size + 2) x y) x y).ok = true
      · rw [ite_eq_left hok]
        have key := gcd_of_hgcdApply (hgcd (x.limbs.size + 2) x y) x y hok
        let st := hgcdApply (hgcd (x.limbs.size + 2) x y) x y
        by_cases hab : Natural.blt st.a st.b = true
        · rw [ite_eq_left hab]
          have hlt := lt_of_blt hab
          by_cases ha0 : st.a.limbs.size = 0
          · rw [ite_eq_left ha0]
            rw [toNat_eq_zero_of_size st.a ha0, Nat.gcd_zero_left] at key
            exact key
          · rw [ite_eq_right ha0]
            by_cases hlg : log2Nat st.b + log2Nat st.a < log2Nat x + log2Nat y
            · rw [ite_eq_left hlg]
              rw [log2Nat_eq, log2Nat_eq, log2Nat_eq, log2Nat_eq] at hlg
              rw [toNat_gcdFastFuel fuel st.b st.a (Nat.le_of_lt hlt) (by omega),
                Nat.gcd_comm, key]
            · rw [ite_eq_right hlg]
              exact heu hy2
        · rw [ite_eq_right hab]
          rw [blt_eq] at hab
          have hge := Nat.le_of_not_lt fun h => hab (decide_eq_true h)
          by_cases hb0 : st.b.limbs.size = 0
          · rw [ite_eq_left hb0]
            rw [toNat_eq_zero_of_size st.b hb0, Nat.gcd_zero_right] at key
            exact key
          · rw [ite_eq_right hb0]
            by_cases hlg : log2Nat st.a + log2Nat st.b < log2Nat x + log2Nat y
            · rw [ite_eq_left hlg]
              rw [log2Nat_eq, log2Nat_eq, log2Nat_eq, log2Nat_eq] at hlg
              rw [toNat_gcdFastFuel fuel st.a st.b hge (by omega), key]
            · rw [ite_eq_right hlg]
              exact heu hy2
      · rw [ite_eq_right hok]
        exact heu hy2
    · rw [ite_eq_right hs]
      exact heu hy2

/-- **`gcdFast` computes `Nat.gcd`** unconditionally. -/
theorem toNat_gcdFast (x y : Natural) : (gcdFast x y).toNat = Nat.gcd x.toNat y.toNat := by
  unfold gcdFast
  by_cases h : Natural.blt x y = true
  · rw [ite_eq_left h]
    have hlt := lt_of_blt h
    have hx := log2_le_size x
    have hy := log2_le_size y
    have hxy : Nat.log2 x.toNat ≤ Nat.log2 y.toNat := log2_mono (Nat.le_of_lt hlt)
    rw [toNat_gcdFastFuel _ y x (Nat.le_of_lt hlt) (by omega), Nat.gcd_comm]
  · rw [ite_eq_right h]
    rw [blt_eq] at h
    have hge : y.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => h (decide_eq_true hlt)
    have hx := log2_le_size x
    have hyx : Nat.log2 y.toNat ≤ Nat.log2 x.toNat := log2_mono hge
    exact toNat_gcdFastFuel _ x y hge (by omega)

end IxMP.Mpn

/-- info: 'IxMP.Mpn.gcd_of_hgcdApply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.gcd_of_hgcdApply

/-- info: 'IxMP.Mpn.toNat_gcdFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.toNat_gcdFast
