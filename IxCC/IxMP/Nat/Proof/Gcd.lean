import IxMP.Nat.Gcd
import IxMP.Nat.Proof.Lehmer
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.Cmp

/-!
# `gcd` is `Nat.gcd` (`IxMP.Nat.Proof.Gcd`)

`toNat_gcd : (gcd x y).toNat = Nat.gcd x.toNat y.toNat`, with no side condition, by induction on the
structural fuel of `gcdFuel` under `y.toNat ≤ x.toNat` and `Nat.log2 x.toNat + Nat.log2 y.toNat <
fuel`.
-/

set_option autoImplicit false

namespace IxMP.Natural

local macro "somega" : tactic =>
  `(tactic| first | omega -splitDisjunctions | omega)


open IxMP.Spec

theorem lt_of_blt {a b : Natural} (h : blt a b = true) : a.toNat < b.toNat := by
  rw [blt_eq] at h
  exact of_decide_eq_true h

theorem mod_lt_of_size (x y : Natural) (h : ¬ y.limbs.size = 0) : (mod x y).toNat < y.toNat := by
  rw [toNat_mod]
  exact Nat.mod_lt _ (toNat_pos_of_size y h)

theorem toNat_eq_zero_of_size (y : Natural) (h : y.limbs.size = 0) : y.toNat = 0 := by
  unfold toNat
  have e : natOfWindow y.limbs 0 y.limbs.size = natOfWindow y.limbs 0 0 :=
    congrArg (natOfWindow y.limbs 0) h
  rw [natOfLimbs_toList, e, natOfWindow_zero]

private theorem two_mul_mod_lt {a b : Nat} (hle : b ≤ a) (hb : 0 < b) : 2 * (a % b) < a := by
  have hdm := Nat.div_add_mod a b
  have hmod : a % b < b := Nat.mod_lt a hb
  have hq : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by somega)
  have hbm : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hq
  somega

private theorem log2_mod_lt {a b : Nat} (hle : b ≤ a) (hb : 2 ≤ b) :
    Nat.log2 (a % b) < Nat.log2 a := by
  have h2 := two_mul_mod_lt hle (by somega)
  have ha2 : 2 ≤ a := by somega
  by_cases hr : a % b = 0
  · rw [hr, Nat.log2_zero]
    have : 1 ≤ Nat.log2 a := (Nat.le_log2 (by somega)).mpr (by somega)
    somega
  · have hl := Nat.log2_self_le hr
    have hlt : 2 ^ (Nat.log2 (a % b) + 1) ≤ a := by
      rw [Nat.pow_succ, Nat.mul_comm]
      somega
    have := (Nat.le_log2 (by somega)).mpr hlt
    somega

private theorem log2_lt_of_size (x : Natural) : Nat.log2 x.toNat ≤ x.limbs.size * 64 := by
  by_cases h0 : x.toNat = 0
  · rw [h0, Nat.log2_zero]; exact Nat.zero_le _
  · have hlt : x.toNat < 2 ^ (x.limbs.size * 64) := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact toNat_lt x
    exact Nat.le_of_lt ((Nat.log2_lt h0).mpr hlt)

private theorem log2_le_of_le {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · rw [ha, Nat.log2_zero]; exact Nat.zero_le _
  · exact (Nat.le_log2 (by somega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

theorem toNat_gcdFuel : ∀ (fuel : Nat) (x y : Natural),
    y.toNat ≤ x.toNat → Nat.log2 x.toNat + Nat.log2 y.toNat < fuel →
    (gcdFuel x y fuel).toNat = Nat.gcd x.toNat y.toNat := by
  intro fuel
  induction fuel with
  | zero => intro x y _ hf; somega
  | succ fuel ih =>
    intro x y hle hf
    have heu : 2 ≤ y.limbs.size →
        (gcdFuel y (mod x y) fuel).toNat = Nat.gcd x.toNat y.toNat := by
      intro h2
      have h0 : ¬ y.limbs.size = 0 := by somega
      have hyge : 2 ≤ y.toNat := by
        have hg := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
        have hp : (2 ^ 64) ^ 1 ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
          Nat.pow_le_pow_right (by decide) (by somega)
        unfold toNat; somega
      have hmlt := mod_lt_of_size x y h0
      have hlog : Nat.log2 (mod x y).toNat < Nat.log2 x.toNat := by
        rw [toNat_mod]; exact log2_mod_lt hle hyge
      rw [ih y (mod x y) (Nat.le_of_lt hmlt) (by somega), toNat_mod,
        Nat.gcd_comm x.toNat y.toNat, Nat.gcd_rec y.toNat x.toNat,
        Nat.gcd_comm (x.toNat % y.toNat) y.toNat]
    rw [gcdFuel]
    by_cases h0 : y.limbs.size = 0
    · rw [dite_eq_left h0, toNat_eq_zero_of_size y h0, Nat.gcd_zero_right]
    rw [dite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1]
      have hpos := toNat_pos_of_size y h0
      rw [toNat_limb0 y h1] at hpos ⊢
      exact toNat_gcdLimb x _ hpos
    rw [dite_eq_right h1]
    have hy2 : 2 ≤ y.limbs.size := by somega
    by_cases hs : x.limbs.size ≤ y.limbs.size + 1
    · rw [dite_eq_left hs]
      by_cases hx : 2 ≤ x.limbs.size
      · rw [dite_eq_left hx]
        dsimp only
        split
        · split
          · exact heu hy2
          · split
            · rename_i hd
              split
              · rename_i hb1
                split
                · rename_i hb2
                  have key := gcd_lehmer x y _ _ _ _ hd hb1 hb2
                  split
                  · rename_i hab
                    have hlt := lt_of_blt hab
                    split
                    · rename_i ha0
                      rw [toNat_eq_zero_of_size _ ha0, Nat.gcd_zero_left] at key
                      exact key
                    · split
                      · rename_i hlg
                        rw [log2Nat_eq, log2Nat_eq, log2Nat_eq, log2Nat_eq] at hlg
                        rw [ih _ _ (Nat.le_of_lt hlt) (by somega), Nat.gcd_comm, key]
                      · exact heu hy2
                  · rename_i hab
                    rw [blt_eq] at hab
                    have hge := Nat.le_of_not_lt fun h => hab (decide_eq_true h)
                    split
                    · rename_i hb0
                      rw [toNat_eq_zero_of_size _ hb0, Nat.gcd_zero_right] at key
                      exact key
                    · split
                      · rename_i hlg
                        rw [log2Nat_eq, log2Nat_eq, log2Nat_eq, log2Nat_eq] at hlg
                        rw [ih _ _ hge (by somega), key]
                      · exact heu hy2
                · exact heu hy2
              · exact heu hy2
            · exact heu hy2
        · exact heu hy2
      · rw [dite_eq_right hx]; exact heu hy2
    · rw [dite_eq_right hs]; exact heu hy2

/-- **`gcd` is `Nat.gcd`.** -/
theorem toNat_gcd (x y : Natural) : (gcd x y).toNat = Nat.gcd x.toNat y.toNat := by
  unfold gcd
  by_cases h : blt x y = true
  · rw [ite_eq_left h]
    have hlt := lt_of_blt h
    have hx := log2_lt_of_size x
    have hy := log2_lt_of_size y
    have hxy : Nat.log2 x.toNat ≤ Nat.log2 y.toNat := log2_le_of_le (Nat.le_of_lt hlt)
    rw [toNat_gcdFuel _ y x (Nat.le_of_lt hlt) (by somega), Nat.gcd_comm]
  · rw [ite_eq_right h]
    rw [blt_eq] at h
    have hge : y.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => h (decide_eq_true hlt)
    have hx := log2_lt_of_size x
    have hyx : Nat.log2 y.toNat ≤ Nat.log2 x.toNat := log2_le_of_le hge
    exact toNat_gcdFuel _ x y hge (by somega)

end IxMP.Natural
