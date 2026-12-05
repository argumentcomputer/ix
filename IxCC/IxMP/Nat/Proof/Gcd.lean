import IxMP.Nat.Gcd
import IxMP.Nat.Proof.Lehmer

/-!
# `gcd` is `Nat.gcd` (`IxMP.Nat.Proof.Gcd`)

`toNat_gcd : (gcd x y).toNat = Nat.gcd x.toNat y.toNat`, with no side condition, by induction on a
bound of `y.toNat`: the Euclid steps by `Nat.gcd_rec` (their run-time guard `blt (x % y) y` always
holds, by `mod_lt_of_size`), the one-limb case by `toNat_gcdLimb`, the swap
by `Nat.gcd_comm`, an accepted Lehmer step by `gcd_lehmer` (whatever matrix `lehmerMat` proposed).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem toNat_eq_zero_of_size (y : Natural) (h : y.limbs.size = 0) : y.toNat = 0 := by
  unfold toNat
  have e : natOfWindow y.limbs 0 y.limbs.size = natOfWindow y.limbs 0 0 :=
    congrArg (natOfWindow y.limbs 0) h
  rw [natOfLimbs_toList, e, natOfWindow_zero]

theorem toNat_gcd_lt : ∀ (n : Nat) (x y : Natural), y.toNat < n →
    (gcd x y).toNat = Nat.gcd x.toNat y.toNat := by
  intro n
  induction n with
  | zero =>
    intro x y h
    omega
  | succ n ih =>
    intro x y hy
    -- the Euclid step, used by every fallback
    have heu : ¬ y.limbs.size = 0 →
        (if _he : blt (mod x y) y = true then gcd y (mod x y) else x).toNat =
          Nat.gcd x.toNat y.toNat := by
      intro h
      have hm := mod_lt_of_size x y h
      have hb : blt (mod x y) y = true := by
        rw [blt_eq]
        exact decide_eq_true hm
      rw [dite_eq_left hb, ih y (mod x y) (by omega), toNat_mod, Nat.gcd_comm x.toNat y.toNat,
        Nat.gcd_rec y.toNat x.toNat, Nat.gcd_comm (x.toNat % y.toNat) y.toNat]
    rw [gcd]
    by_cases h0 : y.limbs.size = 0
    · rw [dite_eq_left h0, toNat_eq_zero_of_size y h0, Nat.gcd_zero_right]
    rw [dite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1]
      have hpos := toNat_pos_of_size y h0
      rw [toNat_limb0 y h1] at hpos ⊢
      exact toNat_gcdLimb x _ hpos
    rw [dite_eq_right h1]
    by_cases hlt : blt x y = true
    · rw [dite_eq_left hlt]
      have := lt_of_blt hlt
      rw [ih y x (by omega), Nat.gcd_comm]
    rw [dite_eq_right hlt]
    by_cases hs : x.limbs.size ≤ y.limbs.size + 1
    · rw [dite_eq_left hs]
      by_cases hx : 2 ≤ x.limbs.size
      · rw [dite_eq_left hx]
        dsimp only
        split
        · split
          · exact heu h0
          · split
            · rename_i hd
              split
              · rename_i hb1
                split
                · rename_i hb2
                  have key := gcd_lehmer x y _ _ _ _ hd hb1 hb2
                  split
                  · rename_i hc
                    have hl := lt_of_blt hc
                    rw [ih _ _ (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hy)), key]
                  · split
                    · rename_i hc'
                      have hl := lt_of_blt hc'
                      rw [ih _ _ (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hy)), Nat.gcd_comm, key]
                    · exact heu h0
                · exact heu h0
              · exact heu h0
            · exact heu h0
        · exact heu h0
      · rw [dite_eq_right hx]
        exact heu h0
    · rw [dite_eq_right hs]
      exact heu h0

/-- **`gcd` is `Nat.gcd`.** -/
theorem toNat_gcd (x y : Natural) : (gcd x y).toNat = Nat.gcd x.toNat y.toNat :=
  toNat_gcd_lt (y.toNat + 1) x y (Nat.lt_succ_self _)

end IxMP.Natural
