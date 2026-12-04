import IxMP.Nat.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Mpn.Proof.Sub

/-!
# Truncating subtraction of naturals is Lean's `-` (`IxMP.Nat.Proof.Sub`)

`natOfLimbs_subLimbs` (on canonical arrays) and `Natural.toNat_sub` (no side condition).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem natOfLimbs_subCore (a b : Array UInt64) (h : b.size ≤ a.size)
    (hle : natOfLimbs b.toList ≤ natOfLimbs a.toList) :
    natOfLimbs (subCore a b h).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  unfold subCore
  have hd : 0 + a.size ≤ a.size := by omega
  have hb : 0 + b.size ≤ b.size := by omega
  obtain ⟨hsize, -, -⟩ := Mpn.subNIn_spec a 0 b 0 b.size a.size false h hd hb
  have hle' : natOfWindow b 0 b.size + false.toNat ≤ natOfWindow a 0 a.size := by
    rw [← natOfLimbs_toList b, ← natOfLimbs_toList a, Bool.toNat_false, Nat.add_zero]
    exact hle
  have hval := Mpn.natOfWindow_subNIn a 0 b 0 b.size a.size false h hd hb hle'
  rw [natOfLimbs_toList (Mpn.subNIn a 0 b 0 b.size a.size false h hd hb), hsize, hval,
    natOfLimbs_toList a, natOfLimbs_toList b, Bool.toNat_false, Nat.sub_zero]

theorem natOfLimbs_empty : natOfLimbs (#[] : Array UInt64).toList = 0 := rfl

/-- **`subLimbs` is truncating subtraction** on canonical arrays. -/
theorem natOfLimbs_subLimbs (a b : Array UInt64) (ha : Canonical a.toList)
    (hb : Canonical b.toList) :
    natOfLimbs (subLimbs a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  have hc := cmpLimbs_eq a b ha hb
  unfold subLimbs
  split
  · rename_i hsz
    cases hcmp : cmpLimbs a b with
    | lt =>
      rw [hcmp] at hc
      have h := Nat.compare_eq_lt.mp hc.symm
      show natOfLimbs (#[] : Array UInt64).toList = _
      rw [natOfLimbs_empty]
      omega
    | eq =>
      rw [hcmp] at hc
      have h := Nat.compare_eq_eq.mp hc.symm
      show natOfLimbs (#[] : Array UInt64).toList = _
      rw [natOfLimbs_empty]
      omega
    | gt =>
      rw [hcmp] at hc
      have h := Nat.compare_eq_gt.mp hc.symm
      show natOfLimbs (subCore a b hsz).toList = _
      exact natOfLimbs_subCore a b hsz (by omega)
  · rename_i hsz
    have hva := natOfLimbs_lt_size a
    have hvb := le_natOfLimbs_of_canonical b hb (by omega)
    have hp : (2 ^ 64) ^ a.size ≤ (2 ^ 64) ^ (b.size - 1) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
    rw [natOfLimbs_empty]
    omega

/-- **`sub` is Lean's truncating subtraction.** -/
theorem toNat_sub (x y : Natural) : (sub x y).toNat = x.toNat - y.toNat := by
  unfold sub
  rw [toNat_ofLimbs, natOfLimbs_subLimbs x.limbs y.limbs x.canonical y.canonical]
  rfl

theorem toNat_hSub (x y : Natural) : (x - y).toNat = x.toNat - y.toNat := toNat_sub x y

end IxMP.Natural
