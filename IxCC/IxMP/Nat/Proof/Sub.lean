import IxMP.Nat.Sub
import IxMP.Nat.Proof.Small
import IxMP.Nat.Proof.Cmp
import IxMP.Mpn.Proof.Sub
import IxMP.Mpn.Proof.Push

/-!
# Truncating subtraction of naturals is Lean's `-` (`IxMP.Nat.Proof.Sub`)

`natOfLimbs_subLimbs`, `natOfLimbs_subLimbsIn` (on canonical arrays), `Natural.toNat_sub` and
`Natural.toNat_subIn` (no side condition).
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

theorem natOfLimbs_subPush (a b : Array UInt64) (h : b.size ≤ a.size)
    (hle : natOfLimbs b.toList ≤ natOfLimbs a.toList) :
    natOfLimbs (Mpn.subPush a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  rw [natOfLimbs_toList a, natOfLimbs_toList b] at hle
  obtain ⟨hs, hv⟩ := Mpn.subPush_spec a b h hle
  rw [natOfLimbs_toList (Mpn.subPush a b), hs, hv, natOfLimbs_toList a, natOfLimbs_toList b]

theorem natOfLimbs_empty : natOfLimbs (#[] : Array UInt64).toList = 0 := rfl

/-- **`subLimbsPush` is truncating subtraction** on canonical arrays. -/
theorem natOfLimbs_subLimbsPush (a b : Array UInt64) (ha : Canonical a.toList)
    (hb : Canonical b.toList) :
    natOfLimbs (subLimbsPush a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  have hc := cmpLimbs_eq a b ha hb
  unfold subLimbsPush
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
      show natOfLimbs (Mpn.subPush a b).toList = _
      exact natOfLimbs_subPush a b hsz (by omega)
  · rename_i hsz
    have hva := natOfLimbs_lt_size a
    have hvb := le_natOfLimbs_of_canonical b hb (by omega)
    have hp : (2 ^ 64) ^ a.size ≤ (2 ^ 64) ^ (b.size - 1) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
    rw [natOfLimbs_empty]
    omega

/-- **`subLimbsIn` is truncating subtraction** on canonical arrays (in place). -/
theorem natOfLimbs_subLimbsIn (a b : Array UInt64) (ha : Canonical a.toList)
    (hb : Canonical b.toList) :
    natOfLimbs (subLimbsIn a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  have hc := cmpLimbs_eq a b ha hb
  unfold subLimbsIn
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

/-- **`subLimbs` is truncating subtraction** (the live form) on canonical arrays. -/
theorem natOfLimbs_subLimbs (a b : Array UInt64) (ha : Canonical a.toList)
    (hb : Canonical b.toList) :
    natOfLimbs (subLimbs a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  unfold subLimbs
  split
  · split
    · exact natOfLimbs_sub11 a b (by assumption) (by assumption)
    · exact natOfLimbs_subLimbsPush a b ha hb
  · split
    · split
      · exact natOfLimbs_sub22 a b (by assumption) (by assumption)
      · split
        · exact natOfLimbs_sub21 a b (by assumption) (by assumption)
        · exact natOfLimbs_subLimbsPush a b ha hb
    · exact natOfLimbs_subLimbsPush a b ha hb

/-- **`sub` is Lean's truncating subtraction.** -/
theorem toNat_sub (x y : Natural) : (sub x y).toNat = x.toNat - y.toNat := by
  unfold sub
  rw [toNat_ofLimbs, natOfLimbs_subLimbs x.limbs y.limbs x.canonical y.canonical]
  rfl

theorem toNat_hSub (x y : Natural) : (x - y).toNat = x.toNat - y.toNat := toNat_sub x y

/-- **`subIn` is Lean's truncating subtraction.** -/
theorem toNat_subIn (x y : Natural) : (subIn x y).toNat = x.toNat - y.toNat := by
  unfold subIn
  rw [toNat_ofLimbs, natOfLimbs_subLimbsIn x.limbs y.limbs x.canonical y.canonical]
  rfl

end IxMP.Natural
