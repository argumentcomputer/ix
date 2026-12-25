import IxMP.Nat.Add
import IxMP.Nat.Proof.Small
import IxMP.Mpn.Proof.Add
import IxMP.Mpn.Proof.Push

/-!
# Addition of naturals is addition (`IxMP.Nat.Proof.Add`)

`natOfLimbs_addLimbs`, `natOfLimbs_addLimbsIn`, `natOfLimbs_addLimbsPush` (any arrays), `Natural.toNat_add` and
`Natural.toNat_addIn` (no side condition).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- The window of `a.push 0` of `a.size + 1` limbs is the value of `a`. -/
theorem natOfWindow_push_zero (a : Array UInt64) :
    natOfWindow (a.push 0) 0 (a.size + 1) = natOfLimbs a.toList := by
  rw [natOfWindow_succ_high, Nat.zero_add, limbAt_push, ite_eq_left rfl, natOfLimbs_toList,
    UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
  apply natOfWindow_congr
  intro j hj
  rw [limbAt_push, ite_eq_right (show ¬ (0 + j = a.size) by omega)]

theorem natOfLimbs_addCore (a b : Array UInt64) (h : b.size ≤ a.size) :
    natOfLimbs (addCore a b h).toList = natOfLimbs a.toList + natOfLimbs b.toList := by
  unfold addCore
  have hnm : b.size ≤ a.size + 1 := by omega
  have hd : 0 + (a.size + 1) ≤ (a.push 0).size := by rw [Array.size_push]; omega
  have hb : 0 + b.size ≤ b.size := by omega
  obtain ⟨hsize, -, -⟩ := Mpn.addNIn_spec (a.push 0) 0 b 0 b.size (a.size + 1) false hnm hd hb
  have hpw := natOfWindow_push_zero a
  have hbw : natOfWindow b 0 b.size = natOfLimbs b.toList := (natOfLimbs_toList b).symm
  have hlt : natOfWindow (a.push 0) 0 (a.size + 1) + natOfWindow b 0 b.size + false.toNat <
      (2 ^ 64) ^ (a.size + 1) := by
    rw [hpw, hbw, Bool.toNat_false, Nat.add_zero, Nat.pow_succ]
    have ha := natOfLimbs_lt_size a
    have hb' := natOfLimbs_lt_size b
    have hpow : (2 ^ 64) ^ b.size ≤ (2 ^ 64) ^ a.size := Nat.pow_le_pow_right (Nat.two_pow_pos 64) h
    omega
  have hval := Mpn.natOfWindow_addNIn (a.push 0) 0 b 0 b.size (a.size + 1) false hnm hd hb hlt
  rw [natOfLimbs_toList (Mpn.addNIn (a.push 0) 0 b 0 b.size (a.size + 1) false hnm hd hb), hsize,
    Array.size_push, hval, hpw, hbw, Bool.toNat_false, Nat.add_zero]

theorem natOfLimbs_addPush (a b : Array UInt64) (h : b.size ≤ a.size) :
    natOfLimbs (Mpn.addPush a b).toList = natOfLimbs a.toList + natOfLimbs b.toList := by
  obtain ⟨hs, hv⟩ := Mpn.addPush_spec a b h
  rw [natOfLimbs_toList (Mpn.addPush a b), hs, hv, natOfLimbs_toList a, natOfLimbs_toList b]

/-- **`addLimbsPush` adds**, for any limb arrays. -/
theorem natOfLimbs_addLimbsPush (a b : Array UInt64) :
    natOfLimbs (addLimbsPush a b).toList = natOfLimbs a.toList + natOfLimbs b.toList := by
  unfold addLimbsPush
  split
  · exact natOfLimbs_addPush a b (by omega)
  · rw [natOfLimbs_addPush b a (by omega), Nat.add_comm]

/-- **`addLimbsIn` adds**, for any limb arrays. -/
theorem natOfLimbs_addLimbsIn (a b : Array UInt64) :
    natOfLimbs (addLimbsIn a b).toList = natOfLimbs a.toList + natOfLimbs b.toList := by
  unfold addLimbsIn
  split
  · exact natOfLimbs_addCore a b _
  · rw [natOfLimbs_addCore b a _, Nat.add_comm]

theorem carryPushFast_eq (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      carryPushFast dst a a.size ha i c = Mpn.carryPushLoop dst a i c
  | 0, dst, i, c, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [carryPushFast, dite_eq_right hni, Mpn.carryPushLoop, dite_eq_right hni]
  | k + 1, dst, i, c, ha, hk, hi => by
    have hin : i < a.size := by omega
    rw [carryPushFast, dite_eq_left hin, Mpn.carryPushLoop, dite_eq_left hin]
    exact carryPushFast_eq a k _ (i + 1) _ ha (by omega) hin

theorem addPushFast_eq (a b : Array UInt64) (h : b.size ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      b.size - i = k → i ≤ b.size →
      addPushFast dst a b b.size a.size h ha hb i c = Mpn.addPushLoop dst a b i c
  | 0, dst, i, c, ha, hb, hk, hi => by
    have hni : ¬ i < b.size := by omega
    rw [addPushFast, dite_eq_right hni, Mpn.addPushLoop, dite_eq_right hni]
    exact carryPushFast_eq a (a.size - i) dst i c ha rfl (by omega)
  | k + 1, dst, i, c, ha, hb, hk, hi => by
    have hin : i < b.size := by omega
    have hia : i < a.size := by omega
    rw [addPushFast, dite_eq_left hin, Mpn.addPushLoop, dite_eq_left hin, dite_eq_left hia]
    exact addPushFast_eq a b h k _ (i + 1) _ ha hb (by omega) hin

theorem addCorePush_eq (a b : Array UInt64) (h : b.size ≤ a.size) :
    addCorePush a b h = Mpn.addPush a b := by
  rw [Mpn.addPush_eq_loop a b h]
  exact Mpn.addPushFast4_eq_loop a b h b.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.sub_zero _)) (Nat.zero_le _)

theorem addLimbs_eq_push (a b : Array UInt64) : addLimbs a b = addLimbsPush a b := by
  unfold addLimbs addLimbsPush
  split
  · exact addCorePush_eq a b ‹_›
  · exact addCorePush_eq b a (by omega)

/-- **`addLimbs` adds** (the live form), for any limb arrays. -/
theorem natOfLimbs_addLimbs (a b : Array UInt64) :
    natOfLimbs (addLimbs a b).toList = natOfLimbs a.toList + natOfLimbs b.toList := by
  rw [addLimbs_eq_push]
  exact natOfLimbs_addLimbsPush a b

/-- **`add` is addition.** -/
theorem toNat_add (x y : Natural) : (add x y).toNat = x.toNat + y.toNat := by
  unfold add
  rw [toNat_ofLimbs, natOfLimbs_addLimbs]
  rfl

theorem toNat_hAdd (x y : Natural) : (x + y).toNat = x.toNat + y.toNat := toNat_add x y

/-- **`addIn` is addition.** -/
theorem toNat_addIn (x y : Natural) : (addIn x y).toNat = x.toNat + y.toNat := by
  unfold addIn
  rw [toNat_ofLimbs, natOfLimbs_addLimbsIn]
  rfl

end IxMP.Natural
