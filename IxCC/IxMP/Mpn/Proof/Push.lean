import IxMP.Mpn.Push
import IxMP.Mpn.Proof.Window
import IxMP.Mpn.Proof.Limb

/-!
# Out-of-place addition and subtraction are addition and subtraction (`IxMP.Mpn.Proof.Push`)

* `addPush_spec`: for `b.size ≤ a.size`, `addPush a b` has `a.size + 1` limbs and the value
  `a + b`;
* `subPush_spec`: for `b.size ≤ a.size` and `b ≤ a`, `subPush a b` has `a.size` limbs and the value
  `a - b`.

The loop invariants are on suffix windows, the loops' own direction (`…PushPost`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

theorem size_emptyWithCapacity (n : Nat) : (Array.emptyWithCapacity n : Array UInt64).size = 0 :=
  rfl

/-! ## Addition -/

theorem carryPushLoop_step (dst a : Array UInt64) (i : Nat) (c : UInt64) (hin : i < a.size) :
    carryPushLoop dst a i c =
      carryPushLoop (dst.push (IxMP.Word.addCarryLo (a[i]'hin) 0 c)) a (i + 1)
        (IxMP.Word.addCarryOut (a[i]'hin) 0 c) := by
  conv => lhs; rw [carryPushLoop]
  exact dite_eq_left hin

/-- What the loop of `carryPushLoop` from limb `i` establishes about its result `res`. -/
def CarryPushPost (dst res a : Array UInt64) (i : Nat) (c : UInt64) : Prop :=
  res.size = a.size + 1 ∧ (∀ j, j < i → limbAt res j = limbAt dst j) ∧
  natOfWindow res i (a.size + 1 - i) = natOfWindow a i (a.size - i) + c.toNat

theorem carryPushLoop_post (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), a.size - i = k → i ≤ a.size →
      dst.size = i → c.toNat ≤ 1 → CarryPushPost dst (carryPushLoop dst a i c) a i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hi hd hc
    rw [carryPushLoop, dite_eq_right (show ¬ i < a.size by omega)]
    refine ⟨by rw [Array.size_push]; omega, ?_, ?_⟩
    · intro j hj
      rw [limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · rw [show a.size + 1 - i = 0 + 1 by omega, natOfWindow_succ, natOfWindow_zero, hk,
        natOfWindow_zero, limbAt_push, ite_eq_left (show i = dst.size by omega)]
      omega
  | succ k ih =>
    intro dst i c hk hi hd hc
    have hin : i < a.size := by omega
    have hstep := addCarry_limb (a[i]'hin) 0 c hc
    have ih' := ih (dst.push (IxMP.Word.addCarryLo (a[i]'hin) 0 c)) (i + 1)
      (IxMP.Word.addCarryOut (a[i]'hin) 0 c) (by omega) hin (by rw [Array.size_push, hd]) hstep.2
    rw [carryPushLoop_step dst a i c hin]
    generalize carryPushLoop (dst.push (IxMP.Word.addCarryLo (a[i]'hin) 0 c)) a (i + 1)
      (IxMP.Word.addCarryOut (a[i]'hin) 0 c) = res at ih' ⊢
    obtain ⟨hs, hf, hv⟩ := ih'
    refine ⟨hs, ?_, ?_⟩
    · intro j hj
      rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · have hri : limbAt res i = IxMP.Word.addCarryLo (a[i]'hin) 0 c := by
        rw [hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega)]
      rw [show a.size + 1 - i = (a.size + 1 - (i + 1)) + 1 by omega, natOfWindow_succ, hri, hv,
        show a.size - i = (a.size - (i + 1)) + 1 by omega, natOfWindow_succ a, limbAt_of_lt hin]
      have h1 := hstep.1
      rw [UInt64.toNat_zero] at h1
      omega

theorem addPushLoop_step (dst a b : Array UInt64) (i : Nat) (c : UInt64) (hib : i < b.size)
    (hia : i < a.size) :
    addPushLoop dst a b i c =
      addPushLoop (dst.push (IxMP.Word.addCarryLo (a[i]'hia) (b[i]'hib) c)) a b (i + 1)
        (IxMP.Word.addCarryOut (a[i]'hia) (b[i]'hib) c) := by
  conv => lhs; rw [addPushLoop]
  rw [dite_eq_left hib, dite_eq_left hia]

/-- What the loop of `addPushLoop` from limb `i` establishes about its result `res`. -/
def AddPushPost (dst res a b : Array UInt64) (i : Nat) (c : UInt64) : Prop :=
  res.size = a.size + 1 ∧ (∀ j, j < i → limbAt res j = limbAt dst j) ∧
  natOfWindow res i (a.size + 1 - i) =
    natOfWindow a i (a.size - i) + natOfWindow b i (b.size - i) + c.toNat

theorem addPushLoop_post (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), b.size - i = k → i ≤ b.size →
      dst.size = i → c.toNat ≤ 1 → AddPushPost dst (addPushLoop dst a b i c) a b i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hi hd hc
    rw [addPushLoop, dite_eq_right (show ¬ i < b.size by omega)]
    obtain ⟨hs, hf, hv⟩ := carryPushLoop_post a (a.size - i) dst i c rfl (by omega) hd hc
    refine ⟨hs, hf, ?_⟩
    rw [hv, hk, natOfWindow_zero, Nat.add_zero]
  | succ k ih =>
    intro dst i c hk hi hd hc
    have hib : i < b.size := by omega
    have hia : i < a.size := by omega
    have hstep := addCarry_limb (a[i]'hia) (b[i]'hib) c hc
    have ih' := ih (dst.push (IxMP.Word.addCarryLo (a[i]'hia) (b[i]'hib) c)) (i + 1)
      (IxMP.Word.addCarryOut (a[i]'hia) (b[i]'hib) c) (by omega) hib (by rw [Array.size_push, hd])
      hstep.2
    rw [addPushLoop_step dst a b i c hib hia]
    generalize addPushLoop (dst.push (IxMP.Word.addCarryLo (a[i]'hia) (b[i]'hib) c)) a b (i + 1)
      (IxMP.Word.addCarryOut (a[i]'hia) (b[i]'hib) c) = res at ih' ⊢
    obtain ⟨hs, hf, hv⟩ := ih'
    refine ⟨hs, ?_, ?_⟩
    · intro j hj
      rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · have hri : limbAt res i = IxMP.Word.addCarryLo (a[i]'hia) (b[i]'hib) c := by
        rw [hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega)]
      rw [show a.size + 1 - i = (a.size + 1 - (i + 1)) + 1 by omega, natOfWindow_succ, hri, hv,
        show a.size - i = (a.size - (i + 1)) + 1 by omega, natOfWindow_succ a, limbAt_of_lt hia,
        show b.size - i = (b.size - (i + 1)) + 1 by omega, natOfWindow_succ b, limbAt_of_lt hib]
      have h1 := hstep.1
      omega

theorem carryPushFast_eq_loop (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      carryPushFast dst a a.size ha i c = carryPushLoop dst a i c
  | 0, dst, i, c, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [carryPushFast, dite_eq_right hni, carryPushLoop, dite_eq_right hni]
  | k + 1, dst, i, c, ha, hk, hi => by
    have hin : i < a.size := by omega
    rw [carryPushFast, dite_eq_left hin, carryPushLoop, dite_eq_left hin]
    exact carryPushFast_eq_loop a k _ (i + 1) _ ha (by omega) hin

theorem addPushFast_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      b.size - i = k → i ≤ b.size →
      addPushFast dst a b b.size a.size hab ha hb i c = addPushLoop dst a b i c
  | 0, dst, i, c, ha, hb, hk, hi => by
    have hni : ¬ i < b.size := by omega
    rw [addPushFast, dite_eq_right hni, addPushLoop, dite_eq_right hni]
    exact carryPushFast_eq_loop a (a.size - i) dst i c ha rfl (by omega)
  | k + 1, dst, i, c, ha, hb, hk, hi => by
    have hin : i < b.size := by omega
    have hia : i < a.size := by omega
    rw [addPushFast, dite_eq_left hin, addPushLoop, dite_eq_left hin, dite_eq_left hia]
    exact addPushFast_eq_loop a b hab k _ (i + 1) _ ha hb (by omega) hin

theorem addPushFast4Fuel_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (fuel : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      i ≤ b.size →
      addPushFast4Fuel dst a b b.size a.size hab ha hb i c fuel = addPushLoop dst a b i c
  | 0, dst, i, c, ha, hb, hi => by
    rw [addPushFast4Fuel]
    exact addPushFast_eq_loop a b hab (b.size - i) dst i c ha hb rfl hi
  | fuel + 1, dst, i, c, ha, hb, hi => by
    rw [addPushFast4Fuel]
    by_cases h4 : i + 3 < b.size
    · have hb0 : i < b.size := by omega
      have hb1 : i + 1 < b.size := by omega
      have hb2 : i + 2 < b.size := by omega
      have ha0 : i < a.size := by omega
      have ha1 : i + 1 < a.size := by omega
      have ha2 : i + 2 < a.size := by omega
      have ha3 : i + 3 < a.size := by omega
      rw [dite_eq_left h4,
          addPushLoop_step dst a b i c hb0 ha0,
          addPushLoop_step _ a b (i + 1) _ hb1 ha1,
          addPushLoop_step _ a b (i + 2) _ hb2 ha2,
          addPushLoop_step _ a b (i + 3) _ h4 ha3]
      exact addPushFast4Fuel_eq_loop a b hab fuel _ (i + 4) _ ha hb (by omega)
    · rw [dite_eq_right h4]
      exact addPushFast_eq_loop a b hab (b.size - i) dst i c ha hb rfl hi

theorem addPushFast4_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (K : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      b.size - i ≤ K → i ≤ b.size →
      addPushFast4 dst a b b.size a.size hab ha hb i c = addPushLoop dst a b i c := by
  intro _ dst i c ha hb _ hi
  exact addPushFast4Fuel_eq_loop a b hab (b.size - i) dst i c ha hb hi

theorem addPush_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    addPush a b = addPushLoop (Array.emptyWithCapacity (a.size + 1)) a b 0 0 := by
  rw [addPush, dite_eq_left hab]
  exact addPushFast4_eq_loop a b hab b.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.sub_zero _)) (Nat.zero_le _)

/-- **`addPush` is addition**: for `b.size ≤ a.size`, `a.size + 1` limbs with the value `a + b`. -/
theorem addPush_spec (a b : Array UInt64) (hab : b.size ≤ a.size) :
    (addPush a b).size = a.size + 1 ∧
    natOfWindow (addPush a b) 0 (a.size + 1) = natOfWindow a 0 a.size + natOfWindow b 0 b.size := by
  rw [addPush_eq_loop a b hab]
  obtain ⟨hs, -, hv⟩ := addPushLoop_post a b hab b.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.sub_zero _) (Nat.zero_le _) (size_emptyWithCapacity _) (by rw [UInt64.toNat_zero]; omega)
  rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hv
  exact ⟨hs, hv⟩

/-! ## Subtraction -/

theorem borrowPushLoop_step (dst a : Array UInt64) (i : Nat) (c : UInt64) (hin : i < a.size) :
    borrowPushLoop dst a i c =
      borrowPushLoop (dst.push (IxMP.Word.subBorrowLo (a[i]'hin) 0 c)) a (i + 1)
        (IxMP.Word.subBorrowOut (a[i]'hin) 0 c) := by
  conv => lhs; rw [borrowPushLoop]
  exact dite_eq_left hin

/-- What the loop of `borrowPushLoop` from limb `i` establishes about its result `res`. -/
def BorrowPushPost (dst res a : Array UInt64) (i : Nat) (c : UInt64) : Prop :=
  res.size = a.size ∧ (∀ j, j < i → limbAt res j = limbAt dst j) ∧
  ∃ bo : Nat, natOfWindow res i (a.size - i) + c.toNat =
    natOfWindow a i (a.size - i) + bo * (2 ^ 64) ^ (a.size - i)

theorem borrowPushLoop_post (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), a.size - i = k → i ≤ a.size →
      dst.size = i → c.toNat ≤ 1 → BorrowPushPost dst (borrowPushLoop dst a i c) a i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hi hd hc
    rw [borrowPushLoop, dite_eq_right (show ¬ i < a.size by omega)]
    refine ⟨by omega, fun _ _ => rfl, c.toNat, ?_⟩
    rw [hk, natOfWindow_zero, natOfWindow_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
    intro dst i c hk hi hd hc
    have hin : i < a.size := by omega
    have hstep := subBorrow_limb (a[i]'hin) 0 c hc
    have ih' := ih (dst.push (IxMP.Word.subBorrowLo (a[i]'hin) 0 c)) (i + 1)
      (IxMP.Word.subBorrowOut (a[i]'hin) 0 c) (by omega) hin (by rw [Array.size_push, hd]) hstep.2
    rw [borrowPushLoop_step dst a i c hin]
    generalize borrowPushLoop (dst.push (IxMP.Word.subBorrowLo (a[i]'hin) 0 c)) a (i + 1)
      (IxMP.Word.subBorrowOut (a[i]'hin) 0 c) = res at ih' ⊢
    obtain ⟨hs, hf, bo, hv⟩ := ih'
    refine ⟨hs, ?_, bo, ?_⟩
    · intro j hj
      rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · have hri : limbAt res i = IxMP.Word.subBorrowLo (a[i]'hin) 0 c := by
        rw [hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega)]
      rw [show a.size - i = (a.size - (i + 1)) + 1 by omega, natOfWindow_succ, hri,
        natOfWindow_succ a, limbAt_of_lt hin, Nat.pow_succ (2 ^ 64) (a.size - (i + 1)),
        ← Nat.mul_assoc bo]
      have h1 := hstep.1
      rw [UInt64.toNat_zero] at h1
      omega

theorem subPushLoop_step (dst a b : Array UInt64) (i : Nat) (c : UInt64) (hib : i < b.size)
    (hia : i < a.size) :
    subPushLoop dst a b i c =
      subPushLoop (dst.push (IxMP.Word.subBorrowLo (a[i]'hia) (b[i]'hib) c)) a b (i + 1)
        (IxMP.Word.subBorrowOut (a[i]'hia) (b[i]'hib) c) := by
  conv => lhs; rw [subPushLoop]
  rw [dite_eq_left hib, dite_eq_left hia]

/-- What the loop of `subPushLoop` from limb `i` establishes about its result `res`. -/
def SubPushPost (dst res a b : Array UInt64) (i : Nat) (c : UInt64) : Prop :=
  res.size = a.size ∧ (∀ j, j < i → limbAt res j = limbAt dst j) ∧
  ∃ bo : Nat, natOfWindow res i (a.size - i) + natOfWindow b i (b.size - i) + c.toNat =
    natOfWindow a i (a.size - i) + bo * (2 ^ 64) ^ (a.size - i)

theorem subPushLoop_post (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), b.size - i = k → i ≤ b.size →
      dst.size = i → c.toNat ≤ 1 → SubPushPost dst (subPushLoop dst a b i c) a b i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hi hd hc
    rw [subPushLoop, dite_eq_right (show ¬ i < b.size by omega)]
    obtain ⟨hs, hf, bo, hv⟩ := borrowPushLoop_post a (a.size - i) dst i c rfl (by omega) hd hc
    refine ⟨hs, hf, bo, ?_⟩
    rw [hk, natOfWindow_zero, Nat.add_zero]
    exact hv
  | succ k ih =>
    intro dst i c hk hi hd hc
    have hib : i < b.size := by omega
    have hia : i < a.size := by omega
    have hstep := subBorrow_limb (a[i]'hia) (b[i]'hib) c hc
    have ih' := ih (dst.push (IxMP.Word.subBorrowLo (a[i]'hia) (b[i]'hib) c)) (i + 1)
      (IxMP.Word.subBorrowOut (a[i]'hia) (b[i]'hib) c) (by omega) hib (by rw [Array.size_push, hd])
      hstep.2
    rw [subPushLoop_step dst a b i c hib hia]
    generalize subPushLoop (dst.push (IxMP.Word.subBorrowLo (a[i]'hia) (b[i]'hib) c)) a b (i + 1)
      (IxMP.Word.subBorrowOut (a[i]'hia) (b[i]'hib) c) = res at ih' ⊢
    obtain ⟨hs, hf, bo, hv⟩ := ih'
    refine ⟨hs, ?_, bo, ?_⟩
    · intro j hj
      rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · have hri : limbAt res i = IxMP.Word.subBorrowLo (a[i]'hia) (b[i]'hib) c := by
        rw [hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega)]
      rw [show a.size - i = (a.size - (i + 1)) + 1 by omega, natOfWindow_succ, hri,
        natOfWindow_succ a, limbAt_of_lt hia,
        show b.size - i = (b.size - (i + 1)) + 1 by omega, natOfWindow_succ b, limbAt_of_lt hib,
        Nat.pow_succ (2 ^ 64) (a.size - (i + 1)), ← Nat.mul_assoc bo]
      have h1 := hstep.1
      omega

theorem borrowPushFast_eq_loop (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      borrowPushFast dst a a.size ha i c = borrowPushLoop dst a i c
  | 0, dst, i, c, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [borrowPushFast, dite_eq_right hni, borrowPushLoop, dite_eq_right hni]
  | k + 1, dst, i, c, ha, hk, hi => by
    have hin : i < a.size := by omega
    rw [borrowPushFast, dite_eq_left hin, borrowPushLoop, dite_eq_left hin]
    exact borrowPushFast_eq_loop a k _ (i + 1) _ ha (by omega) hin

theorem subPushFast_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      b.size - i = k → i ≤ b.size →
      subPushFast dst a b b.size a.size hab ha hb i c = subPushLoop dst a b i c
  | 0, dst, i, c, ha, hb, hk, hi => by
    have hni : ¬ i < b.size := by omega
    rw [subPushFast, dite_eq_right hni, subPushLoop, dite_eq_right hni]
    exact borrowPushFast_eq_loop a (a.size - i) dst i c ha rfl (by omega)
  | k + 1, dst, i, c, ha, hb, hk, hi => by
    have hin : i < b.size := by omega
    have hia : i < a.size := by omega
    rw [subPushFast, dite_eq_left hin, subPushLoop, dite_eq_left hin, dite_eq_left hia]
    exact subPushFast_eq_loop a b hab k _ (i + 1) _ ha hb (by omega) hin

theorem subPushFast4Fuel_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (fuel : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      i ≤ b.size →
      subPushFast4Fuel dst a b b.size a.size hab ha hb i c fuel = subPushLoop dst a b i c
  | 0, dst, i, c, ha, hb, hi => by
    rw [subPushFast4Fuel]
    exact subPushFast_eq_loop a b hab (b.size - i) dst i c ha hb rfl hi
  | fuel + 1, dst, i, c, ha, hb, hi => by
    rw [subPushFast4Fuel]
    by_cases h4 : i + 3 < b.size
    · have hb0 : i < b.size := by omega
      have hb1 : i + 1 < b.size := by omega
      have hb2 : i + 2 < b.size := by omega
      have ha0 : i < a.size := by omega
      have ha1 : i + 1 < a.size := by omega
      have ha2 : i + 2 < a.size := by omega
      have ha3 : i + 3 < a.size := by omega
      rw [dite_eq_left h4,
          subPushLoop_step dst a b i c hb0 ha0,
          subPushLoop_step _ a b (i + 1) _ hb1 ha1,
          subPushLoop_step _ a b (i + 2) _ hb2 ha2,
          subPushLoop_step _ a b (i + 3) _ h4 ha3]
      exact subPushFast4Fuel_eq_loop a b hab fuel _ (i + 4) _ ha hb (by omega)
    · rw [dite_eq_right h4]
      exact subPushFast_eq_loop a b hab (b.size - i) dst i c ha hb rfl hi

theorem subPushFast4_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    ∀ (K : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (ha : a.size ≤ a.size) (hb : b.size ≤ b.size),
      b.size - i ≤ K → i ≤ b.size →
      subPushFast4 dst a b b.size a.size hab ha hb i c = subPushLoop dst a b i c := by
  intro _ dst i c ha hb _ hi
  exact subPushFast4Fuel_eq_loop a b hab (b.size - i) dst i c ha hb hi

theorem subPush_eq_loop (a b : Array UInt64) (hab : b.size ≤ a.size) :
    subPush a b = subPushLoop (Array.emptyWithCapacity a.size) a b 0 0 := by
  rw [subPush, dite_eq_left hab]
  exact subPushFast4_eq_loop a b hab b.size (Array.emptyWithCapacity a.size) 0 0
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.sub_zero _)) (Nat.zero_le _)

/-- **`subPush` is subtraction**: for `b.size ≤ a.size` and `b ≤ a`, `a.size` limbs with the value
`a - b`. -/
theorem subPush_spec (a b : Array UInt64) (hab : b.size ≤ a.size)
    (hle : natOfWindow b 0 b.size ≤ natOfWindow a 0 a.size) :
    (subPush a b).size = a.size ∧
    natOfWindow (subPush a b) 0 a.size = natOfWindow a 0 a.size - natOfWindow b 0 b.size := by
  rw [subPush_eq_loop a b hab]
  obtain ⟨hs, -, bo, hv⟩ := subPushLoop_post a b hab b.size (Array.emptyWithCapacity a.size) 0 0
    (Nat.sub_zero _) (Nat.zero_le _) (size_emptyWithCapacity _) (by rw [UInt64.toNat_zero]; omega)
  rw [Nat.sub_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hv
  have hv' : natOfWindow (subPushLoop (Array.emptyWithCapacity a.size) a b 0 0) 0 a.size +
      natOfWindow b 0 b.size = natOfWindow a 0 a.size + bo * (2 ^ 64) ^ a.size := hv
  clear hv
  have hlt := natOfWindow_lt (subPushLoop (Array.emptyWithCapacity a.size) a b 0 0) 0 a.size
  refine ⟨hs, ?_⟩
  by_cases hbo : bo = 0
  · rw [hbo, Nat.zero_mul, Nat.add_zero] at hv'
    omega
  · have hp := Nat.le_mul_of_pos_left ((2 ^ 64) ^ a.size) (Nat.pos_of_ne_zero hbo)
    omega

end IxMP.Mpn
