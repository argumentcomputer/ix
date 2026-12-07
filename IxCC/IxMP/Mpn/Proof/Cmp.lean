import IxMP.Mpn.Cmp
import IxMP.Mpn.Proof.Window

/-!
# The comparison kernel compares (`IxMP.Mpn.Proof.Cmp`)

`cmpN_eq`: `cmpN a aOff b bOff n ha hb = compare (natOfWindow a aOff n) (natOfWindow b bOff n)`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-- Adding the same number to both sides does not change a comparison. -/
theorem compare_add_right (p q t : Nat) : compare (p + t) (q + t) = compare p q := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, (Nat.compare_eq_lt (a := p + t) (b := q + t)).mpr (by omega)]
  · rw [h, (Nat.compare_eq_eq (a := q + t) (b := q + t)).mpr rfl,
      (Nat.compare_eq_eq (a := q) (b := q)).mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h, (Nat.compare_eq_gt (a := p + t) (b := q + t)).mpr (by omega)]

private theorem uint64_or_eq_zero {x y : UInt64} (h : (x ||| y) = 0) : x = 0 ∧ y = 0 := by
  have hb : x.toBitVec ||| y.toBitVec = 0#64 := congrArg UInt64.toBitVec h
  rw [BitVec.or_eq_zero_iff] at hb
  exact ⟨UInt64.toBitVec_inj.mp hb.1, UInt64.toBitVec_inj.mp hb.2⟩

private theorem uint64_xor_eq_zero {x y : UInt64} (h : (x ^^^ y) = 0) : x = y := by
  have hb : x.toBitVec ^^^ y.toBitVec = 0#64 := congrArg UInt64.toBitVec h
  exact UInt64.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp hb)

/-- One limb comparison step equals comparing the `(k + 1)`-limb windows. -/
private theorem cmp_step_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff k : Nat)
    (hxa : aOff + k < a.size) (hyb : bOff + k < b.size) (rest : Ordering)
    (hrest : rest = compare (natOfWindow a aOff k) (natOfWindow b bOff k)) :
    (if a[aOff + k]'hxa = b[bOff + k]'hyb then rest
     else if a[aOff + k]'hxa < b[bOff + k]'hyb then .lt
     else .gt) = compare (natOfWindow a aOff (k + 1)) (natOfWindow b bOff (k + 1)) := by
  have hA : natOfWindow a aOff (k + 1) =
      natOfWindow a aOff k + (2 ^ 64) ^ k * (a[aOff + k]'hxa).toNat := by
    rw [natOfWindow_succ_high, limbAt_of_lt hxa]
  have hB : natOfWindow b bOff (k + 1) =
      natOfWindow b bOff k + (2 ^ 64) ^ k * (b[bOff + k]'hyb).toNat := by
    rw [natOfWindow_succ_high, limbAt_of_lt hyb]
  have hla := natOfWindow_lt a aOff k
  have hlb := natOfWindow_lt b bOff k
  rw [hA, hB]
  by_cases heq : a[aOff + k]'hxa = b[bOff + k]'hyb
  · rw [ite_eq_left heq, hrest, heq, compare_add_right]
  · rw [ite_eq_right heq]
    by_cases h1 : a[aOff + k]'hxa < b[bOff + k]'hyb
    · rw [ite_eq_left h1]
      have h1' := UInt64.lt_iff_toNat_lt.mp h1
      have hm : (2 ^ 64) ^ k * ((a[aOff + k]'hxa).toNat + 1) ≤
          (2 ^ 64) ^ k * (b[bOff + k]'hyb).toNat := Nat.mul_le_mul_left _ h1'
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact ((Nat.compare_eq_lt).mpr (by omega)).symm
    · rw [ite_eq_right h1]
      have hne : (a[aOff + k]'hxa).toNat ≠ (b[bOff + k]'hyb).toNat := fun h =>
        heq (UInt64.toNat_inj.mp h)
      have h2' : (b[bOff + k]'hyb).toNat < (a[aOff + k]'hxa).toNat := by
        have e1 := mt UInt64.lt_iff_toNat_lt.mpr h1
        omega
      have hm : (2 ^ 64) ^ k * ((b[bOff + k]'hyb).toNat + 1) ≤
          (2 ^ 64) ^ k * (a[aOff + k]'hxa).toNat := Nat.mul_le_mul_left _ h2'
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact ((Nat.compare_eq_gt).mpr (by omega)).symm

/-- **The loop of `cmpN` compares the low `k` limbs of the two windows.** -/
theorem cmpNLoop_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (hk : k ≤ n),
      cmpNLoop a aOff b bOff n ha hb k hk = compare (natOfWindow a aOff k) (natOfWindow b bOff k)
  | 0, _ => by
    rw [cmpNLoop, natOfWindow_zero, natOfWindow_zero]
    exact (Nat.compare_eq_eq.mpr rfl).symm
  | k + 1, hk => by
    rw [cmpNLoop]
    exact cmp_step_eq a aOff b bOff k (by omega) (by omega) _
      (cmpNLoop_eq a aOff b bOff n ha hb k (by omega))

/-- Equal high limbs cancel in `compare` on `natOfWindow`. -/
private theorem compare_window_succ_of_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64)
    (bOff k : Nat) (hxa : aOff + k < a.size) (hyb : bOff + k < b.size)
    (heq : a[aOff + k]'hxa = b[bOff + k]'hyb) :
    compare (natOfWindow a aOff (k + 1)) (natOfWindow b bOff (k + 1)) =
      compare (natOfWindow a aOff k) (natOfWindow b bOff k) := by
  rw [natOfWindow_succ_high, natOfWindow_succ_high, limbAt_of_lt hxa, limbAt_of_lt hyb, heq,
    compare_add_right]

/-- **The 4-limb unrolled comparison loop compares the low `k` limbs of the two windows.** -/
theorem cmpNLoop4_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (hk : k ≤ n),
      cmpNLoop4 a aOff b bOff n ha hb k hk = compare (natOfWindow a aOff k) (natOfWindow b bOff k) := by
  intro k hk
  rw [cmpNLoop4]
  by_cases h4 : 4 ≤ k
  · rw [dite_eq_left h4]
    dsimp only
    by_cases hd0 :
        (((a[aOff + (k - 1)]'(by omega) ^^^ b[bOff + (k - 1)]'(by omega)) |||
          (a[aOff + (k - 2)]'(by omega) ^^^ b[bOff + (k - 2)]'(by omega))) |||
          (a[aOff + (k - 3)]'(by omega) ^^^ b[bOff + (k - 3)]'(by omega))) |||
          (a[aOff + (k - 4)]'(by omega) ^^^ b[bOff + (k - 4)]'(by omega)) = 0
    · rw [ite_eq_left hd0, cmpNLoop4_eq a aOff b bOff n ha hb (k - 4) (by omega)]
      obtain ⟨hd1, hx0⟩ := uint64_or_eq_zero hd0
      obtain ⟨hd2, hx1⟩ := uint64_or_eq_zero hd1
      obtain ⟨hx3, hx2⟩ := uint64_or_eq_zero hd2
      have e0 := uint64_xor_eq_zero hx0
      have e1 := uint64_xor_eq_zero hx1
      have e2 := uint64_xor_eq_zero hx2
      have e3 := uint64_xor_eq_zero hx3
      have hstep3 : k = (k - 1) + 1 := by omega
      have hstep2 : k - 1 = (k - 2) + 1 := by omega
      have hstep1 : k - 2 = (k - 3) + 1 := by omega
      have hstep0 : k - 3 = (k - 4) + 1 := by omega
      conv => rhs; rw [hstep3]
      rw [compare_window_succ_of_eq a aOff b bOff (k - 1) (by omega) (by omega) e3]
      conv => rhs; rw [hstep2]
      rw [compare_window_succ_of_eq a aOff b bOff (k - 2) (by omega) (by omega) e2]
      conv => rhs; rw [hstep1]
      rw [compare_window_succ_of_eq a aOff b bOff (k - 3) (by omega) (by omega) e1]
      conv => rhs; rw [hstep0]
      rw [compare_window_succ_of_eq a aOff b bOff (k - 4) (by omega) (by omega) e0]
    · rw [ite_eq_right hd0]
      exact cmpNLoop_eq a aOff b bOff n ha hb k hk
  · rw [dite_eq_right h4]
    exact cmpNLoop_eq a aOff b bOff n ha hb k hk
termination_by k => k

/-- **`cmpN` compares the windows as numbers.** -/
theorem cmpN_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    cmpN a aOff b bOff n ha hb = compare (natOfWindow a aOff n) (natOfWindow b bOff n) := by
  cases n with
  | zero =>
    rw [cmpN, natOfWindow_zero, natOfWindow_zero]
    exact (Nat.compare_eq_eq.mpr rfl).symm
  | succ k =>
    rw [cmpN]
    exact cmp_step_eq a aOff b bOff k (by omega) (by omega) _
      (cmpNLoop4_eq a aOff b bOff (k + 1) ha hb k (by omega))

end IxMP.Mpn
