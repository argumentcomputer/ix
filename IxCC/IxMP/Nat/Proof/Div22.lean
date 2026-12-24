import IxMP.Mpn.Proof.Limb
import IxMP.Mpn.Proof.MulLimb
import IxMP.Spec.Check

/-!
# The check of the two-limb division (`IxMP.Nat.Proof.Div22`)

Word facts for `IxMP.Natural.div22` and `mod22`, for any estimate `q` (nothing here is about
`est22`):

* `check22`: with the product `q y` as three words and `r = x - q y` modulo `2^128`,
  `q y + r = x + 2^128 o` for the overflow word `o = p2 + k + b1` (which does not wrap: `p2 + k` is the
  top word of a 64 by 128 bit product, at most `2^64 - 2`);
* `lt22`: a borrow out of the two-word `r - y` means `r < y`;
* `carry22`: a carry out of the two-word `r + y` means `r + y = s + 2^128`;
* `divMod_of_check`, `divMod_of_check1`: an accepted candidate is Lean's quotient and remainder.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem zero_word_le_one : (0 : UInt64).toNat ≤ 1 := by
  rw [UInt64.toNat_zero]
  omega

/-- **The product and difference of the two-limb check.** -/
theorem check22 {q x1 x0 y1 y0 p0 c0 m1 p2 p1 k r0 b0 r1 b1 : UInt64}
    (hp0 : IxMP.Word.mulWideLo q y0 = p0) (hc0 : IxMP.Word.mulWideHi q y0 = c0)
    (hm1 : IxMP.Word.mulWideLo q y1 = m1) (hp2 : IxMP.Word.mulWideHi q y1 = p2)
    (hp1 : IxMP.Word.addCarryLo m1 c0 0 = p1) (hk : IxMP.Word.addCarryOut m1 c0 0 = k)
    (hr0 : IxMP.Word.subBorrowLo x0 p0 0 = r0) (hb0 : IxMP.Word.subBorrowOut x0 p0 0 = b0)
    (hr1 : IxMP.Word.subBorrowLo x1 p1 b0 = r1) (hb1 : IxMP.Word.subBorrowOut x1 p1 b0 = b1) :
    q.toNat * (y0.toNat + 2 ^ 64 * y1.toNat) + (r0.toNat + 2 ^ 64 * r1.toNat) =
      x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * (p2 + k + b1).toNat := by
  have e0 := IxMP.Word.mulWide_spec q y0
  have e1 := IxMP.Word.mulWide_spec q y1
  rw [hp0, hc0] at e0
  rw [hm1, hp2] at e1
  obtain ⟨e2, hk1⟩ := Mpn.addCarry_limb m1 c0 0 zero_word_le_one
  rw [hp1, hk] at e2
  rw [hk] at hk1
  obtain ⟨e3, hb01⟩ := Mpn.subBorrow_limb x0 p0 0 zero_word_le_one
  rw [hr0, hb0] at e3
  rw [hb0] at hb01
  obtain ⟨e4, hb11⟩ := Mpn.subBorrow_limb x1 p1 b0 hb01
  rw [hr1, hb1] at e4
  rw [hb1] at hb11
  have l0 := Mpn.mulWide_le q y0
  have l1 := Mpn.mulWide_le q y1
  have w1 := UInt64.toNat_lt m1
  have w2 := UInt64.toNat_lt c0
  have w3 := UInt64.toNat_lt p0
  have w4 := UInt64.toNat_lt p1
  have w5 := UInt64.toNat_lt p2
  have w6 := UInt64.toNat_lt x0
  have w7 := UInt64.toNat_lt x1
  have w8 := UInt64.toNat_lt r0
  have w9 := UInt64.toNat_lt r1
  rw [UInt64.toNat_zero] at e2 e3
  have hpk : p2.toNat + k.toNat ≤ 2 ^ 64 - 2 := by omega
  have ho : (p2 + k + b1).toNat = p2.toNat + k.toNat + b1.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]
    omega
  rw [ho, Nat.mul_add q.toNat y0.toNat (2 ^ 64 * y1.toNat),
    Nat.mul_left_comm q.toNat (2 ^ 64) y1.toNat]
  omega

/-- **A borrow out of `r - y` (two words) means `r < y`.** -/
theorem lt22 {r1 r0 y1 y0 : UInt64}
    (h : IxMP.Word.subBorrowOut r1 y1 (IxMP.Word.subBorrowOut r0 y0 0) = 1) :
    r0.toNat + 2 ^ 64 * r1.toNat < y0.toNat + 2 ^ 64 * y1.toNat := by
  obtain ⟨e0, h0⟩ := Mpn.subBorrow_limb r0 y0 0 zero_word_le_one
  obtain ⟨e1, _⟩ := Mpn.subBorrow_limb r1 y1 _ h0
  rw [h, UInt64.toNat_one] at e1
  rw [UInt64.toNat_zero] at e0
  have w0 := UInt64.toNat_lt (IxMP.Word.subBorrowLo r0 y0 0)
  have w1 := UInt64.toNat_lt (IxMP.Word.subBorrowLo r1 y1 (IxMP.Word.subBorrowOut r0 y0 0))
  omega

/-- **A carry out of `r + y` (two words)**: the two low words of the sum are `r + y - 2^128`. -/
theorem carry22 {r1 r0 y1 y0 : UInt64}
    (h : IxMP.Word.addCarryOut r1 y1 (IxMP.Word.addCarryOut r0 y0 0) = 1) :
    (IxMP.Word.addCarryLo r0 y0 0).toNat +
        2 ^ 64 * (IxMP.Word.addCarryLo r1 y1 (IxMP.Word.addCarryOut r0 y0 0)).toNat + 2 ^ 128 =
      r0.toNat + 2 ^ 64 * r1.toNat + (y0.toNat + 2 ^ 64 * y1.toNat) := by
  obtain ⟨e0, h0⟩ := Mpn.addCarry_limb r0 y0 0 zero_word_le_one
  obtain ⟨e1, _⟩ := Mpn.addCarry_limb r1 y1 _ h0
  rw [h, UInt64.toNat_one] at e1
  rw [UInt64.toNat_zero] at e0
  omega

/-- **An accepted candidate** (`Q Y + R = X`, `R < Y`) is Lean's quotient and remainder. -/
theorem divMod_of_check (Q Y R X : Nat) (e : Q * Y + R = X) (h : R < Y) :
    Q = X / Y ∧ R = X % Y :=
  divModOk_iff.mp (Or.inr ⟨by omega, e, h⟩)

/-- **The candidate one too large** (`Q Y + R = X + 2^128` with `R < 2^128`, and `S + 2^128 = R + Y`):
`Q ≥ 1`, and `Q - 1`, `S` are Lean's quotient and remainder. -/
theorem divMod_of_check1 (Q Y R X S : Nat) (e : Q * Y + R = X + 2 ^ 128) (hR : R < 2 ^ 128)
    (hS : S + 2 ^ 128 = R + Y) : 1 ≤ Q ∧ Q - 1 = X / Y ∧ S = X % Y := by
  have hQ : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h, Nat.zero_mul] at e
      omega
    · exact h
  have hm : (Q - 1) * Y + Y = Q * Y := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hQ]
  exact ⟨hQ, divMod_of_check (Q - 1) Y S X (by omega) (by omega)⟩

/-- `q - 1` on words, for `q ≠ 0`. -/
theorem toNat_word_sub_one (q : UInt64) (h : 1 ≤ q.toNat) : (q - 1).toNat = q.toNat - 1 := by
  rw [Mpn.u64_toNat_sub, UInt64.toNat_one]
  have := UInt64.toNat_lt q
  omega

end IxMP.Natural
