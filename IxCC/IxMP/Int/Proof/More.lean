import IxMP.Int.More
import IxMP.Int.Proof.Div
import IxMP.Nat.Proof.Gcd
import IxMP.Nat.Proof.Decimal
import IxMP.Nat.Proof.Bits

/-!
# The rest of the `Int` table is Lean's (`IxMP.Int.Proof.More`)

`toInt_sign`, `toInt_not`, `toInt_shiftRight`, `toInt_shiftLeft`, `toNat_gcd`, `toNat_lcm`,
`toNat?_eq`, `toDecimalChars_eq`, `toDecimal_eq_repr`, `toInt_divExact`: each equal to Lean's `Int`
function, no side condition (`divExact`: Lean's hypothesis `y ∣ x` only to state `Int.divExact`).
-/

set_option autoImplicit false

namespace IxMP.Integer

open IxMP.Spec

/-- A positive magnitude is a successor. -/
theorem exists_succ_of_pos {m : Nat} (h : 0 < m) : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩

/-- A negative integer is `Int.negSucc` of its magnitude less one. -/
theorem neg_natCast_succ (k : Nat) : (-(((k + 1 : Nat)) : Int)) = Int.negSucc k := rfl

/-- **`sign`** is `Int.sign`. -/
theorem toInt_sign (x : Integer) : (sign x).toInt = x.toInt.sign := by
  unfold sign
  by_cases h : x.mag.limbs.size = 0
  · rw [ite_eq_left h, toInt_of_size_zero x h]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := exists_succ_of_pos (pos_of_size_ne x.mag h)
    rw [toInt_def x, hk]
    cases x.isNeg
    · rw [ite_eq_right Bool.false_ne_true, toInt_ofNat, signed_false]
      rfl
    · rw [ite_eq_left rfl, toInt_negSucc, signed_true, neg_natCast_succ]
      rfl

/-- **`not`** is `Int.not` (`~~~`). -/
theorem toInt_not (x : Integer) : (not x).toInt = ~~~x.toInt := by
  unfold not
  rw [toInt_def x]
  cases hs : x.isNeg
  · rw [ite_eq_right Bool.false_ne_true, toInt_mk', toNat_succN, signed_true, signed_false]
    rfl
  · rw [ite_eq_left rfl, toInt_ofNatural, Natural.toNat_pred]
    obtain ⟨k, hk⟩ := exists_succ_of_pos (pos_of_isNeg hs)
    rw [hk, signed_true, neg_natCast_succ, Nat.add_sub_cancel]
    rfl

/-- **`shiftRight`** is `Int.shiftRight` (`>>>`). -/
theorem toInt_shiftRight (x : Integer) (s : Nat) : (shiftRight x s).toInt = x.toInt >>> s := by
  unfold shiftRight
  rw [toInt_def x]
  cases hs : x.isNeg
  · rw [ite_eq_right Bool.false_ne_true, toInt_ofNatural, Natural.toNat_shiftRight, signed_false,
      ← Nat.shiftRight_eq_div_pow]
    rfl
  · rw [ite_eq_left rfl, toInt_mk', toNat_succN, Natural.toNat_shiftRight, Natural.toNat_pred]
    obtain ⟨k, hk⟩ := exists_succ_of_pos (pos_of_isNeg hs)
    rw [hk, signed_true, signed_true, neg_natCast_succ, Nat.add_sub_cancel, neg_natCast_succ,
      ← Nat.shiftRight_eq_div_pow]
    rfl

/-- **`shiftLeft`** is `Int.shiftLeft` (`<<<`). -/
theorem toInt_shiftLeft (x : Integer) (s : Nat) : (shiftLeft x s).toInt = x.toInt <<< s := by
  unfold shiftLeft
  rw [toInt_mk', Natural.toNat_shiftLeft, toInt_def x]
  cases hs : x.isNeg
  · rw [signed_false, signed_false, ← Nat.shiftLeft_eq]
    rfl
  · obtain ⟨k, hk⟩ := exists_succ_of_pos (pos_of_isNeg hs)
    have hp : 0 < (k + 1) * 2 ^ s := Nat.mul_pos (Nat.succ_pos k) (Nat.two_pow_pos s)
    obtain ⟨u, hu⟩ := exists_succ_of_pos hp
    rw [hk, signed_true, signed_true, neg_natCast_succ, hu, neg_natCast_succ]
    show Int.negSucc u = Int.negSucc (((k + 1) <<< s) - 1)
    rw [Nat.shiftLeft_eq, hu, Nat.add_sub_cancel]

/-- **`gcd`** is `Int.gcd`. -/
theorem toNat_gcd (x y : Integer) : (gcd x y).toNat = Int.gcd x.toInt y.toInt := by
  unfold gcd
  rw [Natural.toNat_gcd, ← natAbs_toInt x, ← natAbs_toInt y]
  rfl

/-- **`lcm`** is `Int.lcm`. -/
theorem toNat_lcm (x y : Integer) : (lcm x y).toNat = Int.lcm x.toInt y.toInt := by
  unfold lcm
  rw [Natural.toNat_div, Natural.toNat_mulFast, Natural.toNat_gcd, ← natAbs_toInt x,
    ← natAbs_toInt y]
  rfl

/-- **`Int.toNat?`** through `nonneg` and `toNatural` (no executable `Option Natural`: see `IxMP.Int.More`). -/
theorem toNat?_eq (x : Integer) :
    x.toInt.toNat? = if nonneg x then some (toNatural x).toNat else none := by
  unfold nonneg toNatural
  rw [toInt_def x]
  cases hs : x.isNeg
  · show (signed false x.mag.toNat).toNat? = if (!false) = true then some x.mag.toNat else none
    rfl
  · obtain ⟨k, hk⟩ := exists_succ_of_pos (pos_of_isNeg hs)
    rw [hk, signed_true, neg_natCast_succ]
    rfl

/-- **The decimal characters** are those of `Int.repr`. -/
theorem toDecimalChars_eq (x : Integer) :
    toDecimalChars x = (if x.toInt < 0 then ['-'] else []) ++ Nat.toDigits 10 x.toInt.natAbs := by
  unfold toDecimalChars
  rw [natAbs_toInt]
  cases hs : x.isNeg
  · have : ¬ x.toInt < 0 := fun h => Bool.false_ne_true (hs ▸ (isNeg_iff x).mpr h)
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right this, Natural.toDecimalChars_eq]
    rfl
  · have : x.toInt < 0 := (isNeg_iff x).mp hs
    rw [ite_eq_left rfl, ite_eq_left this, Natural.toDecimalChars_eq]
    rfl

/-- **Decimal printing** is `Int.repr`. -/
theorem toDecimal_eq_repr (x : Integer) : toDecimal x = x.toInt.repr := by
  unfold toDecimal toDecimalChars
  rw [toInt_def x]
  cases hs : x.isNeg
  · rw [ite_eq_right Bool.false_ne_true, signed_false, Natural.toDecimalChars_eq]
    rfl
  · rw [ite_eq_left rfl]
    obtain ⟨k, hk⟩ := exists_succ_of_pos (pos_of_isNeg hs)
    rw [signed_true, hk, neg_natCast_succ, Natural.toDecimalChars_eq, hk]
    show String.ofList ('-' :: Nat.toDigits 10 (k + 1)) = "-" ++ Nat.repr (k + 1)
    rw [String.ofList_cons]
    rfl

/-- **`divExact`** is `Int.divExact` (given Lean's hypothesis `y ∣ x`). -/
theorem toInt_divExact (x y : Integer) (h : y.toInt ∣ x.toInt) :
    (divExact x y).toInt = x.toInt.divExact y.toInt h := by
  unfold divExact
  rw [toInt_ediv, Int.divExact_eq_ediv]

end IxMP.Integer
