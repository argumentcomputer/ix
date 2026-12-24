import IxMP.Nat.Logic

/-!
# Bitwise operations are Lean's (`IxMP.Nat.Proof.Logic`)

`toNat_land`, `toNat_lor`, `toNat_xor`, with no side condition. Each loop builds the list
`andList`/`orList`/`xorList` of the operands' limb lists (`…Loop_toList`), and on limb lists those are
`Nat.land`/`Nat.lor`/`Nat.xor` of the values (`natOfLimbs_andList`, …), limb by limb
(`land_limb`, …, by `Nat.eq_of_testBit_eq`).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-! ## Limb lists -/

def andList : List UInt64 → List UInt64 → List UInt64
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => (x &&& y) :: andList xs ys

def orList : List UInt64 → List UInt64 → List UInt64
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ||| y) :: orList xs ys

def xorList : List UInt64 → List UInt64 → List UInt64
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ^^^ y) :: xorList xs ys

theorem land_limb (x y X Y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x + 2 ^ 64 * X) &&& (y + 2 ^ 64 * Y) = (x &&& y) + 2 ^ 64 * (X &&& Y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x &&& y), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add X hx, Nat.testBit_two_pow_mul_add Y hy,
    Nat.testBit_two_pow_mul_add (X &&& Y) (Nat.and_lt_two_pow x hy)]
  split <;> rw [Nat.testBit_and]

theorem lor_limb (x y X Y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x + 2 ^ 64 * X) ||| (y + 2 ^ 64 * Y) = (x ||| y) + 2 ^ 64 * (X ||| Y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ||| y), Nat.testBit_or,
    Nat.testBit_two_pow_mul_add X hx, Nat.testBit_two_pow_mul_add Y hy,
    Nat.testBit_two_pow_mul_add (X ||| Y) (Nat.or_lt_two_pow hx hy)]
  split <;> rw [Nat.testBit_or]

theorem xor_limb (x y X Y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x + 2 ^ 64 * X) ^^^ (y + 2 ^ 64 * Y) = (x ^^^ y) + 2 ^ 64 * (X ^^^ Y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ^^^ y), Nat.testBit_xor,
    Nat.testBit_two_pow_mul_add X hx, Nat.testBit_two_pow_mul_add Y hy,
    Nat.testBit_two_pow_mul_add (X ^^^ Y) (Nat.xor_lt_two_pow hx hy)]
  split <;> rw [Nat.testBit_xor]

theorem natOfLimbs_andList : ∀ l1 l2 : List UInt64,
    natOfLimbs (andList l1 l2) = natOfLimbs l1 &&& natOfLimbs l2
  | x :: xs, y :: ys => by
    rw [andList, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_andList xs ys,
      UInt64.toNat_and, land_limb _ _ _ _ (UInt64.toNat_lt x) (UInt64.toNat_lt y)]
  | [], _ => by rw [andList, natOfLimbs_nil, Nat.zero_and]
  | _ :: _, [] => by rw [andList, natOfLimbs_nil, Nat.and_zero]

theorem natOfLimbs_orList : ∀ l1 l2 : List UInt64,
    natOfLimbs (orList l1 l2) = natOfLimbs l1 ||| natOfLimbs l2
  | [], ys => by rw [orList, natOfLimbs_nil, Nat.zero_or]
  | x :: xs, [] => by rw [orList, natOfLimbs_nil, Nat.or_zero]
  | x :: xs, y :: ys => by
    rw [orList, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_orList xs ys,
      UInt64.toNat_or, lor_limb _ _ _ _ (UInt64.toNat_lt x) (UInt64.toNat_lt y)]

theorem natOfLimbs_xorList : ∀ l1 l2 : List UInt64,
    natOfLimbs (xorList l1 l2) = natOfLimbs l1 ^^^ natOfLimbs l2
  | [], ys => by rw [xorList, natOfLimbs_nil, Nat.zero_xor]
  | x :: xs, [] => by rw [xorList, natOfLimbs_nil, Nat.xor_zero]
  | x :: xs, y :: ys => by
    rw [xorList, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_xorList xs ys,
      UInt64.toNat_xor, xor_limb _ _ _ _ (UInt64.toNat_lt x) (UInt64.toNat_lt y)]

theorem andList_nil_right : ∀ l : List UInt64, andList l [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem orList_nil_right : ∀ l : List UInt64, orList l [] = l
  | [] => rfl
  | _ :: _ => rfl

theorem xorList_nil_right : ∀ l : List UInt64, xorList l [] = l
  | [] => rfl
  | _ :: _ => rfl

theorem drop_cons (a : Array UInt64) (i : Nat) (h : i < a.size) :
    a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact h), Array.getElem_toList]

theorem drop_nil (a : Array UInt64) (i : Nat) (h : ¬ i < a.size) : a.toList.drop i = [] :=
  List.drop_of_length_le (by rw [Array.length_toList]; omega)

/-! ## The loops -/

private theorem andLoop_toList_aux (a b : Array UInt64) : ∀ (k : Nat) (dst : Array UInt64) (i : Nat),
    a.size - i = k →
    (andLoop dst a b i).toList = dst.toList ++ andList (a.toList.drop i) (b.toList.drop i)
  | 0, dst, i, hk => by
    have hi : ¬ i < a.size := by omega
    rw [andLoop, dite_eq_right hi, drop_nil a i hi, andList, List.append_nil]
  | k + 1, dst, i, hk => by
    have hi : i < a.size := by omega
    rw [andLoop, dite_eq_left hi]
    by_cases hb : i < b.size
    · rw [dite_eq_left hb]
      dsimp only
      rw [andLoop_toList_aux a b k _ (i + 1) (by omega), Array.toList_push, List.append_assoc,
        drop_cons a i hi, drop_cons b i hb, andList]
      rfl
    · rw [dite_eq_right hb, drop_nil b i hb, andList_nil_right, List.append_nil]

theorem andLoop_toList (dst a b : Array UInt64) (i : Nat) :
    (andLoop dst a b i).toList = dst.toList ++ andList (a.toList.drop i) (b.toList.drop i) :=
  andLoop_toList_aux a b (a.size - i) dst i rfl

private theorem orLoop_toList_aux (a b : Array UInt64) : ∀ (k : Nat) (dst : Array UInt64) (i : Nat),
    max a.size b.size - i = k →
    (orLoop dst a b i).toList = dst.toList ++ orList (a.toList.drop i) (b.toList.drop i)
  | 0, dst, i, hk => by
    have hi : ¬ i < a.size := by omega
    have hb : ¬ i < b.size := by omega
    unfold orLoop; rw [orLoopN, dite_eq_right (show ¬ i < max a.size b.size by omega),
      drop_nil a i hi, drop_nil b i hb, orList, List.append_nil]
  | k + 1, dst, i, hk => by
    unfold orLoop; rw [orLoopN, dite_eq_left (show i < max a.size b.size by omega)]
    by_cases hi : i < a.size
    · rw [dite_eq_left hi]
      by_cases hb : i < b.size
      · rw [dite_eq_left hb]
        dsimp only
        rw [← orLoop, orLoop_toList_aux a b k _ (i + 1) (by omega), Array.toList_push, List.append_assoc,
          drop_cons a i hi, drop_cons b i hb, orList]
        rfl
      · rw [dite_eq_right hb, ← orLoop, orLoop_toList_aux a b k _ (i + 1) (by omega), Array.toList_push,
          List.append_assoc, drop_cons a i hi, drop_nil b i hb, drop_nil b (i + 1) (by omega),
          orList_nil_right, orList_nil_right]
        rfl
    · have hb : i < b.size := by omega
      rw [dite_eq_right hi, dite_eq_left hb, ← orLoop, orLoop_toList_aux a b k _ (i + 1) (by omega),
        Array.toList_push, List.append_assoc, drop_nil a i hi, drop_nil a (i + 1) (by omega),
        drop_cons b i hb, orList, orList]
      rfl

theorem orLoop_toList (dst a b : Array UInt64) (i : Nat) :
    (orLoop dst a b i).toList = dst.toList ++ orList (a.toList.drop i) (b.toList.drop i) :=
  orLoop_toList_aux a b (max a.size b.size - i) dst i rfl

private theorem xorLoop_toList_aux (a b : Array UInt64) : ∀ (k : Nat) (dst : Array UInt64) (i : Nat),
    max a.size b.size - i = k →
    (xorLoop dst a b i).toList = dst.toList ++ xorList (a.toList.drop i) (b.toList.drop i)
  | 0, dst, i, hk => by
    have hi : ¬ i < a.size := by omega
    have hb : ¬ i < b.size := by omega
    unfold xorLoop; rw [xorLoopN, dite_eq_right (show ¬ i < max a.size b.size by omega),
      drop_nil a i hi, drop_nil b i hb, xorList, List.append_nil]
  | k + 1, dst, i, hk => by
    unfold xorLoop; rw [xorLoopN, dite_eq_left (show i < max a.size b.size by omega)]
    by_cases hi : i < a.size
    · rw [dite_eq_left hi]
      by_cases hb : i < b.size
      · rw [dite_eq_left hb]
        dsimp only
        rw [← xorLoop, xorLoop_toList_aux a b k _ (i + 1) (by omega), Array.toList_push, List.append_assoc,
          drop_cons a i hi, drop_cons b i hb, xorList]
        rfl
      · rw [dite_eq_right hb, ← xorLoop, xorLoop_toList_aux a b k _ (i + 1) (by omega), Array.toList_push,
          List.append_assoc, drop_cons a i hi, drop_nil b i hb, drop_nil b (i + 1) (by omega),
          xorList_nil_right, xorList_nil_right]
        rfl
    · have hb : i < b.size := by omega
      rw [dite_eq_right hi, dite_eq_left hb, ← xorLoop, xorLoop_toList_aux a b k _ (i + 1) (by omega),
        Array.toList_push, List.append_assoc, drop_nil a i hi, drop_nil a (i + 1) (by omega),
        drop_cons b i hb, xorList, xorList]
      rfl

theorem xorLoop_toList (dst a b : Array UInt64) (i : Nat) :
    (xorLoop dst a b i).toList = dst.toList ++ xorList (a.toList.drop i) (b.toList.drop i) :=
  xorLoop_toList_aux a b (max a.size b.size - i) dst i rfl

/-! ## The operations -/

theorem toList_emptyWithCapacity (n : Nat) : (Array.emptyWithCapacity n : Array UInt64).toList = [] :=
  rfl

/-- **`land` is `Nat.land`.** -/
theorem toNat_land (x y : Natural) : (land x y).toNat = x.toNat &&& y.toNat := by
  unfold land
  rw [toNat_ofLimbs, andLoop_toList, List.drop_zero, List.drop_zero, toList_emptyWithCapacity,
    List.nil_append, natOfLimbs_andList]
  rfl

/-- **`lor` is `Nat.lor`.** -/
theorem toNat_lor (x y : Natural) : (lor x y).toNat = x.toNat ||| y.toNat := by
  unfold lor
  rw [toNat_ofLimbs, orLoop_toList, List.drop_zero, List.drop_zero, toList_emptyWithCapacity,
    List.nil_append, natOfLimbs_orList]
  rfl

/-- **`xor` is `Nat.xor`.** -/
theorem toNat_xor (x y : Natural) : (xor x y).toNat = x.toNat ^^^ y.toNat := by
  unfold xor
  rw [toNat_ofLimbs, xorLoop_toList, List.drop_zero, List.drop_zero, toList_emptyWithCapacity,
    List.nil_append, natOfLimbs_xorList]
  rfl

end IxMP.Natural
