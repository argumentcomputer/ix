import IxMP.Spec.Word
import IxMP.Spec.Limbs
import IxMP.Spec.Arith

/-!
# The word layer (`IxMP.Word`)

The 64-bit limb functions IxMP's kernels are written with. Each returns **one word** and is
written in Lean's own `UInt64` operations (add, subtract, multiply, shifts, `&&&`, `<`, `≤`), so
that it runs on the compiler's certified route as it stands, with full 64-bit limbs:

* no pair results (a pair holding a full limb is a tagged cell there unless it is optimised away);
* no `UInt64.toNat` of a full limb, no `==` on limbs, no `Nat` literal at or above `2^63`;
* every value that passes through a branch is a small number (a carry, a shift amount).

These are the rules lane S measured (`notes/slice.md`, R1 to R4). The limb primitives of
`IxCC.BigNat.LimbOps` are not used: on the certified route they are not primitives and run their
`Nat` bodies, which stop with `natOverflow`.

| function | meaning (`IxMP.Spec.WordFn.sem`) | method |
|---|---|---|
| `addCarryLo a b c` | `(a + b + carryOf c) % 2^64` | `a + b + carryBit c` |
| `addCarryOut a b c` | `(a + b + carryOf c) / 2^64` | two compares |
| `subBorrowLo a b c` | `(2^64 + a - (b + carryOf c)) % 2^64` | `a - b - carryBit c` |
| `subBorrowOut a b c` | `1` if `a < b + carryOf c` else `0` | two compares |
| `mulWideLo a b` | `a * b % 2^64` | `a * b` |
| `mulWideHi a b` | `a * b / 2^64` | four 32 × 32 products |
| `divWideQ hi lo d h` | `(hi * 2^64 + lo) / d`, `h : hi < d` | binary long division, 64 steps |
| `divWideR hi lo d h` | `(hi * 2^64 + lo) % d` | the same |
| `clz x` | `64` for `0`, else `63 - Nat.log2 x` | six-step binary search |

Each has its theorem against `WordFn.sem` (`addCarryLo_sem`, …), and the pairs have the
identities kernel proofs use (`addCarry_spec`, `subBorrow_spec`, `mulWide_spec`, `divWide_spec`).
The equalities with `IxCC.BigNat.LimbOps` and with the compiler's limb-component operations are in
`IxMP.Bridge.LimbOps`. Several functions are slow (division takes 64 steps); a pinned primitive
(lane W) replaces the body with one instruction without changing any statement here.

This module imports nothing beyond Lean's prelude `Init` and `IxMP.Spec`.
-/

set_option autoImplicit false

namespace IxMP.Word

open IxMP.Spec

/-! ## Facts about `UInt64` operations, as naturals -/

theorem toNat_shr (x k : UInt64) (hk : k.toNat < 64) : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

theorem toNat_shl (x k : UInt64) (hk : k.toNat < 64) :
    (x <<< k).toNat = x.toNat * 2 ^ k.toNat % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]

/-- A selected `1` or `0`, when the comparison holds. -/
theorem sel_lt_pos {x y : UInt64} (h : x.toNat < y.toNat) :
    (if x < y then (1 : UInt64) else 0) = 1 := ite_eq_left h

theorem sel_lt_neg {x y : UInt64} (h : ¬ x.toNat < y.toNat) :
    (if x < y then (1 : UInt64) else 0) = 0 := ite_eq_right h

theorem sel_le_pos {x y : UInt64} (h : x.toNat ≤ y.toNat) :
    (if x ≤ y then (1 : UInt64) else 0) = 1 := ite_eq_left h

theorem sel_le_neg {x y : UInt64} (h : ¬ x.toNat ≤ y.toNat) :
    (if x ≤ y then (1 : UInt64) else 0) = 0 := ite_eq_right h

/-! ## Carries -/

/-- The carry a word stands for, as a `0`/`1` word: `0` for zero, `1` otherwise. -/
@[inline] def carryBit (c : UInt64) : UInt64 := if c < 1 then 0 else 1

theorem carryBit_toNat (c : UInt64) : (carryBit c).toNat = carryOf c.toNat := by
  unfold carryBit carryOf
  by_cases h : c.toNat = 0
  · have hc : c < 1 := by
      show c.toNat < (1 : UInt64).toNat
      rw [UInt64.toNat_one]
      omega
    rw [ite_eq_left hc, ite_eq_left h, UInt64.toNat_zero]
  · have hc : ¬ c < 1 := by
      show ¬ c.toNat < (1 : UInt64).toNat
      rw [UInt64.toNat_one]
      omega
    rw [ite_eq_right hc, ite_eq_right h, UInt64.toNat_one]

/-! ## Addition with carry -/

/-- **The low word of `a + b + c`**, the carry in `c` counting as `carryOf c`. -/
def addCarryLo (a b c : UInt64) : UInt64 := a + b + carryBit c

/-- **The carry out of `a + b + c`**, `0` or `1`. -/
def addCarryOut (a b c : UInt64) : UInt64 :=
  let s := a + b
  let r := s + carryBit c
  (if s < a then 1 else 0) + (if r < s then 1 else 0)

/-- **Sum and carry**: the low word and the carry out are the whole sum. -/
theorem addCarry_spec (a b c : UInt64) :
    (addCarryLo a b c).toNat + (addCarryOut a b c).toNat * 2 ^ 64 =
      a.toNat + b.toNat + carryOf c.toNat := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hk := carryBit_toNat c
  have hk1 := carryOf_le_one c.toNat
  have hs : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have hr : (a + b + carryBit c).toNat = ((a + b).toNat + (carryBit c).toNat) % 2 ^ 64 :=
    UInt64.toNat_add _ _
  simp only [addCarryLo, addCarryOut]
  by_cases c1 : (a + b).toNat < a.toNat <;>
  by_cases c2 : (a + b + carryBit c).toNat < (a + b).toNat <;>
  first
  | rw [sel_lt_pos c1, sel_lt_pos c2]
  | rw [sel_lt_pos c1, sel_lt_neg c2]
  | rw [sel_lt_neg c1, sel_lt_pos c2]
  | rw [sel_lt_neg c1, sel_lt_neg c2]
  all_goals
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega

theorem addCarryOut_le_one (a b c : UInt64) : (addCarryOut a b c).toNat ≤ 1 := by
  have h := addCarry_spec a b c
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  omega

theorem addCarryLo_toNat (a b c : UInt64) :
    (addCarryLo a b c).toNat = (a.toNat + b.toNat + carryOf c.toNat) % 2 ^ 64 := by
  have h := addCarry_spec a b c
  have hl := UInt64.toNat_lt (addCarryLo a b c)
  omega

theorem addCarryOut_toNat (a b c : UInt64) :
    (addCarryOut a b c).toNat = (a.toNat + b.toNat + carryOf c.toNat) / 2 ^ 64 := by
  have h := addCarry_spec a b c
  have hl := UInt64.toNat_lt (addCarryLo a b c)
  omega

theorem addCarryLo_sem (a b c : UInt64) :
    WordFn.addCarryLo.sem [a.toNat, b.toNat, c.toNat] = some (addCarryLo a b c).toNat := by
  rw [addCarryLo_toNat]
  rfl

theorem addCarryOut_sem (a b c : UInt64) :
    WordFn.addCarryOut.sem [a.toNat, b.toNat, c.toNat] = some (addCarryOut a b c).toNat := by
  rw [addCarryOut_toNat]
  rfl

/-! ## Subtraction with borrow -/

/-- **The low word of `a - b - c`** (modulo `2^64`), the borrow in `c` counting as `carryOf c`. -/
def subBorrowLo (a b c : UInt64) : UInt64 := a - b - carryBit c

/-- **The borrow out of `a - b - c`**, `0` or `1`. -/
def subBorrowOut (a b c : UInt64) : UInt64 :=
  let d := a - b
  (if a < b then 1 else 0) + (if d < carryBit c then 1 else 0)

/-- **Difference and borrow**: the low word plus the subtrahend and the borrow in is the minuend
plus the borrow out. -/
theorem subBorrow_spec (a b c : UInt64) :
    (subBorrowLo a b c).toNat + b.toNat + carryOf c.toNat =
      a.toNat + (subBorrowOut a b c).toNat * 2 ^ 64 := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hk := carryBit_toNat c
  have hk1 := carryOf_le_one c.toNat
  have hd : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := UInt64.toNat_sub a b
  have hr : (a - b - carryBit c).toNat = (2 ^ 64 - (carryBit c).toNat + (a - b).toNat) % 2 ^ 64 :=
    UInt64.toNat_sub _ _
  simp only [subBorrowLo, subBorrowOut]
  by_cases c1 : a.toNat < b.toNat <;>
  by_cases c2 : (a - b).toNat < (carryBit c).toNat <;>
  first
  | rw [sel_lt_pos c1, sel_lt_pos c2]
  | rw [sel_lt_pos c1, sel_lt_neg c2]
  | rw [sel_lt_neg c1, sel_lt_pos c2]
  | rw [sel_lt_neg c1, sel_lt_neg c2]
  all_goals
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega

theorem subBorrowOut_toNat (a b c : UInt64) :
    (subBorrowOut a b c).toNat = if a.toNat < b.toNat + carryOf c.toNat then 1 else 0 := by
  have h := subBorrow_spec a b c
  have hl := UInt64.toNat_lt (subBorrowLo a b c)
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  split <;> omega

theorem subBorrowLo_toNat (a b c : UInt64) :
    (subBorrowLo a b c).toNat = (2 ^ 64 + a.toNat - (b.toNat + carryOf c.toNat)) % 2 ^ 64 := by
  have h := subBorrow_spec a b c
  have ho := subBorrowOut_toNat a b c
  have hl := UInt64.toNat_lt (subBorrowLo a b c)
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  split at ho <;> omega

theorem subBorrowLo_sem (a b c : UInt64) :
    WordFn.subBorrowLo.sem [a.toNat, b.toNat, c.toNat] = some (subBorrowLo a b c).toNat := by
  rw [subBorrowLo_toNat]
  rfl

theorem subBorrowOut_sem (a b c : UInt64) :
    WordFn.subBorrowOut.sem [a.toNat, b.toNat, c.toNat] = some (subBorrowOut a b c).toNat := by
  rw [subBorrowOut_toNat]
  rfl

/-! ## Pin equations of the carry components (added by lane W, stage W-b)

Each statement is written term for term as the compiler's word-entry check reads it
(`IxCC.Src.Table.statementWordEqnType`: applied `Nat.*` constants, raw `nat_lit` numbers, the words
as `UInt64.ofNat` of naturals, the carry in as `Nat.sub 1 (Nat.sub 1 (c % 2^64))`), and
`ix compile` finds each by its name. Do not restate them in notation: the match is syntactic. -/

private theorem carryOf_eq_sub (n : Nat) : carryOf n = 1 - (1 - n) := by
  unfold carryOf
  split <;> omega

/-- **The pin equation of `addCarryLo`** (lane W, stage W-b). -/
theorem addCarryLo_eqn (x y c : Nat) :
    addCarryLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
      UInt64.ofNat (Nat.mod (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
        (Nat.mod y (nat_lit 18446744073709551616))) (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
          (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616)) := by
  show addCarryLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat ((x % 2 ^ 64 + y % 2 ^ 64 + (1 - (1 - c % 2 ^ 64))) % 2 ^ 64)
  apply UInt64.toNat_inj.mp
  rw [addCarryLo_toNat]
  simp only [uint64_toNat_ofNat]
  rw [carryOf_eq_sub, Nat.mod_mod]

/-- **The pin equation of `addCarryOut`** (lane W, stage W-b). -/
theorem addCarryOut_eqn (x y c : Nat) :
    addCarryOut (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
      UInt64.ofNat (Nat.div (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
        (Nat.mod y (nat_lit 18446744073709551616))) (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
          (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616)) := by
  show addCarryOut (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat ((x % 2 ^ 64 + y % 2 ^ 64 + (1 - (1 - c % 2 ^ 64))) / 2 ^ 64)
  apply UInt64.toNat_inj.mp
  rw [addCarryOut_toNat]
  simp only [uint64_toNat_ofNat]
  rw [carryOf_eq_sub]
  have hx := Nat.mod_lt x (show 0 < 2 ^ 64 by decide)
  have hy := Nat.mod_lt y (show 0 < 2 ^ 64 by decide)
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **The pin equation of `subBorrowLo`** (lane W, stage W-b). -/
theorem subBorrowLo_eqn (x y c : Nat) :
    subBorrowLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
      UInt64.ofNat (Nat.mod (Nat.sub (Nat.add (nat_lit 18446744073709551616)
        (Nat.mod x (nat_lit 18446744073709551616))) (Nat.add (Nat.mod y (nat_lit 18446744073709551616))
          (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1) (Nat.mod c (nat_lit 18446744073709551616))))))
        (nat_lit 18446744073709551616)) := by
  show subBorrowLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat ((2 ^ 64 + x % 2 ^ 64 - (y % 2 ^ 64 + (1 - (1 - c % 2 ^ 64)))) % 2 ^ 64)
  apply UInt64.toNat_inj.mp
  rw [subBorrowLo_toNat]
  simp only [uint64_toNat_ofNat]
  rw [carryOf_eq_sub, Nat.mod_mod]

/-- **The pin equation of `subBorrowOut`** (lane W, stage W-b). -/
theorem subBorrowOut_eqn (x y c : Nat) :
    subBorrowOut (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
      UInt64.ofNat (Nat.sub (nat_lit 1) (Nat.div (Nat.sub (Nat.add (nat_lit 18446744073709551616)
        (Nat.mod x (nat_lit 18446744073709551616))) (Nat.add (Nat.mod y (nat_lit 18446744073709551616))
          (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1) (Nat.mod c (nat_lit 18446744073709551616))))))
        (nat_lit 18446744073709551616))) := by
  show subBorrowOut (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat (1 - (2 ^ 64 + x % 2 ^ 64 - (y % 2 ^ 64 + (1 - (1 - c % 2 ^ 64)))) / 2 ^ 64)
  apply UInt64.toNat_inj.mp
  rw [subBorrowOut_toNat]
  simp only [uint64_toNat_ofNat]
  rw [carryOf_eq_sub]
  have hx := Nat.mod_lt x (show 0 < 2 ^ 64 by decide)
  have hy := Nat.mod_lt y (show 0 < 2 ^ 64 by decide)
  split <;> omega

/-! ## The 64 × 64 → 128 product -/

/-- The low half of a word, `x % 2^32`. -/
@[inline] def lo32 (x : UInt64) : UInt64 := (x <<< 32) >>> 32

/-- The high half of a word, `x / 2^32`. -/
@[inline] def hi32 (x : UInt64) : UInt64 := x >>> 32

theorem hi32_toNat (x : UInt64) : (hi32 x).toNat = x.toNat / 2 ^ 32 := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold hi32
  rw [toNat_shr x 32 (by decide), h32]

theorem lo32_toNat (x : UInt64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hx := UInt64.toNat_lt x
  unfold lo32
  rw [toNat_shr _ 32 (by decide), toNat_shl x 32 (by decide), h32]
  omega

/-- A product of two half-words is exact. -/
theorem toNat_mul_half (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]
  have h := Nat.mul_lt_mul_of_lt_of_lt hx hy
  exact Nat.mod_eq_of_lt (by omega)

/-- **The low word of `a * b`.** -/
def mulWideLo (a b : UInt64) : UInt64 := a * b

/-- **The high word of `a * b`**, from four products of half-words. -/
def mulWideHi (a b : UInt64) : UInt64 :=
  let p00 := lo32 a * lo32 b
  let p01 := lo32 a * hi32 b
  let p10 := hi32 a * lo32 b
  let p11 := hi32 a * hi32 b
  let mid := hi32 p00 + lo32 p01 + lo32 p10
  p11 + hi32 p01 + hi32 p10 + hi32 mid

/-- The schoolbook expansion of a product of two-digit numbers. -/
theorem mul_expand (A0 A1 B0 B1 K : Nat) :
    (A0 + K * A1) * (B0 + K * B1) =
      A0 * B0 + K * (A0 * B1) + K * (A1 * B0) + K * K * (A1 * B1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm A0 K B1, Nat.mul_assoc K A1 B0,
    Nat.mul_assoc K A1 (K * B1), Nat.mul_left_comm A1 K B1, ← Nat.mul_assoc K K (A1 * B1)]
  omega

theorem mulWideLo_toNat (a b : UInt64) : (mulWideLo a b).toNat = a.toNat * b.toNat % 2 ^ 64 :=
  UInt64.toNat_mul a b

theorem mulWideHi_toNat (a b : UInt64) : (mulWideHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hA0 := lo32_toNat a
  have hA1 := hi32_toNat a
  have hB0 := lo32_toNat b
  have hB1 := hi32_toNat b
  have hA0' : (lo32 a).toNat < 2 ^ 32 := by omega
  have hA1' : (hi32 a).toNat < 2 ^ 32 := by omega
  have hB0' : (lo32 b).toNat < 2 ^ 32 := by omega
  have hB1' : (hi32 b).toNat < 2 ^ 32 := by omega
  have e00 := toNat_mul_half (lo32 a) (lo32 b) hA0' hB0'
  have e01 := toNat_mul_half (lo32 a) (hi32 b) hA0' hB1'
  have e10 := toNat_mul_half (hi32 a) (lo32 b) hA1' hB0'
  have e11 := toNat_mul_half (hi32 a) (hi32 b) hA1' hB1'
  have b00 : (lo32 a).toNat * (lo32 b).toNat < 2 ^ 32 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_lt_of_lt hA0' hB0'
  have b01 : (lo32 a).toNat * (hi32 b).toNat < 2 ^ 32 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_lt_of_lt hA0' hB1'
  have b10 : (hi32 a).toNat * (lo32 b).toNat < 2 ^ 32 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_lt_of_lt hA1' hB0'
  have b11 : (hi32 a).toNat * (hi32 b).toNat < 2 ^ 32 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_lt_of_lt hA1' hB1'
  -- a * b in half-word products
  have hexp := mul_expand (lo32 a).toNat (hi32 a).toNat (lo32 b).toNat (hi32 b).toNat (2 ^ 32)
  have hsa : (lo32 a).toNat + 2 ^ 32 * (hi32 a).toNat = a.toNat := by omega
  have hsb : (lo32 b).toNat + 2 ^ 32 * (hi32 b).toNat = b.toNat := by omega
  rw [hsa, hsb] at hexp
  have hab : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  -- the middle column
  have hmid : (hi32 (lo32 a * lo32 b) + lo32 (lo32 a * hi32 b) + lo32 (hi32 a * lo32 b)).toNat =
      (lo32 a).toNat * (lo32 b).toNat / 2 ^ 32 + (lo32 a).toNat * (hi32 b).toNat % 2 ^ 32 +
        (hi32 a).toNat * (lo32 b).toNat % 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, hi32_toNat (lo32 a * lo32 b),
      lo32_toNat (lo32 a * hi32 b), lo32_toNat (hi32 a * lo32 b), e00, e01, e10]
    omega
  simp only [mulWideHi]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, e11, hi32_toNat (lo32 a * hi32 b),
    hi32_toNat (hi32 a * lo32 b),
    hi32_toNat (hi32 (lo32 a * lo32 b) + lo32 (lo32 a * hi32 b) + lo32 (hi32 a * lo32 b)),
    e01, e10, hmid]
  omega

/-- **The pin equation of `mulWideHi`** (lane W, stage W-a): its statement is written term for term
as the compiler's word-entry check reads it (applied `Nat.*` constants, raw `nat_lit` sizes, the
words as `UInt64.ofNat` of naturals), and `ix compile` finds it by this name. Do not restate it in
notation: the match is syntactic. -/
theorem mulWideHi_eqn (x y : Nat) : mulWideHi (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (Nat.div (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)) := by
  show mulWideHi (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (x % 2 ^ 64 * (y % 2 ^ 64) / 2 ^ 64)
  apply UInt64.toNat_inj.mp
  rw [mulWideHi_toNat, uint64_toNat_ofNat, uint64_toNat_ofNat, uint64_toNat_ofNat]
  exact (Nat.mod_eq_of_lt (mul_div_base_lt (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)))).symm

/-- **The 64 × 64 → 128 product**: low word plus high word times `2^64`. -/
theorem mulWide_spec (a b : UInt64) :
    (mulWideLo a b).toNat + (mulWideHi a b).toNat * 2 ^ 64 = a.toNat * b.toNat := by
  rw [mulWideLo_toNat, mulWideHi_toNat]
  exact Nat.mod_add_div' _ _

theorem mulWideLo_sem (a b : UInt64) :
    WordFn.mulWideLo.sem [a.toNat, b.toNat] = some (mulWideLo a b).toNat := by
  rw [mulWideLo_toNat]
  rfl

theorem mulWideHi_sem (a b : UInt64) :
    WordFn.mulWideHi.sem [a.toNat, b.toNat] = some (mulWideHi a b).toNat := by
  rw [mulWideHi_toNat]
  rfl

/-! ## The 128-by-64 division -/

/-- One step of binary long division: `1` when the remainder shifted in with bit `b` reaches `d`.
The shifted remainder can exceed a word only when its top bit was set, and then it always
reaches `d`. -/
@[inline] def divSel (r d b : UInt64) : UInt64 :=
  (r >>> 63) + (if d ≤ (r <<< 1) + b then 1 else 0)

/-- The new remainder of that step. -/
@[inline] def divRem (r d b : UInt64) : UInt64 :=
  (r <<< 1) + b - d * divSel r d b

/-- The remainder after the low `k` bits of `lo` are shifted in. -/
def divWideRLoop (lo d r : UInt64) : Nat → UInt64
  | 0 => r
  | k + 1 => divWideRLoop lo d (divRem r d ((lo >>> UInt64.ofNat k) &&& 1)) k

/-- The quotient after the low `k` bits of `lo` are shifted in. -/
def divWideQLoop (lo d r q : UInt64) : Nat → UInt64
  | 0 => q
  | k + 1 =>
    let b := (lo >>> UInt64.ofNat k) &&& 1
    divWideQLoop lo d (divRem r d b) ((q <<< 1) + divSel r d b) k

/-- **The quotient of `hi * 2^64 + lo` by `d`**, under `hi < d` (so that it is a word). -/
def divWideQ (hi lo d : UInt64) (_h : hi < d) : UInt64 := divWideQLoop lo d hi 0 64

/-- **The remainder of `hi * 2^64 + lo` by `d`**, under `hi < d`. -/
def divWideR (hi lo d : UInt64) (_h : hi < d) : UInt64 := divWideRLoop lo d hi 64

theorem divStep_spec (r d b : UInt64) (hrd : r.toNat < d.toNat) (hb : b.toNat ≤ 1) :
    (divSel r d b).toNat ≤ 1 ∧
    (divRem r d b).toNat + (divSel r d b).toNat * d.toNat = 2 * r.toNat + b.toNat ∧
    (divRem r d b).toNat < d.toNat := by
  have hr := UInt64.toNat_lt r
  have hd := UInt64.toNat_lt d
  have h63 : (63 : UInt64).toNat = 63 := rfl
  have hsh := toNat_shl r 1 (by decide)
  rw [UInt64.toNat_one] at hsh
  have htop := toNat_shr r 63 (by decide)
  rw [h63] at htop
  have hr2 := UInt64.toNat_add (r <<< 1) b
  have hsel_def : divSel r d b = (r >>> 63) + (if d ≤ (r <<< 1) + b then 1 else 0) := rfl
  have hrem : (divRem r d b).toNat =
      (2 ^ 64 - d.toNat * (divSel r d b).toNat % 2 ^ 64 + ((r <<< 1) + b).toNat) % 2 ^ 64 := by
    show ((r <<< 1) + b - d * divSel r d b).toNat = _
    rw [UInt64.toNat_sub, UInt64.toNat_mul]
  -- the selected bit, in each of the four cases
  have hsel : (divSel r d b).toNat =
      (if r.toNat < 2 ^ 63 then 0 else 1) + (if d.toNat ≤ ((r <<< 1) + b).toNat then 1 else 0) := by
    by_cases ht : r.toNat < 2 ^ 63
    · have htv : r >>> 63 = 0 :=
        UInt64.toNat_inj.mp (by rw [htop, UInt64.toNat_zero]; omega)
      by_cases hc : d.toNat ≤ ((r <<< 1) + b).toNat
      · have e := congrArg UInt64.toNat
          (show divSel r d b = 0 + 1 by rw [hsel_def, htv, sel_le_pos hc])
        rw [UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one] at e
        rw [ite_eq_left ht, ite_eq_left hc]
        omega
      · have e := congrArg UInt64.toNat
          (show divSel r d b = 0 + 0 by rw [hsel_def, htv, sel_le_neg hc])
        rw [UInt64.toNat_add, UInt64.toNat_zero] at e
        rw [ite_eq_left ht, ite_eq_right hc]
        omega
    · have htv : r >>> 63 = 1 :=
        UInt64.toNat_inj.mp (by rw [htop, UInt64.toNat_one]; omega)
      by_cases hc : d.toNat ≤ ((r <<< 1) + b).toNat
      · have e := congrArg UInt64.toNat
          (show divSel r d b = 1 + 1 by rw [hsel_def, htv, sel_le_pos hc])
        rw [UInt64.toNat_add, UInt64.toNat_one] at e
        rw [ite_eq_right ht, ite_eq_left hc]
        omega
      · have e := congrArg UInt64.toNat
          (show divSel r d b = 1 + 0 by rw [hsel_def, htv, sel_le_neg hc])
        rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero] at e
        rw [ite_eq_right ht, ite_eq_right hc]
        omega
  -- now pure arithmetic
  by_cases ht : r.toNat < 2 ^ 63 <;> by_cases hc : d.toNat ≤ ((r <<< 1) + b).toNat
  · rw [ite_eq_left ht, ite_eq_left hc] at hsel
    rw [hsel] at hrem ⊢
    refine ⟨by omega, by omega, by omega⟩
  · rw [ite_eq_left ht, ite_eq_right hc] at hsel
    rw [hsel] at hrem ⊢
    refine ⟨by omega, by omega, by omega⟩
  · rw [ite_eq_right ht, ite_eq_left hc] at hsel
    rw [hsel] at hrem ⊢
    refine ⟨by omega, by omega, by omega⟩
  · rw [ite_eq_right ht, ite_eq_right hc] at hsel
    rw [hsel] at hrem ⊢
    refine ⟨by omega, by omega, by omega⟩

/-- The bit `k` of `lo`, as the loops extract it. -/
theorem bit_toNat (lo : UInt64) (k : Nat) (hk : k < 64) :
    ((lo >>> UInt64.ofNat k) &&& 1).toNat = lo.toNat / 2 ^ k % 2 := by
  have hkk : (UInt64.ofNat k).toNat = k := by
    rw [uint64_toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod, toNat_shr _ _ (by omega), hkk]

/-- The arithmetic of one loop step. -/
theorem divLoop_alg {Q R q s D r r' P bit L : Nat} (hs : r' + s * D = 2 * r + bit)
    (ih : Q * D + R = ((2 * q + s) * D + r') * P + L) :
    Q * D + R = (q * D + r) * (P * 2) + (L + P * bit) := by
  have h1 : (2 * q + s) * D + r' = 2 * (q * D) + (2 * r + bit) := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [ih, h1, Nat.add_mul (2 * (q * D)) (2 * r + bit) P, Nat.add_mul (2 * r) bit P,
    Nat.mul_assoc 2 (q * D) P, Nat.mul_assoc 2 r P, Nat.add_mul (q * D) r (P * 2),
    ← Nat.mul_assoc (q * D) P 2, ← Nat.mul_assoc r P 2, Nat.mul_comm P bit]
  omega

/-- **The loops' invariant**: after the low `k` bits of `lo` are shifted into the state
`(r, q)` with `r < d`, the quotient and remainder account for `(q * d + r) * 2^k + lo % 2^k`. The
bound on `q` keeps the quotient a word. -/
theorem divWideLoop_spec (lo d : UInt64) : ∀ (k : Nat) (r q : UInt64), k ≤ 64 →
    r.toNat < d.toNat → (q.toNat + 1) * 2 ^ k ≤ 2 ^ 64 →
    (divWideQLoop lo d r q k).toNat * d.toNat + (divWideRLoop lo d r k).toNat =
      (q.toNat * d.toNat + r.toNat) * 2 ^ k + lo.toNat % 2 ^ k ∧
    (divWideRLoop lo d r k).toNat < d.toNat
  | 0, r, q, _, hrd, _ => by
    refine ⟨?_, hrd⟩
    show q.toNat * d.toNat + r.toNat = (q.toNat * d.toNat + r.toNat) * 2 ^ 0 + lo.toNat % 2 ^ 0
    rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
  | k + 1, r, q, hk, hrd, hq => by
    simp only [divWideQLoop, divWideRLoop]
    have hb := bit_toNat lo k (by omega)
    have hb1 : ((lo >>> UInt64.ofNat k) &&& 1).toNat ≤ 1 := by
      rw [hb]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    obtain ⟨hs1, hs2, hs3⟩ := divStep_spec r d ((lo >>> UInt64.ofNat k) &&& 1) hrd hb1
    have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hP : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.two_pow_pos k
      rw [hpk]
      omega
    have hq2 : (q.toNat + 1) * 2 ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.mul_le_mul_left _ hP) hq
    have hqs : ((q <<< 1) + divSel r d ((lo >>> UInt64.ofNat k) &&& 1)).toNat =
        2 * q.toNat + (divSel r d ((lo >>> UInt64.ofNat k) &&& 1)).toNat := by
      have hsh := toNat_shl q 1 (by decide)
      rw [UInt64.toNat_one] at hsh
      rw [UInt64.toNat_add, hsh]
      omega
    have hbound : ((2 * q.toNat + (divSel r d ((lo >>> UInt64.ofNat k) &&& 1)).toNat) + 1) * 2 ^ k ≤
        2 ^ 64 := by
      have h1 : ((2 * q.toNat + (divSel r d ((lo >>> UInt64.ofNat k) &&& 1)).toNat) + 1) * 2 ^ k ≤
          (2 * (q.toNat + 1)) * 2 ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * (q.toNat + 1)) * 2 ^ k = (q.toNat + 1) * 2 ^ (k + 1) := by
        rw [hpk, Nat.mul_comm 2 (q.toNat + 1), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
      omega
    have ih := divWideLoop_spec lo d k (divRem r d ((lo >>> UInt64.ofNat k) &&& 1))
      ((q <<< 1) + divSel r d ((lo >>> UInt64.ofNat k) &&& 1)) (by omega) hs3
      (by rw [hqs]; exact hbound)
    rw [hqs] at ih
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ih2⟩
    rw [Nat.mod_pow_succ, hpk, ← hb]
    exact divLoop_alg hs2 ih1

/-- **The 128-by-64 division**: quotient times divisor plus remainder is `hi * 2^64 + lo`, and
the remainder is below the divisor. -/
theorem divWide_spec (hi lo d : UInt64) (h : hi < d) :
    (divWideQ hi lo d h).toNat * d.toNat + (divWideR hi lo d h).toNat =
      hi.toNat * 2 ^ 64 + lo.toNat ∧
    (divWideR hi lo d h).toNat < d.toNat := by
  have hlo := UInt64.toNat_lt lo
  have hs := divWideLoop_spec lo d 64 hi 0 (Nat.le_refl _) h (by decide)
  rw [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlo] at hs
  exact hs

theorem divWideQ_toNat (hi lo d : UInt64) (h : hi < d) :
    (divWideQ hi lo d h).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
  obtain ⟨h1, h2⟩ := divWide_spec hi lo d h
  have hpos : 0 < d.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hu := (Nat.div_mod_unique hpos).mpr
    (⟨by have := Nat.mul_comm (divWideQ hi lo d h).toNat d.toNat; omega, h2⟩ :
      (divWideR hi lo d h).toNat + d.toNat * (divWideQ hi lo d h).toNat =
        hi.toNat * 2 ^ 64 + lo.toNat ∧ (divWideR hi lo d h).toNat < d.toNat)
  exact hu.1.symm

theorem divWideR_toNat (hi lo d : UInt64) (h : hi < d) :
    (divWideR hi lo d h).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat := by
  obtain ⟨h1, h2⟩ := divWide_spec hi lo d h
  have hpos : 0 < d.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hu := (Nat.div_mod_unique hpos).mpr
    (⟨by have := Nat.mul_comm (divWideQ hi lo d h).toNat d.toNat; omega, h2⟩ :
      (divWideR hi lo d h).toNat + d.toNat * (divWideQ hi lo d h).toNat =
        hi.toNat * 2 ^ 64 + lo.toNat ∧ (divWideR hi lo d h).toNat < d.toNat)
  exact hu.2.symm

theorem divWideQ_sem (hi lo d : UInt64) (h : hi < d) :
    WordFn.divWideQ.sem [hi.toNat, lo.toNat, d.toNat] = some (divWideQ hi lo d h).toNat := by
  rw [divWideQ_toNat]
  show (if hi.toNat < d.toNat then _ else none) = _
  rw [ite_eq_left (show hi.toNat < d.toNat from h)]

theorem divWideR_sem (hi lo d : UInt64) (h : hi < d) :
    WordFn.divWideR.sem [hi.toNat, lo.toNat, d.toNat] = some (divWideR hi lo d h).toNat := by
  rw [divWideR_toNat]
  show (if hi.toNat < d.toNat then _ else none) = _
  rw [ite_eq_left (show hi.toNat < d.toNat from h)]

/-! ## Leading zeros -/

/-- The shift of one search step: `w` when the top `w` bits of `x` are zero (`sh = 64 - w`). -/
@[inline] def clzAmt (x w sh : UInt64) : UInt64 := if x >>> sh < 1 then w else 0

/-- `x` shifted left by that amount. -/
@[inline] def clzShift (x w sh : UInt64) : UInt64 := x <<< clzAmt x w sh

/-- **The number of leading zero bits**, `64` for `0`. -/
def clz (x : UInt64) : UInt64 :=
  let x1 := clzShift x 32 32
  let x2 := clzShift x1 16 48
  let x3 := clzShift x2 8 56
  let x4 := clzShift x3 4 60
  let x5 := clzShift x4 2 62
  let x6 := clzShift x5 1 63
  clzAmt x 32 32 + clzAmt x1 16 48 + clzAmt x2 8 56 + clzAmt x3 4 60 + clzAmt x4 2 62 +
    clzAmt x5 1 63 + (if x6 >>> 63 < 1 then 1 else 0)

/-- **One search step**: if the top bit of `x` is at position `L + S` and lies in the top `2 w`
bits, after the step it is at `L + S'` (with `S' = S + clzAmt`) in the top `w` bits. -/
theorem clz_step (xi w sh : UInt64) (L S : Nat) (hsh : sh.toNat + w.toNat = 64)
    (hw0 : 0 < w.toNat) (hw : w.toNat ≤ 32)
    (hlo : 2 ^ (L + S) ≤ xi.toNat) (hhi : xi.toNat < 2 ^ (L + S + 1))
    (h63 : L + S ≤ 63) (hpos : 64 - 2 * w.toNat ≤ L + S) :
    2 ^ (L + (S + (clzAmt xi w sh).toNat)) ≤ (clzShift xi w sh).toNat ∧
    (clzShift xi w sh).toNat < 2 ^ (L + (S + (clzAmt xi w sh).toNat) + 1) ∧
    L + (S + (clzAmt xi w sh).toNat) ≤ 63 ∧ 64 - w.toNat ≤ L + (S + (clzAmt xi w sh).toNat) ∧
    (clzAmt xi w sh).toNat ≤ w.toNat := by
  have hshr := toNat_shr xi sh (by omega)
  unfold clzShift clzAmt
  by_cases hc : xi.toNat < 2 ^ sh.toNat
  · have hcond : xi >>> sh < 1 := by
      have h0 : (xi >>> sh).toNat = 0 := by
        rw [hshr]
        exact Nat.div_eq_of_lt hc
      show (xi >>> sh).toNat < (1 : UInt64).toNat
      rw [UInt64.toNat_one]
      omega
    rw [ite_eq_left hcond]
    -- the top bit is below `sh`
    have hls : L + S + 1 ≤ sh.toNat := by
      apply Nat.le_of_not_lt
      intro hlt
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt_succ hlt)
      omega
    have hshl := toNat_shl xi w (by omega)
    have hmul : xi.toNat * 2 ^ w.toNat < 2 ^ 64 := by
      have h1 : xi.toNat * 2 ^ w.toNat < 2 ^ sh.toNat * 2 ^ w.toNat :=
        Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _)
      rw [← Nat.pow_add, hsh] at h1
      exact h1
    rw [hshl, Nat.mod_eq_of_lt hmul]
    have e1 : L + (S + w.toNat) = (L + S) + w.toNat := by omega
    have e2 : L + S + w.toNat + 1 = (L + S + 1) + w.toNat := by omega
    rw [e1, e2, Nat.pow_add 2 (L + S) w.toNat, Nat.pow_add 2 (L + S + 1) w.toNat]
    refine ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _),
      by omega, by omega, Nat.le_refl _⟩
  · have hcond : ¬ xi >>> sh < 1 := by
      show ¬ (xi >>> sh).toNat < (1 : UInt64).toNat
      rw [hshr, UInt64.toNat_one, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.one_mul]
      exact hc
    rw [ite_eq_right hcond]
    have hz : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
    have hshl := toNat_shl xi 0 (by rw [hz]; decide)
    rw [hz, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (UInt64.toNat_lt xi)] at hshl
    rw [hshl, hz, Nat.add_zero]
    have hls : sh.toNat ≤ L + S := by
      apply Nat.le_of_not_lt
      intro hlt
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt hlt)
      omega
    exact ⟨hlo, hhi, h63, by omega, Nat.zero_le _⟩

theorem clz_zero : (clz 0).toNat = 64 := by decide

theorem clz_toNat (x : UInt64) :
    (clz x).toNat = if x.toNat = 0 then 64 else 63 - Nat.log2 x.toNat := by
  by_cases hx : x.toNat = 0
  · have hx0 : x = 0 := UInt64.toNat_inj.mp (hx.trans UInt64.toNat_zero.symm)
    rw [ite_eq_left hx, hx0]
    exact clz_zero
  · rw [ite_eq_right hx]
    have hxl := UInt64.toNat_lt x
    have hL1 : 2 ^ Nat.log2 x.toNat ≤ x.toNat := (Nat.le_log2 hx).mp (Nat.le_refl _)
    have hL2 : x.toNat < 2 ^ (Nat.log2 x.toNat + 1) := (Nat.log2_lt hx).mp (Nat.lt_succ_self _)
    have hL : Nat.log2 x.toNat < 64 := (Nat.log2_lt hx).mpr hxl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h60 : (60 : UInt64).toNat = 60 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h62 : (62 : UInt64).toNat = 62 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h63 : (63 : UInt64).toNat = 63 := rfl
    obtain ⟨a1, b1, c1, d1, e1⟩ := clz_step x 32 32 (Nat.log2 x.toNat) 0
      (by decide) (by decide) (by decide)
      (by rw [Nat.add_zero]; exact hL1) (by rw [Nat.add_zero]; exact hL2) (by omega)
      (by rw [h32]; omega)
    rw [h32] at d1 e1
    obtain ⟨a2, b2, c2, d2, e2⟩ := clz_step (clzShift x 32 32) 16 48 (Nat.log2 x.toNat) _
      (by decide) (by decide) (by decide) a1 b1 c1 (by rw [h16]; omega)
    rw [h16] at d2 e2
    obtain ⟨a3, b3, c3, d3, e3⟩ := clz_step (clzShift (clzShift x 32 32) 16 48) 8 56
      (Nat.log2 x.toNat) _ (by decide) (by decide) (by decide) a2 b2 c2
      (by rw [h8]; omega)
    rw [h8] at d3 e3
    obtain ⟨a4, b4, c4, d4, e4⟩ := clz_step (clzShift (clzShift (clzShift x 32 32) 16 48) 8 56)
      4 60 (Nat.log2 x.toNat) _ (by decide) (by decide) (by decide) a3 b3 c3
      (by rw [h4]; omega)
    rw [h4] at d4 e4
    obtain ⟨a5, b5, c5, d5, e5⟩ := clz_step
      (clzShift (clzShift (clzShift (clzShift x 32 32) 16 48) 8 56) 4 60)
      2 62 (Nat.log2 x.toNat) _ (by decide) (by decide) (by decide) a4 b4 c4
      (by rw [h2]; omega)
    rw [h2] at d5 e5
    obtain ⟨a6, b6, c6, d6, e6⟩ := clz_step
      (clzShift (clzShift (clzShift (clzShift (clzShift x 32 32) 16 48) 8 56) 4 60) 2 62)
      1 63 (Nat.log2 x.toNat) _ (by decide) (by decide) (by decide) a5 b5 c5
      (by rw [h1]; omega)
    rw [h1] at d6 e6
    -- the top bit is now bit 63, so the last indicator is `0`
    have htop : 2 ^ 63 ≤ (clzShift (clzShift (clzShift (clzShift (clzShift (clzShift x 32 32)
        16 48) 8 56) 4 60) 2 62) 1 63).toNat :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a6
    have hnot : ¬ (clzShift (clzShift (clzShift (clzShift (clzShift (clzShift x 32 32)
        16 48) 8 56) 4 60) 2 62) 1 63) >>> 63 < 1 := by
      show ¬ ((clzShift (clzShift (clzShift (clzShift (clzShift (clzShift x 32 32)
        16 48) 8 56) 4 60) 2 62) 1 63) >>> 63).toNat < (1 : UInt64).toNat
      rw [toNat_shr _ 63 (by decide), h63, UInt64.toNat_one]
      omega
    simp only [clz]
    rw [ite_eq_right hnot, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
      UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_zero]
    omega

theorem clz_sem (x : UInt64) : WordFn.clz.sem [x.toNat] = some (clz x).toNat := by
  rw [clz_toNat]
  rfl

end IxMP.Word
