import IxMP.Spec.Word
import IxMP.Spec.Limbs
import IxMP.Spec.Arith

/-!
# The word layer (`IxMP.Word`)

The 64-bit limb functions IxMP's kernels are written with. Each returns **one word** and is
written in Lean's own `UInt64` operations (add, subtract, multiply, shifts, `<`, `≤`), so
that it runs on the compiler's certified route as it stands, with full 64-bit limbs:

* no pair results (a pair holding a full limb is a tagged cell there unless it is optimised away);
* no `UInt64.toNat` of a full limb, no `==` on limbs, no `Nat` literal at or above `2^63`;
* every value that passes through a branch is a small number (a carry, a shift amount).

These are the rules lane S measured (`notes/slice.md`, R1 to R4). The limb primitives of
`IxCC.Nat.LimbOps` are defined by these functions.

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
The equalities with `IxCC.Nat.LimbOps` and with the compiler's limb-component operations are in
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

/-- A selected `1` or `0` read as a natural: the indicator of the comparison. -/
theorem sel_lt_toNat (x y : UInt64) :
    (if x < y then (1 : UInt64) else 0).toNat = if x.toNat < y.toNat then 1 else 0 := by
  by_cases h : x.toNat < y.toNat
  · rw [sel_lt_pos h, ite_eq_left h, UInt64.toNat_one]
  · rw [sel_lt_neg h, ite_eq_right h, UInt64.toNat_zero]

theorem sel_le_toNat (x y : UInt64) :
    (if x ≤ y then (1 : UInt64) else 0).toNat = if x.toNat ≤ y.toNat then 1 else 0 := by
  by_cases h : x.toNat ≤ y.toNat
  · rw [sel_le_pos h, ite_eq_left h, UInt64.toNat_one]
  · rw [sel_le_neg h, ite_eq_right h, UInt64.toNat_zero]

/-! ## Indicator arithmetic on naturals -/

theorem ind_le_one (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) ≤ 1 := by
  by_cases h : p
  · rw [ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h]
    exact Nat.zero_le _

theorem ind_add_lt (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1 else 0 : Nat) + (if q then 1 else 0) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (ind_le_one p) (ind_le_one q)) (by decide)

/-- A wrapped sum: the remainder plus the wrap indicator (the remainder fell below `x`) times
`N` is the sum. -/
theorem add_mod_wrap {x y N : Nat} (hx : x < N) (hy : y < N) :
    (x + y) % N + (if (x + y) % N < x then 1 else 0) * N = x + y := by
  by_cases h : x + y < N
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right x y)), Nat.zero_mul,
      Nat.add_zero]
  · have hN : N ≤ x + y := Nat.le_of_not_lt h
    have hm : (x + y) % N = x + y - N := by
      rw [Nat.mod_eq_sub_mod hN,
        Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hN (Nat.add_lt_add hx hy))]
    have hlx : x + y - N < x := by
      apply Nat.sub_lt_left_of_lt_add hN
      rw [Nat.add_comm N x]
      exact Nat.add_lt_add_left hy x
    rw [hm, ite_eq_left hlx, Nat.one_mul, Nat.sub_add_cancel hN]

/-- A wrapped difference: the remainder of `N - y + x` plus `y` is `x`, plus `N` when `x < y`. -/
theorem sub_mod_wrap {x y N : Nat} (hx : x < N) (hy : y < N) :
    (N - y + x) % N + y = x + (if x < y then 1 else 0) * N := by
  have hyN : y ≤ N := Nat.le_of_lt hy
  by_cases h : x < y
  · have hlt : N - y + x < N := by
      have h1 := Nat.add_lt_add_left h (N - y)
      rw [Nat.sub_add_cancel hyN] at h1
      exact h1
    rw [Nat.mod_eq_of_lt hlt, ite_eq_left h, Nat.one_mul, Nat.add_assoc, Nat.add_comm x y,
      ← Nat.add_assoc, Nat.sub_add_cancel hyN, Nat.add_comm]
  · have hyx : y ≤ x := Nat.le_of_not_lt h
    have he : N - y + x = (x - y) + N := by
      rw [Nat.add_comm (x - y) N, ← Nat.add_sub_assoc hyx, Nat.sub_add_comm hyN]
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le x y) hx),
      ite_eq_right h,
      Nat.zero_mul, Nat.add_zero, Nat.sub_add_cancel hyx]

/-- Two wrapped sums in a row: the carries add up. -/
theorem carry_combine {s r A B K i1 i2 N : Nat} (h1 : s + i1 * N = A + B)
    (h2 : r + i2 * N = s + K) : r + (i1 + i2) * N = A + B + K := by
  rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_right_comm r, h2, Nat.add_right_comm s, h1]

/-- Two wrapped differences in a row: the borrows add up. -/
theorem borrow_combine {d r A B K i1 i2 N : Nat} (h1 : d + B = A + i1 * N)
    (h2 : r + K = d + i2 * N) : r + B + K = A + (i1 + i2) * N := by
  rw [Nat.add_right_comm r, h2, Nat.add_right_comm d, h1, Nat.add_mul, Nat.add_assoc]

/-- Two words and a carry sum to less than `2 N`. -/
theorem add3_lt_two_mul {x y z N : Nat} (hx : x < N) (hy : y < N) (hz : z ≤ 1) :
    x + y + z < 2 * N :=
  calc x + y + z ≤ x + y + 1 := Nat.add_le_add_left hz _
    _ = x + (y + 1) := Nat.add_assoc _ _ _
    _ ≤ x + N := Nat.add_le_add_left (Nat.succ_le_of_lt hy) _
    _ < N + N := Nat.add_lt_add_right hx N
    _ = 2 * N := (Nat.two_mul N).symm

/-- The high digit of a number below `2 N`, base `N`, is at most `1`. -/
theorem le_one_of_add_mul {l o N S : Nat} (h : l + o * N = S) (hS : S < 2 * N) : o ≤ 1 := by
  apply Nat.le_of_lt_succ
  apply Nat.not_le.mp
  intro h2
  have h3 : 2 * N ≤ S := by
    rw [← h]
    exact Nat.le_trans (Nat.mul_le_mul_right N h2) (Nat.le_add_left _ _)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h3 hS)

/-- The borrow digit of a difference, as an indicator. -/
theorem borrow_ind {r B K A o N : Nat} (hr : r < N) (h : r + B + K = A + o * N) (ho : o ≤ 1) :
    o = if A < B + K then 1 else 0 := by
  by_cases h0 : o = 0
  · subst h0
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_assoc] at h
    have hn : ¬ A < B + K := Nat.not_lt_of_le (by rw [← h]; exact Nat.le_add_left _ _)
    rw [ite_eq_right hn]
  · have h1 : o = 1 := Nat.le_antisymm ho (Nat.pos_of_ne_zero h0)
    subst h1
    rw [Nat.one_mul, Nat.add_assoc] at h
    have hlt : A < B + K := Nat.not_le.mp fun hle => by
      have h3 : N + (B + K) ≤ r + (B + K) := by
        rw [h, Nat.add_comm A N]
        exact Nat.add_le_add_left hle N
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hr (Nat.le_of_add_le_add_right h3))
    rw [ite_eq_left hlt]

/-! ## Carries -/

/-- The carry a word stands for, as a `0`/`1` word: `0` for zero, `1` otherwise. -/
@[inline] def carryBit (c : UInt64) : UInt64 := if c < 1 then 0 else 1

theorem carryBit_toNat (c : UInt64) : (carryBit c).toNat = carryOf c.toNat := by
  unfold carryBit carryOf
  by_cases h : c.toNat = 0
  · have hc : c < 1 := by
      show c.toNat < (1 : UInt64).toNat
      rw [UInt64.toNat_one, h]
      exact Nat.zero_lt_one
    rw [ite_eq_left hc, ite_eq_left h, UInt64.toNat_zero]
  · have hc : ¬ c < 1 := by
      show ¬ c.toNat < (1 : UInt64).toNat
      rw [UInt64.toNat_one]
      exact fun hlt => h (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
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
  have ha : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
  have hb : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
  have hab : (a + b).toNat < 2 ^ 64 := UInt64.toNat_lt (a + b)
  have hk : (carryBit c).toNat < 2 ^ 64 := UInt64.toNat_lt (carryBit c)
  have hs : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have hr : (a + b + carryBit c).toNat = ((a + b).toNat + (carryBit c).toNat) % 2 ^ 64 :=
    UInt64.toNat_add _ _
  have h1 := add_mod_wrap ha hb
  have h2 := add_mod_wrap hab hk
  rw [← hs] at h1
  rw [← hr] at h2
  have hout : (addCarryOut a b c).toNat =
      (if (a + b).toNat < a.toNat then 1 else 0) +
        (if (a + b + carryBit c).toNat < (a + b).toNat then 1 else 0) := by
    show ((if a + b < a then (1 : UInt64) else 0) +
      (if a + b + carryBit c < a + b then 1 else 0)).toNat = _
    rw [UInt64.toNat_add, sel_lt_toNat, sel_lt_toNat]
    exact Nat.mod_eq_of_lt (ind_add_lt _ _)
  rw [hout, ← carryBit_toNat]
  exact carry_combine h1 h2

theorem addCarryOut_le_one (a b c : UInt64) : (addCarryOut a b c).toNat ≤ 1 :=
  le_one_of_add_mul (addCarry_spec a b c)
    (add3_lt_two_mul (UInt64.toNat_lt a) (UInt64.toNat_lt b) (carryOf_le_one c.toNat))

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
  have ha : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
  have hb : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
  have hab : (a - b).toNat < 2 ^ 64 := UInt64.toNat_lt (a - b)
  have hk : (carryBit c).toNat < 2 ^ 64 := UInt64.toNat_lt (carryBit c)
  have hd : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := UInt64.toNat_sub a b
  have hr : (a - b - carryBit c).toNat = (2 ^ 64 - (carryBit c).toNat + (a - b).toNat) % 2 ^ 64 :=
    UInt64.toNat_sub _ _
  have h1 := sub_mod_wrap ha hb
  have h2 := sub_mod_wrap hab hk
  rw [← hd] at h1
  rw [← hr] at h2
  have hout : (subBorrowOut a b c).toNat =
      (if a.toNat < b.toNat then 1 else 0) +
        (if (a - b).toNat < (carryBit c).toNat then 1 else 0) := by
    show ((if a < b then (1 : UInt64) else 0) + (if a - b < carryBit c then 1 else 0)).toNat = _
    rw [UInt64.toNat_add, sel_lt_toNat, sel_lt_toNat]
    exact Nat.mod_eq_of_lt (ind_add_lt _ _)
  rw [hout, ← carryBit_toNat]
  exact borrow_combine h1 h2

theorem subBorrowOut_le_one (a b c : UInt64) : (subBorrowOut a b c).toNat ≤ 1 :=
  le_one_of_add_mul (subBorrow_spec a b c).symm
    (add3_lt_two_mul (UInt64.toNat_lt (subBorrowLo a b c)) (UInt64.toNat_lt b)
      (carryOf_le_one c.toNat))

theorem subBorrowOut_toNat (a b c : UInt64) :
    (subBorrowOut a b c).toNat = if a.toNat < b.toNat + carryOf c.toNat then 1 else 0 :=
  borrow_ind (UInt64.toNat_lt (subBorrowLo a b c)) (subBorrow_spec a b c)
    (subBorrowOut_le_one a b c)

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
  have hK : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := rfl
  unfold lo32
  rw [toNat_shr _ 32 (by decide), toNat_shl x 32 (by decide), h32, hK, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (Nat.two_pow_pos 32)]

/-- A product of two half-words is exact. -/
theorem toNat_mul_half (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  have hK : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := rfl
  have h := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [UInt64.toNat_mul, hK]
  exact Nat.mod_eq_of_lt h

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
    Nat.mul_assoc K A1 (K * B1), Nat.mul_left_comm A1 K B1, ← Nat.mul_assoc K K (A1 * B1),
    ← Nat.add_assoc]

theorem mulWideLo_toNat (a b : UInt64) : (mulWideLo a b).toNat = a.toNat * b.toNat % 2 ^ 64 :=
  UInt64.toNat_mul a b

/-- Moving the high halves of a sum's terms under one factor `K`. -/
theorem add_split_halves (a u1 v1 u2 v2 w K : Nat) :
    a + ((u1 + K * v1) + (u2 + K * v2) + K * w) = (a + u1 + u2) + K * (v1 + v2 + w) := by
  rw [Nat.mul_add K (v1 + v2), Nat.mul_add K v1 v2, Nat.add_add_add_comm u1,
    Nat.add_assoc (u1 + u2), ← Nat.add_assoc a, ← Nat.add_assoc a]

/-- **The high digit of a two-digit product**, base `K * K`, from the four digit products: the
schoolbook column sums. -/
theorem mulHi_core {p00 p01 p10 p11 K : Nat} (hK : 0 < K) :
    (p00 + K * p01 + K * p10 + K * K * p11) / (K * K) =
      p11 + p01 / K + p10 / K + (p00 / K + p01 % K + p10 % K) / K := by
  have eA : p00 + K * p01 + K * p10 + K * K * p11 = p00 + K * (p01 + p10 + K * p11) := by
    rw [Nat.mul_add K (p01 + p10), Nat.mul_add K p01 p10, Nat.mul_assoc K K p11,
      ← Nat.add_assoc p00, ← Nat.add_assoc p00]
  have eB : p00 / K + (p01 + p10 + K * p11) =
      (p00 / K + p01 % K + p10 % K) + K * (p01 / K + p10 / K + p11) := by
    conv => lhs; rw [← Nat.mod_add_div p01 K, ← Nat.mod_add_div p10 K]
    exact add_split_halves (p00 / K) (p01 % K) (p01 / K) (p10 % K) (p10 / K) p11 K
  rw [eA, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hK, eB, Nat.add_mul_div_left _ _ hK,
    Nat.add_comm ((p00 / K + p01 % K + p10 % K) / K), Nat.add_comm (p01 / K + p10 / K) p11,
    ← Nat.add_assoc p11]

theorem mulWideHi_toNat (a b : UInt64) : (mulWideHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hK : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := rfl
  have hK0 : 0 < 2 ^ 32 := Nat.two_pow_pos 32
  have hhalf : ∀ x : UInt64, (lo32 x).toNat < 2 ^ 32 ∧ (hi32 x).toNat < 2 ^ 32 := fun x =>
    ⟨by rw [lo32_toNat]; exact Nat.mod_lt _ hK0,
     by rw [hi32_toNat, Nat.div_lt_iff_lt_mul hK0, ← hK]; exact UInt64.toNat_lt x⟩
  have hsplit : ∀ x : UInt64, x.toNat = (lo32 x).toNat + 2 ^ 32 * (hi32 x).toNat := fun x => by
    rw [lo32_toNat, hi32_toNat]
    exact (Nat.mod_add_div _ _).symm
  obtain ⟨hA0, hA1⟩ := hhalf a
  obtain ⟨hB0, hB1⟩ := hhalf b
  have e00 := toNat_mul_half (lo32 a) (lo32 b) hA0 hB0
  have e01 := toNat_mul_half (lo32 a) (hi32 b) hA0 hB1
  have e10 := toNat_mul_half (hi32 a) (lo32 b) hA1 hB0
  have e11 := toNat_mul_half (hi32 a) (hi32 b) hA1 hB1
  -- `a * b / 2^64` as the column sums of the half-word products
  have hcore : a.toNat * b.toNat / 2 ^ 64 =
      (hi32 a).toNat * (hi32 b).toNat + (lo32 a).toNat * (hi32 b).toNat / 2 ^ 32 +
        (hi32 a).toNat * (lo32 b).toNat / 2 ^ 32 +
        ((lo32 a).toNat * (lo32 b).toNat / 2 ^ 32 + (lo32 a).toNat * (hi32 b).toNat % 2 ^ 32 +
          (hi32 a).toNat * (lo32 b).toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [hsplit a, hsplit b, mul_expand, hK]
    exact mulHi_core hK0
  have hH := mul_div_base_lt (UInt64.toNat_lt a) (UInt64.toNat_lt b)
  rw [hcore] at hH
  -- the middle column does not wrap
  have hmid : (hi32 (lo32 a * lo32 b) + lo32 (lo32 a * hi32 b) + lo32 (hi32 a * lo32 b)).toNat =
      (lo32 a).toNat * (lo32 b).toNat / 2 ^ 32 + (lo32 a).toNat * (hi32 b).toNat % 2 ^ 32 +
        (hi32 a).toNat * (lo32 b).toNat % 2 ^ 32 := by
    have h3 : (lo32 a).toNat * (lo32 b).toNat / 2 ^ 32 + (lo32 a).toNat * (hi32 b).toNat % 2 ^ 32 +
        (hi32 a).toNat * (lo32 b).toNat % 2 ^ 32 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add
        (by rw [Nat.div_lt_iff_lt_mul hK0]; exact Nat.mul_lt_mul_of_lt_of_lt hA0 hB0)
        (Nat.mod_lt _ hK0)) (Nat.mod_lt _ hK0)) (by decide)
    rw [UInt64.toNat_add, UInt64.toNat_add, hi32_toNat (lo32 a * lo32 b),
      lo32_toNat (lo32 a * hi32 b), lo32_toNat (hi32 a * lo32 b), e00, e01, e10,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3), Nat.mod_eq_of_lt h3]
  -- the high sum does not wrap either: it is below `2^64`
  have hP1 : (hi32 a * hi32 b + hi32 (lo32 a * hi32 b)).toNat =
      (hi32 a).toNat * (hi32 b).toNat + (lo32 a).toNat * (hi32 b).toNat / 2 ^ 32 := by
    rw [UInt64.toNat_add, e11, hi32_toNat (lo32 a * hi32 b), e01]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hH)
  have hP2 : (hi32 a * hi32 b + hi32 (lo32 a * hi32 b) + hi32 (hi32 a * lo32 b)).toNat =
      (hi32 a).toNat * (hi32 b).toNat + (lo32 a).toNat * (hi32 b).toNat / 2 ^ 32 +
        (hi32 a).toNat * (lo32 b).toNat / 2 ^ 32 := by
    rw [UInt64.toNat_add, hP1, hi32_toNat (hi32 a * lo32 b), e10]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hH)
  show (hi32 a * hi32 b + hi32 (lo32 a * hi32 b) + hi32 (hi32 a * lo32 b) +
    hi32 (hi32 (lo32 a * lo32 b) + lo32 (lo32 a * hi32 b) + lo32 (hi32 a * lo32 b))).toNat = _
  rw [UInt64.toNat_add, hP2,
    hi32_toNat (hi32 (lo32 a * lo32 b) + lo32 (lo32 a * hi32 b) + lo32 (hi32 a * lo32 b)), hmid,
    Nat.mod_eq_of_lt hH, hcore]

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

/-- Bit `k` of `lo` as a `0`/`1` word, with shifts only. -/
@[inline] def bitAt (lo : UInt64) (k : Nat) : UInt64 := ((lo >>> UInt64.ofNat k) <<< 63) >>> 63

/-- The remainder after the low `k` bits of `lo` are shifted in. -/
def divWideRLoop (lo d r : UInt64) : Nat → UInt64
  | 0 => r
  | k + 1 => divWideRLoop lo d (divRem r d (bitAt lo k)) k

/-- The quotient after the low `k` bits of `lo` are shifted in. -/
def divWideQLoop (lo d r q : UInt64) : Nat → UInt64
  | 0 => q
  | k + 1 =>
    let b := bitAt lo k
    divWideQLoop lo d (divRem r d b) ((q <<< 1) + divSel r d b) k

/-- **The quotient of `hi * 2^64 + lo` by `d`**, under `hi < d` (so that it is a word). -/
def divWideQ (hi lo d : UInt64) (_h : hi < d) : UInt64 := divWideQLoop lo d hi 0 64

/-- **The remainder of `hi * 2^64 + lo` by `d`**, under `hi < d`. -/
def divWideR (hi lo d : UInt64) (_h : hi < d) : UInt64 := divWideRLoop lo d hi 64

/-- A remainder that, with `D` added back, is below `2 D` is below `D`. -/
theorem divStep_lt {R D T : Nat} (h : R + D = T) (hT : T < D * 2) : R < D := by
  apply Nat.lt_of_add_lt_add_right (n := D)
  rw [h, ← Nat.mul_two]
  exact hT

theorem divStep_spec (r d b : UInt64) (hrd : r.toNat < d.toNat) (hb : b.toNat ≤ 1) :
    (divSel r d b).toNat ≤ 1 ∧
    (divRem r d b).toNat + (divSel r d b).toNat * d.toNat = 2 * r.toNat + b.toNat ∧
    (divRem r d b).toNat < d.toNat := by
  have hN : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := rfl
  have h63 : (63 : UInt64).toNat = 63 := rfl
  have hr : r.toNat < 2 ^ 64 := UInt64.toNat_lt r
  have hd : d.toNat < 2 ^ 64 := UInt64.toNat_lt d
  have h1N : 1 < 2 ^ 64 := by decide
  have hT2 : r.toNat * 2 + b.toNat < r.toNat * 2 + 2 :=
    Nat.add_lt_add_left (Nat.lt_succ_of_le hb) _
  have hTd : r.toNat * 2 + b.toNat < d.toNat * 2 :=
    Nat.lt_of_lt_of_le hT2 (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 2 hrd)
  have hsh : (r <<< 1).toNat = r.toNat * 2 % 2 ^ 64 := by
    have h := toNat_shl r 1 (by decide)
    rw [UInt64.toNat_one, Nat.pow_one] at h
    exact h
  have hW : ((r <<< 1) + b).toNat = ((r <<< 1).toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have hsel : (divSel r d b).toNat =
      (r.toNat / 2 ^ 63 + (if d.toNat ≤ ((r <<< 1) + b).toNat then 1 else 0)) % 2 ^ 64 := by
    show ((r >>> 63) + (if d ≤ (r <<< 1) + b then (1 : UInt64) else 0)).toNat = _
    rw [UInt64.toNat_add, toNat_shr r 63 (by decide), sel_le_toNat, h63]
  have hrem : (divRem r d b).toNat + d.toNat * (divSel r d b).toNat % 2 ^ 64 =
      ((r <<< 1) + b).toNat +
        (if ((r <<< 1) + b).toNat < d.toNat * (divSel r d b).toNat % 2 ^ 64 then 1 else 0) *
          2 ^ 64 := by
    have he : (divRem r d b).toNat = (2 ^ 64 - d.toNat * (divSel r d b).toNat % 2 ^ 64 +
        ((r <<< 1) + b).toNat) % 2 ^ 64 := by
      show ((r <<< 1) + b - d * divSel r d b).toNat = _
      rw [UInt64.toNat_sub, UInt64.toNat_mul]
    rw [he]
    exact sub_mod_wrap (UInt64.toNat_lt _) (Nat.mod_lt _ (Nat.two_pow_pos 64))
  by_cases ht : r.toNat < 2 ^ 63
  · -- top bit clear: `(r <<< 1) + b` is exactly `2 r + b`
    have h2r : r.toNat * 2 + 2 ≤ 2 ^ 64 := by
      rw [hN, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right 2 ht
    have hWv : ((r <<< 1) + b).toNat = r.toNat * 2 + b.toNat := by
      rw [hW, hsh, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h2r),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hT2 h2r)]
    rw [hWv, Nat.div_eq_of_lt ht, Nat.zero_add] at hsel
    rw [hWv] at hrem
    by_cases hc : d.toNat ≤ r.toNat * 2 + b.toNat
    · rw [ite_eq_left hc, Nat.mod_eq_of_lt h1N] at hsel
      rw [hsel, Nat.mul_one, Nat.mod_eq_of_lt hd, ite_eq_right (Nat.not_lt_of_le hc), Nat.zero_mul,
        Nat.add_zero] at hrem
      refine ⟨Nat.le_of_eq hsel, ?_, divStep_lt hrem hTd⟩
      rw [hsel, Nat.one_mul, hrem, Nat.mul_comm 2]
    · rw [ite_eq_right hc, Nat.zero_mod] at hsel
      rw [hsel, Nat.mul_zero, Nat.zero_mod, ite_eq_right (Nat.not_lt_zero _), Nat.zero_mul,
        Nat.add_zero, Nat.add_zero] at hrem
      refine ⟨Nat.le_trans (Nat.le_of_eq hsel) (Nat.zero_le 1), ?_, ?_⟩
      · rw [hsel, Nat.zero_mul, Nat.add_zero, hrem, Nat.mul_comm 2]
      · rw [hrem]
        exact Nat.not_le.mp hc
  · -- top bit set: `(r <<< 1) + b` is `2 r + b - 2^64`, below `d`
    have hge : 2 ^ 63 ≤ r.toNat := Nat.le_of_not_lt ht
    have ht1 : r.toNat / 2 ^ 63 = 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact hge) hr
    have h2N : 2 ^ 64 ≤ r.toNat * 2 := by
      rw [hN]
      exact Nat.mul_le_mul_right 2 hge
    have hTN : 2 ^ 64 ≤ r.toNat * 2 + b.toNat := Nat.le_trans h2N (Nat.le_add_right _ _)
    have hT2N : r.toNat * 2 + b.toNat < 2 ^ 64 + 2 ^ 64 :=
      Nat.lt_of_lt_of_le hT2 (by
        rw [← Nat.succ_mul, ← Nat.mul_two]
        exact Nat.mul_le_mul_right 2 hr)
    have hsub : r.toNat * 2 % 2 ^ 64 = r.toNat * 2 - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod h2N, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add h2N
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hT2N))]
    have hWv : ((r <<< 1) + b).toNat = r.toNat * 2 + b.toNat - 2 ^ 64 := by
      rw [hW, hsh, hsub, ← Nat.sub_add_comm h2N,
        Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hTN hT2N)]
    have hWd : r.toNat * 2 + b.toNat - 2 ^ 64 < d.toNat := by
      apply Nat.sub_lt_left_of_lt_add hTN
      refine Nat.lt_of_lt_of_le hT2 ?_
      rw [← Nat.succ_mul, Nat.mul_two]
      exact Nat.add_le_add hr hrd
    rw [hWv, ht1, ite_eq_right (Nat.not_le.mpr hWd), Nat.add_zero, Nat.mod_eq_of_lt h1N] at hsel
    rw [hWv, hsel, Nat.mul_one, Nat.mod_eq_of_lt hd, ite_eq_left hWd, Nat.one_mul,
      Nat.sub_add_cancel hTN] at hrem
    refine ⟨Nat.le_of_eq hsel, ?_, divStep_lt hrem hTd⟩
    rw [hsel, Nat.one_mul, hrem, Nat.mul_comm 2]

/-- The bit `k` of `lo`, as the loops extract it. -/
theorem bit_toNat (lo : UInt64) (k : Nat) (hk : k < 64) :
    (bitAt lo k).toNat = lo.toNat / 2 ^ k % 2 := by
  have hkk : (UInt64.ofNat k).toNat = k := by
    rw [uint64_toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))
  have h63 : (63 : UInt64).toNat = 63 := rfl
  have hN : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := rfl
  unfold bitAt
  rw [toNat_shr _ 63 (by decide), toNat_shl _ 63 (by decide),
    toNat_shr lo (UInt64.ofNat k) (by rw [hkk]; exact hk), hkk, h63, hN, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (Nat.two_pow_pos 63)]

/-- The arithmetic of one loop step. -/
theorem divLoop_alg {Q R q s D r r' P bit L : Nat} (hs : r' + s * D = 2 * r + bit)
    (ih : Q * D + R = ((2 * q + s) * D + r') * P + L) :
    Q * D + R = (q * D + r) * (P * 2) + (L + P * bit) := by
  have h1 : (2 * q + s) * D + r' = 2 * (q * D) + (2 * r + bit) := by
    rw [Nat.add_mul, Nat.mul_assoc 2 q D, Nat.add_assoc, Nat.add_comm (s * D) r', hs]
  rw [ih, h1, Nat.add_mul (2 * (q * D)) (2 * r + bit) P, Nat.add_mul (2 * r) bit P,
    Nat.mul_assoc 2 (q * D) P, Nat.mul_assoc 2 r P, Nat.add_mul (q * D) r (P * 2),
    ← Nat.mul_assoc (q * D) P 2, ← Nat.mul_assoc r P 2, Nat.mul_comm P bit,
    Nat.mul_comm (q * D * P) 2, Nat.mul_comm (r * P) 2, ← Nat.add_assoc (2 * (q * D * P)),
    Nat.add_comm L (bit * P), ← Nat.add_assoc (2 * (q * D * P) + 2 * (r * P))]

/-- The low `k + 1` bits of `x`: its low `k` bits plus bit `k`. -/
theorem mod_two_pow_succ (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) := by
  have hx := Nat.mod_add_div x (2 ^ k)
  have hq := Nat.mod_add_div (x / 2 ^ k) 2
  have hr : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hb : x / 2 ^ k % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hlt : x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) < 2 ^ (k + 1) :=
    calc x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) < 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) :=
          Nat.add_lt_add_right hr _
      _ ≤ 2 ^ k + 2 ^ k * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
      _ = 2 ^ (k + 1) := by rw [Nat.mul_one, Nat.pow_succ, Nat.mul_two]
  have hsplit : x = (x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2)) + 2 ^ (k + 1) * (x / 2 ^ k / 2) :=
    calc x = x % 2 ^ k + 2 ^ k * (x / 2 ^ k) := hx.symm
      _ = x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2 + 2 * (x / 2 ^ k / 2)) := by rw [hq]
      _ = (x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2)) + 2 ^ (k + 1) * (x / 2 ^ k / 2) := by
        rw [Nat.mul_add, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc]
  conv => lhs; rw [hsplit]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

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
    have hb := bit_toNat lo k hk
    have hb1 : (bitAt lo k).toNat ≤ 1 := by
      rw [hb]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    obtain ⟨hs1, hs2, hs3⟩ := divStep_spec r d (bitAt lo k) hrd hb1
    have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hP : 2 ≤ 2 ^ (k + 1) := by
      rw [hpk]
      exact Nat.mul_le_mul_right 2 (Nat.two_pow_pos k)
    have hq2 : (q.toNat + 1) * 2 ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.mul_le_mul_left _ hP) hq
    have hqs : ((q <<< 1) + divSel r d (bitAt lo k)).toNat =
        2 * q.toNat + (divSel r d (bitAt lo k)).toNat := by
      have hsh := toNat_shl q 1 (by decide)
      rw [UInt64.toNat_one, Nat.pow_one] at hsh
      have hQ2 : q.toNat * 2 + 2 ≤ 2 ^ 64 := by
        rw [← Nat.succ_mul]
        exact hq2
      rw [UInt64.toNat_add, hsh,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hQ2),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hs1) _) hQ2),
        Nat.mul_comm q.toNat 2]
    have hbound : ((2 * q.toNat + (divSel r d (bitAt lo k)).toNat) + 1) * 2 ^ k ≤ 2 ^ 64 := by
      have h1 : ((2 * q.toNat + (divSel r d (bitAt lo k)).toNat) + 1) * 2 ^ k ≤
          (2 * (q.toNat + 1)) * 2 ^ k := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.succ_le_succ hs1) _
      have h2 : (2 * (q.toNat + 1)) * 2 ^ k = (q.toNat + 1) * 2 ^ (k + 1) := by
        rw [hpk, Nat.mul_comm 2 (q.toNat + 1), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
      rw [h2] at h1
      exact Nat.le_trans h1 hq
    have ih := divWideLoop_spec lo d k (divRem r d (bitAt lo k))
      ((q <<< 1) + divSel r d (bitAt lo k)) (Nat.le_of_succ_le hk) hs3
      (by rw [hqs]; exact hbound)
    rw [hqs] at ih
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ih2⟩
    rw [mod_two_pow_succ, hpk, ← hb]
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

/-- The dividend as remainder plus divisor times quotient. -/
theorem divWide_split (hi lo d : UInt64) (h : hi < d) :
    hi.toNat * 2 ^ 64 + lo.toNat =
      (divWideR hi lo d h).toNat + d.toNat * (divWideQ hi lo d h).toNat := by
  rw [← (divWide_spec hi lo d h).1, Nat.add_comm, Nat.mul_comm]

theorem divWideQ_toNat (hi lo d : UInt64) (h : hi < d) :
    (divWideQ hi lo d h).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
  have hpos : 0 < d.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  rw [divWide_split hi lo d h, Nat.add_mul_div_left _ _ hpos,
    Nat.div_eq_of_lt (divWide_spec hi lo d h).2, Nat.zero_add]

theorem divWideR_toNat (hi lo d : UInt64) (h : hi < d) :
    (divWideR hi lo d h).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat := by
  rw [divWide_split hi lo d h, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (divWide_spec hi lo d h).2]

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

/-- The word `2^63`, written without a literal at or above `2^63`. -/
@[inline] def topBit : UInt64 := 4611686018427387904 + 4611686018427387904

/-- The shift of one search step: `w` when `x` is below `lim = 2^(64 - w)`, that is when the top
`w` bits of `x` are zero. -/
@[inline] def clzAmt (x lim w : UInt64) : UInt64 := if x < lim then w else 0

/-- `x` shifted left by that amount, as a product with `m = 2^w`. -/
@[inline] def clzShift (x lim m : UInt64) : UInt64 := if x < lim then x * m else x

/-- **The number of leading zero bits**, `64` for `0`. -/
def clz (x : UInt64) : UInt64 :=
  let x1 := clzShift x 4294967296 4294967296
  let x2 := clzShift x1 281474976710656 65536
  let x3 := clzShift x2 72057594037927936 256
  let x4 := clzShift x3 1152921504606846976 16
  let x5 := clzShift x4 4611686018427387904 4
  clzAmt x 4294967296 32 + clzAmt x1 281474976710656 16 + clzAmt x2 72057594037927936 8 +
    clzAmt x3 1152921504606846976 4 + clzAmt x4 4611686018427387904 2 + clzAmt x5 topBit 1 +
    (if x < 1 then 1 else 0)

/-- **One search step**: if the top bit of `x` is at position `L + S` and lies in the top `2 w`
bits, after the step it is at `L + S'` (with `S' = S + clzAmt`) in the top `w` bits. -/
theorem clz_step (xi lim w m : UInt64) (L S sh : Nat) (hlim : lim.toNat = 2 ^ sh)
    (hm : m.toNat = 2 ^ w.toNat) (hsh : sh + w.toNat = 64)
    (hw0 : 0 < w.toNat) (hw : w.toNat ≤ 32)
    (hlo : 2 ^ (L + S) ≤ xi.toNat) (hhi : xi.toNat < 2 ^ (L + S + 1))
    (h63 : L + S ≤ 63) (hpos : 64 - 2 * w.toNat ≤ L + S) :
    2 ^ (L + (S + (clzAmt xi lim w).toNat)) ≤ (clzShift xi lim m).toNat ∧
    (clzShift xi lim m).toNat < 2 ^ (L + (S + (clzAmt xi lim w).toNat) + 1) ∧
    L + (S + (clzAmt xi lim w).toNat) ≤ 63 ∧ 64 - w.toNat ≤ L + (S + (clzAmt xi lim w).toNat) ∧
    (clzAmt xi lim w).toNat ≤ w.toNat := by
  unfold clzShift clzAmt
  by_cases hc : xi.toNat < 2 ^ sh
  · have hcond : xi < lim := by
      show xi.toNat < lim.toNat
      rw [hlim]
      exact hc
    rw [ite_eq_left hcond, ite_eq_left hcond]
    -- the top bit is below `sh`
    have hls : L + S + 1 ≤ sh := by
      apply Nat.le_of_not_lt
      intro hlt
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt_succ hlt)
      omega
    have hmul : xi.toNat * 2 ^ w.toNat < 2 ^ 64 := by
      have h1 : xi.toNat * 2 ^ w.toNat < 2 ^ sh * 2 ^ w.toNat :=
        Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _)
      rw [← Nat.pow_add, hsh] at h1
      exact h1
    rw [UInt64.toNat_mul, hm, Nat.mod_eq_of_lt hmul]
    have e1 : L + (S + w.toNat) = (L + S) + w.toNat := by omega
    have e2 : L + S + w.toNat + 1 = (L + S + 1) + w.toNat := by omega
    rw [e1, e2, Nat.pow_add 2 (L + S) w.toNat, Nat.pow_add 2 (L + S + 1) w.toNat]
    refine ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _),
      by omega, by omega, Nat.le_refl _⟩
  · have hcond : ¬ xi < lim := by
      show ¬ xi.toNat < lim.toNat
      rw [hlim]
      exact hc
    rw [ite_eq_right hcond, ite_eq_right hcond, UInt64.toNat_zero, Nat.add_zero]
    have hls : sh ≤ L + S := by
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
    have hL1 : 2 ^ Nat.log2 x.toNat ≤ x.toNat := (Nat.le_log2 hx).mp (Nat.le_refl _)
    have hL2 : x.toNat < 2 ^ (Nat.log2 x.toNat + 1) := (Nat.log2_lt hx).mp (Nat.lt_succ_self _)
    have hL : Nat.log2 x.toNat < 64 := (Nat.log2_lt hx).mpr (UInt64.toNat_lt x)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    obtain ⟨a1, b1, c1, d1, e1⟩ := clz_step x 4294967296 32 4294967296 (Nat.log2 x.toNat) 0 32
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [Nat.add_zero]; exact hL1) (by rw [Nat.add_zero]; exact hL2) (by omega)
      (by rw [h32]; omega)
    rw [h32] at d1 e1
    obtain ⟨a2, b2, c2, d2, e2⟩ := clz_step (clzShift x 4294967296 4294967296)
      281474976710656 16 65536 (Nat.log2 x.toNat) _ 48
      (by decide) (by decide) (by decide) (by decide) (by decide) a1 b1 c1 (by rw [h16]; omega)
    rw [h16] at d2 e2
    obtain ⟨a3, b3, c3, d3, e3⟩ := clz_step
      (clzShift (clzShift x 4294967296 4294967296) 281474976710656 65536)
      72057594037927936 8 256 (Nat.log2 x.toNat) _ 56
      (by decide) (by decide) (by decide) (by decide) (by decide) a2 b2 c2 (by rw [h8]; omega)
    rw [h8] at d3 e3
    obtain ⟨a4, b4, c4, d4, e4⟩ := clz_step
      (clzShift (clzShift (clzShift x 4294967296 4294967296) 281474976710656 65536)
        72057594037927936 256)
      1152921504606846976 4 16 (Nat.log2 x.toNat) _ 60
      (by decide) (by decide) (by decide) (by decide) (by decide) a3 b3 c3 (by rw [h4]; omega)
    rw [h4] at d4 e4
    obtain ⟨a5, b5, c5, d5, e5⟩ := clz_step
      (clzShift (clzShift (clzShift (clzShift x 4294967296 4294967296) 281474976710656 65536)
        72057594037927936 256) 1152921504606846976 16)
      4611686018427387904 2 4 (Nat.log2 x.toNat) _ 62
      (by decide) (by decide) (by decide) (by decide) (by decide) a4 b4 c4 (by rw [h2]; omega)
    rw [h2] at d5 e5
    obtain ⟨_, _, c6, d6, e6⟩ := clz_step
      (clzShift (clzShift (clzShift (clzShift (clzShift x 4294967296 4294967296)
        281474976710656 65536) 72057594037927936 256) 1152921504606846976 16)
        4611686018427387904 4)
      topBit 1 2 (Nat.log2 x.toNat) _ 63
      (by decide) (by decide) (by decide) (by decide) (by decide) a5 b5 c5 (by rw [h1]; omega)
    rw [h1] at d6 e6
    have hnot : ¬ x < 1 := by
      show ¬ x.toNat < (1 : UInt64).toNat
      rw [UInt64.toNat_one]
      omega
    clear a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4 a5 b5 c5 d5 hL1 hL2
    simp only [clz]
    rw [ite_eq_right hnot, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
      UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_zero]
    generalize (clzAmt x 4294967296 32).toNat = s1 at e1 c6 d6 ⊢
    generalize (clzAmt (clzShift x 4294967296 4294967296) 281474976710656 16).toNat = s2
      at e2 c6 d6 ⊢
    generalize (clzAmt (clzShift (clzShift x 4294967296 4294967296) 281474976710656 65536)
      72057594037927936 8).toNat = s3 at e3 c6 d6 ⊢
    generalize (clzAmt (clzShift (clzShift (clzShift x 4294967296 4294967296) 281474976710656
      65536) 72057594037927936 256) 1152921504606846976 4).toNat = s4 at e4 c6 d6 ⊢
    generalize (clzAmt (clzShift (clzShift (clzShift (clzShift x 4294967296 4294967296)
      281474976710656 65536) 72057594037927936 256) 1152921504606846976 16)
      4611686018427387904 2).toNat = s5 at e5 c6 d6 ⊢
    generalize (clzAmt (clzShift (clzShift (clzShift (clzShift (clzShift x 4294967296
      4294967296) 281474976710656 65536) 72057594037927936 256) 1152921504606846976 16)
      4611686018427387904 4) topBit 1).toNat = s6 at e6 c6 d6 ⊢
    rw [Nat.mod_eq_of_lt (show s1 + s2 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show s1 + s2 + s3 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show s1 + s2 + s3 + s4 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show s1 + s2 + s3 + s4 + s5 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show s1 + s2 + s3 + s4 + s5 + s6 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show s1 + s2 + s3 + s4 + s5 + s6 + 0 < 2 ^ 64 by omega)]
    clear e1 e2 e3 e4 e5 e6 hL
    omega

theorem clz_sem (x : UInt64) : WordFn.clz.sem [x.toNat] = some (clz x).toNat := by
  rw [clz_toNat]
  rfl

/-! ## Pin equations of `divWideQ`, `divWideR`, and `clz`

Written term-for-term with applied `Nat.*` constants and raw `nat_lit` numbers so compiler word-pin
checks (e.g. `IxCC.Src.Table.statementWordEqnType`) can match them syntactically.

Hardware lowering contract:
* `divWideQ hi lo d h` / `divWideR hi lo d h` carry the proof `h : hi < d`, guaranteeing `d ≠ 0` and
  quotient `< 2^64` for direct x86-64 `div r64` lowering (`rdx := hi`, `rax := lo`, divisor `d`).
* `clz x` returns `64` on `x = 0` and `63 - Nat.log2 x` otherwise. On `.modern`/`.avx512`, `lzcnt`
  handles `0 -> 64` natively; any `bsr`-backed fallback MUST guard `x != 0` (`clz_bsr_safe`) so
  undefined `bsr` behavior on zero never occurs.
-/

/-- **The pin equation of `divWideQ`** (under `hi < d`, directly pinning x86 `div r64`). -/
theorem divWideQ_eqn (hi lo d : Nat) (h : UInt64.ofNat hi < UInt64.ofNat d) :
    divWideQ (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
      UInt64.ofNat (Nat.div (Nat.add (Nat.mul (Nat.mod hi (nat_lit 18446744073709551616))
        (nat_lit 18446744073709551616)) (Nat.mod lo (nat_lit 18446744073709551616)))
        (Nat.mod d (nat_lit 18446744073709551616))) := by
  show divWideQ (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
    UInt64.ofNat ((hi % 2 ^ 64 * 2 ^ 64 + lo % 2 ^ 64) / (d % 2 ^ 64))
  apply UInt64.toNat_inj.mp
  rw [divWideQ_toNat]
  simp only [uint64_toNat_ofNat]
  have hlt : hi % 2 ^ 64 < d % 2 ^ 64 := by
    have hh : (UInt64.ofNat hi).toNat < (UInt64.ofNat d).toNat := h
    simpa only [uint64_toNat_ofNat] using hh
  have hd : 0 < d % 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hlo : lo % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hq : (hi % 2 ^ 64 * 2 ^ 64 + lo % 2 ^ 64) / (d % 2 ^ 64) < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have h1 : hi % 2 ^ 64 + 1 ≤ d % 2 ^ 64 := hlt
    have h2 : (hi % 2 ^ 64 + 1) * 2 ^ 64 ≤ d % 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo _) (by omega)
  exact (Nat.mod_eq_of_lt hq).symm

/-- **The pin equation of `divWideR`** (under `hi < d`, directly pinning x86 `div r64` remainder). -/
theorem divWideR_eqn (hi lo d : Nat) (h : UInt64.ofNat hi < UInt64.ofNat d) :
    divWideR (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
      UInt64.ofNat (Nat.mod (Nat.add (Nat.mul (Nat.mod hi (nat_lit 18446744073709551616))
        (nat_lit 18446744073709551616)) (Nat.mod lo (nat_lit 18446744073709551616)))
        (Nat.mod d (nat_lit 18446744073709551616))) := by
  show divWideR (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
    UInt64.ofNat ((hi % 2 ^ 64 * 2 ^ 64 + lo % 2 ^ 64) % (d % 2 ^ 64))
  apply UInt64.toNat_inj.mp
  rw [divWideR_toNat]
  simp only [uint64_toNat_ofNat]
  have hlt : hi % 2 ^ 64 < d % 2 ^ 64 := by
    have hh : (UInt64.ofNat hi).toNat < (UInt64.ofNat d).toNat := h
    simpa only [uint64_toNat_ofNat] using hh
  have hd : 0 < d % 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hdb : d % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hd) hdb)).symm

/-- **The syntactic pin equation of `divWideQ`** (matches `statementWordEqnType` / `limbEqnType`). -/
theorem divWideQ_eqn_nat (hi lo d : Nat)
    (h : Nat.le (Nat.succ (Nat.mod hi (nat_lit 18446744073709551616)))
      (Nat.mod d (nat_lit 18446744073709551616))) :
    divWideQ (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
      UInt64.ofNat (Nat.div (Nat.add (Nat.mul (Nat.mod hi (nat_lit 18446744073709551616))
        (nat_lit 18446744073709551616)) (Nat.mod lo (nat_lit 18446744073709551616)))
        (Nat.mod d (nat_lit 18446744073709551616))) :=
  divWideQ_eqn hi lo d h

/-- **The syntactic pin equation of `divWideR`** (matches `statementWordEqnType` / `limbEqnType`). -/
theorem divWideR_eqn_nat (hi lo d : Nat)
    (h : Nat.le (Nat.succ (Nat.mod hi (nat_lit 18446744073709551616)))
      (Nat.mod d (nat_lit 18446744073709551616))) :
    divWideR (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h =
      UInt64.ofNat (Nat.mod (Nat.add (Nat.mul (Nat.mod hi (nat_lit 18446744073709551616))
        (nat_lit 18446744073709551616)) (Nat.mod lo (nat_lit 18446744073709551616)))
        (Nat.mod d (nat_lit 18446744073709551616))) :=
  divWideR_eqn hi lo d h

/-- **The pin equation of `clz`** (`lzcnt` natively; guard `x != 0` on any `bsr` fallback).
Uses `@cond Nat (Nat.beq ...)` matching `statementWordEqnType` / `limbEqnType .clz64`. -/
theorem clz_eqn (x : Nat) :
    clz (UInt64.ofNat x) =
      UInt64.ofNat (@cond Nat (Nat.beq (Nat.mod x (nat_lit 18446744073709551616)) (nat_lit 0))
        (nat_lit 64)
        (Nat.sub (nat_lit 63) (Nat.log2 (Nat.mod x (nat_lit 18446744073709551616))))) := by
  show clz (UInt64.ofNat x) =
    UInt64.ofNat (cond (Nat.beq (x % 2 ^ 64) 0) 64 (63 - Nat.log2 (x % 2 ^ 64)))
  apply UInt64.toNat_inj.mp
  rw [clz_toNat]
  simp only [uint64_toNat_ofNat]
  by_cases h0 : x % 2 ^ 64 = 0
  · rw [ite_eq_left h0, show Nat.beq (x % 2 ^ 64) 0 = true by rw [h0]; rfl, Bool.cond_true]
  · rw [ite_eq_right h0, show Nat.beq (x % 2 ^ 64) 0 = false by
      cases hb : Nat.beq (x % 2 ^ 64) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h0, Bool.cond_false]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `bsr`-safe specification of `clz`: explicitly guards `x = 0` so `bsr` is only used on `x ≠ 0`. -/
theorem clz_bsr_safe (x : UInt64) :
    (clz x).toNat = if x = 0 then 64 else 63 - Nat.log2 x.toNat := by
  rw [clz_toNat]
  by_cases h : x = 0
  · rw [ite_eq_left h, h, UInt64.toNat_zero, ite_eq_left rfl]
  · have hn : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
    rw [ite_eq_right h, ite_eq_right hn]

/-- For nonzero words, `clz x = 63 - Nat.log2 x` (matching `63 ^^^ bsr x`). -/
theorem clz_ne_zero_toNat (x : UInt64) (h : x ≠ 0) :
    (clz x).toNat = 63 - Nat.log2 x.toNat := by
  rw [clz_bsr_safe, ite_eq_right h]

end IxMP.Word
