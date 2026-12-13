/-!
# The meaning of each limb function (`IxMP.Spec.Word`)

The 64-bit limb functions of the word layer (`IxMP.Word`) each return **one word**; a two-word
result (a sum and its carry, a product's low and high halves, a quotient and its remainder) is
two functions. This is the shape of the compiler's nine limb-component operations
(`IxCC.Src.WordOp.limbOps`) and of code that runs on the certified route, where a pair holding a
full 64-bit word is a tagged cell unless it is optimised away.

`WordFn.sem` gives the meaning of each on naturals (the words' values), in Lean's own arithmetic:

| function | arguments | meaning |
|---|---|---|
| `addCarryLo` | `a b c` | `(a + b + carryOf c) % 2^64` |
| `addCarryOut` | `a b c` | `(a + b + carryOf c) / 2^64` |
| `subBorrowLo` | `a b c` | `(2^64 + a - (b + carryOf c)) % 2^64` |
| `subBorrowOut` | `a b c` | `1` if `a < b + carryOf c`, else `0` |
| `mulWideLo` | `a b` | `a * b % 2^64` |
| `mulWideHi` | `a b` | `a * b / 2^64` |
| `divWideQ` | `hi lo d`, `hi < d` | `(hi * 2^64 + lo) / d` |
| `divWideR` | `hi lo d`, `hi < d` | `(hi * 2^64 + lo) % d` |
| `clz` | `x` | `64` for `0`, else `63 - Nat.log2 x` |

A carry or borrow argument `c` counts as `carryOf c`: `0` for the zero word and `1` for any other,
the convention of the compiler's operations (`IxCC.Src.WordOp.eval3`). `divWideQ` and `divWideR`
have no meaning when `hi ≥ d` (`none`), where x86's `div` traps.

This module imports nothing beyond Lean's prelude `Init`.
-/

set_option autoImplicit false

namespace IxMP.Spec

/-- **The carry (or borrow) a word stands for**: `0` for zero, `1` for any other value. -/
def carryOf (c : Nat) : Nat := if c = 0 then 0 else 1

theorem carryOf_le_one (c : Nat) : carryOf c ≤ 1 := by
  unfold carryOf
  by_cases h : c = 0
  · rw [ite_eq_left h]
    exact Nat.zero_le _
  · rw [ite_eq_right h]
    exact Nat.le_refl _

theorem carryOf_of_le_one {c : Nat} (h : c ≤ 1) : carryOf c = c := by
  unfold carryOf
  split <;> omega

/-- The limb functions of the word layer. -/
inductive WordFn where
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut
  | mulWideLo | mulWideHi | divWideQ | divWideR | clz
  deriving DecidableEq, Repr, Inhabited

namespace WordFn

def all : List WordFn :=
  [.addCarryLo, .addCarryOut, .subBorrowLo, .subBorrowOut,
   .mulWideLo, .mulWideHi, .divWideQ, .divWideR, .clz]

def arity : WordFn → Nat
  | .mulWideLo | .mulWideHi => 2
  | .clz => 1
  | _ => 3

/-- **The meaning of each limb function** on the values of its argument words; `none` on an arity
mismatch and for a 128-by-64 division whose quotient would not fit a word. -/
def sem : WordFn → List Nat → Option Nat
  | .addCarryLo, [a, b, c] => some ((a + b + carryOf c) % 2 ^ 64)
  | .addCarryOut, [a, b, c] => some ((a + b + carryOf c) / 2 ^ 64)
  | .subBorrowLo, [a, b, c] => some ((2 ^ 64 + a - (b + carryOf c)) % 2 ^ 64)
  | .subBorrowOut, [a, b, c] => some (if a < b + carryOf c then 1 else 0)
  | .mulWideLo, [a, b] => some (a * b % 2 ^ 64)
  | .mulWideHi, [a, b] => some (a * b / 2 ^ 64)
  | .divWideQ, [hi, lo, d] => if hi < d then some ((hi * 2 ^ 64 + lo) / d) else none
  | .divWideR, [hi, lo, d] => if hi < d then some ((hi * 2 ^ 64 + lo) % d) else none
  | .clz, [x] => some (if x = 0 then 64 else 63 - Nat.log2 x)
  | _, _ => none

end WordFn

/-! ## The pairs the functions form -/

/-- **Sum and carry**: for words `a`, `b` the low word and the carry out are the whole sum. -/
theorem addCarry_sem {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (a + b + carryOf c) % 2 ^ 64 + (a + b + carryOf c) / 2 ^ 64 * 2 ^ 64 = a + b + carryOf c ∧
      (a + b + carryOf c) / 2 ^ 64 ≤ 1 := by
  have hc := carryOf_le_one c
  constructor
  · exact Nat.mod_add_div' _ _
  · omega

/-- **Difference and borrow**: the low word plus the subtrahend and borrow in is the minuend plus
the borrow out. -/
theorem subBorrow_sem {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (2 ^ 64 + a - (b + carryOf c)) % 2 ^ 64 + b + carryOf c =
      a + (if a < b + carryOf c then 1 else 0) * 2 ^ 64 := by
  have hc := carryOf_le_one c
  split <;> omega

/-- **The 64 × 64 → 128 product**: low word plus high word times `2^64`. -/
theorem mulWide_sem (a b : Nat) : a * b % 2 ^ 64 + a * b / 2 ^ 64 * 2 ^ 64 = a * b :=
  Nat.mod_add_div' _ _

end IxMP.Spec
