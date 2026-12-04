/-!
# The meaning of each `Nat` operation (`IxMP.Spec.Ops`)

The table of the `Nat` operations IxMP implements. **The meaning of an operation is Lean's own
function, and nothing else is specified**: an implementation of `NatOp.div` is correct when it
returns `a / b`, with Lean's edge cases (`n / 0 = 0`, `n % 0 = n`, truncating subtraction,
`Nat.log2 0 = 0`, `0 ^ 0 = 1`), stated below as lemmas so that no reader has to recall them.

The bridge to the compiler's own meaning of each primitive (`IxCC.Lam.Prim.sem`,
`IxCC.Src.PrimOp.eval2`) imports the compiler, so it is not here: it is `IxMP.Bridge.Prim`.

This module imports nothing beyond Lean's prelude `Init`.
-/

set_option autoImplicit false

namespace IxMP.Spec

/-- The `Nat` operations of the table. The compiler's `Nat` primitives, plus `log2`. -/
inductive NatOp where
  | add | sub | pred | mul | div | mod | pow | gcd | beq | ble | blt
  | land | lor | xor | shiftLeft | shiftRight | log2
  deriving DecidableEq, Repr, Inhabited

/-- A result: a natural, or a Boolean for a comparison. -/
inductive NatResult where
  | nat (n : Nat)
  | bool (b : Bool)
  deriving DecidableEq, Repr, Inhabited

namespace NatOp

/-- Every operation of the table. -/
def all : List NatOp :=
  [.add, .sub, .pred, .mul, .div, .mod, .pow, .gcd, .beq, .ble, .blt,
   .land, .lor, .xor, .shiftLeft, .shiftRight, .log2]

/-- The number of arguments. -/
def arity : NatOp → Nat
  | .pred | .log2 => 1
  | _ => 2

/-- **The meaning of an operation: Lean's own function** on its arguments; `none` on an arity
mismatch, and only there. -/
def sem : NatOp → List Nat → Option NatResult
  | .add, [a, b] => some (.nat (a + b))
  | .sub, [a, b] => some (.nat (a - b))
  | .pred, [a] => some (.nat (Nat.pred a))
  | .mul, [a, b] => some (.nat (a * b))
  | .div, [a, b] => some (.nat (a / b))
  | .mod, [a, b] => some (.nat (a % b))
  | .pow, [a, b] => some (.nat (a ^ b))
  | .gcd, [a, b] => some (.nat (Nat.gcd a b))
  | .beq, [a, b] => some (.bool (a == b))
  | .ble, [a, b] => some (.bool (decide (a ≤ b)))
  | .blt, [a, b] => some (.bool (decide (a < b)))
  | .land, [a, b] => some (.nat (a &&& b))
  | .lor, [a, b] => some (.nat (a ||| b))
  | .xor, [a, b] => some (.nat (a ^^^ b))
  | .shiftLeft, [a, b] => some (.nat (a <<< b))
  | .shiftRight, [a, b] => some (.nat (a >>> b))
  | .log2, [a] => some (.nat (Nat.log2 a))
  | _, _ => none

/-- The meaning is total at the operation's arity, and only there. -/
theorem sem_isSome (op : NatOp) (ns : List Nat) :
    (op.sem ns).isSome = (ns.length == op.arity) := by
  cases op <;> rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> rfl

theorem mem_all (op : NatOp) : op ∈ all := by
  cases op <;> simp [all]

/-! ## Lean's edge cases, stated -/

/-- Division by zero is `0`. -/
theorem sem_div_zero (a : Nat) : div.sem [a, 0] = some (.nat 0) := by
  show some (NatResult.nat (a / 0)) = some (.nat 0)
  rw [Nat.div_zero]

/-- Remainder by zero is the dividend. -/
theorem sem_mod_zero (a : Nat) : mod.sem [a, 0] = some (.nat a) := by
  show some (NatResult.nat (a % 0)) = some (.nat a)
  rw [Nat.mod_zero]

/-- Subtraction truncates at `0`. -/
theorem sem_sub_of_le {a b : Nat} (h : a ≤ b) : sub.sem [a, b] = some (.nat 0) := by
  show some (NatResult.nat (a - b)) = some (.nat 0)
  rw [Nat.sub_eq_zero_of_le h]

/-- The predecessor of `0` is `0`. -/
theorem sem_pred_zero : pred.sem [0] = some (.nat 0) := rfl

/-- The predecessor is subtraction of one. -/
theorem sem_pred (a : Nat) : pred.sem [a] = some (.nat (a - 1)) := rfl

/-- `log2 0 = 0`. -/
theorem sem_log2_zero : log2.sem [0] = some (.nat 0) := by
  show some (NatResult.nat (Nat.log2 0)) = some (.nat 0)
  rw [Nat.log2_zero]

/-- `0 ^ 0 = 1`, and every power with exponent `0` is `1`. -/
theorem sem_pow_zero (a : Nat) : pow.sem [a, 0] = some (.nat 1) := by
  show some (NatResult.nat (a ^ 0)) = some (.nat 1)
  rw [Nat.pow_zero]

/-- `gcd 0 b = b` (so `gcd 0 0 = 0`). -/
theorem sem_gcd_zero_left (b : Nat) : gcd.sem [0, b] = some (.nat b) := by
  show some (NatResult.nat (Nat.gcd 0 b)) = some (.nat b)
  rw [Nat.gcd_zero_left]

/-- Left shift is multiplication by a power of two (there is no width). -/
theorem sem_shiftLeft (a b : Nat) : shiftLeft.sem [a, b] = some (.nat (a * 2 ^ b)) := by
  show some (NatResult.nat (a <<< b)) = some (.nat (a * 2 ^ b))
  rw [Nat.shiftLeft_eq]

/-- Right shift is division by a power of two. -/
theorem sem_shiftRight (a b : Nat) : shiftRight.sem [a, b] = some (.nat (a / 2 ^ b)) := by
  show some (NatResult.nat (a >>> b)) = some (.nat (a / 2 ^ b))
  rw [Nat.shiftRight_eq_div_pow]

end NatOp

end IxMP.Spec
