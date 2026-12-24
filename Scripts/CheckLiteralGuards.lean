import IxCK.Kernel.Verify.EqFast

/-! Check arithmetic acceleration at the host and first-order checker boundaries.
All large operands are symbolic. The checks never construct a large result. -/

open Ix.Kernel

set_option autoImplicit false

namespace CheckLiteralGuards

/-- Neither evaluator accelerates a left shift wider than the fixed cap. -/
example {md : Mode} (a b : Nat) (h : b > 16777216) :
    natOpResultExec (natShiftLeftName : Key md) a b = none ∧
    natOpResultFO (natShiftLeftName : Key md) a b = none := by
  rw [natOpResultFO_eq]
  simp [natOpResultExec, h]

/-- Both evaluators allow the boundary shift itself. -/
example {md : Mode} (a : Nat) :
    natOpResultFO (natShiftLeftName : Key md) a 16777216 =
      natOpResult natShiftLeftName a 16777216 := by
  have h : (natShiftLeftName : Key md) ≠ natPowName := by cases md <;> decide
  rw [natOpResultFO_eq]
  simp [natOpResultExec, h]

/-- Both the exponent bound and the base-dependent size check apply. -/
example {md : Mode} (a b : Nat)
    (h : b > 16777216 ∨ (a > 2 ∧ b > 1 ∧ Nat.shiftRight a (16777216 / b) > 0)) :
    natOpResultExec (natPowName : Key md) a b = none ∧
    natOpResultFO (natPowName : Key md) a b = none := by
  rw [natOpResultFO_eq]
  rcases h with h | ⟨ha, hb, hs⟩
  · simp [natOpResultExec, h]
  · simp [natOpResultExec, ha, hb]
    exact fun _ h => False.elim ((Nat.ne_of_gt hs) h)

/-- A small literal operation still reduces on both paths. -/
example : natOpResultExec (natPowName : Key .anon) 3 3 = some (.lit (.natVal 27)) ∧
    natOpResultFO (natShiftLeftName : Key .anon) 3 3 = some (.lit (.natVal 24)) := by
  decide

end CheckLiteralGuards
