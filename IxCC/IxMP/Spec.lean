import IxMP.Spec.Limbs
import IxMP.Spec.Ops
import IxMP.Spec.Check
import IxMP.Spec.Arith
import IxMP.Spec.Word

/-!
# The specification of IxMP (`IxMP.Spec`)

What the certified numeric library means, shared by every backend (the x86 library, the Aiur
backend and the IxVM refinement): limb readings (`IxMP.Spec.Limbs`), the table of `Nat`
operations whose meaning is Lean's own function (`IxMP.Spec.Ops`), the result-checking
predicates (`IxMP.Spec.Check`) and the limb arithmetic every kernel proof uses
(`IxMP.Spec.Arith`).

**It imports nothing beyond Lean's prelude `Init`**: no Mathlib and nothing of the compiler, so that
any backend can import it. `IxCCTests.Fences.IxMPGuards` checks the import closure at build time.
Its theorems use only the standard axioms (`IxCCTests.Fences.IxMP`).
-/
