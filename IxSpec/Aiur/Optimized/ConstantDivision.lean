import Aiur.Optimized.Basic

namespace Aiur.Optimized.Polynomial

variable {F : Type} [Field F] [DecidableEq F]

/-- Invert only a nonzero constant in the chosen field. The caller has already
lowered both operands, so their calls and memory effects remain present. -/
def constantInverse? (denominator : Polynomial F) : Option F :=
  match denominator.simplify with
  | .const value => if value = 0 then none else some value⁻¹
  | _ => none

end Aiur.Optimized.Polynomial
