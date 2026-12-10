import Aiur.Optimized.Basic

namespace Aiur.Optimized.Polynomial

variable {F : Type} [Field F] [DecidableEq F]

/-- A deliberately conservative, executable polynomial identity check. The
optimizer preserves expression order, so ring expansion is unnecessary. -/
def normalForm (expr : Polynomial F) : Polynomial F := expr.simplify

def Identical (left right : Polynomial F) : Prop := left.normalForm = right.normalForm

instance (left right : Polynomial F) : Decidable (Identical left right) := by
  unfold Identical
  infer_instance

end Aiur.Optimized.Polynomial
