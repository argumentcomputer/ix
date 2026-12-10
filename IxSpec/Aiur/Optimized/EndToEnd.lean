import Aiur.Optimized.Grouping.Plan
import Aiur.Optimized.Activation

namespace Aiur.Optimized.Grouping

open Circuit

variable {F : Type} [Field F] [DecidableEq F]
variable {source : Circuit.System F} {id : String → Except String Nat}

/-- Every ungrouped single chip in the plan is well-formed both before and after
row-activation compilation. -/
def Plan.WellFormedActivation (plan : Plan source id) : Prop :=
  ∀ c ∈ plan.singles, c.wellFormed = true ∧ (Activation.compile c).wellFormed = true

instance (plan : Plan source id) : Decidable plan.WellFormedActivation := by
  unfold Plan.WellFormedActivation
  infer_instance

/-- Executable boolean checker for `Plan.WellFormedActivation`. -/
def Plan.checkWellFormedActivation (plan : Plan source id) : Bool :=
  plan.singles.all fun c => c.wellFormed && (Activation.compile c).wellFormed

end Aiur.Optimized.Grouping
