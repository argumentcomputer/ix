import Aiur.Optimized.Grouping.Layout

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def Member.Shape (m : Member F) : Prop :=
  m.selector = m.columns[m.sourceSelector]?.getD 0 ∧ m.sourceSelector ∈ m.privateCols

instance (m : Member F) : Decidable m.Shape := by unfold Member.Shape; infer_instance

def selected (mode : Option Nat) (m : Member F) : F :=
  if mode = some m.selector then 1 else 0

end Aiur.Optimized.Grouping
