import Aiur.Modules.Link
import Aiur.Generic.SourceSemantics

namespace Aiur.Modules
variable {F : Type} [Field F] [DecidableEq F] {program : Program F}

def Prepared.EvalFn (p : Prepared program) (name : String) (args : List (SourceValue F))
    (value : SourceValue F) (heap : Heap F) : Prop :=
  ∃ entry, p.find? name = some entry ∧
    Generic.SourceSemantics.EvalFn p.environment.source.world entry.resolved.name args [] value heap

end Aiur.Modules
