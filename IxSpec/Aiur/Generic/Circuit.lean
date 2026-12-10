import Aiur.Generic.Specialize
import Aiur.Inlining.Program
import Aiur.Circuit.Stats

namespace Aiur.Generic

variable {F : Type} [Field F] [DecidableEq F]
variable {s : Source F} {entries : List String}

/-- The original declaration controls every concrete instance of a helper. -/
def Specialized.inlineNames (q : Specialized s entries) : List String :=
  q.program.functions.filterMap fun f =>
    match Instance.ofSymbol f.name with
    | .error _ => none
    | .ok key => if (s.program.findFunction? key.name).any (·.isInline) then some f.name else none

end Aiur.Generic
