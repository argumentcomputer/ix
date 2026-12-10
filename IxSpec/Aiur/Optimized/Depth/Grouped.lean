import Aiur.Modules.Link
import Aiur.Generic.OpenSource
import Aiur.Optimized.Program
import Aiur.Optimized.Physical
import Aiur.Optimized.Depth.StructuralEndToEnd
import Aiur.Optimized.Grouping.Memo
import Aiur.Library.U32.Goldilocks
import Aiur.WireRelation
import Aiur.Memory.Representation
import Aiur.WireMemory
import Aiur.MemoryCorrectness

namespace Aiur.Modules

open Circuit Optimized

variable {F : Type} [Field F] [DecidableEq F]

/-- Call-depth-bounded counterpart of `Modules.Prepared.EvalFn`. -/
def Prepared.EvalFnBounded {program : Modules.Program F} (p : Modules.Prepared program)
    (d : Nat) (name : String) (args : List (SourceValue F))
    (value : SourceValue F) (heap : Heap F) : Prop :=
  ∃ entry, p.find? name = some entry ∧
    Generic.OpenSource.EvalFnBounded p.environment.source.world d entry.resolved.name args [] value heap

end Aiur.Modules
