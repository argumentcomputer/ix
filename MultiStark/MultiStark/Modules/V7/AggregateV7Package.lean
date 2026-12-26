import MultiStark.Program
import MultiStark.FunctionGroups
import Aiur.Artifact
import Aiur.Trace.Export

/-! Compiled Protocol `v7` recursive aggregator package (`MultiStark::ix_aggr_v7`),
parallel to `MultiStark.Package` without touching `Package.lean`. -/

namespace MultiStark.V7
open Aiur

/-- Compile `MultiStark.aggregateV7Program` (`MultiStark::ix_aggr_v7`) into an
`Aiur.Artifact` package (bytecode + optional certified circuits and witness population plans). -/
def compileAggregateV7Package
    (groups : List (String × List String) := MultiStark.aggregateV7FunctionGroups)
    (trace : Bool := true) : IO ByteArray := do
  let prepared ← IO.ofExcept (Modules.prepare MultiStark.aggregateV7Program [MultiStark.aggregateV7Entry])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallel MultiStark.modulus ZMod.val
        prepared.environment.source prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported MultiStark.modulus ZMod.val circuits)

end MultiStark.V7
