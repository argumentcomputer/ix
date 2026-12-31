import Ix.Cert.Aggr.V7ChildSource

/-! Extract the binary join controllers from the actual v7 program. The two
preparations must have identical function bodies for both variants. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

def pairNames : List String :=
  ["AggregationV7::aggr_pair", "AggregationV7::aggr_pair_structural"]

end Ix.Cert.Aggr.V7Child

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let fs := dyn.environment.source.program.functions.filter (fun f => pairNames.contains f.name)
  unless fs.length == pairNames.length && fs.all (fun f =>
      fixed.environment.source.program.findFunction? f.name == some f) do
    throwError "generic and fixed v7 pair controllers must agree"
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Pair {functions := fs} [] .anonymous
