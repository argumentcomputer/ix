import Ix.Cert.Aggr.V7ChildSource

/-! Full-width four-child aggregation. Extract the two controllers from the
same programs as the child decoder. Both preparations must agree on the
controller bodies, including all four slot numbers and output bindings. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

def quadNames : List String :=
  ["AggregationV7::aggr_quad_v7", "AggregationV7::aggr_quad_structural_v7"]

end Ix.Cert.Aggr.V7Child

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let fs := dyn.environment.source.program.functions.filter (fun f => quadNames.contains f.name)
  unless fs.length == quadNames.length && fs.all (fun f =>
      fixed.environment.source.program.findFunction? f.name == some f) do
    throwError "generic and fixed v7 quad programs must agree"
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Quad {functions := fs} [] .anonymous
