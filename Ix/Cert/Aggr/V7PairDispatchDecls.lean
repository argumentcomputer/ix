import Ix.Cert.Aggr.V7ChildSource

/-! Check the actual v7 public dispatcher under both preparations. -/

set_option autoImplicit false

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let fs := dyn.environment.source.program.functions.filter (fun f => f.name == MultiStark.aggregateV7Entry)
  unless fs.length == 1 && fs.all (fun f =>
      fixed.environment.source.program.findFunction? f.name == some f) do
    throwError "generic and fixed v7 public entrypoints must agree"
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.PairDispatch {functions := fs} [] .anonymous
