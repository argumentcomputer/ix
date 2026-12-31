import Ix.Cert.Aggr.V7ChildSource

/-! # The observed v7 binding discharge controller

Derive path lemmas from the declarations shared by the prepared generic
and fixed-key programs. At use sites the source check compares the whole
function declarations in the world of the execution.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let names := ["AggregationV7::aggr_discharge_binding", "AggregationV7::aggr_assert_same_context",
    "AggregationV7::aggr_parse_check_env", "AggregationV7::aggr_parse_binding",
    "AggregationV7::aggr_load_preimage"]
  let fs := dyn.environment.source.program.functions.filter (fun f => names.contains f.name)
  unless fs.length == names.length && fs.all (fun f =>
      fixed.environment.source.program.findFunction? f.name == some f) do
    throwError "generic and fixed v7 binding discharge functions must agree"
  let prog : Aiur.Generic.Program MultiStark.F := { functions := fs }
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Discharge prog [] .anonymous
  letI : Aiur.Generic.Derive.Target MultiStark.F := target "Discharge"
  Aiur.Generic.Derive.deriveLookup prog
  let (shared, text) ← Lean.ofExcept (renderPaths "Discharge" prog)
  Aiur.Generic.Derive.elabText "binding discharge names" shared
  Aiur.Generic.Derive.elabText "binding discharge paths" text
