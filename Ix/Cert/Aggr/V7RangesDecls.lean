import Ix.Cert.Aggr.V7ChildSource

/-! # Prepared controllers for v7 shard ranges

Range joins and the wire readers agree in both programs. Leaf and
root verification use distinct generic and fixed-key bodies.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let source := dyn.environment.source.program
  let fsource := fixed.environment.source.program
  let commonNames := ["AggregationV7::aggr_range_join","AggregationV7::aggr_load_preamble_v7",
    "AggregationV7::aggr_output_range_v7","AggregationV7::aggr_child_range_v7",
    "AggregationV7::aggr_parse_range_v7"]
  let variants := ["AggregationV7::aggr_range_leaf","AggregationV7::aggr_range_root"]
  let commonFns := source.functions.filter (fun f => commonNames.contains f.name)
  let generic := source.functions.filter (fun f => variants.contains f.name)
  let pinned := fsource.functions.filter (fun f => variants.contains f.name)
  unless commonFns.length == commonNames.length && commonFns.all
      (fun f => fsource.findFunction? f.name == some f) do
    throwError "missing shared v7 range function or different body"
  unless generic.length == 2 && pinned.length == 2 do
    throwError "incomplete v7 range controllers"
  for (group,fs) in [("Ranges",commonFns),("RangeDynamic",generic),("RangeFixed",pinned)] do
    let prog : Aiur.Generic.Program MultiStark.F := { functions := fs }
    MultiStarkSource.Elab.emitPrepared (`Ix.Cert.Aggr.V7Child |>.str group) prog [] .anonymous
    letI : Aiur.Generic.Derive.Target MultiStark.F := target group
    Aiur.Generic.Derive.deriveLookup prog
    let (shared,text) ← Lean.ofExcept (renderPaths group prog)
    Aiur.Generic.Derive.elabText (group ++ " names") shared
    Aiur.Generic.Derive.elabText (group ++ " paths") text
