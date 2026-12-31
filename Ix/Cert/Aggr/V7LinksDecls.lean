import Ix.Cert.Aggr.V7ChildSource

/-! # Prepared v7 paths for external linking and evaluation discharge

Check equality of every selected function body between the generic
and fixed programs before generating its path eliminator.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

namespace Ix.Cert.Aggr.V7Child
open Aiur Generic SourceSemantics
open _root_.MultiStark (F)

/-- These two bodies read a compound constant. Matching their function
syntax alone cannot establish the value in the actual source world. -/
def linkOne (s : Source F) : Bool :=
  constValue s.world 16 (.global "UInt64::ONE" (some (.array .field 8))) ==
    some (.tuple [.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0])

theorem linkOne_eq {ctx : Checked} (ok : linkOne ctx.src = true) :
    constValue (W ctx) 16 (.global "UInt64::ONE" (some (.array .field 8))) =
      some (.tuple [.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0]) :=
  eq_of_beq ok

end Ix.Cert.Aggr.V7Child

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let names := ["AggregationV7::aggr_discharge_eval",
    "AggregationV7::aggr_dynamic_link",
    "AggregationV7::aggr_parse_dynamic_link",
    "AggregationV7::aggr_parse_eval_assumption",
    "AggregationV7::aggr_parse_eval_discharge_out",
    "AggregationV7::aggr_parse_eval_assumed",
    "AggregationV7::aggr_verify_bridge_cert"]
  let fs := dyn.environment.source.program.functions.filter (fun f => names.contains f.name)
  unless fs.length == names.length && fs.all (fun f =>
      fixed.environment.source.program.findFunction? f.name == some f) do
    throwError "generic and fixed v7 external linking and evaluation discharge functions must agree"
  let prog : Aiur.Generic.Program MultiStark.F := { functions := fs }
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Links prog [] .anonymous
  letI : Aiur.Generic.Derive.Target MultiStark.F := target "Links"
  Aiur.Generic.Derive.deriveLookup prog
  unless linkOne dyn.environment.source && linkOne fixed.environment.source do
    throwError "UInt64::ONE must denote the little-endian eight-byte one in both sources"
  -- The renderer uses the template to choose a pattern. Replace its closed
  -- lookup lemma with the checked lookup in the world of the observed run.
  let (shared, text) ← Lean.ofExcept (renderPaths "Links"
    { prog with consts := dyn.environment.source.program.consts })
  let [fact] := (shared.splitOn "\n").filter (·.contains "SourceSemantics.constValue W ")
    | throwError "expected one compound constant in the link controllers"
  unless fact.contains "\"UInt64::ONE\"" do throwError "unexpected link constant"
  let some factName := (fact.splitOn " ")[1]? | throwError "missing lemma name"
  let old := "Names." ++ factName
  unless (text.splitOn old).length == 3 do throwError "expected two uses of UInt64::ONE"
  let mut body := text.replace old "(linkOne_eq (ctx := ctx) unitOk)"
  for f in ["aggr_dynamic_link", "aggr_discharge_eval"] do
    let ev := "(ev : ObsFn (W ctx) \"AggregationV7::" ++ f ++ "\" "
    body := body.replace ev ("(unitOk : linkOne ctx.src = true) " ++ ev)
  Aiur.Generic.Derive.elabText "link names" (shared.replace fact "")
  Aiur.Generic.Derive.elabText "link paths" body
