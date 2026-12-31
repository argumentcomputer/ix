import IxCCAiur.Compression.Oracle.DerivedObsGAggr
import IxCCAiur.Compression.Refine.Aggr.FixedPair
import IxCCAiur.Compression.Refine.Aggr.FixedBinding
import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry

/-! Generate the observed controller paths directly from the same
fixed template as the dispatch and range verifiers. Keep the generated
lemmas independent of the subsequent recursive soundness argument. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

section FixedShapesObsGDerive

open Aiur.Generic.Derive MultiStarkSource.Derive Lean Elab Command in
run_cmd do
  let targetNs := "RefineG.FixedShapesG.Paths"
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let .ok nt := ObsG.nameTable MultiStark.F | throwError "bad name table"
  let env ← getEnv

  let pairNames := [
    "Aggregation::aggr_wrap",
    "Aggregation::aggr_pair",
    "Aggregation::aggr_pair_structural"
  ]
  let bindNames := [
    "Aggregation::aggr_discharge_binding",
    "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join",
    "Aggregation::aggr_verify_bridge_cert",
    "Aggregation::aggr_dynamic_link",
    "Aggregation::aggr_discharge_eval"
  ]
  let rangeNames := [
    "Aggregation::aggr_child_range",
    "Aggregation::aggr_range_join",
    "Aggregation::aggr_range_root"
  ]

  let checkNames (d : ObsG.Derived) : CommandElabM Unit := do
    for (n, _, _) in d.abbrevs do
      unless env.contains (namesDecl n) do
        throwError "fixed shapes ObsG: `{d.name}` requires missing `Obs.Names.{n}`"
    for (n, _, _) in d.names do
      unless env.contains (namesDecl n) do
        throwError "fixed shapes ObsG: `{d.name}` requires missing `Obs.Names.{n}`"

  for (names, codePrefix) in [
    (pairNames, "Refine.Aggr.FixedPair.Code.Aggregation."),
    (rangeNames, "Refine.Aggr.FixedRangeEntry.Code.Aggregation.")
  ] do
    let _ : Target MultiStark.F := extTarget names
    let run := ObsG.run nt src (names.contains ·)
    unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
      throwError "fixed shapes ObsG failed for {names}: {run.report} / {run.failures}"
    for d in run.derived do checkNames d
    let text := Refine.Aggr.FixedDispatchG.adaptG
      (ObsG.text MultiStark.F run)
      (names.map fun n => (n, codePrefix ++ (n.splitOn "::").getLast!))
      [("MultiStarkSource.Aggregate.Aggregation.", codePrefix)]
      targetNs
    elabText "fixed shapes ObsG paths" text

  for name in bindNames do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsG.run nt src (· == name)
    unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == 1 do
      throwError "fixed binding ObsG failed for {name}: {run.report} / {run.failures}"
    for d in run.derived do checkNames d
    let mut text := Refine.Aggr.FixedDispatchG.adaptG
      (ObsG.text MultiStark.F run)
      [(name, "Refine.Aggr.FixedBinding.Code.Aggregation." ++ (name.splitOn "::").getLast!)]
      [("MultiStarkSource.Aggregate.Aggregation.", "Refine.Aggr.FixedBinding.Code.Aggregation.")]
      targetNs
    if name == "Aggregation::aggr_dynamic_link" || name == "Aggregation::aggr_discharge_eval" then
      let head :: rest := text.splitOn ".global_value_inv MultiStarkSource.Aggregate.Obs.Names."
        | throwError "fixed binding ObsG: expected one global_value_inv in {name}"
      unless rest.length == 1 do
        throwError "fixed binding ObsG: expected exactly one global_value_inv in {name}"
      text := head ++ ".global_value_inv oneOk\n" ++
        String.intercalate "\n" (((rest.headD "").splitOn "\n").drop 1)
      text := text.replace ".obsG (lookup :"
        (".obsG (oneOk : Refine.Aggr.FixedBinding.one s = some (.tuple " ++
          "[.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0])) (lookup :")
    elabText "fixed binding ObsG paths" text

end FixedShapesObsGDerive
