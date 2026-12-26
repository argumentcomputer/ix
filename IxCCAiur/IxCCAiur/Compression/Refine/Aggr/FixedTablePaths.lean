import IxCCAiur.Compression.Refine.Aggr.FixedDispatch

/-! # Source paths for the fixed leaf's key table operations

Prepare the fixed template once. The generated path theorems use the
observed program's world, with an explicit function lookup. The circuit
count in the width check must come from that world's constant lookup.
The two manually inverted functions only need their quoted definitions.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let scan := ["circuit_memseg_width_fixed", "lookup_memseg_width_fixed",
    "system_rom_widths_fixed", "circuit_call_pulls_fixed", "lookup_is_call_pull_fixed",
    "circuit_unseg_rom_width_fixed", "circuit_unseg_rom_width_rest_fixed",
    "circuit_row_weights_fixed", "lookup_rom_pull_width_fixed",
    "node_is_main_cur_fixed", "node_is_neg_main_cur_fixed"]
  let width := ["assert_closure_widths_ok_fixed"]
  let qualify := fun (names : List String) => names.map ("FixedIxvmKey::" ++ ·)
  let all := qualify (["node_const_opt_fixed", "assert_batch_bounds_fixed"] ++ scan ++ width)
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => all.contains f.name
  unless selected.length == all.length do throwError "missing fixed table function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedTable.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  for group in [scan, width] do
    let names := qualify group
    let _ : Target MultiStark.F := extTarget names
    let run := ObsExt.run nt src (names.contains ·)
    unless run.derived.size == names.length do throwError "missing fixed table paths {repr run.skipped}"
    let paths := (adapt (extText names run) names).replace
      "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedTable."
    let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
      "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
    let paths := paths.replace "Refine.Aggr.FixedTable.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
    -- Nested segments can begin with a projected value in addition to an argument.
    let mut corrected := paths
    for decl in (paths.splitOn "inductive ").drop 1 do
      let some id := (decl.splitOn " ").head? | continue
      corrected := corrected.replace (id ++ " v") (id ++ " (s := s) v")
    if group == width then
      -- Generalize the sole global literal and require its actual lookup.
      let [before, after] := corrected.splitOn ".global_literal_inv Names."
        | throwError "expected one global lookup in fixed width check"
      let paths := before ++ ".global_literal_inv circuits\n" ++
        String.intercalate "\n" ((after.splitOn "\n").drop 1)
      let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
        "variable {s : Aiur.Generic.Source F} {count : F}"
      let paths := paths.replace "[(Value.field 0), (Value.field 0)]" "[(Value.field 0), (Value.field count)]"
      let paths := paths.replace ".Path (s := s)" ".Path (s := s) (count := count)"
      let paths := paths.replace ".obs (lookup :"
        (".obs (circuits : s.world.constant \"FixedIxvmKey::CIRCUITS\" " ++
          "(Aiur.Generic.Ty.subst [] .field) = .ok (.literal count)) (lookup :")
      elabText "fixed width path" paths
    else
      elabText "fixed table paths" corrected
