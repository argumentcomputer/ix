import Ix.Cert.Aggr.V7ChildSource

/-! # Cross-binding and catalog join controllers

Generate path lemmas from the prepared v7 source. The generic and fixed
programs must agree on all selected bodies, including the context and
catalog helpers. The caller checks these bodies in the observed world.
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
  let names := ["AggregationV7::aggr_cross_binding", "AggregationV7::aggr_catalog_join",
    "AggregationV7::aggr_catalog_part", "AggregationV7::aggr_context_class",
    "AggregationV7::aggr_assert_same_context_base",
    "AggregationV7::aggr_assert_axioms_merge", "AggregationV7::aggr_parse_check_env",
    "AggregationV7::aggr_load_preimage", "AggregationV7::aggr_parse_catalog",
    "AggregationV7::aggr_load_canonical_tree", "AggregationV7::aggr_assert_union"]
  let fs := dyn.environment.source.program.functions.filter (fun f => names.contains f.name)
  unless fs.length == names.length && fs.all (fun f =>
      fixed.environment.source.program.findFunction? f.name == some f) do
    throwError "generic and fixed v7 cross-binding and catalog functions must agree"
  let prog : Aiur.Generic.Program MultiStark.F := { functions := fs }
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Catalog prog [] .anonymous
  letI : Aiur.Generic.Derive.Target MultiStark.F := target "Catalog"
  Aiur.Generic.Derive.deriveLookup prog
  let (shared, text) ← Lean.ofExcept (renderPaths "Catalog" prog)
  Aiur.Generic.Derive.elabText "catalog names" shared
  Aiur.Generic.Derive.elabText "catalog paths" text
