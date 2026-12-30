import Ix.Cert.MultiStarkSource.Obs.Names
import Ix.Cert.MultiStarkSource.Obs.MExtNames
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1
import Ix.Cert.MultiStarkSource.Obs.MEntry
import IxCCAiur.Compression.Refine.Aggr.FixedDispatch
import IxCCAiur.Compression.Refine.Aggr.FixedShardLoop
import Aiur.Generic.Derive.ObsG
import Aiur.Generic.Refinement.ObsG

/-! # Oracle-parameterized path lemmas for aggregation and fixed dispatch

Derives `«f».PathG` and `«f».obsG` (together with `«f».SegG*`/`«f».segG*` and, where
retained, `«f».PathXG`/`«f».obsxG`) via `Aiur.Generic.Derive.ObsG` for:

1. **Generic aggregator (`MultiStarkSource.Aggregate.source`)** into
   `MultiStarkSource.Aggregate.Obs`, reusing the existing world `W` and shared
   `MultiStarkSource.Aggregate.Obs.Names.*` declarations without redeclaring any of them:
   - the 16 `Aggregation::*` functions that reach `Aggregation::aggr_verify_child`,
     `StarkVerifier::batch_challenges`, or `StarkVerifier::verify_shard` (the entry
     `Aggregation::aggr_verify_child`, `Aggregation::aggr_child_check_env_digest`, all
     aggregation-shape controllers and helpers, and the range-leaf path),
   - the 3 small helper functions directly inverted in `Refine.Aggr.ChildCheck` and
     `Refine.Aggr.Cced` (`Aggregation::aggr_assert_digest`,
     `Aggregation::aggr_only_claim`, `Aggregation::aggr_load_sys`),
   - the aggregator entrypoint `MultiStark::ix_aggr`.

2. **Prepared fixed-key aggregator (`MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate`)**
   into `Refine.Aggr.FixedDispatchG.Paths`, generalized over an arbitrary prepared source
   `s : Aiur.Generic.Source MultiStark.F` with an explicit `lookup` hypothesis against
   `Refine.Aggr.FixedDispatch.closureOf`, reusing existing quoted code constants:
   - `Aggregation::aggr_child_check_env_digest`
   - `Aggregation::aggr_verify_child_fixed`
   - `FixedIxvmKey::verify_batch_at_fixed`
   - `FixedIxvmKey::verify_batch_fixed`
   - `FixedIxvmKey::verify_shards_fixed`
   - `MultiStark::ix_aggr`

None of the core verifier functions (`Transcript::*`, `Mmcs::*`, `Pcs::*`,
`StarkVerifier::*`) are declared here. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr.FixedDispatchG

open Aiur.Generic.Derive MultiStarkSource.Derive Lean Elab Command
open MultiStark (F)

/-- Derive and elaborate `ObsG` path lemmas for `names` from
`MultiStarkSource.Aggregate.source` into `MultiStarkSource.Aggregate.Obs`, verifying that
every referenced `Obs.Names.*` declaration is already present and that no function is
skipped or already declared. -/
private def deriveAggregateObsG (label : String) (names : List String)
    (heartbeats : Nat := 40000000) : CommandElabM Unit := do
  let _ : Target F := extTarget names
  let env ← getEnv
  for n in names do
    if env.contains (((`MultiStarkSource.Aggregate.Obs).str n).str "obsG") then
      throwError "{label}: `{n}.obsG` is declared already"
  let .ok nt := ObsG.nameTable F | throwError "{label}: bad name table"
  let run := ObsG.run nt MultiStarkSource.Aggregate.source (names.contains ·)
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
    throwError "{label}: failed to derive every function: {run.report} / {run.failures}"
  for d in run.derived do
    for (n, _, _) in d.abbrevs do
      unless env.contains (namesDecl n) do
        throwError "{label}: `{d.name}` requires missing `Obs.Names.{n}`"
    for (n, _, _) in d.names do
      unless env.contains (namesDecl n) do
        throwError "{label}: `{d.name}` requires missing `Obs.Names.{n}`"
  let text := (ObsG.text F run).replace "set_option maxHeartbeats 40000000"
    s!"set_option maxHeartbeats {heartbeats}"
  elabText label text

/-- Generalize `ObsG` path lemmas emitted for `MultiStarkSource.Aggregate.Obs` over an
arbitrary prepared source `{s : Aiur.Generic.Source F}` inside `targetNs`. Each `(name, fnConst)`
entry supplies the quoted `Aiur.Generic.Function F` constant used for the `lookup` hypothesis
via `Refine.Aggr.FixedDispatch.closureOf`, and `codeMap` rewrites module prefixes of function
constants accordingly. -/
def adaptG (input : String) (entries : List (String × String))
    (codeMap : List (String × String) :=
      [("MultiStarkSource.Aggregate.Aggregation.",
        "Refine.Aggr.FixedDispatch.Code.Aggregation."),
       ("MultiStarkSource.Aggregate.FixedIxvmKey.",
        "Refine.Aggr.FixedDispatch.Code.FixedIxvmKey.")])
    (targetNs : String := "Refine.Aggr.FixedDispatchG.Paths") : String := Id.run do
  let mut t := input.replace "MultiStarkSource.Aggregate.Obs" targetNs
  t := t.replace "open MultiStark (F)"
    ("open MultiStark (F)\nopen Refine.Aggr.FixedDispatch (closureOf)\n" ++
     "variable {s : Aiur.Generic.Source F}")
  t := t.replace "Names." "MultiStarkSource.Aggregate.Obs.Names."
  for (oldPrefix, newPrefix) in codeMap do
    t := t.replace oldPrefix newPrefix
  t := t.replace "ObsFnG W " "ObsFnG s.world "
  t := t.replace "ObsExprG W " "ObsExprG s.world "
  t := t.replace "W.typed " "s.world.typed "
  -- Pass `(s := s)` to every generated path/segment inductive whose definition uses `s`.
  let indIds := (input.splitOn "inductive ").drop 1 |>.filterMap fun decl =>
    (decl.splitOn " ").head?
  for id in indIds do
    let marker := s!"inductive {id} "
    match t.splitOn marker with
    | _ :: after :: _ =>
      let body := (after.splitOn "\ntheorem ").headD after
      let body := (body.splitOn "\n/-- ").headD body
      if (body.splitOn "s.world").length > 1 || (body.splitOn "(s := s)").length > 1 then
        t := t.replace (id ++ " isOracle ") (id ++ " (s := s) isOracle ")
    | _ => pure ()
  for (name, fConst) in entries do
    for suffix in ["obsG", "obsxG"] do
      t := t.replace (s!"theorem «{name}».{suffix} ")
        (s!"theorem «{name}».{suffix} (lookup : s.program.sourceFunction? \"{name}\" = " ++
         s!"some (Refine.Aggr.FixedDispatch.closureOf {fConst})) ")
    t := t.replace (s!"(s := MultiStarkSource.Aggregate.source) {fConst}.lookup") "(s := s) lookup"
    t := t.replace (s!"simp [{fConst}, ControlLower.hasControl]")
      (s!"simp [closureOf, {fConst}, ControlLower.hasControl]")
    t := t.replace (s!"simp only [{fConst}] at d0")
      (s!"simp only [closureOf, {fConst}] at d0")
  return t

end Refine.Aggr.FixedDispatchG

/-! ## Part 1: Generic aggregator (`MultiStarkSource.Aggregate.Obs`) -/

section AggregatePart1
set_option maxHeartbeats 80000000
run_cmd
  Refine.Aggr.FixedDispatchG.deriveAggregateObsG "aggregate ObsG (core and range)" [
    "Aggregation::aggr_assert_digest",
    "Aggregation::aggr_only_claim",
    "Aggregation::aggr_load_sys",
    "Aggregation::aggr_verify_child",
    "Aggregation::aggr_child_check_env_digest",
    "Aggregation::aggr_wrap",
    "Aggregation::aggr_child_range",
    "Aggregation::aggr_verify_range",
    "Aggregation::aggr_range_leaf",
    "Aggregation::aggr_range_join",
    "Aggregation::aggr_range_root"
  ]
end AggregatePart1

section AggregatePart2
set_option maxHeartbeats 120000000
run_cmd
  Refine.Aggr.FixedDispatchG.deriveAggregateObsG "aggregate ObsG (pair and binding)" [
    "Aggregation::aggr_pair",
    "Aggregation::aggr_pair_structural",
    "Aggregation::aggr_discharge_binding",
    "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join",
    "Aggregation::aggr_verify_bridge_cert",
    "Aggregation::aggr_dynamic_link"
  ]
end AggregatePart2

section AggregatePart3
set_option maxHeartbeats 240000000
run_cmd
  Refine.Aggr.FixedDispatchG.deriveAggregateObsG "aggregate ObsG (eval and entry)" [
    "Aggregation::aggr_discharge_eval",
    "MultiStark::ix_aggr"
  ] 120000000
end AggregatePart3

/-! ## Part 2: Fixed-controller overrides (`Refine.Aggr.FixedDispatchG.Paths`) -/

section FixedDispatchPart
set_option maxHeartbeats 120000000
open Aiur.Generic.Derive MultiStarkSource.Derive Lean Elab Command in
run_cmd do
  let dispatchEntries : List (String × String) := [
    ("Aggregation::aggr_child_check_env_digest",
      "Refine.Aggr.FixedDispatch.Code.Aggregation.aggr_child_check_env_digest"),
    ("Aggregation::aggr_verify_child_fixed",
      "Refine.Aggr.FixedDispatch.Code.Aggregation.aggr_verify_child_fixed"),
    ("FixedIxvmKey::verify_batch_at_fixed",
      "Refine.Aggr.FixedDispatch.Code.FixedIxvmKey.verify_batch_at_fixed"),
    ("FixedIxvmKey::verify_batch_fixed",
      "Refine.Aggr.FixedDispatch.Code.FixedIxvmKey.verify_batch_fixed")
  ]
  let shardLoopEntries : List (String × String) := [
    ("FixedIxvmKey::verify_shards_fixed",
      "Refine.Aggr.FixedShardLoop.Code.FixedIxvmKey.verify_shards_fixed")
  ]
  let entryEntries : List (String × String) := [
    ("MultiStark::ix_aggr",
      "MultiStarkSource.Aggregate.Entry.ix_aggr")
  ]
  let allNames := (dispatchEntries ++ shardLoopEntries ++ entryEntries).map (·.1)
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let _ : Target MultiStark.F := extTarget allNames
  let .ok nt := ObsG.nameTable MultiStark.F | throwError "bad name table"
  let env ← getEnv
  let elabGroup (label : String) (entries : List (String × String))
      (codeMap : List (String × String)) : CommandElabM Unit := do
    let names := entries.map (·.1)
    let run := ObsG.run nt src (names.contains ·)
    unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
      throwError "{label}: failed to derive every function: {run.report} / {run.failures}"
    for d in run.derived do
      for (n, _, _) in d.abbrevs do
        unless env.contains (namesDecl n) do
          throwError "{label}: `{d.name}` requires missing `Obs.Names.{n}`"
      for (n, _, _) in d.names do
        unless env.contains (namesDecl n) do
          throwError "{label}: `{d.name}` requires missing `Obs.Names.{n}`"
    let adapted := Refine.Aggr.FixedDispatchG.adaptG (ObsG.text MultiStark.F run) entries codeMap
    elabText label adapted
  elabGroup "fixed controller ObsG paths" dispatchEntries
    [("MultiStarkSource.Aggregate.Aggregation.",
      "Refine.Aggr.FixedDispatch.Code.Aggregation."),
     ("MultiStarkSource.Aggregate.FixedIxvmKey.",
      "Refine.Aggr.FixedDispatch.Code.FixedIxvmKey.")]
  elabGroup "fixed shard loop ObsG paths" shardLoopEntries
    [("MultiStarkSource.Aggregate.FixedIxvmKey.",
      "Refine.Aggr.FixedShardLoop.Code.FixedIxvmKey.")]
  elabGroup "fixed entry ObsG paths" entryEntries []
end FixedDispatchPart

/-! ## Axiom checks -/

/-- info: 'MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG

/-- info: 'MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obsG

/-- info: 'Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_fixed».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_fixed».obsG

/-- info: 'Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_child_check_env_digest».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_child_check_env_digest».obsG

/-- info: 'Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_verify_child_fixed».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_verify_child_fixed».obsG

/-- info: 'Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_shards_fixed».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_shards_fixed».obsG

section Audit
set_option maxHeartbeats 8000000
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let forbidden := ["Transcript::", "Mmcs::", "Pcs::", "StarkVerifier::"]
  let expectedAggr := [
    "Aggregation::aggr_assert_digest",
    "Aggregation::aggr_only_claim",
    "Aggregation::aggr_load_sys",
    "Aggregation::aggr_verify_child",
    "Aggregation::aggr_child_check_env_digest",
    "Aggregation::aggr_wrap",
    "Aggregation::aggr_child_range",
    "Aggregation::aggr_verify_range",
    "Aggregation::aggr_range_leaf",
    "Aggregation::aggr_range_join",
    "Aggregation::aggr_range_root",
    "Aggregation::aggr_pair",
    "Aggregation::aggr_pair_structural",
    "Aggregation::aggr_discharge_binding",
    "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join",
    "Aggregation::aggr_verify_bridge_cert",
    "Aggregation::aggr_dynamic_link",
    "Aggregation::aggr_discharge_eval",
    "MultiStark::ix_aggr"
  ]
  let expectedFixed := [
    "Aggregation::aggr_child_check_env_digest",
    "Aggregation::aggr_verify_child_fixed",
    "FixedIxvmKey::verify_batch_at_fixed",
    "FixedIxvmKey::verify_batch_fixed",
    "FixedIxvmKey::verify_shards_fixed",
    "MultiStark::ix_aggr"
  ]
  let env ← getEnv
  for f in expectedAggr do
    for suf in ["PathG", "obsG"] do
      let nm := ((`MultiStarkSource.Aggregate.Obs).str f).str suf
      unless env.contains nm do
        throwError "missing expected declaration `{nm}`"
  for f in expectedFixed do
    for suf in ["PathG", "obsG"] do
      let nm := ((`Refine.Aggr.FixedDispatchG.Paths).str f).str suf
      unless env.contains nm do
        throwError "missing expected declaration `{nm}`"
  let consts := env.constants.map₂.foldl (init := #[]) fun acc n ci => acc.push (n, ci)
  for (nm, ci) in consts do
    if (`MultiStarkSource.Aggregate.Obs.Names).isPrefixOf nm then
      throwError "unexpected declaration in `Obs.Names`: `{nm}`"
    if (`MultiStarkSource.Aggregate.Obs).isPrefixOf nm then
      let s := nm.toString
      for pref in forbidden do
        if (s.splitOn pref).length > 1 then
          throwError "unexpected core verifier declaration: `{nm}`"
    match ci with
    | .axiomInfo _ | .opaqueInfo _ | .quotInfo _ =>
        throwError "unexpected axiom/opaque/quot declaration: `{nm}`"
    | .thmInfo _ =>
        let axs ← Lean.collectAxioms nm
        for a in axs do
          unless allowed.contains a do
            throwError "unexpected axiom `{a}` in `{nm}` (axioms: {axs.toList})"
    | .defnInfo v =>
        match v.safety with
        | .safe => pure ()
        | .partial | .unsafe => throwError "non-safe definition: `{nm}`"
    | .inductInfo v => if v.isUnsafe then throwError "unsafe inductive: `{nm}`"
    | .ctorInfo v => if v.isUnsafe then throwError "unsafe constructor: `{nm}`"
    | .recInfo v => if v.isUnsafe then throwError "unsafe recursor: `{nm}`"
end Audit
