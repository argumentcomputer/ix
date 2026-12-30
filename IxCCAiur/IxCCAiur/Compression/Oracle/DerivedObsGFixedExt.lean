import IxCCAiur.Compression.Oracle.DerivedObsGAggr
import IxCCAiur.Compression.Refine.Aggr.FixedChallenge
import IxCCAiur.Compression.Refine.Aggr.FixedInterval

/-! # Oracle-parameterized path lemmas for fixed-key challenge and range verification

Derives `«f».PathG` and `«f».obsG` via `Aiur.Generic.Derive.ObsG` into
`Refine.Aggr.FixedExtG.Paths` for the prepared fixed-key aggregator template
(`MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate`), generalized over an arbitrary
prepared source `s : Aiur.Generic.Source MultiStark.F` with an explicit `lookup` hypothesis
against `Refine.Aggr.FixedDispatch.closureOf`:

* `FixedIxvmKey::batch_challenges_fixed` (reusing
  `Refine.Aggr.FixedChallenge.Code.FixedIxvmKey.batch_challenges_fixed` and generalizing
  the `FixedIxvmKey::TLIMBS` constant lookup over `{constant : MultiStark.F}`).
* `Aggregation::aggr_verify_range_fixed` (reusing
  `Refine.Aggr.FixedInterval.Code.Aggregation.aggr_verify_range_fixed`).

Reuses existing `MultiStarkSource.Aggregate.Obs.Names.*` and quoted `Code.*` declarations
without adding declarations under `MultiStarkSource.Aggregate.Obs.*`,
`Refine.Aggr.FixedDispatchG.*`, or `*.Code.*`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

section FixedExtDerive

set_option maxHeartbeats 80000000

open Aiur.Generic.Derive MultiStarkSource.Derive Lean Elab Command in
run_cmd do
  let batch := "FixedIxvmKey::batch_challenges_fixed"
  let range := "Aggregation::aggr_verify_range_fixed"
  let targetNs := "Refine.Aggr.FixedExtG.Paths"
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let _ : Target MultiStark.F := extTarget [batch, range]
  let .ok nt := ObsG.nameTable MultiStark.F | throwError "bad name table"
  let env ← getEnv

  -- `FixedIxvmKey::batch_challenges_fixed`
  let batchRun := ObsG.run nt src (· == batch)
  unless batchRun.failures.isEmpty && batchRun.skipped.isEmpty && batchRun.derived.size == 1 do
    throwError "fixed challenge ObsG: failed to derive `{batch}`: {batchRun.report} / {batchRun.failures}"
  let mut batchText := Refine.Aggr.FixedDispatchG.adaptG
    (ObsG.text MultiStark.F batchRun)
    [(batch, "Refine.Aggr.FixedChallenge.Code.FixedIxvmKey.batch_challenges_fixed")]
    [("MultiStarkSource.Aggregate.FixedIxvmKey.",
      "Refine.Aggr.FixedChallenge.Code.FixedIxvmKey.")]
    targetNs
  let [before, after] := batchText.splitOn ".global_literal_inv MultiStarkSource.Aggregate.Obs.Names."
    | throwError "fixed challenge ObsG: expected one fixed literal in `{batch}`"
  batchText := before ++ ".global_literal_inv literal\n" ++
    String.intercalate "\n" ((after.splitOn "\n").drop 1)
  batchText := batchText.replace "variable {s : Aiur.Generic.Source F}"
    "variable {s : Aiur.Generic.Source F} {constant : F}"
  let litBinder :=
    "(literal : s.world.constant \"FixedIxvmKey::TLIMBS\" " ++
    "(Aiur.Generic.Ty.subst [] .field) = .ok (.literal constant)) (lookup :"
  batchText := batchText.replace ".obsG (lookup :" (".obsG " ++ litBinder)
  batchText := batchText.replace ".obsxG (lookup :" (".obsxG " ++ litBinder)
  batchText := batchText.replace ".PathG (s := s) isOracle "
    ".PathG (s := s) (constant := constant) isOracle "
  batchText := batchText.replace ".PathXG (s := s) isOracle "
    ".PathXG (s := s) (constant := constant) isOracle "
  unless batchText.contains "[(Value.field 0), (Value.field 0)]" do
    throwError "fixed challenge ObsG: missing `TLIMBS` argument template in `{batch}`"
  batchText := batchText.replace "[(Value.field 0), (Value.field 0)]"
    "[(Value.field 0), (Value.field constant)]"
  elabText "fixed challenge ObsG paths" batchText

  -- `Aggregation::aggr_verify_range_fixed`
  let rangeRun := ObsG.run nt src (· == range)
  unless rangeRun.failures.isEmpty && rangeRun.skipped.isEmpty && rangeRun.derived.size == 1 do
    throwError "fixed range ObsG: failed to derive `{range}`: {rangeRun.report} / {rangeRun.failures}"
  for d in rangeRun.derived do
    for (n, _, _) in d.abbrevs do
      unless env.contains (namesDecl n) do
        throwError "fixed range ObsG: `{d.name}` requires missing `Obs.Names.{n}`"
    for (n, _, _) in d.names do
      unless env.contains (namesDecl n) do
        throwError "fixed range ObsG: `{d.name}` requires missing `Obs.Names.{n}`"
  let rangeText := Refine.Aggr.FixedDispatchG.adaptG
    (ObsG.text MultiStark.F rangeRun)
    [(range, "Refine.Aggr.FixedInterval.Code.Aggregation.aggr_verify_range_fixed")]
    [("MultiStarkSource.Aggregate.Aggregation.",
      "Refine.Aggr.FixedInterval.Code.Aggregation.")]
    targetNs
  elabText "fixed range ObsG paths" rangeText

end FixedExtDerive

/-! ## Axiom checks -/

/-- info: 'Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::batch_challenges_fixed».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::batch_challenges_fixed».obsG

/-- info: 'Refine.Aggr.FixedExtG.Paths.«Aggregation::aggr_verify_range_fixed».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedExtG.Paths.«Aggregation::aggr_verify_range_fixed».obsG

section Audit

set_option maxHeartbeats 8000000

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let expected := [
    "FixedIxvmKey::batch_challenges_fixed",
    "Aggregation::aggr_verify_range_fixed"
  ]
  let env ← getEnv
  for f in expected do
    for suf in ["PathG", "obsG"] do
      let nm := ((`Refine.Aggr.FixedExtG.Paths).str f).str suf
      unless env.constants.map₂.contains nm do
        throwError "missing expected declaration `{nm}`"
  let rec hasCodeComponent : Name → Bool
    | .anonymous => false
    | .str p s => s == "Code" || hasCodeComponent p
    | .num p _ => hasCodeComponent p
  let consts := env.constants.map₂.foldl (init := #[]) fun acc n ci => acc.push (n, ci)
  for (nm, ci) in consts do
    if (`MultiStarkSource.Aggregate.Obs).isPrefixOf nm then
      throwError "unexpected declaration in `MultiStarkSource.Aggregate.Obs`: `{nm}`"
    if (`Refine.Aggr.FixedDispatchG).isPrefixOf nm then
      throwError "unexpected declaration in `Refine.Aggr.FixedDispatchG`: `{nm}`"
    if hasCodeComponent nm then
      throwError "unexpected `Code` declaration: `{nm}`"
    if (`Refine.Aggr.FixedExtG.Paths).isPrefixOf nm then
      unless expected.any fun f => ((`Refine.Aggr.FixedExtG.Paths).str f).isPrefixOf nm do
        throwError "unexpected declaration in `Refine.Aggr.FixedExtG.Paths`: `{nm}`"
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
