import IxCCAiur.Compression.Oracle.DerivedObsGAggr
import IxCCAiur.Compression.Refine.Aggr.FixedShardPath

/-! # Oracle-parameterized path lemmas for the fixed-key shard verifier

Derives `PathG`, `obsG`, and the segmented `let`-match lemmas (`SegG_*` / `segG_*`) for
`FixedIxvmKey::verify_shard_fixed` via `Aiur.Generic.Derive.ObsG` into
`Refine.Aggr.FixedExtG.Paths`, generalized over an arbitrary prepared source
`s : Aiur.Generic.Source MultiStark.F` and key `S : StarkWire.SysKey`.

Each numeric global in `MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate`
(`PARAMS_0`..`PARAMS_6`, `CIRCUITS`) is tagged with a distinct literal before derivation
and rewritten to the corresponding field of `S`; the `HAS_COMMIT` branch in
`SegG_nuaxuiim` / `segG_nuaxuiim` retains the discriminator equality or disequality against
`Refine.Aggr.FixedShardPath.flag S.prepCommit`. The generated `obsG` lemma takes
`Refine.Aggr.FixedShardPath.constants s S = true` and a lookup proof against
`Refine.Aggr.FixedDispatch.closureOf` applied to the existing
`Refine.Aggr.FixedShardPath.Code.FixedIxvmKey.verify_shard_fixed` constant.

Reuses existing `MultiStarkSource.Aggregate.Obs.Names.*` and quoted `Code.*` declarations
without adding declarations under `MultiStarkSource.Aggregate.Obs.*`,
`Refine.Aggr.FixedDispatchG.*`, or `*.Code.*`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

section FixedShardDerive

set_option maxHeartbeats 120000000

open Aiur.Generic.Derive MultiStarkSource.Derive MultiStark.FixedIxvmKey Lean Elab Command in
run_cmd do
  let name := "FixedIxvmKey::verify_shard_fixed"
  let targetNs := "Refine.Aggr.FixedExtG.Paths"
  let fnConst := "Refine.Aggr.FixedShardPath.Code.FixedIxvmKey.verify_shard_fixed"
  let params := ["logBlowup", "capHeight", "logFinalPolyLen", "maxLogArity",
    "numQueries", "commitPowBits", "queryPowBits"]
  let fields := params.map (fun p => "S.params." ++ p) ++ ["(StarkWire.sysCircuitListLen S.circuits)"]
  let tags := (List.range 7).map (fun i => ("PARAMS_" ++ toString i, 88001 + i)) ++ [("CIRCUITS", 88008)]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries (patchFixedIxvmModule [] tags aggregateSourceFixedTemplate))
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let _ : Target MultiStark.F := extTarget [name]
  let .ok nt := ObsG.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsG.run nt src (· == name)
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == 1 do
    throwError "fixed shard ObsG: failed to derive `{name}`: {run.report} / {run.failures}"
  let env ← getEnv
  for d in run.derived do
    for (n, _, _) in d.abbrevs do
      unless env.contains (namesDecl n) do
        throwError "fixed shard ObsG: `{d.name}` requires missing `Obs.Names.{n}`"
  let mut paths := Refine.Aggr.FixedDispatchG.adaptG
    (ObsG.text MultiStark.F run)
    [(name, fnConst)]
    [("MultiStarkSource.Aggregate.FixedIxvmKey.",
      "Refine.Aggr.FixedShardPath.Code.FixedIxvmKey.")]
    targetNs
  paths := paths.replace "set_option maxHeartbeats 40000000"
    "set_option maxHeartbeats 120000000"
  paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    ("open Refine.Aggr.FixedShardPath (constants flag)\n" ++
     "variable {s : Aiur.Generic.Source F} {S : StarkWire.SysKey}")
  for (i, field) in fields.zipIdx.map Prod.swap do
    let marker := "Value.field " ++ toString (88001 + i)
    unless paths.contains marker do
      throwError "fixed shard ObsG: missing parameter tag {88001 + i}"
    paths := paths.replace marker ("Value.field " ++ field)
  let head :: tail := paths.splitOn ".global_literal_inv MultiStarkSource.Aggregate.Obs.Names."
    | throwError "fixed shard ObsG: missing globals"
  let literalArgs :=
    ["hc", "(eq_of_isLiteral p0)", "(eq_of_isLiteral p1)", "(eq_of_isLiteral p2)",
     "(eq_of_isLiteral p3)", "(eq_of_isLiteral p4)", "(eq_of_isLiteral p5)",
     "(eq_of_isLiteral p6)", "(eq_of_isLiteral nc)", "(eq_of_isLiteral nc)"]
  unless tail.length == literalArgs.length do
    throwError "fixed shard ObsG: unexpected global count {tail.length}"
  paths := head
  for (chunk, arg) in tail.zip literalArgs do
    paths := paths ++ ".global_literal_inv " ++ arg ++ "\n" ++
      String.intercalate "\n" ((chunk.splitOn "\n").drop 1)
  let checkedBinder := "(checked : constants s S = true) (lookup :"
  paths := paths.replace ".obsG (lookup :" (".obsG " ++ checkedBinder)
  paths := paths.replace ".PathG (s := s) isOracle "
    ".PathG (s := s) (S := S) isOracle "
  paths := paths.replace "  have d0 := ObsFnG.function_inv"
    ("  simp only [constants, Bool.and_eq_true, and_assoc] at checked\n" ++
     "  obtain ⟨p0, p1, p2, p3, p4, p5, p6, nc, hc⟩ := checked\n" ++
     "  have d0 := ObsFnG.function_inv")
  -- Only `SegG_nuaxuiim` reads a global (`HAS_COMMIT`); preserve its branch discriminator
  -- against `flag S.prepCommit` when the populated program takes either value.
  paths := paths.replace "SegG_nuaxuiim isOracle " "SegG_nuaxuiim (S := S) isOracle "
  paths := paths.replace ".segG_nuaxuiim {"
    (".segG_nuaxuiim (hc : s.world.constant \"FixedIxvmKey::HAS_COMMIT\" " ++
     "(Aiur.Generic.Ty.subst [] .field) = .ok (.literal (flag S.prepCommit))) {")
  paths := paths.replace ".segG_nuaxuiim d" ".segG_nuaxuiim (eq_of_isLiteral hc) d"
  paths := paths.replace "| n0\n      (hv_ouourmbv"
    ("| n0 (zero : Value.field (flag S.prepCommit) = (Value.field 0 : SourceValue F))\n" ++
     "      (hv_ouourmbv")
  paths := paths.replace "| other\n      (x__r :"
    ("| other (nz : Value.field (flag S.prepCommit) ≠ (Value.field 0 : SourceValue F))\n" ++
     "      (x__r :")
  paths := paths.replace "clear hv2260" "skip"
  paths := paths.replace ".SegG_nuaxuiim.n0 hv" ".SegG_nuaxuiim.n0 hv2260 hv"
  paths := paths.replace ".SegG_nuaxuiim.other _" ".SegG_nuaxuiim.other hne2279 _"
  elabText "fixed shard ObsG paths" paths

end FixedShardDerive

/-! ## Axiom checks -/

/-- info: 'Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::verify_shard_fixed».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::verify_shard_fixed».obsG

section Audit

set_option maxHeartbeats 8000000

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targetFn := "FixedIxvmKey::verify_shard_fixed"
  let expectedSuffixes := [
    "PathG", "obsG",
    "SegG_bkcbjuvi", "segG_bkcbjuvi",
    "SegG_uracmehk", "segG_uracmehk",
    "SegG_jakluetv", "segG_jakluetv",
    "SegG_nuaxuiim", "segG_nuaxuiim"
  ]
  let env ← getEnv
  let fnNs := (`Refine.Aggr.FixedExtG.Paths).str targetFn
  for suf in expectedSuffixes do
    let nm := fnNs.str suf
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
    if (`Refine.Aggr.FixedShardPath).isPrefixOf nm then
      throwError "unexpected declaration in `Refine.Aggr.FixedShardPath`: `{nm}`"
    if hasCodeComponent nm then
      throwError "unexpected `Code` declaration: `{nm}`"
    if (`Refine.Aggr.FixedExtG.Paths).isPrefixOf nm then
      unless fnNs.isPrefixOf nm do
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
