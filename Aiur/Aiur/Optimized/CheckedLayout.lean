import Aiur.Optimized.AliasCertificate
import Aiur.Optimized.AllocationCertificate
import Aiur.Optimized.Propagation
import Aiur.Optimized.ScopedPropagation
import Aiur.Optimized.ConstraintElimination
import Aiur.Optimized.LookupMerging

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

def ScopedChip.Realizes (source : ScopedChip F) (physical : Circuit.Chip F) : Prop :=
  ∀ rom conclusion premises,
    (∃ p', p'.Perm premises ∧ source.Rule rom conclusion p') ↔
      (∃ p', p'.Perm premises ∧ physical.LocalRule rom conclusion p')

theorem realizes_emit {source logical : ScopedChip F} {layout : ColumnLayout}
    (same : source.Equivalent logical) (allocation : Allocation.Certificate logical layout)
    (formed : (emitChip logical layout).wellFormed = true) : source.Realizes (emitChip logical layout) := by
  intro rom conclusion premises
  constructor
  · rintro ⟨p', hperm, hrule⟩
    obtain ⟨a, valid, root, calls⟩ := (same.rule_iff rom conclusion p').mp hrule
    obtain ⟨row, name, valid, root', calls'⟩ := allocation.complete rom a formed valid
    exact ⟨p', hperm, row, name, valid, root'.trans root, calls'.trans calls⟩
  · rintro ⟨p', hperm, row, _, valid, root, calls⟩
    refine ⟨p', hperm, (same.rule_iff rom conclusion p').mpr ?_⟩
    exact ⟨_, ((emitChip_validRow logical layout rom row).mp valid).2.2,
      (emitChip_receive logical layout row).symm.trans root,
      (emitChip_premises logical layout row).symm.trans calls⟩

structure CheckedLayout (source : ScopedChip F) extends LaidOutChip F where
  equivalent : source.Realizes chip
  name_eq : chip.name = source.name
  inputTypes : chip.inputs.map WireValue.type = source.inputs.map WireValue.type
  outputType : chip.output.type = source.output.type

/-- Pre-degree scoped-chip simplification (`Alias` + `ScopedPropagation` +
`ConstraintElimination`). Independent of `config.maxDegree`, so per-chip
degree-budget search runs it once and shares the certified result across all
candidate degree caps. -/
def preDegree (config : Config) (chip : ScopedChip F) : Except String (Degree.Checked chip) := do
  let aliases ← Alias.checkedResolve chip
  let propagated ← if config.propagateScopes then ScopedPropagation.run aliases.chip
    else pure (ScopedPropagation.identity aliases.chip)
  let simplified := if config.simplifyConstraints then ConstraintElimination.run propagated.chip
    else ScopedPropagation.identity propagated.chip
  return {
    chip := simplified.chip
    equivalent := aliases.equivalent.trans (propagated.equivalent.trans simplified.equivalent)
    name_eq := simplified.name_eq.trans (propagated.name_eq.trans aliases.name_eq)
    inputs_eq := simplified.inputs_eq.trans (propagated.inputs_eq.trans aliases.inputs_eq)
    output_eq := simplified.output_eq.trans (propagated.output_eq.trans aliases.output_eq) }

/-- Certified layout together with the degree-reduction definition state and
post-propagation compaction column map, allowing trace export to build its
companion `Replay` directly from the certified run without re-running layout. -/
structure CheckedLayoutWithReplay (source : ScopedChip F) extends CheckedLayout source where
  degreeState : Degree.State F
  columns : List Witness
  matAssigns : List (Circuit.ArithExpr F) := []

def checkedLayOutFromPreWithReplay (config : Config) (chip : ScopedChip F)
    (pre : Degree.Checked chip) : Except String (CheckedLayoutWithReplay chip) := do
  let degreeState ← Degree.boundState config pre.chip
  let logical := degreeState.chip
  unless logical.wellScoped do throw s!"auxiliary escaped its activation scope in {chip.name}"
  let layout := allocateColumns config logical
  let physical := emitChip logical layout
  if allocation : Allocation.Certificate logical layout then
    let ⟨⟨degreeEquiv, degreeNameEq, degreeInputsEq, degreeOutputEq⟩⟩ ←
      Degree.certifyStateWithControl pre.chip degreeState allocation.1
    if formed : physical.wellFormed = true then
      let lookups := LookupMerging.runWithControl config logical layout allocation.1
      let propPair : Except String (Propagation.Checked lookups.chip × List Witness) :=
        if config.propagateValues then
          Propagation.runWithColumns lookups.chip
        else
          .ok (Propagation.Checked.identity lookups.chip, List.range lookups.chip.numVars)
      let (propagatedValues, columns) ← propPair
      if propFormed : propagatedValues.chip.wellFormed = true then
        let (matChecked, matAssigns) :=
          if config.mergeLookups && !logical.choices.isEmpty then
            MaterializeLookupArgs.run propagatedValues.chip propFormed
          else
            (.identity propagatedValues.chip, [])
        let values : Propagation.Checked physical := {
          chip := matChecked.chip
          equivalent := lookups.equivalent.trans (propagatedValues.equivalent.trans matChecked.equivalent)
          name_eq := matChecked.name_eq.trans (propagatedValues.name_eq.trans lookups.name_eq)
          inputTypes := matChecked.inputTypes.trans (propagatedValues.inputTypes.trans lookups.inputTypes)
          outputType := matChecked.outputType.trans (propagatedValues.outputType.trans lookups.outputType) }
        let lookupCap := if config.mergeLookups && !logical.choices.isEmpty then 2 else 1
        if finalFormed : values.chip.wellFormed = true then
          if values.chip.stats.maxConstraintDegree > config.maxDegree || values.chip.stats.maxLookupDegree > lookupCap ||
              values.chip.maxLookupGuardDegree > 1 then
            throw s!"degree reduction failed in {chip.name}"
          return {
            logical, layout, chip := values.chip
            equivalent := fun rom root premises =>
              (realizes_emit (pre.equivalent.trans degreeEquiv)
                allocation formed rom root premises).trans
                (values.equivalent.localRule formed finalFormed rom root premises)
            name_eq := values.name_eq.trans (degreeNameEq.trans pre.name_eq)
            inputTypes := values.inputTypes.trans (by
              simp [physical, emitChip, logical, degreeInputsEq, pre.inputs_eq,
                List.map_map, Function.comp_def])
            outputType := values.outputType.trans (by
              simp [physical, emitChip, logical, degreeOutputEq, pre.output_eq])
            degreeState
            columns
            matAssigns }
        else throw s!"invalid materialized layout in {chip.name}"
      else throw s!"invalid propagated layout in {chip.name}"
    else throw s!"invalid optimized layout in {chip.name}"
  else throw s!"invalid column-allocation certificate in {chip.name}"

def checkedLayOut (config : Config) (chip : ScopedChip F) : Except String (CheckedLayout chip) := do
  let pre ← preDegree config chip
  return (← checkedLayOutFromPreWithReplay config chip pre).toCheckedLayout

def layOut (config : Config) (chip : ScopedChip F) : Except String (LaidOutChip F) :=
  (checkedLayOut config chip).map CheckedLayout.toLaidOutChip

/-- The actual layout pipeline preserves the entire local rule: selector
elimination, scoped propagation, degree reduction, sharing, emission, quadratic lookup merging, branch outputs, value propagation,
and compaction. -/
theorem layOut_correct {config : Config} {source : ScopedChip F} {result : LaidOutChip F}
    (compiled : layOut config source = .ok result) : source.Realizes result.chip := by
  unfold layOut at compiled
  cases found : checkedLayOut config source with
  | error error => simp [found, Except.map] at compiled
  | ok checked =>
      have same : checked.toLaidOutChip = result := by simpa [found, Except.map] using compiled
      cases same
      exact checked.equivalent

theorem layOut_interface {config : Config} {source : ScopedChip F} {result : LaidOutChip F}
    (compiled : layOut config source = .ok result) :
    result.chip.name = source.name ∧ result.chip.inputs.map WireValue.type = source.inputs.map WireValue.type ∧
      result.chip.output.type = source.output.type := by
  unfold layOut at compiled
  cases found : checkedLayOut config source with
  | error error => simp [found, Except.map] at compiled
  | ok checked =>
      have same : checked.toLaidOutChip = result := by simpa [found, Except.map] using compiled
      cases same
      exact ⟨checked.name_eq, checked.inputTypes, checked.outputType⟩

theorem layOut_checked {config : Config} {source : ScopedChip F} {result : LaidOutChip F}
    (compiled : layOut config source = .ok result) :
    ∃ cl : CheckedLayout source, cl.toLaidOutChip = result := by
  unfold layOut at compiled
  cases found : checkedLayOut config source with
  | error error => simp [found, Except.map] at compiled
  | ok checked =>
      exact ⟨checked, by simpa [found, Except.map] using compiled⟩

end Aiur.Optimized
