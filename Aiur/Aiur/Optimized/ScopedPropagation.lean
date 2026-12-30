import Aiur.Optimized.DegreeCertificate
import Aiur.Optimized.AffineEquation
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur.Optimized.ScopedPropagation

variable {F : Type} [Field F] [DecidableEq F]

/-- Choose a simple affine equality. Search is untrusted: `fact?` checks the
actual equation before constructing a usable fact. -/
def definition? (p : Polynomial F) : Option (Witness × Polynomial F) := Id.run do
  for id in p.vars.eraseDups do
    -- Structural failure is independent of the variable (`isolate_isSome_eq`).
    -- Do not simplify the same nonlinear equation again for every variable.
    let some (coefficient, rest) := p.isolate id | return none
    if coefficient ≠ 0 then
      let value := Polynomial.simplify (.mul (.const (-coefficient⁻¹)) rest)
      if !value.vars.contains id && value.degree ≤ 1 then return some (id, value)
  return none

/-- A scope can use its own facts, root facts, and facts from a branch on its
path. The path is trusted only after checking the actual control equations. -/
def available (chip : ScopedChip F) (owner current : ScopeId) : Bool :=
  owner == 0 || owner == current ||
    match chip.scopes[current]? with
    | none => false
    | some scope => scope.path.any fun tag =>
        ((chip.choices[tag.1]?).bind fun choice => choice.children[tag.2]?) == some owner

/-- Control equations and the equalities used as facts remain unchanged. -/
def keep (chip : ScopedChip F) (eq : Equation F) : Bool :=
  eq.scope == 0 || match definition? eq.polynomial with
    | none => false
    | some (id, _) => !chip.equations.any fun earlier =>
        earlier.scope < eq.scope && available chip earlier.scope eq.scope &&
          (definition? earlier.polynomial).any (fun other => other.1 == id)

/-- Solve each equation once before checking which scope owns its definition. -/
def definitions (chip : ScopedChip F) : Array (Equation F × Option (Witness × Polynomial F)) :=
  chip.equations.map fun eq => (eq, definition? eq.polynomial)

@[noinline] def keepPrepared (chip : ScopedChip F)
    (known : Array (Equation F × Option (Witness × Polynomial F))) (eq : Equation F) : Bool :=
  eq.scope == 0 || match definition? eq.polynomial with
    | none => false
    | some (id, _) => !known.any fun (earlier, definition) =>
        earlier.scope < eq.scope && available chip earlier.scope eq.scope &&
          definition.any (fun other => other.1 == id)

@[simp] theorem keepPrepared_eq (chip : ScopedChip F) (eq : Equation F) :
    keepPrepared chip (definitions chip) eq = keep chip eq := by
  simp [keepPrepared, definitions, keep, Array.any_map, Function.comp_def]

def anchors (chip : ScopedChip F) : ScopedChip F :=
  let known := definitions chip
  { chip with equations := chip.equations.filter (keepPrepared chip known), cells := #[] }

structure Fact (basis : ScopedChip F) where
  scope : ScopeId
  id : Witness
  value : Polynomial F
  sound : ∀ rom a, basis.ValidAssignment rom a →
    (basis.activation scope).denote a ≠ 0 → a id = value.denote a

def fact? (basis : ScopedChip F) (eq : Equation F) (member : eq ∈ basis.equations.toList) :
    Option (Fact basis) := do
  let (id, value) ← definition? eq.polynomial
  if checked : eq.polynomial.solution? id = some value then
    return ⟨eq.scope, id, value, fun _ a valid active =>
      Polynomial.solution?_sound checked a ((mul_eq_zero.mp (valid.1 eq member)).resolve_left active)⟩
  else none

def facts (basis : ScopedChip F) : List (Fact basis) :=
  basis.equations.toList.attach.filterMap fun eq => fact? basis eq.val eq.property

theorem available_active {chip : ScopedChip F} (checked : Control.Certificate chip)
    {rom : WireROM F} {a : Witness → F} (valid : chip.ValidAssignment rom a)
    {owner current : ScopeId} (found : available chip owner current = true)
    (active : (chip.activation current).denote a ≠ 0) : (chip.activation owner).denote a ≠ 0 := by
  simp only [available, Bool.or_eq_true, beq_iff_eq] at found
  rcases found with (root | same) | inherited
  · subst owner
    rw [checked.1.denote]
    exact one_ne_zero
  · simpa [same] using active
  · cases scopeFound : chip.scopes[current]? with
    | none => simp [scopeFound] at inherited
    | some scope =>
        simp only [scopeFound] at inherited
        obtain ⟨tag, member, selected⟩ := List.any_eq_true.mp inherited
        have selected := beq_iff_eq.mp selected
        obtain ⟨choice, choiceFound, child, childFound, childActive⟩ :=
          checked.activePath valid scopeFound active tag member
        simp only [choiceFound, Option.bind_some, childFound, Option.some.injEq] at selected
        simpa [selected] using childActive

def replacement {basis : ScopedChip F} (known : List (Fact basis)) (scope : ScopeId)
    (id : Witness) : Polynomial F :=
  match known.find? (fun fact => fact.id == id && available basis fact.scope scope) with
  | none => .var id
  | some fact => fact.value

theorem replacement_denote {basis : ScopedChip F} (checked : Control.Certificate basis)
    (known : List (Fact basis)) {rom : WireROM F} {a : Witness → F}
    (valid : basis.ValidAssignment rom a) {scope : ScopeId}
    (active : (basis.activation scope).denote a ≠ 0) (id : Witness) :
    (replacement known scope id).denote a = a id := by
  unfold replacement
  cases found : known.find? _ with
  | none => rfl
  | some fact =>
      have selected := List.find?_some found
      obtain ⟨same, available⟩ := Bool.and_eq_true_iff.mp selected
      have same : fact.id = id := beq_iff_eq.mp same
      exact same ▸ (fact.sound rom a valid (available_active checked valid available active)).symm

def expression {basis : ScopedChip F} (known : List (Fact basis)) (scope : ScopeId)
    (p : Polynomial F) : Polynomial F := (p.subst (replacement known scope)).simplify

theorem expression_denote {basis : ScopedChip F} (checked : Control.Certificate basis)
    (known : List (Fact basis)) {rom : WireROM F} {a : Witness → F}
    (valid : basis.ValidAssignment rom a) {scope : ScopeId}
    (active : (basis.activation scope).denote a ≠ 0) (p : Polynomial F) :
    (expression known scope p).denote a = p.denote a := by
  simp only [expression, Polynomial.denote_simplify, Polynomial.denote_subst]
  exact Polynomial.denote_congr p (fun id _ => replacement_denote checked known valid active id)

def transform (chip : ScopedChip F) : ScopedChip F :=
  let known := definitions chip
  let expr := expression (facts (anchors chip))
  { chip with
    equations := chip.equations.map fun eq =>
      { eq with polynomial := if keepPrepared chip known eq then eq.polynomial else expr eq.scope eq.polynomial }
    calls := chip.calls.map fun call =>
      { call with args := call.args.map (WireValue.map (expr call.scope)) }
    cells := chip.cells.map fun cell =>
      { cell with address := expr cell.scope cell.address, value := cell.value.map (expr cell.scope) } }

@[simp] theorem anchors_activation (chip : ScopedChip F) (scope : ScopeId) :
    (anchors chip).activation scope = chip.activation scope := rfl

@[simp] theorem transform_activation (chip : ScopedChip F) (scope : ScopeId) :
    (transform chip).activation scope = chip.activation scope := rfl

theorem anchors_of_source {chip : ScopedChip F} {rom : WireROM F} {a : Witness → F}
    (valid : chip.ValidAssignment rom a) : (anchors chip).ValidAssignment rom a := by
  refine ⟨?_, by simp [anchors]⟩
  intro eq member
  have member : eq ∈ chip.equations.toList ∧ keep chip eq = true := by
    simpa only [anchors, Array.toList_filter, List.mem_filter, keepPrepared_eq] using member
  exact valid.1 eq member.1

theorem anchors_of_target {chip : ScopedChip F} {rom : WireROM F} {a : Witness → F}
    (valid : (transform chip).ValidAssignment rom a) : (anchors chip).ValidAssignment rom a := by
  refine ⟨?_, by simp [anchors]⟩
  intro eq member
  have member : eq ∈ chip.equations.toList ∧ keep chip eq = true := by
    simpa only [anchors, Array.toList_filter, List.mem_filter, keepPrepared_eq] using member
  have present : eq ∈ (transform chip).equations.toList := by
    simp only [transform, Array.toList_map, List.mem_map, keepPrepared_eq]
    exact ⟨eq, member.1, by simp [member.2]⟩
  exact valid.1 eq present

theorem valid_iff {chip : ScopedChip F} (checked : Control.Certificate (anchors chip))
    {rom : WireROM F} {a : Witness → F} (valid : (anchors chip).ValidAssignment rom a) :
    (transform chip).ValidAssignment rom a ↔ chip.ValidAssignment rom a := by
  have expr {scope : ScopeId} (active : (chip.activation scope).denote a ≠ 0) (p : Polynomial F) :=
    expression_denote checked (facts (anchors chip)) valid active p
  unfold ScopedChip.ValidAssignment
  simp only [transform, Array.toList_map, List.forall_mem_map, keepPrepared_eq]
  apply and_congr
  · apply forall_congr'
    intro eq
    apply forall_congr'
    intro member
    change (chip.activation eq.scope).denote a *
        (if keep chip eq then eq.polynomial else
          expression (facts (anchors chip)) eq.scope eq.polynomial).denote a = 0 ↔ _
    by_cases active : (chip.activation eq.scope).denote a = 0
    · simp [active]
    · split
      · rfl
      · rw [expr active]
  · apply forall_congr'
    intro cell
    apply forall_congr'
    intro member
    apply imp_congr_right
    intro active
    change (chip.activation cell.scope).denote a = 1 at active
    have nonzero : (chip.activation cell.scope).denote a ≠ 0 := by rw [active]; exact one_ne_zero
    simp only [WireValue.map_map, Function.comp_def, expr nonzero]

theorem premises_eq {chip : ScopedChip F} (checked : Control.Certificate (anchors chip))
    {rom : WireROM F} {a : Witness → F} (valid : (anchors chip).ValidAssignment rom a) :
    (transform chip).premises a = chip.premises a := by
  simp only [ScopedChip.premises, transform, Array.toList_map, List.filterMap_map]
  apply List.filterMap_congr
  · rfl
  · intro call member
    change (if (chip.activation call.scope).denote a = 1 then _ else _) = _
    split
    · rename_i active
      have nonzero : (chip.activation call.scope).denote a ≠ 0 := by rw [active]; exact one_ne_zero
      have args : call.args.map (WireValue.map (fun p =>
          (expression (facts (anchors chip)) call.scope p).denote a)) =
          call.args.map (WireValue.map (Circuit.ArithExpr.denote a)) := by
        apply List.map_congr_left
        intro wire _
        exact WireValue.map_congr wire (fun p _ => expression_denote checked _ valid nonzero p)
      simp only [Call.message, List.map_map, WireValue.map_map, Function.comp_def, args]
    · rfl

theorem equivalent (chip : ScopedChip F) (checked : Control.Certificate (anchors chip)) :
    chip.Equivalent (transform chip) := by
  constructor
  · intro rom a valid
    have basis := anchors_of_source valid
    exact ⟨a, (valid_iff checked basis).mpr valid, rfl, premises_eq checked basis⟩
  · intro rom a valid
    have basis := anchors_of_target valid
    exact ⟨a, (valid_iff checked basis).mp valid, rfl, (premises_eq checked basis).symm⟩

def identity (chip : ScopedChip F) : Degree.Checked chip :=
  ⟨chip, ⟨fun _ a valid => ⟨a, valid, rfl, rfl⟩,
    fun _ a valid => ⟨a, valid, rfl, rfl⟩⟩, rfl, rfl, rfl⟩

/-! ## Certified O(E) Hash-Indexed Scoped Propagation -/

private def ancestorSets (chip : ScopedChip F) : Array (Std.HashSet ScopeId) :=
  chip.scopes.map fun scope =>
    scope.path.foldl (init := ({} : Std.HashSet ScopeId)) fun acc tag =>
      match (chip.choices[tag.1]?).bind fun choice => choice.children[tag.2]? with
      | some owner => acc.insert owner
      | none => acc

private def availableFast (anc : Array (Std.HashSet ScopeId)) (owner current : ScopeId) : Bool :=
  owner == 0 || owner == current || (anc[current]?.map (·.contains owner)).getD false

private def taggedEntries (chip : ScopedChip F) (anc : Array (Std.HashSet ScopeId)) :
    Array (Equation F × Option (Witness × Polynomial F) × Bool) :=
  let defs := chip.equations.map fun eq => (eq, definition? eq.polynomial)
  let byId := (defs.foldl (init := (0, ({} : Std.HashMap Witness (List (Nat × ScopeId)))))
    fun (idx, acc) (eq, d?) =>
      let acc' := match d? with
        | none => acc
        | some (id, _) => acc.insert id ((idx, eq.scope) :: acc.getD id [])
      (idx + 1, acc')).2
  defs.mapIdx fun idx (eq, d?) =>
    let kept := eq.scope == 0 || match d? with
      | none => false
      | some (id, _) =>
          !(byId.getD id []).any fun (prevIdx, sc) =>
            (sc < eq.scope && availableFast anc sc eq.scope) ||
            (sc == eq.scope && prevIdx < idx)
    (eq, d?, kept)

private theorem taggedEntries_fst (chip : ScopedChip F) (anc : Array (Std.HashSet ScopeId)) :
    (taggedEntries chip anc).map (·.1) = chip.equations := by
  unfold taggedEntries
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

private def basisOfTagged (chip : ScopedChip F)
    (tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool)) : ScopedChip F :=
  { chip with equations := (tagged.filter (·.2.2)).map (·.1), cells := #[] }

private def keptFactsOfTagged (chip : ScopedChip F)
    (tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool)) :
    List (Fact (basisOfTagged chip tagged)) :=
  let basis := basisOfTagged chip tagged
  (tagged.filter (·.2.2)).toList.attach.filterMap fun ⟨entry, hmem⟩ =>
    match entry.2.1 with
    | none => none
    | some (id, value) =>
        if checked : entry.1.polynomial.solution? id = some value then
          have eqMem : entry.1 ∈ basis.equations.toList := by
            simp only [basis, basisOfTagged, Array.toList_map, List.mem_map]
            exact ⟨entry, hmem, rfl⟩
          some ⟨entry.1.scope, id, value, fun _ a valid active =>
            Polynomial.solution?_sound checked a
              ((mul_eq_zero.mp (valid.1 entry.1 eqMem)).resolve_left active)⟩
        else none

private def indexFacts {basis : ScopedChip F} (fs : List (Fact basis)) :
    Std.HashMap Witness (List (Fact basis)) :=
  fs.reverse.foldl (fun acc fact => acc.insert fact.id (fact :: acc.getD fact.id [])) {}

private def replacementMap {basis : ScopedChip F}
    (anc : Array (Std.HashSet ScopeId))
    (factMap : Std.HashMap Witness (List (Fact basis))) (scope : ScopeId)
    (id : Witness) : Polynomial F :=
  match factMap[id]? with
  | none => .var id
  | some bucket =>
      match bucket.find? (fun fact =>
          fact.id == id && availableFast anc fact.scope scope && available basis fact.scope scope) with
      | none => .var id
      | some fact => fact.value

private theorem replacementMap_denote {basis : ScopedChip F} (checked : Control.Certificate basis)
    (anc : Array (Std.HashSet ScopeId))
    (factMap : Std.HashMap Witness (List (Fact basis))) {rom : WireROM F} {a : Witness → F}
    (valid : basis.ValidAssignment rom a) {scope : ScopeId}
    (active : (basis.activation scope).denote a ≠ 0) (id : Witness) :
    (replacementMap anc factMap scope id).denote a = a id := by
  unfold replacementMap
  split
  · rfl
  · split
    · rfl
    · rename_i fact found
      have selected := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at selected
      obtain ⟨⟨same, _⟩, avail⟩ := selected
      exact same ▸ (fact.sound rom a valid (available_active checked valid avail active)).symm

private def expressionMap {basis : ScopedChip F}
    (anc : Array (Std.HashSet ScopeId))
    (factMap : Std.HashMap Witness (List (Fact basis))) (scope : ScopeId)
    (p : Polynomial F) : Polynomial F :=
  (p.subst (replacementMap anc factMap scope)).simplify

private theorem expressionMap_denote {basis : ScopedChip F} (checked : Control.Certificate basis)
    (anc : Array (Std.HashSet ScopeId))
    (factMap : Std.HashMap Witness (List (Fact basis))) {rom : WireROM F} {a : Witness → F}
    (valid : basis.ValidAssignment rom a) {scope : ScopeId}
    (active : (basis.activation scope).denote a ≠ 0) (p : Polynomial F) :
    (expressionMap anc factMap scope p).denote a = p.denote a := by
  simp only [expressionMap, Polynomial.denote_simplify, Polynomial.denote_subst]
  exact Polynomial.denote_congr p (fun id _ => replacementMap_denote checked anc factMap valid active id)

private def transformFast (chip : ScopedChip F)
    (tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool))
    (anc : Array (Std.HashSet ScopeId))
    (factMap : Std.HashMap Witness (List (Fact (basisOfTagged chip tagged)))) : ScopedChip F :=
  let expr := expressionMap anc factMap
  { chip with
    equations := tagged.map fun (eq, _, kept) =>
      if kept then eq else { eq with polynomial := expr eq.scope eq.polynomial }
    calls := chip.calls.map fun call =>
      { call with args := call.args.map (WireValue.map (expr call.scope)) }
    cells := chip.cells.map fun cell =>
      { cell with address := expr cell.scope cell.address, value := cell.value.map (expr cell.scope) } }

private theorem basisOfTagged_of_source {chip : ScopedChip F}
    {tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool)}
    (htag : tagged.map (·.1) = chip.equations)
    {rom : WireROM F} {a : Witness → F} (valid : chip.ValidAssignment rom a) :
    (basisOfTagged chip tagged).ValidAssignment rom a := by
  refine ⟨?_, by simp [basisOfTagged]⟩
  intro eq member
  simp only [basisOfTagged, Array.toList_map, Array.toList_filter, List.mem_map, List.mem_filter] at member
  obtain ⟨entry, ⟨hmem, _⟩, rfl⟩ := member
  have hmemEq : entry.1 ∈ chip.equations.toList := by
    rw [← htag, Array.toList_map]
    exact List.mem_map.mpr ⟨entry, hmem, rfl⟩
  exact valid.1 entry.1 hmemEq

private theorem basisOfTagged_of_target {chip : ScopedChip F}
    {tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool)}
    {anc : Array (Std.HashSet ScopeId)}
    {factMap : Std.HashMap Witness (List (Fact (basisOfTagged chip tagged)))}
    {rom : WireROM F} {a : Witness → F}
    (valid : (transformFast chip tagged anc factMap).ValidAssignment rom a) :
    (basisOfTagged chip tagged).ValidAssignment rom a := by
  refine ⟨?_, by simp [basisOfTagged]⟩
  intro eq member
  simp only [basisOfTagged, Array.toList_map, Array.toList_filter, List.mem_map, List.mem_filter] at member
  obtain ⟨entry, ⟨hmem, hkept⟩, rfl⟩ := member
  have present : entry.1 ∈ (transformFast chip tagged anc factMap).equations.toList := by
    simp only [transformFast, Array.toList_map, List.mem_map]
    exact ⟨entry, hmem, by simp [hkept]⟩
  exact valid.1 entry.1 present

private theorem valid_iff_fast {chip : ScopedChip F}
    {tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool)}
    {anc : Array (Std.HashSet ScopeId)}
    {factMap : Std.HashMap Witness (List (Fact (basisOfTagged chip tagged)))}
    (htag : tagged.map (·.1) = chip.equations)
    (checked : Control.Certificate (basisOfTagged chip tagged))
    {rom : WireROM F} {a : Witness → F}
    (valid : (basisOfTagged chip tagged).ValidAssignment rom a) :
    (transformFast chip tagged anc factMap).ValidAssignment rom a ↔ chip.ValidAssignment rom a := by
  have expr {scope : ScopeId} (active : (chip.activation scope).denote a ≠ 0) (p : Polynomial F) :=
    expressionMap_denote checked anc factMap valid active p
  unfold ScopedChip.ValidAssignment
  apply and_congr
  · rw [← htag]
    simp only [transformFast, Array.toList_map, List.forall_mem_map]
    apply forall_congr'
    intro entry
    apply forall_congr'
    intro _
    rcases entry with ⟨eq, _, kept⟩
    cases kept with
    | true => rfl
    | false =>
        change (chip.activation eq.scope).denote a *
            (expressionMap anc factMap eq.scope eq.polynomial).denote a = 0 ↔
          (chip.activation eq.scope).denote a * eq.polynomial.denote a = 0
        by_cases active : (chip.activation eq.scope).denote a = 0
        · simp [active]
        · rw [expr active]
  · simp only [transformFast, Array.toList_map, List.forall_mem_map]
    apply forall_congr'
    intro cell
    apply forall_congr'
    intro _
    apply imp_congr_right
    intro active
    change (chip.activation cell.scope).denote a = 1 at active
    have nonzero : (chip.activation cell.scope).denote a ≠ 0 := by rw [active]; exact one_ne_zero
    simp only [WireValue.map_map, Function.comp_def, expr nonzero]

private theorem premises_eq_fast {chip : ScopedChip F}
    {tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool)}
    {anc : Array (Std.HashSet ScopeId)}
    {factMap : Std.HashMap Witness (List (Fact (basisOfTagged chip tagged)))}
    (checked : Control.Certificate (basisOfTagged chip tagged))
    {rom : WireROM F} {a : Witness → F}
    (valid : (basisOfTagged chip tagged).ValidAssignment rom a) :
    (transformFast chip tagged anc factMap).premises a = chip.premises a := by
  simp only [ScopedChip.premises, transformFast, Array.toList_map, List.filterMap_map]
  apply List.filterMap_congr
  · rfl
  · intro call _
    change (if (chip.activation call.scope).denote a = 1 then _ else _) = _
    split
    · rename_i active
      have nonzero : (chip.activation call.scope).denote a ≠ 0 := by rw [active]; exact one_ne_zero
      have args : call.args.map (WireValue.map (fun p =>
          (expressionMap anc factMap call.scope p).denote a)) =
          call.args.map (WireValue.map (Circuit.ArithExpr.denote a)) := by
        apply List.map_congr_left
        intro wire _
        exact WireValue.map_congr wire (fun p _ => expressionMap_denote checked anc factMap valid nonzero p)
      simp only [Call.message, List.map_map, WireValue.map_map, Function.comp_def, args]
    · rfl

private theorem equivalent_fast (chip : ScopedChip F)
    (tagged : Array (Equation F × Option (Witness × Polynomial F) × Bool))
    (anc : Array (Std.HashSet ScopeId))
    (factMap : Std.HashMap Witness (List (Fact (basisOfTagged chip tagged))))
    (htag : tagged.map (·.1) = chip.equations)
    (checked : Control.Certificate (basisOfTagged chip tagged)) :
    chip.Equivalent (transformFast chip tagged anc factMap) := by
  constructor
  · intro rom a valid
    have basis := basisOfTagged_of_source htag valid
    exact ⟨a, (valid_iff_fast htag checked basis).mpr valid, rfl, premises_eq_fast checked basis⟩
  · intro rom a valid
    have basis := basisOfTagged_of_target valid
    exact ⟨a, (valid_iff_fast htag checked basis).mp valid, rfl, (premises_eq_fast checked basis).symm⟩

/-- Single transitive refinement pass over the verified fact list: substitutes
available facts into each fact's RHS while preserving self-reference freedom,
affineness (`degree ≤ 1`), bounded variable count, and semantic soundness via
`expressionMap_denote`. -/
private def refineFactsStep {basis : ScopedChip F} (checked : Control.Certificate basis)
    (anc : Array (Std.HashSet ScopeId))
    (fs : List (Fact basis))
    (factMap : Std.HashMap Witness (List (Fact basis))) :
    List (Fact basis) × Bool :=
  let rec go (remaining acc : List (Fact basis)) (changed : Bool) : List (Fact basis) × Bool :=
    match remaining with
    | [] => (acc.reverse, changed)
    | fact :: rest =>
        let nextVal := expressionMap anc factMap fact.scope fact.value
        if nextVal != fact.value && !nextVal.vars.contains fact.id &&
            nextVal.degree ≤ 1 && nextVal.vars.length ≤ max fact.value.vars.length 2 then
          let fact' : Fact basis := {
            scope := fact.scope
            id := fact.id
            value := nextVal
            sound := fun rom a valid active =>
              (fact.sound rom a valid active).trans
                (expressionMap_denote checked anc factMap valid active fact.value).symm
          }
          go rest (fact' :: acc) true
        else
          go rest (fact :: acc) changed
  go fs [] false

/-- Iteratively refine `factMap` transitively up to `fuel` iterations, stopping
early once a fixpoint (`!changed`) is reached. -/
private def refineFactMap {basis : ScopedChip F} (checked : Control.Certificate basis)
    (anc : Array (Std.HashSet ScopeId)) :
    Nat → List (Fact basis) → Std.HashMap Witness (List (Fact basis)) →
      Std.HashMap Witness (List (Fact basis))
  | 0, _, factMap => factMap
  | fuel + 1, fs, factMap =>
      let (fs', changed) := refineFactsStep checked anc fs factMap
      if !changed then factMap
      else refineFactMap checked anc fuel fs' (indexFacts fs')

/-- O(E) hash-indexed single-round transformation (without control-certificate
transitive refinement; use `run` for the full certified multi-round pass). -/
def transformIndexed (chip : ScopedChip F) : ScopedChip F :=
  let anc := ancestorSets chip
  let tagged := taggedEntries chip anc
  let factMap := indexFacts (keptFactsOfTagged chip tagged)
  transformFast chip tagged anc factMap

private def runOnce (anc : Array (Std.HashSet ScopeId)) (chip : ScopedChip F) :
    Except String (Degree.Checked chip) := do
  let tagged := taggedEntries chip anc
  let basis := basisOfTagged chip tagged
  if checked : Control.Certificate basis then
    let fs := keptFactsOfTagged chip tagged
    let factMap := refineFactMap checked anc 4 fs (indexFacts fs)
    return ⟨transformFast chip tagged anc factMap,
      equivalent_fast chip tagged anc factMap (taggedEntries_fst chip anc) checked,
      rfl, rfl, rfl⟩
  else throw s!"invalid scoped-propagation control certificate in {chip.name}"

private def runRounds (anc : Array (Std.HashSet ScopeId)) :
    Nat → (chip : ScopedChip F) → Except String (Degree.Checked chip)
  | 0, chip => pure (identity chip)
  | fuel + 1, chip => do
      let step ← runOnce anc chip
      if fuel == 0 ||
          (step.chip.equations == chip.equations &&
           step.chip.calls == chip.calls &&
           step.chip.cells == chip.cells) then
        return step
      else
        let rest ← runRounds anc fuel step.chip
        return {
          chip := rest.chip
          equivalent := step.equivalent.trans rest.equivalent
          name_eq := rest.name_eq.trans step.name_eq
          inputs_eq := rest.inputs_eq.trans step.inputs_eq
          output_eq := rest.output_eq.trans step.output_eq }

def run (chip : ScopedChip F) : Except String (Degree.Checked chip) :=
  runRounds (ancestorSets chip) 3 chip

end Aiur.Optimized.ScopedPropagation
