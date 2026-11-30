import Aiur.Optimized.AllocationCertificate
import Aiur.Optimized.ScopedPropagation
import Mathlib.Tactic.Ring
import Std.Data.HashSet.Lemmas

/-! Remove constraints that only define a private auxiliary. Scoped propagation
first substitutes the equalities of the selected arm. A failed earlier pattern
then often has a nonzero constant coefficient on one of its private witnesses.
Solving for that witness makes the entire equation existentially redundant.
No pattern splitting or change to the control tree is involved. -/

namespace Aiur.Optimized.ConstraintElimination

variable {F : Type} [Field F] [DecidableEq F]

/-- Isolate a variable with a constant coefficient, allowing arbitrary products
in the remainder. Unlike affine propagation, the remainder need not be affine. -/
def isolate (id : Witness) : Polynomial F → Option (F × Polynomial F)
  | .const c => some (0, .const c)
  | .var other => if other = id then some (1, .const 0) else some (0, .var other)
  | .add left right => do
      let (a, p) ← isolate id left
      let (b, q) ← isolate id right
      return (a + b, .add p q)
  | .sub left right => do
      let (a, p) ← isolate id left
      let (b, q) ← isolate id right
      return (a - b, .sub p q)
  | .mul left right => do
      let (a, p) ← isolate id left
      let (b, q) ← isolate id right
      if a = 0 then
        if b = 0 then return (0, .mul p q)
        else match p.simplify with
          | .const c => return (c * b, .mul p q)
          | _ => none
      else if b = 0 then
        match q.simplify with
        | .const c => return (a * c, .mul p q)
        | _ => none
      else none

theorem isolate_denote {id : Witness} {expr : Polynomial F} {coefficient : F}
    {rest : Polynomial F} (found : isolate id expr = some (coefficient, rest))
    (assignment : Witness → F) :
    expr.denote assignment = coefficient * assignment id + rest.denote assignment := by
  induction expr generalizing coefficient rest with
  | const c => cases found; simp [Scalar.Circuit.ArithExpr.denote]
  | var other =>
      simp only [isolate] at found
      split at found <;> cases found <;> simp_all [Scalar.Circuit.ArithExpr.denote]
  | add left right ihLeft ihRight | sub left right ihLeft ihRight =>
      simp only [isolate] at found
      cases hl : isolate id left with
      | none => simp [hl] at found
      | some l =>
          cases hr : isolate id right with
          | none => simp [hr] at found
          | some r =>
              simp [hl, hr] at found
              obtain ⟨rfl, rfl⟩ := found
              simp only [Scalar.Circuit.ArithExpr.denote, ihLeft hl, ihRight hr]
              ring
  | mul left right ihLeft ihRight =>
      simp only [isolate] at found
      cases hl : isolate id left with
      | none => simp [hl] at found
      | some l =>
          cases hr : isolate id right with
          | none => simp [hr] at found
          | some r =>
              rcases l with ⟨a, p⟩
              rcases r with ⟨b, q⟩
              simp only [hl, hr, bind, Option.bind] at found
              split at found
              · rename_i ha
                split at found
                · rename_i hb
                  cases found
                  simp [Scalar.Circuit.ArithExpr.denote, ihLeft hl, ihRight hr, ha, hb]
                · split at found <;> try contradiction
                  rename_i c hp
                  cases found
                  have constant := Polynomial.denote_simplify p assignment
                  rw [hp] at constant
                  simp only [Scalar.Circuit.ArithExpr.denote, ihLeft hl, ihRight hr, ha]
                  change c = Scalar.Circuit.ArithExpr.denote assignment p at constant
                  simp only [Circuit.ArithExpr.denote] at *
                  rw [← constant]
                  ring
              · split at found
                · rename_i hb
                  split at found <;> try contradiction
                  rename_i c hq
                  cases found
                  have constant := Polynomial.denote_simplify q assignment
                  rw [hq] at constant
                  simp only [Scalar.Circuit.ArithExpr.denote, ihLeft hl, ihRight hr, hb]
                  change c = Scalar.Circuit.ArithExpr.denote assignment q at constant
                  simp only [Circuit.ArithExpr.denote] at *
                  rw [← constant]
                  ring
                · contradiction

def erase (chip : ScopedChip F) (equation : Equation F) : ScopedChip F :=
  { chip with equations := chip.equations.filter fun other => decide (other ≠ equation) }

def usedVariables (chip : ScopedChip F) : List Witness :=
  (Allocation.occurrences chip).map Prod.fst

theorem relevant_mem {chip : ScopedChip F} {assignment : Witness → F} {id : Witness}
    (relevant : chip.Relevant assignment id) : id ∈ usedVariables chip := by
  obtain ⟨scope, member, _⟩ := Allocation.relevant_site relevant
  exact List.mem_map.mpr ⟨(id, scope), member, rfl⟩

structure Proposal (F : Type) where
  equation : Equation F
  id : Witness
  coefficient : F
  rest : Polynomial F

/-- Privacy is checked against every remaining equation, activation, interface,
call and memory lookup. No witness that affects an observable claim can escape. -/
def Proposal.Certificate (chip : ScopedChip F) (p : Proposal F) : Prop :=
  chip.roles[p.id]? = some (.auxiliary p.equation.scope) ∧
  p.id ∉ usedVariables (erase chip p.equation) ∧
  p.id ∉ p.rest.vars ∧
  isolate p.id p.equation.polynomial = some (p.coefficient, p.rest) ∧
  p.coefficient ≠ 0

instance (chip : ScopedChip F) (p : Proposal F) : Decidable (p.Certificate chip) := by
  unfold Proposal.Certificate
  infer_instance

theorem Proposal.equivalent {chip : ScopedChip F} {p : Proposal F}
    (checked : p.Certificate chip) : chip.Equivalent (erase chip p.equation) := by
  constructor
  · intro rom a valid
    refine ⟨a, ⟨?_, valid.2⟩, rfl, rfl⟩
    intro eq member
    have present : eq ∈ chip.equations.toList ∧ eq ≠ p.equation := by
      simpa [erase] using member
    exact valid.1 eq present.1
  · intro rom a valid
    let target := erase chip p.equation
    let b := Function.update a p.id (-p.rest.denote a / p.coefficient)
    have agree : ∀ id, target.Relevant a id → a id = b id := by
      intro id relevant
      have different : id ≠ p.id := by
        rintro rfl
        exact checked.2.1 (relevant_mem relevant)
      simp [b, Function.update_of_ne different]
    have kept : target.ValidAssignment rom b := target.validAssignment_agree agree valid
    have rest : p.rest.denote b = p.rest.denote a := by
      apply Polynomial.denote_congr
      intro id member
      have different : id ≠ p.id := by rintro rfl; exact checked.2.2.1 member
      simp [b, Function.update_of_ne different]
    have zero : p.equation.polynomial.denote b = 0 := by
      rw [isolate_denote checked.2.2.2.1, rest]
      simp [b, div_eq_mul_inv, mul_comm, checked.2.2.2.2]
    refine ⟨b, ⟨?_, kept.2⟩, (target.conclusion_agree agree).symm,
      (target.premises_agree agree).symm⟩
    intro eq member
    by_cases same : eq = p.equation
    · subst eq
      rw [zero, mul_zero]
    · apply kept.1 eq
      simpa [target, erase] using And.intro member same

/-- Candidate search is untrusted. Occurrence counts only avoid proposing
variables that the certificate would reject. Count once per equation. -/
def proposals (chip : ScopedChip F) : List (Proposal F) := Id.run do
  let protectedIds := (usedVariables { chip with equations := #[] }).foldl
    (fun set id => set.insert id) (∅ : Std.HashSet Witness)
  let mut counts : Std.HashMap Witness Nat := ∅
  for eq in chip.equations do
    for id in eq.polynomial.vars.eraseDups do
      counts := counts.insert id (counts.getD id 0 + 1)
  let mut result := []
  for eq in chip.equations do
    for id in eq.polynomial.vars.eraseDups do
      if counts.getD id 0 != 1 then continue
      if protectedIds.contains id then continue
      if chip.roles[id]? != some (.auxiliary eq.scope) then continue
      if let some (coefficient, rest) := isolate id eq.polynomial then
        if coefficient != 0 then
          result := ⟨eq, id, coefficient, rest⟩ :: result
          break
  return result.reverse

def applyProposals (source : ScopedChip F) : List (Proposal F) →
    Degree.Checked source → Degree.Checked source
  | [], current => current
  | p :: ps, current =>
      if checked : p.Certificate current.chip then
        applyProposals source ps {
          chip := erase current.chip p.equation
          equivalent := current.equivalent.trans (p.equivalent checked)
          name_eq := current.name_eq
          inputs_eq := current.inputs_eq
          output_eq := current.output_eq }
      else applyProposals source ps current

def replacement (id : Witness) (value : Polynomial F) (other : Witness) : Polynomial F :=
  if other = id then value else .var other

structure Reuse (F : Type) where
  equation : Equation F
  id : Witness
  value : Polynomial F
  retained : Equation F

/-- A repeated residual check may reuse a witness from an equation in exactly
the same scope. In particular, neither an inactive sibling nor the equation
being erased can justify the replacement. -/
def Reuse.Certificate (chip : ScopedChip F) (p : Reuse F) : Prop :=
  chip.roles[p.id]? = some (.auxiliary p.equation.scope) ∧
  p.id ∉ usedVariables (erase chip p.equation) ∧
  p.id ∉ p.value.vars ∧
  p.retained ∈ (erase chip p.equation).equations.toList ∧
  p.equation.scope = p.retained.scope ∧
  Polynomial.Identical (p.equation.polynomial.subst (replacement p.id p.value))
    p.retained.polynomial

instance (chip : ScopedChip F) (p : Reuse F) : Decidable (p.Certificate chip) := by
  letI : BEq (Equation F) := instBEqOfDecidableEq
  unfold Reuse.Certificate
  infer_instance

theorem Reuse.equivalent {chip : ScopedChip F} {p : Reuse F}
    (checked : p.Certificate chip) : chip.Equivalent (erase chip p.equation) := by
  constructor
  · intro rom a valid
    refine ⟨a, ⟨?_, valid.2⟩, rfl, rfl⟩
    intro eq member
    have present : eq ∈ chip.equations.toList ∧ eq ≠ p.equation := by
      simpa [erase] using member
    exact valid.1 eq present.1
  · intro rom a valid
    let target := erase chip p.equation
    let b := Function.update a p.id (p.value.denote a)
    have agree : ∀ id, target.Relevant a id → a id = b id := by
      intro id relevant
      have different : id ≠ p.id := by
        rintro rfl
        exact checked.2.1 (relevant_mem relevant)
      simp [b, Function.update_of_ne different]
    have kept : target.ValidAssignment rom b := target.validAssignment_agree agree valid
    have rewritten : p.equation.polynomial.denote b = p.retained.polynomial.denote a := by
      rw [← (Polynomial.alias_extension p.value p.equation.polynomial p.id checked.2.2.1 a).2]
      exact checked.2.2.2.2.2.denote a
    refine ⟨b, ⟨?_, kept.2⟩, (target.conclusion_agree agree).symm,
      (target.premises_agree agree).symm⟩
    intro eq member
    by_cases same : eq = p.equation
    · subst eq
      have activation := target.activation_agree agree p.equation.scope
      change (chip.activation p.equation.scope).denote a =
        (chip.activation p.equation.scope).denote b at activation
      rw [← activation, rewritten, checked.2.2.2.2.1]
      exact valid.1 p.retained checked.2.2.2.1
    · apply kept.1 eq
      simpa [target, erase] using And.intro member same

/-- Recognize identical residual equations modulo one private auxiliary name.
Templates only guide search: the certificate checks the actual substitution. -/
def reuseProposals (chip : ScopedChip F) : List (Reuse F) := Id.run do
  let protectedIds := (usedVariables { chip with equations := #[] }).foldl
    (fun set id => set.insert id) (∅ : Std.HashSet Witness)
  let mut counts : Std.HashMap Witness Nat := ∅
  for eq in chip.equations do
    for id in eq.polynomial.vars.eraseDups do
      counts := counts.insert id (counts.getD id 0 + 1)
  let mut templates : Std.HashMap Nat (List (Polynomial F × Equation F × Witness)) := ∅
  let mut result := []
  for eq in chip.equations do
    for id in eq.polynomial.vars.eraseDups do
      if counts.getD id 0 != 1 || protectedIds.contains id then continue
      if chip.roles[id]? != some (.auxiliary eq.scope) then continue
      let template := (eq.polynomial.subst (replacement id (.var chip.roles.size))).normalForm
      let key := EquationIndex.key (eq.scope, template)
      let bucket := templates.getD key []
      if let some (_, retained, witness) := bucket.find? fun (other, retained, _) =>
          retained.scope == eq.scope && other == template then
        result := ⟨eq, id, .var witness, retained⟩ :: result
      else
        templates := templates.insert key ((template, eq, id) :: bucket)
      break
  return result.reverse

def applyReuse (source : ScopedChip F) : List (Reuse F) →
    Degree.Checked source → Degree.Checked source
  | [], current => current
  | p :: ps, current =>
      if checked : p.Certificate current.chip then
        applyReuse source ps {
          chip := erase current.chip p.equation
          equivalent := current.equivalent.trans (p.equivalent checked)
          name_eq := current.name_eq
          inputs_eq := current.inputs_eq
          output_eq := current.output_eq }
      else applyReuse source ps current

/-! ## Certified O(E) Batched Constraint Elimination -/

private def allDistinctNat (xs : List Nat) : Bool :=
  (xs.foldl (fun (seen, ok) x =>
    if !ok || seen.contains x then (seen, false)
    else (seen.insert x, true)) ((∅ : Std.HashSet Nat), true)).2

private theorem allDistinctNat_aux (xs : List Nat) (seen : Std.HashSet Nat) (ok : Bool) :
    (xs.foldl (fun (s, b) x =>
      if !b || s.contains x then (s, false)
      else (s.insert x, true)) (seen, ok)).2 = true →
    ok = true ∧ (∀ x ∈ xs, seen.contains x = false) ∧ xs.Nodup := by
  induction xs generalizing seen ok with
  | nil =>
      intro h
      exact ⟨h, (fun _ hm => nomatch hm), List.nodup_nil⟩
  | cons y ys ih =>
      intro h
      simp only [List.foldl_cons] at h
      by_cases hbad : (!ok || seen.contains y) = true
      · simp only [hbad, ↓reduceIte] at h
        have ⟨hfalse, _, _⟩ := ih seen false h
        cases hfalse
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have hok : ok = true := by
          cases ok <;> simp at hbad ⊢
        have hy : seen.contains y = false := by
          cases hc : seen.contains y <;> simp [hok, hc] at hbad ⊢
        have ⟨_, hnot, hnd⟩ := ih (seen.insert y) true h
        refine ⟨hok, ?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hy
          · have hxins := hnot x hmem
            rw [Std.HashSet.contains_insert] at hxins
            cases hxc : seen.contains x
            · rfl
            · simp [hxc] at hxins
        · intro hymem
          have hyins := hnot y hymem
          rw [Std.HashSet.contains_insert] at hyins
          simp at hyins

private theorem allDistinctNat_nodup {xs : List Nat} (h : allDistinctNat xs = true) :
    xs.Nodup :=
  (allDistinctNat_aux xs ∅ true h).2.2

private theorem find?_of_nodup_map {α β : Type} [DecidableEq β]
    (key : α → β) {xs : List α} (hnd : (xs.map key).Nodup)
    {x : α} (hx : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [List.find?_cons]
      · have hne : key y ≠ key x := fun heq => hnd.1 ⟨x, hmem, heq.symm⟩
        simp [List.find?_cons, hne, ih hnd.2 hmem]

private theorem map_fst_zip_tags {α β : Type} (xs : Array α) (tags : Array (Option β)) :
    (xs.mapIdx fun i x => (x, tags[i]?.join)).map (·.1) = xs := by
  apply Array.ext
  · simp
  · intro i _ _
    simp

private def computeProposalTags (chip : ScopedChip F) :
    Array (Option (Witness × F × Polynomial F)) := Id.run do
  let protectedIds := (usedVariables { chip with equations := #[] }).foldl
    (fun set id => set.insert id) (∅ : Std.HashSet Witness)
  let mut counts : Std.HashMap Witness Nat := ∅
  for eq in chip.equations do
    for id in eq.polynomial.vars.eraseDups do
      counts := counts.insert id (counts.getD id 0 + 1)
  let mut tags : Array (Option (Witness × F × Polynomial F)) :=
    Array.emptyWithCapacity chip.equations.size
  for eq in chip.equations do
    let mut found : Option (Witness × F × Polynomial F) := none
    for id in eq.polynomial.vars.eraseDups do
      if counts.getD id 0 != 1 then continue
      if protectedIds.contains id then continue
      if chip.roles[id]? != some (.auxiliary eq.scope) then continue
      if let some (coefficient, rest) := isolate id eq.polynomial then
        if coefficient != 0 then
          found := some (id, coefficient, rest)
          break
    tags := tags.push found
  return tags

private theorem proposalBatch_equivalent (chip : ScopedChip F)
    (entries : Array (Equation F × Option (Witness × F × Polynomial F)))
    (hfst : entries.map (·.1) = chip.equations)
    (hnd : ((entries.toList.filterMap fun (eq, tag) =>
        tag.map fun (id, c, rest) => (eq, id, c, rest)).map (·.2.1)).Nodup)
    (hunused : ∀ id ∈ (entries.toList.filterMap fun (eq, tag) =>
        tag.map fun (id, c, rest) => (eq, id, c, rest)).map (·.2.1),
        id ∉ usedVariables { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) })
    (hvalid : ∀ e ∈ (entries.toList.filterMap fun (eq, tag) =>
        tag.map fun (id, c, rest) => (eq, id, c, rest)),
        isolate e.2.1 e.1.polynomial = some (e.2.2.1, e.2.2.2) ∧
        e.2.2.1 ≠ 0 ∧
        ∀ v ∈ e.2.2.2.vars,
          v ∉ (entries.toList.filterMap fun (eq, tag) =>
            tag.map fun (id, c, rest) => (eq, id, c, rest)).map (·.2.1)) :
    chip.Equivalent { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) } := by
  let target : ScopedChip F :=
    { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) }
  let erased : List (Equation F × Witness × F × Polynomial F) :=
    entries.toList.filterMap fun (eq, tag) => tag.map fun (id, c, rest) => (eq, id, c, rest)
  let erasedIds : List Witness := erased.map (·.2.1)
  constructor
  · intro rom a valid
    refine ⟨a, ⟨?_, valid.2⟩, rfl, rfl⟩
    intro eq member
    simp only [target, Array.toList_map, Array.toList_filter, List.mem_map, List.mem_filter] at member
    obtain ⟨entry, ⟨hmem, _⟩, rfl⟩ := member
    have hchip : entry.1 ∈ chip.equations.toList := by
      rw [← hfst, Array.toList_map]
      exact List.mem_map.mpr ⟨entry, hmem, rfl⟩
    exact valid.1 entry.1 hchip
  · intro rom a valid
    let b : Witness → F := fun w =>
      match erased.find? (fun e => e.2.1 == w) with
      | none => a w
      | some (_, _, c, rest) => -rest.denote a / c
    have hb_other : ∀ w, w ∉ erasedIds → b w = a w := by
      intro w hnot
      dsimp only [b]
      cases hfind : erased.find? (fun e => e.2.1 == w) with
      | none => rfl
      | some e =>
          have heMem := List.mem_of_find?_eq_some hfind
          have heEq : e.2.1 = w := by simpa using List.find?_some hfind
          exact False.elim (hnot (List.mem_map.mpr ⟨e, heMem, heEq⟩))
    have agree : ∀ w, target.Relevant a w → a w = b w := by
      intro w hrel
      have hused : w ∈ usedVariables target := relevant_mem hrel
      have hnot : w ∉ erasedIds := fun hm => hunused w hm hused
      exact (hb_other w hnot).symm
    have kept : target.ValidAssignment rom b := target.validAssignment_agree agree valid
    refine ⟨b, ⟨?_, kept.2⟩, (target.conclusion_agree agree).symm,
      (target.premises_agree agree).symm⟩
    intro eq member
    rw [← hfst, Array.toList_map] at member
    obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp member
    cases htag : entry.2 with
    | none =>
        have htarget : entry.1 ∈ target.equations.toList := by
          simp only [target, Array.toList_map, Array.toList_filter, List.mem_map, List.mem_filter]
          exact ⟨entry, ⟨hmem, by simp [htag]⟩, rfl⟩
        exact kept.1 entry.1 htarget
    | some data =>
        rcases data with ⟨id, c, rest⟩
        have heMem : (entry.1, id, c, rest) ∈ erased := by
          simp only [erased, List.mem_filterMap]
          exact ⟨entry, hmem, by simp [htag]⟩
        obtain ⟨hiso, hc, hrestVars⟩ := hvalid _ heMem
        have hb_id : b id = -rest.denote a / c := by
          dsimp only [b]
          rw [find?_of_nodup_map (fun e => e.2.1) hnd heMem]
        have hrest : rest.denote b = rest.denote a := by
          apply Polynomial.denote_congr
          intro v hv
          exact hb_other v (hrestVars v hv)
        have hzero : entry.1.polynomial.denote b = 0 := by
          rw [isolate_denote hiso, hrest, hb_id]
          simp [div_eq_mul_inv, mul_comm, hc]
        rw [hzero, mul_zero]

private def runProposalsBatch (chip : ScopedChip F) : Degree.Checked chip :=
  let tags := computeProposalTags chip
  let entries := chip.equations.mapIdx fun i eq => (eq, tags[i]?.join)
  let target : ScopedChip F :=
    { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) }
  let erased : List (Equation F × Witness × F × Polynomial F) :=
    entries.toList.filterMap fun (eq, tag) => tag.map fun (id, c, rest) => (eq, id, c, rest)
  let erasedIds : List Witness := erased.map (·.2.1)
  if erasedIds.isEmpty then
    ScopedPropagation.identity chip
  else
    let targetUsed := Std.HashSet.ofList (usedVariables target)
    let erasedIdSet := Std.HashSet.ofList erasedIds
    if hcheck :
        allDistinctNat erasedIds = true ∧
        erasedIds.all (fun id => !targetUsed.contains id) = true ∧
        erased.all (fun (eq, id, c, rest) =>
          decide (isolate id eq.polynomial = some (c, rest) ∧ c ≠ 0) &&
          rest.vars.all (fun v => !erasedIdSet.contains v)) = true then
      { chip := target
        equivalent := proposalBatch_equivalent chip entries (map_fst_zip_tags chip.equations tags)
          (allDistinctNat_nodup hcheck.1)
          (by
            intro id hid hmem
            have hnot := List.all_eq_true.mp hcheck.2.1 id hid
            simp only [targetUsed, Bool.not_eq_true', Std.HashSet.contains_ofList] at hnot
            exact Bool.noConfusion ((List.contains_iff_mem.mpr hmem).symm.trans hnot))
          (by
            intro e he
            have hok := List.all_eq_true.mp hcheck.2.2 e he
            rcases e with ⟨eq, id, c, rest⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            refine ⟨hok.1.1, hok.1.2, ?_⟩
            intro v hv hvm
            have hvnot := List.all_eq_true.mp hok.2 v hv
            simp only [erasedIdSet, Bool.not_eq_true', Std.HashSet.contains_ofList] at hvnot
            exact Bool.noConfusion ((List.contains_iff_mem.mpr hvm).symm.trans hvnot))
        name_eq := rfl
        inputs_eq := rfl
        output_eq := rfl }
    else
      ScopedPropagation.identity chip

private def computeReuseTags (chip : ScopedChip F) :
    Array (Option (Witness × Polynomial F × Nat)) := Id.run do
  let protectedIds := (usedVariables { chip with equations := #[] }).foldl
    (fun set id => set.insert id) (∅ : Std.HashSet Witness)
  let mut counts : Std.HashMap Witness Nat := ∅
  for eq in chip.equations do
    for id in eq.polynomial.vars.eraseDups do
      counts := counts.insert id (counts.getD id 0 + 1)
  let mut templates : Std.HashMap Nat (List (Polynomial F × ScopeId × Witness × Nat)) := ∅
  let mut tags : Array (Option (Witness × Polynomial F × Nat)) :=
    Array.emptyWithCapacity chip.equations.size
  let mut keptCount : Nat := 0
  for eq in chip.equations do
    let mut found : Option (Witness × Polynomial F × Nat) := none
    for id in eq.polynomial.vars.eraseDups do
      if counts.getD id 0 != 1 || protectedIds.contains id then continue
      if chip.roles[id]? != some (.auxiliary eq.scope) then continue
      let template := (eq.polynomial.subst (replacement id (.var chip.roles.size))).normalForm
      let key := EquationIndex.key (eq.scope, template)
      let bucket := templates.getD key []
      if let some (_, _, witness, retainedIdx) := bucket.find? fun (other, retScope, _, _) =>
          retScope == eq.scope && other == template then
        found := some (id, .var witness, retainedIdx)
      else
        templates := templates.insert key ((template, eq.scope, id, keptCount) :: bucket)
      break
    if found.isNone then
      keptCount := keptCount + 1
    tags := tags.push found
  return tags

private theorem reuseBatch_equivalent (chip : ScopedChip F)
    (entries : Array (Equation F × Option (Witness × Polynomial F × Nat)))
    (hfst : entries.map (·.1) = chip.equations)
    (hnd : ((entries.toList.filterMap fun (eq, tag) =>
        tag.map fun (id, val, retIdx) => (eq, id, val, retIdx)).map (·.2.1)).Nodup)
    (hunused : ∀ id ∈ (entries.toList.filterMap fun (eq, tag) =>
        tag.map fun (id, val, retIdx) => (eq, id, val, retIdx)).map (·.2.1),
        id ∉ usedVariables { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) })
    (hvalid : ∀ e ∈ (entries.toList.filterMap fun (eq, tag) =>
        tag.map fun (id, val, retIdx) => (eq, id, val, retIdx)),
        (∀ v ∈ e.1.polynomial.vars, v = e.2.1 ∨
          v ∉ (entries.toList.filterMap fun (eq, tag) =>
            tag.map fun (id, val, retIdx) => (eq, id, val, retIdx)).map (·.2.1)) ∧
        ∃ retained,
          (({ chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) } :
              ScopedChip F).equations[e.2.2.2]? = some retained) ∧
          e.1.scope = retained.scope ∧
          Polynomial.Identical (e.1.polynomial.subst (replacement e.2.1 e.2.2.1))
            retained.polynomial) :
    chip.Equivalent { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) } := by
  let target : ScopedChip F :=
    { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) }
  let erased : List (Equation F × Witness × Polynomial F × Nat) :=
    entries.toList.filterMap fun (eq, tag) => tag.map fun (id, val, retIdx) => (eq, id, val, retIdx)
  let erasedIds : List Witness := erased.map (·.2.1)
  constructor
  · intro rom a valid
    refine ⟨a, ⟨?_, valid.2⟩, rfl, rfl⟩
    intro eq member
    simp only [target, Array.toList_map, Array.toList_filter, List.mem_map, List.mem_filter] at member
    obtain ⟨entry, ⟨hmem, _⟩, rfl⟩ := member
    have hchip : entry.1 ∈ chip.equations.toList := by
      rw [← hfst, Array.toList_map]
      exact List.mem_map.mpr ⟨entry, hmem, rfl⟩
    exact valid.1 entry.1 hchip
  · intro rom a valid
    let b : Witness → F := fun w =>
      match erased.find? (fun e => e.2.1 == w) with
      | none => a w
      | some (_, _, val, _) => val.denote a
    have hb_other : ∀ w, w ∉ erasedIds → b w = a w := by
      intro w hnot
      dsimp only [b]
      cases hfind : erased.find? (fun e => e.2.1 == w) with
      | none => rfl
      | some e =>
          have heMem := List.mem_of_find?_eq_some hfind
          have heEq : e.2.1 = w := by simpa using List.find?_some hfind
          exact False.elim (hnot (List.mem_map.mpr ⟨e, heMem, heEq⟩))
    have agree : ∀ w, target.Relevant a w → a w = b w := by
      intro w hrel
      have hused : w ∈ usedVariables target := relevant_mem hrel
      have hnot : w ∉ erasedIds := fun hm => hunused w hm hused
      exact (hb_other w hnot).symm
    have kept : target.ValidAssignment rom b := target.validAssignment_agree agree valid
    refine ⟨b, ⟨?_, kept.2⟩, (target.conclusion_agree agree).symm,
      (target.premises_agree agree).symm⟩
    intro eq member
    rw [← hfst, Array.toList_map] at member
    obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp member
    cases htag : entry.2 with
    | none =>
        have htarget : entry.1 ∈ target.equations.toList := by
          simp only [target, Array.toList_map, Array.toList_filter, List.mem_map, List.mem_filter]
          exact ⟨entry, ⟨hmem, by simp [htag]⟩, rfl⟩
        exact kept.1 entry.1 htarget
    | some data =>
        rcases data with ⟨id, val, retIdx⟩
        have heMem : (entry.1, id, val, retIdx) ∈ erased := by
          simp only [erased, List.mem_filterMap]
          exact ⟨entry, hmem, by simp [htag]⟩
        obtain ⟨hvars, retained, hretAt, hscope, hident⟩ := hvalid _ heMem
        have hb_id : b id = val.denote a := by
          dsimp only [b]
          rw [find?_of_nodup_map (fun e => e.2.1) hnd heMem]
        have hden : entry.1.polynomial.denote b = retained.polynomial.denote a := by
          have hsubst : entry.1.polynomial.denote b =
              (entry.1.polynomial.subst (replacement id val)).denote a := by
            rw [Polynomial.denote_subst]
            apply Polynomial.denote_congr
            intro v hv
            rcases hvars v hv with rfl | hnot
            · simp [replacement, hb_id]
            · by_cases hveq : v = id
              · subst hveq; simp [replacement, hb_id]
              · simp [replacement, hveq, hb_other v hnot, Scalar.Circuit.ArithExpr.denote]
          exact hsubst.trans (hident.denote a)
        have hact := target.activation_agree agree entry.1.scope
        change (chip.activation entry.1.scope).denote a =
          (chip.activation entry.1.scope).denote b at hact
        have hretMem : retained ∈ target.equations.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hretAt)
        rw [← hact, hden, hscope]
        exact valid.1 retained hretMem

private def runReuseBatch (chip : ScopedChip F) : Degree.Checked chip :=
  let tags := computeReuseTags chip
  let entries := chip.equations.mapIdx fun i eq => (eq, tags[i]?.join)
  let target : ScopedChip F :=
    { chip with equations := (entries.filter (fun e => e.2.isNone)).map (·.1) }
  let erased : List (Equation F × Witness × Polynomial F × Nat) :=
    entries.toList.filterMap fun (eq, tag) => tag.map fun (id, val, retIdx) => (eq, id, val, retIdx)
  let erasedIds : List Witness := erased.map (·.2.1)
  if erasedIds.isEmpty then
    ScopedPropagation.identity chip
  else
    let targetUsed := Std.HashSet.ofList (usedVariables target)
    let erasedIdSet := Std.HashSet.ofList erasedIds
    if hcheck :
        allDistinctNat erasedIds = true ∧
        erasedIds.all (fun id => !targetUsed.contains id) = true ∧
        erased.all (fun (eq, id, val, retIdx) =>
          eq.polynomial.vars.all (fun v => v == id || !erasedIdSet.contains v) &&
          match target.equations[retIdx]? with
          | none => false
          | some retained =>
              decide (eq.scope = retained.scope ∧
                Polynomial.Identical (eq.polynomial.subst (replacement id val))
                  retained.polynomial)) = true then
      { chip := target
        equivalent := reuseBatch_equivalent chip entries (map_fst_zip_tags chip.equations tags)
          (allDistinctNat_nodup hcheck.1)
          (by
            intro id hid hmem
            have hnot := List.all_eq_true.mp hcheck.2.1 id hid
            simp only [targetUsed, Bool.not_eq_true', Std.HashSet.contains_ofList] at hnot
            exact Bool.noConfusion ((List.contains_iff_mem.mpr hmem).symm.trans hnot))
          (by
            intro e he
            have hok := List.all_eq_true.mp hcheck.2.2 e he
            rcases e with ⟨eq, id, val, retIdx⟩
            simp only [Bool.and_eq_true] at hok
            refine ⟨?_, ?_⟩
            · intro v hv
              have hvok := List.all_eq_true.mp hok.1 v hv
              simp only [erasedIdSet, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
                Std.HashSet.contains_ofList] at hvok
              rcases hvok with rfl | hvnot
              · exact Or.inl rfl
              · exact Or.inr fun hvm =>
                  Bool.noConfusion ((List.contains_iff_mem.mpr hvm).symm.trans hvnot)
            · cases hret : target.equations[retIdx]? with
              | none => simp [hret] at hok
              | some retained =>
                  simp only [hret, decide_eq_true_eq] at hok
                  exact ⟨retained, rfl, hok.2.1, hok.2.2⟩)
        name_eq := rfl
        inputs_eq := rfl
        output_eq := rfl }
    else
      ScopedPropagation.identity chip

def run (chip : ScopedChip F) : Degree.Checked chip :=
  let first := runProposalsBatch chip
  let second := runReuseBatch first.chip
  { chip := second.chip
    equivalent := first.equivalent.trans second.equivalent
    name_eq := second.name_eq.trans first.name_eq
    inputs_eq := second.inputs_eq.trans first.inputs_eq
    output_eq := second.output_eq.trans first.output_eq }

end Aiur.Optimized.ConstraintElimination
