import Aiur.Optimized.LookupGuards
import Aiur.Optimized.Propagation
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace Aiur.Optimized.LookupMerging

variable {F : Type} [Field F] [DecidableEq F]

/-- A guarded output definition. Its expression already includes the guard. -/
structure OutputDefinition (ctx : Context F) (id scope : Witness) where
  expr : Polynomial F
  sound : ∀ a, ctx.Valid a →
    (ctx.guard scope).denote a * a (ctx.layout.column id) = expr.denote a

def outputLeaf (ctx : Context F) (id scope : Witness) (eq : Equation F)
    (member : eq ∈ ctx.logical.equations.toList) (owner : eq.scope = scope)
    (value : Polynomial F) (solved : eq.polynomial.solution? id = some value) : OutputDefinition ctx id scope where
  expr := Polynomial.simplify (.mul (ctx.guard scope) (ctx.layout.expression value))
  sound a valid := by
    have zero := (ctx.logicalValid valid).1 eq member
    rw [owner] at zero
    simp only [Context.guard, ColumnLayout.expression_denote, Polynomial.denote_simplify,
      Scalar.Circuit.ArithExpr.denote]
    rcases mul_eq_zero.mp zero with inactive | equation
    · simp [inactive]
    · exact congrArg (fun x => (ctx.logical.activation scope).denote (a ∘ ctx.layout.column) * x)
        (Polynomial.solution?_sound solved (a ∘ ctx.layout.column) equation)

structure OutputSum (ctx : Context F) (id : Witness) (scopes : List ScopeId) where
  expr : Polynomial F
  sound : ∀ a, ctx.Valid a →
    (scopes.map (fun scope => (ctx.guard scope).denote a)).sum * a (ctx.layout.column id) = expr.denote a

def outputSum (ctx : Context F) (id : Witness)
    (resolve : (scope : ScopeId) → Option (OutputDefinition ctx id scope)) :
    (scopes : List ScopeId) → Option (OutputSum ctx id scopes)
  | [] => some ⟨.const 0, by intros; simp [Scalar.Circuit.ArithExpr.denote]⟩
  | scope :: scopes => do
    let head ← resolve scope
    let tail ← outputSum ctx id resolve scopes
    return ⟨.add head.expr tail.expr, by
      intro a valid
      simp only [List.map_cons, List.sum_cons, add_mul, Scalar.Circuit.ArithExpr.denote]
      rw [head.sound a valid, tail.sound a valid]⟩

theorem Context.coverage (ctx : Context F) (choice : Choice)
    (member : choice ∈ ctx.logical.choices.toList) {a : Witness → F} (valid : ctx.Valid a) :
    (choice.children.map (fun scope => (ctx.guard scope).denote a)).sum =
      (ctx.guard choice.parent).denote a := by
  have zero := ctx.control.zero (ctx.logicalValid valid) (ctx.control.2.1 choice member).1
  have fold (scopes : List ScopeId) (start : Polynomial F) :
      (scopes.foldl (fun sum child => Polynomial.add sum (ctx.logical.activation child)) start).denote
        (a ∘ ctx.layout.column) = start.denote (a ∘ ctx.layout.column) +
          (scopes.map (fun scope => (ctx.guard scope).denote a)).sum := by
    induction scopes generalizing start with
    | nil => simp
    | cons scope scopes ih => simp [ih, Context.guard, Scalar.Circuit.ArithExpr.denote, add_assoc]
  simpa only [Scalar.Circuit.ArithExpr.denote, Control.Choice.total, fold,
    zero_add, sub_eq_zero, Context.guard, ColumnLayout.expression_denote] using zero

/-- Search actual guarded equalities and checked coverage trees. Failure to
find a complete cover retains the existing output witness. -/
def outputDefinition (ctx : Context F) (id : Witness) : Nat →
    (scope : ScopeId) → Option (OutputDefinition ctx id scope)
  | 0, _ => none
  | fuel + 1, scope => do
    for eq in ctx.logical.equations.toList.attach do
      if owner : eq.val.scope = scope then
        match solved : eq.val.polynomial.solution? id with
        | none => pure ()
        | some value =>
          if value.degree ≤ 1 then
            return outputLeaf ctx id scope eq.val eq.property owner value solved
    for choice in ctx.logical.choices.toList.attach do
      if parent : choice.val.parent = scope then
        if let some parts := outputSum ctx id (outputDefinition ctx id fuel) choice.val.children then
          return ⟨parts.expr, by
            intro a valid
            rw [← parent, ← ctx.coverage choice.val choice.property valid]
            exact parts.sound a valid⟩
    none

structure OutputFact (chip : Circuit.Chip F) where
  id : Witness
  value : Polynomial F
  unpinned : id ∉ Propagation.fixed chip
  sound : ∀ a, Circuit.Satisfies chip.constraints a → a id = value.denote a

private def findLeafDef (ctx : Context F) (id scope : Witness) :
    List { eq : Equation F // eq ∈ ctx.logical.equations.toList } →
    Option (OutputDefinition ctx id scope)
  | [] => none
  | eq :: rest =>
      if owner : eq.val.scope = scope then
        match solved : eq.val.polynomial.solution? id with
        | none => findLeafDef ctx id scope rest
        | some value =>
            if value.degree ≤ 1 then
              some (outputLeaf ctx id scope eq.val eq.property owner value solved)
            else findLeafDef ctx id scope rest
      else findLeafDef ctx id scope rest

private def outputDefinitionPlanned (ctx : Context F) (id : Witness)
    (eqsByIdScope : Std.HashMap (Witness × ScopeId)
      (List { eq : Equation F // eq ∈ ctx.logical.equations.toList }))
    (choicesByParent : Std.HashMap ScopeId
      (List { c : Choice // c ∈ ctx.logical.choices.toList }))
    (chosenChoice : Array (Option Nat)) :
    Nat → (scope : ScopeId) → Option (OutputDefinition ctx id scope)
  | 0, _ => none
  | fuel + 1, scope =>
      match chosenChoice[scope]?.getD none with
      | none => findLeafDef ctx id scope (eqsByIdScope.getD (id, scope) [])
      | some idx =>
          match (choicesByParent.getD scope [])[idx]? with
          | none => none
          | some choice =>
              if parent : choice.val.parent = scope then
                match outputSum ctx id
                    (outputDefinitionPlanned ctx id eqsByIdScope choicesByParent chosenChoice fuel)
                    choice.val.children with
                | none => none
                | some parts =>
                    some ⟨parts.expr, by
                      intro a valid
                      rw [← parent, ← ctx.coverage choice.val choice.property valid]
                      exact parts.sound a valid⟩
              else none

def outputFacts (ctx : Context F) (chip : Circuit.Chip F)
    (equations : chip.constraints = (emitChip ctx.logical ctx.layout).constraints) : List (OutputFact chip) := Id.run do
  let mut facts := []
  let outputs := ctx.logical.output.words.map ctx.layout.column
  let outputColSet : Std.HashSet Witness := Std.HashSet.ofList outputs
  let fixedSet : Std.HashSet Witness := Std.HashSet.ofList (Propagation.fixed chip)
  let outputWordSet : Std.HashSet Witness := Std.HashSet.ofList ctx.logical.output.words
  let candidateWords := ctx.logical.output.words.filter fun id =>
    !fixedSet.contains (ctx.layout.column id)
  if candidateWords.isEmpty then return []
  let mut eqsByIdScope : Std.HashMap (Witness × ScopeId)
      (List { eq : Equation F // eq ∈ ctx.logical.equations.toList }) := {}
  for eq in ctx.logical.equations.toList.attach.reverse do
    for v in (eq.val.polynomial.vars.filter (outputWordSet.contains ·)).eraseDups do
      let k := (v, eq.val.scope)
      eqsByIdScope := eqsByIdScope.insert k (eq :: eqsByIdScope.getD k [])
  let mut choicesByParent : Std.HashMap ScopeId
      (List { c : Choice // c ∈ ctx.logical.choices.toList }) := {}
  for c in ctx.logical.choices.toList.attach.reverse do
    let p := c.val.parent
    choicesByParent := choicesByParent.insert p (c :: choicesByParent.getD p [])
  let numScopes := ctx.logical.scopes.size
  for id in ctx.logical.output.words do
    let column := ctx.layout.column id
    if hfixed : fixedSet.contains column = false then
      have unpinned : column ∉ Propagation.fixed chip := by
        intro hmem
        have h1 := hfixed
        simp only [fixedSet, Std.HashSet.contains_ofList] at h1
        exact Bool.noConfusion ((List.contains_iff_mem.mpr hmem).symm.trans h1)
      let mut solvable : Array Bool := Array.replicate numScopes false
      let mut chosenChoice : Array (Option Nat) := Array.replicate numScopes none
      for k in List.range numScopes do
        let scope := numScopes - 1 - k
        let hasLeaf := (eqsByIdScope.getD (id, scope) []).any fun eq =>
          eq.val.scope == scope &&
            match eq.val.polynomial.solution? id with
            | some v => v.degree ≤ 1
            | none => false
        if hasLeaf then
          solvable := solvable.set! scope true
        else
          let cs := choicesByParent.getD scope []
          match cs.zipIdx.find? fun (c, _) =>
              c.val.parent == scope &&
                c.val.children.all (fun ch => solvable[ch]?.getD false) with
          | some (_, idx) =>
              solvable := solvable.set! scope true
              chosenChoice := chosenChoice.set! scope (some idx)
          | none => pure ()
      if solvable[0]?.getD false then
        if let some definition :=
            outputDefinitionPlanned ctx id eqsByIdScope choicesByParent chosenChoice numScopes 0 then
          let value := definition.expr.simplify
          if value.degree ≤ 2 && !value.vars.any (outputColSet.contains ·) then
            facts := facts ++ [⟨column, value, unpinned, by
              intro a valid
              have ctxValid : ctx.Valid a := by simpa only [Context.Valid, ← equations] using valid
              have defined := definition.sound a ctxValid
              have root : (ctx.guard 0).denote a = 1 := by
                simpa only [Context.guard, ColumnLayout.expression_denote, Scalar.Circuit.ArithExpr.denote]
                  using ctx.control.1.denote (a ∘ ctx.layout.column)
              simpa only [root, one_mul, value, Polynomial.denote_simplify] using defined⟩]
  return facts

def outputReplacement {chip : Circuit.Chip F} (facts : List (OutputFact chip)) (id : Witness) : Polynomial F :=
  match facts.find? (fun fact => fact.id == id) with
  | some fact => fact.value
  | none => .var id

private def outputFactMap {chip : Circuit.Chip F} (facts : List (OutputFact chip)) :
    Std.HashMap Witness (Polynomial F) :=
  facts.foldr (fun fact acc => acc.insert fact.id fact.value) {}

omit [DecidableEq F] in
private theorem outputFactMap_getElem? {chip : Circuit.Chip F}
    (facts : List (OutputFact chip)) (id : Witness) :
    (outputFactMap facts)[id]? = (facts.find? (fun fact => fact.id == id)).map OutputFact.value := by
  induction facts with
  | nil => simp [outputFactMap]
  | cons f fs ih =>
      simp only [outputFactMap, List.foldr_cons, List.find?_cons] at ih ⊢
      rw [Std.HashMap.getElem?_insert]
      by_cases h : f.id = id
      · subst h; simp
      · have hne : (f.id == id) = false := beq_false_of_ne h
        simp [hne, ih]

private def outputReplacementFast (factMap : Std.HashMap Witness (Polynomial F))
    (id : Witness) : Polynomial F :=
  match factMap[id]? with
  | some value => value
  | none => .var id

omit [DecidableEq F] in
private theorem outputReplacementFast_eq {chip : Circuit.Chip F}
    (facts : List (OutputFact chip)) (id : Witness) :
    outputReplacementFast (outputFactMap facts) id = outputReplacement facts id := by
  simp only [outputReplacementFast, outputReplacement, outputFactMap_getElem?]
  cases facts.find? (fun fact => fact.id == id) <;> rfl

omit [DecidableEq F] in
theorem outputReplacement_fixed {chip : Circuit.Chip F} (facts : List (OutputFact chip))
    {id : Witness} (member : id ∈ Propagation.fixed chip) : outputReplacement facts id = .var id := by
  unfold outputReplacement
  cases found : facts.find? _ with
  | none => rfl
  | some fact =>
    have same : fact.id = id := by simpa only [beq_iff_eq] using (List.find?_some found)
    exact False.elim (fact.unpinned (same.symm ▸ member))

omit [DecidableEq F] in
theorem outputReplacement_denote {chip : Circuit.Chip F} (facts : List (OutputFact chip))
    {a : Witness → F} (valid : Circuit.Satisfies chip.constraints a) (id : Witness) :
    (outputReplacement facts id).denote a = a id := by
  unfold outputReplacement
  cases found : facts.find? _ with
  | none => rfl
  | some fact =>
    have same : fact.id = id := by simpa only [beq_iff_eq] using (List.find?_some found)
    exact (fact.sound a valid).symm.trans (congrArg a same)

def replaceOutputs (chip : Circuit.Chip F) (facts : List (OutputFact chip)) : Propagation.Checked chip :=
  if facts.isEmpty then Propagation.Checked.identity chip
  else
    let factMap := outputFactMap facts
    { chip := Propagation.rewrite chip id (outputReplacementFast factMap)
      equivalent := by
        have hfun : outputReplacementFast factMap = outputReplacement facts :=
          funext (outputReplacementFast_eq facts)
        rw [hfun]
        have fixed : ∀ i ∈ Propagation.fixed chip, outputReplacement facts i = .var i :=
          fun _ member => outputReplacement_fixed facts member
        constructor
        · intro rom a valid
          have same : (fun i => (outputReplacement facts i).denote a) = a :=
            funext (outputReplacement_denote facts valid.1)
          refine ⟨a, ?_, ?_, ?_⟩
          · rw [Propagation.rewrite_valid, same]; exact valid
          · rw [(Propagation.rewrite_claims chip id _ fixed a).1, same]
          · rw [(Propagation.rewrite_claims chip id _ fixed a).2, same]
        · intro rom a valid
          exact ⟨_, (Propagation.rewrite_valid chip id _ rom a).mp valid,
            (Propagation.rewrite_claims chip id _ fixed a).1.symm,
            List.Perm.of_eq (Propagation.rewrite_claims chip id _ fixed a).2.symm⟩
      name_eq := rfl
      inputTypes := by simp [Propagation.rewrite, List.map_map, Function.comp_def]
      outputType := rfl }

end Aiur.Optimized.LookupMerging
