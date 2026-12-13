import Aiur.Optimized.ConstantDivision
import Aiur.Optimized.SimplifyExpr
import Aiur.LayoutComposition
import Aiur.TypecheckFacts
import Std.Data.HashMap.Lemmas

namespace Aiur.Optimized
namespace Compiler

abbrev Symbolic (F : Type) := WireValue (Polynomial F)
abbrev Locals (F : Type) := List (String × Symbolic F)

structure State (F : Type) where
  roles : Array Role := #[]
  aliases : Array (Option (Polynomial F)) := #[]
  scopes : Array (Scope F) := #[]
  nextChoice : Nat := 0
  equations : Array (Equation F) := #[]
  calls : Array (Call F) := #[]
  cells : Array (Cell F) := #[]
  choices : Array Choice := #[]
  config : Config := {}

abbrev Build (F : Type) := StateT (State F) (Except String)

def fresh (role : Role) : Build F Witness := fun state =>
  let id := state.roles.size
  .ok (id, { state with roles := state.roles.push role, aliases := state.aliases.push none })

def equation (scope : ScopeId) (polynomial : Polynomial F) : Build F Unit := fun state =>
  .ok ((), { state with equations := state.equations.push ⟨scope, polynomial⟩ })

def getScope (scope : ScopeId) : Build F (Scope F) := do
  let some value := (← get).scopes[scope]? | throw "invalid activation scope"
  return value

def getLayout (decls : Declarations) (type : Ty) : Build F Layout :=
  liftM ((decls.layout type).mapError reprStr)

def freshValue (decls : Declarations) (role : Role) (type : Ty) : Build F (WireValue Witness) := do
  let layout ← getLayout decls type
  return ⟨type, ← (List.range layout.width).mapM fun _ => fresh role⟩

def splitValues (decls : Declarations) : List Ty → List α → Build F (List (WireValue α))
  | [], [] => pure []
  | type :: types, words => do
      let layout ← getLayout decls type
      if words.length < layout.width then throw "invalid flat value shape"
      return ⟨type, words.take layout.width⟩ ::
        (← splitValues decls types (words.drop layout.width))
  | [], _ :: _ => throw "invalid flat value shape"

/-- Logical selector variables allocated by a choice, in arm order. -/
def choiceSelectors (before : State F) (count : Nat) : List (Polynomial F) :=
  (List.range count).map fun arm => .var (before.roles.size + arm)

def choiceChildren (before : State F) (count : Nat) : List ScopeId :=
  (List.range count).map fun arm => before.scopes.size + arm

/-- Prefix sum of the first `arm` choice selectors (`0 + s_0 + ... + s_{arm-1}`). -/
def choicePrefix [Field F] (before : State F) (arm : Nat) : Polynomial F :=
  (choiceSelectors before arm).foldl Polynomial.add (.const 0)

/-- Booleanity and linear (`O(K)`) prefix-sum exclusion are emitted before the
coverage equation: for each `arm > 0`, `s_arm * (s_0 + ... + s_{arm-1}) = 0`
replaces `arm` pairwise products `s_arm * s_j = 0`. Sound in every field
(including characteristic two) with zero extra columns. -/
def choiceEquations [Field F] (before : State F) (enclosing : Scope F) (count : Nat) :
    List (Equation F) :=
  (List.range count).flatMap (fun arm =>
    let selector : Polynomial F := .var (before.roles.size + arm)
    ⟨0, .mul selector (.sub selector (.const 1))⟩ ::
      if arm == 0 then []
      else [⟨0, .mul selector (choicePrefix before arm)⟩]) ++
    [⟨0, .sub (choicePrefix before count) enclosing.activation⟩]

/-- Resolve only the optional parent alias; control equations remain present. -/
def choiceAliases [Field F] (before : State F) (enclosing : Scope F) (count : Nat) :
    Array (Option (Polynomial F)) :=
  let aliases := before.aliases ++ (List.replicate count none).toArray
  let roles := before.roles ++ (List.replicate count Role.selector).toArray
  if before.config.eliminateSelectors && count > 0 then
    if let .var id := enclosing.activation then
      if roles[id]? == some .selector && (aliases[id]?.getD none).isNone then
        aliases.set! id (some ((choiceSelectors before count).foldl Polynomial.add (.const 0)))
      else aliases
    else aliases
  else aliases

/-- The fresh block of selectors and scopes can be allocated in bulk because
all indices are determined by the original state and the number of arms. -/
def choiceState [Field F] (before : State F) (parent : ScopeId) (enclosing : Scope F)
    (count : Nat) : State F :=
  { before with
    roles := before.roles ++ (List.replicate count Role.selector).toArray
    aliases := choiceAliases before enclosing count
    scopes := before.scopes ++ ((List.range count).map fun arm =>
      ⟨.var (before.roles.size + arm), enclosing.path ++ [(before.nextChoice, arm)]⟩).toArray
    nextChoice := before.nextChoice + 1
    equations := before.equations ++ (choiceEquations before enclosing count).toArray
    choices := before.choices.push ⟨parent, choiceChildren before count⟩ }

/-- All control equations are global. Branch payload equations use the new scopes. -/
def choice [Field F] (parent : ScopeId) (count : Nat) : Build F (List ScopeId) := do
  let enclosing ← getScope parent
  let before ← get
  set (choiceState before parent enclosing count)
  return choiceChildren before count

mutual
  def validate [Field F] (scope : ScopeId) : Layout → List (Polynomial F) → Build F Unit
    | .field, [_] | .ptr _, [_] => pure ()
    | .tuple layouts, words => validateList scope layouts words
    | .enum _ constructors, words => do
        let some (tag, payload) := Layout.enumParts constructors.length (.const 0) words
          | throw "invalid enum shape"
        if payload.length != Layout.payloadWidth constructors then throw "invalid enum width"
        let branches ← choice scope constructors.length
        validateConstructors constructors branches tag payload 0
    | _, _ => throw "invalid value shape"
  termination_by layout _ => sizeOf layout

  def validateList [Field F] (scope : ScopeId) : List Layout → List (Polynomial F) → Build F Unit
    | [], [] => pure ()
    | layout :: layouts, words => do
        if words.length < layout.width then throw "invalid tuple width"
        validate scope layout (words.take layout.width)
        validateList scope layouts (words.drop layout.width)
    | [], _ :: _ => throw "invalid tuple width"
  termination_by layouts _ => sizeOf layouts

  def validateConstructors [Field F] : List (String × Layout) → List ScopeId →
      Polynomial F → List (Polynomial F) → Nat → Build F Unit
    | [], [], _, _, _ => pure ()
    | (_, layout) :: rest, branch :: branches, tag, payload, index => do
        equation branch (.sub tag (.const (index : F)))
        validate branch layout (payload.take layout.width)
        for word in payload.drop layout.width do equation branch word
        validateConstructors rest branches tag payload (index + 1)
    | _, _, _, _, _ => throw "constructor scope mismatch"
  termination_by constructors _ _ _ _ => sizeOf constructors
end

def validateValue [Field F] (decls : Declarations) (scope : ScopeId) (value : Symbolic F) : Build F Unit := do
  validate scope (← getLayout decls value.type) value.words

def validateParameters [Field F] (decls : Declarations) (enabled : Bool)
    (inputs : List (WireValue Witness)) : Build F Unit := do
  if enabled then
    for value in inputs do validateValue decls 0 (value.map Polynomial.var)

mutual
  /-- Core patterns are conjunctions of scalar equalities. Source pattern loads
  have already been translated to ordinary core expressions by preparation. -/
  def pattern [Field F] (decls : Declarations) (pat : Pattern F) (value : Symbolic F) :
      Build F (List (Polynomial F) × Locals F) := do
    match pat with
    | .wildcard => return ([], [])
    | .bind name => return ([], [(name, value)])
    | .literal literal =>
        let ⟨.field, [word]⟩ := value | throw "non-field literal pattern"
        return ([.sub word (.const literal)], [])
    | .tuple patterns =>
        let .tuple types := value.type | throw "non-tuple pattern"
        patternList decls patterns (← splitValues decls types value.words)
    | .construct name ctor patterns =>
        if value.type ≠ .enum name then throw "constructor pattern type mismatch"
        let some definition := decls.findEnum? name | throw "unknown enum"
        let index := definition.constructors.findIdx (·.name == ctor)
        let some constructor := definition.constructors[index]? | throw "unknown constructor"
        let some (tag, payload) := Layout.enumParts definition.constructors.length (.const 0) value.words
          | throw "invalid constructor shape"
        let layout ← getLayout decls (.tuple constructor.fields)
        let values ← splitValues decls constructor.fields (payload.take layout.width)
        let (conditions, bindings) ← patternList decls patterns values
        return (.sub tag (.const (index : F)) :: conditions, bindings)
  termination_by sizeOf pat

  def patternList [Field F] (decls : Declarations) (patterns : List (Pattern F))
      (values : List (Symbolic F)) : Build F (List (Polynomial F) × Locals F) := do
    match patterns, values with
    | [], [] => return ([], [])
    | pat :: patterns, value :: values =>
        let (head, bindings) ← pattern decls pat value
        let (tail, rest) ← patternList decls patterns values
        return (head ++ tail, bindings ++ rest)
    | _, _ => throw "pattern arity mismatch"
  termination_by sizeOf patterns
end

/-- A conjunction fails exactly when its differences generate one in the field.
The coefficients are branch-owned witnesses; no global equality indicators. -/
def failure [Field F] (scope : ScopeId) (conditions : List (Polynomial F)) : Build F Unit := do
  let terms ← conditions.mapM fun difference => do
    return Polynomial.mul difference (.var (← fresh (.auxiliary scope)))
  equation scope (.sub (terms.foldl Polynomial.add (.const 0)) (.const 1))

/-- Compile a list of previous-arm failure conditions, batching consecutive
affine singleton inequalities `[d₁] :: [d₂] :: rest` into a single product
inequality `failure scope [.mul d₁ d₂]` (halving inverse witnesses). -/
def compileFailures [Field F] (scope : ScopeId) :
    List (List (Polynomial F)) → Build F Unit
  | [] => pure ()
  | [d₁] :: [d₂] :: rest =>
      if d₁.degree ≤ 1 && d₂.degree ≤ 1 then do
        failure scope [.mul d₁ d₂]
        compileFailures scope rest
      else do
        failure scope [d₁]
        compileFailures scope ([d₂] :: rest)
  | earlier :: rest => do
      failure scope earlier
      compileFailures scope rest
termination_by l => l.length

/-- Match a singleton enum-tag difference `[.sub tag (.const (c : F))]` for
some constructor index `c < numCtors`. -/
def matchEnumTagDiff [Field F] [DecidableEq F] (tag : Polynomial F) (numCtors : Nat) :
    List (Polynomial F) → Option Nat
  | [.sub t (.const v)] =>
      if t == tag then (List.range numCtors).find? fun c => (c : F) == v
      else none
  | _ => none

/-- Product `∏_{c ∈ ks} (tag - c)`, vanishing iff `tag` equals some `c ∈ ks`. -/
def prodDiffs [Field F] (tag : Polynomial F) : List Nat → Polynomial F
  | [] => .const 1
  | [c] => .sub tag (.const (c : F))
  | c :: rest => .mul (.sub tag (.const (c : F))) (prodDiffs tag rest)

/-- When scrutinizing an enum `E` of `M` constructors and every previous arm
tested a distinct constructor tag `[.sub tag (.const c)]`, replace all failure
inverses with a single zero-inverse complement polynomial `∏_{r ∈ remaining} (tag - r) = 0`
whenever `remaining.length ≤ 2 || (remaining.length == 3 && previous.length ≥ 2)`. -/
def enumComplement? [Field F] [DecidableEq F] (decls : Declarations)
    (scrutinee : Symbolic F) (previous : List (List (Polynomial F))) :
    Option (Polynomial F) :=
  if previous.isEmpty then none
  else
    match scrutinee.type with
    | .enum name =>
        match decls.findEnum? name with
        | none => none
        | some definition =>
            let M := definition.constructors.length
            match Layout.enumParts M (.const 0) scrutinee.words with
            | none => none
            | some (tag, _) =>
                match previous.mapM (matchEnumTagDiff tag M) with
                | none => none
                | some excluded =>
                    if excluded.eraseDups.length != excluded.length then none
                    else
                      let remaining := (List.range M).filter fun c => !excluded.contains c
                      if remaining.length ≤ 2 || (remaining.length == 3 && previous.length ≥ 2) then
                        some (prodDiffs tag remaining)
                      else none
    | _ => none

/-- Compile previous-arm failures using enum-complement when applicable (0 inverse
columns), falling back to pairwise batched-product `compileFailures`. -/
def compileArmFailures [Field F] [DecidableEq F] (decls : Declarations)
    (scrutinee : Symbolic F) (scope : ScopeId) (previous : List (List (Polynomial F))) :
    Build F Unit :=
  match enumComplement? decls scrutinee previous with
  | some poly => equation scope poly
  | none => compileFailures scope previous

def equalValue (scope : ScopeId) (left right : Symbolic F) : Build F Unit := do
  if left.type ≠ right.type ∨ left.words.length ≠ right.words.length then
    throw "value equality shape mismatch"
  for (a, b) in left.words.zip right.words do equation scope (.sub a b)

def asField : Symbolic F → Build F (Polynomial F)
  | ⟨.field, [word]⟩ => pure word
  | _ => throw "expected a field"

def destination (decls : Declarations) (scope : ScopeId) (type : Ty)
    (target : Option (WireValue Witness)) : Build F (WireValue Witness) := do
  if let some target := target then
    if target.type ≠ type then throw "destination type mismatch"
    return target
  freshValue decls (.auxiliary scope) type

def retainArms (decls : Declarations) : List (Pattern F × Expr F) → List (Pattern F × Expr F)
  | [] => []
  | arm :: rest => arm :: if arm.1.irrefutable decls then [] else retainArms decls rest

mutual
  def lower [Field F] [DecidableEq F] (program : Program F) (function : String)
      (locals : Locals F) (scope : ScopeId) (expr : Expr F)
      (target : Option (WireValue Witness) := none) : Build F (Symbolic F) := do
    let step : Build F (Symbolic F) := do
      match expr with
      | .literal value => pure (WireValue.field (.const value))
      | .var name => do
          let some (_, value) := locals.find? (·.1 == name) | throw s!"unbound variable {name}"
          pure value
      | .tuple items => do
          pure (.tuple (← lowerArgs program function locals scope items))
      | .construct name ctor args => do
          let some definition := program.enums.findEnum? name | throw "unknown enum"
          let index := definition.constructors.findIdx (·.name == ctor)
          let some constructor := definition.constructors[index]? | throw "unknown constructor"
          let values ← lowerArgs program function locals scope args
          if values.map WireValue.type ≠ constructor.fields then throw "constructor argument types"
          let layout ← getLayout program.enums (.enum name)
          let payload := values.flatMap WireValue.words
          let tagWidth := Layout.tagWidth definition.constructors.length
          if payload.length + tagWidth > layout.width then throw "constructor payload width"
          pure ⟨.enum name, Layout.enumWords definition.constructors.length (.const (index : F))
            (payload ++ List.replicate (layout.width - tagWidth - payload.length) (.const 0))⟩
      | .project operand index => do
          let value ← lower program function locals scope operand
          let .tuple types := value.type | throw "non-tuple projection"
          let items ← splitValues program.enums types value.words
          let some result := items[index]? | throw "projection out of bounds"
          pure result
      | .letValue pat value body => do
          let value ← lower program function locals scope value
          let (conditions, bindings) ← pattern program.enums pat value
          for condition in conditions do equation scope condition
          lower program function (bindings ++ locals) scope body target
      | .store operand => do
          let value ← lower program function locals scope operand
          let result ← destination program.enums scope (.ptr value.type) target
          let [address] := result.words | throw "pointer width"
          -- The operand's soundness already supplies a canonical encoding.
          -- Storing it preserves the provenance used to justify later loads.
          modify fun state => { state with cells := state.cells.push ⟨scope, .var address, value⟩ }
          pure (result.map Polynomial.var)
      | .load operand => do
          let pointer ← lower program function locals scope operand
          let ⟨.ptr type, [address]⟩ := pointer | throw "non-pointer load"
          let result ← destination program.enums scope type target
          let value := result.map Polynomial.var
          -- Finite entry derivations supply validity through store provenance
          -- and ROM address uniqueness; reads require only the cell lookup.
          modify fun state => { state with cells := state.cells.push ⟨scope, address, value⟩ }
          pure value
      | .neg operand => do
          pure (.field (.sub (.const 0) (← asField (← lower program function locals scope operand))))
      | .hint type key channel => do
          let _ ← lower program function locals scope key
          if !type.pointerFree program.enums then throw "hint result contains pointers"
          let result ← destination program.enums scope type target
          validateValue program.enums scope (result.map Polynomial.var)
          pure (result.map Polynomial.var)
      | .assertEq _ left right => do
          let left ← lower program function locals scope left
          let right ← lower program function locals scope right
          if !left.type.pointerFree program.enums then throw "assertion contains pointers"
          equalValue scope left right
          pure (.tuple [])
      | .ptrEq left right => do
          let ⟨.ptr t₁, [a₁]⟩ ← lower program function locals scope left | throw "non-pointer ptr_eq"
          let ⟨.ptr t₂, [a₂]⟩ ← lower program function locals scope right | throw "non-pointer ptr_eq"
          if t₁ ≠ t₂ then throw "mismatched pointer types in ptr_eq"
          let diff := Polynomial.sub a₁ a₂
          let [eqBranch, neqBranch] ← choice scope 2 | throw "ptr_eq choice"
          equation eqBranch diff
          failure neqBranch [diff]
          let eqScope ← getScope eqBranch
          pure (.field eqScope.activation)
      | .binary op left right => do
          let left ← asField (← lower program function locals scope left)
          let right ← asField (← lower program function locals scope right)
          match op with
          | .add => pure (.field (.add left right))
          | .sub => pure (.field (.sub left right))
          | .mul => pure (.field (.mul left right))
          | .div =>
              match right.constantInverse? with
              | some inverse => pure (.field (.mul left (.const inverse)))
              | none => do
                  let inverse ← fresh (.auxiliary scope)
                  equation scope (.sub (.mul right (.var inverse)) (.const 1))
                  pure (.field (.mul left (.var inverse)))
      | .call name args => do
          let some callee := program.findSignature? name | throw s!"unknown function {name}"
          let args ← lowerArgs program function locals scope args
          if args.map WireValue.type ≠ callee.params.map Prod.snd then throw "call argument types"
          let result ← destination program.enums scope callee.result target
          -- Canonical arguments follow from expression soundness; the callee's
          -- induction hypothesis supplies a canonical result.
          modify fun state => { state with calls := state.calls.push ⟨scope, name, args, result⟩ }
          pure (result.map Polynomial.var)
      | .matchValue scrutinee arms => do
          let _ ← liftM ((Circuit.Compiler.checkPatterns program.enums function arms []).mapError reprStr)
          let type ← liftM ((inferType program function
            (locals.map fun (name, value) => (name, value.type)) expr).mapError reprStr)
          let scrutinee ← lower program function locals scope scrutinee
          let result ← destination program.enums scope type target
          let retained := retainArms program.enums arms
          let branches ← choice scope retained.length
          lowerArms program function locals scrutinee result branches arms []
          pure (result.map Polynomial.var)
    let value ← step
    if let some result := target then
      equalValue scope (result.map Polynomial.var) value
      return result.map Polynomial.var
    return value
  termination_by sizeOf expr

  def lowerArgs [Field F] [DecidableEq F] (program : Program F) (function : String)
      (locals : Locals F) (scope : ScopeId) (args : List (Expr F)) : Build F (List (Symbolic F)) := do
    match args with
    | [] => return []
    | arg :: rest => return (← lower program function locals scope arg) ::
        (← lowerArgs program function locals scope rest)
  termination_by sizeOf args

  def lowerArms [Field F] [DecidableEq F] (program : Program F) (function : String)
      (locals : Locals F) (scrutinee : Symbolic F) (result : WireValue Witness)
      (scopes : List ScopeId) (arms : List (Pattern F × Expr F))
      (previous : List (List (Polynomial F))) : Build F Unit := do
    match scopes, arms with
    | [], [] => pure ()
    | scope :: scopes, (pat, body) :: rest => do
        let (conditions, bindings) ← pattern program.enums pat scrutinee
        for condition in conditions do equation scope condition
        compileArmFailures program.enums scrutinee scope previous
        let _ ← lower program function (bindings ++ locals) scope body (some result)
        if pat.irrefutable program.enums then pure ()
        else lowerArms program function locals scrutinee result scopes rest (previous ++ [conditions])
    | _, _ => throw "branch scope mismatch"
  termination_by sizeOf arms
end

def function [Field F] [DecidableEq F] (program : Program F) (config : Config)
    (fn : Function F) (validateInputs : Bool := true) : Except String (ScopedChip F) := do
  let build : Build F (List (WireValue Witness) × WireValue Witness) := do
    let inputs ← (fn.params.map Prod.snd).mapM (freshValue program.enums .input)
    let output ← freshValue program.enums .output fn.result
    -- Only entry arguments and fresh hints cross the canonical-value boundary.
    validateParameters program.enums validateInputs inputs
    let locals := (fn.params.map Prod.fst).zip (inputs.map (WireValue.map Polynomial.var))
    let _ ← lower program fn.name locals 0 (SimplifyExpr.simplify program.enums fn.body) (some output)
    return (inputs, output)
  let ((inputs, output), state) ← build.run { config, scopes := #[⟨.const 1, []⟩] }
  return ⟨fn.name, inputs, output, state.roles, state.aliases, state.scopes,
    state.equations, state.calls, state.cells, state.choices⟩

/-! ## Certified O(1)-Indexed Fast Lowering (`functionFast` = `function`) -/

private def buildEnumMap (decls : Declarations) : Std.HashMap String EnumDecl :=
  decls.foldr (fun d acc => acc.insert d.name d) {}

private theorem buildEnumMap_getElem? (decls : Declarations) (name : String) :
    (buildEnumMap decls)[name]? = decls.findEnum? name := by
  induction decls with
  | nil => simp [buildEnumMap, Declarations.findEnum?]
  | cons d ds ih =>
      simp only [buildEnumMap, List.foldr_cons, Declarations.findEnum?, List.find?_cons] at ih ⊢
      rw [Std.HashMap.getElem?_insert]
      by_cases h : d.name = name
      · subst h; simp
      · have hne : (d.name == name) = false := beq_false_of_ne h
        simp [hne, ih]

mutual
  private def checkNamesFast (enumMap : Std.HashMap String EnumDecl) : Ty → Bool
    | .field => true
    | .ptr target => checkNamesFast enumMap target
    | .tuple items => checkNamesListFast enumMap items
    | .enum name => (enumMap[name]?).isSome
  termination_by ty => sizeOf ty

  private def checkNamesListFast (enumMap : Std.HashMap String EnumDecl) : List Ty → Bool
    | [] => true
    | t :: ts => checkNamesFast enumMap t && checkNamesListFast enumMap ts
  termination_by ts => sizeOf ts
end

mutual
  private theorem checkNamesFast_iff (decls : Declarations) (ty : Ty) :
      checkNamesFast (buildEnumMap decls) ty = true ↔ ty.checkNames decls = .ok () := by
    cases ty with
    | field => simp [checkNamesFast, Ty.checkNames]
    | ptr target =>
        simp only [checkNamesFast, Ty.checkNames]
        exact checkNamesFast_iff decls target
    | tuple items =>
        simp only [checkNamesFast, Ty.checkNames]
        exact checkNamesListFast_iff decls items
    | enum name =>
        simp only [checkNamesFast, Ty.checkNames, buildEnumMap_getElem?]
        cases decls.findEnum? name <;> simp
  termination_by sizeOf ty

  private theorem checkNamesListFast_iff (decls : Declarations) (ts : List Ty) :
      checkNamesListFast (buildEnumMap decls) ts = true ↔
        (do for item in ts do item.checkNames decls : Except DeclError Unit) = .ok () := by
    cases ts with
    | nil => simp [checkNamesListFast, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    | cons t ts =>
        simp only [checkNamesListFast, Bool.and_eq_true, List.forIn_cons]
        rw [checkNamesFast_iff decls t]
        constructor
        · rintro ⟨ht, hts⟩
          simp only [ht, bind, Except.bind, pure, Except.pure]
          exact (checkNamesListFast_iff decls ts).mp hts
        · intro h
          cases ht : t.checkNames decls with
          | error e => simp [ht, bind, Except.bind] at h
          | ok u =>
              cases u
              simp only [ht, bind, Except.bind, pure, Except.pure] at h
              exact ⟨rfl, (checkNamesListFast_iff decls ts).mpr h⟩
  termination_by sizeOf ts
end

private theorem forIn_layout_ok {decls : Declarations} {xs : List EnumDecl}
    (h : (do for decl in xs do let _ ← decls.layout (.enum decl.name) : Except DeclError Unit) = .ok ()) :
    ∀ decl ∈ xs, ∃ layout, decls.layout (.enum decl.name) = .ok layout := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
      simp only [List.forIn_cons] at h
      cases hlay : decls.layout (.enum d.name) with
      | error e => simp [hlay, bind, Except.bind] at h
      | ok layout =>
          simp only [hlay, bind, Except.bind, pure, Except.pure] at h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨layout, hlay⟩
          · exact ih h x hx'

private theorem checkDeclarations_enum_layout {decls : Declarations}
    (hdecls : checkDeclarations decls = .ok ()) {decl : EnumDecl} (hmem : decl ∈ decls) :
    ∃ layout, decls.layout (.enum decl.name) = .ok layout := by
  unfold checkDeclarations at hdecls
  split at hdecls
  · cases hdecls
  · simp only [pure_bind] at hdecls
    obtain ⟨_, _, hrest⟩ := except_bind_ok.mp hdecls
    exact forIn_layout_ok hrest decl hmem

mutual
  private theorem layout_ok_of_checkNames {decls : Declarations}
      (hdecls : checkDeclarations decls = .ok ()) (ty : Ty)
      (hnames : ty.checkNames decls = .ok ()) :
      ∃ layout, decls.layout ty = .ok layout := by
    cases ty with
    | field => exact ⟨.field, Declarations.layout_field decls⟩
    | ptr target =>
        exact ⟨.ptr target, Declarations.layout_ptr (by simpa [Ty.checkNames] using hnames)⟩
    | tuple items =>
        obtain ⟨ls, hrel⟩ :=
          layouts_ok_of_checkNames hdecls items (by simpa [Ty.checkNames] using hnames)
        exact ⟨.tuple ls, Declarations.layout_tuple hrel⟩
    | enum name =>
        simp only [Ty.checkNames] at hnames
        cases hfind : decls.findEnum? name with
        | none => simp [hfind] at hnames
        | some decl =>
            have hmem : decl ∈ decls := List.mem_of_find?_eq_some hfind
            have hname : decl.name = name := by simpa using List.find?_some hfind
            simpa [hname] using checkDeclarations_enum_layout hdecls hmem
  termination_by sizeOf ty

  private theorem layouts_ok_of_checkNames {decls : Declarations}
      (hdecls : checkDeclarations decls = .ok ()) (ts : List Ty)
      (hnames : (do for item in ts do item.checkNames decls : Except DeclError Unit) = .ok ()) :
      ∃ ls, List.Forall₂ (fun t l => decls.layout t = .ok l) ts ls := by
    cases ts with
    | nil => exact ⟨[], .nil⟩
    | cons t ts =>
        simp only [List.forIn_cons] at hnames
        cases ht : t.checkNames decls with
        | error e => simp [ht, bind, Except.bind] at hnames
        | ok u =>
            cases u
            simp only [ht, bind, Except.bind, pure, Except.pure] at hnames
            obtain ⟨l, hl⟩ := layout_ok_of_checkNames hdecls t ht
            obtain ⟨ls, hls⟩ := layouts_ok_of_checkNames hdecls ts hnames
            exact ⟨l :: ls, .cons hl hls⟩
  termination_by sizeOf ts
end

mutual
  private def tyInfoWith (enumInfo : Std.HashMap String (Nat × Bool)) : Ty → Option (Nat × Bool)
    | .field => some (1, true)
    | .ptr _ => some (1, false)
    | .tuple items => tyListInfoWith enumInfo items 0 true
    | .enum name => enumInfo[name]?
  termination_by ty => sizeOf ty

  private def tyListInfoWith (enumInfo : Std.HashMap String (Nat × Bool)) :
      List Ty → Nat → Bool → Option (Nat × Bool)
    | [], w, pf => some (w, pf)
    | t :: ts, w, pf => do
        let (tw, tpf) ← tyInfoWith enumInfo t
        tyListInfoWith enumInfo ts (w + tw) (pf && tpf)
  termination_by ts _ _ => sizeOf ts
end

private def ctorsInfoWith (enumInfo : Std.HashMap String (Nat × Bool)) :
    List ConstructorDecl → Nat → Bool → Option (Nat × Bool)
  | [], mx, pf => some (mx, pf)
  | c :: cs, mx, pf => do
      let (cw, cpf) ← tyListInfoWith enumInfo c.fields 0 true
      ctorsInfoWith enumInfo cs (max mx cw) (pf && cpf)

private def computeEnumInfoStep (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) (m : Std.HashMap String (Nat × Bool)) :
    Std.HashMap String (Nat × Bool) × Bool :=
  decls.foldl (init := (m, false)) fun (w, ch) decl =>
    if w.contains decl.name then (w, ch)
    else match enumMap[decl.name]? with
    | some found =>
        match ctorsInfoWith w found.constructors 0 true with
        | some (maxPayload, pf) =>
            (w.insert decl.name (Layout.tagWidth found.constructors.length + maxPayload, pf), true)
        | none => (w, ch)
    | none => (w, ch)

private def computeEnumInfoPass (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) : Nat → Std.HashMap String (Nat × Bool) →
    Std.HashMap String (Nat × Bool)
  | 0, m => m
  | fuel' + 1, m =>
      let (next, changed) := computeEnumInfoStep enumMap decls m
      if changed then computeEnumInfoPass enumMap decls fuel' next else next

private def computeEnumInfo (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) : Std.HashMap String (Nat × Bool) :=
  computeEnumInfoPass enumMap decls (decls.length + 1) {}

private def EnumInfoValid (decls : Declarations) (m : Std.HashMap String (Nat × Bool)) : Prop :=
  ∀ name w pf, m[name]? = some (w, pf) →
    ∃ (layout : Layout), layout.Describes decls (.enum name) ∧ w = layout.width ∧ pf = layout.pointerFree

mutual
  private theorem tyInfoWith_sound {decls : Declarations} {m : Std.HashMap String (Nat × Bool)}
      (hm : EnumInfoValid decls m) {ty : Ty} {w : Nat} {pf : Bool}
      (h : tyInfoWith m ty = some (w, pf)) :
      ∃ (layout : Layout), layout.Describes decls ty ∧ w = layout.width ∧ pf = layout.pointerFree := by
    cases ty with
    | field =>
        simp only [tyInfoWith, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.field, .field, by simp [Layout.width], by simp [Layout.pointerFree]⟩
    | ptr target =>
        simp only [tyInfoWith, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.ptr target, .ptr, by simp [Layout.width], by simp [Layout.pointerFree]⟩
    | tuple items =>
        simp only [tyInfoWith] at h
        obtain ⟨ls, hls, hw, hpf⟩ := tyListInfoWith_sound hm h
        refine ⟨.tuple ls, .tuple hls, ?_, ?_⟩
        · simpa [Layout.width] using hw
        · simpa [Layout.pointerFree] using hpf
    | enum name =>
        simp only [tyInfoWith] at h
        unfold EnumInfoValid at hm
        exact hm name w pf h
  termination_by sizeOf ty

  private theorem tyListInfoWith_sound {decls : Declarations} {m : Std.HashMap String (Nat × Bool)}
      (hm : EnumInfoValid decls m) {ts : List Ty} {w0 w : Nat} {pf0 pf : Bool}
      (h : tyListInfoWith m ts w0 pf0 = some (w, pf)) :
      ∃ ls, LayoutsDescribe decls ls ts ∧
        w = w0 + (ls.map Layout.width).sum ∧
        pf = (pf0 && (ls.map Layout.pointerFree).all id) := by
    cases ts with
    | nil =>
        simp only [tyListInfoWith, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], .nil, by simp, by simp⟩
    | cons t ts =>
        simp only [tyListInfoWith, bind, Option.bind] at h
        cases ht : tyInfoWith m t with
        | none => simp [ht] at h
        | some p =>
            rcases p with ⟨tw, tpf⟩
            simp only [ht] at h
            obtain ⟨l, hl, rfl, rfl⟩ := tyInfoWith_sound hm ht
            obtain ⟨ls, hls, hw, hpf⟩ := tyListInfoWith_sound hm h
            exact ⟨l :: ls, .cons hl hls, by simp [hw]; omega, by simp [hpf, Bool.and_assoc]⟩
  termination_by sizeOf ts
end

private theorem constructorsDescribe_length {decls : Declarations}
    {cs : List (String × Layout)} {ctors : List ConstructorDecl}
    (h : ConstructorsDescribe decls cs ctors) : cs.length = ctors.length := by
  induction cs generalizing ctors with
  | nil => cases h; rfl
  | cons _ _ ih =>
      cases h with
      | cons _ _ hrest => simp [ih hrest]

private theorem ctorsInfoWith_sound {decls : Declarations} {m : Std.HashMap String (Nat × Bool)}
    (hm : EnumInfoValid decls m) {ctors : List ConstructorDecl} {mx0 mx : Nat} {pf0 pf : Bool}
    (h : ctorsInfoWith m ctors mx0 pf0 = some (mx, pf)) :
    ∃ cs, ConstructorsDescribe decls cs ctors ∧
      mx = max mx0 ((cs.map fun c => c.2.width).foldr max 0) ∧
      pf = (pf0 && (cs.map fun c => c.2.pointerFree).all id) := by
  induction ctors generalizing mx0 pf0 with
  | nil =>
      simp only [ctorsInfoWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], .nil, by simp, by simp⟩
  | cons c cs ih =>
      simp only [ctorsInfoWith, bind, Option.bind] at h
      cases hf : tyListInfoWith m c.fields 0 true with
      | none => simp [hf] at h
      | some p =>
          rcases p with ⟨cw, cpf⟩
          simp only [hf] at h
          obtain ⟨fls, hfls, hcw, hcpf⟩ := tyListInfoWith_sound hm hf
          obtain ⟨rest, hrest, hmx, hpf⟩ := ih h
          refine ⟨(c.name, .tuple fls) :: rest, .cons rfl (.tuple hfls) hrest, ?_, ?_⟩
          · simp only [List.map_cons, List.foldr_cons, Layout.width]
            simp only [Nat.zero_add] at hcw
            rw [hmx, hcw, Nat.max_assoc]
          · simp only [List.map_cons, List.all_cons, id_eq, Layout.pointerFree]
            simp only [Bool.true_and] at hcpf
            rw [hpf, hcpf, Bool.and_assoc]

private theorem computeEnumInfoStep_valid {decls : Declarations}
    (xs : List EnumDecl) {m : Std.HashMap String (Nat × Bool)} (ch0 : Bool)
    (hm : EnumInfoValid decls m) :
    EnumInfoValid decls
      (xs.foldl (init := (m, ch0)) fun (w, ch) decl =>
        if w.contains decl.name then (w, ch)
        else match (buildEnumMap decls)[decl.name]? with
        | some found =>
            match ctorsInfoWith w found.constructors 0 true with
            | some (maxPayload, pf) =>
                (w.insert decl.name (Layout.tagWidth found.constructors.length + maxPayload, pf), true)
            | none => (w, ch)
        | none => (w, ch)).1 := by
  induction xs generalizing m ch0 with
  | nil => exact hm
  | cons decl rest ih =>
      simp only [List.foldl_cons]
      apply ih
      cases m.contains decl.name with
      | true =>
          dsimp only
          exact hm
      | false =>
          dsimp only
          cases hfind : (buildEnumMap decls)[decl.name]? with
          | none => exact hm
          | some found =>
              dsimp only
              cases hctors : ctorsInfoWith m found.constructors 0 true with
              | none => exact hm
              | some pair =>
                  rcases pair with ⟨maxPayload, pf⟩
                  dsimp only
                  intro name w' pf' hget
                  change (m.insert decl.name
                    (Layout.tagWidth found.constructors.length + maxPayload, pf))[name]? =
                    some (w', pf') at hget
                  rw [Std.HashMap.getElem?_insert] at hget
                  by_cases hnm : decl.name = name
                  · subst hnm
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hget
                    obtain ⟨rfl, rfl⟩ := hget
                    rw [buildEnumMap_getElem?] at hfind
                    obtain ⟨cs, hcs, hmx, hpf⟩ := ctorsInfoWith_sound hm hctors
                    refine ⟨.enum decl.name cs, .enum hfind hcs, ?_, ?_⟩
                    · simp only [Layout.width, constructorsDescribe_length hcs]
                      simp only [Nat.zero_max] at hmx
                      rw [hmx]
                    · simp only [Layout.pointerFree]
                      simpa using hpf
                  · have hne : (decl.name == name) = false := beq_false_of_ne hnm
                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
                    exact hm name w' pf' hget

private theorem computeEnumInfo_valid (decls : Declarations) :
    EnumInfoValid decls (computeEnumInfo (buildEnumMap decls) decls) := by
  unfold computeEnumInfo
  suffices h : ∀ (fuel : Nat) (m : Std.HashMap String (Nat × Bool)),
      EnumInfoValid decls m →
      EnumInfoValid decls (computeEnumInfoPass (buildEnumMap decls) decls fuel m) by
    apply h (decls.length + 1) {}
    intro name w pf hget
    simp at hget
  intro fuel
  induction fuel with
  | zero => intro m hm; exact hm
  | succ fuel' ih =>
      intro m hm
      simp only [computeEnumInfoPass]
      have hstep : EnumInfoValid decls (computeEnumInfoStep (buildEnumMap decls) decls m).1 :=
        computeEnumInfoStep_valid decls false hm
      split
      · exact ih _ hstep
      · exact hstep

/-- Precomputed O(1)-lookup context for `Optimized.Compiler.functionFast` and
`Trace.Compiler.functionFast`. Built once per program and shared across all
parallel function-lowering tasks. -/
structure Ctx (F : Type) where
  program : Program F
  sigMap : Std.HashMap String Signature
  enumMap : Std.HashMap String EnumDecl
  enumInfo : Std.HashMap String (Nat × Bool)

def Ctx.ofProgram (program : Program F) : Ctx F :=
  let enumMap := buildEnumMap program.enums
  { program
    sigMap := signatureMap program
    enumMap
    enumInfo := computeEnumInfo enumMap program.enums }

def Ctx.typeWidth (ctx : Ctx F) (type : Ty) : Except String Nat :=
  if checkNamesFast ctx.enumMap type then
    match tyInfoWith ctx.enumInfo type with
    | some (w, _) => .ok w
    | none => ((ctx.program.enums.layout type).mapError reprStr).map Layout.width
  else
    ((ctx.program.enums.layout type).mapError reprStr).map Layout.width

def Ctx.typePointerFree (ctx : Ctx F) (type : Ty) : Bool :=
  if checkNamesFast ctx.enumMap type then
    match tyInfoWith ctx.enumInfo type with
    | some (_, pf) => pf
    | none => type.pointerFree ctx.program.enums
  else
    type.pointerFree ctx.program.enums

private theorem Ctx.typeWidth_eq {program : Program F}
    (hdecls : checkDeclarations program.enums = .ok ()) (type : Ty) :
    (Ctx.ofProgram program).typeWidth type =
      ((program.enums.layout type).mapError reprStr).map Layout.width := by
  unfold Ctx.typeWidth
  by_cases hcn : checkNamesFast (Ctx.ofProgram program).enumMap type = true
  · simp only [hcn, ↓reduceIte]
    have hnames : type.checkNames program.enums = .ok () :=
      (checkNamesFast_iff program.enums type).mp hcn
    obtain ⟨layout, hlay⟩ := layout_ok_of_checkNames hdecls type hnames
    cases hinfo : tyInfoWith (Ctx.ofProgram program).enumInfo type with
    | none => rfl
    | some pair =>
        rcases pair with ⟨w, pf⟩
        obtain ⟨l', hl', hw, _⟩ :=
          tyInfoWith_sound (computeEnumInfo_valid program.enums) hinfo
        have hsame : l' = layout :=
          Layout.Describes.unique hl' (Declarations.layout_describes hlay)
        subst hsame
        simp [hlay, hw, Except.mapError, Except.map]
  · rw [if_neg hcn]; rfl

private theorem Ctx.typePointerFree_eq {program : Program F}
    (hdecls : checkDeclarations program.enums = .ok ()) (type : Ty) :
    (Ctx.ofProgram program).typePointerFree type = type.pointerFree program.enums := by
  unfold Ctx.typePointerFree
  by_cases hcn : checkNamesFast (Ctx.ofProgram program).enumMap type = true
  · simp only [hcn, ↓reduceIte]
    have hnames : type.checkNames program.enums = .ok () :=
      (checkNamesFast_iff program.enums type).mp hcn
    obtain ⟨layout, hlay⟩ := layout_ok_of_checkNames hdecls type hnames
    cases hinfo : tyInfoWith (Ctx.ofProgram program).enumInfo type with
    | none => rfl
    | some pair =>
        rcases pair with ⟨w, pf⟩
        obtain ⟨l', hl', _, hpf⟩ :=
          tyInfoWith_sound (computeEnumInfo_valid program.enums) hinfo
        have hsame : l' = layout :=
          Layout.Describes.unique hl' (Declarations.layout_describes hlay)
        subst hsame
        simp [Ty.pointerFree, hlay, hpf]
  · rw [if_neg hcn]; rfl

def irrefutableFast (enumMap : Std.HashMap String EnumDecl) : Pattern α → Bool
  | .literal _ => false
  | .wildcard | .bind _ => true
  | .tuple items => (items.map (irrefutableFast enumMap)).all id
  | .construct name ctor args =>
      match enumMap[name]? with
      | some ⟨_, [only]⟩ => only.name == ctor && (args.map (irrefutableFast enumMap)).all id
      | _ => false
termination_by pat => sizeOf pat

private theorem irrefutableFast_eq (decls : Declarations) (pat : Pattern α) :
    irrefutableFast (buildEnumMap decls) pat = pat.irrefutable decls := by
  match pat with
  | .literal _ | .wildcard | .bind _ => simp [irrefutableFast, Pattern.irrefutable]
  | .tuple items =>
      simp only [irrefutableFast, Pattern.irrefutable]
      congr 1
      exact List.map_congr_left fun p _ => irrefutableFast_eq decls p
  | .construct name ctor args =>
      simp only [irrefutableFast, Pattern.irrefutable, buildEnumMap_getElem?]
      cases decls.findEnum? name with
      | none => rfl
      | some decl =>
          cases decl with
          | mk dname ctors =>
              cases ctors with
              | nil => rfl
              | cons only rest =>
                  cases rest with
                  | nil =>
                      apply congrArg (only.name == ctor && ·)
                      apply congrArg (fun (xs : List Bool) => xs.all id)
                      exact List.map_congr_left fun p _ => irrefutableFast_eq decls p
                  | cons _ _ => rfl
termination_by sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

def retainArmsFast (enumMap : Std.HashMap String EnumDecl) :
    List (Pattern F × Expr F) → List (Pattern F × Expr F)
  | [] => []
  | arm :: rest => arm :: if irrefutableFast enumMap arm.1 then [] else retainArmsFast enumMap rest

private theorem retainArmsFast_eq (decls : Declarations) (arms : List (Pattern F × Expr F)) :
    retainArmsFast (buildEnumMap decls) arms = retainArms decls arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      simp only [retainArmsFast, retainArms, irrefutableFast_eq, ih]

private theorem stateT_pure_bind {σ ε α β : Type} (x : α)
    (f : α → StateT σ (Except ε) β) (s : σ) :
    ((pure x : StateT σ (Except ε) α) >>= f) s = f x s := rfl

private theorem stateT_bind_ok {σ ε α β : Type} {a : StateT σ (Except ε) α}
    {f : α → StateT σ (Except ε) β} {s s' : σ} {y : β}
    (h : (a >>= f) s = .ok (y, s')) :
    ∃ x s1, a s = .ok (x, s1) ∧ f x s1 = .ok (y, s') := by
  change (a s >>= fun p => f p.1 p.2) = .ok (y, s') at h
  obtain ⟨⟨x, s1⟩, ha, hf⟩ := except_bind_ok.mp h
  exact ⟨x, s1, ha, hf⟩

private theorem stateT_pure_ok {σ ε α : Type} {x y : α} {s s' : σ}
    (h : (pure x : StateT σ (Except ε) α) s = .ok (y, s')) : x = y ∧ s = s' :=
  Prod.mk.inj (except_pure_ok.mp h)

private theorem stateT_lift_bind {σ ε α β : Type} (m : Except ε α)
    (f : α → StateT σ (Except ε) β) (s : σ) :
    ((liftM m : StateT σ (Except ε) α) >>= f) s =
      match m with
      | .error e => .error e
      | .ok x => f x s := by
  cases m <;> rfl

private theorem stateT_lift_ok {σ ε α : Type} {m : Except ε α} {x : α} {s s' : σ}
    (h : (liftM m : StateT σ (Except ε) α) s = .ok (x, s')) :
    m = .ok x ∧ s = s' := by
  cases m with
  | error _ => cases h
  | ok a =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, rfl⟩

private theorem stateT_bind_congr {σ ε α β : Type} {a₁ a₂ : StateT σ (Except ε) α}
    {f₁ f₂ : α → StateT σ (Except ε) β} {s : σ}
    (ha : a₁ s = a₂ s)
    (hf : ∀ x s', a₂ s = .ok (x, s') → f₁ x s' = f₂ x s') :
    (a₁ >>= f₁) s = (a₂ >>= f₂) s := by
  change (a₁ s >>= fun p => f₁ p.1 p.2) = (a₂ s >>= fun p => f₂ p.1 p.2)
  rw [ha]
  cases h : a₂ s with
  | error _ => rfl
  | ok p => exact hf p.1 p.2 h

private theorem stateT_mapM_congr {σ ε α β : Type} {f₁ f₂ : α → StateT σ (Except ε) β}
    {xs : List α} (hf : ∀ x ∈ xs, ∀ s, f₁ x s = f₂ x s) :
    ∀ s, xs.mapM f₁ s = xs.mapM f₂ s := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro s
      simp only [List.mapM_cons]
      exact stateT_bind_congr (hf x List.mem_cons_self s) fun _ s' _ =>
        stateT_bind_congr (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) s') fun _ _ _ => rfl

def freshValueCtx (ctx : Ctx F) (role : Role) (type : Ty) : Build F (WireValue Witness) := do
  let width ← liftM (ctx.typeWidth type)
  return ⟨type, ← (List.range width).mapM fun _ => fresh role⟩

private theorem freshValueCtx_eq {program : Program F}
    (hdecls : checkDeclarations program.enums = .ok ()) (role : Role) (type : Ty) (s : State F) :
    freshValueCtx (Ctx.ofProgram program) role type s = freshValue program.enums role type s := by
  unfold freshValueCtx freshValue getLayout
  rw [Ctx.typeWidth_eq hdecls type, stateT_lift_bind, stateT_lift_bind]
  cases program.enums.layout type with
  | error _ => rfl
  | ok _ => rfl

private theorem freshValue_type_eq {decls : Declarations} {role : Role} {type : Ty}
    {s s' : State F} {v : WireValue Witness}
    (h : freshValue decls role type s = .ok (v, s')) : v.type = type := by
  unfold freshValue getLayout at h
  rw [stateT_lift_bind] at h
  cases hlay : decls.layout type with
  | error _ => simp only [hlay, Except.mapError] at h; cases h
  | ok layout =>
      simp only [hlay, Except.mapError] at h
      obtain ⟨_, _, _, hret⟩ := stateT_bind_ok h
      obtain ⟨rfl, _⟩ := stateT_pure_ok hret
      rfl

def splitValuesCtx (ctx : Ctx F) : List Ty → List α → Build F (List (WireValue α))
  | [], [] => pure []
  | type :: types, words => do
      let width ← liftM (ctx.typeWidth type)
      if words.length < width then throw "invalid flat value shape"
      return ⟨type, words.take width⟩ ::
        (← splitValuesCtx ctx types (words.drop width))
  | [], _ :: _ => throw "invalid flat value shape"

private theorem splitValuesCtx_eq {program : Program F}
    (hdecls : checkDeclarations program.enums = .ok ()) (types : List Ty) (words : List α)
    (s : State F) :
    splitValuesCtx (Ctx.ofProgram program) types words s =
      splitValues program.enums types words s := by
  induction types generalizing words s with
  | nil => cases words <;> rfl
  | cons type types ih =>
      unfold splitValuesCtx splitValues getLayout
      rw [Ctx.typeWidth_eq hdecls type, stateT_lift_bind, stateT_lift_bind]
      cases program.enums.layout type with
      | error _ => rfl
      | ok layout =>
          dsimp only [Except.mapError, Except.map]
          by_cases hlt : words.length < layout.width
          · rw [if_pos hlt, if_pos hlt]; rfl
          · rw [if_neg hlt, if_neg hlt, stateT_pure_bind, stateT_pure_bind]
            exact stateT_bind_congr (ih _ s) fun _ _ _ => rfl

private theorem splitValues_types {decls : Declarations} {types : List Ty} {words : List α}
    {s s' : State F} {vals : List (WireValue α)}
    (h : splitValues decls types words s = .ok (vals, s')) :
    vals.map WireValue.type = types := by
  induction types generalizing words s vals s' with
  | nil =>
      cases words with
      | nil =>
          unfold splitValues at h
          obtain ⟨rfl, _⟩ := stateT_pure_ok h
          rfl
      | cons _ _ => cases h
  | cons type types ih =>
      unfold splitValues getLayout at h
      rw [stateT_lift_bind] at h
      cases hlay : decls.layout type with
      | error _ => simp only [hlay, Except.mapError] at h; cases h
      | ok layout =>
          simp only [hlay, Except.mapError] at h
          by_cases hlt : words.length < layout.width
          · rw [if_pos hlt] at h
            cases h
          · rw [if_neg hlt, stateT_pure_bind] at h
            obtain ⟨rest, s1, hrest, hret⟩ := stateT_bind_ok h
            obtain ⟨rfl, _⟩ := stateT_pure_ok hret
            simp [ih hrest]

def destinationCtx (ctx : Ctx F) (scope : ScopeId) (type : Ty)
    (target : Option (WireValue Witness)) : Build F (WireValue Witness) := do
  if let some target := target then
    if target.type ≠ type then throw "destination type mismatch"
    return target
  freshValueCtx ctx (.auxiliary scope) type

private theorem destinationCtx_eq {program : Program F}
    (hdecls : checkDeclarations program.enums = .ok ()) (scope : ScopeId) (type : Ty)
    (target : Option (WireValue Witness)) (s : State F) :
    destinationCtx (Ctx.ofProgram program) scope type target s =
      destination program.enums scope type target s := by
  cases target with
  | none => exact freshValueCtx_eq hdecls (.auxiliary scope) type s
  | some t => rfl

private theorem destination_type_eq {decls : Declarations} {scope : ScopeId} {type : Ty}
    {target : Option (WireValue Witness)} {s s' : State F} {res : WireValue Witness}
    (h : destination decls scope type target s = .ok (res, s')) : res.type = type := by
  cases target with
  | none => exact freshValue_type_eq h
  | some t =>
      unfold destination at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hne
        simp only [stateT_pure_bind] at h
        obtain ⟨rfl, _⟩ := stateT_pure_ok h
        exact Decidable.of_not_not hne

mutual
  def patternCtx [Field F] (ctx : Ctx F) (pat : Pattern F) (value : Symbolic F) :
      Build F (List (Polynomial F) × Locals F) := do
    match pat with
    | .wildcard => return ([], [])
    | .bind name => return ([], [(name, value)])
    | .literal literal =>
        let ⟨.field, [word]⟩ := value | throw "non-field literal pattern"
        return ([.sub word (.const literal)], [])
    | .tuple patterns =>
        let .tuple types := value.type | throw "non-tuple pattern"
        patternListCtx ctx patterns (← splitValuesCtx ctx types value.words)
    | .construct name ctor patterns =>
        if value.type ≠ .enum name then throw "constructor pattern type mismatch"
        let some definition := ctx.enumMap[name]? | throw "unknown enum"
        let index := definition.constructors.findIdx (·.name == ctor)
        let some constructor := definition.constructors[index]? | throw "unknown constructor"
        let some (tag, payload) := Layout.enumParts definition.constructors.length (.const 0) value.words
          | throw "invalid constructor shape"
        let width ← liftM (ctx.typeWidth (.tuple constructor.fields))
        let values ← splitValuesCtx ctx constructor.fields (payload.take width)
        let (conditions, bindings) ← patternListCtx ctx patterns values
        return (.sub tag (.const (index : F)) :: conditions, bindings)
  termination_by sizeOf pat

  def patternListCtx [Field F] (ctx : Ctx F) (patterns : List (Pattern F))
      (values : List (Symbolic F)) : Build F (List (Polynomial F) × Locals F) := do
    match patterns, values with
    | [], [] => return ([], [])
    | pat :: patterns, value :: values =>
        let (head, bindings) ← patternCtx ctx pat value
        let (tail, rest) ← patternListCtx ctx patterns values
        return (head ++ tail, bindings ++ rest)
    | _, _ => throw "pattern arity mismatch"
  termination_by sizeOf patterns
end

mutual
  private theorem patternCtx_eq [Field F] {program : Program F}
      (hdecls : checkDeclarations program.enums = .ok ())
      (pat : Pattern F) (value : Symbolic F) (s : State F) :
      patternCtx (Ctx.ofProgram program) pat value s =
        pattern program.enums pat value s := by
    match pat with
    | .wildcard | .bind _ | .literal _ => unfold patternCtx pattern; rfl
    | .tuple pats =>
        unfold patternCtx pattern
        cases value.type with
        | field | ptr _ | enum _ => rfl
        | tuple types =>
            dsimp only
            exact stateT_bind_congr (splitValuesCtx_eq hdecls types value.words s) fun vals s1 _ =>
              patternListCtx_eq hdecls pats vals s1
    | .construct name ctor pats =>
        unfold patternCtx pattern getLayout
        dsimp only
        split
        · rfl
        · simp only [stateT_pure_bind]
          rw [show (Ctx.ofProgram program).enumMap[name]? = program.enums.findEnum? name from
            buildEnumMap_getElem? program.enums name]
          cases hdef : program.enums.findEnum? name with
          | none => rfl
          | some definition =>
              dsimp only
              cases hctor : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
              | none => rfl
              | some constructor =>
                  dsimp only
                  cases hparts : Layout.enumParts definition.constructors.length (.const 0) value.words with
                  | none => rfl
                  | some pair =>
                      rcases pair with ⟨tag, payload⟩
                      dsimp only
                      rw [Ctx.typeWidth_eq hdecls (.tuple constructor.fields),
                        stateT_lift_bind, stateT_lift_bind]
                      cases program.enums.layout (.tuple constructor.fields) with
                      | error _ => rfl
                      | ok layout =>
                          dsimp only [Except.mapError, Except.map]
                          exact stateT_bind_congr
                            (splitValuesCtx_eq hdecls constructor.fields (payload.take layout.width) s)
                            fun vals s1 _ =>
                              stateT_bind_congr (patternListCtx_eq hdecls pats vals s1)
                                fun _ _ _ => rfl
  termination_by sizeOf pat

  private theorem patternListCtx_eq [Field F] {program : Program F}
      (hdecls : checkDeclarations program.enums = .ok ())
      (pats : List (Pattern F)) (values : List (Symbolic F)) (s : State F) :
      patternListCtx (Ctx.ofProgram program) pats values s =
        patternList program.enums pats values s := by
    match pats, values with
    | [], [] => unfold patternListCtx patternList; rfl
    | pat :: pats, val :: vals =>
        unfold patternListCtx patternList
        exact stateT_bind_congr (patternCtx_eq hdecls pat val s) fun _ s1 _ =>
          stateT_bind_congr (patternListCtx_eq hdecls pats vals s1) fun _ _ _ => rfl
    | [], _ :: _ | _ :: _, [] => unfold patternListCtx patternList; rfl
  termination_by sizeOf pats
end

private theorem checkPattern_patternTypes {decls : Declarations} {caller : String}
    {pat : Pattern α} {ty : Ty} {bs : List (String × Ty)}
    (h : checkPattern decls caller pat ty = .ok bs) :
    patternTypes decls caller pat ty = .ok bs := by
  unfold checkPattern at h
  obtain ⟨bindings, hpt, hrest⟩ := except_bind_ok.mp h
  split at hrest
  · cases hrest
  · obtain rfl := except_pure_ok.mp hrest
    exact hpt

mutual
  private def patternTypesFast (enumMap : Std.HashMap String EnumDecl) :
      Pattern F → Ty → Option (List (String × Ty))
    | .wildcard, _ => some []
    | .bind name, ty => some [(name, ty)]
    | .literal _, .field => some []
    | .literal _, _ => none
    | .tuple pats, .tuple tys => patternTypesListFast enumMap pats tys
    | .tuple _, _ => none
    | .construct name ctor pats, .enum other =>
        if name = other then
          match enumMap[name]? with
          | some decl =>
              match decl.constructors.find? (·.name == ctor) with
              | some defn => patternTypesListFast enumMap pats defn.fields
              | none => none
          | none => none
        else none
    | .construct _ _ _, _ => none
  termination_by pat _ => sizeOf pat

  private def patternTypesListFast (enumMap : Std.HashMap String EnumDecl) :
      List (Pattern F) → List Ty → Option (List (String × Ty))
    | [], [] => some []
    | p :: ps, t :: ts => do
        let b ← patternTypesFast enumMap p t
        let bs ← patternTypesListFast enumMap ps ts
        return b ++ bs
    | _, _ => none
  termination_by pats _ => sizeOf pats
end

mutual
  private theorem patternTypesFast_eq {decls : Declarations} {caller : String}
      (pat : Pattern F) (ty : Ty) {bs : List (String × Ty)}
      (h : patternTypes decls caller pat ty = .ok bs) :
      patternTypesFast (buildEnumMap decls) pat ty = some bs := by
    match pat, ty with
    | .wildcard, _ =>
        unfold patternTypes at h
        obtain rfl := except_pure_ok.mp h
        simp [patternTypesFast]
    | .bind name, _ =>
        unfold patternTypes at h
        obtain rfl := except_pure_ok.mp h
        simp [patternTypesFast]
    | .literal _, .field =>
        unfold patternTypes at h
        obtain ⟨_, _, hret⟩ := except_bind_ok.mp h
        obtain rfl := except_pure_ok.mp hret
        simp [patternTypesFast]
    | .literal _, .ptr _ | .literal _, .tuple _ | .literal _, .enum _ =>
        unfold patternTypes at h
        obtain ⟨_, hreq, _⟩ := except_bind_ok.mp h
        have hEq := requireType_ok hreq
        cases hEq
    | .tuple pats, .tuple tys =>
        unfold patternTypes at h
        dsimp only at h
        split at h
        · cases h
        · simp only [pure_bind] at h
          simp only [patternTypesFast]
          exact patternTypesListFast_eq pats tys h
    | .tuple _, .field | .tuple _, .ptr _ | .tuple _, .enum _ =>
        unfold patternTypes at h; cases h
    | .construct name ctor pats, .enum other =>
        unfold patternTypes at h
        obtain ⟨_, hreq, hrest⟩ := except_bind_ok.mp h
        have heq : name = other := Ty.enum.inj (requireType_ok hreq)
        subst heq
        cases hfc : decls.findConstructor? name ctor with
        | none => simp [hfc] at hrest
        | some defn =>
            simp only [hfc] at hrest
            split at hrest
            · cases hrest
            · simp only [pure_bind] at hrest
              unfold Declarations.findConstructor? at hfc
              cases hfind : decls.findEnum? name with
              | none => simp [hfind] at hfc
              | some decl =>
                  simp only [hfind, bind, Option.bind] at hfc
                  unfold patternTypesFast
                  simp only [↓reduceIte, buildEnumMap_getElem?, hfind, hfc]
                  exact patternTypesListFast_eq pats defn.fields hrest
    | .construct name _ _, .field | .construct name _ _, .ptr _ | .construct name _ _, .tuple _ =>
        unfold patternTypes at h
        obtain ⟨_, hreq, _⟩ := except_bind_ok.mp h
        have hEq := requireType_ok hreq
        cases hEq
  termination_by sizeOf pat

  private theorem patternTypesListFast_eq {decls : Declarations} {caller : String}
      (pats : List (Pattern F)) (tys : List Ty) {bs : List (String × Ty)}
      (h : patternTypesList decls caller pats tys = .ok bs) :
      patternTypesListFast (buildEnumMap decls) pats tys = some bs := by
    match pats, tys with
    | [], [] =>
        unfold patternTypesList at h
        obtain rfl := except_pure_ok.mp h
        simp [patternTypesListFast]
    | p :: ps, t :: ts =>
        unfold patternTypesList at h
        obtain ⟨b, hb, hrest⟩ := except_bind_ok.mp h
        obtain ⟨bs', hbs', hret⟩ := except_bind_ok.mp hrest
        obtain rfl := except_pure_ok.mp hret
        simp [patternTypesListFast, patternTypesFast_eq p t hb,
          patternTypesListFast_eq ps ts hbs']
    | [], _ :: _ | _ :: _, [] =>
        unfold patternTypesList at h; cases h
  termination_by sizeOf pats
end

private theorem findIdx_getElem?_eq_find? {α : Type} (p : α → Bool) (xs : List α)
    {x : α} (h : xs[xs.findIdx p]? = some x) :
    xs.find? p = some x := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
      simp only [List.findIdx_cons, List.find?_cons] at h ⊢
      cases hp : p a with
      | true => simpa [hp] using h
      | false =>
          simp only [hp, cond_false, List.getElem?_cons_succ] at h
          exact ih h

mutual
  private theorem pattern_binding_types [Field F] {decls : Declarations} {caller : String}
      {pat : Pattern F} {value : Symbolic F} {s s' : State F}
      {conds : List (Polynomial F)} {bindings : Locals F} {bs : List (String × Ty)}
      (hpat : pattern decls pat value s = .ok ((conds, bindings), s'))
      (htyp : patternTypes decls caller pat value.type = .ok bs) :
      bindings.map (fun (n, v) => (n, v.type)) = bs := by
    match pat with
    | .wildcard =>
        unfold pattern at hpat
        unfold patternTypes at htyp
        obtain ⟨h1, _⟩ := stateT_pure_ok hpat
        obtain ⟨_, rfl⟩ := Prod.mk.inj h1
        obtain rfl := except_pure_ok.mp htyp
        rfl
    | .bind name =>
        unfold pattern at hpat
        unfold patternTypes at htyp
        obtain ⟨h1, _⟩ := stateT_pure_ok hpat
        obtain ⟨_, rfl⟩ := Prod.mk.inj h1
        obtain rfl := except_pure_ok.mp htyp
        rfl
    | .literal _ =>
        unfold pattern at hpat
        unfold patternTypes at htyp
        obtain ⟨_, _, hretT⟩ := except_bind_ok.mp htyp
        obtain rfl := except_pure_ok.mp hretT
        cases value with
        | mk vt vw =>
            cases vt with
            | ptr _ | tuple _ | enum _ => cases hpat
            | field =>
                cases vw with
                | nil => cases hpat
                | cons w ws =>
                    cases ws with
                    | cons _ _ => cases hpat
                    | nil =>
                        obtain ⟨h1, _⟩ := stateT_pure_ok hpat
                        obtain ⟨_, rfl⟩ := Prod.mk.inj h1
                        rfl
    | .tuple pats =>
        unfold pattern at hpat
        unfold patternTypes at htyp
        cases hvt : value.type with
        | field | ptr _ | enum _ => simp only [hvt] at hpat; cases hpat
        | tuple types =>
            simp only [hvt] at hpat htyp
            split at htyp
            · cases htyp
            · simp only [pure_bind] at htyp
              obtain ⟨vals, s1, hsplit, hlist⟩ := stateT_bind_ok hpat
              exact patternList_binding_types hlist (splitValues_types hsplit) htyp
    | .construct name ctor pats =>
        unfold pattern at hpat
        dsimp only at hpat
        split at hpat
        · cases hpat
        · rename_i hne
          simp only [stateT_pure_bind] at hpat
          have hvt : value.type = .enum name := Decidable.of_not_not hne
          rw [hvt] at htyp
          cases hdef : decls.findEnum? name with
          | none => simp only [hdef] at hpat; cases hpat
          | some definition =>
              simp only [hdef] at hpat
              cases hctor : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
              | none => simp only [hctor] at hpat; cases hpat
              | some constructor =>
                  simp only [hctor] at hpat
                  cases hparts : Layout.enumParts definition.constructors.length (.const 0) value.words with
                  | none => simp only [hparts] at hpat; cases hpat
                  | some pair =>
                      rcases pair with ⟨tag, payload⟩
                      simp only [hparts] at hpat
                      obtain ⟨layout, s1, _, hrest1⟩ := stateT_bind_ok hpat
                      obtain ⟨vals, s2, hsplit, hrest2⟩ := stateT_bind_ok hrest1
                      obtain ⟨⟨c2, b2⟩, s3, hlist, hret⟩ := stateT_bind_ok hrest2
                      obtain ⟨h1, _⟩ := stateT_pure_ok hret
                      obtain ⟨_, rfl⟩ := Prod.mk.inj h1
                      have hfindCtor : decls.findConstructor? name ctor = some constructor := by
                        unfold Declarations.findConstructor?
                        simp only [hdef, bind, Option.bind]
                        exact findIdx_getElem?_eq_find? (·.name == ctor) definition.constructors hctor
                      unfold patternTypes at htyp
                      obtain ⟨_, _, htyp1⟩ := except_bind_ok.mp htyp
                      simp only [hfindCtor] at htyp1
                      split at htyp1
                      · cases htyp1
                      · simp only [pure_bind] at htyp1
                        exact patternList_binding_types hlist (splitValues_types hsplit) htyp1
  termination_by sizeOf pat

  private theorem patternList_binding_types [Field F] {decls : Declarations} {caller : String}
      {pats : List (Pattern F)} {values : List (Symbolic F)} {tys : List Ty}
      {s s' : State F} {conds : List (Polynomial F)} {bindings : Locals F}
      {bs : List (String × Ty)}
      (hpat : patternList decls pats values s = .ok ((conds, bindings), s'))
      (htys : values.map WireValue.type = tys)
      (htyp : patternTypesList decls caller pats tys = .ok bs) :
      bindings.map (fun (n, v) => (n, v.type)) = bs := by
    match pats, values, tys with
    | [], [], [] =>
        unfold patternList at hpat
        unfold patternTypesList at htyp
        obtain ⟨h1, _⟩ := stateT_pure_ok hpat
        obtain ⟨_, rfl⟩ := Prod.mk.inj h1
        obtain rfl := except_pure_ok.mp htyp
        rfl
    | pat :: pats, val :: vals, t :: ts =>
        simp only [List.map_cons, List.cons.injEq] at htys
        obtain ⟨rfl, htys'⟩ := htys
        unfold patternList at hpat
        obtain ⟨⟨c1, b1⟩, s1, hp1, hrest⟩ := stateT_bind_ok hpat
        obtain ⟨⟨c2, b2⟩, s2, hp2, hret⟩ := stateT_bind_ok hrest
        obtain ⟨h1, _⟩ := stateT_pure_ok hret
        obtain ⟨_, rfl⟩ := Prod.mk.inj h1
        unfold patternTypesList at htyp
        obtain ⟨bs1, hbs1, hrestT⟩ := except_bind_ok.mp htyp
        obtain ⟨bs2, hbs2, hretT⟩ := except_bind_ok.mp hrestT
        obtain rfl := except_pure_ok.mp hretT
        rw [List.map_append, pattern_binding_types hp1 hbs1,
          patternList_binding_types hp2 htys' hbs2]
    | [], _ :: _, _ | _ :: _, [], _ => unfold patternList at hpat; cases hpat
    | [], [], _ :: _ | _ :: _, _ :: _, [] => simp at htys
  termination_by sizeOf pats
end

mutual
  /-- O(depth) spine type lookup following only Arm 0 of `matchValue`, avoiding
  exponential re-typechecking of all match arms during lowering. -/
  def inferTypeSpine (ctx : Ctx F) (locals : List (String × Ty)) : Expr F → Option Ty
    | .literal _ => some .field
    | .var name => (locals.find? (·.1 == name)).map Prod.snd
    | .tuple items => (inferTypesSpine ctx locals items).map Ty.tuple
    | .construct name _ _ => some (.enum name)
    | .project value index =>
        match inferTypeSpine ctx locals value with
        | some (.tuple types) => types[index]?
        | _ => none
    | .letValue pat val body => do
        let vt ← inferTypeSpine ctx locals val
        let bs ← patternTypesFast ctx.enumMap pat vt
        inferTypeSpine ctx (bs ++ locals) body
    | .store val => (inferTypeSpine ctx locals val).map Ty.ptr
    | .load ptr =>
        match inferTypeSpine ctx locals ptr with
        | some (.ptr target) => some target
        | _ => none
    | .hint type _ _ => some type
    | .neg _ | .ptrEq _ _ | .binary _ _ _ => some .field
    | .assertEq _ _ _ => some (.tuple [])
    | .call name _ => (ctx.sigMap[name]?).map Signature.result
    | .matchValue scrutinee arms =>
        match arms with
        | [] => none
        | (pat, body) :: _ => do
            let st ← inferTypeSpine ctx locals scrutinee
            let bs ← patternTypesFast ctx.enumMap pat st
            inferTypeSpine ctx (bs ++ locals) body
  termination_by e => sizeOf e

  def inferTypesSpine (ctx : Ctx F) (locals : List (String × Ty)) : List (Expr F) → Option (List Ty)
    | [] => some []
    | e :: es => do
        let t ← inferTypeSpine ctx locals e
        let ts ← inferTypesSpine ctx locals es
        return t :: ts
  termination_by es => sizeOf es
end

mutual
  private theorem inferTypeSpine_eq {program : Program F} {caller : String}
      {locals : List (String × Ty)} (expr : Expr F) {ty : Ty}
      (h : inferType program caller locals expr = .ok ty) :
      inferTypeSpine (Ctx.ofProgram program) locals expr = some ty := by
    match expr with
    | .literal _ =>
        unfold inferType at h
        obtain rfl := except_pure_ok.mp h
        simp [inferTypeSpine]
    | .var name =>
        unfold inferType at h
        cases hfind : locals.find? (·.1 == name) with
        | none => simp [hfind] at h
        | some pair =>
            simp only [hfind] at h
            obtain rfl := except_pure_ok.mp h
            simp [inferTypeSpine, hfind]
    | .tuple items =>
        unfold inferType at h
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp h
        obtain rfl := except_pure_ok.mp hret
        simp [inferTypeSpine, inferTypesSpine_eq items hts]
    | .construct name ctor args =>
        unfold inferType at h
        cases hfc : program.enums.findConstructor? name ctor with
        | none => simp [hfc] at h
        | some defn =>
            simp only [hfc] at h
            split at h
            · cases h
            · simp only [pure_bind] at h
              obtain ⟨ts, _, hrest⟩ := except_bind_ok.mp h
              obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest
              obtain rfl := except_pure_ok.mp hret
              simp [inferTypeSpine]
    | .project val idx =>
        unfold inferType at h
        obtain ⟨vt, hvt, hrest⟩ := except_bind_ok.mp h
        cases vt with
        | field | ptr _ | enum _ => cases hrest
        | tuple ts =>
            dsimp only at hrest
            cases hget : ts[idx]? with
            | none => simp [hget] at hrest
            | some t =>
                simp only [hget] at hrest
                obtain rfl := except_pure_ok.mp hrest
                simp [inferTypeSpine, inferTypeSpine_eq val hvt, hget]
    | .letValue pat val body =>
        unfold inferType at h
        obtain ⟨vt, hvt, hrest⟩ := except_bind_ok.mp h
        obtain ⟨bs, hbs, hbody⟩ := except_bind_ok.mp hrest
        unfold inferTypeSpine
        rw [inferTypeSpine_eq val hvt]
        dsimp only [bind, Option.bind]
        rw [show patternTypesFast (Ctx.ofProgram program).enumMap pat vt = some bs from
          patternTypesFast_eq pat vt (checkPattern_patternTypes hbs)]
        dsimp only [bind, Option.bind]
        exact inferTypeSpine_eq body hbody
    | .store val =>
        unfold inferType at h
        obtain ⟨vt, hvt, hret⟩ := except_bind_ok.mp h
        obtain rfl := except_pure_ok.mp hret
        simp [inferTypeSpine, inferTypeSpine_eq val hvt]
    | .load ptr =>
        unfold inferType at h
        obtain ⟨pt, hpt, hrest⟩ := except_bind_ok.mp h
        cases pt with
        | field | tuple _ | enum _ => cases hrest
        | ptr target =>
            obtain rfl := except_pure_ok.mp hrest
            simp [inferTypeSpine, inferTypeSpine_eq ptr hpt]
    | .hint type key _ =>
        unfold inferType at h
        obtain ⟨_, _, hrest⟩ := except_bind_ok.mp h
        obtain ⟨_, _, hchk⟩ := except_bind_ok.mp hrest
        obtain ⟨rfl, _⟩ := checkHintType_ok hchk
        simp [inferTypeSpine]
    | .neg val =>
        unfold inferType at h
        obtain ⟨_, _, hrest⟩ := except_bind_ok.mp h
        obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest
        obtain rfl := except_pure_ok.mp hret
        simp [inferTypeSpine]
    | .assertEq _ left right =>
        unfold inferType at h
        obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp h
        obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
        obtain ⟨_, _, hrest3⟩ := except_bind_ok.mp hrest2
        split at hrest3
        · cases hrest3
        · simp only [pure_bind] at hrest3
          obtain rfl := except_pure_ok.mp hrest3
          simp [inferTypeSpine]
    | .ptrEq left right =>
        unfold inferType at h
        obtain ⟨lt, _, hrest1⟩ := except_bind_ok.mp h
        cases lt with
        | field | tuple _ | enum _ => cases hrest1
        | ptr _ =>
            obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
            obtain ⟨_, _, hrest3⟩ := except_bind_ok.mp hrest2
            obtain rfl := except_pure_ok.mp hrest3
            simp [inferTypeSpine]
    | .binary _ left right =>
        unfold inferType at h
        obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp h
        obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
        obtain ⟨_, _, hrest3⟩ := except_bind_ok.mp hrest2
        obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest3
        obtain rfl := except_pure_ok.mp hret
        simp [inferTypeSpine]
    | .call name args =>
        unfold inferType at h
        cases hsig : program.findSignature? name with
        | none => simp [hsig] at h
        | some fn =>
            simp only [hsig] at h
            split at h
            · cases h
            · simp only [pure_bind] at h
              obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp h
              obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest1
              obtain rfl := except_pure_ok.mp hret
              simp [inferTypeSpine, Ctx.ofProgram, signatureMap_getElem?_eq, hsig]
    | .matchValue scrutinee [] =>
        unfold inferType at h
        obtain ⟨_, _, hrest⟩ := except_bind_ok.mp h
        cases hrest
    | .matchValue scrutinee ((pat, body) :: rest) =>
        unfold inferType at h
        obtain ⟨st, hst, hrest⟩ := except_bind_ok.mp h
        obtain ⟨bs, hbs, hrest1⟩ := except_bind_ok.mp hrest
        obtain ⟨rt, hbody, hrest2⟩ := except_bind_ok.mp hrest1
        obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest2
        obtain rfl := except_pure_ok.mp hret
        unfold inferTypeSpine
        rw [inferTypeSpine_eq scrutinee hst]
        dsimp only [bind, Option.bind]
        rw [show patternTypesFast (Ctx.ofProgram program).enumMap pat st = some bs from
          patternTypesFast_eq pat st (checkPattern_patternTypes hbs)]
        dsimp only [bind, Option.bind]
        exact inferTypeSpine_eq body hbody
  termination_by sizeOf expr

  private theorem inferTypesSpine_eq {program : Program F} {caller : String}
      {locals : List (String × Ty)} (exprs : List (Expr F)) {tys : List Ty}
      (h : inferTypes program caller locals exprs = .ok tys) :
      inferTypesSpine (Ctx.ofProgram program) locals exprs = some tys := by
    match exprs with
    | [] =>
        unfold inferTypes at h
        obtain rfl := except_pure_ok.mp h
        simp [inferTypesSpine]
    | e :: es =>
        unfold inferTypes at h
        obtain ⟨t, ht, hrest⟩ := except_bind_ok.mp h
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp hrest
        obtain rfl := except_pure_ok.mp hret
        simp [inferTypesSpine, inferTypeSpine_eq e ht, inferTypesSpine_eq es hts]
  termination_by sizeOf exprs
end

/-- Zero-copy (`RC = 1`) equivalent of `choiceState`: computes all read-only
metadata before destructuring `before` so every array appends/pushes in place. -/
def choiceStateFast [Field F] (before : State F) (parent : ScopeId) (enclosing : Scope F)
    (count : Nat) : State F :=
  let children := choiceChildren before count
  let newEqs := (choiceEquations before enclosing count).toArray
  let newScopes := ((List.range count).map fun arm =>
    ⟨.var (before.roles.size + arm), enclosing.path ++ [(before.nextChoice, arm)]⟩).toArray
  let newRoles := (List.replicate count Role.selector).toArray
  let newAliases := (List.replicate count (none : Option (Polynomial F))).toArray
  let selSum := if before.config.eliminateSelectors && count > 0 then
    match enclosing.activation with
    | .var _ => some ((choiceSelectors before count).foldl Polynomial.add (.const 0))
    | _ => none
    else none
  let ⟨roles, aliases, scopes, nextChoice, equations, calls, cells, choices, config⟩ := before
  let roles' := roles ++ newRoles
  let aliases' := aliases ++ newAliases
  let aliases'' := match selSum, enclosing.activation with
    | some s, .var id =>
        if roles'[id]? == some .selector && (aliases'[id]?.getD none).isNone then
          aliases'.set! id (some s)
        else aliases'
    | _, _ => aliases'
  ⟨roles', aliases'', scopes ++ newScopes, nextChoice + 1,
    equations ++ newEqs, calls, cells, choices.push ⟨parent, children⟩, config⟩

private theorem choiceStateFast_eq [Field F] (before : State F) (parent : ScopeId)
    (enclosing : Scope F) (count : Nat) :
    choiceStateFast before parent enclosing count = choiceState before parent enclosing count := by
  rcases before with ⟨roles, aliases, scopes, nextChoice, equations, calls, cells, choices, config⟩
  unfold choiceStateFast choiceState choiceAliases
  cases hcond : (config.eliminateSelectors && decide (count > 0)) with
  | false => simp [hcond]
  | true =>
      simp only [hcond, ↓reduceIte]
      cases enclosing.activation <;> rfl

/-- Zero-copy (`RC = 1`) equivalent of `choice`, avoiding `StateT.get`/`set`
state duplication on large chips. -/
def choiceFast [Field F] (parent : ScopeId) (count : Nat) : Build F (List ScopeId) := fun before =>
  match before.scopes[parent]? with
  | none => .error "invalid activation scope"
  | some enclosing =>
      let children := choiceChildren before count
      .ok (children, choiceStateFast before parent enclosing count)

private theorem choiceFast_eq [Field F] (parent : ScopeId) (count : Nat) (s : State F) :
    choiceFast parent count s = choice parent count s := by
  unfold choiceFast choice getScope
  cases hsc : s.scopes[parent]? with
  | none =>
      simp only [hsc, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.pure]
      rfl
  | some enclosing =>
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
        set, MonadStateOf.set, StateT.set, pure, StateT.pure, Except.pure, hsc,
        choiceStateFast_eq]

private def resolveMatchType (ctx : Ctx F) (function : String) (locals : Locals F)
    (expr : Expr F) (target : Option (WireValue Witness)) : Build F Ty :=
  match target with
  | some dest => pure dest.type
  | none =>
      match inferTypeSpine ctx (locals.map fun (name, value) => (name, value.type)) expr with
      | some t => pure t
      | none => liftM ((inferType ctx.program function
          (locals.map fun (name, value) => (name, value.type)) expr).mapError reprStr)

def enumComplementFast? [Field F] [DecidableEq F] (enumMap : Std.HashMap String EnumDecl)
    (scrutinee : Symbolic F) (previous : List (List (Polynomial F))) :
    Option (Polynomial F) :=
  if previous.isEmpty then none
  else
    match scrutinee.type with
    | .enum name =>
        match enumMap[name]? with
        | none => none
        | some definition =>
            let M := definition.constructors.length
            match Layout.enumParts M (.const 0) scrutinee.words with
            | none => none
            | some (tag, _) =>
                match previous.mapM (matchEnumTagDiff tag M) with
                | none => none
                | some excluded =>
                    if excluded.eraseDups.length != excluded.length then none
                    else
                      let remaining := (List.range M).filter fun c => !excluded.contains c
                      if remaining.length ≤ 2 || (remaining.length == 3 && previous.length ≥ 2) then
                        some (prodDiffs tag remaining)
                      else none
    | _ => none

def compileArmFailuresFast [Field F] [DecidableEq F] (enumMap : Std.HashMap String EnumDecl)
    (scrutinee : Symbolic F) (scope : ScopeId) (previous : List (List (Polynomial F))) :
    Build F Unit :=
  match enumComplementFast? enumMap scrutinee previous with
  | some poly => equation scope poly
  | none => compileFailures scope previous

private theorem enumComplementFast?_eq [Field F] [DecidableEq F] (decls : Declarations)
    (scrutinee : Symbolic F) (previous : List (List (Polynomial F))) :
    enumComplementFast? (buildEnumMap decls) scrutinee previous =
      enumComplement? decls scrutinee previous := by
  unfold enumComplementFast? enumComplement?
  split
  · rfl
  · cases scrutinee.type with
    | field | ptr _ | tuple _ => rfl
    | enum name =>
        simp only [buildEnumMap_getElem?]

private theorem compileArmFailuresFast_eq [Field F] [DecidableEq F] (decls : Declarations)
    (scrutinee : Symbolic F) (scope : ScopeId) (previous : List (List (Polynomial F))) (s : State F) :
    compileArmFailuresFast (buildEnumMap decls) scrutinee scope previous s =
      compileArmFailures decls scrutinee scope previous s := by
  unfold compileArmFailuresFast compileArmFailures
  rw [enumComplementFast?_eq]

mutual
  def lowerFast [Field F] [DecidableEq F] (ctx : Ctx F) (function : String)
      (locals : Locals F) (scope : ScopeId) (expr : Expr F)
      (target : Option (WireValue Witness) := none) : Build F (Symbolic F) := do
    let step : Build F (Symbolic F) := do
      match expr with
      | .literal value => pure (WireValue.field (.const value))
      | .var name => do
          let some (_, value) := locals.find? (·.1 == name) | throw s!"unbound variable {name}"
          pure value
      | .tuple items => do
          pure (.tuple (← lowerArgsFast ctx function locals scope items))
      | .construct name ctor args => do
          let some definition := ctx.enumMap[name]? | throw "unknown enum"
          let index := definition.constructors.findIdx (·.name == ctor)
          let some constructor := definition.constructors[index]? | throw "unknown constructor"
          let values ← lowerArgsFast ctx function locals scope args
          if values.map WireValue.type ≠ constructor.fields then throw "constructor argument types"
          let width ← liftM (ctx.typeWidth (.enum name))
          let payload := values.flatMap WireValue.words
          let tagWidth := Layout.tagWidth definition.constructors.length
          if payload.length + tagWidth > width then throw "constructor payload width"
          pure ⟨.enum name, Layout.enumWords definition.constructors.length (.const (index : F))
            (payload ++ List.replicate (width - tagWidth - payload.length) (.const 0))⟩
      | .project operand index => do
          let value ← lowerFast ctx function locals scope operand
          let .tuple types := value.type | throw "non-tuple projection"
          let items ← splitValuesCtx ctx types value.words
          let some result := items[index]? | throw "projection out of bounds"
          pure result
      | .letValue pat value body => do
          let value ← lowerFast ctx function locals scope value
          let (conditions, bindings) ← patternCtx ctx pat value
          for condition in conditions do equation scope condition
          lowerFast ctx function (bindings ++ locals) scope body target
      | .store operand => do
          let value ← lowerFast ctx function locals scope operand
          let result ← destinationCtx ctx scope (.ptr value.type) target
          let [address] := result.words | throw "pointer width"
          modify fun state => { state with cells := state.cells.push ⟨scope, .var address, value⟩ }
          pure (result.map Polynomial.var)
      | .load operand => do
          let pointer ← lowerFast ctx function locals scope operand
          let ⟨.ptr type, [address]⟩ := pointer | throw "non-pointer load"
          let result ← destinationCtx ctx scope type target
          let value := result.map Polynomial.var
          modify fun state => { state with cells := state.cells.push ⟨scope, address, value⟩ }
          pure value
      | .neg operand => do
          pure (.field (.sub (.const 0) (← asField (← lowerFast ctx function locals scope operand))))
      | .hint type key _ => do
          let _ ← lowerFast ctx function locals scope key
          if !ctx.typePointerFree type then throw "hint result contains pointers"
          let result ← destinationCtx ctx scope type target
          validateValue ctx.program.enums scope (result.map Polynomial.var)
          pure (result.map Polynomial.var)
      | .assertEq _ left right => do
          let left ← lowerFast ctx function locals scope left
          let right ← lowerFast ctx function locals scope right
          if !ctx.typePointerFree left.type then throw "assertion contains pointers"
          equalValue scope left right
          pure (.tuple [])
      | .ptrEq left right => do
          let ⟨.ptr t₁, [a₁]⟩ ← lowerFast ctx function locals scope left | throw "non-pointer ptr_eq"
          let ⟨.ptr t₂, [a₂]⟩ ← lowerFast ctx function locals scope right | throw "non-pointer ptr_eq"
          if t₁ ≠ t₂ then throw "mismatched pointer types in ptr_eq"
          let diff := Polynomial.sub a₁ a₂
          let [eqBranch, neqBranch] ← choiceFast scope 2 | throw "ptr_eq choice"
          equation eqBranch diff
          failure neqBranch [diff]
          let eqScope ← getScope eqBranch
          pure (.field eqScope.activation)
      | .binary op left right => do
          let left ← asField (← lowerFast ctx function locals scope left)
          let right ← asField (← lowerFast ctx function locals scope right)
          match op with
          | .add => pure (.field (.add left right))
          | .sub => pure (.field (.sub left right))
          | .mul => pure (.field (.mul left right))
          | .div =>
              match right.constantInverse? with
              | some inverse => pure (.field (.mul left (.const inverse)))
              | none => do
                  let inverse ← fresh (.auxiliary scope)
                  equation scope (.sub (.mul right (.var inverse)) (.const 1))
                  pure (.field (.mul left (.var inverse)))
      | .call name args => do
          let some callee := ctx.sigMap[name]? | throw s!"unknown function {name}"
          let args ← lowerArgsFast ctx function locals scope args
          if args.map WireValue.type ≠ callee.params.map Prod.snd then throw "call argument types"
          let result ← destinationCtx ctx scope callee.result target
          modify fun state => { state with calls := state.calls.push ⟨scope, name, args, result⟩ }
          pure (result.map Polynomial.var)
      | .matchValue scrutinee arms => do
          let _ ← liftM ((Circuit.Compiler.checkPatterns ctx.program.enums function arms []).mapError reprStr)
          let type ← resolveMatchType ctx function locals expr target
          let scrutinee ← lowerFast ctx function locals scope scrutinee
          let result ← destinationCtx ctx scope type target
          let retained := retainArmsFast ctx.enumMap arms
          let branches ← choiceFast scope retained.length
          lowerArmsFast ctx function locals scrutinee result branches arms []
          pure (result.map Polynomial.var)
    let value ← step
    if let some result := target then
      equalValue scope (result.map Polynomial.var) value
      return result.map Polynomial.var
    return value
  termination_by sizeOf expr

  def lowerArgsFast [Field F] [DecidableEq F] (ctx : Ctx F) (function : String)
      (locals : Locals F) (scope : ScopeId) (args : List (Expr F)) : Build F (List (Symbolic F)) := do
    match args with
    | [] => return []
    | arg :: rest => return (← lowerFast ctx function locals scope arg) ::
        (← lowerArgsFast ctx function locals scope rest)
  termination_by sizeOf args

  def lowerArmsFast [Field F] [DecidableEq F] (ctx : Ctx F) (function : String)
      (locals : Locals F) (scrutinee : Symbolic F) (result : WireValue Witness)
      (scopes : List ScopeId) (arms : List (Pattern F × Expr F))
      (previous : List (List (Polynomial F))) : Build F Unit := do
    match scopes, arms with
    | [], [] => pure ()
    | scope :: scopes, (pat, body) :: rest => do
        let (conditions, bindings) ← patternCtx ctx pat scrutinee
        for condition in conditions do equation scope condition
        compileArmFailuresFast ctx.enumMap scrutinee scope previous
        let _ ← lowerFast ctx function (bindings ++ locals) scope body (some result)
        if irrefutableFast ctx.enumMap pat then pure ()
        else lowerArmsFast ctx function locals scrutinee result scopes rest (previous ++ [conditions])
    | _, _ => throw "branch scope mismatch"
  termination_by sizeOf arms
end

mutual
  private theorem lowerFast_eq [Field F] [DecidableEq F] {program : Program F}
      (hdecls : checkDeclarations program.enums = .ok ()) (fnName : String)
      (locals : Locals F) (scope : ScopeId) (expr : Expr F)
      (target : Option (WireValue Witness)) {ty : Ty}
      (hinfer : inferType program fnName (locals.map fun (n, v) => (n, v.type)) expr = .ok ty)
      (htarget : ∀ t, target = some t → t.type = ty) (s : State F) :
      lowerFast (Ctx.ofProgram program) fnName locals scope expr target s =
        lower program fnName locals scope expr target s ∧
      (∀ res s', lower program fnName locals scope expr target s = .ok (res, s') →
        res.type = ty) := by
    suffices hstep : ∀ (stepF stepO : Build F (Symbolic F)),
        stepF s = stepO s →
        (∀ v s', stepO s = .ok (v, s') → v.type = ty) →
        (do let value ← stepF
            if let some result := target then
              equalValue scope (result.map Polynomial.var) value
              return result.map Polynomial.var
            return value) s =
        (do let value ← stepO
            if let some result := target then
              equalValue scope (result.map Polynomial.var) value
              return result.map Polynomial.var
            return value) s ∧
        (∀ res s',
          (do let value ← stepO
              if let some result := target then
                equalValue scope (result.map Polynomial.var) value
                return result.map Polynomial.var
              return value) s = .ok (res, s') → res.type = ty) by
      unfold lowerFast lower
      apply hstep
      · match expr with
        | .literal _ => rfl
        | .var _ => rfl
        | .tuple items =>
            unfold inferType at hinfer
            obtain ⟨ts, hts, _⟩ := except_bind_ok.mp hinfer
            exact stateT_bind_congr (lowerArgsFast_eq hdecls fnName locals scope items hts s).1
              fun _ _ _ => rfl
        | .construct name ctor args =>
            unfold inferType at hinfer
            cases hfc : program.enums.findConstructor? name ctor with
            | none => simp [hfc] at hinfer
            | some defn =>
                simp only [hfc] at hinfer
                split at hinfer
                · cases hinfer
                · simp only [pure_bind] at hinfer
                  obtain ⟨ts, hts, _⟩ := except_bind_ok.mp hinfer
                  dsimp only
                  rw [show (Ctx.ofProgram program).enumMap[name]? = program.enums.findEnum? name from
                    buildEnumMap_getElem? program.enums name]
                  cases hdef : program.enums.findEnum? name with
                  | none => rfl
                  | some definition =>
                      dsimp only
                      cases hctor : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
                      | none => rfl
                      | some constructor =>
                          dsimp only
                          apply stateT_bind_congr (lowerArgsFast_eq hdecls fnName locals scope args hts s).1
                          intro vals s1 _
                          split
                          · rfl
                          · simp only [stateT_pure_bind]
                            unfold getLayout
                            rw [Ctx.typeWidth_eq hdecls (.enum name),
                              stateT_lift_bind, stateT_lift_bind]
                            cases program.enums.layout (.enum name) with
                            | error _ => rfl
                            | ok _ => rfl
        | .project operand idx =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, _⟩ := except_bind_ok.mp hinfer
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope operand none hvt (by rintro _ ⟨⟩) s).1
            intro val s1 _
            cases val.type with
            | field | ptr _ | enum _ => rfl
            | tuple types =>
                dsimp only
                exact stateT_bind_congr (splitValuesCtx_eq hdecls types val.words s1)
                  fun _ _ _ => rfl
        | .letValue pat val body =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, hrest⟩ := except_bind_ok.mp hinfer
            obtain ⟨bs, hbs, hbody⟩ := except_bind_ok.mp hrest
            have hval := lowerFast_eq hdecls fnName locals scope val none hvt (by rintro _ ⟨⟩) s
            apply stateT_bind_congr hval.1
            intro v s1 hvRun
            have hvTy := hval.2 v s1 hvRun
            apply stateT_bind_congr (patternCtx_eq hdecls pat v s1)
            intro pair s2 hpatRun
            rcases pair with ⟨conds, bindings⟩
            have hbindTy : bindings.map (fun (n, w) => (n, w.type)) = bs :=
              pattern_binding_types hpatRun (by rw [hvTy]; exact checkPattern_patternTypes hbs)
            apply stateT_bind_congr rfl
            intro _ s3 _
            have hbody' : inferType program fnName
                ((bindings ++ locals).map fun (n, w) => (n, w.type)) body = .ok ty := by
              rw [List.map_append, hbindTy]; exact hbody
            exact (lowerFast_eq hdecls fnName (bindings ++ locals) scope body target hbody' htarget s3).1
        | .store operand =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, _⟩ := except_bind_ok.mp hinfer
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope operand none hvt (by rintro _ ⟨⟩) s).1
            intro v s1 _
            exact stateT_bind_congr (destinationCtx_eq hdecls scope (.ptr v.type) target s1)
              fun _ _ _ => rfl
        | .load operand =>
            unfold inferType at hinfer
            obtain ⟨pt, hpt, _⟩ := except_bind_ok.mp hinfer
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope operand none hpt (by rintro _ ⟨⟩) s).1
            intro p s1 _
            cases p with
            | mk pty pws =>
                cases pty with
                | field | tuple _ | enum _ => rfl
                | ptr t =>
                    cases pws with
                    | nil => rfl
                    | cons a rest =>
                        cases rest with
                        | cons _ _ => rfl
                        | nil =>
                            dsimp only
                            exact stateT_bind_congr (destinationCtx_eq hdecls scope t target s1)
                              fun _ _ _ => rfl
        | .neg operand =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, _⟩ := except_bind_ok.mp hinfer
            exact stateT_bind_congr (lowerFast_eq hdecls fnName locals scope operand none hvt (by rintro _ ⟨⟩) s).1
              fun _ _ _ => rfl
        | .hint type key _ =>
            unfold inferType at hinfer
            obtain ⟨kt, hkt, _⟩ := except_bind_ok.mp hinfer
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope key none hkt (by rintro _ ⟨⟩) s).1
            intro _ s1 _
            rw [Ctx.typePointerFree_eq hdecls type]
            split
            · rfl
            · simp only [stateT_pure_bind]
              exact stateT_bind_congr (destinationCtx_eq hdecls scope type target s1)
                fun _ _ _ => rfl
        | .assertEq _ left right =>
            unfold inferType at hinfer
            obtain ⟨lt, hlt, hrest⟩ := except_bind_ok.mp hinfer
            obtain ⟨rt, hrt, _⟩ := except_bind_ok.mp hrest
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope left none hlt (by rintro _ ⟨⟩) s).1
            intro lv s1 _
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope right none hrt (by rintro _ ⟨⟩) s1).1
            intro _ s2 _
            rw [Ctx.typePointerFree_eq hdecls lv.type]
        | .ptrEq left right =>
            unfold inferType at hinfer
            obtain ⟨lt, hlt, hrest⟩ := except_bind_ok.mp hinfer
            cases lt with
            | field | tuple _ | enum _ => cases hrest
            | ptr _ =>
                obtain ⟨rt, hrt, _⟩ := except_bind_ok.mp hrest
                apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope left none hlt (by rintro _ ⟨⟩) s).1
                intro lv s1 _
                cases lv with
                | mk lty lws =>
                    cases lty with
                    | field | tuple _ | enum _ => rfl
                    | ptr t1 =>
                        cases lws with
                        | nil => rfl
                        | cons a1 rest1 =>
                            cases rest1 with
                            | cons _ _ => rfl
                            | nil =>
                                dsimp only
                                apply stateT_bind_congr
                                  (lowerFast_eq hdecls fnName locals scope right none hrt (by rintro _ ⟨⟩) s1).1
                                intro rv s2 _
                                cases rv with
                                | mk rty rws =>
                                    cases rty with
                                    | field | tuple _ | enum _ => rfl
                                    | ptr t2 =>
                                        cases rws with
                                        | nil => rfl
                                        | cons a2 rest2 =>
                                            cases rest2 with
                                            | cons _ _ => rfl
                                            | nil =>
                                                dsimp only
                                                by_cases hteq : t1 = t2
                                                · rw [if_neg (not_not.mpr hteq), if_neg (not_not.mpr hteq),
                                                    stateT_pure_bind, stateT_pure_bind]
                                                  exact stateT_bind_congr (choiceFast_eq scope 2 s2)
                                                    fun _ _ _ => rfl
                                                · rw [if_pos hteq, if_pos hteq]; rfl
        | .binary _ left right =>
            unfold inferType at hinfer
            obtain ⟨lt, hlt, hrest1⟩ := except_bind_ok.mp hinfer
            obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
            obtain ⟨rt, hrt, _⟩ := except_bind_ok.mp hrest2
            apply stateT_bind_congr (lowerFast_eq hdecls fnName locals scope left none hlt (by rintro _ ⟨⟩) s).1
            intro _ s1 _
            apply stateT_bind_congr rfl
            intro _ s2 _
            exact stateT_bind_congr (lowerFast_eq hdecls fnName locals scope right none hrt (by rintro _ ⟨⟩) s2).1
              fun _ _ _ => rfl
        | .call name args =>
            unfold inferType at hinfer
            cases hsig : program.findSignature? name with
            | none => simp [hsig] at hinfer
            | some callee =>
                simp only [hsig] at hinfer
                split at hinfer
                · cases hinfer
                · simp only [pure_bind] at hinfer
                  obtain ⟨ts, hts, _⟩ := except_bind_ok.mp hinfer
                  dsimp only
                  rw [show (Ctx.ofProgram program).sigMap[name]? = program.findSignature? name from
                    signatureMap_getElem?_eq program name]
                  simp only [hsig]
                  apply stateT_bind_congr (lowerArgsFast_eq hdecls fnName locals scope args hts s).1
                  intro vals s1 _
                  split
                  · rfl
                  · simp only [stateT_pure_bind]
                    exact stateT_bind_congr (destinationCtx_eq hdecls scope callee.result target s1)
                      fun _ _ _ => rfl
        | .matchValue scrutinee arms =>
            have hst : ∃ st, inferType program fnName (locals.map fun (n, v) => (n, v.type)) scrutinee = .ok st ∧
                checkArms program fnName (locals.map fun (n, v) => (n, v.type)) st ty arms = .ok () := by
              unfold inferType at hinfer
              obtain ⟨st, hst, hrest⟩ := except_bind_ok.mp hinfer
              cases arms with
              | nil => cases hrest
              | cons arm rest =>
                  rcases arm with ⟨pat, body⟩
                  obtain ⟨bs, hbs, hrest1⟩ := except_bind_ok.mp hrest
                  obtain ⟨rt, hbody, hrest2⟩ := except_bind_ok.mp hrest1
                  obtain ⟨_, hca, hret⟩ := except_bind_ok.mp hrest2
                  obtain rfl := except_pure_ok.mp hret
                  refine ⟨st, hst, ?_⟩
                  simp only [checkArms, hbs, hbody, requireType, ↓reduceIte, hca,
                    bind, Except.bind, pure, Except.pure]
            obtain ⟨st, hscrut, hca⟩ := hst
            have htypeEq : ∀ s0 : State F,
                resolveMatchType (Ctx.ofProgram program) fnName locals (.matchValue scrutinee arms) target s0 =
                (liftM ((inferType program fnName
                  (locals.map fun (name, (value : Symbolic F)) => (name, value.type))
                  (.matchValue scrutinee arms)).mapError reprStr) : Build F Ty) s0 := by
              intro s0
              unfold resolveMatchType
              cases target with
              | some dest =>
                  dsimp only
                  rw [hinfer, htarget dest rfl]
                  rfl
              | none =>
                  dsimp only
                  rw [inferTypeSpine_eq (.matchValue scrutinee arms) hinfer, hinfer]
                  rfl
            apply stateT_bind_congr rfl
            intro _ s1 _
            apply stateT_bind_congr (htypeEq s1)
            intro resolvedTy s2 htyRun
            have hresTyEq : resolvedTy = ty := by
              have ⟨hm, _⟩ := stateT_lift_ok htyRun
              rw [hinfer] at hm
              exact (Except.ok.inj hm).symm
            subst hresTyEq
            have hscr := lowerFast_eq hdecls fnName locals scope scrutinee none hscrut (by rintro _ ⟨⟩) s2
            apply stateT_bind_congr hscr.1
            intro sv s3 hscrRun
            have hsvTy : sv.type = st := hscr.2 sv s3 hscrRun
            apply stateT_bind_congr (destinationCtx_eq hdecls scope resolvedTy target s3)
            intro res s4 hdestRun
            have hresTy : res.type = resolvedTy := destination_type_eq hdestRun
            rw [show retainArmsFast (Ctx.ofProgram program).enumMap arms = retainArms program.enums arms from
              retainArmsFast_eq program.enums arms]
            apply stateT_bind_congr (choiceFast_eq scope (retainArms program.enums arms).length s4)
            intro branches s5 _
            apply stateT_bind_congr (lowerArmsFast_eq hdecls fnName locals sv res branches arms []
              (by rw [hsvTy, hresTy]; exact hca) s5)
            intro _ _ _
            rfl
      · intro v s' hrun
        match expr with
        | .literal _ =>
            unfold inferType at hinfer
            obtain rfl := except_pure_ok.mp hinfer
            obtain ⟨rfl, _⟩ := stateT_pure_ok hrun
            rfl
        | .var name =>
            unfold inferType at hinfer
            cases hfind : locals.find? (·.1 == name) with
            | none => simp only [hfind] at hrun; cases hrun
            | some pair =>
                rcases pair with ⟨nm, val⟩
                simp only [hfind] at hrun
                obtain ⟨rfl, _⟩ := stateT_pure_ok hrun
                have hfindM : (locals.map fun (n, w) => (n, w.type)).find? (·.1 == name) = some (nm, val.type) := by
                  simp [List.find?_map, Function.comp_def, hfind]
                simp only [hfindM] at hinfer
                exact except_pure_ok.mp hinfer
        | .tuple items =>
            unfold inferType at hinfer
            obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp hinfer
            obtain rfl := except_pure_ok.mp hret
            obtain ⟨vals, s1, hargs, hret2⟩ := stateT_bind_ok hrun
            obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
            simp [WireValue.tuple, (lowerArgsFast_eq hdecls fnName locals scope items hts s).2 vals s1 hargs]
        | .construct name ctor args =>
            unfold inferType at hinfer
            cases hfc : program.enums.findConstructor? name ctor with
            | none => simp [hfc] at hinfer
            | some defn =>
                simp only [hfc] at hinfer
                split at hinfer
                · cases hinfer
                · simp only [pure_bind] at hinfer
                  obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp hinfer
                  obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest1
                  obtain rfl := except_pure_ok.mp hret
                  cases hdef : program.enums.findEnum? name with
                  | none => simp only [hdef] at hrun; cases hrun
                  | some definition =>
                      simp only [hdef] at hrun
                      cases hctor : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
                      | none => simp only [hctor] at hrun; cases hrun
                      | some constructor =>
                          simp only [hctor] at hrun
                          obtain ⟨_, _, _, hrest2⟩ := stateT_bind_ok hrun
                          split at hrest2
                          · cases hrest2
                          · simp only [stateT_pure_bind] at hrest2
                            obtain ⟨_, _, _, hrest3⟩ := stateT_bind_ok hrest2
                            split at hrest3
                            · cases hrest3
                            · simp only [stateT_pure_bind] at hrest3
                              obtain ⟨rfl, _⟩ := stateT_pure_ok hrest3
                              rfl
        | .project operand idx =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, hrest⟩ := except_bind_ok.mp hinfer
            cases vt with
            | field | ptr _ | enum _ => cases hrest
            | tuple ts =>
                cases hget : ts[idx]? with
                | none => simp [hget] at hrest
                | some t =>
                    simp only [hget] at hrest
                    obtain rfl := except_pure_ok.mp hrest
                    obtain ⟨val, s1, hop, hrest2⟩ := stateT_bind_ok hrun
                    have hvalTy := (lowerFast_eq hdecls fnName locals scope operand none hvt (by rintro _ ⟨⟩) s).2 val s1 hop
                    simp only [hvalTy] at hrest2
                    obtain ⟨items, s2, hsplit, hrest3⟩ := stateT_bind_ok hrest2
                    cases hitem : items[idx]? with
                    | none => simp only [hitem] at hrest3; cases hrest3
                    | some res =>
                        simp only [hitem] at hrest3
                        obtain ⟨rfl, _⟩ := stateT_pure_ok hrest3
                        have hmt := splitValues_types hsplit
                        have hgetM : (items.map WireValue.type)[idx]? = some res.type := by
                          simp [List.getElem?_map, hitem]
                        rw [hmt, hget] at hgetM
                        exact Option.some.inj hgetM.symm
        | .letValue pat val body =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, hrest⟩ := except_bind_ok.mp hinfer
            obtain ⟨bs, hbs, hbody⟩ := except_bind_ok.mp hrest
            obtain ⟨v0, s1, hvRun, hrest1⟩ := stateT_bind_ok hrun
            have hvTy := (lowerFast_eq hdecls fnName locals scope val none hvt (by rintro _ ⟨⟩) s).2 v0 s1 hvRun
            obtain ⟨⟨conds, bindings⟩, s2, hpatRun, hrest2⟩ := stateT_bind_ok hrest1
            obtain ⟨_, s3, _, hbodyRun⟩ := stateT_bind_ok hrest2
            have hbindTy : bindings.map (fun (n, w) => (n, w.type)) = bs :=
              pattern_binding_types hpatRun (by rw [hvTy]; exact checkPattern_patternTypes hbs)
            have hbody' : inferType program fnName
                ((bindings ++ locals).map fun (n, w) => (n, w.type)) body = .ok ty := by
              rw [List.map_append, hbindTy]; exact hbody
            exact (lowerFast_eq hdecls fnName (bindings ++ locals) scope body target hbody' htarget s3).2 v s' hbodyRun
        | .store operand =>
            unfold inferType at hinfer
            obtain ⟨vt, hvt, hret⟩ := except_bind_ok.mp hinfer
            obtain rfl := except_pure_ok.mp hret
            obtain ⟨val, s1, hop, hrest1⟩ := stateT_bind_ok hrun
            have hvTy := (lowerFast_eq hdecls fnName locals scope operand none hvt (by rintro _ ⟨⟩) s).2 val s1 hop
            obtain ⟨res, s2, hdest, hrest2⟩ := stateT_bind_ok hrest1
            have hresTy := destination_type_eq hdest
            cases hws : res.words with
            | nil => simp only [hws] at hrest2; cases hrest2
            | cons a rest =>
                cases rest with
                | cons _ _ => simp only [hws] at hrest2; cases hrest2
                | nil =>
                    simp only [hws] at hrest2
                    obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok hrest2
                    obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
                    simp [WireValue.map, hresTy, hvTy]
        | .load operand =>
            unfold inferType at hinfer
            obtain ⟨pt, hpt, hrest⟩ := except_bind_ok.mp hinfer
            cases pt with
            | field | tuple _ | enum _ => cases hrest
            | ptr targetTy =>
                obtain rfl := except_pure_ok.mp hrest
                obtain ⟨ptr, s1, hop, hrest1⟩ := stateT_bind_ok hrun
                have hpTy := (lowerFast_eq hdecls fnName locals scope operand none hpt (by rintro _ ⟨⟩) s).2 ptr s1 hop
                cases ptr with
                | mk pty pws =>
                    dsimp only at hpTy
                    subst hpTy
                    cases pws with
                    | nil => cases hrest1
                    | cons a rest =>
                        cases rest with
                        | cons _ _ => cases hrest1
                        | nil =>
                            obtain ⟨res, s2, hdest, hrest2⟩ := stateT_bind_ok hrest1
                            obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok hrest2
                            obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
                            simpa [WireValue.map] using destination_type_eq hdest
        | .neg operand =>
            unfold inferType at hinfer
            obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp hinfer
            obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest1
            obtain rfl := except_pure_ok.mp hret
            obtain ⟨_, _, _, h1⟩ := stateT_bind_ok hrun
            obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok h1
            obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
            rfl
        | .hint type key _ =>
            unfold inferType at hinfer
            obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp hinfer
            obtain ⟨_, _, hchk⟩ := except_bind_ok.mp hrest1
            obtain ⟨rfl, _⟩ := checkHintType_ok hchk
            obtain ⟨_, _, _, hrest2⟩ := stateT_bind_ok hrun
            split at hrest2
            · cases hrest2
            · simp only [stateT_pure_bind] at hrest2
              obtain ⟨res, _, hdest, hrest3⟩ := stateT_bind_ok hrest2
              obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok hrest3
              obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
              simpa [WireValue.map] using destination_type_eq hdest
        | .assertEq _ _ _ =>
            unfold inferType at hinfer
            obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp hinfer
            obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
            obtain ⟨_, _, hrest3⟩ := except_bind_ok.mp hrest2
            split at hrest3
            · cases hrest3
            · simp only [pure_bind] at hrest3
              obtain rfl := except_pure_ok.mp hrest3
              obtain ⟨_, _, _, h1⟩ := stateT_bind_ok hrun
              obtain ⟨_, _, _, h2⟩ := stateT_bind_ok h1
              split at h2
              · cases h2
              · simp only [stateT_pure_bind] at h2
                obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok h2
                obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
                rfl
        | .ptrEq _ _ =>
            unfold inferType at hinfer
            obtain ⟨lt, _, hrest1⟩ := except_bind_ok.mp hinfer
            cases lt with
            | field | tuple _ | enum _ => cases hrest1
            | ptr _ =>
                obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
                obtain ⟨_, _, hrest3⟩ := except_bind_ok.mp hrest2
                obtain rfl := except_pure_ok.mp hrest3
                obtain ⟨lv, _, _, h1⟩ := stateT_bind_ok hrun
                cases lv with
                | mk lty lws =>
                    cases lty with
                    | field | tuple _ | enum _ => cases h1
                    | ptr t1 =>
                        cases lws with
                        | nil => cases h1
                        | cons a1 rest1 =>
                            cases rest1 with
                            | cons _ _ => cases h1
                            | nil =>
                                obtain ⟨rv, _, _, h2⟩ := stateT_bind_ok h1
                                cases rv with
                                | mk rty rws =>
                                    cases rty with
                                    | field | tuple _ | enum _ => cases h2
                                    | ptr t2 =>
                                        cases rws with
                                        | nil => cases h2
                                        | cons a2 rest2 =>
                                            cases rest2 with
                                            | cons _ _ => cases h2
                                            | nil =>
                                                dsimp only at h2
                                                by_cases hteq : t1 = t2
                                                · rw [if_neg (not_not.mpr hteq), stateT_pure_bind] at h2
                                                  obtain ⟨bs, _, _, h3⟩ := stateT_bind_ok h2
                                                  cases bs with
                                                  | nil => cases h3
                                                  | cons b1 bs1 =>
                                                      cases bs1 with
                                                      | nil => cases h3
                                                      | cons b2 bs2 =>
                                                          cases bs2 with
                                                          | cons _ _ => cases h3
                                                          | nil =>
                                                              obtain ⟨_, _, _, h4⟩ := stateT_bind_ok h3
                                                              obtain ⟨_, _, _, h5⟩ := stateT_bind_ok h4
                                                              obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok h5
                                                              obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
                                                              rfl
                                                · rw [if_pos hteq] at h2
                                                  cases h2
        | .binary op _ _ =>
            unfold inferType at hinfer
            obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp hinfer
            obtain ⟨_, _, hrest2⟩ := except_bind_ok.mp hrest1
            obtain ⟨_, _, hrest3⟩ := except_bind_ok.mp hrest2
            obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest3
            obtain rfl := except_pure_ok.mp hret
            obtain ⟨_, _, _, h1⟩ := stateT_bind_ok hrun
            obtain ⟨_, _, _, h2⟩ := stateT_bind_ok h1
            obtain ⟨_, _, _, h3⟩ := stateT_bind_ok h2
            obtain ⟨right, _, _, h4⟩ := stateT_bind_ok h3
            cases op with
            | add | sub | mul =>
                obtain ⟨rfl, _⟩ := stateT_pure_ok h4
                rfl
            | div =>
                dsimp only at h4
                cases hinv : right.constantInverse? with
                | some _ =>
                    simp only [hinv] at h4
                    obtain ⟨rfl, _⟩ := stateT_pure_ok h4
                    rfl
                | none =>
                    simp only [hinv] at h4
                    obtain ⟨_, _, _, h5⟩ := stateT_bind_ok h4
                    obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok h5
                    obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
                    rfl
        | .call name _ =>
            unfold inferType at hinfer
            cases hsig : program.findSignature? name with
            | none => simp [hsig] at hinfer
            | some callee =>
                simp only [hsig] at hinfer hrun
                split at hinfer
                · cases hinfer
                · simp only [pure_bind] at hinfer
                  obtain ⟨_, _, hrest1⟩ := except_bind_ok.mp hinfer
                  obtain ⟨_, _, hret⟩ := except_bind_ok.mp hrest1
                  obtain rfl := except_pure_ok.mp hret
                  obtain ⟨_, _, _, h1⟩ := stateT_bind_ok hrun
                  split at h1
                  · cases h1
                  · simp only [stateT_pure_bind] at h1
                    obtain ⟨res, _, hdest, h2⟩ := stateT_bind_ok h1
                    obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok h2
                    obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
                    simpa [WireValue.map] using destination_type_eq hdest
        | .matchValue scrutinee arms =>
            obtain ⟨_, _, _, h1⟩ := stateT_bind_ok hrun
            obtain ⟨resolvedTy, _, htyRun, h2⟩ := stateT_bind_ok h1
            have hresTyEq : resolvedTy = ty := by
              have ⟨hm, _⟩ := stateT_lift_ok htyRun
              rw [hinfer] at hm
              exact (Except.ok.inj hm).symm
            subst hresTyEq
            obtain ⟨_, _, _, h3⟩ := stateT_bind_ok h2
            obtain ⟨res, _, hdest, h4⟩ := stateT_bind_ok h3
            obtain ⟨_, _, _, h5⟩ := stateT_bind_ok h4
            obtain ⟨_, _, _, hret2⟩ := stateT_bind_ok h5
            obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
            simpa [WireValue.map] using destination_type_eq hdest
    · intro stepF stepO hstepEq hstepTy
      constructor
      · exact stateT_bind_congr hstepEq fun _ _ _ => rfl
      · intro res s' hrun
        obtain ⟨v, s1, hv, htail⟩ := stateT_bind_ok hrun
        cases target with
        | none =>
            obtain ⟨rfl, _⟩ := stateT_pure_ok htail
            exact hstepTy v s1 hv
        | some t =>
            obtain ⟨_, _, _, hret⟩ := stateT_bind_ok htail
            obtain ⟨rfl, _⟩ := stateT_pure_ok hret
            simpa [WireValue.map] using htarget t rfl
  termination_by sizeOf expr

  private theorem lowerArgsFast_eq [Field F] [DecidableEq F] {program : Program F}
      (hdecls : checkDeclarations program.enums = .ok ()) (fnName : String)
      (locals : Locals F) (scope : ScopeId) (args : List (Expr F)) {tys : List Ty}
      (hinfer : inferTypes program fnName (locals.map fun (n, v) => (n, v.type)) args = .ok tys)
      (s : State F) :
      lowerArgsFast (Ctx.ofProgram program) fnName locals scope args s =
        lowerArgs program fnName locals scope args s ∧
      (∀ vals s', lowerArgs program fnName locals scope args s = .ok (vals, s') →
        vals.map WireValue.type = tys) := by
    match args with
    | [] =>
        unfold inferTypes at hinfer
        obtain rfl := except_pure_ok.mp hinfer
        unfold lowerArgsFast lowerArgs
        exact ⟨rfl, fun vals s' h => by obtain ⟨rfl, _⟩ := stateT_pure_ok h; rfl⟩
    | arg :: rest =>
        unfold inferTypes at hinfer
        obtain ⟨t, ht, hrest⟩ := except_bind_ok.mp hinfer
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp hrest
        obtain rfl := except_pure_ok.mp hret
        have h1 := lowerFast_eq hdecls fnName locals scope arg none ht (by rintro _ ⟨⟩) s
        constructor
        · unfold lowerArgsFast lowerArgs
          exact stateT_bind_congr h1.1 fun _ s1 _ =>
            stateT_bind_congr (lowerArgsFast_eq hdecls fnName locals scope rest hts s1).1
              fun _ _ _ => rfl
        · intro vals s' hrun
          unfold lowerArgs at hrun
          obtain ⟨v, s1, hv, hrestRun⟩ := stateT_bind_ok hrun
          obtain ⟨vs, s2, hvs, hret2⟩ := stateT_bind_ok hrestRun
          obtain ⟨rfl, _⟩ := stateT_pure_ok hret2
          simp [h1.2 v s1 hv,
            (lowerArgsFast_eq hdecls fnName locals scope rest hts s1).2 vs s2 hvs]
  termination_by sizeOf args

  private theorem lowerArmsFast_eq [Field F] [DecidableEq F] {program : Program F}
      (hdecls : checkDeclarations program.enums = .ok ()) (fnName : String)
      (locals : Locals F) (scrutinee : Symbolic F) (result : WireValue Witness)
      (scopes : List ScopeId) (arms : List (Pattern F × Expr F))
      (previous : List (List (Polynomial F)))
      (harms : checkArms program fnName (locals.map fun (n, v) => (n, v.type))
        scrutinee.type result.type arms = .ok ())
      (s : State F) :
      lowerArmsFast (Ctx.ofProgram program) fnName locals scrutinee result scopes arms previous s =
        lowerArms program fnName locals scrutinee result scopes arms previous s := by
    match scopes, arms with
    | [], [] => unfold lowerArmsFast lowerArms; rfl
    | scope :: scopes, (pat, body) :: rest =>
        unfold checkArms at harms
        obtain ⟨bs, hbs, hrest1⟩ := except_bind_ok.mp harms
        obtain ⟨bt, hbody, hrest2⟩ := except_bind_ok.mp hrest1
        obtain ⟨_, hreq, hcaRest⟩ := except_bind_ok.mp hrest2
        have hbtEq : result.type = bt := requireType_ok hreq
        unfold lowerArmsFast lowerArms
        apply stateT_bind_congr (patternCtx_eq hdecls pat scrutinee s)
        intro pair s1 hpatRun
        rcases pair with ⟨conds, bindings⟩
        have hbindTy : bindings.map (fun (n, w) => (n, w.type)) = bs :=
          pattern_binding_types hpatRun (checkPattern_patternTypes hbs)
        apply stateT_bind_congr rfl
        intro _ s2 _
        apply stateT_bind_congr (compileArmFailuresFast_eq program.enums scrutinee scope previous s2)
        intro _ s3 _
        have hbody' : inferType program fnName
            ((bindings ++ locals).map fun (n, w) => (n, w.type)) body = .ok result.type := by
          rw [List.map_append, hbindTy, hbtEq]; exact hbody
        apply stateT_bind_congr
          (lowerFast_eq hdecls fnName (bindings ++ locals) scope body (some result) hbody'
            (by intro t ht; cases ht; rfl) s3).1
        intro _ s4 _
        rw [show irrefutableFast (Ctx.ofProgram program).enumMap pat = pat.irrefutable program.enums from
          irrefutableFast_eq program.enums pat]
        split
        · rfl
        · exact lowerArmsFast_eq hdecls fnName locals scrutinee result scopes rest
            (previous ++ [conds]) hcaRest s4
    | [], _ :: _ | _ :: _, [] => unfold lowerArmsFast lowerArms; rfl
  termination_by sizeOf arms
end

/-- Certified O(S) linear-time lowering reusing a precomputed `Ctx F` (proved
equal to `Optimized.Compiler.function` under `typecheck program = .ok ()`). -/
def functionFast [Field F] [DecidableEq F] (ctx : Ctx F) (config : Config)
    (fn : Function F) (validateInputs : Bool := true) : Except String (ScopedChip F) := do
  let build : Build F (List (WireValue Witness) × WireValue Witness) := do
    let inputs ← (fn.params.map Prod.snd).mapM (freshValueCtx ctx .input)
    let output ← freshValueCtx ctx .output fn.result
    validateParameters ctx.program.enums validateInputs inputs
    let locals := (fn.params.map Prod.fst).zip (inputs.map (WireValue.map Polynomial.var))
    let _ ← lowerFast ctx fn.name locals 0 (SimplifyExpr.simplifyFast ctx.enumMap fn.body) (some output)
    return (inputs, output)
  let ((inputs, output), state) ← build.run { config, scopes := #[⟨.const 1, []⟩] }
  return ⟨fn.name, inputs, output, state.roles, state.aliases, state.scopes,
    state.equations, state.calls, state.cells, state.choices⟩

private theorem mapM_freshValue_types {decls : Declarations} {role : Role}
    {tys : List Ty} {s s' : State F} {vals : List (WireValue Witness)}
    (h : tys.mapM (freshValue decls role) s = .ok (vals, s')) :
    vals.map WireValue.type = tys := by
  induction tys generalizing s vals s' with
  | nil =>
      simp only [List.mapM_nil] at h
      obtain ⟨rfl, _⟩ := stateT_pure_ok h
      rfl
  | cons t ts ih =>
      simp only [List.mapM_cons] at h
      obtain ⟨v, s1, hv, hrest⟩ := stateT_bind_ok h
      obtain ⟨vs, s2, hvs, hret⟩ := stateT_bind_ok hrest
      obtain ⟨rfl, _⟩ := stateT_pure_ok hret
      simp [freshValue_type_eq hv, ih hvs]

private theorem zip_params_types {params : List (String × Ty)} {inputs : List (WireValue Witness)}
    (h : inputs.map WireValue.type = params.map Prod.snd) :
    ((params.map Prod.fst).zip (inputs.map (WireValue.map (Polynomial.var (F := F))))).map
      (fun (n, v) => (n, v.type)) = params := by
  induction params generalizing inputs with
  | nil => cases inputs <;> simp at h ⊢
  | cons p ps ih =>
      cases inputs with
      | nil => simp at h
      | cons i is =>
          rcases p with ⟨nm, ty⟩
          simp only [List.map_cons, List.cons.injEq] at h
          simp [WireValue.map, h.1, ih h.2]

/-- **`functionFast` equals certified `Optimized.Compiler.function`**:
for any typechecked program and member function, `functionFast (Ctx.ofProgram program)`
produces the exact same `Except String (ScopedChip F)` as `function`. -/
theorem functionFast_eq [Field F] [DecidableEq F] {program : Program F}
    (htc : typecheck program = .ok ()) (config : Config)
    {fn : Function F} (hfn : fn ∈ program.functions) (validateInputs : Bool := true) :
    functionFast (Ctx.ofProgram program) config fn validateInputs =
      function program config fn validateInputs := by
  have hdecls : checkDeclarations program.enums = .ok () := typecheck_declarations htc
  have hbody : inferType program fn.name fn.params fn.body = .ok fn.result :=
    typecheck_function htc hfn
  unfold functionFast function
  dsimp only [StateT.run]
  congr 1
  apply stateT_bind_congr (stateT_mapM_congr (fun t _ s => freshValueCtx_eq hdecls .input t s) _)
  intro inputs s1 hinRun
  have hinTy := mapM_freshValue_types hinRun
  apply stateT_bind_congr (freshValueCtx_eq hdecls .output fn.result s1)
  intro output s2 houtRun
  have houtTy := freshValue_type_eq houtRun
  apply stateT_bind_congr rfl
  intro _ s3 _
  have hlocTy := zip_params_types (F := F) hinTy
  have hsimpEq : SimplifyExpr.simplifyFast (Ctx.ofProgram program).enumMap fn.body =
      SimplifyExpr.simplify program.enums fn.body :=
    SimplifyExpr.simplifyFast_eq (buildEnumMap_getElem? program.enums) fn.body
  have hbody' : inferType program fn.name
      (((fn.params.map Prod.fst).zip (inputs.map (WireValue.map (Polynomial.var (F := F))))).map
        fun (n, v) => (n, v.type)) (SimplifyExpr.simplify program.enums fn.body) = .ok fn.result := by
    rw [hlocTy]; exact SimplifyExpr.simplify_inferType hbody
  rw [hsimpEq]
  exact stateT_bind_congr
    (lowerFast_eq hdecls fn.name _ 0 (SimplifyExpr.simplify program.enums fn.body) (some output) hbody'
      (by intro t ht; cases ht; exact houtTy) s3).1
    fun _ _ _ => rfl

end Compiler
end Aiur.Optimized
