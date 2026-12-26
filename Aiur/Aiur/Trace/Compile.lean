import Aiur.Optimized.Program
import Aiur.Optimized.CompileFast
import Aiur.Execution.Encode

/-! Untrusted, executable witness advice. This module does not change the
certified compiler. Its companion lowering must reproduce the source chip
exactly, and its placement must reproduce the certified final chip exactly. -/
namespace Aiur.Trace
open Optimized

inductive Operation (F : Type) where
  | assign (dest : List Witness) (values : List (Polynomial F))
  | inverse (dest : Witness) (value : Polynomial F)
  | choose (dest : List Witness) (tests : List (List (Polynomial F)))
  | failure (dest : List Witness) (differences : List (Polynomial F))
  | call (name : String) (args : List (Polynomial F)) (dest : List Witness)
  | store (type : Ty) (values : List (Polynomial F)) (dest : Witness)
  | load (type : Ty) (address : Polynomial F) (dest : List Witness)
  | hint (site : Nat) (type keyType : Ty) (key : List (Polynomial F)) (dest : List Witness) (channel : String := "")

structure Step (F : Type) where
  scope : ScopeId
  operation : Operation F

namespace Compiler
abbrev Symbolic := Optimized.Compiler.Symbolic
abbrev Locals := Optimized.Compiler.Locals

structure State (F : Type) where
  core : Optimized.Compiler.State F
  steps : Array (Step F) := #[]
  nextHint : Nat := 0

abbrev Build (F : Type) := StateT (State F) (Except String)

def core (action : Optimized.Compiler.Build F α) : Build F α := fun s =>
  match s with
  | ⟨c, steps, nextHint⟩ =>
      match action c with
      | .error e => .error e
      | .ok (value, next) => .ok (value, ⟨next, steps, nextHint⟩)

def emit (scope : ScopeId) (operation : Operation F) : Build F Unit := fun s =>
  match s with
  | ⟨c, steps, nextHint⟩ => .ok ((), ⟨c, steps.push ⟨scope, operation⟩, nextHint⟩)

def capture (action : Build F α) : Build F (α × Array (Step F)) := do
  let previous := (← get).steps
  modify fun state => { state with steps := #[] }
  let result ← action
  let steps := (← get).steps
  modify fun state => { state with steps := previous }
  return (result, steps)

def append (steps : Array (Step F)) : Build F Unit :=
  modify fun state => { state with steps := state.steps ++ steps }

def fresh (role : Role) : Build F Witness := core (Optimized.Compiler.fresh role)
def equation (scope : ScopeId) (p : Polynomial F) : Build F Unit :=
  core (Optimized.Compiler.equation scope p)
def getLayout (decls : Declarations) (type : Ty) : Build F Layout :=
  core (Optimized.Compiler.getLayout decls type)
def freshValue (decls : Declarations) (role : Role) (type : Ty) : Build F (WireValue Witness) :=
  core (Optimized.Compiler.freshValue decls role type)
def splitValues (decls : Declarations) (types : List Ty) (words : List α) :
    Build F (List (WireValue α)) := core (Optimized.Compiler.splitValues decls types words)
def pattern [Field F] (decls : Declarations) (pat : Pattern F) (value : Symbolic F) :
    Build F (List (Polynomial F) × Locals F) := core (Optimized.Compiler.pattern decls pat value)
def equalValue (scope : ScopeId) (left right : Symbolic F) : Build F Unit :=
  core (Optimized.Compiler.equalValue scope left right)
def asField (value : Symbolic F) : Build F (Polynomial F) := core (Optimized.Compiler.asField value)
def destination (decls : Declarations) (scope : ScopeId) (type : Ty)
    (target : Option (WireValue Witness)) : Build F (WireValue Witness) :=
  core (Optimized.Compiler.destination decls scope type target)

def choice [Field F] (scope : ScopeId) (tests : List (List (Polynomial F))) : Build F (List ScopeId) := do
  let first := (← get).core.roles.size
  let children ← core (Optimized.Compiler.choice scope tests.length)
  emit scope (.choose ((List.range tests.length).map (first + ·)) tests)
  return children

mutual
  def validate [Field F] (scope : ScopeId) : Layout → List (Polynomial F) → Build F Unit
    | .field, [_] | .ptr _, [_] => pure ()
    | .tuple layouts, words => validateList scope layouts words
    | .enum _ constructors, words => do
        let some (tag, payload) := Layout.enumParts constructors.length (.const 0) words
          | throw "invalid enum shape"
        if payload.length != Layout.payloadWidth constructors then throw "invalid enum width"
        let branches ← choice scope ((List.range constructors.length).map fun i => [.sub tag (.const (i : F))])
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

def failure [Field F] (scope : ScopeId) (conditions : List (Polynomial F)) : Build F Unit := do
  let first := (← get).core.roles.size
  core (Optimized.Compiler.failure scope conditions)
  emit scope (.failure ((List.range conditions.length).map (first + ·)) conditions)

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

def compileArmFailures [Field F] [DecidableEq F] (decls : Declarations)
    (scrutinee : Symbolic F) (scope : ScopeId) (previous : List (List (Polynomial F))) :
    Build F Unit :=
  match Optimized.Compiler.enumComplement? decls scrutinee previous with
  | some poly => equation scope poly
  | none => compileFailures scope previous

/-- Execution lowers even unreachable arms. Count their hint sites so that a
later live site's ordinal still binds to the exact execution instruction PC. -/
def hintCount : Expr F → Nat
  | .literal _ | .var _ => 0
  | .tuple xs | .construct _ _ xs | .call _ xs => (xs.map hintCount).sum
  | .project x _ | .load x | .store x | .neg x => hintCount x
  | .hint _ key channel => hintCount key + 1
  | .binary _ a b | .assertEq _ a b | .ptrEq a b | .letValue _ a b => hintCount a + hintCount b
  | .matchValue x arms => hintCount x + (arms.map fun arm => hintCount arm.2).sum
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      cases arm
      simp_all only [Prod.mk.sizeOf_spec]
      omega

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
          emit scope (.store value.type value.words address)
          -- Match the proved compiler: the operand already establishes validity.
          core <| modify fun state => { state with cells := state.cells.push ⟨scope, .var address, value⟩ }
          pure (result.map Polynomial.var)
      | .load operand => do
          let pointer ← lower program function locals scope operand
          let ⟨.ptr type, [address]⟩ := pointer | throw "non-pointer load"
          let result ← destination program.enums scope type target
          let value := result.map Polynomial.var
          emit scope (.load type address result.words)
          -- Finite entry derivations supply validity through store provenance
          -- and ROM address uniqueness; reads require only the cell lookup.
          core <| modify fun state => { state with cells := state.cells.push ⟨scope, address, value⟩ }
          pure value
      | .neg operand => do
          pure (.field (.sub (.const 0) (← asField (← lower program function locals scope operand))))
      | .hint type key channel => do
          let key ← lower program function locals scope key
          let site := (← get).nextHint
          modify fun state => { state with nextHint := site + 1 }
          if !type.pointerFree program.enums then throw "hint result contains pointers"
          let result ← destination program.enums scope type target
          emit scope (.hint site type key.type key.words result.words channel)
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
          let [eqBranch, neqBranch] ← choice scope [[diff], []] | throw "ptr_eq choice"
          equation eqBranch diff
          failure neqBranch [diff]
          let eqScope ← core (Optimized.Compiler.getScope eqBranch)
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
                  emit scope (.inverse inverse right)
                  equation scope (.sub (.mul right (.var inverse)) (.const 1))
                  pure (.field (.mul left (.var inverse)))
      | .call name args => do
          let some callee := program.findSignature? name | throw s!"unknown function {name}"
          let args ← lowerArgs program function locals scope args
          if args.map WireValue.type ≠ callee.params.map Prod.snd then throw "call argument types"
          let result ← destination program.enums scope callee.result target
          emit scope (.call name (args.flatMap WireValue.words) result.words)
          core <| modify fun state => { state with calls := state.calls.push ⟨scope, name, args, result⟩ }
          pure (result.map Polynomial.var)
      | .matchValue scrutinee arms => do
          let _ ← liftM ((Circuit.Compiler.checkPatterns program.enums function arms []).mapError reprStr)
          let type ← liftM ((inferType program function
            (locals.map fun (name, value) => (name, value.type)) expr).mapError reprStr)
          let scrutinee ← lower program function locals scope scrutinee
          let result ← destination program.enums scope type target
          let retained := Optimized.Compiler.retainArms program.enums arms
          let tests ← retained.mapM fun (pat, _) => return (← pattern program.enums pat scrutinee).1
          let branches ← choice scope tests
          lowerArms program function locals scrutinee result branches arms []
          pure (result.map Polynomial.var)
    let value ← step
    if let some result := target then
      emit scope (.assign result.words value.words)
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
        if pat.irrefutable program.enums then
          modify fun state => { state with nextHint := state.nextHint + (rest.map fun (_, body) => hintCount body).sum }
        else lowerArms program function locals scrutinee result scopes rest (previous ++ [conditions])
    | _, _ => throw "branch scope mismatch"
  termination_by sizeOf arms
end

structure Result (F : Type) where
  chip : ScopedChip F
  steps : Array (Step F)
  hints : Nat

def function [Field F] [DecidableEq F] (program : Program F) (config : Config)
    (fn : Function F) (validateInputs : Bool := true) : Except String (Result F) := do
  let build : Build F (List (WireValue Witness) × WireValue Witness) := do
    let inputs ← (fn.params.map Prod.snd).mapM (freshValue program.enums .input)
    let output ← freshValue program.enums .output fn.result
    if validateInputs then
      for value in inputs do validateValue program.enums 0 (value.map Polynomial.var)
    let locals := (fn.params.map Prod.fst).zip (inputs.map (WireValue.map Polynomial.var))
    let _ ← lower program fn.name locals 0 (Optimized.SimplifyExpr.simplify program.enums fn.body) (some output)
    return (inputs, output)
  let ((inputs, output), state) ← build.run { core := { config, scopes := #[⟨.const 1, []⟩] } }
  let c := state.core
  let chip := ScopedChip.mk fn.name inputs output c.roles c.aliases c.scopes c.equations c.calls c.cells c.choices
  let original ← Optimized.Compiler.function program config fn validateInputs
  unless chip == original do throw s!"trace lowering differs from certified lowering in {fn.name}"
  return ⟨chip, state.steps, state.nextHint⟩

/-! ## O(1)-Indexed Fast Companion Lowering (cross-checked against certified `functionFast`) -/

def freshValueCtx (ctx : Optimized.Compiler.Ctx F) (role : Role) (type : Ty) :
    Build F (WireValue Witness) := core (Optimized.Compiler.freshValueCtx ctx role type)
def splitValuesCtx (ctx : Optimized.Compiler.Ctx F) (types : List Ty) (words : List α) :
    Build F (List (WireValue α)) := core (Optimized.Compiler.splitValuesCtx ctx types words)
def patternCtx [Field F] (ctx : Optimized.Compiler.Ctx F) (pat : Pattern F) (value : Symbolic F) :
    Build F (List (Polynomial F) × Locals F) := core (Optimized.Compiler.patternCtx ctx pat value)
def destinationCtx (ctx : Optimized.Compiler.Ctx F) (scope : ScopeId) (type : Ty)
    (target : Option (WireValue Witness)) : Build F (WireValue Witness) :=
  core (Optimized.Compiler.destinationCtx ctx scope type target)

def choiceFast [Field F] (scope : ScopeId) (tests : List (List (Polynomial F))) : Build F (List ScopeId) := fun s =>
  match s with
  | ⟨c, steps, nextHint⟩ =>
      let first := c.roles.size
      match Optimized.Compiler.choiceFast scope tests.length c with
      | .error e => .error e
      | .ok (children, next) =>
          .ok (children, ⟨next, steps.push ⟨scope, .choose ((List.range tests.length).map (first + ·)) tests⟩, nextHint⟩)

def failureFast [Field F] (scope : ScopeId) (conditions : List (Polynomial F)) : Build F Unit := fun s =>
  match s with
  | ⟨c, steps, nextHint⟩ =>
      let first := c.roles.size
      match Optimized.Compiler.failure scope conditions c with
      | .error e => .error e
      | .ok ((), next) =>
          .ok ((), ⟨next, steps.push ⟨scope, .failure ((List.range conditions.length).map (first + ·)) conditions⟩, nextHint⟩)

def compileFailuresFast [Field F] (scope : ScopeId) :
    List (List (Polynomial F)) → Build F Unit
  | [] => pure ()
  | [d₁] :: [d₂] :: rest =>
      if d₁.degree ≤ 1 && d₂.degree ≤ 1 then do
        failureFast scope [.mul d₁ d₂]
        compileFailuresFast scope rest
      else do
        failureFast scope [d₁]
        compileFailuresFast scope ([d₂] :: rest)
  | earlier :: rest => do
      failureFast scope earlier
      compileFailuresFast scope rest
termination_by l => l.length

def compileArmFailuresFast [Field F] [DecidableEq F] (enumMap : Std.HashMap String EnumDecl)
    (scrutinee : Symbolic F) (scope : ScopeId) (previous : List (List (Polynomial F))) :
    Build F Unit :=
  match Optimized.Compiler.enumComplementFast? enumMap scrutinee previous with
  | some poly => equation scope poly
  | none => compileFailuresFast scope previous

mutual
  def lowerFast [Field F] [DecidableEq F] (ctx : Optimized.Compiler.Ctx F) (function : String)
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
          emit scope (.store value.type value.words address)
          core <| modify fun state => { state with cells := state.cells.push ⟨scope, .var address, value⟩ }
          pure (result.map Polynomial.var)
      | .load operand => do
          let pointer ← lowerFast ctx function locals scope operand
          let ⟨.ptr type, [address]⟩ := pointer | throw "non-pointer load"
          let result ← destinationCtx ctx scope type target
          let value := result.map Polynomial.var
          emit scope (.load type address result.words)
          core <| modify fun state => { state with cells := state.cells.push ⟨scope, address, value⟩ }
          pure value
      | .neg operand => do
          pure (.field (.sub (.const 0) (← asField (← lowerFast ctx function locals scope operand))))
      | .hint type key channel => do
          let key ← lowerFast ctx function locals scope key
          let site ← modifyGet fun state => (state.nextHint, { state with nextHint := state.nextHint + 1 })
          if !ctx.typePointerFree type then throw "hint result contains pointers"
          let result ← destinationCtx ctx scope type target
          emit scope (.hint site type key.type key.words result.words channel)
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
          let [eqBranch, neqBranch] ← choiceFast scope [[diff], []] | throw "ptr_eq choice"
          equation eqBranch diff
          failureFast neqBranch [diff]
          let eqScope ← core (Optimized.Compiler.getScope eqBranch)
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
                  emit scope (.inverse inverse right)
                  equation scope (.sub (.mul right (.var inverse)) (.const 1))
                  pure (.field (.mul left (.var inverse)))
      | .call name args => do
          let some callee := ctx.sigMap[name]? | throw s!"unknown function {name}"
          let args ← lowerArgsFast ctx function locals scope args
          if args.map WireValue.type ≠ callee.params.map Prod.snd then throw "call argument types"
          let result ← destinationCtx ctx scope callee.result target
          emit scope (.call name (args.flatMap WireValue.words) result.words)
          core <| modify fun state => { state with calls := state.calls.push ⟨scope, name, args, result⟩ }
          pure (result.map Polynomial.var)
      | .matchValue scrutinee arms => do
          let _ ← liftM ((Circuit.Compiler.checkPatterns ctx.program.enums function arms []).mapError reprStr)
          let type ← match target with
            | some dest => pure dest.type
            | none =>
                match Optimized.Compiler.inferTypeSpine ctx
                    (locals.map fun (name, value) => (name, value.type)) expr with
                | some t => pure t
                | none => liftM ((inferType ctx.program function
                    (locals.map fun (name, value) => (name, value.type)) expr).mapError reprStr)
          let scrutinee ← lowerFast ctx function locals scope scrutinee
          let result ← destinationCtx ctx scope type target
          let retained := Optimized.Compiler.retainArmsFast ctx.enumMap arms
          let tests ← retained.mapM fun (pat, _) => return (← patternCtx ctx pat scrutinee).1
          let branches ← choiceFast scope tests
          lowerArmsFast ctx function locals scrutinee result branches arms []
          pure (result.map Polynomial.var)
    let value ← step
    if let some result := target then
      emit scope (.assign result.words value.words)
      equalValue scope (result.map Polynomial.var) value
      return result.map Polynomial.var
    return value
  termination_by sizeOf expr

  def lowerArgsFast [Field F] [DecidableEq F] (ctx : Optimized.Compiler.Ctx F) (function : String)
      (locals : Locals F) (scope : ScopeId) (args : List (Expr F)) : Build F (List (Symbolic F)) := do
    match args with
    | [] => return []
    | arg :: rest => return (← lowerFast ctx function locals scope arg) ::
        (← lowerArgsFast ctx function locals scope rest)
  termination_by sizeOf args

  def lowerArmsFast [Field F] [DecidableEq F] (ctx : Optimized.Compiler.Ctx F) (function : String)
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
        if Optimized.Compiler.irrefutableFast ctx.enumMap pat then
          modify fun state => { state with nextHint := state.nextHint + (rest.map fun (_, body) => hintCount body).sum }
        else lowerArmsFast ctx function locals scrutinee result scopes rest (previous ++ [conditions])
    | _, _ => throw "branch scope mismatch"
  termination_by sizeOf arms
end

/-- O(S) linear-time companion lowering reusing a precomputed `Optimized.Compiler.Ctx F`
and cross-checked against `Optimized.Compiler.functionFast` (proved equal to certified
`Optimized.Compiler.function` under `typecheck program = .ok ()`). -/
def functionFast [Field F] [DecidableEq F] (ctx : Optimized.Compiler.Ctx F) (config : Config)
    (fn : Function F) (validateInputs : Bool := true) : Except String (Result F) := do
  let build : Build F (List (WireValue Witness) × WireValue Witness) := do
    let inputs ← (fn.params.map Prod.snd).mapM (freshValueCtx ctx .input)
    let output ← freshValueCtx ctx .output fn.result
    if validateInputs then
      for value in inputs do validateValue ctx.program.enums 0 (value.map Polynomial.var)
    let locals := (fn.params.map Prod.fst).zip (inputs.map (WireValue.map Polynomial.var))
    let _ ← lowerFast ctx fn.name locals 0 (Optimized.SimplifyExpr.simplifyFast ctx.enumMap fn.body) (some output)
    return (inputs, output)
  let ((inputs, output), state) ← build.run { core := { config, scopes := #[⟨.const 1, []⟩] } }
  let c := state.core
  let chip := ScopedChip.mk fn.name inputs output c.roles c.aliases c.scopes c.equations c.calls c.cells c.choices
  let original ← Optimized.Compiler.functionFast ctx config fn validateInputs
  if chip = original then
    return ⟨chip, state.steps, state.nextHint⟩
  else
    throw s!"trace lowering differs from certified lowering in {fn.name}"

/-- Any chip returned by `Trace.Compiler.functionFast` equals the certified
`Optimized.Compiler.function` output (by the runtime equality check plus
`Optimized.Compiler.functionFast_eq`). -/
theorem functionFast_chip_eq [Field F] [DecidableEq F] {program : Program F}
    (htc : typecheck program = .ok ()) {config : Config} {fn : Function F}
    (hmem : fn ∈ program.functions) {validateInputs : Bool} {res : Result F}
    (h : functionFast (Optimized.Compiler.Ctx.ofProgram program) config fn validateInputs = .ok res) :
    Optimized.Compiler.function program config fn validateInputs = .ok res.chip := by
  unfold functionFast at h
  dsimp only at h
  obtain ⟨⟨⟨inputs, output⟩, state⟩, _, rest₁⟩ := except_bind_ok.mp h
  obtain ⟨original, horig, rest₂⟩ := except_bind_ok.mp rest₁
  split at rest₂
  · rename_i heq
    obtain rfl := except_pure_ok.mp rest₂
    dsimp only
    rw [heq, ← Optimized.Compiler.functionFast_eq htc config hmem validateInputs]
    exact horig
  · cases rest₂

end Compiler
end Aiur.Trace
