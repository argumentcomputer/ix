module

public import Ix.Compile.SourceContract.Registry
public import Ix.SemanticContract
public import Ix.Compile.SourceContract.SemanticPresence

/-! Resolve occurrence contracts against the original source, then decorate
the corresponding binders, constructor fields, and definition assertions before
hashing, canonicalization, or sharing. -/

@[expose] public section

namespace Ix.Compile

def ResolvedBinderContract.semantic (binder : ResolvedBinderContract) :
    Ix.SemanticContract.Contract :=
  match binder.kind with
  | .lam => .lam binder.mode
  | .all => .all { input := binder.mode, result := binder.result.getD .shared }
  | .letE => .letE (if binder.isBorrow then .borrow else .value binder.mode)

def decorateExpr (contract : ResolvedSourceContract) (root : SourceRoot)
    (path : List SourceStep) (expr : Lean.Expr) (attachSemantic : Bool := true)
    (fieldSites : Array (BinderSite × Ixon.FieldMode) := #[]) :
    Except String Lean.Expr := do
  let result ← do
    match expr with
    | .bvar _ | .sort _ | .const _ _ | .lit _ => pure expr
    | .fvar _ | .mvar _ => throw "source transport: open elaboration variable"
    | .app fn arg =>
      pure <| .app (← decorateExpr contract root (path ++ [.appFn]) fn attachSemantic fieldSites)
        (← decorateExpr contract root (path ++ [.appArg]) arg attachSemantic fieldSites)
    | .lam name type body info =>
      pure <| .lam name (← decorateExpr contract root (path ++ [.binderType]) type attachSemantic fieldSites)
        (← decorateExpr contract root (path ++ [.binderBody]) body attachSemantic fieldSites) info
    | .forallE name type body info =>
      pure <| .forallE name (← decorateExpr contract root (path ++ [.binderType]) type attachSemantic fieldSites)
        (← decorateExpr contract root (path ++ [.binderBody]) body attachSemantic fieldSites) info
    | .letE name type value body nonDep =>
      pure <| .letE name (← decorateExpr contract root (path ++ [.letType]) type attachSemantic fieldSites)
        (← decorateExpr contract root (path ++ [.letValue]) value attachSemantic fieldSites)
        (← decorateExpr contract root (path ++ [.letBody]) body attachSemantic fieldSites) nonDep
    | .proj name field value =>
      pure <| .proj name field (← decorateExpr contract root (path ++ [.projection]) value attachSemantic fieldSites)
    | .mdata data inner =>
      unless (Ix.SemanticContract.leanFields data).isEmpty do
        throw "source transport: reserved semantic metadata in unprocessed source"
      let data : Lean.MData := ⟨data.entries.filter fun (key, _) => !sourceAnnotationKey.isPrefixOf key⟩
      let inner ← decorateExpr contract root (path ++ [.metadata]) inner attachSemantic fieldSites
      pure <| if data.entries.isEmpty then inner else .mdata data inner
  let site : BinderSite := ⟨root, path⟩
  let result := match contract.binders.find? (·.site == site) with
    | none => result
    | some binder =>
      let semantic := binder.semantic
      if !attachSemantic || semantic.isOrdinary then result else semantic.attach result
  let result := match fieldSites.find? (·.1 == site) with
    | none => result
    | some (_, fm) =>
      let semantic := Ix.SemanticContract.Contract.field fm
      if !attachSemantic || semantic.isOrdinary then result else semantic.attach result
  return result
termination_by sizeOf expr

def ResolvedSourceContract.decorate (contract : ResolvedSourceContract) :
    Except String Lean.ConstantInfo := do
  let source := contract.source
  let attach := !(source matches .thmInfo _) && !contract.copied
  let fieldSites : Array (BinderSite × Ixon.FieldMode) ← match source with
    | .ctorInfo info =>
      if contract.fieldModes.isEmpty then pure #[]
      else do
        let tele := sourceTelescope source .type
        let mut out := #[]
        for fm in contract.fieldModes do
          if fm.mode != .inherited then
            let some (site, _) := tele[info.numParams + fm.fieldIndex]?
              | throw s!"source transport: field index {fm.fieldIndex} out of range for constructor {source.name}"
            out := out.push (site, fm.mode)
        pure out
    | _ => pure #[]
  let type ← decorateExpr contract .type [] source.type attach fieldSites
  let type := if attach && contract.defAsserts != {} then
      (Ix.SemanticContract.Contract.defAsserts contract.defAsserts).attach type
    else type
  match source with
  | .defnInfo info =>
    return .defnInfo { info with type, value := ← decorateExpr contract .body [] info.value attach }
  | .thmInfo info =>
    if contract.defAsserts != {} then
      throw s!"source transport: theorem cannot carry definition assertions: {source.name}"
    -- Theorems always compile with default modes; validate and strip markers only.
    return .thmInfo { info with type, value := ← decorateExpr contract .body [] info.value false }
  | .opaqueInfo info =>
    return .opaqueInfo { info with type, value := ← decorateExpr contract .body [] info.value attach }
  | .axiomInfo info =>
    if contract.defAsserts != {} then
      throw s!"source transport: axiom cannot carry definition assertions: {source.name}"
    return .axiomInfo { info with type }
  | .ctorInfo info =>
    if contract.defAsserts != {} then
      throw s!"source transport: constructor cannot carry definition assertions: {source.name}"
    return .ctorInfo { info with type }
  | _ => throw s!"source transport: annotated inductive/recursor transformations are unsupported: {source.name}"

def exprHasSemanticContracts (expr : Lean.Expr) : Bool :=
  SemanticPresence.run expr

def sourceHasSemanticContracts (source : Lean.ConstantInfo) : Bool :=
  exprHasSemanticContracts source.type ||
    ((sourceBody? source).map exprHasSemanticContracts).getD false ||
    match source with
    | .recInfo info => info.rules.any (exprHasSemanticContracts ·.rhs)
    | _ => false

def ResolvedCompileInput.decorate (input : ResolvedCompileInput) :
    Except String (List (Lean.Name × Lean.ConstantInfo)) := do
  input.constants.mapM fun (name, source) => do
    if sourceHasSemanticContracts source then
      throw s!"source transport: reserved semantic metadata in unprocessed source: {name}"
    match input.contracts.find? (·.source.name == name) with
    | none => return (name, source)
    | some contract => return (name, ← contract.decorate)

/-- Construct an explicit input from binder metadata when no external
registration table is available (for example, an isolated constant list). -/
def CompileInput.fromAnnotations (constants : List (Lean.Name × Lean.ConstantInfo)) :
    Except SourceContractError CompileInput := do
  let mut contracts := #[]
  for (_, source) in constants do
    if sourceHasAnnotations source then
      contracts := contracts.push (← SourceContract.fromAnnotations source)
  return { constants, contracts }

/-- Resolve and decorate once, before either compiler sees the source. -/
def CompileInput.prepare (input : CompileInput) :
    Except String (List (Lean.Name × Lean.ConstantInfo)) := do
  let resolved ← input.resolve.mapError toString
  resolved.decorate

/-- Detect either reserved contract namespace, including malformed markers.
This checks presence only; resolution and validation still run for marked input. -/
def hasContractMetadata (source : Lean.ConstantInfo) : Bool :=
  let hasContracts (expr : Lean.Expr) := (expr.find? fun
    | .mdata data _ => data.entries.any fun (key, _) =>
        sourceAnnotationKey.isPrefixOf key || Ix.SemanticContract.key.isPrefixOf key
    | _ => false).isSome
  hasContracts source.type || ((sourceBody? source).map hasContracts).getD false ||
    match source with
    | .recInfo info => info.rules.any (hasContracts ·.rhs)
    | _ => false

/-- Scan small inputs directly and large inputs in independent batches. -/
def hasAnyContractMetadata
    (constants : List (Lean.Name × Lean.ConstantInfo)) : Bool := Id.run do
  if constants.length ≤ 1024 then
    return constants.any (hasContractMetadata ·.2)
  -- Presence is independent for each immutable declaration. Use bounded
  -- batches on Lean's worker pool so a whole imported environment does not
  -- require a serial expression scan before the parallel Rust compiler.
  let mut tasks : Array (Task Bool) := #[]
  let mut batch : Array Lean.ConstantInfo := Array.emptyWithCapacity 1024
  for (_, source) in constants do
    batch := batch.push source
    if batch.size == 1024 then
      tasks := tasks.push <| Task.spawn fun _ => batch.any hasContractMetadata
      batch := Array.emptyWithCapacity 1024
  if !batch.isEmpty then
    tasks := tasks.push <| Task.spawn fun _ => batch.any hasContractMetadata
  return tasks.any (·.get)

/-- Ordinary declarations need no occurrence resolution or decoration. Check
both reserved namespaces in one shared-expression walk, retaining the input
name/uniqueness checks even when there are no contracts to resolve. Any selected
registration or metadata marker uses the full validation path below. -/
def checkOrdinaryConstants (constants : List (Lean.Name × Lean.ConstantInfo))
    (registered : Lean.Name → Bool) : Except String Bool := do
  let mut selected : Std.HashSet Lean.Name := {}
  for (name, source) in constants do
    if name != source.name then
      throw (toString <| SourceContractError.declarationNameMismatch name source.name)
    if selected.contains name then
      throw (toString <| SourceContractError.duplicateDeclaration name)
    selected := selected.insert name
    if registered name then return false
  return !hasAnyContractMetadata constants

def prepareSourceConstants (constants : List (Lean.Name × Lean.ConstantInfo)) :
    Except String (List (Lean.Name × Lean.ConstantInfo)) := do
  if ← checkOrdinaryConstants constants (fun _ => false) then return constants
  let input ← (CompileInput.fromAnnotations constants).mapError toString
  input.prepare

def prepareRegisteredConstants (env : Lean.Environment)
    (constants : List (Lean.Name × Lean.ConstantInfo)) :
    Except String (List (Lean.Name × Lean.ConstantInfo)) := do
  let registry := sourceContractExtension.getState env
  let assertsReg := sourceDefAssertsExtension.getState env
  let hints := sourceMeasureExtension.getState env
  if ← checkOrdinaryConstants constants
      (fun name => registry.contains name || assertsReg.contains name || hints.contains name) then
    return constants
  let input ← (compileInputFromEnv env constants).mapError toString
  input.prepare

end Ix.Compile

end
