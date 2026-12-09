module

public import Ix.Compile.SourceContract.Resolve
public import Lean.EnvExtension

/-!
# Persistent source-contract registration

The extension is an elaboration convenience. Export produces the explicit pure
CompileInput consumed by validation; the extension itself is never a compiler
input. Keep imported registration patches instead of overwriting by declaration,
so conflicting contracts from different modules are diagnosed during export.
-/

public section

namespace Ix.Compile

abbrev ContractRegistry := Std.HashMap Lean.Name (Array SourceContract)

private def addContract (state : ContractRegistry) (entry : SourceContract) : ContractRegistry :=
  state.insert entry.source.name ((state[entry.source.name]?.getD #[]).push entry)

initialize sourceContractExtension :
    Lean.SimplePersistentEnvExtension SourceContract ContractRegistry ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := addContract
    addImportedFn := Lean.mkStateFromImportedEntries addContract {} }

/-! `DefAssertsEntry`, `DefAssertsRegistry` and `sourceDefAssertsExtension` (the registry of
`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`) are declared in `IxCK.Source.Asserts`, with these
names, so that IxCC's libraries can carry the assertions too. -/

abbrev MeasureRegistry := Std.HashMap Lean.Name (Array MeasureHint)

private def addMeasure (state : MeasureRegistry) (entry : MeasureHint) : MeasureRegistry :=
  state.insert entry.source.name ((state[entry.source.name]?.getD #[]).push entry)

initialize sourceMeasureExtension :
    Lean.SimplePersistentEnvExtension MeasureHint MeasureRegistry ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := addMeasure
    addImportedFn := Lean.mkStateFromImportedEntries addMeasure {} }

/-- Combine two `DefAsserts` records on one declaration, rejecting duplicate or
conflicting allocation / stack assertions. -/
def mergeDefAsserts (name : Lean.Name) (a b : Ixon.DefAsserts) :
    Except SourceContractError Ixon.DefAsserts :=
  (combineDefAsserts name a b).mapError SourceContractError.ofDefAssertsRefusal

private def mergeDefAssertsEntries (actual : Lean.ConstantInfo) (entries : Array DefAssertsEntry) :
    Except SourceContractError Ixon.DefAsserts := do
  for entry in entries do
    if entry.source != actual then throw (.staleSource entry.source.name)
  (combineDefAssertsEntries actual entries).mapError SourceContractError.ofDefAssertsRefusal

private def mergeContracts (actual : Lean.ConstantInfo) (patches : Array SourceContract) :
    Except SourceContractError SourceContract := do
  let mut binders := #[]
  let mut fieldModes := #[]
  let mut defAsserts : Ixon.DefAsserts := {}
  for patch in patches do
    if patch.source != actual then throw (.staleSource patch.source.name)
    binders := binders ++ patch.binders
    fieldModes := fieldModes ++ patch.fieldModes
    defAsserts ← mergeDefAsserts actual.name defAsserts patch.defAsserts
  return { source := actual, binders, fieldModes, defAsserts }

/-- Register a checked patch. Disjoint patches accumulate; duplicate or
conflicting occurrences fail even when their requested modes are identical. -/
def registerSourceContract (env : Lean.Environment) (contract : SourceContract) :
    Except SourceContractError Lean.Environment := do
  let name := contract.source.name
  let some actual := (env.setExporting false).find? name | throw (.missingDeclaration name)
  let previous := (sourceContractExtension.getState env)[name]?.getD #[]
  let merged ← mergeContracts actual (previous.push contract)
  let _ ← merged.resolve actual
  return sourceContractExtension.addEntry env contract

/-- Register a checked `DefAsserts` attribute entry (`@[no_rc]`, `@[no_alloc]`,
`@[bounded_stack]`). Independent allocation and stack assertions combine;
duplicate or conflicting assertions and invalid targets (`theorem`, `partial`,
`unsafe`, non-definitions) fail immediately. -/
def registerDefAsserts (env : Lean.Environment) (entry : DefAssertsEntry) :
    Except SourceContractError Lean.Environment := do
  let name := entry.source.name
  let some actual := (env.setExporting false).find? name | throw (.missingDeclaration name)
  if entry.source != actual then throw (.staleSource name)
  for previous in (sourceDefAssertsExtension.getState env)[name]?.getD #[] do
    if previous.source != actual then throw (.staleSource previous.source.name)
  (addDefAssertsEntry env entry).mapError SourceContractError.ofDefAssertsRefusal

def registerMeasureHint (env : Lean.Environment) (hint : MeasureHint) :
    Except SourceContractError Lean.Environment := do
  let name := hint.source.name
  let some actual := env.find? name | throw (.missingDeclaration name)
  let previous := (sourceMeasureExtension.getState env)[name]?.getD #[]
  if !previous.isEmpty then throw (.duplicateMeasure name)
  let _ ← hint.resolve actual
  return sourceMeasureExtension.addEntry env hint

/-- Whether an unregistered constant's source annotations are copies of a registered
declaration's: Lean generates the companions of a definition `f` (`f._sunfold`, `f._unsafe_rec`,
`f.eq_def`, …) under `f`'s name from `f`'s elaborated type and body, markers included, and no
elaborator registers them; type inference inside them also copies the binder domains of the
declarations they call. Such a constant's owner is a registered proper prefix of its name, and each
of its markers is one a registered declaration carries. The annotations are those declarations'
claims, not the companion's. -/
def copiedFromOwner (registry : ContractRegistry) (actual : Lean.ConstantInfo) :
    Except SourceContractError Bool := do
  let mut owner := actual.name.getPrefix
  for _ in [0:actual.name.getNumParts] do
    if owner.isAnonymous then break
    if registry.contains owner then
      let mut registered : Array BinderAnnotation := #[]
      for (_, patches) in registry do
        if let some patch := patches[0]? then
          registered := registered ++ (← sourceAnnotationsOf patch.source)
      return annotationsCopiedFrom registered actual
    owner := owner.getPrefix
  return false

/-- Export the selected declarations' loaded registrations, including imports.
Unselected declarations' annotations are outside this input. Dangling, stale,
or conflicting records in the selected input are rejected by the pure checker. -/
def compileInputFromEnv (env : Lean.Environment)
    (constants : List (Lean.Name × Lean.ConstantInfo)) : Except SourceContractError CompileInput := do
  let registry := sourceContractExtension.getState env
  let assertsReg := sourceDefAssertsExtension.getState env
  let hints := sourceMeasureExtension.getState env
  let mut contracts := #[]
  let mut measureHints := #[]
  for (name, actual) in constants do
    let baseContract? : Option SourceContract ←
      if let some patches := registry[name]? then
        some <$> mergeContracts actual patches
      else if sourceHasAnnotations actual then
        if !assertsReg.contains name && (← copiedFromOwner registry actual) then
          pure (some { source := actual, copied := true })
        else
          some <$> SourceContract.fromAnnotations actual
      else
        pure none
    let extraAsserts? : Option Ixon.DefAsserts ←
      if let some entries := assertsReg[name]? then
        some <$> mergeDefAssertsEntries actual entries
      else
        pure none
    match baseContract?, extraAsserts? with
    | some c, none => contracts := contracts.push c
    | some c, some a =>
      let merged ← mergeDefAsserts name c.defAsserts a
      contracts := contracts.push { c with defAsserts := merged }
    | none, some a =>
      contracts := contracts.push { source := actual, defAsserts := a }
    | none, none => pure ()
    measureHints := measureHints ++ (hints[name]?.getD #[])
  let input := { constants, contracts, measureHints : CompileInput }
  let _ ← input.resolve
  return input

end Ix.Compile

end
