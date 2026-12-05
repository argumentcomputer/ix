module

public import Lean
public import IxCK.Ixon.Types.Modes

/-!
# Definition assertions at the source: the registry and its checks

The source side of Ixon v5's `Definition.asserts` (`Ixon.DefAsserts`): the persistent registry
that the attributes `@[no_rc]`, `@[no_alloc]` and `@[bounded_stack]` (`IxCK.Source.AssertsAttr`)
write and that the root package's export reads (`Ix.Compile.compileInputFromEnv`), and the checks
both apply: the target must be a safe definition, and two assertions on one definition must
combine (independent allocation and stack assertions combine; duplicates and `@[no_rc]` with
`@[no_alloc]` are refused).

These live in `IxCK` because both the root package's frontend
(`Ix/Compile/SourceContract/*`) and IxCC's libraries (IxMP's kernels carry the assertions) must
reach them, and `IxCK` is the one package both depend on; it already holds the wire vocabulary
(`IxCK/Ixon/Types/Modes.lean`). This library is outside the certified closure: no kernel, Ixon,
resource or host module imports it. The names are the ones the root package declared before the
move (`Ix.Compile.DefAssertsEntry`, `Ix.Compile.sourceDefAssertsExtension`); the root package's
`mergeDefAsserts`, `validateDefAsserts` and `registerDefAsserts` are now these checks with the
refusal mapped onto its `SourceContractError`.
-/

public section

namespace Ix.Compile

/-- One registration of definition assertions: the declaration as it was when the attribute was
applied, and what it asserts. -/
structure DefAssertsEntry where
  source : Lean.ConstantInfo
  asserts : Ixon.DefAsserts
  deriving Repr, Inhabited

abbrev DefAssertsRegistry := Std.HashMap Lean.Name (Array DefAssertsEntry)

private def addDefAsserts (state : DefAssertsRegistry) (entry : DefAssertsEntry) :
    DefAssertsRegistry :=
  state.insert entry.source.name ((state[entry.source.name]?.getD #[]).push entry)

initialize sourceDefAssertsExtension :
    Lean.SimplePersistentEnvExtension DefAssertsEntry DefAssertsRegistry ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := addDefAsserts
    addImportedFn := Lean.mkStateFromImportedEntries addDefAsserts {} }

/-- Why definition assertions are refused. The root package maps it onto its
`SourceContractError` (`missingDeclaration`, `staleSource`, `invalidDefAsserts`,
`conflictingDefAsserts`). -/
inductive DefAssertsRefusal where
  | missing (name : Lean.Name)
  | stale (name : Lean.Name)
  | invalid (name : Lean.Name) (reason : String)
  | conflicting (name : Lean.Name) (reason : String)
  deriving BEq, Repr, Inhabited

/-- The refusal's message, as the attributes report it. -/
def DefAssertsRefusal.message : DefAssertsRefusal → String
  | .missing name => s!"unknown declaration {name}"
  | .stale name => s!"stale source for {name}"
  | .invalid _ reason => reason
  | .conflicting _ reason => reason

/-- The target of definition assertions must be a safe definition (not a theorem, an opaque, a
`partial` or `unsafe` definition, or any other declaration). -/
def checkDefAssertsTarget (source : Lean.ConstantInfo) (asserts : Ixon.DefAsserts) :
    Except DefAssertsRefusal Unit := do
  if asserts == {} then return ()
  match source with
  | .defnInfo info =>
    unless info.safety == .safe do
      throw (.invalid source.name
        "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack]) are not allowed on partial or unsafe definitions")
  | .opaqueInfo _ =>
    throw (.invalid source.name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack]) are not allowed on partial, unsafe, or opaque definitions")
  | .thmInfo _ =>
    throw (.invalid source.name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack]) are not allowed on theorems")
  | _ =>
    throw (.invalid source.name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack]) are only allowed on safe definitions")

/-- Combine two `DefAsserts` records on one declaration, rejecting duplicate or
conflicting allocation / stack assertions. -/
def combineDefAsserts (name : Lean.Name) (a b : Ixon.DefAsserts) :
    Except DefAssertsRefusal Ixon.DefAsserts := do
  let alloc ←
    if a.alloc == .unrestricted then pure b.alloc
    else if b.alloc == .unrestricted then pure a.alloc
    else if a.alloc == b.alloc then
      throw (.conflicting name s!"duplicate allocation assertion ({repr a.alloc})")
    else
      throw (.conflicting name
        "conflicting allocation assertions: @[no_alloc] and @[no_rc] cannot both be specified")
  if a.boundedStack && b.boundedStack then
    throw (.conflicting name "duplicate @[bounded_stack] assertion")
  return { alloc, boundedStack := a.boundedStack || b.boundedStack }

/-- Combine every registration on `actual` and check the target. -/
def combineDefAssertsEntries (actual : Lean.ConstantInfo) (entries : Array DefAssertsEntry) :
    Except DefAssertsRefusal Ixon.DefAsserts := do
  let mut acc : Ixon.DefAsserts := {}
  for entry in entries do
    if entry.source != actual then throw (.stale entry.source.name)
    acc ← combineDefAsserts actual.name acc entry.asserts
  checkDefAssertsTarget actual acc
  return acc

/-- Register a checked `DefAsserts` attribute entry (`@[no_rc]`, `@[no_alloc]`,
`@[bounded_stack]`). Independent allocation and stack assertions combine;
duplicate or conflicting assertions and invalid targets (`theorem`, `partial`,
`unsafe`, non-definitions) fail immediately. -/
def addDefAssertsEntry (env : Lean.Environment) (entry : DefAssertsEntry) :
    Except DefAssertsRefusal Lean.Environment := do
  let name := entry.source.name
  let lookupEnv := env.setExporting false
  let some actual := lookupEnv.find? name | throw (.missing name)
  if entry.source != actual then throw (.stale name)
  if (lookupEnv.find? (name ++ `_unsafe_rec)).isSome then
    throw (.invalid name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack]) are not allowed on partial or unsafe definitions")
  checkDefAssertsTarget actual entry.asserts
  let previous := (sourceDefAssertsExtension.getState env)[name]?.getD #[]
  let _ ← combineDefAssertsEntries actual (previous.push entry)
  return sourceDefAssertsExtension.addEntry env entry

end Ix.Compile

end
