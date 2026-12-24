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

/-- Shows the declaration's name and the assertions (`Lean.ConstantInfo` has no `Repr` in Lean
core; the root package derives one in `Ix.Common`, which this package cannot import). -/
instance : Repr DefAssertsEntry where
  reprPrec e _ := "{ source := " ++ toString e.source.name ++ ", asserts := " ++ toString (repr e.asserts) ++ " }"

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
        "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack], @[in_place], @[unboxed]) are not allowed on partial or unsafe definitions")
  | .opaqueInfo _ =>
    throw (.invalid source.name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack], @[in_place], @[unboxed]) are not allowed on partial, unsafe, or opaque definitions")
  | .thmInfo _ =>
    throw (.invalid source.name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack], @[in_place], @[unboxed]) are not allowed on theorems")
  | _ =>
    throw (.invalid source.name
      "definition assertions (@[no_rc], @[no_alloc], @[bounded_stack], @[in_place], @[unboxed]) are only allowed on safe definitions")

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
  if a.inPlace && b.inPlace then
    throw (.conflicting name "duplicate @[in_place] assertion")
  if a.unboxed && b.unboxed then
    throw (.conflicting name "duplicate @[unboxed] assertion")
  return { alloc, boundedStack := a.boundedStack || b.boundedStack,
           inPlace := a.inPlace || b.inPlace, unboxed := a.unboxed || b.unboxed }

/-- Combine every registration on `actual` and check the target. Whether each registration's
source is still `actual` (staleness) is the export's check (`Ix.Compile.compileInputFromEnv`, in the
root package, which compares whole declarations); within one environment, as when an attribute is
applied, every registration's source is the declaration itself. -/
def combineDefAssertsEntries (actual : Lean.ConstantInfo) (entries : Array DefAssertsEntry) :
    Except DefAssertsRefusal Ixon.DefAsserts := do
  let mut acc : Ixon.DefAsserts := {}
  for entry in entries do
    acc ← combineDefAsserts actual.name acc entry.asserts
  checkDefAssertsTarget actual acc
  return acc

/-- Register a checked `DefAsserts` attribute entry (`@[no_rc]`, `@[no_alloc]`,
`@[bounded_stack]`). Independent allocation and stack assertions combine;
duplicate or conflicting assertions and invalid targets (`theorem`, `partial`,
`unsafe`, non-definitions) fail immediately.

The target is judged by its own declaration only (`checkDefAssertsTarget`): a `partial def` is an
opaque constant and an `unsafe def` has safety `unsafe`, both refused there. A companion
`<name>._unsafe_rec` is not a reason to refuse: Lean's compiler adds one for every recursive
definition (structural or by well-founded recursion), which is safe; refusing on it refused every
recursive definition whose assertion is attached after the definition (`attribute [no_alloc] f`). -/
def addDefAssertsEntry (env : Lean.Environment) (entry : DefAssertsEntry) :
    Except DefAssertsRefusal Lean.Environment := do
  let name := entry.source.name
  let lookupEnv := env.setExporting false
  let some actual := lookupEnv.find? name | throw (.missing name)
  checkDefAssertsTarget actual entry.asserts
  let previous := (sourceDefAssertsExtension.getState env)[name]?.getD #[]
  let _ ← combineDefAssertsEntries actual (previous.push entry)
  return sourceDefAssertsExtension.addEntry env entry

end Ix.Compile

end
