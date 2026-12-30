module
import Std.Sync
public import Ix.Common
public import Ix.Address
public import Ix.Environment
public import Ix.Ixon
public import Ix.CanonM
public import Ix.Ground
public import Ix.CompileM
public import Ix.Compile.WorkerContext
import all Ix.CompileM
import all Ix.Compile.WorkerContext
import all Ix.Compile.Publication
import all Ix.Common
import all IxCK.Address.Core
import all Ix.Environment
import all Std.Data.DHashMap.Internal.Raw
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.HashMap.Basic
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
public import Ix.IndFlags
public import Ix.Compile.Publication
public import Ix.Compile.SourceContract.Transport

/-!
  Ix.CompileDriver: the compile-env driver.

  The scheduler and the per-block dispatch, on top of the pure block
  compiler (`Ix.CompileM`). Lean's declarations compile as given: each
  block of the condensation is compiled once, in Lean's order, and Lean's own
  auxiliaries (`rec`, `casesOn`, `below`, …) are blocks of their own.

  One schedule, a pure fold over waves of ready blocks applied in block-key
  order (`compileEnvFold`). Output maps are keyed by name/address. Name
  claims (`nameToAddr`) are insert-once: a second claim at a different
  address is an error (`checkBlockClaims`, single ownership). `Named`
  entries are last-wins overrides within one block's registrations, and
  constants and blobs are content-keyed. So scheduling order does not
  affect the result.
-/

public section

namespace Ix.CompileM

/-- The canonical key of a set of names: its earliest member in seed order
    (`aliasPrecedes`), `dflt` for the empty set. The drivers name a block by
    this key, never by the condensation's representative (the Tarjan root,
    which depends on the graph's iteration order and so differs between a
    closure compile, the whole compile and the Rust condensation) nor by the
    first element of a `Set` in iteration order. -/
def canonicalKey (dflt : Name) (names : Array Name) : Name :=
  names.foldl (init := names[0]?.getD dflt) fun k n => if aliasPrecedes n k then n else k

/-- `canonicalKey` of a block's member set. -/
def blockKey (lo : Name) (all : Set Name) : Name :=
  canonicalKey lo all.toArray

/-- Register the synthetic `Muts` named entry of a mutual block (Rust
    `compile_mutual`): the block's address under `Ix.<hex>.<first member>`
    (`Address.mutsName`), with singleton groups of member name hashes. Kernel
    ingress discovers a mutual block through this entry. The entry goes to
    `BlockState.mutsNamed`, which the driver merges after the members'
    entries. -/
def registerMutsEntry (orderedMembers : List MutConst) (blockAddr : Address) :
    CompileM Unit := do
  let some first := orderedMembers.head?
    | throw (.invalidMutualBlock "registerMutsEntry: block without a class")
  let mutsAll : Array (Array Address) := orderedMembers.toArray.map fun member =>
    #[member.name.getHash]
  let mutsName := blockAddr.mutsName first.name
  compileName mutsName
  modifyBlockState fun st =>
    { st with mutsNamed := st.mutsNamed.push (mutsName,
        { addr := blockAddr, constMeta := Ixon.ConstantMeta.new (.muts mutsAll none) }) }

/-- Compile one block of the condensation. Mirrors `compile_const_inner`
    (compile.rs): singleton non-inductive constants take the plain
    single-constant path; mutual blocks and inductives (of any size) go
    through `compileMutualBlock` in Lean's order (`sourceMembers`) and
    register their synthetic `Muts` entry (Rust `compile_mutual`).

    The members' projection addresses are inserted into
    `BlockState.blockNameToAddr`, where Rust writes them into the global
    `name_to_addr` (compile.rs). -/
def compileBlock (lo : Name) (all : Set Name) : CompileM BlockResult := do
  let const ← findConst lo
  let isIndBlock := match const with
    | .inductInfo _ | .ctorInfo _ => true
    | _ => false
  if all.size == 1 && !isIndBlock then
    let result ← compileConstantInfo const
    return result
  let mut cs : Array MutConst := #[]
  for n in all do
    match ← findConst n with
    | .inductInfo val => cs := cs.push (← MutConst.mkIndc val)
    | .defnInfo val => cs := cs.push (MutConst.fromDefinitionVal val)
    | .opaqueInfo val => cs := cs.push (MutConst.fromOpaqueVal val)
    | .thmInfo val => cs := cs.push (MutConst.fromTheoremVal val)
    | .recInfo val => cs := cs.push (.recr val)
    | _ => continue
  -- Lean's order (`sourceMembers`): the order of a block is the source's.
  let orderedMembers := sourceMembers cs
  let blockResult ← compileMutualBlock orderedMembers
  -- A standalone constant (a single non-inductive member): Rust returns
  -- before the Muts registration (compile.rs) — no synthetic Muts entry.
  let isMuts := match blockResult.block.info with
    | .muts _ => true
    | _ => false
  if !isMuts then
    return blockResult
  -- Primary member registrations (compile.rs).
  for (name, proj, _) in blockResult.projections do
    let projAddr := Address.admissionHash (Ixon.ser proj)
    modifyBlockState fun st =>
      { st with blockNameToAddr := st.blockNameToAddr.insert name projAddr }
  -- Preserve singleton grouping at the serialized metadata boundary.
  let blockResult := { blockResult with
    classNames := orderedMembers.toArray.map fun member => #[member.name] }
  registerMutsEntry orderedMembers blockResult.blockAddr
  return blockResult

/-- Every emitted record fits the aggregate universe-expansion budget used
    by the loaders. Projection records are checked independently. -/
def blockUnivsFit (result : BlockResult) (maxUnivNodes : Nat := Ixon.loadMaxUnivNodes) : Bool :=
  decide (Ixon.Bounded.univNodes result.block.univs ≤ maxUnivNodes) &&
    result.projections.all fun p => decide (Ixon.Bounded.univNodes p.2.1.univs ≤ maxUnivNodes)

/-- Compile one block (`compileBlock`) purely, from the empty block state,
    returning its result and the final block state. Refuse records the
    production loaders would reject for universe expansion. -/
def runBlock (cenv : CompileEnv) (all : Set Name) (lo : Name)
    : Except CompileError (BlockResult × BlockState) := do
  let blockEnv : BlockEnv :=
    { all, current := lo, mutCtx := default, univCtx := [] }
  let result ← CompileM.run cenv blockEnv {} (compileBlock lo all)
  if blockUnivsFit result.1 then
    return result
  else
    throw (.resourceLimit "record universe expansion exceeds the loader's node budget")

/-! ## Driver state and merges -/

/-- Accumulated driver-level side maps that live OUTSIDE `CompileEnv`
    (the per-name hints and the name-component index). -/
structure DriverAcc where
  cenv : CompileEnv
  blockNames : Std.HashMap Address Ix.Name := {}
  defHints : Std.HashMap Name Lean.ReducibilityHints := {}

/-- Two producers claim one name at different addresses. Mirrors Rust
    `name_claim_conflict` (compile.rs), including the 12-hex-digit address
    prefixes. -/
def nameClaimConflict (name : Name) (existing claimed : Address) : CompileError :=
  .invalidMutualBlock s!"conflicting claims for name '{name.pretty}': already \
registered at {(toString existing).take 12}, claimed again at \
{(toString claimed).take 12}"

/-- The primary names a compiled block claims, with their addresses, in
    Rust's claim order: the lone constant of a block without projections,
    else each member projection. -/
def primaryClaims (lo : Name) (result : BlockResult) : Array (Name × Address) :=
  if result.projections.isEmpty then
    #[(lo, result.blockAddr)]
  else
    result.projections.map fun (name, proj, _) => (name, Address.admissionHash (Ixon.ser proj))

/-- Single ownership of the names a block claims (Rust
    `CompileState::claim_compiled_name`), checked against the LIVE driver
    state before anything is merged: a `name_to_addr` entry at another
    address, by an earlier block or earlier in this block, is a conflict, and
    an identical re-claim is a no-op.

    The Lean block computes against a snapshot and the driver merges
    afterwards, so the same check runs here, in the same order, with the
    same messages. In the sequential driver the snapshot is the live state;
    in the wave driver this check is what catches two blocks of one wave
    claiming one name. A refused block merges nothing; the driver records
    the error for every member, like any other block failure. -/
def checkBlockClaims (cenv : CompileEnv) (primary : Array (Name × Address))
    : Except CompileError Unit := do
  let mut compiled : Std.HashMap Ix.Compile.ExactKey.ExactName Address := {}
  for (name, addr) in primary do
    -- A second compiled claim at another address, by an earlier block or
    -- earlier in this block, is a conflict: an overwrite would make the
    -- address a name keeps depend on which block merged last. An identical
    -- re-claim is a no-op, so valid input (where no name is compiled twice)
    -- merges the same values.
    if let some existing := (compiled.get? name).orElse fun _ => cenv.nameToAddr.get? name then
      if existing != addr then throw (nameClaimConflict name existing addr)
    compiled := compiled.insert name addr

/-- Validate both the block's name claims (`checkBlockClaims`) and its
    anonymous payloads (`checkBlockContent`: a reused record or blob address
    must hold the same bytes) against the live state before publishing any
    output of this block. -/
def checkCompiledBlock (cenv : CompileEnv) (lo : Name) (result : BlockResult)
    (cache : BlockState) : Except CompileError Unit := do
  checkBlockClaims cenv (primaryClaims lo result)
  checkBlockContent cenv result cache

/-- The names of a compiled block whose `Named` entry another block owns
    (`mergeCompiledBlock`): its primary names already claimed in
    `nameToAddr`. A function of its own: when the merge read the state
    inside its own loops, a second reference to the state stayed alive and
    every insert of the merge copied its maps. -/
def reclaimedNames (cenv : CompileEnv) (lo : Name) (result : BlockResult)
    : Std.HashSet Ix.Compile.ExactKey.ExactName := Id.run do
  let primaryNames : Array Name :=
    if result.projections.isEmpty then #[lo] else result.projections.map (·.1)
  let mut reclaimed : Std.HashSet Ix.Compile.ExactKey.ExactName := {}
  for name in primaryNames do
    if cenv.nameToAddr.contains name then
      reclaimed := reclaimed.insert name
  return reclaimed

/-- Merge one compiled block's outputs into the driver state, mirroring
    the Rust global-mutation order: block constant, member projections
    (primary `register_name` + `name_to_addr`, compile.rs), then the block's
    `Muts` entry.

    Every caller first checks the block against the live state
    (`checkCompiledBlock`: single ownership of its names, and its records'
    and blobs' bytes) and merges only if the check passes: a conflict is an
    error and nothing is merged. The check is a separate step, not part of
    this function, so that the merge keeps consuming the driver state
    uniquely (a merge returning `Except` would keep the old state alive for
    the error branch and copy every map it inserts into). Content-keyed
    tables (constants, blobs) are unioned by content, which the check made
    conflict-free.

    An identical re-claim of a name an earlier block claimed (a primary name
    already in `nameToAddr`; the check made the addresses equal) does not own
    the name: its `Named` entry is not merged, so the owner's entry, with its
    hints, is kept, and which entry a name keeps does not depend on which
    block merged last. Mirrors Rust
    `CompileState::claim_and_register_compiled`; a name this block claims
    twice is still its own (Rust: the claim is in the block's transaction
    log). -/
def mergeCompiledBlock (acc : DriverAcc) (lo : Name)
    (result : BlockResult) (cache : BlockState) : DriverAcc := Id.run do
  let mut cenv := acc.cenv
  -- The names whose `Named` entry another block owns, read from the state
  -- before this merge by a function of its own, so that the merge below
  -- still consumes the driver state's maps uniquely. Do not inline it: read
  -- in this function's loops, the state stayed referenced twice and every
  -- insert below copied its maps.
  let reclaimed := reclaimedNames cenv lo result
  cenv := { cenv with
    totalBytes := cenv.totalBytes + result.blockBytes.size
    constants := cenv.constants.insert result.blockAddr result.blockBytes
    blobs := cache.blockBlobs.fold (fun m k v => m.insert k v) cenv.blobs }
  -- Primary registrations.
  if result.projections.isEmpty then
    if !reclaimed.contains lo then
      cenv := { cenv with
        nameToNamed := cenv.nameToNamed.insert lo
          { addr := result.blockAddr, constMeta := result.blockMeta } }
    cenv := { cenv with nameToAddr := cenv.nameToAddr.insert lo result.blockAddr }
  else
    for (name, proj, constMeta) in result.projections do
      let projBytes := Ixon.ser proj
      let projAddr := Address.admissionHash projBytes
      cenv := { cenv with
        totalBytes := cenv.totalBytes + projBytes.size
        constants := cenv.constants.insert projAddr projBytes
        nameToAddr := cenv.nameToAddr.insert name projAddr }
      if !reclaimed.contains name then
        cenv := { cenv with
          nameToNamed := cenv.nameToNamed.insert name { addr := projAddr, constMeta } }
  -- The block's `Muts` entry (in registration order; LAST wins per name).
  for (n, named) in cache.mutsNamed do
    if !reclaimed.contains n then
      cenv := { cenv with nameToNamed := cenv.nameToNamed.insert n named }
  -- Class-ordering registry (Rust `stt.blocks`, compile.rs):
  -- one entry per member, all pointing at the block's full ordering.
  if !result.classNames.isEmpty then
    for cls in result.classNames do
      for n in cls do
        cenv := { cenv with blocks := cenv.blocks.insert n result.classNames }
  return { acc with
    cenv
    blockNames := cache.blockNames.fold (fun m k v => m.insert k v) acc.blockNames
    defHints := cache.defHints.fold (fun m k v => m.insert k v) acc.defHints }

/-- The one readiness rule of the driver: a source name (a member of a
    condensation block, `sourceOwned`) is ready only when its own block has
    completed, successfully or not (`settled`); a name without a source block
    is ready once it resolves. Failed blocks settle too, so their dependents
    run and report their missing reads. -/
def auxDependencyReady (sourceOwned : Name → Bool) (cenv : CompileEnv)
    (settled : Set Name) (name : Name) : Bool :=
  settled.contains name || (!sourceOwned name && (cenv.nameToAddr.get? name).isSome)

/-- Assemble the final `Ixon.Env` from the accumulated driver state
    (shared tail of both drivers: names index, name blobs, finalize_hints — the exact
    per-Named channel plus the per-address `anonHints` advisory map with
    order-independent merge). -/
def assembleEnv (acc : DriverAcc) : Ixon.Env × Nat × CompileEnv := Id.run do
  let cenv := acc.cenv
  let (addrToNameMap, namesMap, nameBlobs) :=
    cenv.nameToNamed.fold (init := ({}, acc.blockNames, {}))
      fun (addrMap, namesMap, blobs) name named =>
        -- The canonical alias, not the last one the fold met.
        let addrMap := insertCanonicalAlias addrMap named.addr name
        let (namesMap, blobs) :=
          Ixon.RawEnv.addNameComponentsWithBlobs namesMap blobs name
        (addrMap, namesMap, blobs)
  -- The stored blobs are inserted last, so at an address both hold, the payload the
  -- compile stored (and checked, `checkBlobContent`) wins over a name component's.
  let allBlobs := cenv.blobs.fold (fun m k v => m.insert k v) nameBlobs
  let namedWithHints := cenv.nameToNamed.fold (init := {})
    fun m name named =>
      m.insert name { named with hints := acc.defHints.get? name }
  let anonHints := cenv.nameToNamed.fold (init := {}) fun m name named =>
    match acc.defHints.get? name with
    | some h => m.alter named.addr fun
      | some h₀ => some (Ixon.mergeHints h₀ h)
      | none => some h
    | none => m
  let ixonEnv : Ixon.Env := {
    consts := cenv.constants.fold (init := {})
      fun m a bytes => m.insert a { buf := bytes, len := bytes.size }
    named := namedWithHints
    blobs := allBlobs
    names := namesMap
    comms := {}
    addrToName := addrToNameMap
    anonHints
  }
  return (ixonEnv, cenv.totalBytes, cenv)

/-- `assembleEnv` with its four independent folds computed on tasks. -/
@[expose] def assembleEnvPar (acc : DriverAcc) : Ixon.Env × Nat × CompileEnv :=
  let cenv := acc.cenv
  let namesAndBlobsTask := Task.spawn fun _ =>
    let (addrToNameMap, namesMap, nameBlobs) :=
      cenv.nameToNamed.fold (init := ({}, acc.blockNames, {}))
        fun (addrMap, namesMap, blobs) name named =>
          let addrMap := insertCanonicalAlias addrMap named.addr name
          let (namesMap, blobs) :=
            Ixon.RawEnv.addNameComponentsWithBlobs namesMap blobs name
          (addrMap, namesMap, blobs)
    let allBlobs := cenv.blobs.fold (fun m k v => m.insert k v) nameBlobs
    (addrToNameMap, namesMap, allBlobs)
  let namedWithHintsTask := Task.spawn fun _ =>
    cenv.nameToNamed.fold (init := {})
      fun m name named =>
        m.insert name { named with hints := acc.defHints.get? name }
  let anonHintsTask := Task.spawn fun _ =>
    cenv.nameToNamed.fold (init := {}) fun m name named =>
      match acc.defHints.get? name with
      | some h => m.alter named.addr fun
        | some h₀ => some (Ixon.mergeHints h₀ h)
        | none => some h
      | none => m
  let constsTask := Task.spawn fun _ =>
    cenv.constants.fold (init := {})
      fun m a bytes => m.insert a { buf := bytes, len := bytes.size }
  let (addrToNameMap, namesMap, allBlobs) := namesAndBlobsTask.get
  let ixonEnv : Ixon.Env := {
    consts := constsTask.get
    named := namedWithHintsTask.get
    blobs := allBlobs
    names := namesMap
    comms := {}
    addrToName := addrToNameMap
    anonHints := anonHintsTask.get
  }
  (ixonEnv, cenv.totalBytes, cenv)

@[csimp] theorem assembleEnv_eq_par : @assembleEnv = @assembleEnvPar := by
  funext acc
  rfl

/-- Assemble the final environment (`assembleEnv`). -/
def finalizeEnv (acc : DriverAcc) : Except String (Ixon.Env × Nat × CompileEnv) :=
  pure (assembleEnv acc)

/-! ## Domain restriction: canonical inductive flags — env.rs:262-285 -/

/-- A group's members: its first member's own `all`, read through `get?`
    (a first member that is not an inductive is a group of itself, which
    its validation then refuses). -/
def groupAll (env : Ix.Environment) (first : Name) : Array Name :=
  match env.get? first with
  | some (.inductInfo v) => v.all
  | _ => #[first]

/-- The first members of the input's inductive groups (Rust
    `scan.ind_groups`, graph.rs:120), each once, ordered by
    `Ix.nameCompareExact` (by hash, ties by the name): a set, so neither the
    order `consts` is folded in nor two first members sharing a hash field
    changes it. -/
def groupHeads (env : Ix.Environment) : Std.TreeSet Name Ix.nameCompareExact :=
  env.consts.fold (init := {}) fun heads _ ci =>
    match ci with
    | .inductInfo v =>
      match v.all[0]? with
      | some first => heads.insert first
      | none => heads
    | _ => heads

/-- The inductive groups in the order the validations check them: each first
    member with its own `all` (`groupAll`), in `groupHeads`' order. Rust keeps
    the first `all` met for a first member; the two agree whenever a group's
    members agree on `all`, as in every Lean environment. -/
def orderedGroups (env : Ix.Environment) : Array (Name × Array Name) :=
  (groupHeads env).toArray.map fun first => (first, groupAll env first)

/-- Groups per task in `validateInductiveFlags`. -/
def inductiveFlagsChunk : Nat := 256

/-- The domain restriction of both drivers (Rust `validate_ind_groups`,
    env.rs:277): every input inductive group must carry the flags Lean
    computes for it (`isRec`, `isReflexive`, `numNested`;
    `Ix.IndFlags.validateIndGroup`), or the compile fails before any block is
    scheduled. The groups are checked on parallel tasks, in chunks of
    `inductiveFlagsChunk` in `orderedGroups`' order; the error reported is
    the first in that order (Rust reports one of them). -/
def validateInductiveFlags (env : Ix.Environment) : Except String Unit := Id.run do
  let groups := orderedGroups env
  -- the lookup view of `compileEnvFold`: the groups read constants only
  -- through `get?`, so a materialized and a hybrid environment check alike
  let cenv := CompileEnv.new { consts := {}, fallback? := some env.get? }
  let blockEnv : BlockEnv :=
    { all := {}, current := .mkAnon, mutCtx := default, univCtx := [] }
  let chunks := (groups.size + inductiveFlagsChunk - 1) / inductiveFlagsChunk
  let tasks := (Array.range chunks).map fun c => Task.spawn fun _ => Id.run do
    for (_, all) in groups[c * inductiveFlagsChunk:(c + 1) * inductiveFlagsChunk] do
      if let .error e := CompileM.run cenv blockEnv {} (Ix.IndFlags.validateIndGroup all) then
        return some (toString e)
    return none
  for t in tasks do
    if let some e := t.get then return .error e
  return .ok ()

/-- A constant's safety as the kernels compare it within a mutual block:
    `unsafe`, `partial` (a definition's), or `safe` (theorems, quotients and
    the safe constants of the other kinds). -/
def constSafety : ConstantInfo → String
  | .axiomInfo v | .opaqueInfo v | .inductInfo v | .ctorInfo v | .recInfo v =>
    if v.isUnsafe then "unsafe" else "safe"
  | .defnInfo v =>
    match v.safety with
    | .unsafe => "unsafe"
    | .partial => "partial"
    | .safe => "safe"
  | .thmInfo _ | .quotInfo _ => "safe"

/-- Whether the members present in `env` share one safety. Members are read
    through `get?`, so a hybrid environment's theorem and opaque members
    (`fallback?`) count as in a materialized one; a single member is uniform
    without a lookup (the IO pipeline's fallback re-canonicalizes). -/
def uniformSafety (env : Ix.Environment) (members : Array Name) : Bool := Id.run do
  if members.size ≤ 1 then return true
  let mut first : Option String := none
  for m in members do
    if let some c := env.get? m then
      let s := constSafety c
      match first with
      | none => first := some s
      | some s0 => if s != s0 then return false
  return true

/-- The refusal of members that disagree on safety (`uniformSafety` false):
    the least member present in `env` (by name hash) and the least member
    whose safety differs from its. -/
def mixedSafetyMessage (env : Ix.Environment) (members : Array Name) : String := Id.run do
  let present := (members.filter fun m => (env.get? m).isSome).qsort fun a b =>
    a.getHash.cmpBytes b.getHash == .lt
  let some first := present[0]? | return "mixed safety in a mutual block"
  let s0 := (env.get? first).map constSafety |>.getD "safe"
  for m in present do
    let s := (env.get? m).map constSafety |>.getD "safe"
    if s != s0 then
      return s!"mixed safety in a mutual block: '{first.pretty}' is {s0}, '{m.pretty}' is {s}"
  return "mixed safety in a mutual block"

/-- The second domain restriction of both drivers (Rust
    `validate_mutual_safety`): the members of a mutual block share one
    safety, or the compile fails before any block is scheduled. The kernels
    reject a mixed-safety block, and the compilers' orders do not key on
    safety, so such members could be alpha-collapsed into one
    representative's safety. Checked first on each inductive group (`all`,
    with each member's constructors) in the order of their first members'
    hashes, then on each condensation block in the order of its least
    member's hash; the first disagreement found is the error. Members are
    read through `get?`, so the IO pipeline's hybrid environment, whose
    theorem and opaque members come from `fallback?`, refuses exactly as a
    materialized one does. -/
def validateMutualSafety (env : Ix.Environment) (blocks : Ix.CondensedBlocks) :
    Except String Unit := Id.run do
  let groups := orderedGroups env
  for (_, all) in groups do
    let members := all.foldl (init := #[]) fun acc n =>
      match env.get? n with
      | some (.inductInfo v) => acc.push n ++ v.ctors
      | _ => acc.push n
    unless uniformSafety env members do
      return .error (toString (CompileError.invalidMutualBlock (mixedSafetyMessage env members)))
  let least (members : Array Name) : Option Name :=
    members.foldl (init := none) fun acc n => match acc with
      | some m => if n.getHash.cmpBytes m.getHash == .lt then some n else some m
      | none => some n
  let offenders := blocks.blocks.fold (init := #[]) fun (acc : Array (Name × Array Name)) _ set =>
    if set.size ≤ 1 then acc
    else
      let members := set.toArray
      if uniformSafety env members then acc
      else match least members with
        | some m => acc.push (m, members)
        | none => acc
  match (offenders.qsort fun a b => a.1.getHash.cmpBytes b.1.getHash == .lt)[0]? with
  | some (_, members) =>
    return .error (toString (CompileError.invalidMutualBlock (mixedSafetyMessage env members)))
  | none => return .ok ()

/-- The drivers' refusal of a condensation with a block that has no reference
    set: the scheduler would schedule such a block without its dependencies.
    `CondenseM.run` and the Rust condensation give every block one. The block
    named is the least by displayed name. -/
def missingBlockRefs? (blocks : Ix.CondensedBlocks) : Option String :=
  let missing := blocks.blocks.fold (init := #[]) fun (acc : Array Name) lo _ =>
    if blocks.blockRefs.contains lo then acc else acc.push lo
  match (missing.qsort fun a b => a.pretty < b.pretty)[0]? with
  | some lo => some s!"block {lo.pretty} has no condensation reference set"
  | none => none

/-! ## Per-block outcomes

The driver's step (`compileEnvFold`, below): a block's outcome is computed
against a wave's snapshot of the state (`auxBlockOutcome`, pure), and applied
to the live state (`applyAuxBlockOutcome`). Blocks within a wave are
dependency-independent, and every merge is per-name-disjoint or
content-keyed: two blocks of one wave that claim one name at different
addresses are refused by the merge-time check (`checkCompiledBlock`) against
the live state, as Rust's insert-once claims refuse them; so are conflicting
payloads at one record or blob address. The fold applies a wave's outcomes in
block-key order, so the later block in that order reports the conflict (Rust
reports by completion order). -/

/-- Pure per-block outcome computed by a wave worker. -/
inductive AuxBlockOutcome where
  /-- The block compiled (`runBlock`): its result and final block state. -/
  | compiled (result : BlockResult) (cache : BlockState)
  /-- The block's compile failed — soft (env.rs). -/
  | failed (msg : String)

/-- Compute a block's outcome against a wave-snapshot env: its compile
    (`runBlock`) under its canonical key. Pure. -/
def auxBlockOutcome (cenv : CompileEnv) (lo : Name) (all : Set Name) :
    AuxBlockOutcome :=
  match runBlock cenv all lo with
  | .error e => .failed (toString e)
  | .ok (result, cache) => .compiled result cache

/-- Apply a worker outcome to the live driver state. Returns the names
    newly REGISTERED by this block (for rustRef fail-fast comparison), and
    whether the block failed at merge time: a conflicting claim or payload
    (`checkCompiledBlock`). The wave loop settles every completed block's
    members, failed or not (`auxDependencyReady`). -/
def applyAuxBlockOutcome (acc : DriverAcc) (lo : Name) (all : Set Name)
    (outcome : AuxBlockOutcome) : DriverAcc × Array Name × Bool := Id.run do
  let mut acc := acc
  let mut newNames : Array Name := #[]
  let recordFailure (acc : DriverAcc) (names : Array Name) (msg : String) : DriverAcc := Id.run do
    let mut acc := acc
    for m in names do
      acc := { acc with cenv := { acc.cenv with
        ungrounded := acc.cenv.ungrounded.insert m msg } }
    return acc
  match outcome with
  | .compiled result cache =>
    match checkCompiledBlock acc.cenv lo result cache with
    | .error e => return (recordFailure acc all.toArray (toString e), #[], true)
    | .ok () => acc := mergeCompiledBlock acc lo result cache
    if result.projections.isEmpty then
      newNames := newNames.push lo
    else
      for (name, _, _) in result.projections do
        newNames := newNames.push name
    for (n, _) in cache.mutsNamed do
      newNames := newNames.push n
  | .failed msg =>
    acc := recordFailure acc all.toArray msg
  return (acc, newNames, false)

/-! ## Fast proved `@[csimp]` publication (`applyAuxBlockOutcomeFast`)

Fuses `checkCompiledBlock` and `mergeCompiledBlock` on the common compiled path:
1. Eliminates `checkContentWrites {} cache.blockBlobs.toList` (always `true` since
   `cache.blockBlobs` already has pairwise distinct keys).
2. Performs a single pass over `cache.blockBlobs` to check compatibility and collect
   only genuinely new blobs (`~0.9%` of entries), avoiding redundant `HashMap.insert`
   mutations and wave-snapshot bucket-array copies (`hashMap_insert_eq_self`).
3. Destructures `acc` and `cenv` up front so every accumulated map is updated with
   exclusive ownership (`RC = 1`), and skips redundant `blockNames` inserts when the
   key already maps to the exact same `Ix.Name`. -/

private local instance : LawfulBEq Address where
  eq_of_beq {a b} h := by
    rcases a with ⟨ah⟩; rcases b with ⟨bh⟩
    have hdata : ah.data = bh.data := eq_of_beq (show (ah.data == bh.data) = true from h)
    exact congrArg Address.mk (ByteArray.ext hdata)
  rfl {a} := beq_self_eq_true a.hash.data

private local instance : LawfulHashable Address where
  hash_eq a b h := by
    have hab : a = b := eq_of_beq h
    rw [hab]

private theorem assocList_replace_eq_self {α β : Type} [BEq α] [LawfulBEq α]
    (a : α) (b : β) : ∀ (l : Std.DHashMap.Internal.AssocList α (fun _ => β)),
    l.get? a = some b → l.replace a b = l
  | .nil, h => by cases h
  | .cons k v t, h => by
    unfold Std.DHashMap.Internal.AssocList.get? at h
    unfold Std.DHashMap.Internal.AssocList.replace
    cases hk : (k == a) with
    | true =>
      simp only [hk, Bool.cond_true] at h ⊢
      have hka : k = a := eq_of_beq hk
      subst hka
      cases h
      rfl
    | false =>
      simp only [hk, Bool.cond_false] at h ⊢
      rw [assocList_replace_eq_self a b t h]

private theorem assocList_contains_of_get? {α β : Type} [BEq α]
    (a : α) (b : β) : ∀ (l : Std.DHashMap.Internal.AssocList α (fun _ => β)),
    l.get? a = some b → l.contains a = true
  | .nil, h => by cases h
  | .cons k v t, h => by
    unfold Std.DHashMap.Internal.AssocList.get? at h
    unfold Std.DHashMap.Internal.AssocList.contains
    cases hk : (k == a) with
    | true => simp
    | false =>
      simp only [hk, Bool.cond_false] at h ⊢
      exact assocList_contains_of_get? a b t h

private theorem hashMap_insert_eq_self {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (a : α) (b : β) (h : m.get? a = some b) :
    m.insert a b = m := by
  rcases m with ⟨⟨⟨sz, bs⟩, hwf⟩⟩
  have hpos : 0 < bs.size := hwf.size_buckets_pos
  have hraw : (Std.DHashMap.Internal.Raw₀.insert ⟨⟨sz, bs⟩, hpos⟩ a b).1 = ⟨sz, bs⟩ := by
    unfold Std.DHashMap.Internal.Raw₀.insert
    dsimp only
    rcases hidx : Std.DHashMap.Internal.mkIdx bs.size hpos (hash a) with ⟨idx, hlt⟩
    have hget : bs[idx].get? a = some b := by
      have h0 : (Std.DHashMap.Internal.Raw₀.Const.get? ⟨⟨sz, bs⟩, hpos⟩ a) = some b := h
      unfold Std.DHashMap.Internal.Raw₀.Const.get? at h0
      dsimp only at h0
      rw [hidx] at h0
      exact h0
    have hcont : bs[idx].contains a = true := assocList_contains_of_get? a b _ hget
    simp only [hcont, ↓reduceIte]
    congr 1
    rw [assocList_replace_eq_self a b _ hget]
    apply Array.ext
    · unfold Array.uset
      simp only [Array.size_set]
    · intro i hi1 hi2
      unfold Array.uset
      simp only [Array.getElem_set]
      split
      · subst_vars; rfl
      · rfl
  have hmk : ∀ (x y : Std.DHashMap.Raw α (fun _ => β)) (hx : x.WF) (hy : y.WF),
      x = y → Std.DHashMap.mk x hx = Std.DHashMap.mk y hy := by
    rintro x _ hx hy rfl; rfl
  unfold Std.HashMap.insert Std.DHashMap.insert
  dsimp only
  exact congrArg Std.HashMap.mk (hmk _ _ _ hwf hraw)

private theorem checkContentWrites_of_pairwise :
    ∀ (l : List (Address × ByteArray)) (seen : Std.HashMap Address ByteArray),
      l.Pairwise (fun a b => (a.1 == b.1) = false) →
      (∀ p ∈ l, seen[p.1]? = none) →
      checkContentWrites seen l = true
  | [], _, _, _ => rfl
  | (k, bs) :: rest, seen, hpw, hnone => by
    rw [List.pairwise_cons] at hpw
    unfold checkContentWrites
    have hk : seen[k]? = none := hnone (k, bs) List.mem_cons_self
    have hcm : contentMatches seen k bs = true := by
      unfold contentMatches; rw [hk]
    rw [hcm, Bool.true_and]
    apply checkContentWrites_of_pairwise rest (seen.insert k bs) hpw.2
    intro p hp
    rw [Std.HashMap.getElem?_insert]
    have hne : (k == p.1) = false := hpw.1 p hp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact hnone p (List.mem_cons_of_mem _ hp)

private theorem checkBlobContent_eq_all (cenv : CompileEnv) (cache : BlockState) :
    checkAnonymousWrites cenv.blobs cache.blockBlobs.toList =
      cache.blockBlobs.toList.all (fun (key, bytes) => contentMatches cenv.blobs key bytes) := by
  unfold checkAnonymousWrites
  have hcw : checkContentWrites {} cache.blockBlobs.toList = true :=
    checkContentWrites_of_pairwise cache.blockBlobs.toList {} Std.HashMap.distinct_keys_toList
      (fun _ _ => by simp)
  rw [hcw, Bool.and_true]

private theorem byteArray_beq_eq_decide (a b : ByteArray) :
    ByteArray.beq a b = decide (a = b) := by
  cases h : ByteArray.beq a b with
  | true =>
    have heq : a = b := ByteArray.ext (by
      have : (a.data == b.data) = true := h
      exact eq_of_beq this)
    simp [heq]
  | false =>
    symm
    apply decide_eq_false
    intro heq
    subst heq
    have : ByteArray.beq a a = true := beq_self_eq_true a.data
    rw [this] at h
    cases h

@[expose] def blobStep (ambient : Std.HashMap Address ByteArray)
    (st : Bool × Array (Address × ByteArray)) (k : Address) (bytes : ByteArray) :
    Bool × Array (Address × ByteArray) :=
  if !st.1 then (false, st.2)
  else match ambient.get? k with
    | some old => if ByteArray.beq old bytes then (true, st.2) else (false, st.2)
    | none => (true, st.2.push (k, bytes))

private theorem foldl_blobStep_false (ambient : Std.HashMap Address ByteArray) :
    ∀ (l : List (Address × ByteArray)) (news : Array (Address × ByteArray)),
      (l.foldl (fun st p => blobStep ambient st p.1 p.2) (false, news)).1 = false
  | [], _ => rfl
  | (k, bs) :: rest, news => by
    rw [List.foldl_cons]
    exact foldl_blobStep_false ambient rest news

private theorem foldl_blobStep_fst (ambient : Std.HashMap Address ByteArray) :
    ∀ (l : List (Address × ByteArray)) (news : Array (Address × ByteArray)),
      (l.foldl (fun st p => blobStep ambient st p.1 p.2) (true, news)).1 =
        l.all (fun p => contentMatches ambient p.1 p.2)
  | [], _ => rfl
  | (k, bs) :: rest, news => by
    rw [List.foldl_cons, List.all_cons]
    unfold blobStep contentMatches
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Std.HashMap.get?_eq_getElem?]
    cases h : ambient[k]? with
    | none =>
      simp only [Bool.true_and]
      exact foldl_blobStep_fst ambient rest (news.push (k, bs))
    | some old =>
      dsimp only
      rw [byteArray_beq_eq_decide]
      cases hd : decide (old = bs) with
      | true =>
        simp only [Bool.true_and]
        exact foldl_blobStep_fst ambient rest news
      | false =>
        simp only [Bool.false_and]
        exact foldl_blobStep_false ambient rest news

private theorem foldl_blobStep_merge (ambient : Std.HashMap Address ByteArray) :
    ∀ (l : List (Address × ByteArray)) (news : Array (Address × ByteArray))
      (base : Std.HashMap Address ByteArray),
      l.Pairwise (fun a b => (a.1 == b.1) = false) →
      (∀ q ∈ news, ∀ p ∈ l, (q.1 == p.1) = false) →
      (∀ p ∈ l, ∀ v, ambient.get? p.1 = some v → base.get? p.1 = some v) →
      (l.foldl (fun st p => blobStep ambient st p.1 p.2) (true, news)).1 = true →
      (l.foldl (fun st p => blobStep ambient st p.1 p.2) (true, news)).2.foldl
          (fun acc p => acc.insert p.1 p.2) base =
        l.foldl (fun acc p => acc.insert p.1 p.2)
          (news.foldl (fun acc p => acc.insert p.1 p.2) base)
  | [], news, base, _, _, _, _ => rfl
  | (k, bs) :: rest, news, base, hpw, hdisj, hagree, hok => by
    rw [List.pairwise_cons] at hpw
    rw [List.foldl_cons] at hok ⊢
    cases hget : ambient.get? k with
    | none =>
      have hstep : blobStep ambient (true, news) k bs = (true, news.push (k, bs)) := by
        unfold blobStep
        rw [hget]
        rfl
      rw [hstep] at hok ⊢
      have hdisj' : ∀ q ∈ news.push (k, bs), ∀ p ∈ rest, (q.1 == p.1) = false := by
        intro q hq p hp
        rcases Array.mem_push.mp hq with hqn | rfl
        · exact hdisj q hqn p (List.mem_cons_of_mem _ hp)
        · exact hpw.1 p hp
      have hagree' : ∀ p ∈ rest, ∀ v, ambient.get? p.1 = some v → base.get? p.1 = some v :=
        fun p hp => hagree p (List.mem_cons_of_mem _ hp)
      rw [foldl_blobStep_merge ambient rest (news.push (k, bs)) base hpw.2 hdisj' hagree' hok]
      rw [Array.foldl_push, List.foldl_cons]
    | some old =>
      cases hbeq : ByteArray.beq old bs with
      | false =>
        have hstep : blobStep ambient (true, news) k bs = (false, news) := by
          unfold blobStep
          rw [hget]
          simp [hbeq]
        rw [hstep] at hok
        rw [foldl_blobStep_false] at hok
        cases hok
      | true =>
        have hstep : blobStep ambient (true, news) k bs = (true, news) := by
          unfold blobStep
          rw [hget]
          simp [hbeq]
        rw [hstep] at hok ⊢
        have heq : old = bs := of_decide_eq_true ((byteArray_beq_eq_decide old bs).symm.trans hbeq)
        subst heq
        have hbasek : base.get? k = some old := hagree (k, old) List.mem_cons_self old hget
        have hnews_keep : ∀ (xs : List (Address × ByteArray)) (acc : Std.HashMap Address ByteArray),
            (∀ q ∈ xs, (q.1 == k) = false) → acc.get? k = some old →
            (xs.foldl (fun m p => m.insert p.1 p.2) acc).get? k = some old := by
          intro xs
          induction xs with
          | nil => intro acc _ hacc; exact hacc
          | cons q qs ihq =>
            intro acc hneq hacc
            rw [List.foldl_cons]
            apply ihq _ (fun r hr => hneq r (List.mem_cons_of_mem _ hr))
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
            have hqk : (q.1 == k) = false := hneq q List.mem_cons_self
            simp only [hqk, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
            exact hacc
        have hmk : (news.foldl (fun acc p => acc.insert p.1 p.2) base).get? k = some old := by
          rw [← Array.foldl_toList]
          exact hnews_keep news.toList base
            (fun q hq => hdisj q (Array.mem_toList_iff.mp hq) (k, old) List.mem_cons_self) hbasek
        have hins : (news.foldl (fun acc p => acc.insert p.1 p.2) base).insert k old =
            news.foldl (fun acc p => acc.insert p.1 p.2) base :=
          hashMap_insert_eq_self _ k old hmk
        rw [List.foldl_cons, hins]
        exact foldl_blobStep_merge ambient rest news base hpw.2
          (fun q hq p hp => hdisj q hq p (List.mem_cons_of_mem _ hp))
          (fun p hp => hagree p (List.mem_cons_of_mem _ hp)) hok

private theorem blockNames_insert_if_ne (m : Std.HashMap Address Ix.Name) (k : Address) (v : Ix.Name) :
    (match m.get? k with
     | some old => if Ix.Compile.ExactKey.nameEq old v then m else m.insert k v
     | none => m.insert k v) = m.insert k v := by
  cases h : m.get? k with
  | none => rfl
  | some old =>
    dsimp only
    cases heq : Ix.Compile.ExactKey.nameEq old v with
    | false => rfl
    | true =>
      have hov : old = v := (Ix.Compile.ExactKey.nameEq_iff old v).mp heq
      subst hov
      exact (hashMap_insert_eq_self m k old h).symm

private theorem fold_blockNames_eq (cache : BlockState) (init : Std.HashMap Address Ix.Name) :
    cache.blockNames.fold (init := init) (fun m k v =>
      match m.get? k with
      | some old => if Ix.Compile.ExactKey.nameEq old v then m else m.insert k v
      | none => m.insert k v) =
    cache.blockNames.fold (fun m k v => m.insert k v) init := by
  rw [Std.HashMap.fold_eq_foldl_toList, Std.HashMap.fold_eq_foldl_toList]
  congr 1
  funext m p
  exact blockNames_insert_if_ne m p.1 p.2

@[expose] def checkBlockClaimsFast (cenv : CompileEnv) (lo : Name) (result : BlockResult) :
    Except CompileError Unit :=
  if result.projections.isEmpty then
    match cenv.nameToAddr.get? lo with
    | some existing =>
      if existing != result.blockAddr then throw (nameClaimConflict lo existing result.blockAddr)
      else .ok ()
    | none => .ok ()
  else
    checkBlockClaims cenv (primaryClaims lo result)

private theorem checkBlockClaimsFast_eq (cenv : CompileEnv) (lo : Name) (result : BlockResult) :
    checkBlockClaimsFast cenv lo result = checkBlockClaims cenv (primaryClaims lo result) := by
  unfold checkBlockClaimsFast
  split
  · rename_i hemp
    unfold checkBlockClaims primaryClaims
    simp only [hemp, ↓reduceIte]
    have hempty : ({} : Std.HashMap Ix.Compile.ExactKey.ExactName Address).get? lo = none :=
      Std.HashMap.getElem?_empty
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, hempty, Option.orElse_none]
    cases cenv.nameToAddr.get? lo with
    | none => rfl
    | some existing =>
      dsimp only
      split <;> rfl
  · rfl

@[expose] def checkRecordWritesFast (cenv : CompileEnv) (result : BlockResult) : Bool :=
  if result.projections.isEmpty then
    contentMatches cenv.constants result.blockAddr result.blockBytes
  else
    checkAnonymousWrites cenv.constants (blockRecordWrites result)

private theorem checkRecordWritesFast_eq (cenv : CompileEnv) (result : BlockResult) :
    checkRecordWritesFast cenv result =
      checkAnonymousWrites cenv.constants (blockRecordWrites result) := by
  unfold checkRecordWritesFast
  split
  · rename_i hemp
    have hnil : result.projections.toList = [] := by
      cases h : result.projections.toList with
      | nil => rfl
      | cons x xs =>
        have hsz : result.projections.size = (x :: xs).length := by
          rw [← Array.length_toList, h]
        have hz : result.projections.size = 0 := by simpa [Array.isEmpty] using hemp
        simp at hsz; omega
    unfold checkAnonymousWrites blockRecordWrites
    rw [hnil]
    simp [checkContentWrites, contentMatches]
  · rfl

@[expose] def mergeBlockFast (cenv : CompileEnv) (blockNames : Std.HashMap Address Ix.Name)
    (defHints : Std.HashMap Name Lean.ReducibilityHints) (lo : Name)
    (result : BlockResult) (cache : BlockState)
    (blobs : Std.HashMap Address ByteArray) : DriverAcc × Array Name × Bool :=
  let reclaimed :=
    if result.projections.isEmpty && cache.mutsNamed.isEmpty then
      ({} : Std.HashSet Ix.Compile.ExactKey.ExactName)
    else reclaimedNames cenv lo result
  let loReclaimed :=
    if result.projections.isEmpty && cache.mutsNamed.isEmpty then
      cenv.nameToAddr.contains lo
    else reclaimed.contains lo
  let { env, nameToNamed, nameToAddr, constants, blobs := _, totalBytes, blocks, ungrounded,
        sharingLimits } := cenv
  let constants := constants.insert result.blockAddr result.blockBytes
  let totalBytes := totalBytes + result.blockBytes.size
  let (totalBytes, constants, nameToAddr, nameToNamed, newNames) :=
    if result.projections.isEmpty then
      let nameToNamed := if !loReclaimed then
        nameToNamed.insert lo { addr := result.blockAddr, constMeta := result.blockMeta }
        else nameToNamed
      let nameToAddr := nameToAddr.insert lo result.blockAddr
      (totalBytes, constants, nameToAddr, nameToNamed, #[lo])
    else Id.run do
      let mut totalBytes := totalBytes
      let mut constants := constants
      let mut nameToAddr := nameToAddr
      let mut nameToNamed := nameToNamed
      let mut newNames : Array Name := Array.mkEmpty (result.projections.size + cache.mutsNamed.size)
      for (name, proj, constMeta) in result.projections do
        let projBytes := Ixon.ser proj
        let projAddr := Address.admissionHash projBytes
        totalBytes := totalBytes + projBytes.size
        constants := constants.insert projAddr projBytes
        nameToAddr := nameToAddr.insert name projAddr
        if !reclaimed.contains name then
          nameToNamed := nameToNamed.insert name { addr := projAddr, constMeta }
        newNames := newNames.push name
      return (totalBytes, constants, nameToAddr, nameToNamed, newNames)
  let (nameToNamed, newNames) :=
    if cache.mutsNamed.isEmpty then (nameToNamed, newNames)
    else Id.run do
      let mut nameToNamed := nameToNamed
      let mut newNames := newNames
      for (n, named) in cache.mutsNamed do
        if !reclaimed.contains n then
          nameToNamed := nameToNamed.insert n named
        newNames := newNames.push n
      return (nameToNamed, newNames)
  let blocks :=
    if result.classNames.isEmpty then blocks
    else Id.run do
      let mut blocks := blocks
      for cls in result.classNames do
        for n in cls do
          blocks := blocks.insert n result.classNames
      return blocks
  let cenv' : CompileEnv := {
    env, nameToNamed, nameToAddr, constants, blobs, totalBytes, blocks, ungrounded,
    sharingLimits }
  ({ cenv := cenv',
     blockNames := cache.blockNames.fold (init := blockNames) fun m k v =>
       match m.get? k with
       | some old => if Ix.Compile.ExactKey.nameEq old v then m else m.insert k v
       | none => m.insert k v
     defHints := cache.defHints.fold (fun m k v => m.insert k v) defHints }, newNames, false)

@[expose] def applyAuxBlockOutcomeFast (acc : DriverAcc) (lo : Name) (all : Set Name)
    (outcome : AuxBlockOutcome) : DriverAcc × Array Name × Bool :=
  let { cenv, blockNames, defHints } := acc
  let recordFailure (cenv : CompileEnv) (blockNames : Std.HashMap Address Ix.Name)
      (defHints : Std.HashMap Name Lean.ReducibilityHints)
      (names : Array Name) (msg : String) : DriverAcc := Id.run do
    let mut ungrounded := cenv.ungrounded
    let cenv := { cenv with ungrounded := {} }
    for m in names do
      ungrounded := ungrounded.insert m msg
    return { cenv := { cenv with ungrounded }, blockNames, defHints }
  match outcome with
  | .failed msg =>
    (recordFailure cenv blockNames defHints all.toArray msg, #[], false)
  | .compiled result cache =>
    match checkBlockClaimsFast cenv lo result with
    | .error e =>
      (recordFailure cenv blockNames defHints all.toArray (toString e), #[], true)
    | .ok () =>
      if !checkRecordWritesFast cenv result then
        (recordFailure cenv blockNames defHints all.toArray
          (toString (CompileError.invalidMutualBlock "anonymous publication: conflicting constant payload")),
          #[], true)
      else
        let (blobsOk, newBlobs) := cache.blockBlobs.fold (init := (true, #[])) (blobStep cenv.blobs)
        if !blobsOk then
          (recordFailure cenv blockNames defHints all.toArray
            (toString (CompileError.invalidMutualBlock "anonymous publication: conflicting blob payload")),
            #[], true)
        else
          let blobs0 := cenv.blobs
          let cenvNoBlobs := { cenv with blobs := {} }
          let blobs := if newBlobs.isEmpty then blobs0
            else newBlobs.foldl (fun m (k, v) => m.insert k v) blobs0
          mergeBlockFast cenvNoBlobs blockNames defHints lo result cache blobs

private theorem recordFailure_forIn_eq (cenv : CompileEnv)
    (blockNames : Std.HashMap Address Ix.Name)
    (defHints : Std.HashMap Name Lean.ReducibilityHints) (msg : String)
    (xs : List Name) :
    forIn (m := Id) xs (DriverAcc.mk cenv blockNames defHints) (fun m acc =>
      ForInStep.yield { acc with cenv := { acc.cenv with
        ungrounded := acc.cenv.ungrounded.insert m msg } }) =
    let u := forIn (m := Id) xs cenv.ungrounded (fun m u => ForInStep.yield (u.insert m msg))
    DriverAcc.mk { cenv with ungrounded := u } blockNames defHints := by
  induction xs generalizing cenv with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, List.forIn_cons]
    exact ih { cenv with ungrounded := cenv.ungrounded.insert x msg }

private theorem fold_array_empty {α β : Type} (xs : Array α) (f : β → α → β) (init : β)
    (h : xs.isEmpty = true) : xs.foldl f init = init := by
  have he : xs = #[] := Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using h)
  rw [he]; rfl

private theorem projLoop_eq (reclaimed : Std.HashSet Ix.Compile.ExactKey.ExactName)
    (env : Ix.Environment) (blobs : Std.HashMap Address ByteArray)
    (blocks : Std.HashMap Name (Array (Array Name)))
    (ungrounded : Std.HashMap Name String) (sharingLimits : Limits)
    (xs : List (Name × Ixon.Constant × Ixon.ConstantMeta)) :
    ∀ (totalBytes : Nat) (constants : Std.HashMap Address ByteArray)
      (nameToAddr : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
      (nameToNamed : Std.HashMap Name Ixon.Named) (newNames : Array Name),
      let c0 : CompileEnv := { env, nameToNamed, nameToAddr, constants, blobs, totalBytes,
                               blocks, ungrounded, sharingLimits }
      let c1 := forIn (m := Id) xs c0 fun (name, proj, constMeta) cenv =>
        let projBytes := Ixon.ser proj
        let projAddr := Address.admissionHash projBytes
        let cenv := { cenv with
          totalBytes := cenv.totalBytes + projBytes.size
          constants := cenv.constants.insert projAddr projBytes
          nameToAddr := cenv.nameToAddr.insert name projAddr }
        let cenv := if !reclaimed.contains name then
          { cenv with nameToNamed := cenv.nameToNamed.insert name { addr := projAddr, constMeta } }
          else cenv
        pure (.yield cenv)
      let ns1 := forIn (m := Id) xs newNames fun (name, _, _) ns => pure (.yield (ns.push name))
      let res := forIn (m := Id) xs (totalBytes, constants, nameToAddr, nameToNamed, newNames)
        fun (name, proj, constMeta) (tb, cs, nta, ntn, ns) =>
          let projBytes := Ixon.ser proj
          let projAddr := Address.admissionHash projBytes
          let ntn := if !reclaimed.contains name then
            ntn.insert name { addr := projAddr, constMeta } else ntn
          pure (.yield (tb + projBytes.size, cs.insert projAddr projBytes, nta.insert name projAddr,
            ntn, ns.push name))
      (c1, ns1) =
        ({ env, nameToNamed := res.2.2.2.1, nameToAddr := res.2.2.1, constants := res.2.1, blobs,
           totalBytes := res.1, blocks, ungrounded, sharingLimits }, res.2.2.2.2) := by
  induction xs with
  | nil => intros; rfl
  | cons p rest ih =>
    intro totalBytes constants nameToAddr nameToNamed newNames
    rcases p with ⟨name, proj, constMeta⟩
    dsimp only
    rw [List.forIn_cons, List.forIn_cons, List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad]
    by_cases hr : (!reclaimed.contains name) = true
    · simp only [hr, ↓reduceIte]
      exact ih _ _ _ _ _
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _ _

private theorem mutsLoop_eq (reclaimed : Std.HashSet Ix.Compile.ExactKey.ExactName)
    (env : Ix.Environment) (nameToAddr : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
    (constants : Std.HashMap Address ByteArray) (blobs : Std.HashMap Address ByteArray)
    (totalBytes : Nat) (blocks : Std.HashMap Name (Array (Array Name)))
    (ungrounded : Std.HashMap Name String) (sharingLimits : Limits)
    (xs : List (Name × Ixon.Named)) :
    ∀ (nameToNamed : Std.HashMap Name Ixon.Named) (newNames : Array Name),
      let c0 : CompileEnv := { env, nameToNamed, nameToAddr, constants, blobs, totalBytes,
                               blocks, ungrounded, sharingLimits }
      let c1 := forIn (m := Id) xs c0 fun (n, named) cenv =>
        if !reclaimed.contains n then
          pure (.yield { cenv with nameToNamed := cenv.nameToNamed.insert n named })
        else pure (.yield cenv)
      let ns1 := forIn (m := Id) xs newNames fun (n, _) ns => pure (.yield (ns.push n))
      let res := forIn (m := Id) xs (nameToNamed, newNames) fun (n, named) (ntn, ns) =>
        let ntn := if !reclaimed.contains n then ntn.insert n named else ntn
        pure (.yield (ntn, ns.push n))
      (c1, ns1) =
        ({ env, nameToNamed := res.1, nameToAddr, constants, blobs, totalBytes,
           blocks, ungrounded, sharingLimits }, res.2) := by
  induction xs with
  | nil => intros; rfl
  | cons p rest ih =>
    intro nameToNamed newNames
    rcases p with ⟨n, named⟩
    dsimp only
    rw [List.forIn_cons, List.forIn_cons, List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad]
    by_cases hr : (!reclaimed.contains n) = true
    · simp only [hr, ↓reduceIte]
      exact ih _ _
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _

private theorem classInner_eq (classNames : Array (Array Name))
    (env : Ix.Environment) (nameToNamed : Std.HashMap Name Ixon.Named)
    (nameToAddr : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
    (constants : Std.HashMap Address ByteArray) (blobs : Std.HashMap Address ByteArray)
    (totalBytes : Nat) (ungrounded : Std.HashMap Name String) (sharingLimits : Limits)
    (xs : List Name) :
    ∀ (blocks : Std.HashMap Name (Array (Array Name))),
      let c0 : CompileEnv := { env, nameToNamed, nameToAddr, constants, blobs, totalBytes,
                               blocks, ungrounded, sharingLimits }
      forIn (m := Id) xs c0 (fun n cenv => pure (.yield { cenv with blocks := cenv.blocks.insert n classNames })) =
        { env, nameToNamed, nameToAddr, constants, blobs, totalBytes,
          blocks := forIn (m := Id) xs blocks (fun n b => pure (.yield (b.insert n classNames))),
          ungrounded, sharingLimits } := by
  induction xs with
  | nil => intro blocks; rfl
  | cons x rest ih =>
    intro blocks
    dsimp only
    rw [List.forIn_cons, List.forIn_cons]
    exact ih (blocks.insert x classNames)

private theorem classOuter_eq (classNames : Array (Array Name))
    (env : Ix.Environment) (nameToNamed : Std.HashMap Name Ixon.Named)
    (nameToAddr : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
    (constants : Std.HashMap Address ByteArray) (blobs : Std.HashMap Address ByteArray)
    (totalBytes : Nat) (ungrounded : Std.HashMap Name String) (sharingLimits : Limits)
    (xss : List (Array Name)) :
    ∀ (blocks : Std.HashMap Name (Array (Array Name))),
      let c0 : CompileEnv := { env, nameToNamed, nameToAddr, constants, blobs, totalBytes,
                               blocks, ungrounded, sharingLimits }
      forIn (m := Id) xss c0 (fun cls cenv =>
        pure (.yield (forIn (m := Id) cls cenv fun n c => pure (.yield { c with blocks := c.blocks.insert n classNames })))) =
        { env, nameToNamed, nameToAddr, constants, blobs, totalBytes,
          blocks := forIn (m := Id) xss blocks (fun cls b =>
            pure (.yield (forIn (m := Id) cls b fun n b => pure (.yield (b.insert n classNames))))),
          ungrounded, sharingLimits } := by
  induction xss with
  | nil => intro blocks; rfl
  | cons cls rest ih =>
    intro blocks
    dsimp only
    rw [List.forIn_cons, List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad]
    have hci := classInner_eq classNames env nameToNamed nameToAddr constants blobs totalBytes
      ungrounded sharingLimits cls.toList blocks
    dsimp only [Pure.pure] at hci
    rw [← Array.forIn_toList (xs := cls), ← Array.forIn_toList (xs := cls), hci]
    exact ih _

private theorem reclaimedNames_singleton_contains (cenv : CompileEnv) (lo : Name)
    (result : BlockResult) (hemp : result.projections.isEmpty = true) :
    (reclaimedNames cenv lo result).contains lo = cenv.nameToAddr.contains lo := by
  unfold reclaimedNames
  simp only [hemp, ↓reduceIte, Id.run]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  cases hc : cenv.nameToAddr.contains lo with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Std.HashSet.contains_empty
  | true =>
    simp only [↓reduceIte]
    exact Std.HashSet.contains_insert_self

private theorem mergeBlockFast_eq (cenv : CompileEnv) (blockNames : Std.HashMap Address Ix.Name)
    (defHints : Std.HashMap Name Lean.ReducibilityHints) (lo : Name)
    (result : BlockResult) (cache : BlockState) :
    let acc' := mergeCompiledBlock { cenv, blockNames, defHints } lo result cache
    let newNames := Id.run do
      let mut ns : Array Name := #[]
      if result.projections.isEmpty then
        ns := ns.push lo
      else
        for (name, _, _) in result.projections do
          ns := ns.push name
      for (n, _) in cache.mutsNamed do
        ns := ns.push n
      return ns
    (acc', newNames, false) =
      mergeBlockFast cenv blockNames defHints lo result cache
        (cache.blockBlobs.fold (fun m k v => m.insert k v) cenv.blobs) := by
  rcases cenv with ⟨env, nameToNamed, nameToAddr, constants, blobs, totalBytes, ungrounded,
    blocks, sharingLimits⟩
  let cenv0 : CompileEnv := CompileEnv.mk env nameToNamed nameToAddr constants blobs totalBytes
    ungrounded blocks sharingLimits
  unfold mergeCompiledBlock mergeBlockFast
  dsimp only [Id.run]
  have hbnames := fold_blockNames_eq cache blockNames
  have hclass : ∀ (ntn : Std.HashMap Name Ixon.Named)
      (nta : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
      (cs : Std.HashMap Address ByteArray) (bl : Std.HashMap Address ByteArray)
      (tb : Nat),
      let c0 : CompileEnv := CompileEnv.mk env ntn nta cs bl tb ungrounded blocks sharingLimits
      (if !result.classNames.isEmpty then
        forIn (m := Id) result.classNames c0 fun cls c =>
          pure (.yield (forIn (m := Id) cls c fun n c =>
            pure (.yield { c with blocks := c.blocks.insert n result.classNames })))
      else c0) =
      CompileEnv.mk env ntn nta cs bl tb ungrounded
        (if result.classNames.isEmpty then blocks
         else forIn (m := Id) result.classNames blocks fun cls b =>
           pure (.yield (forIn (m := Id) cls b fun n b =>
             pure (.yield (b.insert n result.classNames)))))
        sharingLimits := by
    intro ntn nta cs bl tb
    cases hce : result.classNames.isEmpty with
    | true => simp
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [← Array.forIn_toList, ← Array.forIn_toList]
      exact classOuter_eq result.classNames env ntn nta cs bl tb ungrounded sharingLimits
        result.classNames.toList blocks
  have hmutsArr : ∀ (rec : Std.HashSet Ix.Compile.ExactKey.ExactName)
      (nta : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
      (cs : Std.HashMap Address ByteArray) (bl : Std.HashMap Address ByteArray)
      (tb : Nat) (ntn : Std.HashMap Name Ixon.Named) (ns : Array Name),
      let c0 : CompileEnv := CompileEnv.mk env ntn nta cs bl tb ungrounded blocks sharingLimits
      let c1 := forIn (m := Id) cache.mutsNamed c0 fun x cenv =>
        if !rec.contains x.1 then ForInStep.yield { cenv with nameToNamed := cenv.nameToNamed.insert x.1 x.2 }
        else ForInStep.yield cenv
      let ns1 := forIn (m := Id) cache.mutsNamed ns fun x ns => ForInStep.yield (ns.push x.1)
      let res := forIn (m := Id) cache.mutsNamed (ntn, ns) fun x s =>
        if !rec.contains x.1 then ForInStep.yield (s.1.insert x.1 x.2, s.2.push x.1)
        else ForInStep.yield (s.1, s.2.push x.1)
      (c1, ns1) = (CompileEnv.mk env res.1 nta cs bl tb ungrounded blocks sharingLimits, res.2) := by
    intro rec nta cs bl tb ntn ns
    dsimp only
    rw [← Array.forIn_toList, ← Array.forIn_toList, ← Array.forIn_toList]
    have hm := mutsLoop_eq rec env nta cs bl tb blocks ungrounded sharingLimits cache.mutsNamed.toList ntn ns
    dsimp only [Pure.pure] at hm
    have hfun : (fun (x : Name × Ixon.Named) (s : Std.HashMap Name Ixon.Named × Array Name) =>
        ForInStep.yield (if !rec.contains x.1 then s.1.insert x.1 x.2 else s.1, s.2.push x.1)) =
        (fun x s =>
          if !rec.contains x.1 then ForInStep.yield (s.1.insert x.1 x.2, s.2.push x.1)
          else ForInStep.yield (s.1, s.2.push x.1)) := by
      funext x s; cases (!rec.contains x.1) <;> rfl
    rw [hfun] at hm
    exact hm
  have hprojArr : ∀ (rec : Std.HashSet Ix.Compile.ExactKey.ExactName)
      (bl : Std.HashMap Address ByteArray) (tb : Nat)
      (cs : Std.HashMap Address ByteArray)
      (nta : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
      (ntn : Std.HashMap Name Ixon.Named) (ns : Array Name),
      let c0 : CompileEnv := CompileEnv.mk env ntn nta cs bl tb ungrounded blocks sharingLimits
      let c1 := forIn (m := Id) result.projections c0 fun x cenv =>
        if !rec.contains x.1 then
          ForInStep.yield { cenv with
            totalBytes := cenv.totalBytes + (Ixon.ser x.2.1).size
            constants := cenv.constants.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1)
            nameToAddr := cenv.nameToAddr.insert x.1 (Address.admissionHash (Ixon.ser x.2.1))
            nameToNamed := cenv.nameToNamed.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 } }
        else
          ForInStep.yield { cenv with
            totalBytes := cenv.totalBytes + (Ixon.ser x.2.1).size
            constants := cenv.constants.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1)
            nameToAddr := cenv.nameToAddr.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)) }
      let ns1 := forIn (m := Id) result.projections ns fun x ns => ForInStep.yield (ns.push x.1)
      let res := forIn (m := Id) result.projections (tb, cs, nta, ntn, ns) fun x s =>
        if !rec.contains x.1 then
          ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
            s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
            s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
            s.2.2.2.1.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 },
            s.2.2.2.2.push x.1)
        else
          ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
            s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
            s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
            s.2.2.2.1, s.2.2.2.2.push x.1)
      (c1, ns1) = (CompileEnv.mk env res.2.2.2.1 res.2.2.1 res.2.1 bl res.1 ungrounded blocks sharingLimits,
        res.2.2.2.2) := by
    intro rec bl tb cs nta ntn ns
    dsimp only
    rw [← Array.forIn_toList, ← Array.forIn_toList, ← Array.forIn_toList]
    have hp := projLoop_eq rec env bl blocks ungrounded sharingLimits result.projections.toList tb cs nta ntn ns
    dsimp only [Pure.pure] at hp
    have hfun1 : (fun (x : Name × Ixon.Constant × Ixon.ConstantMeta) (cenv : CompileEnv) =>
        ForInStep.yield (if !rec.contains x.1 then
          { cenv with
            totalBytes := cenv.totalBytes + (Ixon.ser x.2.1).size
            constants := cenv.constants.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1)
            nameToAddr := cenv.nameToAddr.insert x.1 (Address.admissionHash (Ixon.ser x.2.1))
            nameToNamed := cenv.nameToNamed.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 } }
        else
          { cenv with
            totalBytes := cenv.totalBytes + (Ixon.ser x.2.1).size
            constants := cenv.constants.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1)
            nameToAddr := cenv.nameToAddr.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)) })) =
        (fun x cenv =>
          if !rec.contains x.1 then
            ForInStep.yield { cenv with
              totalBytes := cenv.totalBytes + (Ixon.ser x.2.1).size
              constants := cenv.constants.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1)
              nameToAddr := cenv.nameToAddr.insert x.1 (Address.admissionHash (Ixon.ser x.2.1))
              nameToNamed := cenv.nameToNamed.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 } }
          else
            ForInStep.yield { cenv with
              totalBytes := cenv.totalBytes + (Ixon.ser x.2.1).size
              constants := cenv.constants.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1)
              nameToAddr := cenv.nameToAddr.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)) }) := by
      funext x cenv; cases (!rec.contains x.1) <;> rfl
    have hfun2 : (fun (x : Name × Ixon.Constant × Ixon.ConstantMeta)
        (s : Nat × Std.HashMap Address ByteArray × Std.HashMap Ix.Compile.ExactKey.ExactName Address ×
          Std.HashMap Name Ixon.Named × Array Name) =>
        ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
          s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
          s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
          (if !rec.contains x.1 then
            s.2.2.2.1.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 }
          else s.2.2.2.1),
          s.2.2.2.2.push x.1)) =
        (fun x s =>
          if !rec.contains x.1 then
            ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
              s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
              s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
              s.2.2.2.1.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 },
              s.2.2.2.2.push x.1)
          else
            ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
              s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
              s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
              s.2.2.2.1, s.2.2.2.2.push x.1)) := by
      funext x s; cases (!rec.contains x.1) <;> rfl
    rw [hfun1, hfun2] at hp
    exact hp
  have finishCase : ∀ (ntn : Std.HashMap Name Ixon.Named)
      (nta : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
      (cs : Std.HashMap Address ByteArray) (bl : Std.HashMap Address ByteArray)
      (tb : Nat) (ns : Array Name),
      let c0 : CompileEnv := CompileEnv.mk env ntn nta cs bl tb ungrounded blocks sharingLimits
      let cL := if !result.classNames.isEmpty then
          forIn (m := Id) result.classNames c0 fun cls c =>
            pure (.yield (forIn (m := Id) cls c fun n c =>
              pure (.yield { c with blocks := c.blocks.insert n result.classNames })))
        else c0
      let bR := if result.classNames.isEmpty then blocks
        else forIn (m := Id) result.classNames blocks fun cls b =>
          pure (.yield (forIn (m := Id) cls b fun n b =>
            pure (.yield (b.insert n result.classNames))))
      (DriverAcc.mk cL
        (cache.blockNames.fold (fun m k v => m.insert k v) blockNames)
        (cache.defHints.fold (fun m k v => m.insert k v) defHints), ns, false) =
      (DriverAcc.mk (CompileEnv.mk env ntn nta cs bl tb ungrounded bR sharingLimits)
        (cache.blockNames.fold (init := blockNames) fun m k v =>
          match m.get? k with
          | some old => if Ix.Compile.ExactKey.nameEq old v then m else m.insert k v
          | none => m.insert k v)
        (cache.defHints.fold (fun m k v => m.insert k v) defHints), ns, false) := by
    intro ntn nta cs bl tb ns
    have hc := hclass ntn nta cs bl tb
    refine Prod.ext ?_ rfl
    exact (congrArg (fun x => DriverAcc.mk x _ _) hc).trans
      (congrArg (fun b => DriverAcc.mk _ b _) hbnames.symm)
  cases hpe : result.projections.isEmpty with
  | true =>
    cases hme : cache.mutsNamed.isEmpty with
    | true =>
      have hmnil : cache.mutsNamed = #[] :=
        Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using hme)
      have hlr := reclaimedNames_singleton_contains cenv0 lo result hpe
      simp only [Bool.and_self, ↓reduceIte, hmnil]
      have hforNil : ∀ {σ : Type} (s : σ) (f : Name × Ixon.Named → σ → Id (ForInStep σ)),
          forIn (m := Id) (#[] : Array (Name × Ixon.Named)) s f = s := fun _ _ => rfl
      dsimp only [Bind.bind, Pure.pure]
      have hlr' : (reclaimedNames cenv0 lo result).contains lo = nameToAddr.contains lo := hlr
      have hpush : (#[] : Array Name).push lo = #[lo] := rfl
      cases hlo : nameToAddr.contains lo with
      | false =>
        have hloL : (reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
            totalBytes ungrounded blocks sharingLimits) lo result).contains lo = false :=
          hlr'.trans hlo
        have hgoal := finishCase
          (nameToNamed.insert lo { addr := result.blockAddr, constMeta := result.blockMeta })
          (nameToAddr.insert lo result.blockAddr)
          (constants.insert result.blockAddr result.blockBytes)
          (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
          (totalBytes + result.blockBytes.size) #[lo]
        cases hce : result.classNames.isEmpty <;> (
          simp only [hloL, hce, hpush, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hforNil, Pure.pure] at hgoal ⊢
          exact hgoal)
      | true =>
        have hloL : (reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
            totalBytes ungrounded blocks sharingLimits) lo result).contains lo = true :=
          hlr'.trans hlo
        have hgoal := finishCase nameToNamed
          (nameToAddr.insert lo result.blockAddr)
          (constants.insert result.blockAddr result.blockBytes)
          (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
          (totalBytes + result.blockBytes.size) #[lo]
        cases hce : result.classNames.isEmpty <;> (
          simp only [hloL, hce, hpush, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hforNil, Pure.pure] at hgoal ⊢
          exact hgoal)
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
      have hpush : (#[] : Array Name).push lo = #[lo] := rfl
      cases hlo : (reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
          totalBytes ungrounded blocks sharingLimits) lo result).contains lo with
      | false =>
        have hml := hmutsArr (reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
            totalBytes ungrounded blocks sharingLimits) lo result)
          (nameToAddr.insert lo result.blockAddr)
          (constants.insert result.blockAddr result.blockBytes)
          (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
          (totalBytes + result.blockBytes.size)
          (nameToNamed.insert lo { addr := result.blockAddr, constMeta := result.blockMeta }) #[lo]
        have hml1 := congrArg Prod.fst hml
        have hml2 := congrArg Prod.snd hml
        dsimp only at hml1 hml2
        let res := forIn (m := Id) cache.mutsNamed
          (nameToNamed.insert lo { addr := result.blockAddr, constMeta := result.blockMeta }, #[lo])
          fun x s =>
            if !(reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
                totalBytes ungrounded blocks sharingLimits) lo result).contains x.1 then
              ForInStep.yield (s.1.insert x.1 x.2, s.2.push x.1)
            else ForInStep.yield (s.1, s.2.push x.1)
        have hgoal := finishCase res.1 (nameToAddr.insert lo result.blockAddr)
          (constants.insert result.blockAddr result.blockBytes)
          (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
          (totalBytes + result.blockBytes.size) res.2
        cases hce : result.classNames.isEmpty <;> (
          simp only [hce, hpush, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Pure.pure, hml1, hml2, res] at hgoal ⊢
          exact hgoal)
      | true =>
        have hml := hmutsArr (reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
            totalBytes ungrounded blocks sharingLimits) lo result)
          (nameToAddr.insert lo result.blockAddr)
          (constants.insert result.blockAddr result.blockBytes)
          (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
          (totalBytes + result.blockBytes.size) nameToNamed #[lo]
        have hml1 := congrArg Prod.fst hml
        have hml2 := congrArg Prod.snd hml
        dsimp only at hml1 hml2
        let res := forIn (m := Id) cache.mutsNamed (nameToNamed, #[lo])
          fun x s =>
            if !(reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
                totalBytes ungrounded blocks sharingLimits) lo result).contains x.1 then
              ForInStep.yield (s.1.insert x.1 x.2, s.2.push x.1)
            else ForInStep.yield (s.1, s.2.push x.1)
        have hgoal := finishCase res.1 (nameToAddr.insert lo result.blockAddr)
          (constants.insert result.blockAddr result.blockBytes)
          (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
          (totalBytes + result.blockBytes.size) res.2
        cases hce : result.classNames.isEmpty <;> (
          simp only [hce, hpush, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Pure.pure, hml1, hml2, res] at hgoal ⊢
          exact hgoal)
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    have hmk : Array.mkEmpty (α := Name) (result.projections.size + cache.mutsNamed.size) = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    let rec0 := reclaimedNames (CompileEnv.mk env nameToNamed nameToAddr constants blobs
      totalBytes ungrounded blocks sharingLimits) lo result
    have hpl := hprojArr rec0
      (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs)
      (totalBytes + result.blockBytes.size)
      (constants.insert result.blockAddr result.blockBytes)
      nameToAddr nameToNamed #[]
    have hpl1 := congrArg Prod.fst hpl
    have hpl2 := congrArg Prod.snd hpl
    dsimp only at hpl1 hpl2
    let pres := forIn (m := Id) result.projections
      (totalBytes + result.blockBytes.size, constants.insert result.blockAddr result.blockBytes,
        nameToAddr, nameToNamed, (#[] : Array Name))
      fun x s =>
        if !rec0.contains x.1 then
          ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
            s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
            s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
            s.2.2.2.1.insert x.1 { addr := Address.admissionHash (Ixon.ser x.2.1), constMeta := x.2.2 },
            s.2.2.2.2.push x.1)
        else
          ForInStep.yield (s.1 + (Ixon.ser x.2.1).size,
            s.2.1.insert (Address.admissionHash (Ixon.ser x.2.1)) (Ixon.ser x.2.1),
            s.2.2.1.insert x.1 (Address.admissionHash (Ixon.ser x.2.1)),
            s.2.2.2.1, s.2.2.2.2.push x.1)
    cases hme : cache.mutsNamed.isEmpty with
    | true =>
      have hmnil : cache.mutsNamed = #[] :=
        Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using hme)
      have hforNil : ∀ {σ : Type} (s : σ) (f : Name × Ixon.Named → σ → Id (ForInStep σ)),
          forIn (m := Id) (#[] : Array (Name × Ixon.Named)) s f = s := fun _ _ => rfl
      have hgoal := finishCase pres.2.2.2.1 pres.2.2.1 pres.2.1
        (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs) pres.1 pres.2.2.2.2
      cases hce : result.classNames.isEmpty <;> (
        simp only [hce, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hmnil,
          hpl1, hpl2, hforNil, Pure.pure, pres, rec0] at hgoal ⊢
        exact hgoal)
    | false =>
      have hml := hmutsArr rec0 pres.2.2.1 pres.2.1
        (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs) pres.1 pres.2.2.2.1 pres.2.2.2.2
      have hml1 := congrArg Prod.fst hml
      have hml2 := congrArg Prod.snd hml
      dsimp only at hml1 hml2
      let mres := forIn (m := Id) cache.mutsNamed (pres.2.2.2.1, pres.2.2.2.2)
        fun x s =>
          if !rec0.contains x.1 then ForInStep.yield (s.1.insert x.1 x.2, s.2.push x.1)
          else ForInStep.yield (s.1, s.2.push x.1)
      have hgoal := finishCase mres.1 pres.2.2.1 pres.2.1
        (cache.blockBlobs.fold (fun m k v => m.insert k v) blobs) pres.1 mres.2
      cases hce : result.classNames.isEmpty <;> (
        simp only [hce, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, hmk,
          hpl1, hpl2, hml1, hml2, Pure.pure, mres, pres, rec0] at hgoal ⊢
        exact hgoal)

@[csimp] theorem applyAuxBlockOutcome_eq_fast :
    @applyAuxBlockOutcome = @applyAuxBlockOutcomeFast := by
  funext acc lo all outcome
  rcases acc with ⟨cenv, blockNames, defHints⟩
  unfold applyAuxBlockOutcome applyAuxBlockOutcomeFast
  cases outcome with
  | failed msg =>
    simp only [Id.run, Bind.bind, Pure.pure]
    rw [← Array.forIn_toList, ← Array.forIn_toList, recordFailure_forIn_eq]
  | compiled result cache =>
    dsimp only
    unfold checkCompiledBlock checkBlockContent checkBlobContent
    rw [← checkBlockClaimsFast_eq cenv lo result]
    cases hclaims : checkBlockClaimsFast cenv lo result with
    | error e =>
      simp only [Id.run, Bind.bind, Pure.pure, Except.bind]
      rw [← Array.forIn_toList, ← Array.forIn_toList, recordFailure_forIn_eq]
    | ok u =>
      cases u
      simp only [Bind.bind, Except.bind]
      rw [← checkRecordWritesFast_eq cenv result]
      cases hrec : checkRecordWritesFast cenv result with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Id.run, Pure.pure]
        rw [← Array.forIn_toList, ← Array.forIn_toList, recordFailure_forIn_eq]
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [checkBlobContent_eq_all]
        have hbfst : (cache.blockBlobs.fold (init := (true, #[])) (blobStep cenv.blobs)).1 =
            cache.blockBlobs.toList.all (fun p => contentMatches cenv.blobs p.1 p.2) := by
          rw [Std.HashMap.fold_eq_foldl_toList]
          exact foldl_blobStep_fst cenv.blobs cache.blockBlobs.toList #[]
        rw [← hbfst]
        cases hbok : (cache.blockBlobs.fold (init := (true, #[])) (blobStep cenv.blobs)).1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Id.run, Pure.pure]
          rw [← Array.forIn_toList, ← Array.forIn_toList, recordFailure_forIn_eq]
        | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          have hblobs :
              (if (cache.blockBlobs.fold (init := (true, #[])) (blobStep cenv.blobs)).2.isEmpty then
                cenv.blobs
              else
                (cache.blockBlobs.fold (init := (true, #[])) (blobStep cenv.blobs)).2.foldl
                  (fun m (k, v) => m.insert k v) cenv.blobs) =
              cache.blockBlobs.fold (fun m k v => m.insert k v) cenv.blobs := by
            have hfold : (cache.blockBlobs.fold (init := (true, #[])) (blobStep cenv.blobs)).2.foldl
                (fun m p => m.insert p.1 p.2) cenv.blobs =
                cache.blockBlobs.fold (fun m k v => m.insert k v) cenv.blobs := by
              rw [Std.HashMap.fold_eq_foldl_toList, Std.HashMap.fold_eq_foldl_toList]
              have hbok' : (cache.blockBlobs.toList.foldl (fun st p => blobStep cenv.blobs st p.1 p.2)
                  (true, #[])).1 = true := by
                rwa [← Std.HashMap.fold_eq_foldl_toList]
              have hm := foldl_blobStep_merge cenv.blobs cache.blockBlobs.toList #[] cenv.blobs
                Std.HashMap.distinct_keys_toList (by intro q hq; simp at hq) (fun _ _ _ h => h) hbok'
              rw [Array.foldl_empty] at hm
              exact hm
            split
            · rename_i hemp
              rw [← hfold, fold_array_empty _ _ _ hemp]
            · exact hfold
          rw [hblobs]
          have hmb : mergeBlockFast { cenv with blobs := {} } blockNames defHints lo result cache
              (cache.blockBlobs.fold (fun m k v => m.insert k v) cenv.blobs) =
              mergeBlockFast cenv blockNames defHints lo result cache
              (cache.blockBlobs.fold (fun m k v => m.insert k v) cenv.blobs) := by
            rcases cenv with ⟨_, _, _, _, _, _, _, _, _⟩
            rfl
          rw [hmb]
          have hm := mergeBlockFast_eq cenv blockNames defHints lo result cache
          cases hpe : result.projections.isEmpty <;>
            simpa [hpe, Id.run, Bind.bind, Pure.pure] using hm

/-! ## The wave fold: the one driver

`compileEnvFold` is the driver of the pure compiler (`Ix.Cert.compile`)
and the parallel schedule: the same function, so the
parallel schedule equals the pure one by definition.

**Waves.** A wave is the set of blocks not yet compiled whose scheduling
dependencies are all ready under the one readiness rule
(`auxDependencyReady`) against the state the previous wave left. Every block
of a wave computes its outcome (`auxBlockOutcome`) against that same state,
the wave's snapshot; the outcomes are applied (`applyAuxBlockOutcome`) in the
order of the blocks' canonical keys (`blockKey`, `Ix.nameCompare`), and the
wave's members settle. The fold stops when every block has settled; a wave
with no ready block is an error.

**Parallelism.** A wave's blocks, in key order, are split into at most
`width` contiguous chunks, each computed on a task of its own (`Task.spawn`,
the task pool). The value does not depend on the split or on `width`:
`(Task.spawn f).get = f ()` by definition, and the outcomes are applied in key
order whatever the chunks. `width` bounds how many blocks compile at once
(the IO pipeline passes its `--workers`, which bounds memory on whole-Mathlib
runs; `Ix.Cert.compile` takes `foldWaveTasks`, leaving the pool to balance).
Outcomes are taken in chunk order, so a chunk is applied as soon as the
chunks before it have finished, while later chunks still run.

**Readiness** is counted, not rescanned: each block counts its source-owned
dependencies not yet settled; a settling block releases the blocks waiting on
its members. A block whose count reaches zero is checked against the whole
rule (`auxDependencyReady`, which also covers dependencies no block owns:
those must resolve in the current state); one that fails the check is checked
again at the next wave. So a wave is exactly the set the rule selects: a
block with an unsettled source-owned dependency is not ready under the rule.

**Dependencies.** A block's scheduling dependencies are its condensation
references (`Ix.CondensedBlocks.blockRefs`): a block compiles Lean's own
declarations, which reference nothing outside them. -/

/-- The fold's schedule, fixed before the first wave. -/
structure FoldSchedule where
  /-- Each block's scheduling dependencies (its condensation references), by
      representative. -/
  deps : Std.HashMap Name (Set Name)
  /-- For each source-owned name, the blocks (representatives) depending on it. -/
  waiters : Std.HashMap Name (Array Name)
  /-- Each block's number of source-owned scheduling dependencies. -/
  sourceDeps : Std.HashMap Name Nat

/-- The schedule of a condensation: each block depends on its condensation
    references. The waiter lists are built by taking each list out of the
    map before pushing to it, so that it is never copied (`insert d ((getD d
    #[]).push lo)` copied the list every time). -/
def FoldSchedule.of (blocks : Ix.CondensedBlocks) : FoldSchedule := Id.run do
  let mut deps : Std.HashMap Name (Set Name) := {}
  let mut waiters : Std.HashMap Name (Array Name) := {}
  let mut sourceDeps : Std.HashMap Name Nat := {}
  for (rep, _) in blocks.blocks do
    let ds := (blocks.blockRefs.get? rep).getD {}
    deps := deps.insert rep ds
    let mut k := 0
    for d in ds do
      if blocks.lowLinks.contains d then
        k := k + 1
        let ws := waiters.getD d #[]
        waiters := waiters.erase d
        waiters := waiters.insert d (ws.push rep)
    sourceDeps := sourceDeps.insert rep k
  return { deps, waiters, sourceDeps }

/-- The fold's state between waves. -/
structure FoldState where
  /-- The accumulated driver state. -/
  acc : DriverAcc
  /-- The members of every block that has completed, successfully or not
      (`auxDependencyReady`'s `settled`). -/
  settled : Set Name := {}
  /-- Per block not yet ready-checked: its source-owned dependencies not yet
      settled (absent once zero). -/
  unmet : Std.HashMap Name Nat := {}
  /-- The blocks to check at the next wave: every source-owned dependency
      settled, not yet compiled. -/
  candidates : Array Name := #[]
  /-- Blocks not yet compiled. -/
  remaining : Nat := 0
  /-- Waves so far. -/
  waves : Nat := 0

/-- The state before the first wave. -/
def FoldState.init (cenv : CompileEnv) (blocks : Ix.CondensedBlocks)
    (sched : FoldSchedule) : FoldState := Id.run do
  let mut unmet : Std.HashMap Name Nat := {}
  let mut candidates : Array Name := #[]
  for (rep, _) in blocks.blocks do
    let k := (sched.sourceDeps.get? rep).getD 0
    if k == 0 then candidates := candidates.push rep else unmet := unmet.insert rep k
  return { acc := { cenv }, unmet, candidates,
           remaining := blocks.blocks.size }

/-- The default `width` (`Ix.Cert.compile`'s): at most this many tasks per
    wave. The value of the fold does not depend on it; it bounds the tasks a
    wave spawns while leaving the task pool (`LEAN_NUM_THREADS`, else one
    worker per core) enough of them to balance blocks of very different
    sizes. -/
def foldWaveTasks : Nat := 256

/-- A wave's outcomes, as at most `width` tasks over contiguous chunks of
    `ready` (in key order), each block compiled under its canonical key
    against `snapshot`. Flattened, the chunks' values are `ready.map` of
    `auxBlockOutcome`, whatever `width`. -/
def waveTasks (width : Nat) (snapshot : CompileEnv) (ready : Array (Name × Name × Set Name)) :
    Array (Task (Array (Name × Set Name × AuxBlockOutcome))) :=
  let n := ready.size
  let width := max 1 width
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  (Array.range chunks).map fun c => Task.spawn fun _ =>
    (ready.extract (c * size) ((c + 1) * size)).map fun (key, _, all) =>
      (key, all, auxBlockOutcome snapshot key all)

namespace WorkerSnapshot

open Ix.Compile.WorkerContext
open scoped Ix.Compile.WorkerContext

theorem Stable.forIn_set (items : Ix.Set Ix.Name) (initial : α)
    (body : Ix.Name → α → CompileM (ForInStep α)) (stable : ∀ item acc, Stable (body item acc)) :
    Stable (forIn items initial body) := by
  rw [Std.HashSet.forIn_eq_forIn_toList]
  exact Stable.forIn_list items.toList initial body stable

theorem registerMutsEntry_stable (sources : List Ix.MutConst) (address : Address) :
    Stable (registerMutsEntry sources address) := by
  unfold registerMutsEntry
  finish_steps

theorem compileBlock_stable (name : Ix.Name) (all : Ix.Set Ix.Name) : Stable (compileBlock name all) := by
  unfold compileBlock
  with_reducible repeat' first
    | exact compileConstantInfo_stable _
    | exact compileMutualBlock_stable _
    | exact registerMutsEntry_stable _ _
    | exact mkIndc_stable _
    | refine Stable.forIn_set _ _ _ (fun _ _ => ?_)
    | finish_step

/-- A block's successful result or complete refusal depends only on its four
global inputs, independently of the driver's accumulated output maps. -/
theorem runBlock_same (left right : CompileEnv) (same : SameReads left right)
    (all : Ix.Set Ix.Name) (name : Ix.Name) : runBlock left all name = runBlock right all name := by
  have runs := compileBlock_stable name all left right same
    { all, current := name, mutCtx := default, univCtx := [] } {}
  have run_eq (action : CompileM BlockResult) (env : CompileEnv) (block : BlockEnv) (state : BlockState) :
      CompileM.run env block state action =
        match Ix.Compile.WorkerContext.run action (env, block) state with
        | (.ok value, after) => .ok (value, after)
        | (.error error, _) => .error error := by
    simp only [CompileM.run, Ix.Compile.WorkerContext.run, ReaderT.run, ExceptT.run, StateT.run]
    cases action (env, block) state with
    | mk outcome after => cases outcome <;> rfl
  have compiled : CompileM.run left
      { all, current := name, mutCtx := default, univCtx := [] } {} (compileBlock name all) =
      CompileM.run right
      { all, current := name, mutCtx := default, univCtx := [] } {} (compileBlock name all) := by
    rw [run_eq, run_eq, runs]
  unfold runBlock
  dsimp only
  rw [compiled]

theorem outcome_projected (snapshot : CompileEnv) (name : Ix.Name) (all : Ix.Set Ix.Name) :
    auxBlockOutcome (project snapshot) name all = auxBlockOutcome snapshot name all := by
  unfold auxBlockOutcome
  rw [← runBlock_same snapshot (project snapshot) (project_same snapshot)]

end WorkerSnapshot

/-- Project the snapshot before spawning any task. Workers keep their exact
input fields while output-only maps stay outside every task closure. Chunk
partitioning and the scheduler's application order are unchanged. -/
@[expose] def waveTasksProjected (width : Nat) (snapshot : CompileEnv)
    (ready : Array (Name × Name × Set Name)) :
    Array (Task (Array (Name × Set Name × AuxBlockOutcome))) :=
  let snapshot := Ix.Compile.WorkerContext.project snapshot
  let n := ready.size
  let width := max 1 width
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  (Array.range chunks).map fun c => Task.spawn fun _ =>
    (ready.extract (c * size) ((c + 1) * size)).map fun (key, _, all) =>
      (key, all, auxBlockOutcome snapshot key all)

@[csimp] theorem waveTasks_eq_projected : @waveTasks = @waveTasksProjected := by
  funext width snapshot ready
  simp only [waveTasks, waveTasksProjected, WorkerSnapshot.outcome_projected]

/-- One wave. -/
def foldWave (blocks : Ix.CondensedBlocks) (sched : FoldSchedule) (width : Nat)
    (dbg : Bool) (st : FoldState) : Except String FoldState := Id.run do
  let { acc, settled, unmet, candidates, remaining, waves } := st
  let sourceOwned := blocks.lowLinks.contains
  -- 1. The ready blocks: the candidates the one readiness rule admits.
  let mut ready : Array (Name × Name × Set Name) := #[]
  let mut parked : Array Name := #[]
  for rep in candidates do
    let some all := blocks.blocks.get? rep
      | return .error s!"wave driver: block {rep.pretty} is not in the condensation"
    let deps := (sched.deps.get? rep).getD {}
    let depsOk := Id.run do
      for d in deps do
        if !auxDependencyReady sourceOwned acc.cenv settled d then return false
      return true
    if depsOk then ready := ready.push (blockKey rep all, rep, all)
    else parked := parked.push rep
  if ready.isEmpty then
    return .error s!"Circular dependency detected: {remaining} blocks remaining but none ready"
  ready := ready.qsort fun a b => Ix.nameCompare a.1 b.1 == .lt
  if dbg then
    dbg_trace s!"  [compile-lean] wave {waves + 1}: {ready.size} blocks ready, \
{remaining - ready.size} after it"
    pure ()
  -- 2. The outcomes against the wave's snapshot, on tasks; 3. applied in key
  -- order, each chunk as soon as the chunks before it are done.
  let tasks := waveTasks width acc.cenv ready
  let mut acc := acc
  for t in tasks do
    for (key, all, outcome) in t.get do
      acc := (applyAuxBlockOutcome acc key all outcome).1
  -- 4. The wave's members settle; the blocks waiting on them are released.
  let mut settled := settled
  let mut unmet := unmet
  let mut next := parked
  for (_, _, all) in ready do
    for m in all do
      settled := settled.insert m
  for (_, _, all) in ready do
    for m in all do
      for w in (sched.waiters.get? m).getD #[] do
        match unmet.get? w with
        | some 1 =>
          unmet := unmet.erase w
          next := next.push w
        | some k => unmet := unmet.insert w (k - 1)
        | none => pure ()
  return .ok { acc, settled, unmet, candidates := next,
               remaining := remaining - ready.size, waves := waves + 1 }

/-- The waves, at most `fuel` of them (every wave compiles at least one block). -/
def foldWaves (blocks : Ix.CondensedBlocks) (sched : FoldSchedule) (width : Nat)
    (dbg : Bool) : Nat → FoldState → Except String FoldState
  | 0, st =>
    if st.remaining == 0 then .ok st
    else .error s!"Only compiled {blocks.blocks.size - st.remaining}/{blocks.blocks.size} \
blocks - circular dependency?"
  | fuel + 1, st =>
    if st.remaining == 0 then .ok st
    else match foldWave blocks sched width dbg st with
      | .error e => .error e
      | .ok st' => foldWaves blocks sched width dbg fuel st'

/-- **The driver.** Compile an environment's condensation, as a fold over
    waves (see the section docstring). Per-block failures are recorded per
    member in `ungrounded`, and dependents cascade into `MissingConstant`
    failures, mirroring env.rs. The compile itself fails on a condensation
    block without references, on an input inductive group with non-canonical
    flags, on a mutual block of mixed safety, and on a schedule that cannot
    finish.

    The fold reads constants only through `Ix.Environment.get?`: it runs over
    a lookup view of `env` whose map is empty, so a materialized environment
    and a hybrid one with the same lookups (the IO pipeline's, whose theorem
    and opaque bodies come from `fallback?`) compile alike. The returned
    `CompileEnv` holds `env` again. -/
def compileEnvFold (env : Ix.Environment) (blocks : Ix.CondensedBlocks)
    (dbg : Bool := false)
    (sharingLimits : Limits := compilerSharingLimits)
    (width : Nat := foldWaveTasks)
    : Except String (Ixon.Env × Nat × CompileEnv) := do
  if let some msg := missingBlockRefs? blocks then throw msg
  validateInductiveFlags env
  validateMutualSafety env blocks
  let view : Ix.Environment := env.lookupView
  let sched := FoldSchedule.of blocks
  let cenv₀ := { CompileEnv.new view with sharingLimits }
  let st ← foldWaves blocks sched width dbg (blocks.blocks.size + 1) (FoldState.init cenv₀ blocks sched)
  let (ixe, bytes, cenv) ← finalizeEnv st.acc
  return (ixe, bytes, { cenv with env })

/-- Inspect semantic contracts on a source declaration before canonicalization. -/
def inspectSemanticSource (source : Lean.ConstantInfo) : Except String Unit := do
  if !Ix.Compile.sourceHasSemanticContracts source then return
  let (canonical, _) := (Ix.CanonM.canonConst source).run {}
  let _ ← Ix.SemanticContract.inspect canonical.getCnst.type
  match canonical with
  | .defnInfo info => let _ ← Ix.SemanticContract.inspect info.value; pure ()
  | .thmInfo info => let _ ← Ix.SemanticContract.inspect info.value; pure ()
  | .opaqueInfo info => let _ ← Ix.SemanticContract.inspect info.value; pure ()
  | .axiomInfo _ | .ctorInfo _ => pure ()
  | _ => throw s!"annotated inductive/recursor transformations are unsupported: {source.name}"

/-- **The checks of a prepared source list** (`Ix.Compile.CompileInput.prepare`'s
output), made before it is canonicalized: no binder contract is left
unresolved, and every semantic contract inspects (`inspectSemanticSource`).
The result says whether the list carries semantic contracts; such a list's
output is emitted only after resource validation. -/
def checkPreparedSource (consts : List (Lean.Name × Lean.ConstantInfo)) : Except String Bool := do
  for (name, source) in consts do
    if Ix.Compile.sourceHasAnnotations source then
      throw s!"unresolved source binder contracts: {name}"
    inspectSemanticSource source
  return consts.any fun (_, source) => Ix.Compile.sourceHasSemanticContracts source

end Ix.CompileM



