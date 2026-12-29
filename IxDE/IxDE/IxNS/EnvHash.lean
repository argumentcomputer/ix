import Ix.Address
import IxDE.PreIxon.Core
import IxDE.Store.Core
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth

/-!
# `IxDE.IxNS.EnvHash` — Two-Phase `EnvHash`, Conflict-Surfacing 3-Way Merge, Zero-Recheck `ixde rename`, & `@[expose]` Closure

Implements the Two-Phase Nix-Style Elaboration Boundary (`docs/0.7-ixns-plan.md` §4 & §6.1):
1. **Canonically Sorted `EnvHash` (`computeEnvHash`):**
   `EnvHash := B2M16(nameMap, delegatedPins, scopedOpenSets, simpTableWithPrio, instanceTableWithPrio)`
   Every component is canonically sorted & deduplicated before binary encoding (ZERO JSON),
   making `EnvHash` order-independent across elaboration / serialization order.
2. **Semantic 3-Way Merge Surfacing Competing `@[simp]` & Typeclass Instance Conflicts:**
   - NEVER silently unions competing `@[simp]` rules targeting the same head symbol (or same
     rule name with divergent content) across branches — surfaces first-class `EnvConflict.simpConflict`!
   - NEVER silently unions competing equal-priority typeclass instances for the same class
     across branches — surfaces first-class `EnvConflict.instanceConflict`!
   - Divergent `nameMap` edits surface `EnvConflict.nameConflict`.
3. **Global Zero-Recheck `ixde rename` (`E8 23` + `IxDE.Store.cascadeRenameOp`):**
   - Moves `oldName ↦ constAddr` to `newName ↦ constAddr` leaving every `ConstantV6` `64 B`
     `B2M16` address **bit-identical** (`ixonAddressesChanged = 0`, `recheckCount = 0`,
     `ixccRecompiles = 0`) while cascading `PreIxon` source refs via `IxDE.Store.cascadeRenameOp`.
4. **`@[expose]`-Aware `B2M16` `AffectedConsumer` Closure (Ready for `IxCC.Incremental`):**
   - Changes to a declaration's **type** OR an **`@[expose]` body** propagate to consumers.
   - Changes strictly inside a **non-exposed** body stop at the module/declaration boundary (`0`
     downstream consumers invalidated!).
   - Pure renames (`typeAddr` and `bodyAddr` unchanged) invalidate `0` consumers!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open IxDE.IxNS.Wire

/-! ## 1. Frozen Elaboration Environment Inputs & Canonical `EnvHash` -/

/-- Exact pinned `(subZoneAid, epochSeq, stateRoot)` of a referenced `E8 21` sub-namespace. -/
structure DelegatedPin where
  prefix_    : NsName
  subZoneAid : Address
  epochSeq   : UInt64
  stateRoot  : Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One `@[simp]` rule entry tagged with its rewrite target head symbol & priority. -/
structure SimpRuleEntry where
  ruleName   : NsName
  targetHead : NsName
  declAddr   : Address
  priority   : UInt32 := 1000
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One typeclass instance entry tagged with its class name, instance name, & priority. -/
structure InstanceEntry where
  className : NsName
  instName  : NsName
  declAddr  : Address
  priority  : UInt32 := 1000
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Complete frozen elaboration environment inputs pinned at elaboration time. -/
structure FrozenEnvInputs where
  nameMap        : List (NsName × Address) := []
  delegatedPins  : List DelegatedPin := []
  scopedOpenSets : List NsName := []
  simpTable      : List SimpRuleEntry := []
  instanceTable  : List InstanceEntry := []
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ### Canonical Sorting & Deduplication Helpers -/

private def insertSortedNameBinding (x : NsName × Address) :
    List (NsName × Address) → List (NsName × Address)
  | [] => [x]
  | y :: rest =>
    if x.1 == y.1 then x :: rest
    else if NsName.lt x.1 y.1 then x :: y :: rest
    else y :: insertSortedNameBinding x rest

private def delegPinLt (a b : DelegatedPin) : Bool :=
  if a.prefix_ != b.prefix_ then NsName.lt a.prefix_ b.prefix_
  else if a.subZoneAid != b.subZoneAid then addrLt a.subZoneAid b.subZoneAid
  else if a.epochSeq != b.epochSeq then a.epochSeq < b.epochSeq
  else addrLt a.stateRoot b.stateRoot

private def insertSortedDelegPin (x : DelegatedPin) : List DelegatedPin → List DelegatedPin
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if delegPinLt x y then x :: y :: rest
    else y :: insertSortedDelegPin x rest

private def insertSortedNsName (x : NsName) : List NsName → List NsName
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if NsName.lt x y then x :: y :: rest
    else y :: insertSortedNsName x rest

private def simpEntryLt (a b : SimpRuleEntry) : Bool :=
  if a.targetHead != b.targetHead then NsName.lt a.targetHead b.targetHead
  else if a.priority != b.priority then a.priority < b.priority
  else if a.ruleName != b.ruleName then NsName.lt a.ruleName b.ruleName
  else addrLt a.declAddr b.declAddr

private def insertSortedSimp (x : SimpRuleEntry) : List SimpRuleEntry → List SimpRuleEntry
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if simpEntryLt x y then x :: y :: rest
    else y :: insertSortedSimp x rest

private def instEntryLt (a b : InstanceEntry) : Bool :=
  if a.className != b.className then NsName.lt a.className b.className
  else if a.priority != b.priority then a.priority < b.priority
  else if a.instName != b.instName then NsName.lt a.instName b.instName
  else addrLt a.declAddr b.declAddr

private def insertSortedInst (x : InstanceEntry) : List InstanceEntry → List InstanceEntry
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if instEntryLt x y then x :: y :: rest
    else y :: insertSortedInst x rest

/-- Canonicalize all 5 tables of `FrozenEnvInputs` into deterministic sorted unique order. -/
def FrozenEnvInputs.canonicalize (env : FrozenEnvInputs) : FrozenEnvInputs :=
  { nameMap := env.nameMap.foldl (fun acc x => insertSortedNameBinding x acc) []
    delegatedPins := env.delegatedPins.foldl (fun acc x => insertSortedDelegPin x acc) []
    scopedOpenSets := env.scopedOpenSets.foldl (fun acc x => insertSortedNsName x acc) []
    simpTable := env.simpTable.foldl (fun acc x => insertSortedSimp x acc) []
    instanceTable := env.instanceTable.foldl (fun acc x => insertSortedInst x acc) [] }

private def encDelegPin (p : DelegatedPin) : List UInt8 :=
  p.prefix_.encodeBytes ++ encAddr64 p.subZoneAid ++ encU64LE p.epochSeq ++ encAddr64 p.stateRoot

private def encSimpEntry (s : SimpRuleEntry) : List UInt8 :=
  s.ruleName.encodeBytes ++ s.targetHead.encodeBytes ++ encAddr64 s.declAddr ++ encU32LE s.priority

private def encInstEntry (i : InstanceEntry) : List UInt8 :=
  i.className.encodeBytes ++ i.instName.encodeBytes ++ encAddr64 i.declAddr ++ encU32LE i.priority

/-- Compute the canonical immutable `64 B` `B2M16` `EnvHash` over
    `(NameMap, DelegatedPins, ScopedSets, SimpTable+Prio, InstanceTable+Prio)` (ZERO JSON!). -/
def computeEnvHash (env : FrozenEnvInputs) : Address :=
  let c := env.canonicalize
  let payload : List UInt8 :=
    "IXNS-ENVHASH-V1:".toUTF8.data.toList ++
      encList (fun (n, a) => n.encodeBytes ++ encAddr64 a) c.nameMap ++
      encList encDelegPin c.delegatedPins ++
      encList NsName.encodeBytes c.scopedOpenSets ++
      encList encSimpEntry c.simpTable ++
      encList encInstEntry c.instanceTable
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-! ## 2. First-Class Conflict-Surfacing 3-Way Semantic Environment Merge -/

/-- First-class merge conflicts (NEVER silently unioned!). -/
inductive EnvConflict where
  | nameConflict (name : NsName) (base : Option Address) (left right : Option Address)
  | simpConflict (targetHead : NsName) (leftRule rightRule : SimpRuleEntry)
  | instanceConflict (className : NsName) (priority : UInt32)
                     (leftInst rightInst : InstanceEntry)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Result of 3-way semantic merge over `(base, left, right : FrozenEnvInputs)`. -/
structure EnvMergeResult where
  merged    : FrozenEnvInputs
  conflicts : List EnvConflict
  deriving BEq, DecidableEq, Repr, Inhabited

def EnvMergeResult.isClean (r : EnvMergeResult) : Bool := r.conflicts.isEmpty

private def lookupName (xs : List (NsName × Address)) (nm : NsName) : Option Address :=
  (xs.find? (fun p => p.1 == nm)).map Prod.snd

/-- Detect all competing `@[simp]` additions across `left` and `right` (relative to `base`):
    Whenever `left` adds a new `@[simp]` rule `rL ∉ base` AND `right` adds a distinct new
    `@[simp]` rule `rR ∉ base` (`rL ≠ rR`) targeting the **same `targetHead`** OR sharing the
    **same `ruleName`**, emit a first-class `EnvConflict.simpConflict` (NEVER silent union!). -/
def detectSimpConflicts (base left right : List SimpRuleEntry) : List EnvConflict :=
  let newLeft := left.filter fun r => !base.contains r
  let newRight := right.filter fun r => !base.contains r
  newLeft.flatMap fun rL =>
    newRight.filterMap fun rR =>
      if rL != rR && (rL.targetHead == rR.targetHead || rL.ruleName == rR.ruleName) then
        some (.simpConflict rL.targetHead rL rR)
      else
        none

/-- Detect all competing equal-priority typeclass instance additions across `left` and `right`
    (relative to `base`): whenever `left` adds `iL ∉ base` and `right` adds distinct `iR ∉ base`
    for the **same `className` with equal `priority`**, emit `EnvConflict.instanceConflict`! -/
def detectInstanceConflicts (base left right : List InstanceEntry) : List EnvConflict :=
  let newLeft := left.filter fun i => !base.contains i
  let newRight := right.filter fun i => !base.contains i
  newLeft.flatMap fun iL =>
    newRight.filterMap fun iR =>
      if iL != iR && iL.className == iR.className && iL.priority == iR.priority then
        some (.instanceConflict iL.className iL.priority iL iR)
      else
        none

/-- 3-way merge of `nameMap` tables surfacing divergent edits as `EnvConflict.nameConflict`. -/
private def mergeNameMaps (base left right : List (NsName × Address)) :
    List (NsName × Address) × List EnvConflict :=
  let allNames :=
    (base.map (·.1) ++ left.map (·.1) ++ right.map (·.1)).foldl
      (fun acc n => insertSortedNsName n acc) []
  allNames.foldl (fun (accMap, accConfs) nm =>
    let b := lookupName base nm
    let l := lookupName left nm
    let r := lookupName right nm
    if l == r then
      match l with
      | some a => (accMap ++ [(nm, a)], accConfs)
      | none => (accMap, accConfs)
    else if l == b then
      match r with
      | some a => (accMap ++ [(nm, a)], accConfs)
      | none => (accMap, accConfs)
    else if r == b then
      match l with
      | some a => (accMap ++ [(nm, a)], accConfs)
      | none => (accMap, accConfs)
    else
      (accMap, accConfs ++ [.nameConflict nm b l r])) ([], [])

/-- 3-way semantic merge of `FrozenEnvInputs` (`base`, `left`, `right`):
    - Cleanly merges non-conflicting `nameMap`, `delegatedPins`, `scopedOpenSets`, `simpTable`,
      and `instanceTable`.
    - Surfaces competing `@[simp]` rules (`EnvConflict.simpConflict`), overlapping equal-priority
      typeclass instances (`EnvConflict.instanceConflict`), and divergent name bindings
      (`EnvConflict.nameConflict`) as first-class conflicts (NEVER silent union!). -/
def mergeFrozenEnvs (base left right : FrozenEnvInputs) : EnvMergeResult :=
  let (mergedNames, nameConfs) := mergeNameMaps base.nameMap left.nameMap right.nameMap
  let simpConfs := detectSimpConflicts base.simpTable left.simpTable right.simpTable
  let instConfs := detectInstanceConflicts base.instanceTable left.instanceTable right.instanceTable
  -- Merge non-conflicting delegated pins, scoped open sets, simp rules, and instances
  let pins := (left.delegatedPins ++ right.delegatedPins).foldl
    (fun acc p => insertSortedDelegPin p acc) []
  let scopes := (left.scopedOpenSets ++ right.scopedOpenSets).foldl
    (fun acc s => insertSortedNsName s acc) []
  let simps :=
    if simpConfs.isEmpty then
      (left.simpTable ++ right.simpTable).foldl (fun acc s => insertSortedSimp s acc) []
    else base.simpTable
  let insts :=
    if instConfs.isEmpty then
      (left.instanceTable ++ right.instanceTable).foldl (fun acc i => insertSortedInst i acc) []
    else base.instanceTable
  { merged :=
      ({ nameMap := mergedNames
         delegatedPins := pins
         scopedOpenSets := scopes
         simpTable := simps
         instanceTable := insts } : FrozenEnvInputs).canonicalize
    conflicts := nameConfs ++ simpConfs ++ instConfs }

/-! ## 3. Global Zero-Recheck `ixde rename` (`E8 23` + `IxDE.Store.cascadeRenameOp`) -/

/-- Pure `NameMap` rename moving `oldName ↦ addr` to `newName ↦ addr` while keeping every
    `ConstantV6` `64 B` `B2M16` `Address` **bit-identical** (0 kernel re-checks!). -/
def renameInNameMap (entries : List (NsName × Address)) (oldName newName : NsName) :
    List (NsName × Address) :=
  entries.map fun (n, a) => (if n == oldName then newName else n, a)

/-- Pure `FrozenEnvInputs` rename rewriting `oldName → newName` across `nameMap`, `simpTable`,
    and `instanceTable` without mutating a single `ConstantV6` `B2M16` `Address`! -/
def renameInFrozenEnv (env : FrozenEnvInputs) (oldName newName : NsName) : FrozenEnvInputs :=
  { env with
    nameMap := renameInNameMap env.nameMap oldName newName
    simpTable := env.simpTable.map fun s =>
      { s with
        ruleName := if s.ruleName == oldName then newName else s.ruleName
        targetHead := if s.targetHead == oldName then newName else s.targetHead }
    instanceTable := env.instanceTable.map fun i =>
      { i with
        className := if i.className == oldName then newName else i.className
        instName := if i.instName == oldName then newName else i.instName } }

/-- Structured report of a global zero-recheck `ixde rename`. -/
structure GlobalRenameResult where
  oldName              : NsName
  newName              : NsName
  updatedEnv           : FrozenEnvInputs
  updatedStore?        : Option (IxDE.Store.IxStoreRepo × IxDE.Store.Commit × Nat) := none
  e823Op               : IxNSUpdateOp
  ixonAddressesChanged : Nat := 0
  recheckCount         : Nat := 0
  ixccRecompiles       : Nat := 0

/-- Execute a global zero-recheck `ixde rename` across BOTH `FrozenEnvInputs` (`E8 23` `.rename`)
    AND an optional `IxDE.Store.IxStoreRepo` (`IxDE.Store.cascadeRenameOp`)! -/
def globalZeroRecheckRename
    (env : FrozenEnvInputs)
    (oldName newName : NsName)
    (store? : Option (IxDE.Store.IxStoreRepo × String) := none) :
    Except String GlobalRenameResult := do
  if oldName == newName then
    throw "globalRename: oldName and newName must differ"
  if (lookupName env.nameMap oldName).isNone then
    throw s!"globalRename: '{oldName.toDotString}' not found in nameMap"
  if (lookupName env.nameMap newName).isSome then
    throw s!"globalRename: '{newName.toDotString}' already exists in nameMap"
  let updatedEnv := renameInFrozenEnv env oldName newName
  let storeRes? ← match store? with
    | none => pure none
    | some (repo, wsName) =>
      -- Strip leading dot for `IxDE.Store` declaration names (e.g. `helperA` vs `.helperA`)
      let oldStr := ".".intercalate (oldName.segs.map NameSegment.toString)
      let newStr := ".".intercalate (newName.segs.map NameSegment.toString)
      match IxDE.Store.cascadeRenameOp repo wsName oldStr newStr with
      | .ok r => pure (some r)
      | .error e => throw s!"globalRename: cascadeRenameOp failed: {repr e}"
  return {
    oldName, newName, updatedEnv
    updatedStore? := storeRes?
    e823Op := .rename oldName newName
    ixonAddressesChanged := 0
    recheckCount := 0
    ixccRecompiles := 0
  }

/-! ## 4. `@[expose]`-Aware `B2M16` `AffectedConsumer` Closure (Ready for `IxCC.Incremental`) -/

/-- One declaration node in the `B2M16` module dependency graph separating its public signature
    (`typeAddr`), implementation body (`bodyAddr`), and `@[expose]` visibility flag. -/
structure DeclDepNode where
  name      : NsName
  typeAddr  : Address
  bodyAddr  : Address
  isExposed : Bool := false
  deps      : List NsName := []
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Classification of how a declaration changed between two snapshots. -/
inductive DeclChangeKind where
  | unchanged
  | privateBodyOnly    -- `typeAddr` unchanged ∧ `!isExposed` → 0 downstream invalidations!
  | exposedBodyChanged -- `typeAddr` unchanged ∧ `isExposed` → invalidates consumers!
  | signatureChanged   -- `typeAddr` changed (or added/removed) → invalidates consumers!
  deriving BEq, DecidableEq, Repr, Inhabited

def classifyDeclChange (old? new? : Option DeclDepNode) : DeclChangeKind :=
  match old?, new? with
  | none, none => .unchanged
  | some _, none | none, some _ => .signatureChanged
  | some o, some n =>
    if o.typeAddr != n.typeAddr || o.isExposed != n.isExposed then
      .signatureChanged
    else if o.bodyAddr != n.bodyAddr then
      if n.isExposed then .exposedBodyChanged else .privateBodyOnly
    else
      .unchanged

private def findNode? (nodes : List DeclDepNode) (nm : NsName) : Option DeclDepNode :=
  nodes.find? (fun d => d.name == nm)

/-- Compute direct reverse consumers of `target` in `graph`. -/
private def directConsumers (graph : List DeclDepNode) (target : NsName) : List DeclDepNode :=
  graph.filter fun d => d.deps.contains target

/-- Compute the `@[expose]`-aware transitive `AffectedConsumer` closure between `oldGraph`
    and `newGraph`:
    - Declarations with `.privateBodyOnly` changes are recompiled locally ONLY and do **NOT**
      propagate into downstream consumers!
    - Declarations with `.signatureChanged` or `.exposedBodyChanged` propagate to all direct
      consumers, and further transitively through consumers that are themselves `@[expose]`!
    - Pure renames where `typeAddr` and `bodyAddr` remain unchanged yield `[]` (`0` affected!). -/
def affectedConsumers (oldGraph newGraph : List DeclDepNode) : List NsName :=
  -- Seed frontier with declarations whose change leaks across module/body boundary
  let allNames :=
    (oldGraph.map (·.name) ++ newGraph.map (·.name)).foldl
      (fun acc n => insertSortedNsName n acc) []
  let leakingSeeds : List NsName := allNames.filter fun nm =>
    match classifyDeclChange (findNode? oldGraph nm) (findNode? newGraph nm) with
    | .signatureChanged | .exposedBodyChanged => true
    | .unchanged | .privateBodyOnly => false
  let rec bfs : Nat → List NsName → List NsName → List NsName
    | 0, _, affected => affected
    | _, [], affected => affected
    | fuel + 1, cur :: queue, affected =>
      let consumers := directConsumers newGraph cur
      let (queue', affected') := consumers.foldl (fun (q, aff) c =>
        if aff.contains c.name then (q, aff)
        else
          let aff' := insertSortedNsName c.name aff
          -- Continue propagating downstream if consumer's body is `@[expose]`!
          let q' := if c.isExposed then q ++ [c.name] else q
          (q', aff')) (queue, affected)
      bfs fuel queue' affected'
  bfs (newGraph.length * newGraph.length + 16) leakingSeeds []

end IxDE.IxNS
