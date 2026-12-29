import Ix.Address
import Ix.Crypto.Blake2b512
import IxDE.PreIxon.Core
import IxDE.Store.Core
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth

/-!
# `IxDE.IxNS.EnvHash` — Two-Phase `EnvHash`, Conflict-Surfacing 3-Way Merge, Zero-Recheck `ixde rename`, & `@[expose]` Closure

Implements the Two-Phase Nix-Style Elaboration Boundary (`docs/0.7-ixns-plan.md` §4 & §6.1):
1. **Canonically Sorted `EnvHash` (`computeEnvHash`, `P2-4`):**
   - Domain-separated via frozen RFC 7693 `DomainTag.ixNsNode.personal` with disjoint sub-tag
     `0xE0` (strictly disjoint from `0x00` emptyHash, `0x01` hier-branch, `0x02` hier-value).
   - Rejects duplicate keys in `nameMap` and duplicate prefixes in `delegatedPins` fail-closed!
   - Fails closed on malformed address widths (`P1-7`).
2. **Semantic 3-Way Merge Surfacing Competing `@[simp]`, Typeclass Instance, & `DelegatedPin` Conflicts (`P1-8`):**
   - NEVER silently unions conflicting `delegatedPins` for the same `prefix_` — surfaces
     first-class `EnvConflict.delegatedPinConflict`!
   - Honors 3-way deletions relative to `base` across ALL 5 tables (`nameMap`, `delegatedPins`,
     `scopedOpenSets`, `simpTable`, `instanceTable`) — deletions NEVER resurrect!
3. **Global Zero-Recheck `ixde rename` (`E8 23` + `IxDE.Store.cascadeRenameOp`, `P2-4`):**
   - Moves `oldName ↦ constAddr` to `newName ↦ constAddr` leaving every `ConstantV6` `64 B`
     `B2M16` address **bit-identical** (`0` re-checks, `0` `IxCC` recompiles), passing
     collision-free structured segment paths to `cascadeRenameOp` (never colliding `.str "42"` with `.num 42`!).
4. **`@[expose]`-Aware `B2M16` `AffectedConsumer` Closure (`P2-4`):**
   - Uses a pre-seeded `visited` set and an `O(1)` amortized two-list BFS queue (zero double-enqueue,
     zero `O(N^2)` list append!).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.Crypto.Blake2b512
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

def insertSortedNsName (x : NsName) : List NsName → List NsName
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

/-- Validate that `FrozenEnvInputs` contains NO duplicate keys in `nameMap` and NO duplicate
    `prefix_` entries in `delegatedPins` (`P2-4` fail-closed!). -/
def FrozenEnvInputs.validateNoDuplicates (env : FrozenEnvInputs) : Except String Unit := do
  let mut seenNames : List NsName := []
  for (nm, _) in env.nameMap do
    if seenNames.contains nm then
      throw s!"envHash: duplicate nameMap key '{nm.toDotString}' rejected fail-closed"
    seenNames := nm :: seenNames
  let mut seenPins : List NsName := []
  for p in env.delegatedPins do
    if seenPins.contains p.prefix_ then
      throw s!"envHash: duplicate delegatedPin prefix '{p.prefix_.toDotString}' rejected fail-closed"
    seenPins := p.prefix_ :: seenPins
  pure ()

/-- Canonicalize all 5 tables of `FrozenEnvInputs` into deterministic sorted unique order. -/
def FrozenEnvInputs.canonicalize (env : FrozenEnvInputs) : FrozenEnvInputs :=
  { nameMap := env.nameMap.foldl (fun acc x => insertSortedNameBinding x acc) []
    delegatedPins := env.delegatedPins.foldl (fun acc x => insertSortedDelegPin x acc) []
    scopedOpenSets := env.scopedOpenSets.foldl (fun acc x => insertSortedNsName x acc) []
    simpTable := env.simpTable.foldl (fun acc x => insertSortedSimp x acc) []
    instanceTable := env.instanceTable.foldl (fun acc x => insertSortedInst x acc) [] }

private def encDelegPin (p : DelegatedPin) : Except String (List UInt8) := do
  let pBs ← p.prefix_.encodeBytes
  let sBs ← encAddr64 p.subZoneAid
  let rBs ← encAddr64 p.stateRoot
  return pBs ++ sBs ++ encU64LE p.epochSeq ++ rBs

private def encSimpEntry (s : SimpRuleEntry) : Except String (List UInt8) := do
  let rnBs ← s.ruleName.encodeBytes
  let thBs ← s.targetHead.encodeBytes
  let aBs ← encAddr64 s.declAddr
  return rnBs ++ thBs ++ aBs ++ encU32LE s.priority

private def encInstEntry (i : InstanceEntry) : Except String (List UInt8) := do
  let cBs ← i.className.encodeBytes
  let nBs ← i.instName.encodeBytes
  let aBs ← encAddr64 i.declAddr
  return cBs ++ nBs ++ aBs ++ encU32LE i.priority

/-- Compute the canonical immutable `64 B` `B2M16`-width `EnvHash` over
    `(NameMap, DelegatedPins, ScopedSets, SimpTable+Prio, InstanceTable+Prio)`:
    - Rejects duplicate `nameMap` keys and duplicate `delegatedPins` prefixes (`P2-4`).
    - Domain-separated via frozen RFC 7693 `DomainTag.ixNsNode.personal` with disjoint
      leading sub-tag `0xE0` (strictly disjoint from `0x00`/`0x01`/`0x02`, `P2-4`!).
    - Zero JSON, fail-closed on malformed widths (`P1-7`). -/
def computeEnvHash (env : FrozenEnvInputs) : Except String Address := do
  env.validateNoDuplicates
  let c := env.canonicalize
  let nmBs ← encList (fun (n, a) => do
    let nBs ← n.encodeBytes
    let aBs ← encAddr64 a
    return nBs ++ aBs) c.nameMap
  let pinBs ← encList encDelegPin c.delegatedPins
  let scBs ← encList NsName.encodeBytes c.scopedOpenSets
  let spBs ← encList encSimpEntry c.simpTable
  let inBs ← encList encInstEntry c.instanceTable
  let payload : List UInt8 := [0xE0] ++ nmBs ++ pinBs ++ scBs ++ spBs ++ inBs
  return digestToAddress (hashWithPersonal DomainTag.ixNsNode.personal (ByteArray.mk payload.toArray))

/-! ## 2. First-Class Conflict-Surfacing 3-Way Semantic Environment Merge (`P1-8`) -/

/-- First-class merge conflicts (NEVER silently unioned!). -/
inductive EnvConflict where
  | nameConflict (name : NsName) (base : Option Address) (left right : Option Address)
  | delegatedPinConflict (prefix_ : NsName) (base : Option DelegatedPin)
                         (left right : Option DelegatedPin)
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

def lookupDelegPin (xs : List DelegatedPin) (pfx : NsName) : Option DelegatedPin :=
  xs.find? (fun p => p.prefix_ == pfx)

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

/-- 3-way merge of `nameMap` tables honoring deletions & surfacing divergent edits as `EnvConflict.nameConflict`. -/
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

/-- 3-way merge of `delegatedPins` keyed by `prefix_` (`P1-8`):
    - Honors deletions relative to `base` (NEVER resurrects deleted pins!).
    - Surfaces conflicting `(subZoneAid, epochSeq, stateRoot)` pins for the same `prefix_`
      as first-class `EnvConflict.delegatedPinConflict` (NEVER silently unions both!). -/
def mergeDelegatedPins (base left right : List DelegatedPin) :
    List DelegatedPin × List EnvConflict :=
  let allPrefixes :=
    (base.map (·.prefix_) ++ left.map (·.prefix_) ++ right.map (·.prefix_)).foldl
      (fun acc p => insertSortedNsName p acc) []
  allPrefixes.foldl (fun (accPins, accConfs) pfx =>
    let b := lookupDelegPin base pfx
    let l := lookupDelegPin left pfx
    let r := lookupDelegPin right pfx
    if l == r then
      match l with
      | some p => (accPins ++ [p], accConfs)
      | none => (accPins, accConfs)
    else if l == b then
      match r with
      | some p => (accPins ++ [p], accConfs)
      | none => (accPins, accConfs)
    else if r == b then
      match l with
      | some p => (accPins ++ [p], accConfs)
      | none => (accPins, accConfs)
    else
      (accPins, accConfs ++ [.delegatedPinConflict pfx b l r])) ([], [])

/-- Generic 3-way set merge honoring deletions relative to `base` (`P1-8`):
    - Items in BOTH `left` and `right` are kept.
    - Items NOT in `base` added by EITHER `left` or `right` are kept.
    - Items in `base` deleted by EITHER `left` or `right` are DROPPED (never resurrected!). -/
private def mergeSet3Way {α : Type} [BEq α] (insertSorted : α → List α → List α)
    (base left right : List α) : List α :=
  let union := (left ++ right).foldl (fun acc x => insertSorted x acc) []
  union.filter fun x =>
    let inB := base.contains x
    let inL := left.contains x
    let inR := right.contains x
    (inL && inR) || (!inB && (inL || inR))

/-- 3-way semantic merge of `FrozenEnvInputs` (`base`, `left`, `right`, hardened for `P1-8`):
    - Cleanly merges non-conflicting `nameMap`, `delegatedPins`, `scopedOpenSets`, `simpTable`,
      and `instanceTable`, honoring deletions relative to `base` across ALL 5 tables!
    - Surfaces competing `delegatedPins` (`EnvConflict.delegatedPinConflict`), competing `@[simp]`
      rules (`EnvConflict.simpConflict`), overlapping equal-priority typeclass instances
      (`EnvConflict.instanceConflict`), and divergent name bindings (`EnvConflict.nameConflict`)
      as first-class conflicts (NEVER silent union!). -/
def mergeFrozenEnvs (base left right : FrozenEnvInputs) : EnvMergeResult :=
  let (mergedNames, nameConfs) := mergeNameMaps base.nameMap left.nameMap right.nameMap
  let (mergedPins, pinConfs) := mergeDelegatedPins base.delegatedPins left.delegatedPins right.delegatedPins
  let simpConfs := detectSimpConflicts base.simpTable left.simpTable right.simpTable
  let instConfs := detectInstanceConflicts base.instanceTable left.instanceTable right.instanceTable
  let scopes := mergeSet3Way insertSortedNsName base.scopedOpenSets left.scopedOpenSets right.scopedOpenSets
  let simps :=
    if simpConfs.isEmpty then
      mergeSet3Way insertSortedSimp base.simpTable left.simpTable right.simpTable
    else base.simpTable
  let insts :=
    if instConfs.isEmpty then
      mergeSet3Way insertSortedInst base.instanceTable left.instanceTable right.instanceTable
    else base.instanceTable
  { merged :=
      ({ nameMap := mergedNames
         delegatedPins := mergedPins
         scopedOpenSets := scopes
         simpTable := simps
         instanceTable := insts } : FrozenEnvInputs).canonicalize
    conflicts := nameConfs ++ pinConfs ++ simpConfs ++ instConfs }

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

/-- Collision-free structured segment-path encoding for `IxDE.Store.cascadeRenameOp` (`P2-4`):
    - Plain `.str s` (no `.` and not starting with `#`) renders verbatim (`helperA` → `"helperA"`).
    - `.str s` containing `.` or starting with `#` encodes as `"#s:" ++ hex(utf8)`.
    - `.num k` encodes as `"#n:" ++ toString k` (NEVER collides with `.str "42"`!). -/
def NsName.toStructuredStorePath (n : NsName) : String :=
  let encSeg : NameSegment → String
    | .num k => s!"#n:{k}"
    | .str s =>
      if s.startsWith "#" || (s.splitOn ".").length > 1 then
        s!"#s:{Wire.hexOfBytes s.toUTF8}"
      else
        s
  ".".intercalate (n.segs.map encSeg)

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
      let oldStr := oldName.toStructuredStorePath
      let newStr := newName.toStructuredStorePath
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
    and `newGraph` using a pre-seeded `visited` set and `O(1)` amortized two-list BFS queue (`P2-4`):
    - Declarations with `.privateBodyOnly` changes are recompiled locally ONLY and do **NOT**
      propagate into downstream consumers!
    - Declarations with `.signatureChanged` or `.exposedBodyChanged` propagate to all direct
      consumers, and further transitively through consumers that are themselves `@[expose]`!
    - Pure renames where `typeAddr` and `bodyAddr` remain unchanged yield `[]` (`0` affected!). -/
def affectedConsumers (oldGraph newGraph : List DeclDepNode) : List NsName :=
  let allNames :=
    (oldGraph.map (·.name) ++ newGraph.map (·.name)).foldl
      (fun acc n => insertSortedNsName n acc) []
  let leakingSeeds : List NsName := allNames.filter fun nm =>
    match classifyDeclChange (findNode? oldGraph nm) (findNode? newGraph nm) with
    | .signatureChanged | .exposedBodyChanged => true
    | .unchanged | .privateBodyOnly => false
  -- Pre-seed `visited` with `leakingSeeds` so seeds are NEVER double-enqueued; use two-list O(1) queue!
  let rec bfs : Nat → List NsName → List NsName → List NsName → List NsName → List NsName
    | 0, _, _, _, affected => affected
    | _, [], [], _, affected => affected
    | fuel + 1, [], back, visited, affected =>
      bfs fuel back.reverse [] visited affected
    | fuel + 1, cur :: front, back, visited, affected =>
      let consumers := directConsumers newGraph cur
      let (back', visited', affected') := consumers.foldl (fun (b, vis, aff) c =>
        let aff' := if aff.contains c.name then aff else insertSortedNsName c.name aff
        if vis.contains c.name then
          (b, vis, aff')
        else
          let vis' := insertSortedNsName c.name vis
          let b' := if c.isExposed then c.name :: b else b
          (b', vis', aff')) (back, visited, affected)
      bfs fuel front back' visited' affected'
  bfs (newGraph.length * 2 + leakingSeeds.length + 16) leakingSeeds [] leakingSeeds []

end IxDE.IxNS
