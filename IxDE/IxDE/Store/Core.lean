import Std.Data.HashMap
import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.PreIxon.Core

/-!
# `IxDE.Store.Core` — `64 B` `B2M16` Indexed JJ-Like Semantic VCS Engine over `PreIxon`

Port of Gabriel Barreto's `IxOS.IxStoreCore` upgraded onto `Ix 0.7` ("Gauss"):
1. **Universal `64 B` `B2M16` Content Addressing (`Ix.Address` / `Address.b2m16Pure`):**
   Every `declHash`, `treeHash`, `commitId`, `changeId`, and `opId` is a canonical `64 B`
   `B2M16` digest (`Address.b2m16Pure`) with explicit `TagRegistry` domain separation:
   - `PreDecl`: `E9 1D 00 06 01` (`IxDE.PreIxon.hashPreDecl`)
   - `SemTree`: `E9 0A 00 06 10` (`hashSemTree`)
   - `Commit`:  `E9 0A 00 06 11` (`computeCommitId`)
   - `ChangeId`:`E9 0A 00 06 12` (`freshChangeId`)
   - `OpEntry`: `E9 0B 00 06 13` (`computeOpId`)
2. **Fast `Std.HashMap`-Indexed Repository & `SemTree` Lookups (Zero O(N) List Bottlenecks):**
   - `decls : Std.HashMap Address PreDecl` (O(1) lookup & dedup)
   - `trees : Std.HashMap Address (List SemTreeEntry)` + `treeIndexes : Std.HashMap Address (Std.HashMap String TreeValue)` (O(1) per-declaration lookup)
   - `commits : Std.HashMap Address Commit` + `commitOrder : Array Address` (O(1) lookup, O(1) topological append eliminating O(N²) insertion sort during auto-rebase)
   - `workspaces : Std.HashMap String Address` & `bookmarks : Std.HashMap String Address` alongside canonical sorted lists (`workspaceList`, `bookmarkList`) for deterministic `OpEntry` hashing and O(1) queries
   - `mergeSemTreesIndexed` / `diffSemTreesIndexed` (proved equivalent to the canonical spec `mergeSemTrees` / `diffSemTrees` in `IxDE.Store.Proof`!)
   - `buildReverseDepIndex` (`Std.HashMap String (List String)`) for fast reverse-dep queries
3. **Full JJ Semantics Preserved:**
   - α-invariant `PreDecl` dedup (`putDeclOp`)
   - First-class per-definition conflicts (`TreeValue.conflict`) + `resolveConflictOp`
   - Stable `changeId` + `predecessors` + automatic topological descendant rebasing
   - Atomic cascading semantic rename (`cascadeRenameOp`)
   - Append-only `OpLog` + proved exact `undoOp` restoration
4. **Zero JSON, Zero `sorry`, Zero `unsafe`, Zero `partial`.**
-/

set_option autoImplicit false

namespace IxDE.Store

open IxDE.PreIxon

/-! ## 1. Error Codes & Core VCS Data Model (`64 B` `B2M16`) -/

inductive StoreError where
  | invalidArg (msg : String)
  | notFound (msg : String)
  | accessDenied (msg : String)
  | alreadyExists (msg : String)
  | unresolvedConflict (declName : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Value bound to a qualified declaration name inside a `SemTree`.
    First-class `conflict` values record genuine 3-way semantic divergence without
    blocking `rebase`, `merge`, or `edit`. -/
inductive TreeValue where
  | resolved (declHash : Address)
  | conflict (base : Option Address) (sides : List Address)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One entry in a canonical lexicographically sorted `SemTree`. -/
structure SemTreeEntry where
  name : String
  val  : TreeValue
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Immutable JJ-style commit separating content-addressed `commitId` from stable `changeId`. -/
structure Commit where
  commitId     : Address
  changeId     : Address
  parents      : List Address
  treeHash     : Address
  description  : String
  author       : String
  seq          : UInt64
  predecessors : List Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Named workspace whose working copy IS a commit (`wcCommitId`). -/
structure Workspace where
  name       : String
  wcCommitId : Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Movable named branch pointer (auto-advanced on rewrite/rebase). -/
structure Bookmark where
  name     : String
  commitId : Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Append-only JJ operation-log entry capturing canonical `(workspaces, bookmarks)` for instant `undo`. -/
structure OpEntry where
  opId        : Address
  seq         : UInt64
  description : String
  workspaces  : List Workspace
  bookmarks   : List Bookmark
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Semantic per-definition diff classification (zero line noise, α-invariant). -/
inductive DiffKind where
  | added      (newHash : Address)
  | removed    (oldHash : Address)
  | modified   (oldHash newHash : Address)
  | conflicted (sides : List Address)
  deriving BEq, DecidableEq, Repr, Inhabited

structure SemDiffEntry where
  name : String
  kind : DiffKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Summary metadata returned by `workspaceStatus`. -/
structure WorkspaceStatus where
  wsName        : String
  commitId      : Address
  changeId      : Address
  treeHash      : Address
  description   : String
  declCount     : Nat
  conflictCount : Nat
  changes       : List SemDiffEntry
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Fast `Std.HashMap`-indexed JJ semantic VCS repository state. -/
structure IxStoreRepo where
  decls         : Std.HashMap Address PreDecl
  trees         : Std.HashMap Address (List SemTreeEntry)
  treeIndexes   : Std.HashMap Address (Std.HashMap String TreeValue)
  commits       : Std.HashMap Address Commit
  commitOrder   : Array Address
  workspaces    : Std.HashMap String Address
  workspaceList : List Workspace
  bookmarks     : Std.HashMap String Address
  bookmarkList  : List Bookmark
  oplog         : List OpEntry
  nextSeq       : UInt64

/-! ## 2. Canonical Address Ordering, Binary Encoders & `64 B` `B2M16` Content Hashing -/

/-- Sub-kind domain tag bytes inside `E9 0A` / `E9 0B` envelopes for VCS records. -/
def VCS_SUBKIND_SEMTREE : UInt8 := 0x10
def VCS_SUBKIND_COMMIT  : UInt8 := 0x11
def VCS_SUBKIND_CHANGE  : UInt8 := 0x12
def VCS_SUBKIND_OPENTRY : UInt8 := 0x13

/-- Strict byte-lexical `<` comparison on `64 B` `B2M16` `Address`es. -/
def addrLt (a b : Address) : Bool :=
  a.cmpBytes b == .lt

def insertSortedUniqueAddr (h : Address) : List Address → List Address
  | [] => [h]
  | x :: rest =>
    if h == x then x :: rest
    else if addrLt h x then h :: x :: rest
    else x :: insertSortedUniqueAddr h rest

def dedupSortAddrsGo (acc : List Address) : List Address → List Address
  | [] => acc
  | h :: rest => dedupSortAddrsGo (insertSortedUniqueAddr h acc) rest

def dedupSortAddrs (hs : List Address) : List Address :=
  dedupSortAddrsGo [] hs

def encTreeValue : TreeValue → List UInt8
  | .resolved h => 0 :: encAddr64 h
  | .conflict base sides => 1 :: (encOpt encAddr64 base ++ encList encAddr64 sides)

def decTreeValue : List UInt8 → Option (TreeValue × List UInt8)
  | 0 :: rest => (decAddr64 rest).map fun (h, r) => (.resolved h, r)
  | 1 :: rest =>
    match decOpt decAddr64 rest with
    | none => none
    | some (base, r1) =>
      match decList decAddr64 r1 with
      | some (sides, r2) => some (.conflict base sides, r2)
      | none => none
  | _ => none

def encSemTreeEntry (e : SemTreeEntry) : List UInt8 :=
  encString e.name ++ encTreeValue e.val

def decSemTreeEntry (bs : List UInt8) : Option (SemTreeEntry × List UInt8) :=
  match decString bs with
  | none => none
  | some (nm, r1) =>
    match decTreeValue r1 with
    | some (v, r2) => some ({ name := nm, val := v }, r2)
    | none => none

def encWorkspace (w : Workspace) : List UInt8 :=
  encString w.name ++ encAddr64 w.wcCommitId

def decWorkspace (bs : List UInt8) : Option (Workspace × List UInt8) :=
  match decString bs with
  | none => none
  | some (nm, r1) =>
    match decAddr64 r1 with
    | some (cid, r2) => some ({ name := nm, wcCommitId := cid }, r2)
    | none => none

def encBookmark (b : Bookmark) : List UInt8 :=
  encString b.name ++ encAddr64 b.commitId

def decBookmark (bs : List UInt8) : Option (Bookmark × List UInt8) :=
  match decString bs with
  | none => none
  | some (nm, r1) =>
    match decAddr64 r1 with
    | some (cid, r2) => some ({ name := nm, commitId := cid }, r2)
    | none => none

/-- `E9 0A` header bytes (`[0xE9, 0x0A, major, minor]`). -/
def workspaceRevHeaderBytes (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  (Ix.TagRegistry.encodeHeader .workspaceRevision ver).data.toList

/-- `E9 0B` header bytes (`[0xE9, 0x0B, major, minor]`). -/
def eventsLogHeaderBytes (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  (Ix.TagRegistry.encodeHeader .eventsLog ver).data.toList

/-- Canonical `E9 0A` binary encoding of a sorted `SemTree`. -/
def encodeSemTreeBytes (entries : List SemTreeEntry)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  workspaceRevHeaderBytes ver ++ [VCS_SUBKIND_SEMTREE] ++ encList encSemTreeEntry entries

/-- Canonical `64 B` `B2M16` content hash of a sorted `SemTree`. -/
def hashSemTree (entries : List SemTreeEntry) : Address :=
  Address.b2m16Pure (ByteArray.mk (encodeSemTreeBytes entries).toArray)

/-- Canonical `64 B` `B2M16` commit content hash (`E9 0A 00 06 11` domain tag). -/
def computeCommitId (changeId : Address) (parents : List Address) (treeHash : Address)
    (description author : String) (seq : UInt64) (predecessors : List Address) : Address :=
  let payload : List UInt8 :=
    workspaceRevHeaderBytes ++ [VCS_SUBKIND_COMMIT] ++
      encAddr64 changeId ++ encList encAddr64 parents ++ encAddr64 treeHash ++
      encString description ++ encString author ++ encU64LE seq ++ encList encAddr64 predecessors
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Deterministic fresh `64 B` `B2M16` `changeId` derived from `(seq, saltTag)`. -/
def freshChangeId (seq : UInt64) (salt : String) : Address :=
  let payload : List UInt8 :=
    workspaceRevHeaderBytes ++ [VCS_SUBKIND_CHANGE] ++ encU64LE seq ++ encString salt
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Canonical `64 B` `B2M16` operation-log ID (`E9 0B 00 06 13` domain tag). -/
def computeOpId (seq : UInt64) (desc : String) (ws : List Workspace) (bms : List Bookmark) : Address :=
  let payload : List UInt8 :=
    eventsLogHeaderBytes ++ [VCS_SUBKIND_OPENTRY] ++
      encU64LE seq ++ encString desc ++ encList encWorkspace ws ++ encList encBookmark bms
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Strict `64 B` `B2M16` address width validator (`P2-5`: refuses malformed padded/truncated addresses). -/
def requireAddr64 (label : String) (a : Address) : Except StoreError Address :=
  if a.hash.size == 64 then .ok a
  else .error (.invalidArg s!"{label}: expected 64-byte B2M16 address, got {a.hash.size} bytes")

/-- Checked canonical binary commit record encoder enforcing exact `64 B` `B2M16` address width
    on `commitId`, `changeId`, `treeHash`, every parent, and every predecessor (`P2-5`). -/
def encodeCommitRecordChecked (c : Commit) (ver : Ix.IxVersion := Ix.IxVersion.current) :
    Except StoreError ByteArray := do
  let _ ← requireAddr64 "commit.commitId" c.commitId
  let _ ← requireAddr64 "commit.changeId" c.changeId
  let _ ← requireAddr64 "commit.treeHash" c.treeHash
  for p in c.parents do
    let _ ← requireAddr64 "commit.parent" p
  for pr in c.predecessors do
    let _ ← requireAddr64 "commit.predecessor" pr
  let bs :=
    workspaceRevHeaderBytes ver ++ [VCS_SUBKIND_COMMIT] ++
      encAddr64 c.commitId ++ encAddr64 c.changeId ++ encList encAddr64 c.parents ++
      encAddr64 c.treeHash ++ encString c.description ++ encString c.author ++
      encU64LE c.seq ++ encList encAddr64 c.predecessors
  pure (ByteArray.mk bs.toArray)

/-- Canonical binary commit record (`E9 0A 00 06 11`). -/
def encodeCommitRecord (c : Commit) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let bs :=
    workspaceRevHeaderBytes ver ++ [VCS_SUBKIND_COMMIT] ++
      encAddr64 c.commitId ++ encAddr64 c.changeId ++ encList encAddr64 c.parents ++
      encAddr64 c.treeHash ++ encString c.description ++ encString c.author ++
      encU64LE c.seq ++ encList encAddr64 c.predecessors
  ByteArray.mk bs.toArray

/-- Decode a canonical binary commit record, validating the `E9 0A` header and recomputing `commitId`. -/
def decodeCommitRecord (bytes : ByteArray) : Option Commit :=
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error _ => none
  | .ok h =>
    if h.tag != .workspaceRevision then none
    else
      match (bytes.extract h.payloadOffset bytes.size).data.toList with
      | sk :: rest =>
        if sk != VCS_SUBKIND_COMMIT then none
        else
          match decAddr64 rest with
          | none => none
          | some (commitId, r1) =>
            match decAddr64 r1 with
            | none => none
            | some (changeId, r2) =>
              match decList decAddr64 r2 with
              | none => none
              | some (parents, r3) =>
                match decAddr64 r3 with
                | none => none
                | some (treeHash, r4) =>
                  match decString r4 with
                  | none => none
                  | some (description, r5) =>
                    match decString r5 with
                    | none => none
                    | some (author, r6) =>
                      match decU64LE r6 with
                      | none => none
                      | some (seq, r7) =>
                        match decList decAddr64 r7 with
                        | some (predecessors, []) =>
                          let expected := computeCommitId changeId parents treeHash
                            description author seq predecessors
                          if expected == commitId then
                            some { commitId, changeId, parents, treeHash, description,
                                   author, seq, predecessors }
                          else none
                        | _ => none
      | [] => none

/-- Checked canonical binary `OpEntry` encoder enforcing exact `64 B` address widths (`P2-5`). -/
def encodeOpEntryChecked (op : OpEntry) (ver : Ix.IxVersion := Ix.IxVersion.current) :
    Except StoreError ByteArray := do
  let _ ← requireAddr64 "opEntry.opId" op.opId
  for w in op.workspaces do
    let _ ← requireAddr64 s!"opEntry.workspace({w.name})" w.wcCommitId
  for b in op.bookmarks do
    let _ ← requireAddr64 s!"opEntry.bookmark({b.name})" b.commitId
  let bs :=
    eventsLogHeaderBytes ver ++ [VCS_SUBKIND_OPENTRY] ++
      encAddr64 op.opId ++ encU64LE op.seq ++ encString op.description ++
      encList encWorkspace op.workspaces ++ encList encBookmark op.bookmarks
  pure (ByteArray.mk bs.toArray)

/-- Canonical binary `OpEntry` record (`E9 0B 00 06 13`). -/
def encodeOpEntry (op : OpEntry) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let bs :=
    eventsLogHeaderBytes ver ++ [VCS_SUBKIND_OPENTRY] ++
      encAddr64 op.opId ++ encU64LE op.seq ++ encString op.description ++
      encList encWorkspace op.workspaces ++ encList encBookmark op.bookmarks
  ByteArray.mk bs.toArray

/-- Decode a canonical binary `OpEntry` record, validating `E9 0B` header and `opId` digest. -/
def decodeOpEntry (bytes : ByteArray) : Option OpEntry :=
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error _ => none
  | .ok h =>
    if h.tag != .eventsLog then none
    else
      match (bytes.extract h.payloadOffset bytes.size).data.toList with
      | sk :: rest =>
        if sk != VCS_SUBKIND_OPENTRY then none
        else
          match decAddr64 rest with
          | none => none
          | some (opId, r1) =>
            match decU64LE r1 with
            | none => none
            | some (seq, r2) =>
              match decString r2 with
              | none => none
              | some (description, r3) =>
                match decList decWorkspace r3 with
                | none => none
                | some (workspaces, r4) =>
                  match decList decBookmark r4 with
                  | some (bookmarks, []) =>
                    if computeOpId seq description workspaces bookmarks == opId then
                      some { opId, seq, description, workspaces, bookmarks }
                    else none
                  | _ => none
      | [] => none

/-! ## 3. Canonical Sorted `SemTree` Operations, Fast `Std.HashMap` Index, & 3-Way Semantic Merge -/

/-- Canonical list lookup specification on a `SemTree`. -/
def treeLookup (entries : List SemTreeEntry) (name : String) : Option TreeValue :=
  match entries with
  | [] => none
  | e :: rest =>
    if e.name == name then some e.val
    else treeLookup rest name

/-- Build an O(1) `Std.HashMap` lookup index from a canonical `SemTree`. -/
def semTreeIndexOf (entries : List SemTreeEntry) : Std.HashMap String TreeValue :=
  entries.foldl (fun m e => m.insert e.name e.val) (Std.HashMap.emptyWithCapacity entries.length)

def treeSet (entries : List SemTreeEntry) (name : String) (val : TreeValue) : List SemTreeEntry :=
  match entries with
  | [] => [{ name := name, val := val }]
  | e :: rest =>
    if name == e.name then { name := name, val := val } :: rest
    else if name < e.name then { name := name, val := val } :: e :: rest
    else e :: treeSet rest name val

def treeRemove (entries : List SemTreeEntry) (name : String) : List SemTreeEntry :=
  match entries with
  | [] => []
  | e :: rest =>
    if name == e.name then rest
    else e :: treeRemove rest name

def treeConflicts : List SemTreeEntry → List SemTreeEntry
  | [] => []
  | e :: rest =>
    match e.val with
    | .conflict _ _ => e :: treeConflicts rest
    | .resolved _ => treeConflicts rest

def collectSidesFromOptVal : Option TreeValue → List Address
  | none => []
  | some (.resolved h) => [h]
  | some (.conflict _ ss) => ss

def baseHashOfOptVal : Option TreeValue → Option Address
  | some (.resolved h) => some h
  | some (.conflict b _) => b
  | none => none

/-- Exact 3-way per-definition semantic merge:
- `left == right` (identical or α-equivalent `declHash`es, or both deleted) → `left` (0 conflicts!)
- `left == base` → `right` (only right changed → clean fast-forward!)
- `right == base` → `left` (only left changed → clean fast-forward!)
- Otherwise (divergent hashes or modify-vs-delete) → first-class `TreeValue.conflict` with
  canonically sorted deduplicated `64 B` `B2M16` sides! -/
def mergeTreeValue (base left right : Option TreeValue) : Option TreeValue :=
  if left = right then
    left
  else if left = base then
    right
  else if right = base then
    left
  else
    let sides := dedupSortAddrs (collectSidesFromOptVal left ++ collectSidesFromOptVal right)
    some (.conflict (baseHashOfOptVal base) sides)

/-- Merge two sorted unique string lists in linear O(|xs| + |ys|) time. -/
def mergeSortedNames : List String → List String → List String
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x == y then x :: mergeSortedNames xs ys
    else if x < y then x :: mergeSortedNames xs (y :: ys)
    else y :: mergeSortedNames (x :: xs) ys

def collectAllNamesGo (acc : List String) : List SemTreeEntry → List String
  | [] => acc
  | e :: rest => collectAllNamesGo (insertSortedUniqueStr e.name acc) rest

/-- Canonical spec: 3-way semantic merge by list lookup over sorted union of names. -/
def mergeSemTreesByNames (base left right : List SemTreeEntry) : List String → List SemTreeEntry
  | [] => []
  | nm :: rest =>
    let tail := mergeSemTreesByNames base left right rest
    match mergeTreeValue (treeLookup base nm) (treeLookup left nm) (treeLookup right nm) with
    | none => tail
    | some v => { name := nm, val := v } :: tail

def mergeSemTreesSpec (base left right : List SemTreeEntry) : List SemTreeEntry :=
  let names := collectAllNamesGo (collectAllNamesGo (collectAllNamesGo [] base) left) right
  mergeSemTreesByNames base left right names

/-- Fast indexed 3-way merge using O(1) `Std.HashMap` lookups per name.
    Proved equal to `mergeSemTreesSpec` on all well-formed (duplicate-free) trees! -/
def mergeSemTreesIndexedByNames
    (baseIdx leftIdx rightIdx : Std.HashMap String TreeValue) :
    List String → List SemTreeEntry
  | [] => []
  | nm :: rest =>
    let tail := mergeSemTreesIndexedByNames baseIdx leftIdx rightIdx rest
    match mergeTreeValue baseIdx[nm]? leftIdx[nm]? rightIdx[nm]? with
    | none => tail
    | some v => { name := nm, val := v } :: tail

def mergeSemTrees (base left right : List SemTreeEntry) : List SemTreeEntry :=
  let baseIdx := semTreeIndexOf base
  let leftIdx := semTreeIndexOf left
  let rightIdx := semTreeIndexOf right
  let names :=
    mergeSortedNames
      (mergeSortedNames (base.map (·.name)) (left.map (·.name)))
      (right.map (·.name))
  mergeSemTreesIndexedByNames baseIdx leftIdx rightIdx names

/-- Canonical spec: semantic diff by list lookup. -/
def diffSemTreesByNames (oldTree newTree : List SemTreeEntry) : List String → List SemDiffEntry
  | [] => []
  | nm :: rest =>
    let tail := diffSemTreesByNames oldTree newTree rest
    let ov := treeLookup oldTree nm
    let nv := treeLookup newTree nm
    if ov == nv then tail
    else
      match ov, nv with
      | none, none => tail
      | none, some (.resolved nh) => { name := nm, kind := .added nh } :: tail
      | none, some (.conflict _ ss) => { name := nm, kind := .conflicted ss } :: tail
      | some (.resolved oh), none => { name := nm, kind := .removed oh } :: tail
      | some (.conflict _ _), none => { name := nm, kind := .removed Address.zero } :: tail
      | some (.resolved oh), some (.resolved nh) => { name := nm, kind := .modified oh nh } :: tail
      | _, some (.conflict _ ss) => { name := nm, kind := .conflicted ss } :: tail
      | some (.conflict _ _), some (.resolved nh) => { name := nm, kind := .added nh } :: tail

def diffSemTreesIndexedByNames
    (oldIdx newIdx : Std.HashMap String TreeValue) : List String → List SemDiffEntry
  | [] => []
  | nm :: rest =>
    let tail := diffSemTreesIndexedByNames oldIdx newIdx rest
    let ov := oldIdx[nm]?
    let nv := newIdx[nm]?
    if ov == nv then tail
    else
      match ov, nv with
      | none, none => tail
      | none, some (.resolved nh) => { name := nm, kind := .added nh } :: tail
      | none, some (.conflict _ ss) => { name := nm, kind := .conflicted ss } :: tail
      | some (.resolved oh), none => { name := nm, kind := .removed oh } :: tail
      | some (.conflict _ _), none => { name := nm, kind := .removed Address.zero } :: tail
      | some (.resolved oh), some (.resolved nh) => { name := nm, kind := .modified oh nh } :: tail
      | _, some (.conflict _ ss) => { name := nm, kind := .conflicted ss } :: tail
      | some (.conflict _ _), some (.resolved nh) => { name := nm, kind := .added nh } :: tail

def diffSemTrees (oldTree newTree : List SemTreeEntry) : List SemDiffEntry :=
  let oldIdx := semTreeIndexOf oldTree
  let newIdx := semTreeIndexOf newTree
  let names := mergeSortedNames (oldTree.map (·.name)) (newTree.map (·.name))
  diffSemTreesIndexedByNames oldIdx newIdx names

/-! ## 4. Indexed Repository Lookup, Sorted Workspace/Bookmark Maps, & Initialization -/

def findWorkspaceList (ws : List Workspace) (name : String) : Option Workspace :=
  match ws with
  | [] => none
  | w :: rest => if w.name == name then some w else findWorkspaceList rest name

def upsertWorkspaceList (ws : List Workspace) (name : String) (cid : Address) : List Workspace :=
  match ws with
  | [] => [{ name := name, wcCommitId := cid }]
  | w :: rest =>
    if name == w.name then { name := name, wcCommitId := cid } :: rest
    else if name < w.name then { name := name, wcCommitId := cid } :: w :: rest
    else w :: upsertWorkspaceList rest name cid

def workspaceMapOfList (ws : List Workspace) : Std.HashMap String Address :=
  ws.foldl (fun m w => m.insert w.name w.wcCommitId) (Std.HashMap.emptyWithCapacity ws.length)

def findBookmarkList (bms : List Bookmark) (name : String) : Option Bookmark :=
  match bms with
  | [] => none
  | b :: rest => if b.name == name then some b else findBookmarkList rest name

def upsertBookmarkList (bms : List Bookmark) (name : String) (cid : Address) : List Bookmark :=
  match bms with
  | [] => [{ name := name, commitId := cid }]
  | b :: rest =>
    if name == b.name then { name := name, commitId := cid } :: rest
    else if name < b.name then { name := name, commitId := cid } :: b :: rest
    else b :: upsertBookmarkList rest name cid

def removeBookmarkList (bms : List Bookmark) (name : String) : List Bookmark :=
  match bms with
  | [] => []
  | b :: rest => if name == b.name then rest else b :: removeBookmarkList rest name

def bookmarkMapOfList (bms : List Bookmark) : Std.HashMap String Address :=
  bms.foldl (fun m b => m.insert b.name b.commitId) (Std.HashMap.emptyWithCapacity bms.length)

/-- O(1) lookup helpers on `IxStoreRepo`. -/
def findDecl (repo : IxStoreRepo) (h : Address) : Option PreDecl :=
  repo.decls[h]?

def insertDecl (repo : IxStoreRepo) (h : Address) (d : PreDecl) : IxStoreRepo :=
  if repo.decls.contains h then repo
  else { repo with decls := repo.decls.insert h d }

def findTree (repo : IxStoreRepo) (h : Address) : Option (List SemTreeEntry) :=
  repo.trees[h]?

def findTreeIndex (repo : IxStoreRepo) (h : Address) : Option (Std.HashMap String TreeValue) :=
  repo.treeIndexes[h]?

def insertTree (repo : IxStoreRepo) (h : Address) (entries : List SemTreeEntry) : IxStoreRepo :=
  if repo.trees.contains h then repo
  else
    { repo with
      trees := repo.trees.insert h entries
      treeIndexes := repo.treeIndexes.insert h (semTreeIndexOf entries) }

def findCommit (repo : IxStoreRepo) (cid : Address) : Option Commit :=
  repo.commits[cid]?

def addCommit (repo : IxStoreRepo) (c : Commit) : IxStoreRepo :=
  { repo with
    commits := repo.commits.insert c.commitId c
    commitOrder := repo.commitOrder.push c.commitId }

def findWorkspace (repo : IxStoreRepo) (name : String) : Option Address :=
  repo.workspaces[name]?

def setWorkspace (repo : IxStoreRepo) (name : String) (cid : Address) : IxStoreRepo :=
  { repo with
    workspaces := repo.workspaces.insert name cid
    workspaceList := upsertWorkspaceList repo.workspaceList name cid }

def findBookmark (repo : IxStoreRepo) (name : String) : Option Address :=
  repo.bookmarks[name]?

def setBookmark (repo : IxStoreRepo) (name : String) (cid : Address) : IxStoreRepo :=
  { repo with
    bookmarks := repo.bookmarks.insert name cid
    bookmarkList := upsertBookmarkList repo.bookmarkList name cid }

def removeBookmark (repo : IxStoreRepo) (name : String) : IxStoreRepo :=
  { repo with
    bookmarks := repo.bookmarks.erase name
    bookmarkList := removeBookmarkList repo.bookmarkList name }

/-- Immutable empty root commit (analogous to Jujutsu's `zzzzzzzz` root commit). -/
def emptyTreeHash : Address := hashSemTree []

def rootChangeId : Address := freshChangeId 0 "root"

def rootCommit : Commit :=
  let cid := computeCommitId rootChangeId [] emptyTreeHash "(root)" "ixde" 0 []
  { commitId := cid, changeId := rootChangeId, parents := [], treeHash := emptyTreeHash
    description := "(root)", author := "ixde", seq := 0, predecessors := [] }

/-- Initialize a brand-new indexed `IxStoreRepo` containing the immutable `rootCommit`,
    an initial empty working-copy commit for workspace `"default"`, and OpLog entry `#0`. -/
def initRepo : IxStoreRepo :=
  let wcCh := freshChangeId 1 "default-wc"
  let wcId := computeCommitId wcCh [rootCommit.commitId] emptyTreeHash "" "ixde" 1 []
  let wcCommit : Commit :=
    { commitId := wcId, changeId := wcCh, parents := [rootCommit.commitId]
      treeHash := emptyTreeHash, description := "", author := "ixde", seq := 1, predecessors := [] }
  let wsList := [{ name := "default", wcCommitId := wcId }]
  let op0Id := computeOpId 0 "init repo" wsList []
  let op0 : OpEntry :=
    { opId := op0Id, seq := 0, description := "init repo", workspaces := wsList, bookmarks := [] }
  { decls := {}
    trees := ({} : Std.HashMap Address (List SemTreeEntry)).insert emptyTreeHash []
    treeIndexes := ({} : Std.HashMap Address (Std.HashMap String TreeValue)).insert emptyTreeHash {}
    commits := (({} : Std.HashMap Address Commit).insert rootCommit.commitId rootCommit).insert wcId wcCommit
    commitOrder := #[rootCommit.commitId, wcId]
    workspaces := workspaceMapOfList wsList
    workspaceList := wsList
    bookmarks := {}
    bookmarkList := []
    oplog := [op0]
    nextSeq := 2 }

def recordOp (repo : IxStoreRepo) (desc : String) : IxStoreRepo :=
  let opSeq := UInt64.ofNat repo.oplog.length
  let opId := computeOpId opSeq desc repo.workspaceList repo.bookmarkList
  let entry : OpEntry :=
    { opId := opId, seq := opSeq, description := desc
      workspaces := repo.workspaceList, bookmarks := repo.bookmarkList }
  { repo with oplog := entry :: repo.oplog }

/-! ## 5. Automatic Topological Descendant Rebasing (O(1) Rewrite Map + Ascending `commitOrder`) -/

def lookupRewrite (rewrites : Std.HashMap Address Address) (cid : Address) : Address :=
  rewrites.getD cid cid

def hasRewrittenParent (rewrites : Std.HashMap Address Address) : List Address → Bool
  | [] => false
  | p :: rest =>
    if rewrites.contains p then true
    else hasRewrittenParent rewrites rest

def remapParents (rewrites : Std.HashMap Address Address) : List Address → List Address
  | [] => []
  | p :: rest => lookupRewrite rewrites p :: remapParents rewrites rest

def treeOfCommitId (repo : IxStoreRepo) (cid : Address) : List SemTreeEntry :=
  match findCommit repo cid with
  | none => []
  | some c => (findTree repo c.treeHash).getD []

def treeLookupAtCommit (repo : IxStoreRepo) (cid : Address) (declName : String) : Option TreeValue :=
  match findCommit repo cid with
  | none => none
  | some c =>
    match findTreeIndex repo c.treeHash with
    | some idx => idx[declName]?
    | none => treeLookup ((findTree repo c.treeHash).getD []) declName

/-- Collect ancestor commit IDs (bounded BFS using `Std.HashSet` / `Std.HashMap`). -/
def collectAncestorsGo (repo : IxStoreRepo) :
    Nat → List Address → Std.HashMap Address Unit → Std.HashMap Address Unit
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, cid :: rest, seen =>
    if seen.contains cid then
      collectAncestorsGo repo fuel rest seen
    else
      let ps := match findCommit repo cid with
        | some c => c.parents
        | none => []
      collectAncestorsGo repo fuel (rest ++ ps) (seen.insert cid ())

/-- Find nearest common ancestor of `p2` appearing in `ancs1`. -/
def findFirstCommonAncGo (repo : IxStoreRepo) (ancs1 : Std.HashMap Address Unit) :
    Nat → List Address → Std.HashMap Address Unit → Option Address
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, cid :: rest, seen =>
    if ancs1.contains cid then some cid
    else if seen.contains cid then
      findFirstCommonAncGo repo ancs1 fuel rest seen
    else
      let ps := match findCommit repo cid with
        | some c => c.parents
        | none => []
      findFirstCommonAncGo repo ancs1 fuel (rest ++ ps) (seen.insert cid ())

/-- Compute the Lowest Common Ancestor `SemTree` between a set of already-merged parent commits
    and an additional parent `px` (used for pairwise LCA octopus merges, `P2-5`). -/
def lcaTreeOfSet (repo : IxStoreRepo) (mergedParents : List Address) (px : Address) :
    List SemTreeEntry :=
  let fuel := repo.commitOrder.size + 16
  let ancsMerged := collectAncestorsGo repo fuel mergedParents {}
  match findFirstCommonAncGo repo ancsMerged fuel [px] {} with
  | some lcaCid => treeOfCommitId repo lcaCid
  | none => []

/-- Compute the Lowest Common Ancestor `SemTree` of two commits `p1` and `p2`. -/
def lcaTreeOf (repo : IxStoreRepo) (p1 p2 : Address) : List SemTreeEntry :=
  lcaTreeOfSet repo [p1] p2

/-- Compute combined parent tree for 0, 1, or multi-parent (octopus) semantic merges using
    exact pairwise LCA against the accumulated parent frontier at every step (`P2-5`). -/
def combinedParentsTree (repo : IxStoreRepo) : List Address → List SemTreeEntry
  | [] => []
  | [p] => treeOfCommitId repo p
  | p1 :: p2 :: rest =>
    let base12 := lcaTreeOf repo p1 p2
    let m12 := mergeSemTrees base12 (treeOfCommitId repo p1) (treeOfCommitId repo p2)
    let rec foldRest (acc : List SemTreeEntry) (mergedParents : List Address) :
        List Address → List SemTreeEntry
      | [] => acc
      | px :: r =>
        let pairBase := lcaTreeOfSet repo mergedParents px
        let nextAcc := mergeSemTrees pairBase acc (treeOfCommitId repo px)
        foldRest nextAcc (px :: mergedParents) r
    foldRest m12 [p1, p2] rest

def remapWorkspaceList (rewrites : Std.HashMap Address Address) : List Workspace → List Workspace
  | [] => []
  | w :: rest =>
    { name := w.name, wcCommitId := lookupRewrite rewrites w.wcCommitId } ::
    remapWorkspaceList rewrites rest

def remapBookmarkList (rewrites : Std.HashMap Address Address) : List Bookmark → List Bookmark
  | [] => []
  | b :: rest =>
    { name := b.name, commitId := lookupRewrite rewrites b.commitId } ::
    remapBookmarkList rewrites rest

/-- Single topological pass rebasing every descendant commit whose parent was rewritten.
    Because `commitOrder` records commits strictly in ascending `seq` order, parents are
    always visited strictly before children in O(C) with zero sorting overhead. -/
def rebasePassGo (repo : IxStoreRepo) (rewrites : Std.HashMap Address Address) :
    List Address → IxStoreRepo × Std.HashMap Address Address
  | [] => (repo, rewrites)
  | cid :: rest =>
    match findCommit repo cid with
    | none => rebasePassGo repo rewrites rest
    | some c =>
      if !hasRewrittenParent rewrites c.parents then
        rebasePassGo repo rewrites rest
      else
        let newParents := remapParents rewrites c.parents
        let oldParentTree := combinedParentsTree repo c.parents
        let newParentTree := combinedParentsTree repo newParents
        let myTree := treeOfCommitId repo c.commitId
        let rebasedTree := mergeSemTrees oldParentTree newParentTree myTree
        let rebasedTreeHash := hashSemTree rebasedTree
        let seq := repo.nextSeq
        let preds := c.commitId :: c.predecessors
        let newCid := computeCommitId c.changeId newParents rebasedTreeHash
          c.description c.author seq preds
        let newCommit : Commit :=
          { commitId := newCid, changeId := c.changeId, parents := newParents
            treeHash := rebasedTreeHash, description := c.description, author := c.author
            seq := seq, predecessors := preds }
        let repo' := { addCommit (insertTree repo rebasedTreeHash rebasedTree) newCommit with
          nextSeq := seq + 1 }
        let rewrites' := rewrites.insert c.commitId newCid
        rebasePassGo repo' rewrites' rest

/-- Rewrite `oldId ↦ newId`, automatically rebasing all descendants in topological order
    and updating every workspace & bookmark pointing to any rewritten commit. -/
def applyRewriteAndAutoRebase (repo : IxStoreRepo) (oldId newId : Address) : IxStoreRepo :=
  let initRewrites := ({} : Std.HashMap Address Address).insert oldId newId
  let (repo1, rewrites) := rebasePassGo repo initRewrites repo.commitOrder.toList
  let wsList' := remapWorkspaceList rewrites repo1.workspaceList
  let bmList' := remapBookmarkList rewrites repo1.bookmarkList
  { repo1 with
    workspaceList := wsList'
    workspaces := workspaceMapOfList wsList'
    bookmarkList := bmList'
    bookmarks := bookmarkMapOfList bmList' }

/-! ## 6. High-Level JJ-Like Semantic VCS Operations -/

/-- Amend commit `oldCommit` in-place (preserving `changeId`, pushing `oldCommit.commitId`
    onto `predecessors`), automatically rebasing all descendants and recording an `OpEntry`. -/
def amendCommitTree (repo : IxStoreRepo) (oldCommit : Commit) (newTree : List SemTreeEntry)
    (newDesc : String) (opDesc : String) : IxStoreRepo × Commit :=
  let newTreeHash := hashSemTree newTree
  let seq := repo.nextSeq
  let preds := oldCommit.commitId :: oldCommit.predecessors
  let newCid := computeCommitId oldCommit.changeId oldCommit.parents newTreeHash
    newDesc oldCommit.author seq preds
  let newCommit : Commit :=
    { commitId := newCid, changeId := oldCommit.changeId, parents := oldCommit.parents
      treeHash := newTreeHash, description := newDesc, author := oldCommit.author
      seq := seq, predecessors := preds }
  let repo1 := { addCommit (insertTree repo newTreeHash newTree) newCommit with
    nextSeq := seq + 1 }
  let repo2 := applyRewriteAndAutoRebase repo1 oldCommit.commitId newCid
  (recordOp repo2 opDesc, newCommit)

/-- Put (add or update) a `PreDecl` in workspace `wsName`'s working-copy commit.
    α-normalizes and deduplicates via `64 B` `B2M16` `hashPreDecl`: if `wsName` already
    binds `declName` to the exact same α-invariant `declHash`, returns `(repo, wc, dh, false)`. -/
def putDeclOp (repo : IxStoreRepo) (wsName : String) (decl : PreDecl) :
    Except StoreError (IxStoreRepo × Commit × Address × Bool) :=
  let dName := preDeclName decl
  if dName.isEmpty then .error (.invalidArg "empty declaration name")
  else
    match findWorkspace repo wsName with
    | none => .error (.notFound s!"workspace '{wsName}' not found")
    | some wcId =>
      match findCommit repo wcId with
      | none => .error (.notFound "working-copy commit not found")
      | some wc =>
        if wc.commitId == rootCommit.commitId then
          .error (.accessDenied "cannot mutate immutable root commit")
        else
          let dh := hashPreDecl decl
          match treeLookupAtCommit repo wc.commitId dName with
          | some (.resolved existingH) =>
            if existingH == dh then
              .ok (insertDecl repo dh decl, wc, dh, false)
            else
              let repo0 := insertDecl repo dh decl
              let curTree := treeOfCommitId repo0 wc.commitId
              let newTree := treeSet curTree dName (.resolved dh)
              let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "putDecl"
              .ok (repo', newCommit, dh, true)
          | _ =>
            let repo0 := insertDecl repo dh decl
            let curTree := treeOfCommitId repo0 wc.commitId
            let newTree := treeSet curTree dName (.resolved dh)
            let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "putDecl"
            .ok (repo', newCommit, dh, true)

/-- Delete a declaration by name from workspace `wsName`'s working-copy commit and auto-rebase. -/
def deleteDeclOp (repo : IxStoreRepo) (wsName declName : String) :
    Except StoreError (IxStoreRepo × Commit) :=
  match findWorkspace repo wsName with
  | none => .error (.notFound s!"workspace '{wsName}' not found")
  | some wcId =>
    match findCommit repo wcId with
    | none => .error (.notFound "working-copy commit not found")
    | some wc =>
      if wc.commitId == rootCommit.commitId then
        .error (.accessDenied "cannot mutate immutable root commit")
      else
        match treeLookupAtCommit repo wc.commitId declName with
        | none => .error (.notFound s!"declaration '{declName}' not found")
        | some _ =>
          let curTree := treeOfCommitId repo wc.commitId
          let newTree := treeRemove curTree declName
          let (repo', newCommit) := amendCommitTree repo wc newTree wc.description "deleteDecl"
          .ok (repo', newCommit)

/-- Resolve a first-class per-definition conflict in workspace `wsName`. -/
def resolveConflictOp (repo : IxStoreRepo) (wsName : String) (resolvedDecl : PreDecl) :
    Except StoreError (IxStoreRepo × Commit × Address) :=
  let dName := preDeclName resolvedDecl
  if dName.isEmpty then .error (.invalidArg "empty declaration name")
  else
    match findWorkspace repo wsName with
    | none => .error (.notFound s!"workspace '{wsName}' not found")
    | some wcId =>
      match findCommit repo wcId with
      | none => .error (.notFound "working-copy commit not found")
      | some wc =>
        match treeLookupAtCommit repo wc.commitId dName with
        | some (.conflict _ _) =>
          let dh := hashPreDecl resolvedDecl
          let repo0 := insertDecl repo dh resolvedDecl
          let curTree := treeOfCommitId repo0 wc.commitId
          let newTree := treeSet curTree dName (.resolved dh)
          let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "resolveConflict"
          .ok (repo', newCommit, dh)
        | _ => .error (.invalidArg s!"declaration '{dName}' is not in conflict")

/-- Rewrite `oldName → newName` across all entries in `curTree`, using O(1) `decls` lookup. -/
def cascadeRenameTreeGo (oldName newName : String) (decls : Std.HashMap Address PreDecl)
    (accTree : List SemTreeEntry) (count : Nat) :
    List SemTreeEntry → Std.HashMap Address PreDecl × List SemTreeEntry × Nat
  | [] => (decls, accTree, count)
  | e :: rest =>
    match e.val with
    | .conflict b ss =>
      let nm' := if e.name == oldName then newName else e.name
      cascadeRenameTreeGo oldName newName decls (treeSet accTree nm' (.conflict b ss)) count rest
    | .resolved h =>
      match decls[h]? with
      | none =>
        let nm' := if e.name == oldName then newName else e.name
        cascadeRenameTreeGo oldName newName decls (treeSet accTree nm' (.resolved h)) count rest
      | some d =>
        let isTarget := e.name == oldName
        let deps := extractPreDeclDeps d
        if isTarget || deps.contains oldName then
          let d' := renamePreDecl oldName newName isTarget d
          let h' := hashPreDecl d'
          let decls' := if decls.contains h' then decls else decls.insert h' d'
          let nm' := if isTarget then newName else e.name
          cascadeRenameTreeGo oldName newName decls'
            (treeSet accTree nm' (.resolved h')) (count + 1) rest
        else
          cascadeRenameTreeGo oldName newName decls
            (treeSet accTree e.name (.resolved h)) count rest

/-- Atomic cascading semantic rename: renames `oldName → newName` AND updates every dependent
    `PreDecl` in workspace `wsName`, amending the working-copy commit and auto-rebasing descendants. -/
def cascadeRenameOp (repo : IxStoreRepo) (wsName oldName newName : String) :
    Except StoreError (IxStoreRepo × Commit × Nat) :=
  if oldName.isEmpty || newName.isEmpty || oldName == newName then
    .error (.invalidArg "invalid rename arguments")
  else
    match findWorkspace repo wsName with
    | none => .error (.notFound s!"workspace '{wsName}' not found")
    | some wcId =>
      match findCommit repo wcId with
      | none => .error (.notFound "working-copy commit not found")
      | some wc =>
        if wc.commitId == rootCommit.commitId then
          .error (.accessDenied "cannot mutate immutable root commit")
        else
          match treeLookupAtCommit repo wc.commitId oldName,
                treeLookupAtCommit repo wc.commitId newName with
          | none, _ => .error (.notFound s!"declaration '{oldName}' not found")
          | _, some _ => .error (.alreadyExists s!"declaration '{newName}' already exists")
          | some _, none =>
            let curTree := treeOfCommitId repo wc.commitId
            let (decls', newTree, cnt) := cascadeRenameTreeGo oldName newName repo.decls [] 0 curTree
            let repo0 := { repo with decls := decls' }
            let (repo', newCommit) := amendCommitTree repo0 wc newTree wc.description "cascadeRename"
            .ok (repo', newCommit, cnt)

/-- Update the description of workspace `wsName`'s working-copy commit (`jj describe`). -/
def describeOp (repo : IxStoreRepo) (wsName newDesc : String) :
    Except StoreError (IxStoreRepo × Commit) :=
  match findWorkspace repo wsName with
  | none => .error (.notFound s!"workspace '{wsName}' not found")
  | some wcId =>
    match findCommit repo wcId with
    | none => .error (.notFound "working-copy commit not found")
    | some wc =>
      if wc.commitId == rootCommit.commitId then
        .error (.accessDenied "cannot mutate immutable root commit")
      else
        let curTree := treeOfCommitId repo wc.commitId
        let (repo', newCommit) := amendCommitTree repo wc curTree newDesc "describe"
        .ok (repo', newCommit)

def allParentsExist (repo : IxStoreRepo) : List Address → Bool
  | [] => false
  | [p] => (findCommit repo p).isSome
  | p :: rest => (findCommit repo p).isSome && allParentsExist repo rest

/-- Create a new JJ change (`jj new`) on top of `parents` (1 parent for normal/branching,
    2+ parents for a 3-way semantic merge commit!), pointing workspace `wsName` at it.
    Enforces exact `64 B` `B2M16` address width on every explicit parent (`P2-5`). -/
def newCommitOp (repo : IxStoreRepo) (wsName : String) (parents : List Address)
    (description : String) : Except StoreError (IxStoreRepo × Commit) :=
  if !(parents.all (fun p => p.hash.size == 64)) then
    .error (.invalidArg "newCommitOp: malformed parent address (expected 64-byte B2M16 digest)")
  else
  let resolvedParents : List Address :=
    match parents with
    | [] =>
      match findWorkspace repo wsName with
      | some wcId => [wcId]
      | none => [rootCommit.commitId]
    | ps => ps
  if !allParentsExist repo resolvedParents then
    .error (.notFound "parent commit not found")
  else
    let newTree := combinedParentsTree repo resolvedParents
    let newTreeHash := hashSemTree newTree
    let seq := repo.nextSeq
    let chId := freshChangeId seq wsName
    let cid := computeCommitId chId resolvedParents newTreeHash description "ixde" seq []
    let c : Commit :=
      { commitId := cid, changeId := chId, parents := resolvedParents
        treeHash := newTreeHash, description := description, author := "ixde"
        seq := seq, predecessors := [] }
    let repo1 := { setWorkspace (addCommit (insertTree repo newTreeHash newTree) c) wsName cid with
      nextSeq := seq + 1 }
    .ok (recordOp repo1 "newCommit", c)

/-- Checkout commit `targetCommitId` into workspace `wsName` (`jj edit`). -/
def editCommitOp (repo : IxStoreRepo) (wsName : String) (targetCommitId : Address) :
    Except StoreError (IxStoreRepo × Commit) :=
  if targetCommitId.hash.size != 64 then
    .error (.invalidArg "editCommitOp: malformed commit address (expected 64-byte B2M16 digest)")
  else
  match findCommit repo targetCommitId with
  | none => .error (.notFound "target commit not found")
  | some c =>
    let repo1 := setWorkspace repo wsName c.commitId
    .ok (recordOp repo1 "editCommit", c)

/-- Explicitly rebase `srcCommitId` (and all its descendants) onto `newParentId` (`jj rebase`). -/
def rebaseCommitOp (repo : IxStoreRepo) (srcCommitId newParentId : Address) :
    Except StoreError (IxStoreRepo × Commit) :=
  if srcCommitId == rootCommit.commitId then
    .error (.accessDenied "cannot rebase immutable root commit")
  else
    match findCommit repo srcCommitId, findCommit repo newParentId with
    | some src, some _ =>
      let oldParentTree := combinedParentsTree repo src.parents
      let newParentTree := treeOfCommitId repo newParentId
      let srcTree := treeOfCommitId repo src.commitId
      let rebasedTree := mergeSemTrees oldParentTree newParentTree srcTree
      let rebasedTreeHash := hashSemTree rebasedTree
      let seq := repo.nextSeq
      let preds := src.commitId :: src.predecessors
      let newCid := computeCommitId src.changeId [newParentId] rebasedTreeHash
        src.description src.author seq preds
      let newCommit : Commit :=
        { commitId := newCid, changeId := src.changeId, parents := [newParentId]
          treeHash := rebasedTreeHash, description := src.description, author := src.author
          seq := seq, predecessors := preds }
      let repo1 := { addCommit (insertTree repo rebasedTreeHash rebasedTree) newCommit with
        nextSeq := seq + 1 }
      let repo2 := applyRewriteAndAutoRebase repo1 src.commitId newCid
      .ok (recordOp repo2 "rebaseCommit", newCommit)
    | _, _ => .error (.notFound "source or destination commit not found")

/-- Squash workspace `wsName`'s working-copy commit into its parent (`jj squash`). -/
def squashOp (repo : IxStoreRepo) (wsName : String) :
    Except StoreError (IxStoreRepo × Commit) :=
  match findWorkspace repo wsName with
  | none => .error (.notFound s!"workspace '{wsName}' not found")
  | some wcId =>
    match findCommit repo wcId with
    | none => .error (.notFound "working-copy commit not found")
    | some wc =>
      match wc.parents with
      | [pId] =>
        if pId == rootCommit.commitId then
          .error (.accessDenied "cannot squash into immutable root commit")
        else
          match findCommit repo pId with
          | none => .error (.notFound "parent commit not found")
          | some parent =>
            let wcTree := treeOfCommitId repo wc.commitId
            let mergedDesc :=
              if wc.description.isEmpty then parent.description
              else if parent.description.isEmpty then wc.description
              else parent.description ++ "\n" ++ wc.description
            let (repo1, newParent) := amendCommitTree repo parent wcTree mergedDesc "squash-parent"
            let seq := repo1.nextSeq
            let freshCh := freshChangeId seq wsName
            let freshId := computeCommitId freshCh [newParent.commitId] newParent.treeHash "" "ixde" seq []
            let freshWc : Commit :=
              { commitId := freshId, changeId := freshCh, parents := [newParent.commitId]
                treeHash := newParent.treeHash, description := "", author := "ixde"
                seq := seq, predecessors := [] }
            let repo2 :=
              { setWorkspace (addCommit repo1 freshWc) wsName freshId with
                nextSeq := seq + 1 }
            .ok (recordOp repo2 "squash", freshWc)
      | _ => .error (.invalidArg "squash requires a single-parent commit")

/-- Set or move a bookmark (`jj bookmark set`). -/
def setBookmarkOp (repo : IxStoreRepo) (bmName : String) (targetCid : Address) :
    Except StoreError IxStoreRepo :=
  if bmName.isEmpty then .error (.invalidArg "empty bookmark name")
  else if targetCid.hash.size != 64 then
    .error (.invalidArg "setBookmarkOp: malformed commit address (expected 64-byte B2M16 digest)")
  else
    match findCommit repo targetCid with
    | none => .error (.notFound "target commit not found")
    | some _ =>
      let repo1 := setBookmark repo bmName targetCid
      .ok (recordOp repo1 "setBookmark")

/-- Delete a bookmark (`jj bookmark delete`). -/
def deleteBookmarkOp (repo : IxStoreRepo) (bmName : String) : Except StoreError IxStoreRepo :=
  match findBookmark repo bmName with
  | none => .error (.notFound s!"bookmark '{bmName}' not found")
  | some _ =>
    let repo1 := removeBookmark repo bmName
    .ok (recordOp repo1 "deleteBookmark")

/-- **JJ Operation Log `undo`:** atomically restores `(workspaces, bookmarks)` (both canonical
    sorted lists AND O(1) `Std.HashMap` indexes) to the immediately preceding operation snapshot
    and appends a new `"undo"` entry so `undo` itself is undoable. -/
def undoOp (repo : IxStoreRepo) : Except StoreError (IxStoreRepo × OpEntry) :=
  match repo.oplog with
  | _ :: prev :: _ =>
    let restoredRepo : IxStoreRepo :=
      { repo with
        workspaceList := prev.workspaces
        workspaces := workspaceMapOfList prev.workspaces
        bookmarkList := prev.bookmarks
        bookmarks := bookmarkMapOfList prev.bookmarks }
    let logged := recordOp restoredRepo "undo"
    match logged.oplog with
    | head :: _ => .ok (logged, head)
    | [] => .ok (logged, prev)
  | _ => .error (.notFound "no previous operation to undo")

/-! ## 7. Semantic Queries, Reverse-Dependency Index & `PreModule` Export -/

/-- Resolve a commit's `PreDecl` bound to `declName`. Fails closed if conflicted or absent. -/
def getDeclAtCommit (repo : IxStoreRepo) (cid : Address) (declName : String) :
    Except StoreError (Address × PreDecl) :=
  match treeLookupAtCommit repo cid declName with
  | none => .error (.notFound s!"declaration '{declName}' not found")
  | some (.conflict _ _) => .error (.unresolvedConflict declName)
  | some (.resolved h) =>
    match findDecl repo h with
    | none => .error (.notFound "declaration hash missing from store")
    | some d => .ok (h, d)

/-- Build a reverse-dependency index (`depName ↦ sorted list of dependent decl names`) for commit `cid`. -/
def buildReverseDepIndex (repo : IxStoreRepo) (cid : Address) :
    Std.HashMap String (List String) :=
  let entries := treeOfCommitId repo cid
  entries.foldl (init := Std.HashMap.emptyWithCapacity entries.length) fun acc e =>
    match e.val with
    | .conflict _ _ => acc
    | .resolved h =>
      match findDecl repo h with
      | none => acc
      | some d =>
        let deps := extractPreDeclDeps d
        deps.foldl (init := acc) fun m dep =>
          if dep == e.name then m
          else
            let cur := m.getD dep []
            m.insert dep (insertSortedUniqueStr e.name cur)

/-- Reverse dependency lookup: return all declaration names in commit `cid` referencing `targetName`. -/
def dependentsOf (repo : IxStoreRepo) (cid : Address) (targetName : String) : List String :=
  (buildReverseDepIndex repo cid).getD targetName []

/-- Compute full `WorkspaceStatus` for workspace `wsName`. -/
def workspaceStatus (repo : IxStoreRepo) (wsName : String) : Except StoreError WorkspaceStatus :=
  match findWorkspace repo wsName with
  | none => .error (.notFound s!"workspace '{wsName}' not found")
  | some wcId =>
    match findCommit repo wcId with
    | none => .error (.notFound "working-copy commit not found")
    | some wc =>
      let curTree := treeOfCommitId repo wc.commitId
      let parentTree := combinedParentsTree repo wc.parents
      let diffs := diffSemTrees parentTree curTree
      let confs := treeConflicts curTree
      .ok
        { wsName := wsName
          commitId := wc.commitId
          changeId := wc.changeId
          treeHash := wc.treeHash
          description := wc.description
          declCount := curTree.length
          conflictCount := confs.length
          changes := diffs }

/-- Collect all resolved `PreDecl`s in `entries` as a `PreModule`. Fails closed on conflicts. -/
def collectResolvedDeclsGo (repo : IxStoreRepo) :
    List SemTreeEntry → List PreDecl → Except StoreError (List PreDecl)
  | [], revAcc => .ok revAcc.reverse
  | e :: rest, revAcc =>
    match e.val with
    | .conflict _ _ => .error (.unresolvedConflict e.name)
    | .resolved h =>
      match findDecl repo h with
      | none => .error (.notFound s!"declaration hash missing for '{e.name}'")
      | some d => collectResolvedDeclsGo repo rest (d :: revAcc)

/-- Export all declarations at commit `cid` as a typed `PreModule`. -/
def exportCommitModule (repo : IxStoreRepo) (cid : Address) : Except StoreError PreModule :=
  match findCommit repo cid with
  | none => .error (.notFound "commit not found")
  | some _ =>
    match collectResolvedDeclsGo repo (treeOfCommitId repo cid) [] with
    | .error e => .error e
    | .ok decls => .ok { imports := [], decls := decls }

end IxDE.Store
