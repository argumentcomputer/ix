import Ix.Address
import Ix.Margin
import Ix.Merkle
import Ix.TagRegistry
import Ix.Version
import IxDE.PreIxon.Core
import IxDE.Store.Core

/-!
# `IxDE.Store.WorkspaceRevision` — `E9 0A` Revision Bridge & `513 B` `Ix.Margin` Curated Manifests

Implements the IxDE 0.7 §4.3 bridge connecting `IxDE.Store` JJ commits and `PreIxon` trees to:
1. **`WorkspaceRevision` (`E9 0A` `workspaceRevision`):**
   Canonical binary `IxON v6` envelope `[0xE9, 0x0A, major, minor, 0x00]` carrying:
   `(commitId, changeId, predecessors, parents, forkBase, envRoot, preTreeAddr, nameMapAddr,
     sourceMapAddr, parserEnvAddr, scopeStateAddr, elabMetaAddr, importMapAddr, claimCtxHash,
     evidenceAddr)` — all `64 B` `B2M16` `Address`es, validated via `Ix.TagRegistry.peekHeader`.
2. **`CuratedManifest` & `513 B` `B2M16` `Ix.Margin` Inclusion Proofs (ZERO JSON!):**
   - Builds canonical `Ix.Margin.MarginTable`s (`≤ 256` entries for path-only `≤ 513 B` proofs,
     `≤ 128` entries for embedded-leaf `≤ 513 B` proofs) directly from a commit's resolved
     declarations or an arbitrary `(name?, address)` list.
   - Emits and verifies exact `1 + 64*d ≤ 513 B` path-only proofs (`Ix.Margin.MarginProof`)
     and `65 + 64*d ≤ 513 B` embedded-leaf proofs (`Ix.Margin.MarginEmbeddedProof`).
   - Encodes/decodes `CuratedManifest` strictly in canonical binary `E9 0A` (`subKind = 0x20`)
     wire bytes (ZERO JSON!), recomputing `Ix.Merkle.merkleRootCanonical` fail-closed on decode.
-/

set_option autoImplicit false

namespace IxDE.Store

open IxDE.PreIxon

/-! ## 1. `WorkspaceRevision` (`E9 0A`, Sub-Kind `0x00`) -/

/-- Envelope sub-kind byte for `WorkspaceRevision` inside `E9 0A`. -/
def WORKSPACE_REV_SUBKIND : UInt8 := 0x00

/-- Envelope sub-kind byte for `CuratedManifest` inside `E9 0A`. -/
def CURATED_MANIFEST_SUBKIND : UInt8 := 0x20

/-- Canonical `E9 0A` workspace revision snapshot (IxDE 0.7 §4.3).
    Separates immutable `commitId` from stable JJ `changeId` and pins both the
    pre-elaboration `PreIxon` tree (`preTreeAddr`) and post-elaboration semantic
    environment (`envRoot`, `nameMapAddr`). -/
structure WorkspaceRevision where
  commitId       : Address
  changeId       : Address
  predecessors   : List Address
  parents        : List Address
  forkBase       : Option Address := none
  envRoot        : Address
  preTreeAddr    : Address
  nameMapAddr    : Address
  sourceMapAddr  : Option Address := none
  parserEnvAddr  : Option Address := none
  scopeStateAddr : Option Address := none
  elabMetaAddr   : Option Address := none
  importMapAddr  : Option Address := none
  claimCtxHash   : Option Address := none
  evidenceAddr   : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WorkspaceRevision

/-- Validate that every `Address` carried by `r` has exact width `64` bytes. -/
def hasValidAddressWidths (r : WorkspaceRevision) : Bool :=
  let optOk (o : Option Address) : Bool :=
    match o with
    | none => true
    | some a => a.hash.size == 64
  r.commitId.hash.size == 64 &&
  r.changeId.hash.size == 64 &&
  r.predecessors.all (·.hash.size == 64) &&
  r.parents.all (·.hash.size == 64) &&
  optOk r.forkBase &&
  r.envRoot.hash.size == 64 &&
  r.preTreeAddr.hash.size == 64 &&
  r.nameMapAddr.hash.size == 64 &&
  optOk r.sourceMapAddr &&
  optOk r.parserEnvAddr &&
  optOk r.scopeStateAddr &&
  optOk r.elabMetaAddr &&
  optOk r.importMapAddr &&
  optOk r.claimCtxHash &&
  optOk r.evidenceAddr

/-- Canonical `E9 0A` binary wire bytes for `WorkspaceRevision` (ZERO JSON). -/
def encodeBytes (r : WorkspaceRevision)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  workspaceRevHeaderBytes ver ++ [WORKSPACE_REV_SUBKIND] ++
    encAddr64 r.commitId ++
    encAddr64 r.changeId ++
    encList encAddr64 r.predecessors ++
    encList encAddr64 r.parents ++
    encOpt encAddr64 r.forkBase ++
    encAddr64 r.envRoot ++
    encAddr64 r.preTreeAddr ++
    encAddr64 r.nameMapAddr ++
    encOpt encAddr64 r.sourceMapAddr ++
    encOpt encAddr64 r.parserEnvAddr ++
    encOpt encAddr64 r.scopeStateAddr ++
    encOpt encAddr64 r.elabMetaAddr ++
    encOpt encAddr64 r.importMapAddr ++
    encOpt encAddr64 r.claimCtxHash ++
    encOpt encAddr64 r.evidenceAddr

def encode (r : WorkspaceRevision)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (encodeBytes r ver).toArray

/-- Decode a canonical `E9 0A` `WorkspaceRevision`, failing closed on wrong tag,
    `0xFF.*` dev version, incompatible `IxVersion`, wrong sub-kind, truncation, or trailing bytes. -/
def decode (bytes : ByteArray) : Except String WorkspaceRevision := do
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error e => throw s!"workspaceRevision: invalid TagRegistry header: {repr e}"
  | .ok h =>
    if h.tag != .workspaceRevision then
      throw s!"workspaceRevision: expected tag workspaceRevision (E9 0A), got {repr h.tag}"
    match (bytes.extract h.payloadOffset bytes.size).data.toList with
    | sk :: rest =>
      if sk != WORKSPACE_REV_SUBKIND then
        throw s!"workspaceRevision: unexpected sub-kind {sk}"
      let some (commitId, r1) := decAddr64 rest | throw "workspaceRevision: truncated commitId"
      let some (changeId, r2) := decAddr64 r1 | throw "workspaceRevision: truncated changeId"
      let some (predecessors, r3) := decList decAddr64 r2 | throw "workspaceRevision: truncated predecessors"
      let some (parents, r4) := decList decAddr64 r3 | throw "workspaceRevision: truncated parents"
      let some (forkBase, r5) := decOpt decAddr64 r4 | throw "workspaceRevision: truncated forkBase"
      let some (envRoot, r6) := decAddr64 r5 | throw "workspaceRevision: truncated envRoot"
      let some (preTreeAddr, r7) := decAddr64 r6 | throw "workspaceRevision: truncated preTreeAddr"
      let some (nameMapAddr, r8) := decAddr64 r7 | throw "workspaceRevision: truncated nameMapAddr"
      let some (sourceMapAddr, r9) := decOpt decAddr64 r8 | throw "workspaceRevision: truncated sourceMapAddr"
      let some (parserEnvAddr, r10) := decOpt decAddr64 r9 | throw "workspaceRevision: truncated parserEnvAddr"
      let some (scopeStateAddr, r11) := decOpt decAddr64 r10 | throw "workspaceRevision: truncated scopeStateAddr"
      let some (elabMetaAddr, r12) := decOpt decAddr64 r11 | throw "workspaceRevision: truncated elabMetaAddr"
      let some (importMapAddr, r13) := decOpt decAddr64 r12 | throw "workspaceRevision: truncated importMapAddr"
      let some (claimCtxHash, r14) := decOpt decAddr64 r13 | throw "workspaceRevision: truncated claimCtxHash"
      let some (evidenceAddr, r15) := decOpt decAddr64 r14 | throw "workspaceRevision: truncated evidenceAddr"
      if !r15.isEmpty then
        throw s!"workspaceRevision: {r15.length} trailing bytes"
      return {
        commitId, changeId, predecessors, parents, forkBase, envRoot,
        preTreeAddr, nameMapAddr, sourceMapAddr, parserEnvAddr,
        scopeStateAddr, elabMetaAddr, importMapAddr, claimCtxHash, evidenceAddr
      }
    | [] => throw "workspaceRevision: missing sub-kind byte"

/-- Canonical `64 B` `B2M16` content address of a `WorkspaceRevision` (`E9 0A`). -/
def address (r : WorkspaceRevision) : Address :=
  Address.b2m16Pure (r.encode)

/-- Compute a canonical `64 B` `B2M16` `nameMapAddr` over a sorted `SemTree`'s
    `(declName → declHash)` bindings (excluding unresolved conflicts, or hashing
    conflict sides deterministically). -/
def computeNameMapAddr (entries : List SemTreeEntry) : Address :=
  let payload : List UInt8 :=
    workspaceRevHeaderBytes ++ [0x14] ++ encList encSemTreeEntry entries
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Construct a `WorkspaceRevision` (`E9 0A`) bridging a JJ `Commit` in `IxStoreRepo`
    with its semantic `envRoot` and optional fork/metadata/evidence addresses. -/
def fromCommit (repo : IxStoreRepo) (c : Commit) (envRoot : Address)
    (forkBase? : Option Address := none)
    (evidenceAddr? : Option Address := none) : WorkspaceRevision :=
  let entries := treeOfCommitId repo c.commitId
  { commitId := c.commitId
    changeId := c.changeId
    predecessors := c.predecessors
    parents := c.parents
    forkBase := forkBase?
    envRoot := envRoot
    preTreeAddr := c.treeHash
    nameMapAddr := computeNameMapAddr entries
    evidenceAddr := evidenceAddr? }

end WorkspaceRevision

/-! ## 2. Curated Manifests & `513 B` `B2M16` `Ix.Margin` Inclusion Proofs (ZERO JSON) -/

/-- A binary-encoded curated manifest backed directly by `Ix.Margin.MarginTable`
    (`≤ 256` entries for path-only `≤ 513 B` proofs; `≤ 128` entries for embedded-leaf
    `≤ 513 B` proofs). -/
structure CuratedManifest where
  table : Ix.Margin.MarginTable
  deriving BEq, Repr, Inhabited

namespace CuratedManifest

/-- Canonical Merkle root of this curated manifest (`64 B` `B2M16`). -/
def root (m : CuratedManifest) : Address := m.table.root

/-- Number of deduplicated entries (`1 ≤ count ≤ 256`). -/
def size (m : CuratedManifest) : Nat := m.table.entries.size

/-- Build a curated manifest from raw `MarginEntry` items (sorts, deduplicates,
    enforces `1 ≤ count ≤ limit ≤ 256`, computes canonical `64 B` `B2M16` Merkle root). -/
def build (entries : Array Ix.Margin.MarginEntry) (proof? : Option Address := none)
    (limit : Nat := Ix.Margin.maxLeaves) : Except String CuratedManifest := do
  let tbl ← Ix.Margin.MarginTable.build entries proof? limit
  return { table := tbl }

/-- Build a curated manifest directly from all resolved declarations in commit `cid`.
    Fails closed if the commit is missing, empty, has unresolved conflicts, or exceeds `limit`. -/
def fromCommit (repo : IxStoreRepo) (cid : Address)
    (proof? : Option Address := none)
    (limit : Nat := Ix.Margin.maxLeaves) : Except String CuratedManifest := do
  let some _ := findCommit repo cid | throw "curated manifest: commit not found"
  let entries := treeOfCommitId repo cid
  let mut marginEntries : Array Ix.Margin.MarginEntry := Array.mkEmpty entries.length
  for e in entries do
    match e.val with
    | .resolved h => marginEntries := marginEntries.push { address := h, name := some e.name }
    | .conflict _ _ => throw s!"curated manifest: unresolved conflict on '{e.name}'"
  build marginEntries proof? limit

/-- Produce a compact path-only `Ix.Margin.MarginProof` serialized to `1 + 64*d ≤ 513 B`. -/
def proveInclusionBytes (m : CuratedManifest) (target : Address) : Except String ByteArray := do
  let proof ← m.table.prove target
  proof.ser

/-- Verify a serialized path-only `Ix.Margin.MarginProof` (`≤ 513 B`) against `(root, target)`. -/
def verifyInclusionBytes (root target : Address) (proofBytes : ByteArray) : Bool :=
  match Ix.Margin.MarginProof.de proofBytes with
  | .error _ => false
  | .ok p => p.verify root target

/-- Produce a compact embedded-leaf `Ix.Margin.MarginEmbeddedProof` (`65 + 64*d ≤ 513 B`,
    requires `m.size ≤ 128`). -/
def proveInclusionEmbeddedBytes (m : CuratedManifest) (target : Address) :
    Except String ByteArray := do
  let proof ← m.table.proveEmbedded target
  proof.ser

/-- Verify a serialized embedded-leaf `Ix.Margin.MarginEmbeddedProof` (`≤ 513 B`) against `root`,
    returning `some leaf` iff valid. -/
def verifyInclusionEmbeddedBytes (root : Address) (proofBytes : ByteArray) : Option Address :=
  match Ix.Margin.MarginEmbeddedProof.de proofBytes with
  | .error _ => none
  | .ok p => if p.verify root then some p.leaf else none

private def encMarginEntry (e : Ix.Margin.MarginEntry) : List UInt8 :=
  encAddr64 e.address ++ encOpt encString e.name

private def decMarginEntry (bs : List UInt8) : Option (Ix.Margin.MarginEntry × List UInt8) :=
  match decAddr64 bs with
  | none => none
  | some (addr, r1) =>
    match decOpt decString r1 with
    | some (nm?, r2) => some ({ address := addr, name := nm? }, r2)
    | none => none

/-- Canonical binary `E9 0A` (`subKind = 0x20`) encoding of `CuratedManifest` (ZERO JSON). -/
def encode (m : CuratedManifest) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let bs : List UInt8 :=
    workspaceRevHeaderBytes ver ++ [CURATED_MANIFEST_SUBKIND] ++
      encNat m.table.version ++
      encAddr64 m.table.root ++
      encOpt encAddr64 m.table.proof ++
      encList encMarginEntry m.table.entries.toList
  ByteArray.mk bs.toArray

/-- Decode and cryptographically re-verify a binary `CuratedManifest` (`E9 0A 00 06 20`).
    Fails closed on bad tag/version, empty or `> 256` entries, unsorted/duplicate addresses,
    root mismatch against recomputed `Ix.Merkle.merkleRootCanonical`, or trailing bytes. -/
def decode (bytes : ByteArray) : Except String CuratedManifest := do
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error e => throw s!"curatedManifest: invalid TagRegistry header: {repr e}"
  | .ok h =>
    if h.tag != .workspaceRevision then
      throw s!"curatedManifest: expected tag workspaceRevision (E9 0A), got {repr h.tag}"
    match (bytes.extract h.payloadOffset bytes.size).data.toList with
    | sk :: rest =>
      if sk != CURATED_MANIFEST_SUBKIND then
        throw s!"curatedManifest: unexpected sub-kind {sk}"
      let some (version, r1) := decNat rest | throw "curatedManifest: truncated version"
      if version != 1 then
        throw s!"curatedManifest: unsupported manifest version {version}"
      let some (declaredRoot, r2) := decAddr64 r1 | throw "curatedManifest: truncated root"
      let some (proof?, r3) := decOpt decAddr64 r2 | throw "curatedManifest: truncated proof"
      let some (entryList, r4) := decList decMarginEntry r3 | throw "curatedManifest: truncated entries"
      if !r4.isEmpty then
        throw s!"curatedManifest: {r4.length} trailing bytes"
      let entries := entryList.toArray
      if entries.isEmpty then
        throw "curatedManifest: entries must be non-empty"
      if entries.size > Ix.Margin.maxLeaves then
        throw s!"curatedManifest: {entries.size} entries exceeds maximum {Ix.Margin.maxLeaves}"
      for i in [1:entries.size] do
        if entries[i - 1]!.address.cmpBytes entries[i]!.address != .lt then
          throw s!"curatedManifest: entries not strictly sorted by address at index {i}"
      let some computedRoot := Ix.Merkle.merkleRootCanonical (entries.map (·.address))
        | throw "curatedManifest: failed to recompute canonical root"
      if computedRoot != declaredRoot then
        throw s!"curatedManifest: root mismatch (declared {declaredRoot}, computed {computedRoot})"
      return { table := { version, root := declaredRoot, entries, proof := proof? } }
    | [] => throw "curatedManifest: missing sub-kind byte"

/-- Canonical `64 B` `B2M16` address of this binary `CuratedManifest`. -/
def address (m : CuratedManifest) : Address :=
  Address.b2m16Pure m.encode

end CuratedManifest

end IxDE.Store
