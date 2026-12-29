import Std.Sync.Mutex
import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.PreIxon.Core
import Ix.Frontend.Elab.ImportBridge
import Ix.Frontend.ImportManifestV2

/-!
# `IxDE.Elab.WarmEnv` — Warm Frozen `LoadedImportEnv` Cache (`E9 1C`), Frozen-Base/Overlay Split & Cancellation

Implements the IxDE 0.7 §7.1 warm elaboration data plane:
1. **Cooperative Cancellation (`CancelToken`):**
   Thread-safe cancellation flag + atomic heartbeat counter (`leap` `LSP_CANCELLED` discipline)
   checked before/during import loading, elaboration, and tactic attempts.
2. **`E9 1C` (`importEnvSnapshot`) Binary Wire Codec (ZERO JSON!):**
   Canonical `Ix.TagRegistry` header `[0xE9, 0x1C, major, minor, subKind]` validated via
   `Ix.TagRegistry.peekHeader` (rejecting wrong tag, `0xFF.*` dev version, trailing bytes,
   and tampered `64 B` `B2M16` commitment digests).
3. **Frozen-Base + Mutable-Overlay Split (`FrozenImportBase` / `ElabOverlay` / `LayeredElabEnv`):**
   `leap`-style immutable frozen `LoadedImportEnv` base shared read-only across concurrent
   lanes paired with tiny lane-local mutable overlays (O(1) fork, zero copying of imported
   constants/instances/simp/struct tables, O(1) `PostponeState` construction).
4. **Concurrent `WarmEnvCache` (`Std.Mutex`-guarded):**
   Keyed by `(importsAddr : Address, currModule, isModuleFile, inPublicScope)` (respecting
   R8 collision boundaries!) so multiple lanes sharing imports hit the frozen base in O(1)
   with exact hit/miss/eviction telemetry.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Elab.WarmEnv

open _root_.Ix
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.Elab.Meta
open _root_.Ix.Frontend.Elab.V2
open _root_.Ix.Frontend.Elab.ImportBridge
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.VerifyElabV2
open IxDE.PreIxon

/-! ## Section 1: Cooperative Cancellation (`CancelToken`) -/

/-- Cooperative cancellation token with monotonic heartbeat counter (`leap` pattern). -/
structure CancelToken where
  cancelled : IO.Ref Bool
  heartbeat : IO.Ref Nat

namespace CancelToken

def new : IO CancelToken := do
  let cancelled ← IO.mkRef false
  let heartbeat ← IO.mkRef 0
  pure { cancelled, heartbeat }

def cancel (tok : CancelToken) : IO Unit :=
  tok.cancelled.set true

def isCancelled (tok : CancelToken) : IO Bool :=
  tok.cancelled.get

def tick (tok : CancelToken) : IO Nat := do
  let n ← tok.heartbeat.modifyGet fun k => (k + 1, k + 1)
  pure n

def check (tok? : Option CancelToken) (phase : String := "elab") : IO (Except String Unit) := do
  match tok? with
  | none => pure (.ok ())
  | some tok =>
    if ← tok.isCancelled then
      pure (.error s!"CANCELLED: cooperative cancellation triggered during {phase}")
    else
      let _ ← tok.tick
      pure (.ok ())

end CancelToken

/-! ## Section 2: `E9 1C` (`importEnvSnapshot`) Binary Wire Codec (ZERO JSON) -/

/-- `Ix.TagRegistry` Bank `0xE9` lead byte (`importEnvSnapshot` = `E9 1C`). -/
def IMPORT_ENV_SNAPSHOT_B0 : UInt8 := 0xE9
def IMPORT_ENV_SNAPSHOT_B1 : UInt8 := 0x1C
def IMPORT_ENV_SNAPSHOT_SUBKIND_V1 : UInt8 := 0x01

/-- 5-byte canonical `E9 1C` wire header (`[0xE9, 0x1C, major, minor, 0x01]`). -/
def importEnvSnapshotHeader (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  [IMPORT_ENV_SNAPSHOT_B0, IMPORT_ENV_SNAPSHOT_B1, ver.major, ver.minor, IMPORT_ENV_SNAPSHOT_SUBKIND_V1]

/-- Producer-side pre-indexed `LoadedImportEnv` snapshot (`E9 1C`, ZERO JSON).
    Pins `importsAddr`, visibility scope, counts, canonical `ImportManifestV2` bytes,
    `RoleTableV6` bytes, module graph, hidden targets, and self-verifying `64 B` `B2M16` digest. -/
structure ImportEnvSnapshot where
  importsAddr    : Address
  currModule     : String
  isModuleFile   : Bool
  inPublicScope  : Bool
  importedCount  : Nat
  hiddenFiltered : Nat
  opaqueMasked   : Nat
  manifestBytes  : ByteArray
  roleTableBytes : ByteArray
  moduleGraph    : List (String × List ImportEdge) := []
  hiddenTargets  : List String := []
  deriving BEq, Repr, Inhabited

private def encBool (b : Bool) : List UInt8 := [if b then 1 else 0]

private def decBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: rest => some (false, rest)
  | 1 :: rest => some (true, rest)
  | _ => none

private def encBytes (bs : ByteArray) : List UInt8 :=
  encNat bs.size ++ bs.data.toList

private def decBytes (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  match decNat bs with
  | none => none
  | some (len, r1) =>
    match takeBytesAux len r1 [] with
    | none => none
    | some (raw, r2) => some (ByteArray.mk raw.toArray, r2)

private def encImportEdge (e : ImportEdge) : List UInt8 :=
  encString e.target ++ encBool e.isExported ++ encBool e.importAll ++ encBool e.isMeta

private def decImportEdge (bs : List UInt8) : Option (ImportEdge × List UInt8) := do
  let (target, r1) ← decString bs
  let (isExported, r2) ← decBool r1
  let (importAll, r3) ← decBool r2
  let (isMeta, r4) ← decBool r3
  pure ({ target, isExported, importAll, isMeta }, r4)

private def encModGraphEntry (entry : String × List ImportEdge) : List UInt8 :=
  encString entry.1 ++ encList encImportEdge entry.2

private def decModGraphEntry (bs : List UInt8) : Option ((String × List ImportEdge) × List UInt8) := do
  let (modNm, r1) ← decString bs
  let (edges, r2) ← decList decImportEdge r1
  pure ((modNm, edges), r2)

namespace ImportEnvSnapshot

/-- Payload bytes hashed by `snapshotDigest` and wrapped inside the `E9 1C` envelope. -/
def payloadBytes (s : ImportEnvSnapshot) : List UInt8 :=
  encAddr64 s.importsAddr ++
  encString s.currModule ++
  encBool s.isModuleFile ++
  encBool s.inPublicScope ++
  encNat s.importedCount ++
  encNat s.hiddenFiltered ++
  encNat s.opaqueMasked ++
  encBytes s.manifestBytes ++
  encBytes s.roleTableBytes ++
  encList encModGraphEntry s.moduleGraph ++
  encList encString s.hiddenTargets

/-- Canonical `64 B` `B2M16` commitment digest over `s.payloadBytes`. -/
def digest (s : ImportEnvSnapshot) : Address :=
  Address.b2m16Pure (ByteArray.mk s.payloadBytes.toArray)

/-- Encode `ImportEnvSnapshot` as a canonical `E9 1C` (`importEnvSnapshot`) binary envelope
    carrying `[0xE9, 0x1C, major, minor, 0x01] ++ digest(64B) ++ payload`. -/
def encode (s : ImportEnvSnapshot) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let payload := s.payloadBytes
  let dig := Address.b2m16Pure (ByteArray.mk payload.toArray)
  ByteArray.mk (importEnvSnapshotHeader ver ++ encAddr64 dig ++ payload).toArray

/-- Decode and authenticate an `E9 1C` `ImportEnvSnapshot` binary envelope.
    Fails closed on wrong `TagRegistry` tag, `0xFF.*` dev version, wrong sub-kind,
    truncation, trailing bytes, invalid `ImportManifestV2`, or `64 B` `B2M16` digest mismatch! -/
def decode (bytes : ByteArray) : Except String ImportEnvSnapshot := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"importEnvSnapshot: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .importEnvSnapshot do
    throw s!"importEnvSnapshot: expected tag importEnvSnapshot (E9 1C), got {repr hdr.tag}"
  let body := (bytes.extract hdr.payloadOffset bytes.size).data.toList
  match body with
  | sk :: rest =>
    unless sk == IMPORT_ENV_SNAPSHOT_SUBKIND_V1 do
      throw s!"importEnvSnapshot: unsupported sub-kind {sk}"
    let some (declaredDig, payload) := decAddr64 rest
      | throw "importEnvSnapshot: truncated 64 B commitment digest"
    let actualDig := Address.b2m16Pure (ByteArray.mk payload.toArray)
    unless actualDig == declaredDig do
      throw "importEnvSnapshot: B2M16 commitment digest mismatch (tampered snapshot)"
    let some (importsAddr, r1) := decAddr64 payload | throw "importEnvSnapshot: truncated importsAddr"
    let some (currModule, r2) := decString r1 | throw "importEnvSnapshot: truncated currModule"
    let some (isModuleFile, r3) := decBool r2 | throw "importEnvSnapshot: truncated isModuleFile"
    let some (inPublicScope, r4) := decBool r3 | throw "importEnvSnapshot: truncated inPublicScope"
    let some (importedCount, r5) := decNat r4 | throw "importEnvSnapshot: truncated importedCount"
    let some (hiddenFiltered, r6) := decNat r5 | throw "importEnvSnapshot: truncated hiddenFiltered"
    let some (opaqueMasked, r7) := decNat r6 | throw "importEnvSnapshot: truncated opaqueMasked"
    let some (manifestBytes, r8) := decBytes r7 | throw "importEnvSnapshot: truncated manifestBytes"
    let some (roleTableBytes, r9) := decBytes r8 | throw "importEnvSnapshot: truncated roleTableBytes"
    let some (moduleGraph, r10) := decList decModGraphEntry r9 | throw "importEnvSnapshot: truncated moduleGraph"
    let some (hiddenTargets, r11) := decList decString r10 | throw "importEnvSnapshot: truncated hiddenTargets"
    unless r11.isEmpty do
      throw s!"importEnvSnapshot: {r11.length} trailing bytes after payload"
    -- Re-verify embedded `ImportManifestV2` digest matches `importsAddr` fail-closed!
    if !manifestBytes.isEmpty then
      let m ← decodeImportManifestV2 manifestBytes
      validateManifestV2 m importsAddr
    pure {
      importsAddr, currModule, isModuleFile, inPublicScope,
      importedCount, hiddenFiltered, opaqueMasked,
      manifestBytes, roleTableBytes, moduleGraph, hiddenTargets
    }
  | [] => throw "importEnvSnapshot: missing sub-kind byte"

end ImportEnvSnapshot

/-! ## Section 3: Frozen-Base + Mutable-Overlay Split (`leap` Pattern) -/

/-- Collision-boundary-safe cache key (`R8`): pins `64 B` `B2M16` `importsAddr` together with
    module visibility scope `(currModule, isModuleFile, inPublicScope)` so a private-scope
    `LoadedImportEnv` is NEVER handed to a public-scope or different-module consumer! -/
structure WarmScopeKey where
  importsAddr   : Address
  currModule    : String
  isModuleFile  : Bool
  inPublicScope : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Compute a canonical `64 B` `B2M16` lookup digest for `WarmScopeKey`. -/
def WarmScopeKey.digest (k : WarmScopeKey) : Address :=
  let raw : List UInt8 :=
    encAddr64 k.importsAddr ++ encString k.currModule ++
    encBool k.isModuleFile ++ encBool k.inPublicScope
  Address.b2m16Pure (ByteArray.mk raw.toArray)

/-- Immutable frozen imported environment shared read-only across concurrent agent lanes
    without ever copying or re-indexing dependencies. -/
structure FrozenImportBase where
  key          : WarmScopeKey
  loaded       : LoadedImportEnv
  bundle?      : Option ImportBundleV2 := none
  snapshotAddr : Address
  deriving Inhabited

namespace FrozenImportBase

def importsAddr (b : FrozenImportBase) : Address := b.key.importsAddr

/-- Build an `E9 1C` `ImportEnvSnapshot` metadata record from a frozen base. -/
def toSnapshot (b : FrozenImportBase) : ImportEnvSnapshot :=
  let manifestBytes := match b.loaded.manifest? with
    | some m => encodeImportManifestV2 m
    | none => ByteArray.empty
  let (roleTableBytes, moduleGraph, hiddenTargets) := match b.bundle? with
    | some bdl => (bdl.roleTableBytes, bdl.moduleGraph, bdl.hiddenTargets)
    | none => (ByteArray.empty, [], [])
  { importsAddr := b.key.importsAddr
    currModule := b.key.currModule
    isModuleFile := b.key.isModuleFile
    inPublicScope := b.key.inPublicScope
    importedCount := b.loaded.importedCount
    hiddenFiltered := b.loaded.hiddenFiltered
    opaqueMasked := b.loaded.opaqueMasked
    manifestBytes, roleTableBytes, moduleGraph, hiddenTargets }

end FrozenImportBase

/-- Tiny mutable lane-local overlay sitting atop an immutable `FrozenImportBase`
    (`leap` frozen-base/overlay split). -/
structure ElabOverlay where
  consts           : NameMap Ix.ConstantInfo          := NameMap.empty
  constOrder       : List Ix.Name                     := []
  structTable      : NameMap StructInfo               := NameMap.empty
  classSet         : NameSet                          := NameSet.empty
  instances        : List InstanceEntry               := []
  instancesByClass : NameMap (List InstanceEntry)     := NameMap.empty
  reducibility     : ReducibilityTable                := ReducibilityTable.empty
  simpLemmas       : List Ix.Name                     := []
  removedConsts    : List Ix.Name                     := []
  revision         : Nat                              := 0
  deriving Repr, Inhabited

namespace ElabOverlay

def empty : ElabOverlay := {}

def addConst (ov : ElabOverlay) (ci : Ix.ConstantInfo) : ElabOverlay :=
  let nm := (Expr.ConstantInfo.getCnstPure ci).name
  let order' := if ov.consts.contains nm then ov.constOrder else nm :: ov.constOrder
  { ov with
    consts := ov.consts.insert nm ci
    constOrder := order'
    removedConsts := ov.removedConsts.filter (· != nm)
    revision := ov.revision + 1 }

def removeConst (ov : ElabOverlay) (nm : Ix.Name) : ElabOverlay :=
  { ov with
    removedConsts := if ov.removedConsts.contains nm then ov.removedConsts else nm :: ov.removedConsts
    revision := ov.revision + 1 }

def addStructInfo (ov : ElabOverlay) (si : StructInfo) : ElabOverlay :=
  { ov with
    structTable := ov.structTable.insert si.structName si
    classSet := if si.isClass then ov.classSet.insert si.structName else ov.classSet
    revision := ov.revision + 1 }

def addInstance (ov : ElabOverlay) (ie : InstanceEntry) : ElabOverlay :=
  let prev := (ov.instancesByClass.get? ie.className).getD []
  { ov with
    instances := ie :: ov.instances
    instancesByClass := ov.instancesByClass.insert ie.className (ie :: prev)
    classSet := ov.classSet.insert ie.className
    revision := ov.revision + 1 }

def setReducibility (ov : ElabOverlay) (nm : Ix.Name) (st : ReducibilityStatus) : ElabOverlay :=
  { ov with
    reducibility := ov.reducibility.setStatus nm st
    revision := ov.revision + 1 }

end ElabOverlay

/-- Layered elaboration environment combining a shared read-only `FrozenImportBase`
    with an isolated lane-local `ElabOverlay`. Forking a lane is O(1) (`forkOverlay`). -/
structure LayeredElabEnv where
  base    : FrozenImportBase
  overlay : ElabOverlay := ElabOverlay.empty
  deriving Inhabited

namespace LayeredElabEnv

def ofBase (base : FrozenImportBase) : LayeredElabEnv :=
  { base, overlay := ElabOverlay.empty }

/-- O(1) lane fork sharing the exact same immutable `FrozenImportBase` in memory. -/
def forkOverlay (env : LayeredElabEnv) : LayeredElabEnv :=
  { base := env.base, overlay := env.overlay }

/-- O(1) layered lookup: overlay shadows base; tombstones hide base entries cleanly. -/
def find? (env : LayeredElabEnv) (nm : Ix.Name) : Option Ix.ConstantInfo :=
  if env.overlay.removedConsts.contains nm then none
  else match env.overlay.consts.get? nm with
    | some ci => some ci
    | none    => env.base.loaded.elabEnv.find? nm

def contains (env : LayeredElabEnv) (nm : Ix.Name) : Bool :=
  (env.find? nm).isSome

def addConst (env : LayeredElabEnv) (ci : Ix.ConstantInfo) : LayeredElabEnv :=
  { env with overlay := env.overlay.addConst ci }

def removeConst (env : LayeredElabEnv) (nm : Ix.Name) : LayeredElabEnv :=
  { env with overlay := env.overlay.removeConst nm }

def addStructInfo (env : LayeredElabEnv) (si : StructInfo) : LayeredElabEnv :=
  { env with overlay := env.overlay.addStructInfo si }

def addInstance (env : LayeredElabEnv) (ie : InstanceEntry) : LayeredElabEnv :=
  { env with overlay := env.overlay.addInstance ie }

/-- Materialize `base + overlay` into a standalone `IxElabEnv` without mutating `base`. -/
def materializeElabEnv (env : LayeredElabEnv) : IxElabEnv :=
  let baseEnv := env.base.loaded.elabEnv
  let env1 := env.overlay.constOrder.reverse.foldl (fun acc nm =>
    if env.overlay.removedConsts.contains nm then acc
    else match env.overlay.consts.get? nm with
      | some ci => acc.addConst ci
      | none    => acc) baseEnv
  let env2 := env.overlay.structTable.toList.foldl (fun acc (_, si) => acc.addStructInfo si) env1
  let env3 := env.overlay.instances.reverse.foldl (fun acc ie => acc.addInstance ie) env2
  env3

/-- Initialize a `PostponeState` reusing `base.loaded`'s pre-built `InstanceDiscrTree`,
    `ClassRegistry`, and `ReducibilityTable` in O(1), merged with overlay reducibility! -/
def toPostponeState (env : LayeredElabEnv) (cfg : MetaV2Config := {}) : PostponeState :=
  let mergedRed := env.overlay.reducibility.statuses.foldl
    (fun acc k v => acc.setStatus k v) env.base.loaded.reducibility
  let elabEnv := env.materializeElabEnv
  { metaState := MetaV2State.ofElabState { env := elabEnv } mergedRed
    cfg
    idt := env.base.loaded.instanceTree
    reg := env.base.loaded.classRegistry
    filter := InstanceFilter.empty
    xcache := CrossDeclCache.empty }

end LayeredElabEnv

/-! ## Section 4: Thread-Safe `WarmEnvCache` Keyed by `importsAddr : Ix.Address` -/

/-- Telemetry snapshot of `WarmEnvCache`. -/
structure WarmEnvStats where
  entries   : Nat := 0
  hits      : Nat := 0
  misses    : Nat := 0
  evictions : Nat := 0
  deriving BEq, Repr, Inhabited

private structure WarmEnvCacheInner where
  byScopeKey   : Std.HashMap Address FrozenImportBase := {}
  insertionFifo : List Address := []
  maxEntries   : Nat := 64
  hits         : Nat := 0
  misses       : Nat := 0
  evictions    : Nat := 0

/-- Concurrent `Std.Mutex`-guarded cache of frozen `LoadedImportEnv` bases keyed by
    `WarmScopeKey` (`importsAddr : Address` + module visibility scope). -/
structure WarmEnvCache where
  state : Std.Mutex WarmEnvCacheInner

namespace WarmEnvCache

def new (maxEntries : Nat := 64) : IO WarmEnvCache := do
  let m ← Std.Mutex.new { maxEntries := max 1 maxEntries }
  pure { state := m }

def stats (cache : WarmEnvCache) : IO WarmEnvStats :=
  cache.state.atomically do
    let st ← get
    pure {
      entries := st.byScopeKey.size
      hits := st.hits
      misses := st.misses
      evictions := st.evictions
    }

def lookup? (cache : WarmEnvCache) (key : WarmScopeKey) : IO (Option FrozenImportBase) := do
  let kDig := key.digest
  cache.state.atomically do
    let st ← get
    match st.byScopeKey[kDig]? with
    | some base =>
      set { st with hits := st.hits + 1 }
      pure (some base)
    | none =>
      pure none

def insertBase (cache : WarmEnvCache) (base : FrozenImportBase) : IO Unit := do
  let kDig := base.key.digest
  cache.state.atomically do
    let mut st ← get
    if st.byScopeKey.contains kDig then
      set { st with byScopeKey := st.byScopeKey.insert kDig base }
    else
      if st.byScopeKey.size ≥ st.maxEntries then
        match st.insertionFifo with
        | oldest :: rest =>
          st := { st with
            byScopeKey := st.byScopeKey.erase oldest
            insertionFifo := rest
            evictions := st.evictions + 1 }
        | [] => pure ()
      set { st with
        byScopeKey := st.byScopeKey.insert kDig base
        insertionFifo := st.insertionFifo ++ [kDig] }

/-- Look up or load an authenticated `ImportBundleV2` into the warm frozen cache.
    Returns `(frozenBase, isCacheHit)`:
    - **Cache HIT (`true`):** zero dependency re-loading or re-indexing; returns shared frozen base in O(1).
    - **Cache MISS (`false`):** checks `CancelToken`, validates & indexes via `loadFromImportBundleV2`,
      caches the frozen base, and returns it! -/
def getOrLoadBundle (cache : WarmEnvCache)
    (bundle : ImportBundleV2)
    (expectedImportsAddr : Address)
    (currModule : String)
    (isModuleFile : Bool)
    (directEdges : List ImportEdge)
    (extraMeta : ImportedMetadata := {})
    (inPublicScope : Bool := false)
    (cancel? : Option CancelToken := none) : IO (Except String (FrozenImportBase × Bool)) := do
  match ← CancelToken.check cancel? "warm-env-lookup" with
  | .error msg => return .error msg
  | .ok () => pure ()

  let key : WarmScopeKey := {
    importsAddr := expectedImportsAddr
    currModule, isModuleFile, inPublicScope
  }
  let kDig := key.digest

  let hit? ← cache.state.atomically do
    let st ← get
    match st.byScopeKey[kDig]? with
    | some base =>
      set { st with hits := st.hits + 1 }
      pure (some base)
    | none =>
      set { st with misses := st.misses + 1 }
      pure none

  if let some base := hit? then
    return .ok (base, true)

  match ← CancelToken.check cancel? "warm-env-load-bundle" with
  | .error msg => return .error msg
  | .ok () => pure ()

  match loadFromImportBundleV2 bundle expectedImportsAddr currModule isModuleFile directEdges extraMeta inPublicScope with
  | .error e => return .error e
  | .ok loaded =>
    match ← CancelToken.check cancel? "warm-env-commit" with
    | .error msg => return .error msg
    | .ok () => pure ()
    let tmpBase : FrozenImportBase := {
      key, loaded, bundle? := some bundle, snapshotAddr := Address.zero
    }
    let snap := tmpBase.toSnapshot
    let base := { tmpBase with snapshotAddr := snap.digest }
    cache.insertBase base
    return .ok (base, false)

/-- Look up or load a raw constant array (`Ix.ConstantInfo`) under a caller-supplied
    `64 B` `B2M16` `importsAddr` key. -/
def getOrLoadConstArray (cache : WarmEnvCache)
    (importsAddr : Address)
    (consts : Array Ix.ConstantInfo)
    (visEnv : VisibilityEnv)
    (metaInfo : ImportedMetadata := {})
    (baseParserEnv : IxParserEnv := defaultParserEnv)
    (inPublicScope : Bool := false)
    (cancel? : Option CancelToken := none) : IO (Except String (FrozenImportBase × Bool)) := do
  match ← CancelToken.check cancel? "warm-env-raw-lookup" with
  | .error msg => return .error msg
  | .ok () => pure ()

  let key : WarmScopeKey := {
    importsAddr
    currModule := visEnv.currModule
    isModuleFile := visEnv.isModuleFile
    inPublicScope
  }
  let kDig := key.digest

  let hit? ← cache.state.atomically do
    let st ← get
    match st.byScopeKey[kDig]? with
    | some base =>
      set { st with hits := st.hits + 1 }
      pure (some base)
    | none =>
      set { st with misses := st.misses + 1 }
      pure none

  if let some base := hit? then
    return .ok (base, true)

  let loaded0 := loadFromConstArray consts visEnv metaInfo baseParserEnv inPublicScope
  let loaded := { loaded0 with importsAddr? := some importsAddr }
  let tmpBase : FrozenImportBase := { key, loaded, bundle? := none, snapshotAddr := Address.zero }
  let base := { tmpBase with snapshotAddr := tmpBase.toSnapshot.digest }
  cache.insertBase base
  return .ok (base, false)

def invalidate (cache : WarmEnvCache) (key : WarmScopeKey) : IO Unit := do
  let kDig := key.digest
  cache.state.atomically do
    let st ← get
    set { st with
      byScopeKey := st.byScopeKey.erase kDig
      insertionFifo := st.insertionFifo.filter (· != kDig) }

def clear (cache : WarmEnvCache) : IO Unit :=
  cache.state.atomically do
    let st ← get
    set { st with byScopeKey := {}, insertionFifo := [] }

end WarmEnvCache

/-! ## Section 5: Machine-Checked `E9 1C` Wire & Overlay Soundness Theorems -/

theorem importEnvSnapshot_digest_size (s : ImportEnvSnapshot) :
    s.digest.hash.size = 64 :=
  Address.b2m16Pure_size _

theorem warmScopeKey_digest_size (k : WarmScopeKey) :
    k.digest.hash.size = 64 :=
  Address.b2m16Pure_size _

theorem importEnvSnapshot_rejects_dev_version :
    (ImportEnvSnapshot.decode (ByteArray.mk #[0xE9, 0x1C, 0xFF, 0x00, 0x01])).isOk = false := by
  decide

theorem importEnvSnapshot_rejects_wrong_tag :
    (ImportEnvSnapshot.decode (ByteArray.mk #[0xE9, 0x1D, 0x00, 0x06, 0x01])).isOk = false := by
  decide

theorem layeredElabEnv_fork_shares_base (env : LayeredElabEnv) :
    env.forkOverlay.base = env.base := rfl

theorem layeredElabEnv_removed_hides_base (base : FrozenImportBase) (nm : Ix.Name)
    (hRefl : (nm == nm) = true) :
    ((LayeredElabEnv.ofBase base).removeConst nm).find? nm = none := by
  simp [LayeredElabEnv.ofBase, LayeredElabEnv.removeConst, LayeredElabEnv.find?,
    ElabOverlay.removeConst, ElabOverlay.empty, hRefl]

end IxDE.Elab.WarmEnv
