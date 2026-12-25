/-
  # Deterministic `v0.5 -> v1.0` Migration & `E9 11` Manifest (`Ix.Migrate.V05ToV10`)

  Wire format of `MigrationManifest` (`Ix.TagRegistry.ObjectTag.migrationManifest`,
  `[0xE9, 0x11, 0x00, 0x06]`), matching `crates/ixon/src/migrate_v05_v10.rs`
  byte-for-byte:
  ```text
  [0xE9, 0x11, 0x00, 0x06]
  source_env_root : 32 B     (v0.5 BLAKE3 canonical Merkle root)
  target_env_root : 64 B     (v1.0 B2M16 / MerkleV1 canonical Merkle root)
  entry_count     : TagN(0)
  entries         : entry_count * (old_addr[32], new_addr[64], kind:u8)
  ```
  Entries are strictly sorted by `(old_addr, kind)` with zero duplicates so
  identical migrations always produce bit-identical `E9 11` manifests.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Address.Pure
public import Ix.Merkle
public import Ix.Ixon
public import Ix.Claim
public import Ix.Store
public import Std.Data.HashMap

set_option autoImplicit false

public section

namespace Ix.Migrate.V05ToV10

open Ixon

/-- Object category recorded in an `E9 11` migration manifest entry. -/
inductive MigratedKind where
  | const  -- 0
  | blob   -- 1
  | comm   -- 2
  | claim  -- 3
  | name   -- 4
  deriving BEq, DecidableEq, Repr, Inhabited, Ord

namespace MigratedKind

def toUInt8 : MigratedKind → UInt8
  | .const => 0
  | .blob  => 1
  | .comm  => 2
  | .claim => 3
  | .name  => 4

def ofUInt8? : UInt8 → Option MigratedKind
  | 0 => some .const
  | 1 => some .blob
  | 2 => some .comm
  | 3 => some .claim
  | 4 => some .name
  | _ => none

end MigratedKind

/-- One deterministic mapping from a `v0.5` 32-byte address to its `v1.0` 64-byte address. -/
structure MigrationEntry where
  oldAddr : AddressV05
  newAddr : AddressV1
  kind : MigratedKind
  deriving BEq, Repr, Inhabited

/-- Canonical `E9 11` migration manifest. -/
structure MigrationManifest where
  version : IxVersion := IxVersion.current
  sourceEnvRoot : AddressV05
  targetEnvRoot : AddressV1
  entries : Array MigrationEntry
  deriving BEq, Repr, Inhabited

private def entryCmp (a b : MigrationEntry) : Ordering :=
  match a.oldAddr.cmpBytes b.oldAddr with
  | .eq =>
    match compare a.kind.toUInt8 b.kind.toUInt8 with
    | .eq => Address.cmpBytes a.newAddr b.newAddr
    | o => o
  | o => o

private def entryKeyLt (a b : MigrationEntry) : Bool :=
  match a.oldAddr.cmpBytes b.oldAddr with
  | .lt => true
  | .gt => false
  | .eq => a.kind.toUInt8 < b.kind.toUInt8

private def checkStrictlySorted (entries : Array MigrationEntry) : Except String Unit := do
  for i in [1:entries.size] do
    if !(entryKeyLt entries[i - 1]! entries[i]!) then
      throw s!"MigrationManifest: entries at {i - 1} and {i} are not strictly sorted by (oldAddr, kind)"

private def zeroAddr32 : AddressV05 := AddressV05.zero

private def leafHashV05 (a : AddressV05) : AddressV05 :=
  AddressV05.blake3Pure (ByteArray.mk #[0x00] ++ a.hash)

private def nodeHashV05 (l r : AddressV05) : AddressV05 :=
  AddressV05.blake3Pure (ByteArray.mk #[0x01] ++ l.hash ++ r.hash)

private def reduceLevelV05 (level : Array AddressV05) : Array AddressV05 :=
  Array.ofFn (n := (level.size + 1) / 2) fun ⟨k, hk⟩ =>
    let l := level[2 * k]'(by omega)
    let r := if h : 2 * k + 1 < level.size then level[2 * k + 1]'h else zeroAddr32
    nodeHashV05 l r

private def buildTreeV05 (level : Array AddressV05) : AddressV05 :=
  if _ : level.size ≤ 1 then level[0]!
  else buildTreeV05 (reduceLevelV05 level)
termination_by level.size
decreasing_by
  simp [reduceLevelV05]
  omega

private def merkleRootCanonicalV05 (leaves : Array AddressV05) : Option AddressV05 :=
  let sorted := leaves.qsort fun a b => a.cmpBytes b == .lt
  let dedup : Array AddressV05 := Id.run do
    if sorted.isEmpty then return #[]
    let mut out : Array AddressV05 := (Array.emptyWithCapacity sorted.size).push sorted[0]!
    for i in [1:sorted.size] do
      if !(sorted[i]! == sorted[i - 1]!) then
        out := out.push sorted[i]!
    return out
  if dedup.isEmpty then none
  else if dedup.size == 1 then some (leafHashV05 dedup[0]!)
  else some (buildTreeV05 (dedup.map leafHashV05))

/-- Build a canonical sorted manifest, rejecting duplicate `(oldAddr, kind)` entries
and wrong address widths. -/
def build (sourceEnvRoot : AddressV05) (targetEnvRoot : AddressV1)
    (entries : Array MigrationEntry) : Except String MigrationManifest := do
  if sourceEnvRoot.hash.size != 32 then
    throw s!"MigrationManifest: sourceEnvRoot has {sourceEnvRoot.hash.size} bytes, expected 32"
  if targetEnvRoot.hash.size != 64 then
    throw s!"MigrationManifest: targetEnvRoot has {targetEnvRoot.hash.size} bytes, expected 64"
  for e in entries do
    if e.oldAddr.hash.size != 32 then
      throw s!"MigrationManifest: oldAddr has {e.oldAddr.hash.size} bytes, expected 32"
    if e.newAddr.hash.size != 64 then
      throw s!"MigrationManifest: newAddr has {e.newAddr.hash.size} bytes, expected 64"
  let sorted := entries.qsort fun a b => entryCmp a b == .lt
  checkStrictlySorted sorted
  return { version := IxVersion.current, sourceEnvRoot, targetEnvRoot, entries := sorted }

/-- Build a canonical manifest directly from unsorted `(oldAddr, newAddr, kind)`
entries, computing both `Merkle` v0.5 and `MerkleV1` (128 B single-block) roots. -/
def fromEntries (entries : Array MigrationEntry) : Except String MigrationManifest := do
  let oldAddrs := entries.map (·.oldAddr)
  let newAddrs := entries.map (·.newAddr)
  let srcRoot := (merkleRootCanonicalV05 oldAddrs).getD zeroAddr32
  let dstRoot := (Ix.Merkle.merkleRootCanonicalV1 newAddrs).getD AddressV1.zero
  build srcRoot dstRoot entries

/-- Serialize a `MigrationManifest` to canonical `E9 11` wire bytes. -/
def encode (m : MigrationManifest) : Except String ByteArray := do
  if m.sourceEnvRoot.hash.size != 32 then
    throw s!"MigrationManifest.encode: sourceEnvRoot width {m.sourceEnvRoot.hash.size} != 32"
  if m.targetEnvRoot.hash.size != 64 then
    throw s!"MigrationManifest.encode: targetEnvRoot width {m.targetEnvRoot.hash.size} != 64"
  for e in m.entries do
    if e.oldAddr.hash.size != 32 || e.newAddr.hash.size != 64 then
      throw "MigrationManifest.encode: invalid entry address width"
  checkStrictlySorted m.entries
  let hdr := Ix.TagRegistry.encodeHeader .migrationManifest m.version
  let body := runPut do
    putBytes hdr
    putBytes m.sourceEnvRoot.hash
    putBytes m.targetEnvRoot.hash
    putTagN 0 0 m.entries.size.toUInt64
    for e in m.entries do
      putBytes e.oldAddr.hash
      putBytes e.newAddr.hash
      putU8 e.kind.toUInt8
  return body

/-- Decode and strictly validate an `E9 11` `MigrationManifest` wire buffer. -/
def decode (bytes : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except String MigrationManifest := do
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) (maxMinor? := maxMinor?) with
  | .error e => throw s!"MigrationManifest.decode: bad header: {repr e}"
  | .ok h =>
    if h.tag != .migrationManifest then
      throw s!"MigrationManifest.decode: expected E9 11 MigrationManifest, got {repr h.tag}"
    let ver := h.version?.getD IxVersion.current
    let payload := bytes.extract h.payloadOffset bytes.size
    runGetExact (do
      let srcBytes ← getBytes 32
      let dstBytes ← getBytes 64
      let count := (← getTagN 0).value.toNat
      let entryWidth := 97
      let st ← get
      if count * entryWidth != st.bytes.size - st.idx then
        throw s!"MigrationManifest.decode: expected {count * entryWidth} entry bytes, got {st.bytes.size - st.idx}"
      let mut entries : Array MigrationEntry := Array.mkEmpty count
      for i in [0:count] do
        let oldBs ← getBytes 32
        let newBs ← getBytes 64
        let kindByte ← getU8
        let some kind := MigratedKind.ofUInt8? kindByte
          | throw s!"MigrationManifest.decode: invalid kind byte {kindByte}"
        let e : MigrationEntry := { oldAddr := ⟨oldBs⟩, newAddr := ⟨newBs⟩, kind }
        if i > 0 then
          if !(entryKeyLt entries[i - 1]! e) then
            throw s!"MigrationManifest.decode: entries not strictly sorted at {i}"
        entries := entries.push e
      pure {
        version := ver
        sourceEnvRoot := ⟨srcBytes⟩
        targetEnvRoot := ⟨dstBytes⟩
        entries
      }) payload

/-- Compute the 64-byte `B2M16` content address of a canonical `E9 11` manifest. -/
def manifestAddress (m : MigrationManifest) : Except String AddressV1 := do
  let bytes ← encode m
  return AddressV1.b2m16Pure bytes

/-- Build a fast `old -> new` lookup table from a validated manifest. -/
def toLookup (m : MigrationManifest) : Std.HashMap AddressV05 AddressV1 := Id.run do
  let mut tbl : Std.HashMap AddressV05 AddressV1 := Std.HashMap.emptyWithCapacity m.entries.size
  for e in m.entries do
    tbl := tbl.insert e.oldAddr e.newAddr
  return tbl

/-- Migrate a `v0.5` `Comm` strictly using an explicit `old -> new` map. -/
def migrateCommV05ToV10 (c : Ixon.Comm) (lookup : Address → Option AddressV1) :
    Except String Ixon.CommV1 := do
  let some s := lookup c.secret
    | throw s!"migrateComm: unmapped secret {c.secret}"
  let some p := lookup c.payload
    | throw s!"migrateComm: unmapped payload {c.payload}"
  return { secret := s, payload := p }

private def mapAddr (a : Address) (lookup : Address → Option AddressV1) :
    Except String AddressV1 :=
  match lookup a with
  | some a1 => .ok a1
  | none => .error s!"migrateClaim: unmapped address {a}"

private def mapOptAddr (oa : Option Address) (lookup : Address → Option AddressV1) :
    Except String (Option AddressV1) :=
  match oa with
  | none => .ok none
  | some a => some <$> mapAddr a lookup

private def mapCtx (ctx : Ix.ClaimContext) (lookup : Address → Option AddressV1) :
    Except String Ix.ClaimV1.ClaimContextV1 := do
  return {
    spec := ← mapAddr ctx.spec lookup
    binding := ← mapAddr ctx.binding lookup
    axioms := ← mapOptAddr ctx.axioms lookup
    bindingAssumed := ctx.bindingAssumed
    literalClass := ctx.literalClass
  }

/-- Migrate a `v0.5` `Claim` strictly using an explicit `old -> new` map. -/
def migrateClaimV05ToV10 (c : Ix.Claim) (lookup : Address → Option AddressV1) :
    Except String Ix.ClaimV1.ClaimV1 :=
  match c with
  | .eval ctx inp out asm => do
    return .eval (← mapCtx ctx lookup) (← mapAddr inp lookup)
      (← mapAddr out lookup) (← mapOptAddr asm lookup)
  | .check ctx target asm => do
    return .check (← mapCtx ctx lookup) (← mapAddr target lookup)
      (← mapOptAddr asm lookup)
  | .checkEnv ctx root asm => do
    return .checkEnv (← mapCtx ctx lookup) (← mapAddr root lookup)
      (← mapOptAddr asm lookup)
  | .contains tree target => do
    return .contains (← mapAddr tree lookup) (← mapAddr target lookup)
  | .catalog members => do
    return .catalog (← mapAddr members lookup)
  | .binding spec bound => do
    return .binding (← mapAddr spec lookup) (← mapAddr bound lookup)
  | .compile cc => do
    return .compile {
      env := ← mapAddr cc.env lookup
      roleTable := ← mapOptAddr cc.roleTable lookup
      target := ← mapAddr cc.target lookup
      policy := cc.policy
      abiArity := cc.abiArity
      elfHash := ← mapAddr cc.elfHash lookup
    }
  | .reveal .. => .error "migrateClaim: reveal migration requires explicit v1 reveal info"
  | .elab .. => .error "migrateClaim: elab claim migration requires explicit v1 elab record"

/-- Deterministic batch migration over raw `(kind, v0.5 bytes)` records:
computes legacy `v0.5` addresses (pure BLAKE3) and new `v1.0` `B2M16` addresses
(pure `BLAKE2b-512`), returning both the canonical `MigrationManifest` and its
`E9 11` wire encoding. -/
def migrateBatch (items : Array (MigratedKind × ByteArray)) :
    Except String (MigrationManifest × ByteArray) := do
  let mut entries : Array MigrationEntry := Array.mkEmpty items.size
  for (kind, payload) in items do
    let oldAddr := AddressV05.blake3Pure payload
    let newAddr := AddressV1.b2m16Pure payload
    entries := entries.push { oldAddr, newAddr, kind }
  let manifest ← fromEntries entries
  let wire ← encode manifest
  return (manifest, wire)

/-- Migrate an array of `v0.5` payloads from a read-only archive into `v10/`
and persist the canonical `E9 11` `MigrationManifest`. -/
def migrateIntoStore (items : Array (MigratedKind × ByteArray)) :
    StoreIO (MigrationManifest × AddressV1) := do
  for (_, payload) in items do
    let _ ← Store.writeV10 payload
  match migrateBatch items with
  | .error e => throw (.ixonError e)
  | .ok (manifest, wire) =>
    let manifestAddr ← Store.writeV10 wire
    return (manifest, manifestAddr)

end Ix.Migrate.V05ToV10

end
