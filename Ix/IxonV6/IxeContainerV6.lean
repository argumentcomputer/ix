module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Address.B2M16
public import Ix.Address.Pure
public import Ix.Merkle
public import IxCK.Ixon.V6.Types

/-!
# Footer-Indexed 64B-Aligned SoA `.ixe` v6 Container (`[0xE9, 0x00, 0x00, 0x06]`)

0.6.0-harmonized additive `.ixe` v6 container:
* **Zero ASCII magics:** prefix `[0xE9, 0x00, 0x00, 0x06]` (16-byte fixed prefix),
  footer carries tag mirror `[0xE9, 0x00, 0x00, 0x06]` and 32-byte `B2M16` prefix.
* **64-byte aligned sections** with zero padding bytes between sections:
  - `§1`  `blobs_data` (strictly ascending `§1i.addrs`)
  - `§2`  `consts_data` (`ConstantV6`, strictly ascending `§2i.addrs`)
  - `§1i` `blobs_idx` SoA (`addrs[64B]`, `offs[u64]`, `lens[u64]`, `kinds[u8]`)
  - `§2i` `consts_idx` SoA (`addrs[64B]`, `offs[u64]`, `lens[u32]`, `flags[u32]`)
  - `§3`  `anon_hints` (sparse `(rank:u32, hint:u32)` if `< 40% N_c` else dense `[u32]`)
  - `§R`  `role_binding` (`E8 0C` `RoleTableV6` bytes when `flags.bit3 = 1`)
  - `§A`  `assumptions` (sorted `64 B` `Addr64[]`)
  - `§2m` `cost_index` SoA (unhashed: `dag_nodes[u32]`, `max_nat_limbs[u32]`, `est_trace_log2[u8]`)
  - `§6`  `comms` (sorted **192 B** `CommV1` records: `commit[64] || secret[64] || payload[64]`)
  - `§7`  `circuit_meta` (optional `E8 10` bytes)
  - `§D`  `directory` (`n_sections:u32, pad:u32, stored_root[64B] (MerkleV1), [DirEntry64; n]`)
  - Fixed **64-byte Footer**: `dir_off:u64 | dir_len:u64 | main_rank:u32 | flags_mirror:u32 | footer_b2m16_prefix32:32B | header_tag_mirror:4B | reserved:u32`
* **Single-block `128 B` `MerkleV1` root** over `§2i.addrs` (`stored_root`),
  verified on open!
* **Mandatory canonical `Addr64`-sorted physical order** (`bit3` is `role_bound`,
  no `streaming_order` flag).
-/

@[expose] public section

namespace Ix.IxonV6.IxeContainerV6

open Ixon.V6
open Ix.Crypto.Blake2b512

/-- Container version header (`[0xE9, 0x00, 0x00, 0x06]`). -/
def headerBytes : ByteArray :=
  Ix.TagRegistry.encodeHeader .ixeEnv IxVersion.current

def align64 (n : Nat) : Nat := ((n + 63) / 64) * 64

def padTo64 (bs : ByteArray) : ByteArray :=
  let target := align64 bs.size
  if target > bs.size then bs ++ ByteArray.mk (Array.replicate (target - bs.size) 0)
  else bs

def pushU32LE (bs : ByteArray) (v : UInt32) : ByteArray := pushWord32 bs v
def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray := pushWord64 bs v
def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  (byteOrZero bs off).toUInt32
    ||| ((byteOrZero bs (off + 1)).toUInt32 <<< 8)
    ||| ((byteOrZero bs (off + 2)).toUInt32 <<< 16)
    ||| ((byteOrZero bs (off + 3)).toUInt32 <<< 24)
def readU64LE (bs : ByteArray) (off : Nat) : UInt64 := word64 bs off

/-- Container header flags (`flags : u32 LE`). -/
def FLAG_HAS_NAMES        : UInt32 := 1
def FLAG_HAS_CIRCUIT_META : UInt32 := 2
def FLAG_HAS_COST_INDEX   : UInt32 := 4
def FLAG_ROLE_BOUND       : UInt32 := 8

/-- Canonical section IDs in `§D` directory. -/
def SEC_BLOBS_DATA   : UInt32 := 0x01
def SEC_CONSTS_DATA  : UInt32 := 0x02
def SEC_BLOBS_IDX    : UInt32 := 0x11
def SEC_CONSTS_IDX   : UInt32 := 0x12
def SEC_ANON_HINTS   : UInt32 := 0x03
def SEC_ROLE_BINDING : UInt32 := 0x04
def SEC_ASSUMPTIONS  : UInt32 := 0x05
def SEC_COST_INDEX   : UInt32 := 0x20
def SEC_COMMS        : UInt32 := 0x06
def SEC_CIRCUIT_META : UInt32 := 0x07
/-- Optional compact topological SoA `§4 names` (`parent_ranks[u32] | offs[u32; N+1] | kinds[u8] | payloads`). -/
def SEC_NAMES        : UInt32 := 0x14

/-- Fixed 64-byte `§D` directory entry. -/
structure DirEntry64 where
  id : UInt32
  flags : UInt32
  off : UInt64
  len : UInt64
  count : UInt64
  /-- First 32 bytes of `B2M16(section_bytes)`. -/
  b2m16Prefix32 : ByteArray
  deriving BEq, Inhabited

def DirEntry64.encode (e : DirEntry64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 64
  let b := pushU32LE b e.id
  let b := pushU32LE b e.flags
  let b := pushU64LE b e.off
  let b := pushU64LE b e.len
  let b := pushU64LE b e.count
  b ++ e.b2m16Prefix32.extract 0 32

def DirEntry64.decode (bs : ByteArray) (off : Nat) : Except String DirEntry64 := do
  if off + 64 > bs.size then throw "DirEntry64.decode: truncated"
  pure {
    id := readU32LE bs off
    flags := readU32LE bs (off + 4)
    off := readU64LE bs (off + 8)
    len := readU64LE bs (off + 16)
    count := readU64LE bs (off + 24)
    b2m16Prefix32 := bs.extract (off + 32) (off + 64)
  }

/-- Unhashed `§2m cost_index` row for one constant. -/
structure CostRowV6 where
  dagNodes : UInt32
  maxNatLimbs : UInt32
  estTraceLog2 : UInt8
  deriving BEq, Repr, Inhabited

/-- Harmonized 192-byte `§6 CommV1` record (`commit[64] || secret[64] || payload[64]`). -/
structure CommEntry192 where
  commit : Addr64
  secret : Addr64
  payload : Addr64
  deriving BEq, Repr, Inhabited

def CommEntry192.isValid (c : CommEntry192) : Bool :=
  c.commit.isValid && c.secret.isValid && c.payload.isValid

/-- One blob entry in `§1` / `§1i`. -/
structure BlobRowV6 where
  addr : Addr64
  kind : UInt8
  bytes : ByteArray
  deriving BEq, Inhabited

/-- One constant entry in `§2` / `§2i`. -/
structure ConstRowV6 where
  addr : Addr64
  flags : UInt32
  bytes : ByteArray
  cost : Option CostRowV6 := none
  hint : Option UInt32 := none
  deriving BEq, Inhabited

/-- Compact topological `§4` name component in `.ixe` v6 (`SEC_NAMES = 0x14`).
Replaces two raw 64-byte addresses (`key` + `parent`) with a 4-byte `u32`
topological `parentRank` (`0` for root anonymous rank `0`, strictly `< rank`
for every child component). -/
structure NameRowV6 where
  parentRank : UInt32
  /-- `0` = anonymous (rank 0 only, empty payload), `1` = UTF-8 string, `2` = LE nat bytes. -/
  kind : UInt8
  payload : ByteArray
  deriving BEq, Inhabited

/-- Whether `names` satisfies the compact topological `§4` invariants. -/
def namesValid (names : Array NameRowV6) : Bool :=
  if h0 : names.size = 0 then true
  else
    let n0 := names[0]
    let totalPayload := names.foldl (fun acc r => acc + r.payload.size) 0
    n0.kind == 0 && n0.parentRank == 0 && n0.payload.size == 0 &&
    names.size < UInt32.size && totalPayload < UInt32.size &&
    (Array.range names.size).all fun i =>
      if i == 0 then true
      else
        let r := names[i]!
        (r.kind == 1 || r.kind == 2) && r.parentRank.toNat < i

/-- Encode compact `§4` SoA section (`SEC_NAMES = 0x14`):
`parent_ranks[u32 LE; N] || offs[u32 LE; N+1] || kinds[u8; N] || payloads`. -/
def encodeNamesSection (names : Array NameRowV6) : ByteArray :=
  let n := names.size
  let totalPayload := names.foldl (fun acc r => acc + r.payload.size) 0
  let (parents, offs, kinds, payloads) :=
    names.foldl (init := (ByteArray.emptyWithCapacity (n * 4),
                          ByteArray.emptyWithCapacity ((n + 1) * 4),
                          ByteArray.emptyWithCapacity n,
                          ByteArray.emptyWithCapacity totalPayload))
      fun (parents, offs, kinds, payloads) row =>
        (pushU32LE parents row.parentRank,
         pushU32LE offs payloads.size.toUInt32,
         kinds.push row.kind,
         payloads ++ row.payload)
  let offs := pushU32LE offs payloads.size.toUInt32
  parents ++ offs ++ kinds ++ payloads

/-- Verify `SEC_NAMES` (`0x14`) structural & topological invariants on raw section bytes. -/
def verifyNamesSection (nc : Nat) (payload : ByteArray) : Bool :=
  if nc == 0 then false
  else
    let fixed := nc * 9 + 4
    if fixed > payload.size then false
    else
      let dataLen := payload.size - fixed
      let offsBase := nc * 4
      let kindsBase := nc * 8 + 4
      readU32LE payload 0 == 0 &&
      payload[kindsBase]! == 0 &&
      readU32LE payload offsBase == 0 &&
      readU32LE payload (offsBase + 4) == 0 &&
      (readU32LE payload (offsBase + nc * 4)).toNat == dataLen &&
      (Array.range nc).all fun i =>
        if i == 0 then true
        else
          let pr := (readU32LE payload (i * 4)).toNat
          let k := payload[kindsBase + i]!
          let o0 := (readU32LE payload (offsBase + i * 4)).toNat
          let o1 := (readU32LE payload (offsBase + (i + 1) * 4)).toNat
          pr < i && (k == 1 || k == 2) && o0 ≤ o1 && o1 ≤ dataLen

/-- Complete in-memory `.ixe` v6 container payload. -/
structure IxeContainerV6 where
  blobs : Array BlobRowV6 := #[]
  consts : Array ConstRowV6 := #[]
  roleBinding : Option ByteArray := none
  assumptions : Array Addr64 := #[]
  comms : Array CommEntry192 := #[]
  circuitMeta : Option ByteArray := none
  names : Array NameRowV6 := #[]
  mainRank : UInt32 := 0
  deriving BEq, Inhabited

/-- Compute `B2M16` first 32 bytes for a section digest field in `DirEntry64`. -/
def b2m16Prefix32 (bytes : ByteArray) : ByteArray :=
  (AddressV1.b2m16Pure bytes).hash.extract 0 32

/-- Compute canonical single-block `128 B` `MerkleV1` root over sorted 64B `Addr64`s. -/
def merkleV1Root (addrs : Array Addr64) : Addr64 :=
  let v1 : Array AddressV1 := addrs.map fun a => ⟨a.hash⟩
  match Ix.Merkle.merkleRootCanonicalV1 v1 with
  | some r => ⟨r.hash⟩
  | none => Addr64.zero

/-- Fixed 64-byte footer size. -/
def FOOTER_SIZE : Nat := 64

/-- Encode an `.ixe` v6 container to canonical 64B-aligned bytes (zero ASCII magics!). -/
def encode (c : IxeContainerV6) : Except String ByteArray := do
  if !Addr64.tableValid (c.blobs.map (·.addr)) then
    throw "IxeContainerV6.encode: blobs must be 64B strictly ascending by addr"
  if !Addr64.tableValid (c.consts.map (·.addr)) then
    throw "IxeContainerV6.encode: consts must be 64B strictly ascending by addr"
  if !Addr64.tableValid c.assumptions then
    throw "IxeContainerV6.encode: assumptions must be 64B strictly ascending"
  for cm in c.comms do
    if !cm.isValid then
      throw "IxeContainerV6.encode: §6 CommV1 entry must have three 64B addresses (192 B)"
  if !Addr64.strictlyAscending (c.comms.map (·.commit)) then
    throw "IxeContainerV6.encode: §6 comms must be strictly ascending by commit addr"
  let hasCost := c.consts.any (·.cost.isSome)
  if hasCost && !c.consts.all (·.cost.isSome) then
    throw "IxeContainerV6.encode: §2m cost_index must cover all constants or none"
  if !namesValid c.names then
    throw "IxeContainerV6.encode: §4 names must satisfy compact topological invariants"
  let flags : UInt32 :=
    (if !c.names.isEmpty then FLAG_HAS_NAMES else 0) |||
    (if c.circuitMeta.isSome then FLAG_HAS_CIRCUIT_META else 0) |||
    (if hasCost then FLAG_HAS_COST_INDEX else 0) |||
    (if c.roleBinding.isSome then FLAG_ROLE_BOUND else 0)
  -- 16-byte fixed prefix: [0xE9, 0x00, 0x00, 0x06] | flags:u32 | reserved:u64 = 0
  let mut buf := headerBytes
  buf := pushU32LE buf flags
  buf := pushU64LE buf 0
  buf := padTo64 buf
  let mut dir : Array DirEntry64 := #[]
  let appendSection := fun (b : ByteArray) (d : Array DirEntry64) (id : UInt32)
      (count : Nat) (payload : ByteArray) =>
    let aligned := padTo64 b
    let off := aligned.size
    let entry : DirEntry64 := {
      id, flags := 0, off := off.toUInt64, len := payload.size.toUInt64,
      count := count.toUInt64, b2m16Prefix32 := b2m16Prefix32 payload
    }
    (padTo64 (aligned ++ payload), d.push entry)
  -- §1 blobs_data & §1i blobs_idx SoA
  let mut blobsData := ByteArray.emptyWithCapacity (c.blobs.foldl (fun a r => a + r.bytes.size) 0)
  let mut bAddrs := ByteArray.emptyWithCapacity (c.blobs.size * 64)
  let mut bOffs := ByteArray.emptyWithCapacity (c.blobs.size * 8)
  let mut bLens := ByteArray.emptyWithCapacity (c.blobs.size * 8)
  let mut bKinds := ByteArray.emptyWithCapacity c.blobs.size
  for row in c.blobs do
    let off := blobsData.size.toUInt64
    blobsData := blobsData ++ row.bytes
    bAddrs := bAddrs ++ row.addr.hash
    bOffs := pushU64LE bOffs off
    bLens := pushU64LE bLens row.bytes.size.toUInt64
    bKinds := bKinds.push row.kind
  let (b1, d1) := appendSection buf dir SEC_BLOBS_DATA c.blobs.size blobsData
  buf := b1; dir := d1
  -- §2 consts_data & §2i consts_idx SoA
  let mut constsData := ByteArray.emptyWithCapacity (c.consts.foldl (fun a r => a + r.bytes.size) 0)
  let mut cAddrs := ByteArray.emptyWithCapacity (c.consts.size * 64)
  let mut cOffs := ByteArray.emptyWithCapacity (c.consts.size * 8)
  let mut cLens := ByteArray.emptyWithCapacity (c.consts.size * 4)
  let mut cFlags := ByteArray.emptyWithCapacity (c.consts.size * 4)
  for row in c.consts do
    let off := constsData.size.toUInt64
    constsData := constsData ++ row.bytes
    cAddrs := cAddrs ++ row.addr.hash
    cOffs := pushU64LE cOffs off
    cLens := pushU32LE cLens row.bytes.size.toUInt32
    cFlags := pushU32LE cFlags row.flags
  let (b2, d2) := appendSection buf dir SEC_CONSTS_DATA c.consts.size constsData
  buf := b2; dir := d2
  let (b3, d3) := appendSection buf dir SEC_BLOBS_IDX c.blobs.size
    (bAddrs ++ bOffs ++ bLens ++ bKinds)
  buf := b3; dir := d3
  let (b4, d4) := appendSection buf dir SEC_CONSTS_IDX c.consts.size
    (cAddrs ++ cOffs ++ cLens ++ cFlags)
  buf := b4; dir := d4
  -- §3 anon_hints (sparse if < 40% N_c else dense)
  let mut sparseHints : Array (UInt32 × UInt32) := #[]
  for i in [0:c.consts.size] do
    if let some h := c.consts[i]!.hint then
      sparseHints := sparseHints.push (i.toUInt32, h)
  if !sparseHints.isEmpty then
    let useSparse := sparseHints.size * 5 < c.consts.size * 2
    let mut hBytes := ByteArray.empty
    hBytes := hBytes.push (if useSparse then 1 else 0)
    if useSparse then
      for (rank, hv) in sparseHints do
        hBytes := pushU32LE (pushU32LE hBytes rank) hv
    else
      for row in c.consts do
        hBytes := pushU32LE hBytes (row.hint.getD 0)
    let (b5, d5) := appendSection buf dir SEC_ANON_HINTS sparseHints.size hBytes
    buf := b5; dir := d5
  -- §R role_binding
  if let some rb := c.roleBinding then
    let (b6, d6) := appendSection buf dir SEC_ROLE_BINDING 1 rb
    buf := b6; dir := d6
  -- §A assumptions
  if !c.assumptions.isEmpty then
    let mut aBytes := ByteArray.emptyWithCapacity (c.assumptions.size * 64)
    for a in c.assumptions do aBytes := aBytes ++ a.hash
    let (b7, d7) := appendSection buf dir SEC_ASSUMPTIONS c.assumptions.size aBytes
    buf := b7; dir := d7
  -- §2m cost_index SoA
  if hasCost then
    let mut dNodes := ByteArray.empty
    let mut mLimbs := ByteArray.empty
    let mut eLog2 := ByteArray.empty
    for row in c.consts do
      let cr := row.cost.getD ⟨0, 0, 0⟩
      dNodes := pushU32LE dNodes cr.dagNodes
      mLimbs := pushU32LE mLimbs cr.maxNatLimbs
      eLog2 := eLog2.push cr.estTraceLog2
    let (b8, d8) := appendSection buf dir SEC_COST_INDEX c.consts.size
      (dNodes ++ mLimbs ++ eLog2)
    buf := b8; dir := d8
  -- §6 comms (192 B each: commit[64] || secret[64] || payload[64])
  if !c.comms.isEmpty then
    let mut cmBytes := ByteArray.emptyWithCapacity (c.comms.size * 192)
    for cm in c.comms do
      cmBytes := cmBytes ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash
    let (b9, d9) := appendSection buf dir SEC_COMMS c.comms.size cmBytes
    buf := b9; dir := d9
  -- §7 circuit_meta
  if let some cm := c.circuitMeta then
    let (b10, d10) := appendSection buf dir SEC_CIRCUIT_META 1 cm
    buf := b10; dir := d10
  -- §4 compact SoA names (`SEC_NAMES = 0x14`)
  if !c.names.isEmpty then
    let nBytes := encodeNamesSection c.names
    let (b11, d11) := appendSection buf dir SEC_NAMES c.names.size nBytes
    buf := b11; dir := d11
  -- §D directory (header: n_sections:u32 | pad:u32 | stored_root:64B, then 64B entries)
  let storedRoot := merkleV1Root (c.consts.map (·.addr))
  let mut dirBytes := ByteArray.empty
  dirBytes := pushU32LE dirBytes dir.size.toUInt32
  dirBytes := pushU32LE dirBytes 0
  dirBytes := dirBytes ++ storedRoot.hash
  for e in dir do dirBytes := dirBytes ++ e.encode
  buf := padTo64 buf
  let dirOff := buf.size
  let dirLen := dirBytes.size
  buf := padTo64 (buf ++ dirBytes)
  -- Fixed 64-byte footer (zero ASCII magic!)
  let mut footerCore := ByteArray.empty
  footerCore := pushU64LE footerCore dirOff.toUInt64
  footerCore := pushU64LE footerCore dirLen.toUInt64
  footerCore := pushU32LE footerCore c.mainRank
  footerCore := pushU32LE footerCore flags
  let footerDigest := b2m16Prefix32 (footerCore ++ storedRoot.hash)
  let footer := footerCore ++ footerDigest ++ headerBytes ++ pushU32LE ByteArray.empty 0
  pure (buf ++ footer)

/-- Verify prefix header, 64B footer integrity, `§D` directory digests, and
`128 B` single-block `MerkleV1` `stored_root` against `§2i.addrs`. -/
def verifyAndReadHeader (bytes : ByteArray) :
    Except String (UInt32 × Addr64 × Array DirEntry64) := do
  if bytes.size < 64 + FOOTER_SIZE then
    throw "IxeContainerV6: file too small"
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error e => throw s!"IxeContainerV6: bad prefix header: {repr e}"
  | .ok h =>
    if h.tag != .ixeEnv then
      throw s!"IxeContainerV6: expected E9 00 ixeEnv header, got {repr h.tag}"
  let flags := readU32LE bytes 4
  let reserved := readU64LE bytes 8
  if reserved != 0 then throw "IxeContainerV6: non-zero prefix reserved field"
  let fOff := bytes.size - FOOTER_SIZE
  let dirOff := (readU64LE bytes fOff).toNat
  let dirLen := (readU64LE bytes (fOff + 8)).toNat
  let mainRank := readU32LE bytes (fOff + 16)
  let flagsMirror := readU32LE bytes (fOff + 20)
  let footerDigest := bytes.extract (fOff + 24) (fOff + 56)
  let tagMirror := bytes.extract (fOff + 56) (fOff + 60)
  let footerRes := readU32LE bytes (fOff + 60)
  if tagMirror != headerBytes then
    throw "IxeContainerV6: footer tag mirror mismatch"
  if footerRes != 0 then
    throw "IxeContainerV6: non-zero footer reserved field"
  if flagsMirror != flags then
    throw "IxeContainerV6: footer flags mirror mismatch"
  if dirOff % 64 != 0 || dirOff + dirLen > fOff || dirLen < 72 then
    throw "IxeContainerV6: invalid §D directory bounds/alignment"
  let nSecs := (readU32LE bytes dirOff).toNat
  let dirPad := readU32LE bytes (dirOff + 4)
  if dirPad != 0 then throw "IxeContainerV6: non-zero §D header pad"
  let expectedDirLen := 72 + nSecs * 64
  if dirLen != expectedDirLen then
    throw s!"IxeContainerV6: §D length mismatch ({dirLen} != {expectedDirLen})"
  let storedRoot : Addr64 := ⟨bytes.extract (dirOff + 8) (dirOff + 72)⟩
  let footerCore := bytes.extract fOff (fOff + 24)
  if b2m16Prefix32 (footerCore ++ storedRoot.hash) != footerDigest then
    throw "IxeContainerV6: footer B2M16 digest mismatch"
  let mut entries := Array.mkEmpty nSecs
  let mut constAddrs : Array Addr64 := #[]
  for i in [0:nSecs] do
    let e ← DirEntry64.decode bytes (dirOff + 72 + i * 64)
    if e.off.toNat % 64 != 0 || e.off.toNat + e.len.toNat > dirOff then
      throw s!"IxeContainerV6: section {e.id} misaligned or out of bounds"
    let payload := bytes.extract e.off.toNat (e.off.toNat + e.len.toNat)
    if b2m16Prefix32 payload != e.b2m16Prefix32 then
      throw s!"IxeContainerV6: section {e.id} B2M16 digest mismatch"
    if e.id == SEC_CONSTS_IDX then
      let nc := e.count.toNat
      if nc * 80 > payload.size then
        throw "IxeContainerV6: truncated §2i consts_idx"
      for j in [0:nc] do
        constAddrs := constAddrs.push ⟨payload.extract (j * 64) (j * 64 + 64)⟩
      if !Addr64.tableValid constAddrs then
        throw "IxeContainerV6: §2i consts_idx addrs not strictly ascending"
    if e.id == SEC_NAMES then
      if !verifyNamesSection e.count.toNat payload then
        throw "IxeContainerV6: invalid §4 compact names section"
    entries := entries.push e
  let computedRoot := merkleV1Root constAddrs
  if computedRoot != storedRoot then
    throw "IxeContainerV6: MerkleV1 stored_root mismatch"
  let _ := mainRank
  pure (flags, storedRoot, entries)

end Ix.IxonV6.IxeContainerV6
