import Std.Data.HashMap
import Std.Data.HashSet
import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCK.Ixon.Codec
import IxCC.Ixon.PureHash

/-! # Out-of-Circuit Native Lean Checker for `IxVM` Shards (`IxCCAiur.IxVM.NativeCheck`)

Standalone native CLI executable (`ixvm-native-check`) that reads a compiled `.ixe`
environment, a `.ixes` shard manifest, and an optional `.ixm` model-advice sidecar,
and executes the **exact** `IxCCAiur.IxVM.{IxonWire, ClaimVerify}` + `IxCK`
`CoreFinal`/`FinalCheck` verification pipeline directly in compiled Lean C
(out-of-circuit, zero STARK/Aiur/GPU compilation).

## Key Design Properties
- **Zero TCB / zero circuit impact**: NOT imported by `IxCCAiur.lean`, `Soundness.lean`,
  `Audit.lean`, or `Fixtures.lean`.
- **100% circuit-pipeline fidelity**: uses `IxonWire.parseWConstantExact`,
  `IxonWire.parseWRoleTableExact`, `ClaimVerify.LoadedEnv`,
  `ClaimVerify.{stepAssumedAt, buildOwnedDeclsAt, buildDeclsFromLoaded, planDeclCisFinal}`,
  `Ix.Kernel.advanceAssumedListFinal`, and `Ix.Kernel.checkDeclTrieFinal` over the
  exact canonical 32-byte-sorted shard `owned` and `thin_frontier` sets.
- **Immediate flush + per-declaration timing**: flushes stdout/stderr before and after
  every shard, drilled block, and slow/traced declaration so runaway or failing
  declarations are named immediately with real Lean names from `.ixe` §4/§5.

## Usage
```text
ixvm-native-check --ixe <path> --ixes <path> [--models <path>]
                  [--shard <id> | --shards <a,b,c-d> | --all]
                  [--drill] [--block <idx>] [--slow-ms <N>] [--trace-steps]
```
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.NativeCheck

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

/-! ## Section 1: Fast `DigestWords`, `ByteArray`, Display & Logging Helpers -/

instance : Hashable DigestWords where
  hash d :=
    let h0 := mixHash d.w0.toUInt64 d.w1.toUInt64
    let h1 := mixHash d.w2.toUInt64 d.w3.toUInt64
    let h2 := mixHash d.w4.toUInt64 d.w5.toUInt64
    let h3 := mixHash d.w6.toUInt64 d.w7.toUInt64
    mixHash (mixHash h0 h1) (mixHash h2 h3)

/-- Read one little-endian 32-bit word from `ba` at byte offset `off`. -/
@[inline] def readU32LEAt (ba : ByteArray) (off : Nat) : Nat :=
  ba[off]!.toNat +
  ba[off + 1]!.toNat * 256 +
  ba[off + 2]!.toNat * 65536 +
  ba[off + 3]!.toNat * 16777216

/-- Read a 32-byte address as `DigestWords` directly from `ba` at offset `off` (zero `ByteList`). -/
def digestWordsOfBAAt (ba : ByteArray) (off : Nat) : DigestWords :=
  { w0 := readU32LEAt ba off
    w1 := readU32LEAt ba (off + 4)
    w2 := readU32LEAt ba (off + 8)
    w3 := readU32LEAt ba (off + 12)
    w4 := readU32LEAt ba (off + 16)
    w5 := readU32LEAt ba (off + 20)
    w6 := readU32LEAt ba (off + 24)
    w7 := readU32LEAt ba (off + 28) }

/-- Convert a 32-byte `ByteArray` into `DigestWords`. -/
def digestWordsOfBA (ba : ByteArray) : DigestWords :=
  if ba.size < 32 then zeroDigestWords else digestWordsOfBAAt ba 0

/-- Convert an `Address` into `DigestWords`. -/
@[inline] def digestWordsOfAddress (a : Address) : DigestWords :=
  digestWordsOfBA a.hash

/-- Total iterative `ByteArray → Wire.ByteList` (zero recursion stack growth). -/
def byteListOfBA (ba : ByteArray) : ByteList := Id.run do
  let n := ba.size
  let mut acc : ByteList := .nil
  for k in [0:n] do
    acc := .cons ba[n - 1 - k]!.toNat acc
  return acc

/-- Real pure-Lean BLAKE3 digest over `Wire.ByteList` (used only for tiny synthetic
projection preimages like `mutMemberProjAddr`, never for bulk `.ixe` constant loading). -/
def blake3WordsFast (bs : ByteList) : DigestWords :=
  digestWordsOfBA (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash

/-- Compare two little-endian `u32` words in raw 4-byte lexicographic order (`b0, b1, b2, b3`). -/
@[inline] def wordBytesCmp (a b : Nat) : Ordering :=
  if a == b then .eq
  else
    let a0 := a % 256; let b0 := b % 256
    if a0 != b0 then compare a0 b0
    else
      let a1 := (a / 256) % 256; let b1 := (b / 256) % 256
      if a1 != b1 then compare a1 b1
      else
        let a2 := (a / 65536) % 256; let b2 := (b / 65536) % 256
        if a2 != b2 then compare a2 b2
        else compare (a / 16777216) (b / 16777216)

/-- Exact lexicographic 32-byte comparison matching Rust `Address::cmp` / `owned_sorted`. -/
def digestBytesLt (a b : DigestWords) : Bool :=
  match wordBytesCmp a.w0 b.w0 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w1 b.w1 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w2 b.w2 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w3 b.w3 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w4 b.w4 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w5 b.w5 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w6 b.w6 with
  | .lt => true | .gt => false | .eq =>
  match wordBytesCmp a.w7 b.w7 with
  | .lt => true | .gt => false | .eq => false

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def pushByteHex (s : String) (b : Nat) : String :=
  (s.push (hexDigit (b / 16))).push (hexDigit (b % 16))

private def pushWordHex (s : String) (w : Nat) : String :=
  let s0 := pushByteHex s (w % 256)
  let s1 := pushByteHex s0 ((w / 256) % 256)
  let s2 := pushByteHex s1 ((w / 65536) % 256)
  pushByteHex s2 ((w / 16777216) % 256)

/-- 64-character lowercase hex encoding of a 32-byte `DigestWords`. -/
def hexOfDigest (d : DigestWords) : String :=
  let s := pushWordHex "" d.w0
  let s := pushWordHex s d.w1
  let s := pushWordHex s d.w2
  let s := pushWordHex s d.w3
  let s := pushWordHex s d.w4
  let s := pushWordHex s d.w5
  let s := pushWordHex s d.w6
  pushWordHex s d.w7

/-- Short 16-character hex prefix of a `DigestWords` (first 8 bytes). -/
def shortHex (d : DigestWords) : String :=
  pushWordHex (pushWordHex "" d.w0) d.w1

/-- Render an address using the `.ixe` §4/§5 Lean name table if known, else `#<shortHex>`. -/
def displayAddr (names : Std.HashMap DigestWords Ix.Kernel.Name) (addr : DigestWords) : String :=
  match names[addr]? with
  | some nm => nm.toString
  | none => s!"#{shortHex addr}"

/-- Render an `Ix.Kernel.Key .anon` using the `.ixe` Lean name table (`Derived.spell`). -/
def keyToDisplayName (names : Std.HashMap DigestWords Ix.Kernel.Name) :
    Key .anon → Ix.Kernel.Name
  | .id a =>
    let dw := digestWordsOfAddress a
    match names[dw]? with
    | some nm => nm
    | none => .str .anonymous s!"#{shortHex dw}"
  | .role r => r.leanName
  | .aux base d => d.spell (keyToDisplayName names base)

/-- Human-readable label for a `Key .anon`. -/
def displayKey (names : Std.HashMap DigestWords Ix.Kernel.Name) (k : Key .anon) : String :=
  (keyToDisplayName names k).toString

/-- Human-readable label for a `Declaration .anon`. -/
def displayDecl (names : Std.HashMap DigestWords Ix.Kernel.Name) : Declaration .anon → String
  | .axiomDecl cv => s!"axiom {displayKey names cv.name}"
  | .defnDecl cv _ _ => s!"defn {displayKey names cv.name}"
  | .thmDecl cv _ => s!"thm {displayKey names cv.name}"
  | .opaqueDecl cv _ => s!"opaque {displayKey names cv.name}"
  | .basisDecl kind => s!"basis {reprStr kind}"
  | .indDecl block nP =>
    let head := match block with
      | ci :: _ => displayKey names ci.name
      | [] => "<empty>"
    s!"ind({block.length},nP={nP}) {head}"
  | .quotDecl k cv => s!"quot({reprStr k}) {displayKey names cv.name}"

/-- Print one line to stdout and immediately flush. -/
def logLine (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- Print one line to stderr and immediately flush. -/
def errLine (s : String) : IO Unit := do
  IO.eprintln s
  (← IO.getStderr).flush

/-! ## Section 2: Fast `.ixe`, `.ixes`, and `.ixm` Binary Parsers -/

/-- In-memory `O(1)` store loaded from `.ixe` + optional `.ixm`. -/
structure FastStore where
  consts : Std.HashMap DigestWords ByteArray := {}
  blobs : Std.HashMap DigestWords ByteArray := {}
  tags : Std.HashMap DigestWords Nat := {}
  models : Std.HashMap DigestWords ByteArray := {}
  roleTable : WRoleTable := { version := 4, bound := [], evidence := [] }
  hasRoleBinding : Bool := false
  names : Std.HashMap DigestWords Ix.Kernel.Name := {}
  namedEntries : Array (Ix.Kernel.Name × DigestWords) := #[]
  constOrder : Array DigestWords := #[]

/-- Convert `.ixe` §3 fused `ReducibilityHints` value (`0=opaque, 1=abbrev, h+2=regular h`)
to Channel-3 `hint_tag` (`0=opaque, 0xFFFFFFFF=abbrev, min(h+1, 0xFFFFFFFE)=regular h`). -/
def ixeHintToTag : Nat → Nat
  | 0 => 0
  | 1 => 4294967295
  | n + 2 => min (n + 1) 4294967294

private def getNat0 : Ixon.GetM Nat := do
  return (← Ixon.getTagN 0).value.toNat

private def getDigestWordsM : Ixon.GetM DigestWords := do
  let st ← get
  if st.idx + 32 ≤ st.bytes.size then
    let dw := digestWordsOfBAAt st.bytes st.idx
    set { st with idx := st.idx + 32 }
    return dw
  else
    throw s!"EOF reading 32-byte address at offset {st.idx} (size {st.bytes.size})"

private def skipBytesM (len : Nat) : Ixon.GetM Unit := do
  let st ← get
  if st.idx + len ≤ st.bytes.size then
    set { st with idx := st.idx + len }
  else
    throw s!"EOF skipping {len} bytes at offset {st.idx} (size {st.bytes.size})"

private def getLeNat (ba : ByteArray) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut factor : Nat := 1
  for i in [0:ba.size] do
    acc := acc + ba[i]!.toNat * factor
    factor := factor * 256
  return acc

/-- Parse a `.ixe` file (v4 unbound or v5 role-bound, compact index-keyed §3/§5) directly
from `ByteArray` without re-hashing every constant with pure-Lean BLAKE3. -/
def parseIxe (bytes : ByteArray) : Except String FastStore :=
  Ixon.runGet (bytes := bytes) do
    let hdr ← Ixon.getTagN 4
    if hdr.flag != 0xE then
      throw s!"ixe: expected envelope flag 14 (0xE), got {hdr.flag}"
    if hdr.value != 4 && hdr.value != 5 then
      throw s!"ixe: unsupported envelope version {hdr.value} (expected 4 or 5)"
    let _storedRoot ← getDigestWordsM
    match ← Ixon.getU8 with
    | 0 => pure ()
    | 1 => let _ ← getDigestWordsM; pure ()
    | b => throw s!"ixe: invalid main option tag {b.toNat}"
    let numAsm ← getNat0
    skipBytesM (numAsm * 32)
    let mut roleTable : WRoleTable := { version := 4, bound := [], evidence := [] }
    let mut hasRoleBinding := false
    if hdr.value == 5 then
      let _rtAddr ← getDigestWordsM
      let rtLen ← getNat0
      let rtBytes ← Ixon.getBytes rtLen
      match parseWRoleTableExact (byteListOfBA rtBytes) with
      | none => throw s!"ixe: failed to parse role table ({rtLen} bytes)"
      | some rt =>
        if !checkWRoleTable rt then
          throw "ixe: role table failed checkWRoleTable"
        roleTable := rt
        hasRoleBinding := true
    -- §1 Blobs
    let numBlobs ← getNat0
    let mut blobs : Std.HashMap DigestWords ByteArray := {}
    for _ in [0:numBlobs] do
      let addr ← getDigestWordsM
      let len ← getNat0
      let payload ← Ixon.getBytes len
      blobs := blobs.insert addr payload
    -- §2 Consts (strictly ascending address order)
    let numConsts ← getNat0
    let mut consts : Std.HashMap DigestWords ByteArray := {}
    let mut constOrder : Array DigestWords := Array.emptyWithCapacity numConsts
    for _ in [0:numConsts] do
      let addr ← getDigestWordsM
      let len ← getNat0
      let payload ← Ixon.getBytes len
      consts := consts.insert addr payload
      constOrder := constOrder.push addr
    -- §3 anon_hints (delta-coded indices into §2)
    let numHints ← getNat0
    let mut tags : Std.HashMap DigestWords Nat := {}
    let mut cursor : Nat := 0
    for k in [0:numHints] do
      let delta ← getNat0
      if delta == 0 then
        throw s!"ixe: §3 hint {k} has zero delta"
      let idx := cursor + delta - 1
      if idx ≥ constOrder.size then
        throw s!"ixe: §3 hint {k} index {idx} out of range ({constOrder.size})"
      let fused ← getNat0
      tags := tags.insert constOrder[idx]! (ixeHintToTag fused)
      cursor := idx + 1
    -- §4 Names (reconstruct `Ix.Kernel.Name` for readable diagnostics and native-eval detection)
    let numNames ← getNat0
    let mut nameLookup : Std.HashMap DigestWords Ix.Kernel.Name := {}
    let mut nameRev : Array DigestWords := Array.emptyWithCapacity numNames
    for _ in [0:numNames] do
      let addr ← getDigestWordsM
      let nm ← match ← Ixon.getU8 with
        | 0 => pure Ix.Kernel.Name.anonymous
        | 1 => do
          let parentAddr ← getDigestWordsM
          let slen ← getNat0
          let sBytes ← Ixon.getBytes slen
          let seg := match String.fromUTF8? sBytes with
            | some s => s
            | none => "<non-utf8>"
          let parent := match nameLookup[parentAddr]? with
            | some p => p
            | none => .anonymous
          pure (Ix.Kernel.Name.str parent seg)
        | 2 => do
          let parentAddr ← getDigestWordsM
          let nlen ← getNat0
          let nBytes ← Ixon.getBytes nlen
          let parent := match nameLookup[parentAddr]? with
            | some p => p
            | none => .anonymous
          pure (Ix.Kernel.Name.num parent (getLeNat nBytes))
        | t => throw s!"ixe: §4 invalid name component tag {t.toNat}"
      nameRev := nameRev.push addr
      nameLookup := nameLookup.insert addr nm
    -- §5 Named (name_idx, const_rank, opt_hint, meta_len, skip meta)
    let numNamed ← getNat0
    let mut names : Std.HashMap DigestWords Ix.Kernel.Name := {}
    let mut namedEntries : Array (Ix.Kernel.Name × DigestWords) := Array.emptyWithCapacity numNamed
    for k in [0:numNamed] do
      let nameIdx ← getNat0
      let constRank ← getNat0
      let _optHint ← getNat0
      let metaLen ← getNat0
      skipBytesM metaLen
      if nameIdx < nameRev.size && constRank < constOrder.size then
        let cAddr := constOrder[constRank]!
        let nAddr := nameRev[nameIdx]!
        if let some nm := nameLookup[nAddr]? then
          namedEntries := namedEntries.push (nm, cAddr)
          if !names.contains cAddr then
            names := names.insert cAddr nm
      else
        throw s!"ixe: §5 entry {k} out of range (nameIdx={nameIdx}/{nameRev.size}, rank={constRank}/{constOrder.size})"
    return { consts, blobs, tags, models := {}, roleTable, hasRoleBinding,
             names, namedEntries, constOrder }

private def getU32LEM : Ixon.GetM Nat := do
  let st ← get
  if st.idx + 4 ≤ st.bytes.size then
    let v := readU32LEAt st.bytes st.idx
    set { st with idx := st.idx + 4 }
    return v
  else
    throw s!"EOF reading u32 LE at offset {st.idx} (size {st.bytes.size})"

private def getU64LEM : Ixon.GetM Nat := do
  let lo ← getU32LEM
  let hi ← getU32LEM
  return lo + hi * 4294967296

/-- Parse shard block lists from a `.ixes` manifest (`Ix/Shard/Manifest.lean:162-186`). -/
def parseIxes (bytes : ByteArray) : Except String (Array (Array DigestWords)) :=
  Ixon.runGet (bytes := bytes) do
    let m0 ← Ixon.getU8; let m1 ← Ixon.getU8; let m2 ← Ixon.getU8; let m3 ← Ixon.getU8
    if !(m0 == 0x49 && m1 == 0x58 && m2 == 0x45 && m3 == 0x53) then
      throw "ixes: bad magic (expected IXES)"
    skipBytesM 4   -- remaining 4 bytes of 8-byte magic
    skipBytesM 16  -- total_cross_ingress (u128)
    let numShards ← getU32LEM
    if numShards == 0 then
      throw "ixes: manifest contains 0 shards"
    let mut shards : Array (Array DigestWords) := Array.emptyWithCapacity numShards
    for shardIdx in [0:numShards] do
      let shardId ← getU32LEM
      if shardId != shardIdx then
        throw s!"ixes: shard entry {shardIdx} has mismatched id {shardId}"
      skipBytesM 24  -- heartbeats + own_size + cross_ingress (3 × u64)
      match ← Ixon.getU8 with
      | 0 => pure ()
      | 1 => skipBytesM 32
      | t => throw s!"ixes: invalid assumption_root tag {t.toNat} in shard {shardIdx}"
      let blen ← getU32LEM
      let mut blocks : Array DigestWords := Array.emptyWithCapacity blen
      for _ in [0:blen] do
        blocks := blocks.push (← getDigestWordsM)
      let flen ← getU32LEM
      skipBytesM (flen * 32)
      shards := shards.push blocks
    return shards

/-- Parse an `.ixm` model-advice sidecar (`crates/ixon/src/model_advice.rs:19-103`) and
merge its `records`, `hints`, `blobs`, and `payloads` into `store`. -/
def loadIxmIntoStore (store : FastStore) (bytes : ByteArray) :
    Except String (FastStore × Nat × Nat) :=
  Ixon.runGetExact (bytes := bytes) do
    let magic ← Ixon.getBytes 8
    let expectedMagic : Array UInt8 := #[0x49, 0x58, 0x56, 0x4D, 0x4D, 0x44, 0x4C, 0x00]
    if magic.data != expectedMagic then
      throw "ixm: bad magic (expected IXVMMDL\\0)"
    let ver ← getU64LEM
    if ver != 1 then
      throw s!"ixm: unsupported version {ver} (expected 1)"
    let mut consts := store.consts
    let mut tags := store.tags
    let mut blobs := store.blobs
    let mut models := store.models
    -- 1. records
    let nRecs ← getU64LEM
    for _ in [0:nRecs] do
      let addr ← getDigestWordsM
      let len ← getU64LEM
      let payload ← Ixon.getBytes len
      if !consts.contains addr then
        consts := consts.insert addr payload
    -- 2. hints (already in Channel-3 `hint_tag` encoding)
    let nHints ← getU64LEM
    for _ in [0:nHints] do
      let addr ← getDigestWordsM
      let tag ← getU64LEM
      if !tags.contains addr then
        tags := tags.insert addr tag
    -- 3. blobs
    let nBlobs ← getU64LEM
    for _ in [0:nBlobs] do
      let addr ← getDigestWordsM
      let len ← getU64LEM
      let payload ← Ixon.getBytes len
      if !blobs.contains addr then
        blobs := blobs.insert addr payload
    -- 4. payloads (Channel-7 model advice keyed by muts block address)
    let nPayloads ← getU64LEM
    for _ in [0:nPayloads] do
      let addr ← getDigestWordsM
      let len ← getU64LEM
      let payload ← Ixon.getBytes len
      models := models.insert addr payload
    -- 5. deps (skip)
    let nDeps ← getU64LEM
    for _ in [0:nDeps] do
      let _addr ← getDigestWordsM
      let k ← getU64LEM
      skipBytesM (k * 32)
    return ({ store with consts, tags, blobs, models }, nRecs, nPayloads)

/-! ## Section 3: Exact Shard Claim Preprocessing (`shard_claim.rs` Mirror) -/

/-- Fast check-schedule block of a serialized constant (`crates/ixon/src/shard_claim.rs:340-360`):
reads only byte 0 and, for projections (`0xD4..0xD7`), the projection's `block` address. -/
def checkBlockOfBytes (addr : DigestWords) (raw : ByteArray) : Except String DigestWords :=
  if raw.size == 0 then
    .error s!"empty constant bytes for #{shortHex addr}"
  else
    let b0 := raw[0]!
    if b0 == 0xD4 || b0 == 0xD5 || b0 == 0xD6 || b0 == 0xD7 then
      Ixon.runGet (bytes := raw) do
        let _ ← Ixon.getU8
        let _ ← getNat0
        if b0 == 0xD4 then
          let _ ← getNat0
          getDigestWordsM
        else
          getDigestWordsM
    else
      .ok addr

/-- Assign every `.ixe` constant to the shard owning its check-schedule block in one pass
(`crates/ixon/src/shard_claim.rs:314-335`). -/
def ownedPerShard (store : FastStore) (shards : Array (Array DigestWords)) :
    Except String (Array (Array DigestWords)) := do
  let mut shardOf : Std.HashMap DigestWords Nat := {}
  for k in [0:shards.size] do
    for blk in shards[k]! do
      shardOf := shardOf.insert blk k
  let mut owned : Array (Array DigestWords) := Array.replicate shards.size #[]
  for addr in store.constOrder do
    if let some raw := store.consts[addr]? then
      let blk ← checkBlockOfBytes addr raw
      if let some k := shardOf[blk]? then
        owned := owned.modify k (·.push addr)
  return owned

private def defOutsideLogicIxon (d : Ixon.Definition) : Bool :=
  match d.kind with
  | .defn => d.safety != .safe
  | .opaq => d.safety == .unsaf
  | .thm => false

/-- Mirror of `crates/ixon/src/shard_claim.rs:181-200` (`record_outside_logic`). -/
def recordOutsideLogicIxon (c : Ixon.Constant) : Bool :=
  match c.info with
  | .defn d => defOutsideLogicIxon d
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .muts ms =>
    ms.any fun m =>
      match m with
      | .defn d => defOutsideLogicIxon d
      | .indc i => i.isUnsafe || i.ctors.any (·.isUnsafe)
      | .recr r => r.isUnsafe
  | _ => false

/-- Mirror of `crates/ixon/src/shard_claim.rs:207-222` (`outside_logic_at`). -/
def outsideLogicAt (store : FastStore) (addr : DigestWords) : Bool :=
  match store.consts[addr]? with
  | none => false
  | some raw =>
    match Ixon.deConstantExact raw with
    | .error _ => false
    | .ok c =>
      if recordOutsideLogicIxon c then true
      else
        let blk? : Option DigestWords := match c.info with
          | .iPrj p => some (digestWordsOfAddress p.block)
          | .cPrj p => some (digestWordsOfAddress p.block)
          | .rPrj p => some (digestWordsOfAddress p.block)
          | .dPrj p => some (digestWordsOfAddress p.block)
          | _ => none
        match blk? with
        | none => false
        | some blk =>
          match store.consts[blk]? with
          | none => false
          | some bRaw =>
            match Ixon.deConstantExact bRaw with
            | .error _ => false
            | .ok bc => recordOutsideLogicIxon bc

private def collectConstIdxsIxon (acc : Std.HashSet Nat) : Ixon.Expr → Std.HashSet Nat
  | .ref i _ => acc.insert i.toNat
  | .prj i _ inner => collectConstIdxsIxon (acc.insert i.toNat) inner
  | .app a b | .lam a b | .all a b => collectConstIdxsIxon (collectConstIdxsIxon acc a) b
  | .letE _ _ t v b => collectConstIdxsIxon (collectConstIdxsIxon (collectConstIdxsIxon acc t) v) b
  | _ => acc

/-- Direct claim-walk edges of `c` (`crates/ixon/src/shard_claim.rs:132-146`). -/
def walkEdgesIxon (c : Ixon.Constant) : Array DigestWords := Id.run do
  let mut idxs : Std.HashSet Nat := {}
  for e in c.sharing do
    idxs := collectConstIdxsIxon idxs e
  match c.info with
  | .defn d =>
    idxs := collectConstIdxsIxon (collectConstIdxsIxon idxs d.typ) d.value
  | .recr r =>
    idxs := collectConstIdxsIxon idxs r.typ
    for rule in r.rules do
      idxs := collectConstIdxsIxon idxs rule.rhs
  | .axio a =>
    idxs := collectConstIdxsIxon idxs a.typ
  | .quot q =>
    idxs := collectConstIdxsIxon idxs q.typ
  | .muts ms =>
    for m in ms do
      match m with
      | .defn d =>
        idxs := collectConstIdxsIxon (collectConstIdxsIxon idxs d.typ) d.value
      | .indc i =>
        idxs := collectConstIdxsIxon idxs i.typ
        for k in i.ctors do
          idxs := collectConstIdxsIxon idxs k.typ
      | .recr r =>
        idxs := collectConstIdxsIxon idxs r.typ
        for rule in r.rules do
          idxs := collectConstIdxsIxon idxs rule.rhs
  | _ => pure ()
  let mut edges : Array DigestWords := #[]
  for i in [0:c.refs.size] do
    if idxs.contains i then
      if let some ref := c.refs[i]? then
        edges := edges.push (digestWordsOfAddress ref)
  match c.info with
  | .iPrj p => edges := edges.push (digestWordsOfAddress p.block)
  | .cPrj p => edges := edges.push (digestWordsOfAddress p.block)
  | .rPrj p => edges := edges.push (digestWordsOfAddress p.block)
  | .dPrj p => edges := edges.push (digestWordsOfAddress p.block)
  | _ => pure ()
  return edges

/-- Mirror of `ClaimContext::is_native_eval_axiom_name` (`crates/ixon/src/proof.rs:1311-1326`). -/
def isNativeEvalAxiomName : Ix.Kernel.Name → Bool
  | .str (.str (.str _ "_native") tac) leaf =>
    (leaf == "ax" || leaf.startsWith "ax_") &&
    (tac == "native_decide" || tac == "decide" || tac == "bv_decide")
  | _ => false

/-- Transitive users of inert roles and native-evaluation auxiliary axioms
(`crates/ixon/src/shard_claim.rs:236-276`). Computed once per `.ixe`. -/
def computeInertUsers (store : FastStore) : Std.HashSet DigestWords := Id.run do
  let mut bound : Std.HashSet DigestWords := {}
  let mut rootSet : Std.HashSet DigestWords := {}
  for b in store.roleTable.bound do
    bound := bound.insert b.addr
    if let some r := roleOfIdx? b.roleIdx then
      if r.inert && store.consts.contains b.addr then
        rootSet := rootSet.insert b.addr
  -- Native-evaluation auxiliary axioms (`0xD2 0x00`, unbound, all names are native eval)
  let mut candidates : Std.HashSet DigestWords := {}
  for addr in store.constOrder do
    if !bound.contains addr then
      if let some raw := store.consts[addr]? then
        if raw.size ≥ 2 && raw[0]! == 0xD2 && raw[1]! == 0x00 then
          candidates := candidates.insert addr
  if !candidates.isEmpty && !store.namedEntries.isEmpty then
    let mut native : Std.HashSet DigestWords := {}
    let mut other : Std.HashSet DigestWords := {}
    for (nm, addr) in store.namedEntries do
      if candidates.contains addr then
        if isNativeEvalAxiomName nm then
          native := native.insert addr
        else
          other := other.insert addr
    for addr in native do
      if !other.contains addr then
        rootSet := rootSet.insert addr
  if rootSet.isEmpty then
    return {}
  -- Build reverse walk-edge adjacency over `.ixe` constants (in-place `alter` for O(1) push)
  let mut users : Std.HashMap DigestWords (Array DigestWords) := {}
  for addr in store.constOrder do
    if let some raw := store.consts[addr]? then
      if let .ok c := Ixon.deConstantExact raw then
        for e in walkEdgesIxon c do
          users := users.alter e fun
            | some arr => some (arr.push addr)
            | none => some #[addr]
  let mut seen : Std.HashSet DigestWords := {}
  let mut stack : Array DigestWords := #[]
  for r in rootSet do
    seen := seen.insert r
    stack := stack.push r
  for _ in [0:store.constOrder.size + rootSet.size + 1] do
    if stack.isEmpty then break
    let cur := stack.back!
    stack := stack.pop
    if let some us := users[cur]? then
      for u in us do
        if !seen.contains u then
          seen := seen.insert u
          stack := stack.push u
  return seen

/-- Filter `rawOwned` to claimable constants (excluding `outsideLogicAt` and `inertUsers`)
and sort in canonical 32-byte address order (`crates/ixon/src/shard_claim.rs:295-301`). -/
def claimableOwned (store : FastStore) (inert : Std.HashSet DigestWords)
    (rawOwned : Array DigestWords) : Array DigestWords := Id.run do
  let mut out : Array DigestWords := #[]
  for a in rawOwned do
    if !inert.contains a && !outsideLogicAt store a then
      out := out.push a
  return out.qsort digestBytesLt

/-- Direct out-of-owned walk edges present in `store.consts`, sorted canonically
(`crates/ixon/src/shard_claim.rs:152-170`). -/
def computeThinFrontier (store : FastStore) (owned : Array DigestWords) : Array DigestWords := Id.run do
  let mut ownedSet : Std.HashSet DigestWords := {}
  for o in owned do
    ownedSet := ownedSet.insert o
  let mut frontierSet : Std.HashSet DigestWords := {}
  for o in owned do
    if let some raw := store.consts[o]? then
      if let .ok c := Ixon.deConstantExact raw then
        for e in walkEdgesIxon c do
          if !ownedSet.contains e && store.consts.contains e then
            frontierSet := frontierSet.insert e
  let mut out : Array DigestWords := #[]
  for f in frontierSet do
    out := out.push f
  return out.qsort digestBytesLt

/-! ## Section 4: `O(1)` `HashMap`-Backed Collector (Exact Twin of `ClaimVerify.collectPureFuel`) -/

abbrev WConstCache := Std.HashMap DigestWords WConstant
abbrev CheckM := ExceptT String IO

private def liftE {α : Type} : Except String α → CheckM α
  | .ok a => pure a
  | .error e => throw e

private def lookupWConst (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (addr : DigestWords) : CheckM WConstant := do
  let cache ← cacheRef.get
  if let some c := cache[addr]? then
    return c
  match store.consts[addr]? with
  | none => throw s!"missing constant {displayAddr store.names addr} ({shortHex addr})"
  | some raw =>
    match parseWConstantExact (byteListOfBA raw) with
    | none => throw s!"parseWConstantExact failed for {displayAddr store.names addr} ({shortHex addr}, {raw.size}B)"
    | some c =>
      cacheRef.modify (fun m => m.insert addr c)
      return c

private def lookupHintTag (store : FastStore) (addr : DigestWords) : Nat :=
  match store.tags[addr]? with
  | some t => t
  | none => 0

private def loadBlobsFast (store : FastStore) : List DigestWords → BlobTrie → Except String BlobTrie
  | [], acc => .ok acc
  | a :: rest, acc =>
    match blobTrieLookup acc a with
    | some _ => loadBlobsFast store rest acc
    | none =>
      match store.blobs[a]? with
      | none => .error s!"missing literal blob {shortHex a}"
      | some raw =>
        loadBlobsFast store rest (blobTrieInsert acc a (byteListOfBA raw))

private def loadOneEvConstFast (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) :
    CheckM (LoadedEnv × List DigestWords) := do
  let c ← lookupWConst store cacheRef addr
  if wConstIsUnsafe c then
    throw s!"evProof({displayAddr store.names addr}): unsafe constant"
  let refInfo := usedRefIdxsOfWConst c
  let refsTree := buildIdxDigestTree c.refs
  match resolveRefAddrsTree refsTree refInfo.constRefs,
        resolveRefAddrsTree refsTree refInfo.blobRefs with
  | some cDeps, some bDeps =>
    let blobs' ← liftE (loadBlobsFast store bDeps st.blobs)
    let hintTag := match c.info with
      | .defn d => if wDefKindEq d.kind .defn then lookupHintTag store addr else 0
      | _ => 0
    let st1 : LoadedEnv := recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
    let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
    let baseDeps := listAppendDigestWords cDeps litDeps
    match c.info with
    | .dPrj _ blk =>
      let bc ← lookupWConst store cacheRef blk
      if wConstIsUnsafe bc then
        throw s!"evProof.dPrj({displayAddr store.names blk}): unsafe block"
      let bRefInfo := usedRefIdxsOfWConst bc
      let bRefsTree := buildIdxDigestTree bc.refs
      match resolveRefAddrsTree bRefsTree bRefInfo.constRefs,
            resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
      | some bcDeps, some bbDeps =>
        let blobs2 ← liftE (loadBlobsFast store bbDeps st1.blobs)
        let st2 := recordLoadedConst { addr := blk, c := bc, hintTag := 0 } { st1 with blobs := blobs2 }
        let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
        return (st2, listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps))
      | _, _ => throw s!"evProof.dPrj({displayAddr store.names blk}): ref resolution failed"
    | _ => return (st1, baseDeps)
  | _, _ => throw s!"evProof({displayAddr store.names addr}): ref resolution failed"

private def loadEvProofsFast (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (rt : WRoleTable) (addrs : List DigestWords) (st : LoadedEnv) :
    CheckM (LoadedEnv × List DigestWords) := do
  let mut curSt := st
  let mut allDeps : List DigestWords := []
  for pAddr in addrs do
    let (st', deps) ← loadOneEvConstFast store cacheRef rt pAddr curSt
    curSt := st'
    allDeps := listAppendDigestWords allDeps deps
  return (curSt, allDeps)

private def loadBlockCachedFast (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (st : LoadedEnv) (blockAddr : DigestWords) : CheckM (WConstant × LoadedEnv) := do
  match constTrieLookup st.consts blockAddr with
  | some existing => return (existing.c, st)
  | none =>
    let blkC ← lookupWConst store cacheRef blockAddr
    return (blkC, recordLoadedConst { addr := blockAddr, c := blkC, hintTag := 0 } st)

private def loadModelAdviceFast (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv) :
    CheckM (LoadedEnv × List WorkItem) := do
  let lc ← match constTrieLookup st.consts blockAddr with
    | none => throw s!"loadModelAdvice: block {displayAddr store.names blockAddr} not loaded"
    | some lc => pure lc
  match lc.c.info with
  | .muts ms =>
    if !blockIsModeled blake3WordsFast st blockAddr lc.c ms then
      return (st, [])
    match addrDigestLookup st.modelRecBlocks blockAddr with
    | some _ => return (st, [])
    | none =>
      let payloadBA ← match store.models[blockAddr]? with
        | none =>
          throw s!"missing model advice payload for modeled block {displayAddr store.names blockAddr} ({shortHex blockAddr}) — pass --models <path>.ixm"
        | some ba => pure ba
      if payloadBA.size == 0 then
        throw s!"empty model advice payload for modeled block {displayAddr store.names blockAddr} ({shortHex blockAddr})"
      let pHead := parseModelPayloadHead (byteListOfBA payloadBA)
      if !pHead.ok then
        throw s!"parseModelPayloadHead failed for {displayAddr store.names blockAddr}"
      let recBlock := pHead.recBlock
      let (recC, st1, recDeps) ← match constTrieLookup st.consts recBlock with
        | some existing =>
          let rRefInfo := usedRefIdxsOfWConst existing.c
          let rRefsTree := buildIdxDigestTree existing.c.refs
          match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
          | none => throw s!"model recBlock ref resolution failed ({shortHex recBlock})"
          | some rcDeps =>
            let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
            pure (existing.c, st, listAppendDigestWords rcDeps rImpl)
        | none => do
          let recC ← lookupWConst store cacheRef recBlock
          if wConstIsUnsafe recC then
            throw s!"model recBlock {shortHex recBlock} is unsafe"
          let rRefInfo := usedRefIdxsOfWConst recC
          let rRefsTree := buildIdxDigestTree recC.refs
          match resolveRefAddrsTree rRefsTree rRefInfo.constRefs,
                resolveRefAddrsTree rRefsTree rRefInfo.blobRefs with
          | some rcDeps, some rbDeps =>
            let blobs' ← liftE (loadBlobsFast store rbDeps st.blobs)
            let recLC : LoadedConst := { addr := recBlock, c := recC, hintTag := 0 }
            let st1 := recordLoadedConst recLC { st with blobs := blobs' }
            let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
            pure (recC, st1, listAppendDigestWords rcDeps rImpl)
          | _, _ => throw s!"model recBlock ref/blob resolution failed ({shortHex recBlock})"
      let (_, firstInd) ← match findFirstIndc 0 ms with
        | none => throw s!"loadModelAdvice: no indc in {displayAddr store.names blockAddr}"
        | some p => pure p
      let indLvls := firstInd.lvls
      let recMetas ← match collectRecBlockMeta rt blake3WordsFast recBlock indLvls recC with
        | none => throw s!"collectRecBlockMeta failed for {displayAddr store.names blockAddr}"
        | some m => pure m
      let (typeKeys, ctorKeys) :=
        collectBlockTypeAndCtorKeysAux rt blake3WordsFast blockAddr 0 ms
      let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
        recMetas.length (sumModelRecRules recMetas) pHead.tail
      if !pTail.ok then
        throw s!"parseModelPayloadTail failed for {displayAddr store.names blockAddr}"
      let mk1 ← match insertSimpleModels st1.modelKeys typeKeys pTail.typeModels with
        | none => throw s!"insertSimpleModels(types) failed for {displayAddr store.names blockAddr}"
        | some mk => pure mk
      let mk2 ← match insertSimpleModels mk1 ctorKeys pTail.ctorModels with
        | none => throw s!"insertSimpleModels(ctors) failed for {displayAddr store.names blockAddr}"
        | some mk => pure mk
      let mk3 ← match insertRecAndIotaModels mk2 indLvls recMetas pTail.recModels pTail.iotas with
        | none => throw s!"insertRecAndIotaModels failed for {displayAddr store.names blockAddr}"
        | some mk => pure mk
      let mk4 ← match insertProjModelsIfPresent mk3 typeKeys ms pTail.tail with
        | none => throw s!"insertProjModelsIfPresent failed for {displayAddr store.names blockAddr}"
        | some mk => pure mk
      let st2 : LoadedEnv :=
        { st1 with
          adviceSet := addrSetInsertList st1.adviceSet pHead.advice
          modelKeys := mk4
          modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr recBlock }
      let nextW := listAppendWorkItem (mkWorkItems false recDeps)
        (mkWorkItems false pHead.advice)
      return (st2, nextW)
  | _ => return (st, [])

private def finishAssumedRefsFast (store : FastStore) (rt : WRoleTable)
    (addr : DigestWords) (c : WConstant) (alreadyCached : Bool)
    (refInfo : WConstRefs) (refs : List DigestWords) (ownerDeps : List DigestWords)
    (st : LoadedEnv) (todo : List WorkItem) : CheckM (LoadedEnv × List WorkItem) := do
  let refsTree := buildIdxDigestTree refs
  match resolveRefAddrsTree refsTree refInfo.constRefs,
        resolveRefAddrsTree refsTree refInfo.blobRefs with
  | some cDeps, some bDeps =>
    let blobs' ← liftE (loadBlobsFast store bDeps st.blobs)
    let st1 : LoadedEnv :=
      if alreadyCached then { st with blobs := blobs' }
      else
        let hintTag := match c.info with
          | .defn d => if wDefKindEq d.kind .defn then lookupHintTag store addr else 0
          | _ => 0
        recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
    let implDeps := implicitDepsForAssumedConst rt addr refInfo.hasNatLit refInfo.hasStrLit
    let nextTodo :=
      listAppendWorkItem (mkWorkItems false ownerDeps)
        (listAppendWorkItem (mkWorkItems false cDeps)
          (listAppendWorkItem (mkWorkItems false implDeps)
            (.exit addr true :: todo)))
    return (st1, nextTodo)
  | _, _ => throw s!"assumed ref resolution failed for {displayAddr store.names addr}"

private def collectAssumedNodeFast (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (rt : WRoleTable) (ownedSet : AddrNatTrie) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (st : LoadedEnv) (todo : List WorkItem) :
    CheckM (LoadedEnv × List WorkItem) := do
  let emptyRefs : WConstRefs :=
    { constRefs := [], constRefSet := .empty, blobRefs := [], blobRefSet := .empty,
      hasNatLit := false, hasStrLit := false }
  match c.info with
  | .quot _ =>
    let eqDeps := lookupRoleListAddrs rt [.eq]
    return (cacheAssumedSelf alreadyCached addr c st,
      listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo))
  | .axio _ =>
    if isQuotSoundKey (keyOfAddr rt addr) then
      let eqDeps := lookupRoleListAddrs rt [.eq]
      return (cacheAssumedSelf alreadyCached addr c st,
        listAppendWorkItem (mkWorkItems false eqDeps) (.exit addr true :: todo))
    else
      finishAssumedRefsFast store rt addr c alreadyCached
        (usedRefIdxsOfAssumedWConst c) c.refs [] st todo
  | .iPrj _ blockAddr | .cPrj _ _ blockAddr =>
    return (cacheAssumedSelf alreadyCached addr c st,
      .enter blockAddr false :: .exit addr true :: todo)
  | .rPrj idx blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some _ =>
      return (cacheAssumedSelf alreadyCached addr c st,
        .enter blockAddr false :: .exit addr true :: todo)
    | none =>
      let (blkC, st0) ← loadBlockCachedFast store cacheRef st blockAddr
      match blkC.info with
      | .muts ms =>
        if !mutsHasIndc ms then
          return (cacheAssumedSelf alreadyCached addr c st0,
            .enter blockAddr false :: .exit addr true :: todo)
        else match nthMutConst? idx ms with
        | some (.recr r) =>
          let rawTree := buildRawWExprTree blkC.sharing
          let refInfo :=
            (collectWRecFollowShare rawTree { refs := emptyRefs, visitedShare := .empty } r).refs
          finishAssumedRefsFast store rt addr c alreadyCached
            refInfo blkC.refs [blockAddr] st0 todo
        | _ => throw s!"assumed rPrj({displayAddr store.names addr}): idx {idx} not a recr"
      | _ =>
        return (cacheAssumedSelf alreadyCached addr c st0,
          .enter blockAddr false :: .exit addr true :: todo)
  | .dPrj idx blockAddr =>
    if addrSetContains ownedSet blockAddr || addrSetContains st.adviceSet blockAddr then
      return (cacheAssumedSelf alreadyCached addr c st,
        .enter blockAddr false :: .exit addr true :: todo)
    else
      let (blkC, st0) ← loadBlockCachedFast store cacheRef st blockAddr
      match blkC.info with
      | .muts ms =>
        match nthMutConst? idx ms with
        | some (.defn d) =>
          let rawTree := buildRawWExprTree blkC.sharing
          let fs0 : FollowShareRefsRecur :=
            { refs := emptyRefs, recurIdxs := [], recurSet := .empty, visitedShare := .empty }
          let fs1 := collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs0 d.typ
          let fs := match d.kind with
            | .defn => collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs1 d.value
            | .thm | .opaq => fs1
          let refsTree := buildIdxDigestTree blkC.refs
          match resolveRefAddrsTree refsTree fs.refs.constRefs,
                resolveRefAddrsTree refsTree fs.refs.blobRefs with
          | some cDeps, some bDeps =>
            let blobs' ← liftE (loadBlobsFast store bDeps st0.blobs)
            let recurDeps ← match resolveRecurSiblingAddrs blake3WordsFast blockAddr idx ms fs.recurIdxs with
              | none => throw s!"assumed dPrj({displayAddr store.names addr}): recur sibling resolve failed"
              | some ds => pure ds
            let st1 : LoadedEnv :=
              if alreadyCached then { st0 with blobs := blobs' }
              else
                let hintTag := match d.kind with
                  | .defn => lookupHintTag store addr
                  | .thm | .opaq => 0
                recordLoadedConst { addr, c, hintTag } { st0 with blobs := blobs' }
            let implDeps := implicitDepsForAssumedConst rt addr fs.refs.hasNatLit fs.refs.hasStrLit
            let nextTodo :=
              listAppendWorkItem (mkWorkItems false cDeps)
                (listAppendWorkItem (mkWorkItems false recurDeps)
                  (listAppendWorkItem (mkWorkItems false implDeps)
                    (.exit addr true :: todo)))
            return (st1, nextTodo)
          | _, _ => throw s!"assumed dPrj({displayAddr store.names addr}): ref resolution failed"
        | _ => throw s!"assumed dPrj({displayAddr store.names addr}): idx {idx} not a defn"
      | _ => throw s!"assumed dPrj({displayAddr store.names addr}): block not muts"
  | .muts ms =>
    if !mutsHasIndc ms then
      finishAssumedRefsFast store rt addr c alreadyCached
        (usedRefIdxsOfAssumedWConst c) c.refs [] st todo
    else match findFirstIndc 0 ms with
    | none => throw s!"assumed muts({displayAddr store.names addr}): findFirstIndc failed"
    | some (firstPos, firstInd) =>
      let firstKey := keyOfAddr rt (mutMemberProjAddr blake3WordsFast addr firstPos (.indc firstInd))
      match basisKindOfKey? firstKey with
      | some _ =>
        return (cacheAssumedSelf alreadyCached addr c st, .exit addr true :: todo)
      | none =>
        let rawTree := buildRawWExprTree c.sharing
        let refInfo :=
          (collectWIndMutsOnlyRefs rawTree { refs := emptyRefs, visitedShare := .empty } ms).refs
        finishAssumedRefsFast store rt addr c alreadyCached refInfo c.refs [] st todo
  | .defn _ | .recr _ =>
    finishAssumedRefsFast store rt addr c alreadyCached
      (usedRefIdxsOfAssumedWConst c) c.refs [] st todo

/-- Total iterative `O(1)` `HashMap`-backed collector matching `ClaimVerify.collectPureFuel`
step-for-step with zero recursion-depth limits and rich error diagnostics. -/
def collectFast (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (rt : WRoleTable) (useAssumed strictOwned : Bool) (asmSet ownedSet : AddrNatTrie)
    (initTodo : List WorkItem) : CheckM LoadedEnv := do
  let mut todo := initTodo
  let mut visiting : AddrNatTrie := .empty
  let mut st : LoadedEnv := default
  for _ in [0:100000000] do
    match todo with
    | [] => break
    | item :: rest =>
      todo := rest
      match item with
      | .exit addr isAssumed =>
        if !addrSetContains st.orderSet addr then
          let assumed' := if isAssumed then addrSetInsert st.assumedSet addr else st.assumedSet
          st := { st with
                    orderSet := addrSetInsert st.orderSet addr
                    order := addr :: st.order
                    assumedSet := assumed' }
      | .checkModel addr =>
        let (st', nextWork) ← loadModelAdviceFast store cacheRef rt addr st
        st := st'
        todo := listAppendWorkItem nextWork todo
      | .enter addr enforceOwned =>
        let inAsm := addrSetContains asmSet addr
        let inOwned := addrSetContains ownedSet addr
        let inOwnedOrAdv := inOwned || addrSetContains st.adviceSet addr
        if enforceOwned && !inAsm && !inOwnedOrAdv then
          throw s!"strictOwned violation: {displayAddr store.names addr} ({shortHex addr}) neither owned nor in frontier"
        if addrSetContains st.orderSet addr || addrSetContains visiting addr then
          continue
        let isAssumed0 := useAssumed && !inOwnedOrAdv
        let (c, alreadyCached) ← match constTrieLookup st.consts addr with
          | some existing => pure (existing.c, true)
          | none => do
            let c ← lookupWConst store cacheRef addr
            pure (c, false)
        let isAssumed := isAssumed0 && !ownerInAdvice st.adviceSet c.info
        visiting := addrSetInsert visiting addr
        if isAssumed then
          let (st', nextTodo) ←
            collectAssumedNodeFast store cacheRef rt ownedSet addr c alreadyCached st todo
          st := st'
          todo := nextTodo
        else
          if wConstIsUnsafe c then
            throw s!"unsafe owned constant {displayAddr store.names addr} ({shortHex addr})"
          let childEnforce := strictOwned && inOwned
          let refInfo := usedRefIdxsOfWConst c
          let refsTree := buildIdxDigestTree c.refs
          match resolveRefAddrsTree refsTree refInfo.constRefs,
                resolveRefAddrsTree refsTree refInfo.blobRefs with
          | some cDeps, some bDeps =>
            let blobs' ← liftE (loadBlobsFast store bDeps st.blobs)
            let st1 : LoadedEnv :=
              if alreadyCached then { st with blobs := blobs' }
              else
                let hintTag := match c.info with
                  | .defn d => if wDefKindEq d.kind .defn then lookupHintTag store addr else 0
                  | _ => 0
                recordLoadedConst { addr, c, hintTag } { st with blobs := blobs' }
            let (stEv, evDeps) ←
              loadEvProofsFast store cacheRef rt (evProofAddrsForDivMod rt addr) st1
            let ownerDeps := constOwnerDeps c.info
            let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let isIndMuts := match c.info with
              | .muts ms => mutsHasIndc ms
              | _ => false
            let tailTodo :=
              if isIndMuts then .checkModel addr :: .exit addr false :: todo
              else .exit addr false :: todo
            let (stFin, extraDeps) ← match c.info with
              | .rPrj idx blockAddr =>
                if !(useAssumed && !addrSetContains ownedSet blockAddr &&
                     !addrSetContains stEv.adviceSet blockAddr) then
                  pure (stEv, ([] : List DigestWords))
                else match basisKindOfRoleAddr? rt addr with
                | some _ => pure (stEv, [])
                | none => do
                  let (blkC, stB) ← loadBlockCachedFast store cacheRef stEv blockAddr
                  match blkC.info with
                  | .muts ms =>
                    if !mutsHasIndc ms then pure (stB, [])
                    else match nthMutConst? idx ms with
                    | some (.recr r) =>
                      let emptyRefs : WConstRefs :=
                        { constRefs := [], constRefSet := .empty, blobRefs := [],
                          blobRefSet := .empty, hasNatLit := false, hasStrLit := false }
                      let rawTree := buildRawWExprTree blkC.sharing
                      let rInfo :=
                        (collectWRecFollowShare rawTree { refs := emptyRefs, visitedShare := .empty } r).refs
                      let bRefsTree := buildIdxDigestTree blkC.refs
                      match resolveRefAddrsTree bRefsTree rInfo.constRefs,
                            resolveRefAddrsTree bRefsTree rInfo.blobRefs with
                      | some rcDeps, some rbDeps =>
                        let blobsR ← liftE (loadBlobsFast store rbDeps stB.blobs)
                        let rImpl := implicitDepsForAssumedConst rt addr rInfo.hasNatLit rInfo.hasStrLit
                        pure ({ stB with blobs := blobsR }, listAppendDigestWords rcDeps rImpl)
                      | _, _ => throw s!"owned rPrj ref resolve failed ({displayAddr store.names addr})"
                    | _ => throw s!"owned rPrj idx {idx} not recr ({displayAddr store.names addr})"
                  | _ => pure (stB, [])
              | _ => pure (stEv, [])
            st := stFin
            todo :=
              listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                  (listAppendWorkItem (mkWorkItems false implDeps)
                    (listAppendWorkItem (mkWorkItems false evDeps)
                      (listAppendWorkItem (mkWorkItems false extraDeps) tailTodo))))
          | _, _ => throw s!"owned({displayAddr store.names addr}): ref resolution failed"
  if !todo.isEmpty then
    throw "collectFast exceeded 100M step budget"
  return { st with order := listReverseDigestWords st.order }

/-! ## Section 5: Step-by-Step Traced Interleaved Planner & `FinalCheck` Executor -/

inductive TraceStep where
  | assumed (addr : DigestWords) (cis : List (ConstantInfo .anon))
  | owned (addr : DigestWords) (ds : List (Declaration .anon)) (preAnnotated : Bool)

structure RunConfig where
  slowMs : Nat := 500
  traceSteps : Bool := false
  flushEachDecl : Bool := false

structure RunStats where
  collectMs : Nat
  planMs : Nat
  execMs : Nat
  plannedCount : Nat
  ownedDeclCount : Nat
  assumedStepCount : Nat
  slowCount : Nat
  slowestName : String
  slowestMs : Nat

private def planDeclsTraced (names : Std.HashMap DigestWords Ix.Kernel.Name)
    (cfg : RunConfig) (effPre : Bool) (acc0 : PlanAcc) (ds : List (Declaration .anon))
    (slowCount0 : Nat) (slowestName0 : String) (slowestMs0 : Nat) :
    CheckM (PlanAcc × Nat × String × Nat) := do
  let mut acc := acc0
  let mut slowCount := slowCount0
  let mut slowestName := slowestName0
  let mut slowestMs := slowestMs0
  for d in ds do
    let label := displayDecl names d
    if cfg.traceSteps || cfg.flushEachDecl then
      logLine s!"  [plan:START] {label} (pre={effPre})"
    let t0 ← IO.monoMsNow
    match planDeclCisFinal effPre acc d with
    | none =>
      let dt := (← IO.monoMsNow) - t0
      logLine s!"  [plan:FAIL] {label} (pre={effPre}, {dt}ms)"
      throw s!"planDeclCisFinal failed on {label} (pre={effPre}, {dt}ms)"
    | some acc' =>
      let dt := (← IO.monoMsNow) - t0
      acc := acc'
      if dt > slowestMs then
        slowestMs := dt
        slowestName := s!"plan:{label}"
      if dt ≥ cfg.slowMs then
        slowCount := slowCount + 1
      if cfg.traceSteps || cfg.flushEachDecl || dt ≥ cfg.slowMs then
        logLine s!"  [plan:OK] {label} (pre={effPre}, {dt}ms)"
  return (acc, slowCount, slowestName, slowestMs)

private def execDeclsTraced (names : Std.HashMap DigestWords Ix.Kernel.Name)
    (cfg : RunConfig) (ev : Evidences .anon) (effPre : Bool)
    (st0 : FinalEnv .anon × Nat × Env .anon) (ds : List (Declaration .anon))
    (ownedDeclCount0 slowCount0 : Nat) (slowestName0 : String) (slowestMs0 : Nat) :
    CheckM ((FinalEnv .anon × Nat × Env .anon) × Nat × Nat × String × Nat) := do
  let mut st := st0
  let mut ownedDeclCount := ownedDeclCount0
  let mut slowCount := slowCount0
  let mut slowestName := slowestName0
  let mut slowestMs := slowestMs0
  for d in ds do
    let label := displayDecl names d
    let limBefore := st.2.1
    if cfg.traceSteps || cfg.flushEachDecl then
      logLine s!"  [exec:START] {label} (pre={effPre}, limit={limBefore})"
    let t0 ← IO.monoMsNow
    match checkDeclTrieFinal claimKernelFuel effPre ev st d with
    | .error _ =>
      let dt := (← IO.monoMsNow) - t0
      let preHint :=
        if effPre then
          match checkDeclTrieFinal claimKernelFuel false ev st d with
          | .ok _ => " [DIAG: passes with preAnnotated=false -> BinderBlock mismatch!]"
          | .error _ => " [DIAG: also fails with preAnnotated=false]"
        else
          ""
      logLine s!"  [exec:FAIL] {label} (pre={effPre}, limit={limBefore}, {dt}ms){preHint}"
      throw s!"checkDeclTrieFinal failed on {label} (pre={effPre}, limit={limBefore}, {dt}ms){preHint}"
    | .ok st' =>
      let dt := (← IO.monoMsNow) - t0
      st := st'
      ownedDeclCount := ownedDeclCount + 1
      if dt > slowestMs then
        slowestMs := dt
        slowestName := label
      if dt ≥ cfg.slowMs then
        slowCount := slowCount + 1
      if cfg.traceSteps || cfg.flushEachDecl || dt ≥ cfg.slowMs then
        logLine s!"  [exec:OK] {label} (pre={effPre}, limit={limBefore}->{st'.2.1}, {dt}ms)"
  return (st, ownedDeclCount, slowCount, slowestName, slowestMs)

/-- Execute the exact `ClaimVerify.verifyCheckEnvCircuit` verification pipeline (Phase 0
collect → Phase 1 plan → Phase 2 `FinalCheck`) for one `(owned, frontier)` pair. -/
def verifyOwnedSet (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (owned : Array DigestWords) (frontier : Array DigestWords) (cfg : RunConfig) :
    CheckM RunStats := do
  let rt := store.roleTable
  let ownedList := owned.toList
  if anyAddrIsInertRole rt ownedList then
    throw "owned set contains an inert role address"
  let hasAsm := !frontier.isEmpty
  let asmList := frontier.toList
  let asmSet := addrSetOfDigestList .empty asmList
  if anyDigestInSet asmSet ownedList then
    throw "frontier overlaps owned set"
  let ownedSet := addrSetOfDigestList .empty ownedList

  -- Phase 0: Transitive DFS collection
  let tCollect0 ← IO.monoMsNow
  let st ← collectFast store cacheRef rt hasAsm hasAsm asmSet ownedSet
    (mkWorkItems hasAsm ownedList)
  let collectMs := (← IO.monoMsNow) - tCollect0
  if anyDigestInSet st.assumedSet ownedList then
    throw "[collect] owned constant ended up marked assumed"

  let mut slowCount : Nat := 0
  let mut slowestName : String := "-"
  let mut slowestMs : Nat := 0
  let mut ownedDeclCount : Nat := 0
  let mut assumedStepCount : Nat := 0

  if !hasAsm then
    -- Self-contained path (`optAsm = none`): `buildDeclsFromLoaded` → plan → `checkDeclTrieFinal`
    let tPlan0 ← IO.monoMsNow
    let (ds, ev, preOk) ← match buildDeclsFromLoaded rt blake3WordsFast st with
      | none => throw "[plan] buildDeclsFromLoaded failed"
      | some res => pure res
    let acc0 : PlanAcc := { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
    let (accFin, sc1, sn1, sm1) ← planDeclsTraced store.names cfg preOk acc0 ds
      slowCount slowestName slowestMs
    slowCount := sc1; slowestName := sn1; slowestMs := sm1
    let planned := listReverseConstInfo accFin.revPlanned
    let planMs := (← IO.monoMsNow) - tPlan0

    let tExec0 ← IO.monoMsNow
    let final := mkFinalTrie planned
    let ctx0 := mkFinalEnv final 0
    let (stExec, odc, sc2, sn2, sm2) ← execDeclsTraced store.names cfg ev preOk
      (ctx0, 0, Env.empty) ds ownedDeclCount slowCount slowestName slowestMs
    ownedDeclCount := odc; slowCount := sc2; slowestName := sn2; slowestMs := sm2
    let execMs := (← IO.monoMsNow) - tExec0
    if stExec.2.1 != planned.length then
      throw s!"[exec] final ceiling mismatch: limit={stExec.2.1} vs planned={planned.length}"
    return { collectMs, planMs, execMs, plannedCount := planned.length,
             ownedDeclCount, assumedStepCount, slowCount, slowestName, slowestMs }
  else
    -- Compositional interleaved path (`optAsm = some _`): exact `runInterleaved` twin
    let tPlan0 ← IO.monoMsNow
    let evRes := resolveEvEntries rt blake3WordsFast st rt.evidence
    let mut emitted : AddrNatTrie := .empty
    let mut acc : PlanAcc := { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
    let mut revSteps : List TraceStep := []
    for addr in st.order do
      if isAssumedOrOrphanRec rt blake3WordsFast st addr then
        let tS0 ← IO.monoMsNow
        match stepAssumedAt rt blake3WordsFast st emitted addr acc.trie with
        | none =>
          throw s!"[plan] stepAssumedAt failed on {displayAddr store.names addr} ({shortHex addr})"
        | some (emitted', cis) =>
          let dt := (← IO.monoMsNow) - tS0
          emitted := emitted'
          acc := planPushCisIdemp acc cis
          if !cis.isEmpty then
            revSteps := .assumed addr cis :: revSteps
          if cfg.traceSteps || dt ≥ cfg.slowMs then
            logLine s!"  [plan:asm] {displayAddr store.names addr} ({cis.length} cis, {dt}ms)"
      else
        match buildOwnedDeclsAt rt blake3WordsFast st emitted addr with
        | none =>
          throw s!"[plan] buildOwnedDeclsAt failed on {displayAddr store.names addr} ({shortHex addr})"
        | some (emitted', ds, preOk) =>
          emitted := emitted'
          if !ds.isEmpty then
            let effPre := effPreForDecls preOk evRes.2 ds
            let (acc', sc1, sn1, sm1) ← planDeclsTraced store.names cfg effPre acc ds
              slowCount slowestName slowestMs
            acc := acc'; slowCount := sc1; slowestName := sn1; slowestMs := sm1
            revSteps := .owned addr ds effPre :: revSteps
    let planned := listReverseConstInfo acc.revPlanned
    let steps := revSteps.reverse
    let planMs := (← IO.monoMsNow) - tPlan0

    let tExec0 ← IO.monoMsNow
    let final := mkFinalTrie planned
    let ctx0 := mkFinalEnv final 0
    let mut stExec : FinalEnv .anon × Nat × Env .anon := (ctx0, 0, Env.empty)
    for step in steps do
      match step with
      | .assumed addr cis =>
        assumedStepCount := assumedStepCount + 1
        let limBefore := stExec.2.1
        if cfg.traceSteps then
          logLine s!"  [exec:asm:START] {displayAddr store.names addr} ({cis.length} cis, limit={limBefore})"
        let tA0 ← IO.monoMsNow
        match advanceAssumedListFinal stExec cis with
        | none =>
          let dt := (← IO.monoMsNow) - tA0
          logLine s!"  [exec:asm:FAIL] {displayAddr store.names addr} ({cis.length} cis, limit={limBefore}, {dt}ms)"
          throw s!"[exec] advanceAssumedListFinal failed at {displayAddr store.names addr} (limit={limBefore})"
        | some stExec' =>
          let dt := (← IO.monoMsNow) - tA0
          stExec := stExec'
          if dt > slowestMs then
            slowestMs := dt
            slowestName := s!"asm:{displayAddr store.names addr}"
          if dt ≥ cfg.slowMs then
            slowCount := slowCount + 1
          if cfg.traceSteps || dt ≥ cfg.slowMs then
            logLine s!"  [exec:asm:OK] {displayAddr store.names addr} ({cis.length} cis, limit={limBefore}->{stExec'.2.1}, {dt}ms)"
      | .owned _addr ds effPre =>
        let (stExec', odc, sc2, sn2, sm2) ← execDeclsTraced store.names cfg evRes.1 effPre
          stExec ds ownedDeclCount slowCount slowestName slowestMs
        stExec := stExec'; ownedDeclCount := odc; slowCount := sc2; slowestName := sn2; slowestMs := sm2
    let execMs := (← IO.monoMsNow) - tExec0
    if stExec.2.1 != planned.length then
      throw s!"[exec] final ceiling mismatch: limit={stExec.2.1} vs planned={planned.length}"
    return { collectMs, planMs, execMs, plannedCount := planned.length,
             ownedDeclCount, assumedStepCount, slowCount, slowestName, slowestMs }

/-! ## Section 6: CLI Argument Parsing & Shard / Drill Driver -/

structure CliOptions where
  ixePath : Option String := none
  ixesPath : Option String := none
  modelsPath : Option String := none
  shardIds : Array Nat := #[]
  runAll : Bool := false
  drill : Bool := false
  blockIdx : Option Nat := none
  slowMs : Nat := 500
  traceSteps : Bool := false
  help : Bool := false

def usage : String :=
  "Usage: ixvm-native-check --ixe <path> --ixes <path> [--models <path>]\n" ++
  "                         [--shard <id> | --shards <a,b,c-d> | --all]\n" ++
  "                         [--drill] [--block <idx>] [--slow-ms <N>] [--trace-steps]\n"

private def parseShardSpec (spec : String) : Except String (Array Nat) := do
  let mut out : Array Nat := #[]
  for rawPiece in spec.splitOn "," do
    let piece := rawPiece.trimAscii.toString
    if piece.isEmpty then continue
    match piece.splitOn "-" with
    | [one] =>
      match one.toNat? with
      | some n => out := out.push n
      | none => throw s!"invalid shard id '{one}'"
    | [loS, hiS] =>
      match loS.toNat?, hiS.toNat? with
      | some lo, some hi =>
        if lo > hi then throw s!"invalid shard range '{piece}' (lo > hi)"
        for k in [lo:hi + 1] do
          out := out.push k
      | _, _ => throw s!"invalid shard range '{piece}'"
    | _ => throw s!"invalid shard spec '{piece}'"
  return out

def parseArgs : List String → CliOptions → Except String CliOptions
  | [], opts => .ok opts
  | "--help" :: _, opts => .ok { opts with help := true }
  | "-h" :: _, opts => .ok { opts with help := true }
  | "--ixe" :: p :: rest, opts => parseArgs rest { opts with ixePath := some p }
  | "--ixes" :: p :: rest, opts => parseArgs rest { opts with ixesPath := some p }
  | "--models" :: p :: rest, opts => parseArgs rest { opts with modelsPath := some p }
  | "--shard" :: idS :: rest, opts =>
    match idS.toNat? with
    | some n => parseArgs rest { opts with shardIds := opts.shardIds.push n }
    | none => .error s!"--shard expects a natural number, got '{idS}'"
  | "--shards" :: spec :: rest, opts => do
    let ids ← parseShardSpec spec
    parseArgs rest { opts with shardIds := opts.shardIds ++ ids }
  | "--all" :: rest, opts => parseArgs rest { opts with runAll := true }
  | "--drill" :: rest, opts => parseArgs rest { opts with drill := true }
  | "--block" :: bS :: rest, opts =>
    match bS.toNat? with
    | some n => parseArgs rest { opts with blockIdx := some n }
    | none => .error s!"--block expects a natural number, got '{bS}'"
  | "--slow-ms" :: msS :: rest, opts =>
    match msS.toNat? with
    | some n => parseArgs rest { opts with slowMs := n }
    | none => .error s!"--slow-ms expects a natural number, got '{msS}'"
  | "--trace-steps" :: rest, opts => parseArgs rest { opts with traceSteps := true }
  | flag :: _, _ => .error s!"unknown or incomplete argument '{flag}'"

/-- Run `--drill` over each owned block of shard `shardId` individually, printing & flushing
before and after each block (and before/after each declaration inside it). -/
private def runShardDrill (store : FastStore) (cacheRef : IO.Ref WConstCache)
    (inert : Std.HashSet DigestWords) (shardId : Nat)
    (blocks : Array DigestWords) (rawOwned : Array DigestWords)
    (blockFilter? : Option Nat) (cfg : RunConfig) : IO (Nat × Nat × Nat) := do
  let mut byBlock : Std.HashMap DigestWords (Array DigestWords) := {}
  for a in rawOwned do
    if !inert.contains a && !outsideLogicAt store a then
      if let some raw := store.consts[a]? then
        if let .ok blk := checkBlockOfBytes a raw then
          byBlock := byBlock.alter blk fun
            | some arr => some (arr.push a)
            | none => some #[a]
  let drillCfg : RunConfig := { cfg with flushEachDecl := true }
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  let mut skipped : Nat := 0
  logLine s!"SHARD {shardId}: DRILL START ({blocks.size} blocks, rawOwned={rawOwned.size})"
  for i in [0:blocks.size] do
    if let some onlyIdx := blockFilter? then
      if i != onlyIdx then continue
    let blk := blocks[i]!
    let blkName := displayAddr store.names blk
    let blkOwnedRaw := match byBlock[blk]? with | some arr => arr | none => #[]
    let blkOwned := blkOwnedRaw.qsort digestBytesLt
    if blkOwned.isEmpty then
      skipped := skipped + 1
      logLine s!"DRILL shard={shardId} block={i}/{blocks.size} {shortHex blk} {blkName}: SKIP (0 claimable)"
      continue
    let frontier := computeThinFrontier store blkOwned
    logLine s!"DRILL shard={shardId} block={i}/{blocks.size} {shortHex blk} {blkName}: START (owned={blkOwned.size}, frontier={frontier.size})"
    let t0 ← IO.monoMsNow
    match ← (verifyOwnedSet store cacheRef blkOwned frontier drillCfg).run with
    | .ok stats =>
      let totalMs := (← IO.monoMsNow) - t0
      passed := passed + 1
      logLine s!"DRILL shard={shardId} block={i}/{blocks.size} {shortHex blk} {blkName}: OK ({totalMs}ms, collect={stats.collectMs}ms, plan={stats.planMs}ms, exec={stats.execMs}ms, planned={stats.plannedCount}, decls={stats.ownedDeclCount})"
    | .error e =>
      let totalMs := (← IO.monoMsNow) - t0
      failed := failed + 1
      logLine s!"DRILL shard={shardId} block={i}/{blocks.size} {shortHex blk} {blkName}: FAIL ({totalMs}ms): {e}"
  logLine s!"SHARD {shardId}: DRILL SUMMARY passed={passed} failed={failed} skipped={skipped}"
  return (passed, failed, skipped)

private def loadInputs (ixePath ixesPath : String) (modelsPath? : Option String) :
    CheckM (FastStore × Array (Array DigestWords) × Array (Array DigestWords)) := do
  let tIxe0 ← IO.monoMsNow
  let ixeBytes ← IO.FS.readBinFile (System.FilePath.mk ixePath)
  let mut store ← match parseIxe ixeBytes with
    | .ok s => pure s
    | .error e => throw s!"failed to parse {ixePath}: {e}"
  logLine s!"[load] ixe={ixePath}: consts={store.consts.size} blobs={store.blobs.size} hints={store.tags.size} names={store.names.size} roleBound={store.roleTable.bound.length} ({(← IO.monoMsNow) - tIxe0}ms)"
  if !store.hasRoleBinding then
    errLine "[warn] .ixe has no v5 role binding; using empty WRoleTable"
  if let some mPath := modelsPath? then
    let tM0 ← IO.monoMsNow
    let mBytes ← IO.FS.readBinFile (System.FilePath.mk mPath)
    let (store', nRecs, nPayloads) ← match loadIxmIntoStore store mBytes with
      | .ok r => pure r
      | .error e => throw s!"failed to parse {mPath}: {e}"
    store := store'
    logLine s!"[load] models={mPath}: records={nRecs} payloads={nPayloads} ({(← IO.monoMsNow) - tM0}ms)"
  let tIxes0 ← IO.monoMsNow
  let ixesBytes ← IO.FS.readBinFile (System.FilePath.mk ixesPath)
  let shards ← match parseIxes ixesBytes with
    | .ok s => pure s
    | .error e => throw s!"failed to parse {ixesPath}: {e}"
  let ownedByShard ← match ownedPerShard store shards with
    | .ok o => pure o
    | .error e => throw s!"ownedPerShard failed: {e}"
  logLine s!"[load] ixes={ixesPath}: shards={shards.size} ({(← IO.monoMsNow) - tIxes0}ms)"
  return (store, shards, ownedByShard)

def runCli (opts : CliOptions) : IO UInt32 := do
  if opts.help then
    logLine usage
    return 0
  let some ixePath := opts.ixePath
    | do
      errLine "ixvm-native-check: missing required --ixe <path>"
      errLine usage
      return 2
  let some ixesPath := opts.ixesPath
    | do
      errLine "ixvm-native-check: missing required --ixes <path>"
      errLine usage
      return 2
  if !opts.runAll && opts.shardIds.isEmpty then
    errLine "ixvm-native-check: specify --shard <id>, --shards <a,b,c-d>, or --all"
    errLine usage
    return 2

  let tStart ← IO.monoMsNow
  match ← (loadInputs ixePath ixesPath opts.modelsPath).run with
  | .error e =>
    errLine s!"ixvm-native-check: {e}"
    return 2
  | .ok (store, shards, ownedByShard) =>
    let tInert0 ← IO.monoMsNow
    let inert := computeInertUsers store
    logLine s!"[load] inert_users={inert.size} ({(← IO.monoMsNow) - tInert0}ms)"

    if !opts.runAll then
      for sid in opts.shardIds do
        if sid ≥ shards.size then
          errLine s!"ixvm-native-check: shard id {sid} out of range (manifest has {shards.size} shards)"
          return 2
    let targetShards : Array Nat :=
      if opts.runAll then Array.range shards.size else opts.shardIds

    let cacheRef ← IO.mkRef ({} : WConstCache)
    let cfg : RunConfig := { slowMs := opts.slowMs, traceSteps := opts.traceSteps }

    let mut totalPassed : Nat := 0
    let mut totalFailed : Nat := 0
    let mut totalSkipped : Nat := 0
    let mut slowestShardId : Nat := 0
    let mut slowestShardMs : Nat := 0
    let mut slowestDeclName : String := "-"
    let mut slowestDeclMs : Nat := 0

    for sid in targetShards do
      let blocks := shards[sid]!
      let rawOwned := ownedByShard[sid]!
      if opts.drill then
        let (p, f, sk) ← runShardDrill store cacheRef inert sid blocks rawOwned opts.blockIdx cfg
        totalPassed := totalPassed + p
        totalFailed := totalFailed + f
        totalSkipped := totalSkipped + sk
      else
        let owned := claimableOwned store inert rawOwned
        if owned.isEmpty then
          totalSkipped := totalSkipped + 1
          logLine s!"SHARD {sid}: SKIP (blocks={blocks.size}, rawOwned={rawOwned.size}, 0 claimable)"
          continue
        let frontier := computeThinFrontier store owned
        logLine s!"SHARD {sid}: START (blocks={blocks.size}, owned={owned.size}, frontier={frontier.size})"
        let tS0 ← IO.monoMsNow
        match ← (verifyOwnedSet store cacheRef owned frontier cfg).run with
        | .ok stats =>
          let dt := (← IO.monoMsNow) - tS0
          totalPassed := totalPassed + 1
          if dt > slowestShardMs then
            slowestShardMs := dt
            slowestShardId := sid
          if stats.slowestMs > slowestDeclMs then
            slowestDeclMs := stats.slowestMs
            slowestDeclName := s!"shard {sid}: {stats.slowestName}"
          logLine s!"SHARD {sid}: OK ({dt}ms, collect={stats.collectMs}ms, plan={stats.planMs}ms, exec={stats.execMs}ms, planned={stats.plannedCount}, ownedDecls={stats.ownedDeclCount}, asmSteps={stats.assumedStepCount}, slow={stats.slowCount}, slowest={stats.slowestName}@{stats.slowestMs}ms)"
        | .error e =>
          let dt := (← IO.monoMsNow) - tS0
          totalFailed := totalFailed + 1
          logLine s!"SHARD {sid}: FAIL ({dt}ms): {e}"

    let wallMs := (← IO.monoMsNow) - tStart
    let unitLabel := if opts.drill then "blocks" else "shards"
    logLine s!"SUMMARY ({unitLabel}): passed={totalPassed} failed={totalFailed} skipped={totalSkipped} wall={wallMs}ms slowestShard={slowestShardId}@{slowestShardMs}ms slowestDecl={slowestDeclName}@{slowestDeclMs}ms"
    return if totalFailed == 0 then 0 else 1

end IxCCAiur.IxVM.NativeCheck

def main (argv : List String) : IO UInt32 := do
  match IxCCAiur.IxVM.NativeCheck.parseArgs argv {} with
  | .ok opts => IxCCAiur.IxVM.NativeCheck.runCli opts
  | .error e =>
    IO.eprintln s!"ixvm-native-check: {e}"
    IO.eprintln IxCCAiur.IxVM.NativeCheck.usage
    return 2
