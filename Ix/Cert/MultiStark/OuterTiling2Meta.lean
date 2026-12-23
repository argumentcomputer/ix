module

public import Ix.Version
meta import Ix.Version

/-! # Typed `lean-tiling2-v1` Outer Metadata & `IxON` `ArtifactPin` (`E9 12 00 06`)

Compile-time typed Lean constants for the committed `tools/ep1-tiling2/` release pins
(`outer-meta` and 6-entry `manifest`) plus a canonical `IxON` `ArtifactPin` container codec
with header `[0xE9, 0x12, 0x00, 0x06]` (`E9 12` + `IxVersion = [0x00, 0x06]`).

Zero `Lean.Data.Json` and zero external imports: release verification consumes these typed
Lean values and canonical `IxON` binary records directly, eliminating runtime untyped JSON
parsing and allowing compile-time `#guard` validation. -/

public section

namespace Ix.Cert.MultiStark.OuterTiling2Meta

/-! ## Minimal Pure Binary Codec Helpers (Matching `IxCK.Ixon.Codec` Wire Semantics) -/

private abbrev PutM := StateM ByteArray

private structure GetState where
  idx : Nat := 0
  bytes : ByteArray := .empty

private abbrev GetM := EStateM String GetState

private def runPut (p : PutM Unit) : ByteArray := (p.run ByteArray.empty).2

private def runGetExact (getm : GetM α) (bytes : ByteArray) : Except String α :=
  match getm.run { idx := 0, bytes } with
  | .ok a state =>
    if state.idx = bytes.size then .ok a
    else .error s!"trailing bytes: consumed {state.idx} of {bytes.size}"
  | .error e _ => .error e

private def putU8 (x : UInt8) : PutM Unit :=
  StateT.modifyGet (fun s => ((), s.push x))

private def getU8 : GetM UInt8 := do
  let st ← get
  if st.idx < st.bytes.size then
    let b := st.bytes[st.idx]!
    set { st with idx := st.idx + 1 }
    return b
  else
    throw "EOF"

private def putU64LE (x : UInt64) : PutM Unit := do
  for i in [0:8] do
    putU8 ((x >>> (i.toUInt64 * 8)).toUInt8)

private def getU64LE : GetM UInt64 := do
  let mut x : UInt64 := 0
  for i in [0:8] do
    let b ← getU8
    x := x ||| (b.toUInt64 <<< (i.toUInt64 * 8))
  return x

private def putBytes (x : ByteArray) : PutM Unit :=
  StateT.modifyGet (fun s => ((), s.append x))

private def getBytes (len : Nat) : GetM ByteArray := do
  let st ← get
  if st.idx + len <= st.bytes.size then
    let chunk := st.bytes.extract st.idx (st.idx + len)
    set { st with idx := st.idx + len }
    return chunk
  else
    throw s!"EOF: need {len} bytes at index {st.idx}, but size is {st.bytes.size}"

/-- Canonical 4-byte `IxON` header for `ArtifactPin` (`0xE9 0x12` + `IxVersion.current`). -/
def artifactPinHeader : ByteArray :=
  ⟨#[0xE9, 0x12, Ix.IxVersion.current.major, Ix.IxVersion.current.minor]⟩

/-- Maximum recursion hops supported by `lean-tiling2-v1` chains. -/
def maxAiurHops : Nat := 8

/-- Check whether `b` begins with the canonical `[0xE9, 0x12, 0x00, 0x06]` `ArtifactPin` header. -/
def isArtifactPinHeader (b : ByteArray) : Bool :=
  b.size ≥ 4 &&
  b[0]! == 0xE9 && b[1]! == 0x12 &&
  b[2]! == Ix.IxVersion.current.major && b[3]! == Ix.IxVersion.current.minor

/-- Allowed `lean-tiling2-v1` verifier entrypoints. -/
inductive Tiling2Entrypoint where
  | compressWrapVerifyRoot
  | fixedHopVerifyRoot
  | multiStarkVerifyProof
  | fixedHopVerifyPinned
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical entrypoint name string. -/
def Tiling2Entrypoint.toName : Tiling2Entrypoint → String
  | .compressWrapVerifyRoot => "CompressWrap::verify_root"
  | .fixedHopVerifyRoot => "FixedHop::verify_root"
  | .multiStarkVerifyProof => "MultiStark::verify_multi_stark_proof"
  | .fixedHopVerifyPinned => "FixedHop::verify_pinned"

/-- Parse entrypoint name strictly. -/
def Tiling2Entrypoint.ofName? : String → Option Tiling2Entrypoint
  | "CompressWrap::verify_root" => some .compressWrapVerifyRoot
  | "FixedHop::verify_root" => some .fixedHopVerifyRoot
  | "MultiStark::verify_multi_stark_proof" => some .multiStarkVerifyProof
  | "FixedHop::verify_pinned" => some .fixedHopVerifyPinned
  | _ => none

/-- Wire tag for `Tiling2Entrypoint`. -/
def Tiling2Entrypoint.toTag : Tiling2Entrypoint → UInt8
  | .compressWrapVerifyRoot => 0
  | .fixedHopVerifyRoot => 1
  | .multiStarkVerifyProof => 2
  | .fixedHopVerifyPinned => 3

/-- Decode `Tiling2Entrypoint` from wire tag. -/
def Tiling2Entrypoint.ofTag? : UInt8 → Option Tiling2Entrypoint
  | 0 => some .compressWrapVerifyRoot
  | 1 => some .fixedHopVerifyRoot
  | 2 => some .multiStarkVerifyProof
  | 3 => some .fixedHopVerifyPinned
  | _ => none

/-- Whether `e` is a statement-root entrypoint (required for `≥ 2` hops). -/
def Tiling2Entrypoint.isStatementRoot : Tiling2Entrypoint → Bool
  | .compressWrapVerifyRoot | .fixedHopVerifyRoot => true
  | .multiStarkVerifyProof | .fixedHopVerifyPinned => false

theorem Tiling2Entrypoint.ofTag?_toTag (e : Tiling2Entrypoint) :
    Tiling2Entrypoint.ofTag? e.toTag = some e := by
  cases e <;> rfl

theorem Tiling2Entrypoint.ofName?_toName (e : Tiling2Entrypoint) :
    Tiling2Entrypoint.ofName? e.toName = some e := by
  cases e <;> rfl

/-- Narrow shard width and deterministic claim request template rows for a `lean-tiling2-v1` hop. -/
structure ClaimSpec where
  shardWidth : Nat
  requestTemplate : Array (Array Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Validate `ClaimSpec`: non-empty template, positive shard width, uniform row width. -/
def ClaimSpec.validate (label : String) (s : ClaimSpec) : Except String Unit := do
  if s.shardWidth == 0 then
    throw s!"{label}: shard_width must be > 0"
  if s.requestTemplate.isEmpty then
    throw s!"{label}: request_template must be non-empty"
  for i in [0:s.requestTemplate.size] do
    let row := s.requestTemplate[i]!
    if row.size != s.shardWidth then
      throw s!"{label}: request_template[{i}] has {row.size} elements, expected shard_width {s.shardWidth}"

/-- One pinned predecessor hop in a `2..=8`-hop `lean-tiling2-v1` chain. -/
structure HopPin where
  vkDigest : ByteArray
  entryCallChannel : Nat
  entryFnIndex : Nat
  tiling2Spec? : Option ClaimSpec := none
  deriving BEq, Inhabited

/-- Typed `lean-tiling2-v1` outer metadata (replacing untyped `outer-meta.json`). -/
structure Tiling2OuterMeta where
  entrypoint : Tiling2Entrypoint
  spec : ClaimSpec
  hopPins : Array HopPin := #[]
  deriving BEq, Inhabited

/-- Validate all structural invariants of `Tiling2OuterMeta`. -/
def Tiling2OuterMeta.validate (m : Tiling2OuterMeta) : Except String Unit := do
  m.spec.validate "lean-tiling2-v1 metadata"
  let hops := m.hopPins.size + 1
  if hops > maxAiurHops then
    throw s!"lean-tiling2-v1 metadata specifies {hops} hops (maximum supported is {maxAiurHops})"
  if hops ≥ 2 && !m.entrypoint.isStatementRoot then
    throw s!"{hops}-hop lean-tiling2-v1 metadata requires a statement-root entrypoint \
      (`CompressWrap::verify_root` or `FixedHop::verify_root`), got `{m.entrypoint.toName}`"
  for i in [0:m.hopPins.size] do
    let hp := m.hopPins[i]!
    if hp.vkDigest.size != 32 then
      throw s!"hop_pins[{i}].vk_digest must be exactly 32 bytes, got {hp.vkDigest.size}"
    if let some sub := hp.tiling2Spec? then
      sub.validate s!"hop_pins[{i}].tiling2_claim_shape"

/-- One entry of the bundled 4-hop `lean-tiling2-v1` outer-VK manifest. -/
structure ManifestEntry where
  key : String
  vkFile : String
  vkDigest : ByteArray
  deriving BEq, Inhabited

/-- Typed bundled `lean-tiling2-v1` outer-VK manifest (replacing `tools/ep1-tiling2/manifest.json`). -/
structure Tiling2Manifest where
  version : Nat
  hops : Nat
  metaFile : String
  metaDigest : ByteArray
  entries : Array ManifestEntry
  deriving BEq, Inhabited

/-- Check whether `name` is a safe single path component (no slashes, `.`, or `..`). -/
def isSafeFileName (name : String) : Bool :=
  !name.isEmpty && !name.contains '/' && !name.contains '\\' &&
    name != "." && name != ".." && (name.splitOn "..").length == 1

/-- Validate `Tiling2Manifest` invariants. -/
def Tiling2Manifest.validate (m : Tiling2Manifest) : Except String Unit := do
  if m.version != 1 then
    throw s!"unsupported tiling2 manifest version {m.version} (expected 1)"
  if m.hops == 0 || m.hops > maxAiurHops then
    throw s!"invalid tiling2 manifest hop count {m.hops} (expected 1..={maxAiurHops})"
  if !isSafeFileName m.metaFile then
    throw s!"invalid tiling2 manifest metaFile '{m.metaFile}'"
  if m.metaDigest.size != 32 then
    throw s!"tiling2 manifest metaDigest must be 32 bytes, got {m.metaDigest.size}"
  for e in m.entries do
    if !isSafeFileName e.vkFile then
      throw s!"invalid tiling2 manifest vkFile '{e.vkFile}' for '{e.key}'"
    if e.vkDigest.size != 32 then
      throw s!"tiling2 manifest vkDigest for '{e.key}' must be 32 bytes, got {e.vkDigest.size}"

/-- Look up `(vkFile, vkDigest, metaFile, metaDigest)` for `(hops, isZk, profile)`. -/
def Tiling2Manifest.lookup (m : Tiling2Manifest) (hops : Nat) (isZk : Bool) (profile : String) :
    Except String (String × ByteArray × String × ByteArray) := do
  m.validate
  unless m.hops == hops do
    throw s!"committed tiling2 manifest pins {m.hops}-hop lean-tiling2-v1, not {hops}-hop"
  let modeName := if isZk then "stark-zk" else "stark"
  let key := s!"{modeName}-{profile}"
  let some entry := m.entries.find? (·.key == key)
    | throw s!"committed tiling2 manifest pins no entry for '{key}'"
  return (entry.vkFile, entry.vkDigest, m.metaFile, m.metaDigest)

/-- Typed payload carried in an `IxON` `ArtifactPin` (`0xE9 0x12 0x00 0x06`) container. -/
inductive ArtifactPin where
  | outerTiling2Meta (meta_ : Tiling2OuterMeta)
  | digestPin (label : String) (digest : ByteArray) (entryIndex? : Option Nat := none)
  | tiling2Manifest (manifest : Tiling2Manifest)
  deriving BEq

/-! ## Hex Utilities (Pure, Total, Zero JSON) -/

private def hexChar (n : Nat) : Char :=
  Nat.digitChar n

/-- Lowercase hex string for a `ByteArray`. -/
def bytesToHex (b : ByteArray) : String := Id.run do
  let mut out : Array Char := Array.mkEmpty (b.size * 2)
  for i in [0:b.size] do
    let v := b[i]!.toNat
    out := out.push (hexChar (v / 16))
    out := out.push (hexChar (v % 16))
  return String.ofList out.toList

private def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Strict lowercase 64-hex decoder returning exact 32-byte `ByteArray`. -/
def decodeLowerHex32? (s : String) : Option ByteArray := Id.run do
  if s.length != 64 then return none
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    let some hi := hexNibble? cs[2 * i]! | return none
    let some lo := hexNibble? cs[2 * i + 1]! | return none
    out := out.push (UInt8.ofNat (hi * 16 + lo))
  return some out

/-! ## Canonical `IxON` `[0xE9, 0x12, 0x00, 0x06]` Binary Codec -/

private def putU32LE (x : UInt32) : PutM Unit := do
  putU8 x.toUInt8
  putU8 (x >>> 8).toUInt8
  putU8 (x >>> 16).toUInt8
  putU8 (x >>> 24).toUInt8

private def getU32LE : GetM UInt32 := do
  let b0 ← getU8
  let b1 ← getU8
  let b2 ← getU8
  let b3 ← getU8
  return b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

private def maxPinStringBytes : Nat := 1024
private def maxPinTemplateRows : Nat := 1024
private def maxPinTemplateWidth : Nat := 1024
private def maxPinEntries : Nat := 256

private def putNatU64 (label : String) (n : Nat) : Except String (PutM Unit) :=
  if n < UInt64.size then .ok (putU64LE (UInt64.ofNat n))
  else .error s!"ArtifactPin: {label} value {n} exceeds UInt64"

private def getNatU64 : GetM Nat :=
  return (← getU64LE).toNat

private def putStr (s : String) : PutM Unit := do
  let b := s.toUTF8
  putU32LE (UInt32.ofNat b.size)
  putBytes b

private def getStr (label : String) : GetM String := do
  let len := (← getU32LE).toNat
  if len > maxPinStringBytes then
    throw s!"ArtifactPin: field '{label}' length {len} exceeds {maxPinStringBytes}"
  let b ← getBytes len
  match String.fromUTF8? b with
  | some s => return s
  | none => throw s!"ArtifactPin: field '{label}' is not valid UTF-8"

private def putClaimSpec (s : ClaimSpec) : PutM Unit := do
  putU32LE (UInt32.ofNat s.shardWidth)
  putU32LE (UInt32.ofNat s.requestTemplate.size)
  for row in s.requestTemplate do
    putU32LE (UInt32.ofNat row.size)
    for w in row do
      putU64LE (UInt64.ofNat w)

private def getClaimSpec (label : String) : GetM ClaimSpec := do
  let shardWidth := (← getU32LE).toNat
  if shardWidth == 0 || shardWidth > maxPinTemplateWidth then
    throw s!"ArtifactPin: {label} invalid shardWidth {shardWidth}"
  let numRows := (← getU32LE).toNat
  if numRows == 0 || numRows > maxPinTemplateRows then
    throw s!"ArtifactPin: {label} invalid template row count {numRows}"
  let mut rows : Array (Array Nat) := Array.mkEmpty numRows
  for i in [0:numRows] do
    let rowLen := (← getU32LE).toNat
    if rowLen != shardWidth then
      throw s!"ArtifactPin: {label} row {i} has width {rowLen}, expected {shardWidth}"
    let mut row : Array Nat := Array.mkEmpty rowLen
    for _ in [0:rowLen] do
      row := row.push (← getNatU64)
    rows := rows.push row
  return { shardWidth, requestTemplate := rows }

private def putHopPin (hp : HopPin) : PutM Unit := do
  putBytes hp.vkDigest
  putU64LE (UInt64.ofNat hp.entryCallChannel)
  putU64LE (UInt64.ofNat hp.entryFnIndex)
  match hp.tiling2Spec? with
  | none => putU8 0
  | some spec =>
    putU8 1
    putClaimSpec spec

private def getHopPin (idx : Nat) : GetM HopPin := do
  let vkDigest ← getBytes 32
  let entryCallChannel ← getNatU64
  let entryFnIndex ← getNatU64
  let tiling2Spec? ← match ← getU8 with
    | 0 => pure none
    | 1 => some <$> getClaimSpec s!"hop_pins[{idx}].tiling2_claim_shape"
    | other => throw s!"ArtifactPin: hop_pins[{idx}] spec tag must be 0 or 1, got {other}"
  return { vkDigest, entryCallChannel, entryFnIndex, tiling2Spec? }

private def putOuterMetaBody (m : Tiling2OuterMeta) : PutM Unit := do
  putU8 m.entrypoint.toTag
  putClaimSpec m.spec
  putU32LE (UInt32.ofNat m.hopPins.size)
  for hp in m.hopPins do
    putHopPin hp

private def getOuterMetaBody : GetM Tiling2OuterMeta := do
  let eTag ← getU8
  let some entrypoint := Tiling2Entrypoint.ofTag? eTag
    | throw s!"ArtifactPin: unknown Tiling2Entrypoint tag {eTag}"
  let spec ← getClaimSpec "lean-tiling2-v1 metadata"
  let numHops := (← getU32LE).toNat
  if numHops + 1 > maxAiurHops then
    throw s!"ArtifactPin: {numHops + 1} hops exceeds maximum {maxAiurHops}"
  let mut hopPins : Array HopPin := Array.mkEmpty numHops
  for i in [0:numHops] do
    hopPins := hopPins.push (← getHopPin i)
  let m : Tiling2OuterMeta := { entrypoint, spec, hopPins }
  match m.validate with
  | .ok () => return m
  | .error e => throw e

private def putManifestBody (m : Tiling2Manifest) : PutM Unit := do
  putU32LE (UInt32.ofNat m.version)
  putU32LE (UInt32.ofNat m.hops)
  putStr m.metaFile
  putBytes m.metaDigest
  putU32LE (UInt32.ofNat m.entries.size)
  for e in m.entries do
    putStr e.key
    putStr e.vkFile
    putBytes e.vkDigest

private def getManifestBody : GetM Tiling2Manifest := do
  let version := (← getU32LE).toNat
  let hops := (← getU32LE).toNat
  let metaFile ← getStr "metaFile"
  let metaDigest ← getBytes 32
  let count := (← getU32LE).toNat
  if count > maxPinEntries then
    throw s!"ArtifactPin: manifest entry count {count} exceeds {maxPinEntries}"
  let mut entries : Array ManifestEntry := Array.mkEmpty count
  for _ in [0:count] do
    let key ← getStr "entry.key"
    let vkFile ← getStr "entry.vkFile"
    let vkDigest ← getBytes 32
    entries := entries.push { key, vkFile, vkDigest }
  let m : Tiling2Manifest := { version, hops, metaFile, metaDigest, entries }
  match m.validate with
  | .ok () => return m
  | .error e => throw e

private def checkWordFitsU64 (label : String) (s : ClaimSpec) : Except String Unit := do
  if s.shardWidth > maxPinTemplateWidth then
    throw s!"ArtifactPin: {label} shardWidth {s.shardWidth} exceeds {maxPinTemplateWidth}"
  if s.requestTemplate.size > maxPinTemplateRows then
    throw s!"ArtifactPin: {label} row count {s.requestTemplate.size} exceeds {maxPinTemplateRows}"
  for row in s.requestTemplate do
    for w in row do
      if w ≥ UInt64.size then
        throw s!"ArtifactPin: {label} word {w} exceeds UInt64"

private def checkOuterMetaEncodable (m : Tiling2OuterMeta) : Except String Unit := do
  m.validate
  checkWordFitsU64 "spec" m.spec
  for i in [0:m.hopPins.size] do
    let hp := m.hopPins[i]!
    if hp.entryCallChannel ≥ UInt64.size || hp.entryFnIndex ≥ UInt64.size then
      throw s!"ArtifactPin: hop_pins[{i}] channel/entry exceeds UInt64"
    if let some sub := hp.tiling2Spec? then
      checkWordFitsU64 s!"hop_pins[{i}].tiling2_claim_shape" sub

/-- Encode an `ArtifactPin` into canonical `IxON` `[0xE9, 0x12, 0x00, 0x06]` bytes. -/
def encodeArtifactPin (pin : ArtifactPin) : Except String ByteArray := do
  match pin with
  | .outerTiling2Meta m =>
    checkOuterMetaEncodable m
    return runPut do
      putBytes artifactPinHeader
      putU8 0
      putOuterMetaBody m
  | .digestPin label digest entryIndex? =>
    if label.toUTF8.size > maxPinStringBytes then
      throw s!"ArtifactPin: digestPin label exceeds {maxPinStringBytes} bytes"
    if digest.size != 32 then
      throw s!"ArtifactPin: digestPin digest must be 32 bytes, got {digest.size}"
    if let some idx := entryIndex? then
      if idx ≥ UInt64.size then
        throw s!"ArtifactPin: digestPin entryIndex {idx} exceeds UInt64"
    return runPut do
      putBytes artifactPinHeader
      putU8 1
      putStr label
      putBytes digest
      match entryIndex? with
      | none => putU8 0
      | some idx =>
        putU8 1
        putU64LE (UInt64.ofNat idx)
  | .tiling2Manifest m =>
    m.validate
    if m.entries.size > maxPinEntries then
      throw s!"ArtifactPin: manifest entry count {m.entries.size} exceeds {maxPinEntries}"
    return runPut do
      putBytes artifactPinHeader
      putU8 2
      putManifestBody m

/-- Decode an `ArtifactPin` from canonical `IxON` `[0xE9, 0x12, 0x00, 0x06]` bytes,
rejecting wrong headers, unknown tags, malformed fields, invariant violations, and trailing bytes. -/
def decodeArtifactPin (bytes : ByteArray) : Except String ArtifactPin :=
  runGetExact (do
    let hdr ← getBytes 4
    unless hdr == artifactPinHeader do
      throw "ArtifactPin: invalid IxON header (expected E9 12 00 06)"
    match ← getU8 with
    | 0 => return .outerTiling2Meta (← getOuterMetaBody)
    | 1 =>
      let label ← getStr "digestPin.label"
      let digest ← getBytes 32
      let entryIndex? ← match ← getU8 with
        | 0 => pure none
        | 1 => some <$> getNatU64
        | other => throw s!"ArtifactPin: digestPin entryIndex tag must be 0 or 1, got {other}"
      return .digestPin label digest entryIndex?
    | 2 => return .tiling2Manifest (← getManifestBody)
    | other => throw s!"ArtifactPin: unknown payload tag {other}"
  ) bytes

/-- Encode a `Tiling2OuterMeta` directly as an `E9 12 00 06` `ArtifactPin`. -/
def encodeTiling2Meta (m : Tiling2OuterMeta) : Except String ByteArray :=
  encodeArtifactPin (.outerTiling2Meta m)

/-- Decode a `Tiling2OuterMeta` strictly from an `E9 12 00 06` `ArtifactPin`. -/
def decodeTiling2Meta (bytes : ByteArray) : Except String Tiling2OuterMeta := do
  match ← decodeArtifactPin bytes with
  | .outerTiling2Meta m => .ok m
  | _ => .error "ArtifactPin: expected outerTiling2Meta payload (tag 0)"

/-! ## Committed Release Constants (Bit-for-Bit Mirror of `tools/ep1-tiling2/`) -/

private def hop1VkBytes : ByteArray := ⟨#[
  0x83, 0x67, 0x27, 0xcf, 0xe1, 0xae, 0xd5, 0x49,
  0xaa, 0x92, 0x7e, 0x93, 0x4c, 0xc5, 0x30, 0x56,
  0xd4, 0x1e, 0x7a, 0x44, 0x8a, 0x37, 0xbe, 0x92,
  0xca, 0x88, 0x33, 0xa5, 0xfa, 0xef, 0xd8, 0xf1
]⟩

private def hop2VkBytes : ByteArray := ⟨#[
  0x14, 0x76, 0x27, 0x45, 0x68, 0xa7, 0xc6, 0x18,
  0x24, 0xea, 0x1d, 0x93, 0x6d, 0xfc, 0x99, 0x07,
  0x83, 0xee, 0x44, 0x32, 0x83, 0xe0, 0xbe, 0x9f,
  0x88, 0xe5, 0x3f, 0x8f, 0xd3, 0x33, 0xc2, 0xbe
]⟩

private def hop3VkBytes : ByteArray := ⟨#[
  0xa0, 0x8c, 0xb2, 0xa4, 0xcb, 0xc9, 0x7d, 0x56,
  0x4d, 0x09, 0x4d, 0x0e, 0x2d, 0x4f, 0xb1, 0x3b,
  0x9d, 0x18, 0xcc, 0xbb, 0x1b, 0xb5, 0xfd, 0x72,
  0x0a, 0xd6, 0x5e, 0x25, 0x8f, 0xfc, 0xac, 0x76
]⟩

private def committedMetaBlake3Bytes : ByteArray := ⟨#[
  0xed, 0x9c, 0x82, 0x01, 0xdd, 0x59, 0x1b, 0x59,
  0x95, 0xd2, 0xae, 0xbf, 0xc5, 0xd6, 0x6e, 0x9f,
  0x92, 0xc2, 0x22, 0xa4, 0x1e, 0x06, 0xde, 0x3b,
  0xe2, 0x55, 0xac, 0xe6, 0x69, 0xe8, 0x2a, 0x6c
]⟩

private def intermediateTiling2Spec : ClaimSpec := {
  shardWidth := 12
  requestTemplate := #[
    #[17179869185, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[34359738369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
}

/-- Committed 4-hop `lean-tiling2-v1` outer metadata (`tools/ep1-tiling2/outer-meta.json`). -/
def committedOuterMeta : Tiling2OuterMeta := {
  entrypoint := .fixedHopVerifyRoot
  spec := {
    shardWidth := 20
    requestTemplate := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  }
  hopPins := #[
    { vkDigest := hop1VkBytes, entryCallChannel := 1, entryFnIndex := 0, tiling2Spec? := none },
    { vkDigest := hop2VkBytes, entryCallChannel := 17179869185, entryFnIndex := 0,
      tiling2Spec? := some intermediateTiling2Spec },
    { vkDigest := hop3VkBytes, entryCallChannel := 17179869185, entryFnIndex := 0,
      tiling2Spec? := some intermediateTiling2Spec }
  ]
}

/-- Committed 4-hop `lean-tiling2-v1` outer-VK manifest (`tools/ep1-tiling2/manifest.json`). -/
def committedManifest : Tiling2Manifest := {
  version := 1
  hops := 4
  metaFile := "outer-meta.json"
  metaDigest := committedMetaBlake3Bytes
  entries := #[
    { key := "stark-balanced-lb5", vkFile := "outer-stark-balanced-lb5.vk",
      vkDigest := ⟨#[
        0xf7, 0x5a, 0x0f, 0x22, 0x18, 0x38, 0x8c, 0xe4,
        0x2f, 0xa7, 0x30, 0x1a, 0xf8, 0x25, 0x3f, 0x39,
        0xa6, 0x5e, 0x8e, 0x40, 0x7a, 0xac, 0xf4, 0x20,
        0x72, 0xf2, 0x62, 0xb4, 0xf0, 0xea, 0x6f, 0x4a
      ]⟩ },
    { key := "stark-compact-lb5", vkFile := "outer-stark-compact-lb5.vk",
      vkDigest := ⟨#[
        0x4b, 0x44, 0xbe, 0x68, 0x70, 0x83, 0x34, 0xde,
        0x80, 0x2f, 0xac, 0xfb, 0x0a, 0x3e, 0x89, 0x49,
        0xd7, 0xea, 0x6f, 0xc3, 0xf5, 0x76, 0x7e, 0xb0,
        0xcb, 0xaf, 0xe4, 0x8e, 0x54, 0x3a, 0x54, 0x05
      ]⟩ },
    { key := "stark-fast-lb5", vkFile := "outer-stark-fast-lb5.vk",
      vkDigest := ⟨#[
        0x9d, 0x89, 0x6e, 0x43, 0xb5, 0xb1, 0xef, 0xe7,
        0x7a, 0x3b, 0x85, 0xb2, 0xec, 0xe9, 0xf7, 0x91,
        0xc2, 0xdd, 0x8c, 0xba, 0x6e, 0xdd, 0xe2, 0xb4,
        0xd6, 0x32, 0x2a, 0xd9, 0x95, 0x7a, 0x04, 0xdb
      ]⟩ },
    { key := "stark-zk-balanced-lb5", vkFile := "outer-stark-zk-balanced-lb5.vk",
      vkDigest := ⟨#[
        0xf6, 0xb0, 0xc9, 0xe7, 0xdd, 0x4b, 0xe1, 0x7a,
        0x7a, 0x62, 0xf6, 0xa5, 0x14, 0x89, 0xb5, 0x25,
        0x71, 0x89, 0xd2, 0x07, 0x98, 0x66, 0xa5, 0x55,
        0x6a, 0x23, 0x4b, 0x57, 0x37, 0x61, 0x66, 0x20
      ]⟩ },
    { key := "stark-zk-compact-lb5", vkFile := "outer-stark-zk-compact-lb5.vk",
      vkDigest := ⟨#[
        0x59, 0x25, 0x55, 0x3b, 0x1f, 0xff, 0x03, 0xe5,
        0xaa, 0x55, 0x36, 0x45, 0xe3, 0x78, 0xe3, 0xcd,
        0x56, 0xe5, 0xd8, 0xc0, 0xce, 0x50, 0x40, 0x81,
        0x0e, 0x48, 0x9b, 0xc4, 0x06, 0x85, 0x1e, 0xf1
      ]⟩ },
    { key := "stark-zk-fast-lb5", vkFile := "outer-stark-zk-fast-lb5.vk",
      vkDigest := ⟨#[
        0xba, 0xe3, 0x2d, 0x63, 0x3a, 0xb7, 0x95, 0x27,
        0xb7, 0xbf, 0xb0, 0x42, 0xf9, 0xfe, 0xd8, 0x12,
        0xc7, 0x2a, 0x15, 0x30, 0x52, 0xa5, 0xb7, 0x7d,
        0xbb, 0xb5, 0x08, 0xc5, 0xc9, 0xb1, 0x79, 0xa3
      ]⟩ }
  ]
}

/-! ## Compile-Time Consistency & Round-Trip Guards -/

#guard bytesToHex hop1VkBytes == "836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1"
#guard bytesToHex hop2VkBytes == "1476274568a7c61824ea1d936dfc990783ee443283e0be9f88e53f8fd333c2be"
#guard bytesToHex hop3VkBytes == "a08cb2a4cbc97d564d094d0e2d4fb13b9d18ccbb1bb5fd720ad65e258ffcac76"
#guard bytesToHex committedMetaBlake3Bytes == "ed9c8201dd591b5995d2aebfc5d66e9f92c222a41e06de3be255ace669e82a6c"
#guard committedOuterMeta.validate.isOk
#guard committedManifest.validate.isOk
#guard match encodeTiling2Meta committedOuterMeta >>= decodeTiling2Meta with
  | .ok m => m == committedOuterMeta
  | .error _ => false
#guard match encodeArtifactPin (.tiling2Manifest committedManifest) >>= decodeArtifactPin with
  | .ok (.tiling2Manifest m) => m == committedManifest
  | _ => false
#guard (encodeTiling2Meta committedOuterMeta |>.toOption.map isArtifactPinHeader) == some true
#guard (encodeTiling2Meta committedOuterMeta >>= fun b => decodeTiling2Meta (b.push 0x00)).isOk == false
#guard artifactPinHeader == ⟨#[0xE9, 0x12, 0x00, 0x06]⟩
#guard (decodeArtifactPin (⟨#[0xE9, 0x11, 0x00, 0x06]⟩)).isOk == false

end Ix.Cert.MultiStark.OuterTiling2Meta
end
