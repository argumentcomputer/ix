/-
  Legacy Standalone `v1` `CertiWHIR` PCS Wire Envelope (`F9 04 00 06` Transparent &
  `F9 05 00 06` ZOOK MSB ZK, standalone `m=20` PCS `< 512,000 B` / `< 500 KiB`)
  (`Ix.Cert.V7.WhirEnvelope`).

  NOTE: Production bound Option D2 (`WHIR-in-WHIR`, `envelopeVersion = 2`, Hop-4 `m=23`)
  envelopes live in `Ix.Cert.Whir.EnvelopeV2` and enforce:
  - `F9 04 00 06` Transparent: `< 512,000 B` (`< 500 KiB`),
  - `F9 05 00 06` ZOOK MSB ZK: `< 560,000 B` (`< 550 KiB`, Option D2 `m=23`, `~526–530 KiB`).
  Standalone `v1` (`envelopeVersion = 1`) PCS-only envelopes defined here are rejected
  fail-closed by release `ix verify` and retained solely for diagnostic PCS tests.

  Exact 141-byte fixed outer header followed by `numCols * 40` canonical LE `Ext5`
  target bytes and the inner `Cryptix.CertiWHIR` (`whir-prover`) multi-column proof:
  - `[0..2]`:    `[0xF9, 0x04]` (`certiWhirV7_128`, transparent) or
                 `[0xF9, 0x05]` (`certiWhirV7_128Zk`, ZOOK MSB ZK)
  - `[2..4]`:    `[0x00, 0x06]` (`IxVersion = [0x00, 0x06]`)
  - `[4]`:       `extDegree` (`5` = `Fp^5`)
  - `[5]`:       `preset` (`1` = `v7-J`, `2` = `CDHZ25`)
  - `[6..8]`:    `logN` (`UInt16` LE, locked to `20` in production presets)
  - `[8]`:       `queryPowBits` (`UInt8`, locked to `28` in production presets)
  - `[9]`:       `numCols` (`UInt8`, locked to `20` in production presets)
  - `[10]`:      `flags` (bit 0 = `fixedOuterShape`: must be `1` for ZK, `0` or `1` for transparent;
                 bits 1..7 must be `0`)
  - `[11]`:      `envelopeVersion` (`1`)
  - `[12]`:      `saltBytes` (`0` for `F9 04`, `64` for `F9 05`)
  - `[13..77]`:  `innerVkDigest64` (`64 B` `B2M16` digest of the pinned Pure `v7` inner VK)
  - `[77..141]`: `claimDigest64` (`64 B` `BLAKE2b-512` claim digest under `v7VerifyingKey`)

  Cryptographic binding:
  The WHIR evaluation point `evalPoint` (`logN` `GoldilocksExt5` coordinates) is
  deterministically derived via RFC 7693 `BLAKE2b-512` from
  `(modeByte, presetCode, logN, numCols, innerVkDigest64, claimDigest64)` and absorbed
  into `Cryptix.CertiWHIR.initWhirChallengerMultiWith` alongside `targets`, so ANY 1-bit
  tamper to header metadata, `innerVkDigest64`, `claimDigest64`, `targets`, or the WHIR
  proof body fails closed inside `Cryptix.CertiWHIR.verify{Transparent,Zk}Multi`.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Ix.Cert.V7.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Cert.V7

open Ix.Crypto.Blake2b512

/-- Fixed byte length of the bound `F9 04` / `F9 05` `CertiWHIR` envelope header (`141` B). -/
def whirHeaderLen : Nat := 141

/-- Strict `< 512,000 B` (`< 500 KiB`) cap for legacy standalone `v1` (`m=20`) PCS envelopes
(production bound Option D2 `v2` envelopes in `Ix.Cert.Whir.EnvelopeV2` enforce
`< 512,000 B` / `< 500 KiB` Transparent `F9 04` and `< 560,000 B` / `< 550 KiB` `m=23` ZK `F9 05`). -/
def whirMaxEnvelopeBytes : Nat := 500 * 1024

/-- Current bound `CertiWHIR` envelope schema version. -/
def whirEnvelopeVersion : UInt8 := 1

/-- Locked 128-bit PQ `CertiWHIR` preset identifier encoded in header byte `5`. -/
inductive WhirEnvelopePreset where
  | v7J
  | cdhz25
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WhirEnvelopePreset

def code : WhirEnvelopePreset → UInt8
  | .v7J => 1
  | .cdhz25 => 2

def ofCode? : UInt8 → Option WhirEnvelopePreset
  | 1 => some .v7J
  | 2 => some .cdhz25
  | _ => none

def name : WhirEnvelopePreset → String
  | .v7J => "v7-J"
  | .cdhz25 => "CDHZ25"

theorem ofCode_roundtrip (p : WhirEnvelopePreset) : ofCode? p.code = some p := by
  cases p <;> rfl

end WhirEnvelopePreset

/-- Canonical bound `CertiWHIR` (`F9 04` / `F9 05`) 141-byte outer envelope header. -/
structure WhirEnvelopeHeader where
  zk : Bool
  preset : WhirEnvelopePreset
  logN : Nat := 20
  queryPowBits : Nat := 28
  numCols : Nat := 20
  fixedOuterShape : Bool := true
  saltBytes : UInt8 := 64
  innerVkDigest64 : Digest64
  claimDigest64 : Digest64
  deriving BEq, DecidableEq

inductive WhirHeaderError where
  | truncated (needed available : Nat)
  | oversized (size cap : Nat)
  | invalidTag (b0 b1 : UInt8)
  | invalidVersion (major minor : UInt8)
  | invalidExtDegree (b : UInt8)
  | invalidPreset (b : UInt8)
  | invalidGeometry (logN numCols qpow : Nat)
  | invalidFlags (b : UInt8)
  | invalidEnvelopeVersion (b : UInt8)
  | missingFixedOuterShape
  | invalidSaltBytes (zk : Bool) (got : UInt8)
  | digestDecodeFailed
  | invalidTargetLimb (col limb : Nat) (val : UInt64)
  deriving BEq, DecidableEq, Repr

def pushWhirU16LE (bs : ByteArray) (v : UInt16) : ByteArray :=
  (bs.push v.toUInt8).push (v >>> 8).toUInt8

def pushWhirU32LE (bs : ByteArray) (v : UInt32) : ByteArray :=
  (((bs.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def readWhirU16LE (bs : ByteArray) (off : Nat) : UInt16 :=
  (byteOrZero bs off).toUInt16 ||| ((byteOrZero bs (off + 1)).toUInt16 <<< 8)

/-- True iff `bs` starts with `[0xF9, 0x04, 0x00, 0x06]` or `[0xF9, 0x05, 0x00, 0x06]`. -/
def isWhirEnvelopePrefix (bs : ByteArray) : Bool :=
  bs.size ≥ 4 &&
    byteOrZero bs 0 == 0xF9 &&
    (byteOrZero bs 1 == 0x04 || byteOrZero bs 1 == 0x05) &&
    byteOrZero bs 2 == IxVersion.current.major &&
    byteOrZero bs 3 == IxVersion.current.minor

/-- True iff `bs` starts with the hiding `CertiWHIR` ZK prefix `[0xF9, 0x05, 0x00, 0x06]`. -/
def isWhirZkEnvelopePrefix (bs : ByteArray) : Bool :=
  bs.size ≥ 4 &&
    byteOrZero bs 0 == 0xF9 &&
    byteOrZero bs 1 == 0x05 &&
    byteOrZero bs 2 == IxVersion.current.major &&
    byteOrZero bs 3 == IxVersion.current.minor

/-- Encode a `WhirEnvelopeHeader` into exact 141 canonical wire bytes.
When `enforceProdGeometry = true` (default), enforces locked production geometry
`(logN = 20, numCols = 20, queryPowBits = 28)`. -/
def WhirEnvelopeHeader.encode (h : WhirEnvelopeHeader)
    (enforceProdGeometry : Bool := true) : Except WhirHeaderError ByteArray := do
  if h.zk && !h.fixedOuterShape then
    throw .missingFixedOuterShape
  if h.zk && h.saltBytes != zkLeafSaltBytes.toUInt8 then
    throw (.invalidSaltBytes true h.saltBytes)
  if !h.zk && h.saltBytes != 0 then
    throw (.invalidSaltBytes false h.saltBytes)
  if enforceProdGeometry then
    unless h.logN == 20 && h.numCols == 20 && h.queryPowBits == 28 do
      throw (.invalidGeometry h.logN h.numCols h.queryPowBits)
  else
    unless h.logN > 0 && h.logN ≤ 30 && h.numCols > 0 && h.numCols ≤ 255 && h.queryPowBits < 64 do
      throw (.invalidGeometry h.logN h.numCols h.queryPowBits)
  let tag := if h.zk then Ix.TagRegistry.ObjectTag.certiWhirV7_128Zk
             else Ix.TagRegistry.ObjectTag.certiWhirV7_128
  let flags : UInt8 := if h.fixedOuterShape then 0x01 else 0x00
  let out := Ix.TagRegistry.encodeHeader tag IxVersion.current
    |>.push ExtDegree.fp5.byte
    |>.push h.preset.code
  let out := pushWhirU16LE out h.logN.toUInt16
    |>.push h.queryPowBits.toUInt8
    |>.push h.numCols.toUInt8
    |>.push flags
    |>.push whirEnvelopeVersion
    |>.push h.saltBytes
  pure (out ++ h.innerVkDigest64.toBytes ++ h.claimDigest64.toBytes)

/-- Decode and validate a 141-byte `F9 04 00 06` / `F9 05 00 06` `CertiWHIR` envelope header
fail-closed. Enforces `bs.size ≤ whirMaxEnvelopeBytes` (`< 500 KiB`) when `enforceCap = true`
and locked production geometry `(logN = 20, numCols = 20, queryPowBits = 28)` when
`enforceProdGeometry = true`. -/
def WhirEnvelopeHeader.decode (bs : ByteArray)
    (enforceProdGeometry : Bool := true) (enforceCap : Bool := true) :
    Except WhirHeaderError WhirEnvelopeHeader := do
  if bs.size < whirHeaderLen then
    throw (.truncated whirHeaderLen bs.size)
  if enforceCap && bs.size > whirMaxEnvelopeBytes then
    throw (.oversized bs.size whirMaxEnvelopeBytes)
  let b0 := byteOrZero bs 0
  let b1 := byteOrZero bs 1
  let zk ← match b0, b1 with
    | 0xF9, 0x04 => pure false
    | 0xF9, 0x05 => pure true
    | _, _ => throw (.invalidTag b0 b1)
  let maj := byteOrZero bs 2
  let min := byteOrZero bs 3
  if maj != IxVersion.current.major || min != IxVersion.current.minor then
    throw (.invalidVersion maj min)
  let extB := byteOrZero bs 4
  unless extB == ExtDegree.fp5.byte do
    throw (.invalidExtDegree extB)
  let presetB := byteOrZero bs 5
  let preset ← match WhirEnvelopePreset.ofCode? presetB with
    | some p => pure p
    | none => throw (.invalidPreset presetB)
  let logN := (readWhirU16LE bs 6).toNat
  let queryPowBits := (byteOrZero bs 8).toNat
  let numCols := (byteOrZero bs 9).toNat
  if enforceProdGeometry then
    unless logN == 20 && numCols == 20 && queryPowBits == 28 do
      throw (.invalidGeometry logN numCols queryPowBits)
  else
    unless logN > 0 && logN ≤ 30 && numCols > 0 && numCols ≤ 255 && queryPowBits < 64 do
      throw (.invalidGeometry logN numCols queryPowBits)
  let flags := byteOrZero bs 10
  if (flags &&& (~~~0x01)) != 0 then
    throw (.invalidFlags flags)
  let fixedOuterShape := (flags &&& 0x01) != 0
  let envVer := byteOrZero bs 11
  unless envVer == whirEnvelopeVersion do
    throw (.invalidEnvelopeVersion envVer)
  let saltBytes := byteOrZero bs 12
  if zk && !fixedOuterShape then
    throw .missingFixedOuterShape
  if zk && saltBytes != zkLeafSaltBytes.toUInt8 then
    throw (.invalidSaltBytes true saltBytes)
  if !zk && saltBytes != 0 then
    throw (.invalidSaltBytes false saltBytes)
  let vk ← match Digest64.ofBytesAt? bs 13 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  let cl ← match Digest64.ofBytesAt? bs 77 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  pure {
    zk, preset, logN, queryPowBits, numCols, fixedOuterShape, saltBytes,
    innerVkDigest64 := vk, claimDigest64 := cl
  }

/-- Deterministically derive the bound WHIR evaluation point (`hdr.logN` coordinates, each
5 canonical Goldilocks `UInt64` limbs `< p`) from
`("ix/v7/whir-evalpt" || [modeByte, presetCode, logN, numCols] || innerVkDigest64 || claimDigest64 || u32LE(i))`
via unpersonalized RFC 7693 `BLAKE2b-512`. Bit-for-bit identical to Rust
`crates/ffi/src/shrinker.rs::derive_whir_eval_point`. -/
def deriveWhirEvalPointWords (hdr : WhirEnvelopeHeader) : Array (Array UInt64) := Id.run do
  let modeByte : UInt8 := if hdr.zk then 0x05 else 0x04
  let tagPrefix : ByteArray :=
    ((("ix/v7/whir-evalpt".toUTF8.push modeByte).push hdr.preset.code).push hdr.logN.toUInt8).push hdr.numCols.toUInt8
  let prefixBytes : ByteArray :=
    tagPrefix ++ hdr.innerVkDigest64.toBytes ++ hdr.claimDigest64.toBytes
  let p : UInt64 := UInt64.ofNat goldilocksOrder
  let mut pts : Array (Array UInt64) := Array.mkEmpty hdr.logN
  for i in [0:hdr.logN] do
    let d := Ix.Crypto.Blake2b512.hash (pushWhirU32LE prefixBytes i.toUInt32)
    pts := pts.push #[d.w0 % p, d.w1 % p, d.w2 % p, d.w3 % p, d.w4 % p]
  return pts

/-- Decode `numCols` canonical little-endian `Ext5` target elements (`numCols * 40` bytes)
starting at `off` in `bs`, rejecting truncated payloads or any limb `≥ p`. -/
def decodeWhirTargetsWords (bs : ByteArray) (off numCols : Nat) :
    Except WhirHeaderError (Array (Array UInt64)) := do
  let needed := off + numCols * 40
  if bs.size < needed then
    throw (.truncated needed bs.size)
  let p : UInt64 := UInt64.ofNat goldilocksOrder
  let mut out : Array (Array UInt64) := Array.mkEmpty numCols
  for c in [0:numCols] do
    let base := off + c * 40
    let mut limbs : Array UInt64 := Array.mkEmpty 5
    for j in [0:5] do
      let w := word64 bs (base + j * 8)
      if w ≥ p then
        throw (.invalidTargetLimb c j w)
      limbs := limbs.push w
    out := out.push limbs
  return out

/-- Encode `numCols` `Ext5` targets (each 5 `UInt64` limbs) as canonical LE bytes (`numCols * 40` B). -/
def encodeWhirTargetsWords (targets : Array (Array UInt64)) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (targets.size * 40)
  for limbs in targets do
    for j in [0:5] do
      out := pushWord64 out (limbs.getD j 0)
  return out

/-- Kernel-checked: any envelope larger than `whirMaxEnvelopeBytes` (`< 500 KiB`) fails closed
under `WhirEnvelopeHeader.decode` (`enforceCap = true`). -/
theorem whirEnvelope_oversized_rejected (bs : ByteArray)
    (hsize : bs.size > whirMaxEnvelopeBytes) :
    (WhirEnvelopeHeader.decode bs true true).isOk = false := by
  unfold WhirEnvelopeHeader.decode
  have hnotlt : ¬ bs.size < whirHeaderLen := by
    have : whirHeaderLen ≤ whirMaxEnvelopeBytes := by decide
    omega
  simp [hnotlt, hsize, Except.isOk, Except.toBool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Kernel-checked: any input shorter than `whirHeaderLen` (`141` B) fails closed. -/
theorem whirEnvelope_truncated_rejected (bs : ByteArray)
    (hsize : bs.size < whirHeaderLen) :
    (WhirEnvelopeHeader.decode bs).isOk = false := by
  unfold WhirEnvelopeHeader.decode
  simp [hsize, Except.isOk, Except.toBool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Kernel-checked: non-`F9 04`/`F9 05` wire tags (`F9 00`, `F9 02`, `F8 00`, etc.) are
rejected fail-closed by `WhirEnvelopeHeader.decode`. -/
theorem whirEnvelope_non_whir_tags_rejected (bs : ByteArray)
    (hmin : bs.size ≥ whirHeaderLen) (hmax : bs.size ≤ whirMaxEnvelopeBytes)
    (h0 : byteOrZero bs 0 = 0xF9)
    (h1 : byteOrZero bs 1 = 0x00 ∨ byteOrZero bs 1 = 0x02) :
    (WhirEnvelopeHeader.decode bs).isOk = false := by
  unfold WhirEnvelopeHeader.decode
  have hnotlt : ¬ bs.size < whirHeaderLen := Nat.not_lt.mpr hmin
  have hnotgt : ¬ bs.size > whirMaxEnvelopeBytes := Nat.not_lt.mpr hmax
  rcases h1 with h1 | h1 <;>
    simp [hnotlt, hnotgt, h0, h1, Except.isOk, Except.toBool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end Ix.Cert.V7
