/-
  `CertiFRI v7-128` (`F9 00`) & `v7-128-zk` (`F9 02`) Canonical Wire Envelope
  (`Ix.Cert.V7.Envelope`), replacing legacy `IXSTARK7`.

  Exact 141-byte fixed header:
  - `[0..2]`:   `[0xF9, 0x00]` (transparent `v7-128`) or `[0xF9, 0x02]` (ZK `v7-128-zk`)
  - `[2..4]`:   `[0x01, 0x00]` (`IxVersion = [0x01, 0x00]`)
  - `[4]`:      `extDegree` (`5` = `Fp^5`, `6` = `Fp^6`)
  - `[5]`:      `logBlowup` (`3` or `4`)
  - `[6..8]`:   `numQueries` (`UInt16` LE)
  - `[8]`:      `queryPowBits` (`UInt8`)
  - `[9]`:      `maxLogArity` (`UInt8`)
  - `[10]`:     `logFinalPolyLen` (`UInt8`)
  - `[11]`:     `flags` (bit 0 = `fixedOuterShape`; bits 1..7 must be 0)
  - `[12]`:     `saltBytes` (`0` for `F9 00`, `64` for `F9 02`)
  - `[13..77]`: `shrinkerVkDigest64` (`64 B` `BLAKE2b-512`)
  - `[77..141]`: `claimDigest64` (`64 B` `BLAKE2b-512`)

  Fail-closed: rejects legacy `IXSTARK7`, `F9 01`, `F9 11`, wrong `IxVersion`,
  unknown `extDegree`, nonzero reserved flag bits, `F9 02` without
  `fixedOuterShape = true` or `saltBytes = 64`, `F9 00` with nonzero `saltBytes`,
  and `numQueries` below the `CDHZ25` floor.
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

/-- Fixed byte length of the `F9 00` / `F9 02` envelope header (`141` bytes). -/
def v7HeaderLen : Nat := 141

/-- Flag bit 0 in byte `11`: `fixed_outer_shape = true`. -/
def flagFixedOuterShape : UInt8 := 0x01

/-- Canonical `CertiFRI v7-128` / `v7-128-zk` envelope header. -/
structure V7Header where
  zk : Bool
  extDegree : ExtDegree
  params : V7Params
  fixedOuterShape : Bool
  saltBytes : UInt8
  shrinkerVkDigest64 : Digest64
  claimDigest64 : Digest64
  deriving BEq, DecidableEq

inductive HeaderError where
  | truncated (needed available : Nat)
  | legacyIxStark7Rejected
  | invalidTag (b0 b1 : UInt8)
  | invalidVersion (major minor : UInt8)
  | invalidExtDegree (b : UInt8)
  | invalidFlags (b : UInt8)
  | invalidSaltBytes (zk : Bool) (got : UInt8)
  | missingFixedOuterShape
  | paramsBelowCdhz25Floor
  | digestDecodeFailed
  deriving BEq, DecidableEq, Repr

def pushU16LE (bs : ByteArray) (v : UInt16) : ByteArray :=
  (bs.push v.toUInt8).push (v >>> 8).toUInt8

def readU16LE (bs : ByteArray) (off : Nat) : UInt16 :=
  (byteOrZero bs off).toUInt16 ||| ((byteOrZero bs (off + 1)).toUInt16 <<< 8)

def isLegacyIxStark7 (bs : ByteArray) : Bool :=
  bs.size ≥ 8 &&
  byteOrZero bs 0 == 0x49 && byteOrZero bs 1 == 0x58 &&
  byteOrZero bs 2 == 0x53 && byteOrZero bs 3 == 0x54 &&
  byteOrZero bs 4 == 0x41 && byteOrZero bs 5 == 0x52 &&
  byteOrZero bs 6 == 0x4B && byteOrZero bs 7 == 0x37

/-- Encode a `V7Header` into exact 141 canonical wire bytes (`F9 00`/`02` + `IxVersion = [0x01, 0x00]`). -/
def V7Header.encode (h : V7Header) : Except HeaderError ByteArray := do
  if h.zk && !h.fixedOuterShape then
    throw .missingFixedOuterShape
  if h.zk && h.saltBytes != zkLeafSaltBytes.toUInt8 then
    throw (.invalidSaltBytes true h.saltBytes)
  if !h.zk && h.saltBytes != 0 then
    throw (.invalidSaltBytes false h.saltBytes)
  if !meetsCdhz25Floor h.params then
    throw .paramsBelowCdhz25Floor
  let tag := if h.zk then Ix.TagRegistry.ObjectTag.certifriV7_128Zk
             else Ix.TagRegistry.ObjectTag.certifriV7_128
  let flags : UInt8 := if h.fixedOuterShape then flagFixedOuterShape else 0
  let out := Ix.TagRegistry.encodeHeader tag IxVersion.current
    |>.push h.extDegree.byte
    |>.push h.params.logBlowup.toUInt8
  let out := pushU16LE out h.params.numQueries.toUInt16
    |>.push h.params.queryPowBits.toUInt8
    |>.push h.params.maxLogArity.toUInt8
    |>.push h.params.logFinalPolyLen.toUInt8
    |>.push flags
    |>.push h.saltBytes
  pure (out ++ h.shrinkerVkDigest64.toBytes ++ h.claimDigest64.toBytes)

/-- Decode and validate a 141-byte `F9 00` / `F9 02` header fail-closed. -/
def V7Header.decode (bs : ByteArray) : Except HeaderError V7Header := do
  if isLegacyIxStark7 bs then
    throw .legacyIxStark7Rejected
  if bs.size < v7HeaderLen then
    throw (.truncated v7HeaderLen bs.size)
  let b0 := byteOrZero bs 0
  let b1 := byteOrZero bs 1
  let zk ← match b0, b1 with
    | 0xF9, 0x00 => pure false
    | 0xF9, 0x02 => pure true
    | _, _ => throw (.invalidTag b0 b1)
  let maj := byteOrZero bs 2
  let min := byteOrZero bs 3
  if maj != IxVersion.current.major || min != IxVersion.current.minor then
    throw (.invalidVersion maj min)
  let extB := byteOrZero bs 4
  let extDeg ← match ExtDegree.ofByte? extB with
    | some e => pure e
    | none => throw (.invalidExtDegree extB)
  let logBlowup := (byteOrZero bs 5).toNat
  let numQueries := (readU16LE bs 6).toNat
  let queryPowBits := (byteOrZero bs 8).toNat
  let maxLogArity := (byteOrZero bs 9).toNat
  let logFinalPolyLen := (byteOrZero bs 10).toNat
  let flags := byteOrZero bs 11
  if (flags &&& (~~~flagFixedOuterShape)) != 0 then
    throw (.invalidFlags flags)
  let fixedOuterShape := (flags &&& flagFixedOuterShape) != 0
  let saltBytes := byteOrZero bs 12
  if zk && !fixedOuterShape then
    throw .missingFixedOuterShape
  if zk && saltBytes != zkLeafSaltBytes.toUInt8 then
    throw (.invalidSaltBytes true saltBytes)
  if !zk && saltBytes != 0 then
    throw (.invalidSaltBytes false saltBytes)
  let params : V7Params := {
    logBlowup := logBlowup
    numQueries := numQueries
    commitPowBits := 0
    queryPowBits := queryPowBits
    maxLogArity := maxLogArity
    logFinalPolyLen := logFinalPolyLen
    capHeight := 0
  }
  if !meetsCdhz25Floor params then
    throw .paramsBelowCdhz25Floor
  let vk ← match Digest64.ofBytesAt? bs 13 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  let cl ← match Digest64.ofBytesAt? bs 77 with
    | some d => pure d
    | none => throw .digestDecodeFailed
  pure {
    zk := zk
    extDegree := extDeg
    params := params
    fixedOuterShape := fixedOuterShape
    saltBytes := saltBytes
    shrinkerVkDigest64 := vk
    claimDigest64 := cl
  }

/-- Legacy `IXSTARK7` magic always fails closed. -/
theorem legacy_ixstark7_rejected :
    V7Header.decode (ByteArray.mk #[0x49, 0x58, 0x53, 0x54, 0x41, 0x52, 0x4B, 0x37]) =
      .error .legacyIxStark7Rejected := by
  rfl

/-- Unallocated / non-production `F9 01` (`v7-100`) and `F9 11` (`legacyAkitaCat1`) are rejected. -/
theorem non_v7_128_tags_rejected (bs : ByteArray)
    (hsize : bs.size ≥ v7HeaderLen)
    (h0 : byteOrZero bs 0 = 0xF9)
    (h1 : byteOrZero bs 1 = 0x01 ∨ byteOrZero bs 1 = 0x11) :
    (V7Header.decode bs).isOk = false := by
  unfold V7Header.decode
  have hnot : isLegacyIxStark7 bs = false := by
    simp [isLegacyIxStark7, h0]
  have hlen : ¬ bs.size < v7HeaderLen := Nat.not_lt.mpr hsize
  rcases h1 with h1 | h1 <;> simp [hnot, hlen, h0, h1, Except.isOk, Except.toBool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end Ix.Cert.V7
