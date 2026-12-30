/-
  Ix 1.0 Canonical 64-Byte-Aligned Tensor Blob (`Ix.TensorBlobV1`).

  Wire format (header `[0xE9, 0x14, major, minor]`, `IxVersion = [0x00, 0x06]`):
  ```text
  header          : [0xE9, 0x14, major, minor]   (4 bytes, ObjectTag.tensorBlob)
  dtype           : u8                           (see DType below)
  flags           : u8                           (bit0=finiteOnly, bit1=canonicalQNaNOnly MUST be 1,
                                                  bit2=hasBlockScaleRef, bits3..7 MUST be 0)
  rank            : u8                           (0..8)
  dims            : rank × u64_le                (checked overflow-free product; rank 0 => 1 element)
  maxAbsBits      : u64_le                       (canonical unsigned magnitude ceiling)
  payloadLen      : u64_le                       (exact packed byte length for dtype × numElems)
  blockScaleRef?  : [u8; 64]                     (present iff flags bit2 == 1; B2M16 digest)
  zeroPad         : padLen × 0x00                (aligns payload start to 64-byte boundary; verified == 0x00)
  payload         : payloadLen × u8              (packed little-endian elements; no trailing bytes)
  ```

  Fail-closed invariants:
  - Rejects `canonicalQNaNOnly == 0`, reserved `flags` bits `3..7 != 0`, `rank > 8`,
    `dims` / `payloadLen` overflow or mismatch, non-zero alignment pad bytes,
    non-zero upper nibble on odd-length `NVFP4_E2M1`, and trailing bytes.
  - Always rejects `sNaN` and non-canonical `qNaN`. Only canonical `+qNaN` is accepted
    (when `finiteOnly = false`):
      * `F32`:        `0x7FC0_0000`
      * `F64`:        `0x7FF8_0000_0000_0000`
      * `BF16`:       `0x7FC0`
      * `F16`:        `0x7E00`
      * `FP8_E4M3FN`: `0x7F` (rejects `0xFF`)
      * `FP8_E5M2`:   `0x7E` (quiet bit 1 set, sign 0, payload 0; rejects `0x7D`, `0x7F`, `0xFD`, `0xFE`, `0xFF`)
  - Under `finiteOnly = true`: additionally rejects `±Inf`, canonical `+qNaN`,
    `MX_E8M0 == 0xFF`, and any element with `|w| > maxAbs`.
  - Strictly `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `native_decide`,
    `bv_decide`, or Mathlib dependencies.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Ix.Address.B2M16

set_option autoImplicit false

@[expose] public section

namespace Ix.TensorBlobV1

open Ix.Crypto.Blake2b512

/-- Maximum supported tensor rank (`0..=8`). -/
def maxRank : Nat := 8

/-- Required payload alignment in bytes. -/
def payloadAlign : Nat := 64

/-- `flags` bit 0: forbid `±Inf`, canonical `+qNaN`, `MX_E8M0 == 0xFF`, and `|w| > maxAbs`. -/
def flagFiniteOnly : UInt8 := 0x01

/-- `flags` bit 1: MUST be `1` on every valid `TensorBlobV1`. -/
def flagCanonicalQNaNOnly : UInt8 := 0x02

/-- `flags` bit 2: carries a 64-byte `B2M16` `blockScaleRef` before alignment padding. -/
def flagHasBlockScaleRef : UInt8 := 0x04

/-- Reserved `flags` bits (`bits 3..7`): MUST be `0`. -/
def flagReservedMask : UInt8 := 0xF8

/-- Canonical `+qNaN` bit patterns for float dtypes. -/
def f32CanonicalQNaN  : UInt32 := 0x7FC0_0000
def f64CanonicalQNaN  : UInt64 := 0x7FF8_0000_0000_0000
def bf16CanonicalQNaN : UInt16 := 0x7FC0
def f16CanonicalQNaN  : UInt16 := 0x7E00
def e4m3CanonicalQNaN : UInt8  := 0x7F
def e5m2CanonicalQNaN : UInt8  := 0x7E

/-- Supported element encodings matching `crates/ixon/src/tensor_blob.rs`. -/
inductive DType where
  | f32        -- 0x01
  | f64        -- 0x02
  | bf16       -- 0x03
  | f16        -- 0x04
  | fp8E4m3fn  -- 0x05
  | fp8E5m2    -- 0x06
  | mxE8m0     -- 0x07
  | nvfp4E2m1  -- 0x08 (2 elements/byte: low nibble = even idx, high nibble = odd idx)
  | i8         -- 0x10
  | i32        -- 0x11
  | i64        -- 0x12
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace DType

/-- Exact 1-byte wire code. -/
def code : DType → UInt8
  | .f32       => 0x01
  | .f64       => 0x02
  | .bf16      => 0x03
  | .f16       => 0x04
  | .fp8E4m3fn => 0x05
  | .fp8E5m2   => 0x06
  | .mxE8m0    => 0x07
  | .nvfp4E2m1 => 0x08
  | .i8        => 0x10
  | .i32       => 0x11
  | .i64       => 0x12

/-- Decode wire code fail-closed. -/
def ofCode? : UInt8 → Option DType
  | 0x01 => some .f32
  | 0x02 => some .f64
  | 0x03 => some .bf16
  | 0x04 => some .f16
  | 0x05 => some .fp8E4m3fn
  | 0x06 => some .fp8E5m2
  | 0x07 => some .mxE8m0
  | 0x08 => some .nvfp4E2m1
  | 0x10 => some .i8
  | 0x11 => some .i32
  | 0x12 => some .i64
  | _    => none

/-- All 11 supported `DType` variants. -/
def all : List DType := [
  .f32, .f64, .bf16, .f16, .fp8E4m3fn, .fp8E5m2,
  .mxE8m0, .nvfp4E2m1, .i8, .i32, .i64
]

/-- Element width in bytes for byte-aligned dtypes (`none` for 4-bit `nvfp4E2m1`). -/
def elemBytes? : DType → Option Nat
  | .f32       => some 4
  | .f64       => some 8
  | .bf16      => some 2
  | .f16       => some 2
  | .fp8E4m3fn => some 1
  | .fp8E5m2   => some 1
  | .mxE8m0    => some 1
  | .nvfp4E2m1 => none
  | .i8        => some 1
  | .i32       => some 4
  | .i64       => some 8

theorem ofCode?_code (d : DType) : DType.ofCode? d.code = some d := by
  cases d <;> rfl

end DType

/-- Structured fail-closed error for `TensorBlobV1`. -/
inductive TensorBlobError where
  | headerError (err : TagRegistry.HeaderError)
  | wrongTag (actual : TagRegistry.ObjectTag)
  | truncated (needed available : Nat)
  | unknownDType (code : UInt8)
  | missingCanonicalQNaNFlag
  | reservedFlagsSet (flags : UInt8)
  | rankOutOfRange (rank : Nat)
  | dimCountMismatch (declared actual : Nat)
  | dimsProductOverflow
  | payloadLenOverflow
  | payloadLenMismatch (expected actual : Nat)
  | nonZeroPadding (offset : Nat) (byte : UInt8)
  | trailingBytes (consumed total : Nat)
  | invalidMaxAbsBits (dtype : DType) (bits : UInt64)
  | oddNvfp4HighNibbleNonZero (lastByte : UInt8)
  | signalingNaN (elemIdx : Nat) (bits : UInt64)
  | nonCanonicalQNaN (elemIdx : Nat) (bits : UInt64)
  | nonFiniteValue (elemIdx : Nat) (bits : UInt64)
  | exceedsMaxAbs (elemIdx : Nat) (elemMag maxAbsMag : UInt64)
  deriving BEq, DecidableEq, Repr

/-- Typed `TensorBlobV1` (`[0xE9, 0x14, major, minor]`). -/
structure TensorBlob where
  version : IxVersion := IxVersion.current
  dtype : DType
  finiteOnly : Bool
  rank : UInt8
  dims : Array UInt64
  maxAbsBits : UInt64
  blockScaleRef : Option Digest64 := none
  payload : ByteArray
  deriving BEq, DecidableEq

/-- `flags` byte derived from `finiteOnly`, mandatory `canonicalQNaNOnly = 1`,
and `blockScaleRef.isSome`. -/
def encodeFlags (finiteOnly hasBlockScaleRef : Bool) : UInt8 :=
  (if finiteOnly then flagFiniteOnly else 0) |||
  flagCanonicalQNaNOnly |||
  (if hasBlockScaleRef then flagHasBlockScaleRef else 0)

/-- Number of header + metadata bytes before alignment padding. -/
def prePadSize (rank : Nat) (hasBlockScaleRef : Bool) : Nat :=
  4 + 1 + 1 + 1 + rank * 8 + 8 + 8 + (if hasBlockScaleRef then 64 else 0)

/-- Zero-byte padding length needed to align the payload start to 64 bytes. -/
def paddingSize (prePad : Nat) : Nat :=
  (payloadAlign - (prePad % payloadAlign)) % payloadAlign

/-- Exact payload offset (always divisible by 64). -/
def payloadOffsetOf (rank : Nat) (hasBlockScaleRef : Bool) : Nat :=
  let pre := prePadSize rank hasBlockScaleRef
  pre + paddingSize pre

theorem payloadOffsetOf_aligned (rank : Nat) (hasRef : Bool) :
    payloadOffsetOf rank hasRef % 64 = 0 := by
  unfold payloadOffsetOf paddingSize payloadAlign
  dsimp only
  omega

/-- Overflow-free `UInt64` element count product of `dims` (`#[]` => `1`). -/
def checkedElementCount (dims : Array UInt64) : Except TensorBlobError Nat := do
  let limit : Nat := UInt64.size - 1
  let mut acc : Nat := 1
  for d in dims do
    let dn := d.toNat
    if dn != 0 && acc > limit / dn then
      throw .dimsProductOverflow
    acc := acc * dn
  return acc

/-- Overflow-free expected packed byte length for `(dtype, numElems)`. -/
def checkedPayloadLen (dtype : DType) (numElems : Nat) : Except TensorBlobError Nat := do
  let limit : Nat := UInt64.size - 1
  let len := match dtype.elemBytes? with
    | some w =>
      if numElems > limit / w then
        none
      else
        some (numElems * w)
    | none =>
      -- `nvfp4E2m1`: ceil(numElems / 2) computed without `numElems + 1` overflow.
      some (numElems / 2 + numElems % 2)
  match len with
  | some n => return n
  | none => throw .payloadLenOverflow

/-- Read a 16-bit little-endian integer at `off`. -/
@[inline] def readU16LE (b : ByteArray) (off : Nat) : UInt16 :=
  (byteOrZero b off).toUInt16 ||| ((byteOrZero b (off + 1)).toUInt16 <<< 8)

/-- Read a 32-bit little-endian integer at `off`. -/
@[inline] def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  (byteOrZero b off).toUInt32
    ||| ((byteOrZero b (off + 1)).toUInt32 <<< 8)
    ||| ((byteOrZero b (off + 2)).toUInt32 <<< 16)
    ||| ((byteOrZero b (off + 3)).toUInt32 <<< 24)

/-- Validate `maxAbsBits` encoding for `dtype`.
For sign-magnitude floating/scale dtypes, sign bit and unused high bits must be 0,
and when `finiteOnly = true`, NaN/Inf bounds are rejected. -/
def validateMaxAbsBits (dtype : DType) (finiteOnly : Bool) (bits : UInt64) :
    Except TensorBlobError Unit := do
  match dtype with
  | .f32 =>
    if (bits &&& 0xFFFF_FFFF_8000_0000) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && (bits &&& 0x7F80_0000) == 0x7F80_0000 then
      throw (.invalidMaxAbsBits dtype bits)
  | .f64 =>
    if (bits &&& 0x8000_0000_0000_0000) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && (bits &&& 0x7FF0_0000_0000_0000) == 0x7FF0_0000_0000_0000 then
      throw (.invalidMaxAbsBits dtype bits)
  | .bf16 =>
    if (bits &&& 0xFFFF_FFFF_FFFF_8000) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && (bits &&& 0x7F80) == 0x7F80 then
      throw (.invalidMaxAbsBits dtype bits)
  | .f16 =>
    if (bits &&& 0xFFFF_FFFF_FFFF_8000) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && (bits &&& 0x7C00) == 0x7C00 then
      throw (.invalidMaxAbsBits dtype bits)
  | .fp8E4m3fn =>
    if (bits &&& 0xFFFF_FFFF_FFFF_FF80) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && bits == 0x7F then
      throw (.invalidMaxAbsBits dtype bits)
  | .fp8E5m2 =>
    if (bits &&& 0xFFFF_FFFF_FFFF_FF80) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && (bits &&& 0x7C) == 0x7C then
      throw (.invalidMaxAbsBits dtype bits)
  | .mxE8m0 =>
    if (bits &&& 0xFFFF_FFFF_FFFF_FF00) != 0 then
      throw (.invalidMaxAbsBits dtype bits)
    if finiteOnly && bits == 0xFF then
      throw (.invalidMaxAbsBits dtype bits)
  | .nvfp4E2m1 =>
    if bits > 0x07 then
      throw (.invalidMaxAbsBits dtype bits)
  | .i8 | .i32 | .i64 =>
    pure ()

/-- Compute `|w|` overflow-safely as `UInt64` from an `n`-bit two's complement word. -/
def signedAbsU64 (bits signMask widthMask : UInt64) : UInt64 :=
  let v := bits &&& widthMask
  if (v &&& signMask) != 0 then
    (0 - v) &&& widthMask
  else
    v

/-- Fail-closed validation of one IEEE/OCP payload element. -/
def checkF32 (idx : Nat) (finiteOnly : Bool) (maxAbs : UInt64) (w : UInt32) :
    Except TensorBlobError Unit := do
  let exp := w &&& 0x7F80_0000
  let frac := w &&& 0x007F_FFFF
  if exp == 0x7F80_0000 then
    if frac != 0 then
      if (w &&& 0x0040_0000) == 0 then
        throw (.signalingNaN idx w.toUInt64)
      else if w != f32CanonicalQNaN then
        throw (.nonCanonicalQNaN idx w.toUInt64)
      else if finiteOnly then
        throw (.nonFiniteValue idx w.toUInt64)
    else if finiteOnly then
      throw (.nonFiniteValue idx w.toUInt64)
  else if finiteOnly then
    let mag := (w &&& 0x7FFF_FFFF).toUInt64
    if mag > maxAbs then
      throw (.exceedsMaxAbs idx mag maxAbs)

def checkF64 (idx : Nat) (finiteOnly : Bool) (maxAbs : UInt64) (w : UInt64) :
    Except TensorBlobError Unit := do
  let exp := w &&& 0x7FF0_0000_0000_0000
  let frac := w &&& 0x000F_FFFF_FFFF_FFFF
  if exp == 0x7FF0_0000_0000_0000 then
    if frac != 0 then
      if (w &&& 0x0008_0000_0000_0000) == 0 then
        throw (.signalingNaN idx w)
      else if w != f64CanonicalQNaN then
        throw (.nonCanonicalQNaN idx w)
      else if finiteOnly then
        throw (.nonFiniteValue idx w)
    else if finiteOnly then
      throw (.nonFiniteValue idx w)
  else if finiteOnly then
    let mag := w &&& 0x7FFF_FFFF_FFFF_FFFF
    if mag > maxAbs then
      throw (.exceedsMaxAbs idx mag maxAbs)

def checkBF16 (idx : Nat) (finiteOnly : Bool) (maxAbs : UInt64) (w : UInt16) :
    Except TensorBlobError Unit := do
  let exp := w &&& 0x7F80
  let frac := w &&& 0x007F
  if exp == 0x7F80 then
    if frac != 0 then
      if (w &&& 0x0040) == 0 then
        throw (.signalingNaN idx w.toUInt64)
      else if w != bf16CanonicalQNaN then
        throw (.nonCanonicalQNaN idx w.toUInt64)
      else if finiteOnly then
        throw (.nonFiniteValue idx w.toUInt64)
    else if finiteOnly then
      throw (.nonFiniteValue idx w.toUInt64)
  else if finiteOnly then
    let mag := (w &&& 0x7FFF).toUInt64
    if mag > maxAbs then
      throw (.exceedsMaxAbs idx mag maxAbs)

def checkF16 (idx : Nat) (finiteOnly : Bool) (maxAbs : UInt64) (w : UInt16) :
    Except TensorBlobError Unit := do
  let exp := w &&& 0x7C00
  let frac := w &&& 0x03FF
  if exp == 0x7C00 then
    if frac != 0 then
      if (w &&& 0x0200) == 0 then
        throw (.signalingNaN idx w.toUInt64)
      else if w != f16CanonicalQNaN then
        throw (.nonCanonicalQNaN idx w.toUInt64)
      else if finiteOnly then
        throw (.nonFiniteValue idx w.toUInt64)
    else if finiteOnly then
      throw (.nonFiniteValue idx w.toUInt64)
  else if finiteOnly then
    let mag := (w &&& 0x7FFF).toUInt64
    if mag > maxAbs then
      throw (.exceedsMaxAbs idx mag maxAbs)

def checkFP8E4M3FN (idx : Nat) (finiteOnly : Bool) (maxAbs : UInt64) (w : UInt8) :
    Except TensorBlobError Unit := do
  if (w &&& 0x7F) == 0x7F then
    if w != e4m3CanonicalQNaN then
      throw (.nonCanonicalQNaN idx w.toUInt64)
    else if finiteOnly then
      throw (.nonFiniteValue idx w.toUInt64)
  else if finiteOnly then
    let mag := (w &&& 0x7F).toUInt64
    if mag > maxAbs then
      throw (.exceedsMaxAbs idx mag maxAbs)

/-- `FP8_E5M2`: 1 sign bit, 5 exp bits, 2 mantissa bits.
`0x7C`/`0xFC` = `±Inf`; `0x7D`/`0xFD` = `sNaN`; `0x7E` = canonical `+qNaN`;
`0x7F`/`0xFE`/`0xFF` = non-canonical `qNaN` (rejected). -/
def checkFP8E5M2 (idx : Nat) (finiteOnly : Bool) (maxAbs : UInt64) (w : UInt8) :
    Except TensorBlobError Unit := do
  let exp := w &&& 0x7C
  let frac := w &&& 0x03
  if exp == 0x7C then
    if frac != 0 then
      if (w &&& 0x02) == 0 then
        throw (.signalingNaN idx w.toUInt64)
      else if w != e5m2CanonicalQNaN then
        throw (.nonCanonicalQNaN idx w.toUInt64)
      else if finiteOnly then
        throw (.nonFiniteValue idx w.toUInt64)
    else if finiteOnly then
      throw (.nonFiniteValue idx w.toUInt64)
  else if finiteOnly then
    let mag := (w &&& 0x7F).toUInt64
    if mag > maxAbs then
      throw (.exceedsMaxAbs idx mag maxAbs)

/-- Validate every element in `payload` starting at offset `baseOff` with `numElems` elements. -/
def validatePayloadSlice (dtype : DType) (finiteOnly : Bool) (maxAbsBits : UInt64)
    (numElems : Nat) (payload : ByteArray) (baseOff : Nat) : Except TensorBlobError Unit := do
  let expectedLen ← checkedPayloadLen dtype numElems
  if baseOff + expectedLen > payload.size then
    throw (.payloadLenMismatch expectedLen (payload.size - min baseOff payload.size))
  validateMaxAbsBits dtype finiteOnly maxAbsBits
  match dtype with
  | .f32 =>
    for i in [0:numElems] do
      checkF32 i finiteOnly maxAbsBits (readU32LE payload (baseOff + i * 4))
  | .f64 =>
    for i in [0:numElems] do
      checkF64 i finiteOnly maxAbsBits (word64 payload (baseOff + i * 8))
  | .bf16 =>
    for i in [0:numElems] do
      checkBF16 i finiteOnly maxAbsBits (readU16LE payload (baseOff + i * 2))
  | .f16 =>
    for i in [0:numElems] do
      checkF16 i finiteOnly maxAbsBits (readU16LE payload (baseOff + i * 2))
  | .fp8E4m3fn =>
    for i in [0:numElems] do
      checkFP8E4M3FN i finiteOnly maxAbsBits (byteOrZero payload (baseOff + i))
  | .fp8E5m2 =>
    for i in [0:numElems] do
      checkFP8E5M2 i finiteOnly maxAbsBits (byteOrZero payload (baseOff + i))
  | .mxE8m0 =>
    for i in [0:numElems] do
      let b := byteOrZero payload (baseOff + i)
      if finiteOnly then
        if b == 0xFF then
          throw (.nonFiniteValue i b.toUInt64)
        if b.toUInt64 > maxAbsBits then
          throw (.exceedsMaxAbs i b.toUInt64 maxAbsBits)
  | .nvfp4E2m1 =>
    if numElems % 2 == 1 then
      let last := byteOrZero payload (baseOff + expectedLen - 1)
      if (last &&& 0xF0) != 0 then
        throw (.oddNvfp4HighNibbleNonZero last)
    if finiteOnly then
      for i in [0:numElems] do
        let b := byteOrZero payload (baseOff + i / 2)
        let nib := if i % 2 == 0 then b &&& 0x0F else (b >>> 4) &&& 0x0F
        let mag := (nib &&& 0x07).toUInt64
        if mag > maxAbsBits then
          throw (.exceedsMaxAbs i mag maxAbsBits)
  | .i8 =>
    if finiteOnly then
      for i in [0:numElems] do
        let b := byteOrZero payload (baseOff + i)
        let mag := signedAbsU64 b.toUInt64 0x80 0xFF
        if mag > maxAbsBits then
          throw (.exceedsMaxAbs i mag maxAbsBits)
  | .i32 =>
    if finiteOnly then
      for i in [0:numElems] do
        let w := readU32LE payload (baseOff + i * 4)
        let mag := signedAbsU64 w.toUInt64 0x8000_0000 0xFFFF_FFFF
        if mag > maxAbsBits then
          throw (.exceedsMaxAbs i mag maxAbsBits)
  | .i64 =>
    if finiteOnly then
      for i in [0:numElems] do
        let w := word64 payload (baseOff + i * 8)
        let mag := signedAbsU64 w 0x8000_0000_0000_0000 0xFFFF_FFFF_FFFF_FFFF
        if mag > maxAbsBits then
          throw (.exceedsMaxAbs i mag maxAbsBits)

/-- Validate a `TensorBlob` struct completely before encoding. -/
def validate (blob : TensorBlob) : Except TensorBlobError Unit := do
  match IxVersion.validateProduction blob.version with
  | .error ve => throw (.headerError (.versionError ve))
  | .ok _ => pure ()
  let r := blob.rank.toNat
  if r > maxRank then
    throw (.rankOutOfRange r)
  if blob.dims.size != r then
    throw (.dimCountMismatch r blob.dims.size)
  let numElems ← checkedElementCount blob.dims
  let expectedLen ← checkedPayloadLen blob.dtype numElems
  if blob.payload.size != expectedLen then
    throw (.payloadLenMismatch expectedLen blob.payload.size)
  validatePayloadSlice blob.dtype blob.finiteOnly blob.maxAbsBits numElems blob.payload 0

/-- Encode a validated `TensorBlob` to canonical 64-byte-aligned `E9 14` wire bytes. -/
def encode (blob : TensorBlob) : Except TensorBlobError ByteArray := do
  validate blob
  let hasRef := blob.blockScaleRef.isSome
  let pre := prePadSize blob.dims.size hasRef
  let pad := paddingSize pre
  let mut out := ByteArray.emptyWithCapacity (pre + pad + blob.payload.size)
  out := out ++ TagRegistry.encodeHeader .tensorBlob blob.version
  out := out.push blob.dtype.code
  out := out.push (encodeFlags blob.finiteOnly hasRef)
  out := out.push blob.rank
  for d in blob.dims do
    out := pushWord64 out d
  out := pushWord64 out blob.maxAbsBits
  out := pushWord64 out blob.payload.size.toUInt64
  if let some ref := blob.blockScaleRef then
    out := out ++ ref.toBytes
  for _ in [0:pad] do
    out := out.push 0x00
  out := out ++ blob.payload
  return out

/-- Decode and fail-closed validate an `E9 14` `TensorBlobV1` buffer. -/
def decode (bytes : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except TensorBlobError TensorBlob := do
  if bytes.size < 7 then
    throw (.truncated 7 bytes.size)
  let ver ← match TagRegistry.peekHeader bytes (allowTestOnly := false) (maxMinor? := maxMinor?) with
    | .error e => throw (.headerError e)
    | .ok h =>
      if h.tag != .tensorBlob then
        throw (.wrongTag h.tag)
      pure (h.version?.getD IxVersion.current)
  let dtypeCode := bytes[4]!
  let some dtype := DType.ofCode? dtypeCode
    | throw (.unknownDType dtypeCode)
  let flags := bytes[5]!
  if (flags &&& flagReservedMask) != 0 then
    throw (.reservedFlagsSet flags)
  if (flags &&& flagCanonicalQNaNOnly) == 0 then
    throw .missingCanonicalQNaNFlag
  let finiteOnly := (flags &&& flagFiniteOnly) != 0
  let hasRef := (flags &&& flagHasBlockScaleRef) != 0
  let rank := bytes[6]!
  let rankNat := rank.toNat
  if rankNat > maxRank then
    throw (.rankOutOfRange rankNat)
  let pre := prePadSize rankNat hasRef
  let pad := paddingSize pre
  let payloadOff := pre + pad
  if bytes.size < pre then
    throw (.truncated pre bytes.size)
  let mut off := 7
  let mut dims : Array UInt64 := Array.mkEmpty rankNat
  for _ in [0:rankNat] do
    dims := dims.push (word64 bytes off)
    off := off + 8
  let maxAbsBits := word64 bytes off
  off := off + 8
  let declaredPayloadLen := word64 bytes off
  off := off + 8
  let blockScaleRef ←
    if hasRef then
      match Digest64.ofBytesAt? bytes off with
      | some d =>
        off := off + 64
        pure (some d)
      | none => throw (.truncated (off + 64) bytes.size)
    else
      pure none
  if bytes.size < payloadOff then
    throw (.truncated payloadOff bytes.size)
  for i in [0:pad] do
    let b := byteOrZero bytes (pre + i)
    if b != 0x00 then
      throw (.nonZeroPadding (pre + i) b)
  let numElems ← checkedElementCount dims
  let expectedPayloadLen ← checkedPayloadLen dtype numElems
  if declaredPayloadLen.toNat != expectedPayloadLen then
    throw (.payloadLenMismatch expectedPayloadLen declaredPayloadLen.toNat)
  let endOff := payloadOff + expectedPayloadLen
  if bytes.size < endOff then
    throw (.truncated endOff bytes.size)
  if bytes.size > endOff then
    throw (.trailingBytes endOff bytes.size)
  validatePayloadSlice dtype finiteOnly maxAbsBits numElems bytes payloadOff
  let payload := bytes.extract payloadOff endOff
  return { version := ver, dtype, finiteOnly, rank, dims, maxAbsBits, blockScaleRef, payload }

/-- Compute the 64-byte `B2M16` commitment digest of a validated `TensorBlob`. -/
def commitment (blob : TensorBlob) : Except TensorBlobError Digest64 := do
  let wire ← encode blob
  return Ix.Address.B2M16.root wire

/-- Validate raw `E9 14` wire bytes and return their 64-byte `B2M16` commitment digest. -/
def commitmentOfBytes (bytes : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except TensorBlobError Digest64 := do
  let _ ← decode bytes maxMinor?
  return Ix.Address.B2M16.root bytes

/-- Convenience theorem: `commitment` always yields a 64-byte digest on success. -/
theorem commitment_bytes_size (d : Digest64) : d.toBytes.size = 64 :=
  Digest64.toBytes_size d

theorem all_dtypes_codes_distinct :
    let cs := DType.all.map DType.code
    cs.length == cs.eraseDups.length = true := by
  decide

theorem all_dtypes_roundtrip :
    DType.all.all (fun d => DType.ofCode? d.code == some d) = true := by
  decide

end Ix.TensorBlobV1
