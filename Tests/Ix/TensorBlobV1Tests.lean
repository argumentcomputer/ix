/-
  Unit, round-trip, alignment, `B2M16` commitment, and fail-closed negative tests
  for `Ix.TensorBlobV1` (`[0xE9, 0x14, 0x00, 0x06]`).
-/

module

public import Ix.TensorBlobV1

set_option autoImplicit false

public section

namespace Tests.Ix.TensorBlobV1Tests

open _root_.Ix
open _root_.Ix.TensorBlobV1
open _root_.Ix.Crypto.Blake2b512

private def pushU16LE (b : ByteArray) (w : UInt16) : ByteArray :=
  (b.push w.toUInt8).push (w >>> 8).toUInt8

private def pushU32LE (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

private def mkBlob (dtype : DType) (finiteOnly : Bool) (dims : Array UInt64)
    (maxAbsBits : UInt64) (blockScaleRef : Option Digest64) (payload : ByteArray) : TensorBlob :=
  { version := IxVersion.current
    dtype
    finiteOnly
    rank := UInt8.ofNat dims.size
    dims
    maxAbsBits
    blockScaleRef
    payload }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def ensure (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw (IO.userError s!"TensorBlobV1Tests FAIL: {msg}")

private def scaleRef : Digest64 :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738,
   0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩

-- Compile-time alignment and dtype checks.
example : (List.range 9).all (fun r => payloadOffsetOf r false % 64 == 0 && payloadOffsetOf r true % 64 == 0) = true := by
  decide
example : DType.all.length = 11 := by decide
example : e5m2CanonicalQNaN = 0x7E := rfl
example : e4m3CanonicalQNaN = 0x7F := rfl
example : f32CanonicalQNaN = 0x7FC0_0000 := rfl
example : f64CanonicalQNaN = 0x7FF8_0000_0000_0000 := rfl
example : bf16CanonicalQNaN = 0x7FC0 := rfl
example : f16CanonicalQNaN = 0x7E00 := rfl

private def checkRoundtrip (label : String) (blob : TensorBlob) : IO Unit := do
  let wire ← IO.ofExcept ((encode blob).mapError fun e => s!"{label} encode: {repr e}")
  let off := payloadOffsetOf blob.dims.size blob.blockScaleRef.isSome
  ensure (off % 64 == 0) s!"{label}: offset {off} not 64B-aligned"
  ensure (wire.extract 0 4 == ByteArray.mk #[0xE9, 0x14, 0x00, 0x06]) s!"{label}: bad header"
  ensure (wire.extract off wire.size == blob.payload) s!"{label}: payload slice mismatch"
  let decoded ← IO.ofExcept ((decode wire (maxMinor? := some IxVersion.current.minor)).mapError fun e => s!"{label} decode: {repr e}")
  ensure (decoded == blob) s!"{label}: round-trip mismatch"
  let c1 ← IO.ofExcept ((commitment blob).mapError fun e => s!"{label} commitment: {repr e}")
  let c2 ← IO.ofExcept ((commitmentOfBytes wire (maxMinor? := some IxVersion.current.minor)).mapError fun e => s!"{label} commitmentOfBytes: {repr e}")
  ensure (c1 == c2 && c1.toBytes.size == 64) s!"{label}: B2M16 commitment mismatch"

def runAll : IO Unit := do
  -- Round-trip across all 11 dtypes.
  checkRoundtrip "f32" (mkBlob .f32 true #[2] 0x4120_0000 none
    (pushU32LE (pushU32LE .empty 0x3FC0_0000) 0xC000_0000))
  checkRoundtrip "f64" (mkBlob .f64 true #[] 0x4024_0000_0000_0000 (some scaleRef)
    (pushWord64 .empty 0xC00A_0000_0000_0000))
  checkRoundtrip "bf16" (mkBlob .bf16 false #[2] 0 none
    (pushU16LE (pushU16LE .empty bf16CanonicalQNaN) 0x7F80))
  checkRoundtrip "f16" (mkBlob .f16 false #[2] 0 none
    (pushU16LE (pushU16LE .empty f16CanonicalQNaN) 0xFC00))
  checkRoundtrip "fp8E4m3fn" (mkBlob .fp8E4m3fn false #[2] 0 none
    (ByteArray.mk #[0x40, e4m3CanonicalQNaN]))
  checkRoundtrip "fp8E5m2" (mkBlob .fp8E5m2 false #[3] 0 none
    (ByteArray.mk #[0x3C, e5m2CanonicalQNaN, 0xFC]))
  checkRoundtrip "mxE8m0-finite" (mkBlob .mxE8m0 true #[2] 200 none
    (ByteArray.mk #[127, 200]))
  checkRoundtrip "mxE8m0-nonfinite" (mkBlob .mxE8m0 false #[2] 0 none
    (ByteArray.mk #[127, 0xFF]))
  checkRoundtrip "nvfp4E2m1-odd" (mkBlob .nvfp4E2m1 true #[3] 5 (some scaleRef)
    (ByteArray.mk #[0xD2, 0x03]))
  checkRoundtrip "i8" (mkBlob .i8 true #[2] 128 none (ByteArray.mk #[0x80, 0x7F]))
  checkRoundtrip "i32" (mkBlob .i32 true #[2] (UInt64.ofNat (1 <<< 31)) none
    (pushU32LE (pushU32LE .empty 0x8000_0000) 0x7FFF_FFFF))
  checkRoundtrip "i64" (mkBlob .i64 true #[2] (UInt64.ofNat (1 <<< 63)) none
    (pushWord64 (pushWord64 .empty 0x8000_0000_0000_0000) 0x7FFF_FFFF_FFFF_FFFF))
  for r in List.range 9 do
    checkRoundtrip s!"rank-{r}" (mkBlob .i8 true (Array.replicate r 1) 10 none (ByteArray.mk #[1]))

  -- Negative tests: sNaN and non-canonical qNaN rejected for every float dtype.
  let negCases : List (String × TensorBlob) := [
    ("f32-sNaN", mkBlob .f32 false #[1] 0 none (pushU32LE .empty 0x7F80_0001)),
    ("f32-neg-qNaN", mkBlob .f32 false #[1] 0 none (pushU32LE .empty 0xFFC0_0000)),
    ("f32-payload-qNaN", mkBlob .f32 false #[1] 0 none (pushU32LE .empty 0x7FC0_0001)),
    ("f64-sNaN", mkBlob .f64 false #[1] 0 none (pushWord64 .empty 0x7FF0_0000_0000_0001)),
    ("f64-neg-qNaN", mkBlob .f64 false #[1] 0 none (pushWord64 .empty 0xFFF8_0000_0000_0000)),
    ("bf16-sNaN", mkBlob .bf16 false #[1] 0 none (pushU16LE .empty 0x7F81)),
    ("bf16-neg-qNaN", mkBlob .bf16 false #[1] 0 none (pushU16LE .empty 0xFFC0)),
    ("f16-sNaN", mkBlob .f16 false #[1] 0 none (pushU16LE .empty 0x7C01)),
    ("f16-neg-qNaN", mkBlob .f16 false #[1] 0 none (pushU16LE .empty 0xFE00)),
    ("e4m3-neg-NaN", mkBlob .fp8E4m3fn false #[1] 0 none (ByteArray.mk #[0xFF])),
    ("e5m2-sNaN", mkBlob .fp8E5m2 false #[1] 0 none (ByteArray.mk #[0x7D])),
    ("e5m2-payload-qNaN", mkBlob .fp8E5m2 false #[1] 0 none (ByteArray.mk #[0x7F])),
    ("e5m2-neg-qNaN", mkBlob .fp8E5m2 false #[1] 0 none (ByteArray.mk #[0xFE])),
    ("e5m2-neg-payload-qNaN", mkBlob .fp8E5m2 false #[1] 0 none (ByteArray.mk #[0xFF])),
    ("mxE8m0-ff-finiteOnly", mkBlob .mxE8m0 true #[1] 254 none (ByteArray.mk #[0xFF])),
    ("f32-qNaN-finiteOnly", mkBlob .f32 true #[1] 0x3F80_0000 none (pushU32LE .empty f32CanonicalQNaN)),
    ("f32-inf-finiteOnly", mkBlob .f32 true #[1] 0x3F80_0000 none (pushU32LE .empty 0x7F80_0000)),
    ("f32-exceeds-maxAbs", mkBlob .f32 true #[1] 0x3F80_0000 none (pushU32LE .empty 0x4000_0000)),
    ("i8-exceeds-maxAbs", mkBlob .i8 true #[1] 127 none (ByteArray.mk #[0x80])),
    ("nvfp4-odd-high-nibble", mkBlob .nvfp4E2m1 true #[1] 7 none (ByteArray.mk #[0x10])),
    ("dims-overflow", mkBlob .i8 true #[0xFFFF_FFFF_FFFF_FFFF, 2] 1 none .empty),
    ("rank-9", mkBlob .i8 true (Array.replicate 9 1) 1 none (ByteArray.mk #[1]))
  ]
  for (lbl, bad) in negCases do
    ensure (isErr (encode bad)) s!"{lbl}: expected encode error"

  -- Wire-level negative checks.
  let valid ← IO.ofExcept ((encode (mkBlob .i8 true #[2] 10 none (ByteArray.mk #[1, 2]))).mapError reprStr)
  let noQNaN := valid.set! 5 (valid[5]! &&& (~~~flagCanonicalQNaNOnly))
  let badFlag := valid.set! 5 (valid[5]! ||| 0x08)
  let badPad := valid.set! (prePadSize 1 false) 0x01
  let trailing := valid.push 0x00
  let devVer := valid.set! 2 0xFF
  let wrongTag := valid.set! 1 0x15
  ensure (match decode noQNaN with | .error .missingCanonicalQNaNFlag => true | _ => false) "missingCanonicalQNaNFlag"
  ensure (isErr (decode badFlag)) "reservedFlagsSet"
  ensure (isErr (decode badPad)) "nonZeroPadding"
  ensure (isErr (decode trailing)) "trailingBytes"
  ensure (isErr (decode devVer)) "devVersion"
  ensure (match decode wrongTag with | .error (.wrongTag .ixhBinderHints) => true | _ => false) "wrongTag"

  let d ← IO.ofExcept ((commitmentOfBytes valid).mapError reprStr)
  IO.println s!"OK Tests.Ix.TensorBlobV1Tests: all 11 dtypes + 28 negative checks passed (digest={d.toHex.take 16}...)"

end Tests.Ix.TensorBlobV1Tests

#print axioms Ix.TensorBlobV1.DType.ofCode?_code
#print axioms Ix.TensorBlobV1.payloadOffsetOf_aligned
#print axioms Ix.TensorBlobV1.commitment_bytes_size
#print axioms Ix.TensorBlobV1.all_dtypes_codes_distinct
#print axioms Ix.TensorBlobV1.all_dtypes_roundtrip
