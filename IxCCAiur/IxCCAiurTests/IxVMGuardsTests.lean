import LSpec
import IxCCAiur.IxVM.Blake3Linear
import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify

/-! # Compiled LSpec Suite for `IxVM.Blake3Linear`, `IxVM.Wire`, `IxVM.IxonWire`, and `IxVM.ClaimVerify`

Migrated from inline `#guard` assertions across those four IxVM wire/hash/claim modules. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.IxVMGuardsTests

namespace Blake3LinearSection
open IxCCAiur.IxVM.Wire (byteListOfUInt8List)
open IxCCAiur.IxVM.Blake3Linear

/-! ## Section 6: Self-Tests (Official BLAKE3 Boundary Lengths) -/


private def seqBytes (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (i % 251)

-- Test empty, sub-word, word, sub-block, exact block, multi-block, exact chunk,
-- multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest

-- Test ByteList entrypoint directly on multi-chunk inputs

-- Test fallback byte loop (`fuel = 0`) agrees with `fuel = linearBlockFuel`

def suite : LSpec.Spec := LSpec.describe "IxVM.Blake3Linear" do
  LSpec.itCheck "guard_001: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 0) == Blake3.Pure.digest (seqBytes 0)
  )
  LSpec.itCheck "guard_002: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 1) == Blake3.Pure.digest (seqBytes 1)
  )
  LSpec.itCheck "guard_003: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 3) == Blake3.Pure.digest (seqBytes 3)
  )
  LSpec.itCheck "guard_004: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 4) == Blake3.Pure.digest (seqBytes 4)
  )
  LSpec.itCheck "guard_005: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 63) == Blake3.Pure.digest (seqBytes 63)
  )
  LSpec.itCheck "guard_006: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 64) == Blake3.Pure.digest (seqBytes 64)
  )
  LSpec.itCheck "guard_007: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 65) == Blake3.Pure.digest (seqBytes 65)
  )
  LSpec.itCheck "guard_008: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 1024) == Blake3.Pure.digest (seqBytes 1024)
  )
  LSpec.itCheck "guard_009: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 1025) == Blake3.Pure.digest (seqBytes 1025)
  )
  LSpec.itCheck "guard_010: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 2048) == Blake3.Pure.digest (seqBytes 2048)
  )
  LSpec.itCheck "guard_011: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 2049) == Blake3.Pure.digest (seqBytes 2049)
  )
  LSpec.itCheck "guard_012: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 3073) == Blake3.Pure.digest (seqBytes 3073)
  )
  LSpec.itCheck "guard_013: multi-chunk (2, 3, 4, 5 chunks!) against Blake3.Pure.digest" (fun () =>
    blake3LinearDigest (seqBytes 5121) == Blake3.Pure.digest (seqBytes 5121)
  )
  LSpec.itCheck "guard_014: Test ByteList entrypoint directly on multi-chunk inputs" (fun () =>
    blake3LinearByteList (byteListOfUInt8List (seqBytes 0)) ==
      byteListOfUInt8List (Blake3.Pure.digest (seqBytes 0)).toList
  )
  LSpec.itCheck "guard_015: Test ByteList entrypoint directly on multi-chunk inputs" (fun () =>
    blake3LinearByteList (byteListOfUInt8List (seqBytes 1025)) ==
      byteListOfUInt8List (Blake3.Pure.digest (seqBytes 1025)).toList
  )
  LSpec.itCheck "guard_016: Test ByteList entrypoint directly on multi-chunk inputs" (fun () =>
    blake3LinearByteList (byteListOfUInt8List (seqBytes 3073)) ==
      byteListOfUInt8List (Blake3.Pure.digest (seqBytes 3073)).toList
  )
  LSpec.itCheck "guard_017: Test fallback byte loop (`fuel = 0`) agrees with `fuel = linearBlockFuel" (fun () =>
    hashBlockFast 0 (byteListOfUInt8List (seqBytes 3073)) 0 0 ivWords [] ==
      blake3LinearByteListWords (byteListOfUInt8List (seqBytes 3073))
  )

end Blake3LinearSection

namespace WireSection
open IxCCAiur.IxVM.Wire

def suite : LSpec.Spec := LSpec.describe "IxVM.Wire" do
  LSpec.itCheck "guard_001: Section 6: Pure `#guard` Unit Tests" (fun () =>
    byteListLen (byteListOfWords 1 2 3 4 5 6 7 8) == 32
  )
  LSpec.itCheck "guard_002: Section 6: Pure `#guard` Unit Tests" (fun () =>
    packDigestBytes? (byteListOfWords 0x04030201 0x08070605 3 4 5 6 7 8) ==
      some { w0 := 0x04030201, w1 := 0x08070605, w2 := 3, w3 := 4, w4 := 5, w5 := 6, w6 := 7, w7 := 8 }
  )
  LSpec.itCheck "guard_003: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (addressOfWords 1 0 0 0 0 0 0 0).hash.size == 32
  )
  LSpec.itCheck "guard_004: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (byteListOfNatList [])).ok == false
  )
  LSpec.itCheck "guard_005: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (byteListOfNatList [1, 2, 3])).ok == false
  )
  LSpec.itCheck "guard_006: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (byteListOfNatList [1, 2, 3, 4])).ok == false
  )
  LSpec.itCheck "guard_007: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (byteListOfNatList (List.replicate 31 7))).ok == false
  )
  LSpec.itCheck "guard_008: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (byteListOfWords 11 22 33 44 55 66 77 88)).ok == true
  )
  LSpec.itCheck "guard_009: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (byteListOfWords 11 22 33 44 55 66 77 88)).addr ==
      { w0 := 11, w1 := 22, w2 := 33, w3 := 44, w4 := 55, w5 := 66, w6 := 77, w7 := 88 }
  )
  LSpec.itCheck "guard_010: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseAddrWords (prependDigestWords specDigestWords (.cons 99 .nil))).rest == .cons 99 .nil
  )
  LSpec.itCheck "guard_011: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (skipBytesN 0 (byteListOfNatList [1, 2])).ok == true &&
      (skipBytesN 0 (byteListOfNatList [1, 2])).rest == byteListOfNatList [1, 2]
  )
  LSpec.itCheck "guard_012: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (skipBytesN 3 (byteListOfNatList [1, 2])).ok == false
  )
  LSpec.itCheck "guard_013: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (skipBytesN 2 (byteListOfNatList [1, 2, 9])).ok == true &&
      (skipBytesN 2 (byteListOfNatList [1, 2, 9])).rest == .cons 9 .nil
  )
  LSpec.itCheck "guard_014: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (skipAddrBytes (byteListOfNatList (List.replicate 31 1))).ok == false
  )
  LSpec.itCheck "guard_015: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (skipAddrBytes (prependDigestWords specDigestWords (.cons 42 .nil))).ok == true
  )
  LSpec.itCheck "guard_016: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (skipAddrBytes (prependDigestWords specDigestWords (.cons 42 .nil))).rest == .cons 42 .nil
  )
  LSpec.itCheck "guard_016a: 64-byte Addr64 byte length" (fun () =>
    byteListLen (addr64ToByteList specDigest64) == 64
  )
  LSpec.itCheck "guard_016b: addressOfAddr64 hash size is 64" (fun () =>
    (addressOfAddr64 specDigest64).hash.size == 64
  )
  LSpec.itCheck "guard_016c: addressOfAddr64Direct hash size is 64" (fun () =>
    (addressOfAddr64Direct specDigest64).hash.size == 64
  )
  LSpec.itCheck "guard_016d: parseAddr64 rejects 63 bytes" (fun () =>
    (parseAddr64 (byteListOfNatList (List.replicate 63 7))).ok == false
  )
  LSpec.itCheck "guard_016e: parseAddr64 accepts 64-byte prefix" (fun () =>
    (parseAddr64 (prependAddr64 specDigest64 (.cons 99 .nil))).ok == true
  )
  LSpec.itCheck "guard_016f: parseAddr64 recovers specDigest64" (fun () =>
    (parseAddr64 (prependAddr64 specDigest64 (.cons 99 .nil))).addr == specDigest64
  )
  LSpec.itCheck "guard_016g: parseAddr64 preserves trailing byte" (fun () =>
    (parseAddr64 (prependAddr64 specDigest64 (.cons 99 .nil))).rest == .cons 99 .nil
  )
  LSpec.itCheck "guard_016h: skipAddr64Bytes rejects 63 bytes" (fun () =>
    (skipAddr64Bytes (byteListOfNatList (List.replicate 63 1))).ok == false
  )
  LSpec.itCheck "guard_016i: skipAddr64Bytes accepts 64-byte prefix" (fun () =>
    (skipAddr64Bytes (prependAddr64 specDigest64 (.cons 42 .nil))).ok == true
  )
  LSpec.itCheck "guard_016j: skipAddr64Bytes preserves trailing byte" (fun () =>
    (skipAddr64Bytes (prependAddr64 specDigest64 (.cons 42 .nil))).rest == .cons 42 .nil
  )
  LSpec.itCheck "guard_017: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitTag4Check 0xE7 (splitTag4 0xE7) && splitTag4 0xE7 == { q := 14, r := 7 }
  )
  LSpec.itCheck "guard_018: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitTag2Check 0xC5 (splitTag2 0xC5) && splitTag2 0xC5 == { q := 3, r := 5 }
  )
  LSpec.itCheck "guard_019: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitByte8Check 0xAB (splitByte8 0xAB) && splitByte8 0xAB == { q := 21, r := 3 }
  )
  LSpec.itCheck "guard_020: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitByte256Check 123456 (splitByte256 123456) && splitByte256 123456 == { q := 482, r := 64 }
  )
  LSpec.itCheck "guard_021: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitWord4Check 0x04030201 (splitWord4 0x04030201) &&
      splitWord4 0x04030201 == { b0 := 1, b1 := 2, b2 := 3, b3 := 4, hi := 0 }
  )
  LSpec.itCheck "guard_022: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitQuadCheck 19 (splitQuad 19) && splitQuad 19 == { q := 4, r := .q3 }
  )
  LSpec.itCheck "guard_023: Section 6: Pure `#guard` Unit Tests" (fun () =>
    splitRadix6Check 0x12345678 (splitRadix6 0x12345678)
  )
  LSpec.itCheck "guard_024: Section 6: Pure `#guard` Unit Tests" (fun () =>
    unpackBits9Check 256 (unpackBits9 256) && (unpackBits9 256).b8 == true && (unpackBits9 256).b0 == false
  )
  LSpec.itCheck "guard_025: Section 6: Pure `#guard` Unit Tests" (fun () =>
    unpackBits9Check 511 (unpackBits9 511) && (unpackBits9 511).b0 == true && (unpackBits9 511).b8 == true
  )
  LSpec.itCheck "guard_026: Section 6: Pure `#guard` Unit Tests" (fun () =>
    unpackBits9Check 512 (unpackBits9 512) && (unpackBits9 512).b0 == false && (unpackBits9 512).b8 == false
  )
  LSpec.itCheck "guard_027: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseTagN4 (byteListOfNatList [0xE4])).flag == 14
  )
  LSpec.itCheck "guard_028: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseTagN4 (byteListOfNatList [0xE4])).lo32 == 4
  )
  LSpec.itCheck "guard_029: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseTagN4 (byteListOfNatList [0xE8, 0x02])).flag == 14
  )
  LSpec.itCheck "guard_030: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseTagN4 (byteListOfNatList [0xE8, 0x02])).lo32 == 10
  )
  LSpec.itCheck "guard_031: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).ok == true
  )
  LSpec.itCheck "guard_032: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).kind == .check
  )
  LSpec.itCheck "guard_033: Section 6: Pure `#guard` Unit Tests" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).validator == 3
  )
  LSpec.itCheck "guard_034: Variant 10 (Binding): TagN4 flag=14, val=10 = 8 + 0*256 + 2 -> [0xE8, 0x" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE8, 0x02, 4, 3])).ok == true
  )
  LSpec.itCheck "guard_035: Variant 10 (Binding): TagN4 flag=14, val=10 = 8 + 0*256 + 2 -> [0xE8, 0x" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE8, 0x02, 4, 3])).kind == .binding
  )
  LSpec.itCheck "guard_036: Variant 9 (retired resource-v1): TagN4 flag=14, val=9 = 8 + 0*256 + 1 ->" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).ok == false
  )
  LSpec.itCheck "guard_037: Variant 9 (retired resource-v1): TagN4 flag=14, val=9 = 8 + 0*256 + 1 ->" (fun () =>
    (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).kind == .retired
  )

end WireSection

namespace IxonWireSection
open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire

/-! ## Section 8: Pure `#guard` Round-Trip & Fixture Self-Tests -/

-- Exact match between flat 8-word `specDigestWords` and 32-byte `specDigestBytes`

-- TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries

-- WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-length match
private def sampleIdTy : WExpr := .all (.sort 0) (.all (.var 0) (.var 1))
private def sampleIdVal : WExpr := .lam (.sort 0) (.lam (.var 0) (.var 0))

-- AddrNatTrie lookup/insert + forced 12-bit lo.w0 collision bucket test
private def colA : Addr64 := { lo := { w0 := 0x00000123, w1 := 1, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
private def colB : Addr64 := { lo := { w0 := 0x00001123, w1 := 2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
private def colC : Addr64 := { lo := { w0 := 0x00002123, w1 := 3, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }

-- Deep 40-level chained `.share` DAG (2^40 nodes if expanded naively; O(40) with bottom-up IdxExprTree!)
private def mkDeepShareTableAux (idx : Nat) : Nat → List WExpr
  | 0 => []
  | n + 1 => .app (.share idx) (.share idx) :: mkDeepShareTableAux (Nat.succ idx) n

private def deepShareTable40 : List WExpr :=
  .var 0 :: mkDeepShareTableAux 0 40


-- Canonical natural-number literal decoding

-- 1-pass O(N) UTF-8 string literal decoding parity vs String.fromUTF8? across RFC 3629 boundaries

-- Empty RoleTable (v4, 0 bindings, 0 evidence) decodes and passes checkWRoleTable
private def emptyRoleTableBytes : ByteList := byteListOfNatList [0xE8, 0x03, 4, 0, 0]

-- Wrong version RoleTable fails checkWRoleTable
private def badVerRoleTableBytes : ByteList := byteListOfNatList [0xE8, 0x03, 3, 0, 0]

-- End-to-end pure decode -> wSingletonToDecl -> unmodified Ix.Kernel.checkDeclsPure!
private def sampleIdBytes : ByteList :=
  -- TagN4(13, 0) = 0xD0 (DEFN), flags = 0x01 (defn=0, safe=1, asserts=0), lvls = 1
  -- typ = sampleIdTy, val = sampleIdVal
  -- sharing = 0, refs = 0, univs = 1 (.var 0 = TagN2(3, 0) = 0xC0), binders = 0
  .cons 0xD0 <| .cons 0x01 <| .cons 0x01 <|
  prependWExprFuel 16 sampleIdTy <|
  prependWExprFuel 16 sampleIdVal <|
  byteListOfNatList [0, 0, 1, 0xC0, 0]


-- Assumed `.thm` fast parser skips proof body (`d.value`), proof-only `sharing`, and root-1 binder block
private def sampleAssumedThmBytes : ByteList :=
  -- TagN4(13, 0) = 0xD0 (DEFN), flags = 0x09 (kind=2=.thm, safety=1=.safe, asserts=0), lvls = 1
  -- typ = sampleIdTy (no .share), val = sampleIdVal (skipped!)
  -- sharing = 1 ([.var 0], skipped!), refs = 0, univs = 1 (.var 0 = 0xC0)
  -- binders = 2: root 0 (kept: 2 nodes) + root 1 (skipped: 2 nodes)
  .cons 0xD0 <| .cons 0x09 <| .cons 0x01 <|
  prependWExprFuel 16 sampleIdTy <|
  prependWExprFuel 16 sampleIdVal <|
  .cons 1 <| prependWExprFuel 16 (.var 0) <|
  byteListOfNatList [0, 1, 0xC0, 2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0]


-- 1-pass bottom-up ShareSlot & convertRootSlotCtx parity checks (valid block, missing block, trailing node, binder-free, invalid expr, chained multi-variant DAG)

-- IdxBinderTree / buildBinderTables exact first-match parity with lookupBinderBlock (roots, shared, multi-variant, duplicates)

-- validAllModeCode / validDefAssertsCode exact parity checks across 0..63

-- O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..107)

-- splitRadix6Fast exact d0..d5 parity with Wire.splitRadix6 (zero ixcc.guess.*)

-- Compact 3-word WExpr + 4-call parseWExprFuel + 5-word WConstRefs round-trip checks
-- (covering .ref mono/poly, .prj/.prjTail, .letE/.letTail, .str, .nat, .app, .lam, .all, .share)

-- Finding 23 Layer 1: parseWMutConsts rejects mixed .indc+.defn (B_EMPTY/B_PUNIT),
-- .defn+.indc, .defn+.recr, and .recr+.defn while accepting homogeneous blocks.

def suite : LSpec.Spec := LSpec.describe "IxVM.IxonWire" do
  LSpec.itCheck "guard_001: Exact match between 64-byte `specDigest64` and `specDigestBytes`" (fun () =>
    byteListEq (addr64ToByteList specDigest64) specDigestBytes && byteListLen specDigestBytes == 64
  )
  LSpec.itCheck "guard_002: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 0 .nil)).lo32 == 0 && tagN0ByteLen 0 == byteListLen (prependTagN0 0 .nil)
  )
  LSpec.itCheck "guard_003: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 127 .nil)).lo32 == 127 && tagN0ByteLen 127 == byteListLen (prependTagN0 127 .nil)
  )
  LSpec.itCheck "guard_004: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 128 .nil)).lo32 == 128 && tagN0ByteLen 128 == byteListLen (prependTagN0 128 .nil)
  )
  LSpec.itCheck "guard_005: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 16511 .nil)).lo32 == 16511 && tagN0ByteLen 16511 == byteListLen (prependTagN0 16511 .nil)
  )
  LSpec.itCheck "guard_006: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 16512 .nil)).lo32 == 16512 && tagN0ByteLen 16512 == byteListLen (prependTagN0 16512 .nil)
  )
  LSpec.itCheck "guard_007: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 82048 .nil)).lo32 == 82048 && tagN0ByteLen 82048 == byteListLen (prependTagN0 82048 .nil)
  )
  LSpec.itCheck "guard_008: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN0 (prependTagN0 16859264 .nil)).lo32 == 16859264 && tagN0ByteLen 16859264 == byteListLen (prependTagN0 16859264 .nil)
  )
  LSpec.itCheck "guard_009: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN4 (prependTagN4 14 4 .nil)).flag == 14 && tagN4ByteLen 4 == byteListLen (prependTagN4 14 4 .nil)
  )
  LSpec.itCheck "guard_010: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN4 (prependTagN4 14 7 .nil)).lo32 == 7 && tagN4ByteLen 7 == byteListLen (prependTagN4 14 7 .nil)
  )
  LSpec.itCheck "guard_011: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN4 (prependTagN4 14 8 .nil)).lo32 == 8 && tagN4ByteLen 8 == byteListLen (prependTagN4 14 8 .nil)
  )
  LSpec.itCheck "guard_012: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN4 (prependTagN4 14 1032 .nil)).lo32 == 1032 && tagN4ByteLen 1032 == byteListLen (prependTagN4 14 1032 .nil)
  )
  LSpec.itCheck "guard_013: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN4 (prependTagN4 14 66568 .nil)).lo32 == 66568 && tagN4ByteLen 66568 == byteListLen (prependTagN4 14 66568 .nil)
  )
  LSpec.itCheck "guard_014: TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries" (fun () =>
    (parseTagN4 (prependTagN4 14 16843784 .nil)).lo32 == 16843784 && tagN4ByteLen 16843784 == byteListLen (prependTagN4 14 16843784 .nil)
  )
  LSpec.itCheck "guard_015: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdTy)).ok == true
  )
  LSpec.itCheck "guard_016: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdTy)).val == sampleIdTy
  )
  LSpec.itCheck "guard_017: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdVal)).ok == true
  )
  LSpec.itCheck "guard_018: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdVal)).val == sampleIdVal
  )
  LSpec.itCheck "guard_019: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    let bs := serWExpr (.app (.ref 2 .nil) (.nat 1))
    let p := parseWExprFuel 32 emptyWConstRefs bs
    p.ok && p.refs.constRefs == [2] && p.refs.blobRefs == [1] && p.refs.hasNatLit && !p.refs.hasStrLit
  )
  LSpec.itCheck "guard_020: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    let bs := serWExpr sampleIdTy
    let sk := skipWExprFuel 32 bs
    let skf := skipWExprFastFuel 32 bs
    sk.ok && sk.nBytes == byteListLen bs && sk.rest == .nil && skf.ok && skf.rest == .nil
  )
  LSpec.itCheck "guard_021: WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-len" (fun () =>
    let bs := serWExpr sampleIdVal
    let sk := skipWExprFuel 32 bs
    let skf := skipWExprFastFuel 32 bs
    sk.ok && sk.nBytes == byteListLen bs && sk.rest == .nil && skf.ok && skf.rest == .nil
  )
  LSpec.itCheck "guard_022: AddrNatTrie lookup/insert + forced 12-bit lo.w0 collision bucket test" (fun () =>
    let t := addrNatInsert (addrNatInsert (addrNatInsert .empty colA 10) colB 20) colC 30
    addrNatLookup t colA == 10 && addrNatLookup t colB == 20 && addrNatLookup t colC == 30 &&
    addrNatLookup t specDigest64 == 0
  )
  LSpec.itCheck "guard_023: Deep 40-level chained `.share` DAG (2^40 nodes if expanded naively; O(40" (fun () =>
    let st := buildSharingTree .empty .empty .empty .empty .empty deepShareTable40
    (idxExprLookup st 0).isSome && (idxExprLookup st 40).isSome && (idxExprLookup st 41).isNone
  )
  LSpec.itCheck "guard_024: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0]) == some 0
  )
  LSpec.itCheck "guard_025: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [5]) == some 5
  )
  LSpec.itCheck "guard_026: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 1]) == some 256
  )
  LSpec.itCheck "guard_027: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? .nil == none
  )
  LSpec.itCheck "guard_028: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0]) == none
  )
  LSpec.itCheck "guard_029: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [5, 0]) == none
  )
  LSpec.itCheck "guard_030: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 1]) == some (2 ^ 16)
  )
  LSpec.itCheck "guard_031: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0]) == none
  )
  LSpec.itCheck "guard_032: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 1]) == some (2 ^ 24)
  )
  LSpec.itCheck "guard_033: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0]) == none
  )
  LSpec.itCheck "guard_034: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 1]) == some (2 ^ 32)
  )
  LSpec.itCheck "guard_035: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0]) == none
  )
  LSpec.itCheck "guard_036: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [255, 255, 255, 255, 255, 255, 255]) ==
      some (2 ^ 56 - 1)
  )
  LSpec.itCheck "guard_037: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0, 0, 0]) == none
  )
  LSpec.itCheck "guard_038: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0, 0, 0, 1]) == some (2 ^ 56)
  )
  LSpec.itCheck "guard_039: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0, 0, 0, 0]) == none
  )
  LSpec.itCheck "guard_040: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [1, 0, 0, 0, 0, 0, 0, 0, 1]) == some (1 + 2 ^ 64)
  )
  LSpec.itCheck "guard_041: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [1, 0, 0, 0, 0, 0, 0, 0, 0]) == none
  )
  LSpec.itCheck "guard_042: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5]) ==
      some (2 + 3 * 2 ^ 64 + 5 * 2 ^ 128)
  )
  LSpec.itCheck "guard_043: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [255, 255, 255, 255, 255, 255, 255, 255]) ==
      some (2 ^ 64 - 1)
  )
  LSpec.itCheck "guard_044: Canonical natural-number literal decoding" (fun () =>
    canonicalNatBlob? (byteListOfNatList [255, 255, 255, 255, 255, 255, 255, 255, 255]) ==
      some (2 ^ 72 - 1)
  )
  LSpec.itCheck "guard_045: 1-pass O(N) UTF-8 string literal decoding parity vs String.fromUTF8? acr" (fun () =>
      let samples : List (List Nat) := [
        [], [0x00], [0x41, 0x7F],
        [0x80], [0xC0, 0x80], [0xC1, 0xBF], [0xC2], [0xC2, 0x7F], [0xC2, 0x80], [0xDF, 0xBF],
        [0xE0, 0x9F, 0x80], [0xE0, 0xA0, 0x80], [0xE1, 0x80, 0x80],
        [0xED, 0x9F, 0xBF], [0xED, 0xA0, 0x80], [0xEE, 0x80, 0x80], [0xEF, 0xBF, 0xBF],
        [0xF0, 0x8F, 0x80, 0x80], [0xF0, 0x90, 0x80, 0x80], [0xF3, 0xBF, 0xBF, 0xBF],
        [0xF4, 0x8F, 0xBF, 0xBF], [0xF4, 0x90, 0x80, 0x80], [0xF5, 0x80, 0x80, 0x80],
        [0x61, 0xE2, 0x86, 0x92, 0x20, 0xF0, 0x9F, 0x98, 0x80, 0x21]
      ]
      samples.all fun xs =>
        let bs := byteListOfNatList xs
        decodeStringBlob? bs == String.fromUTF8? (byteArrayOfByteList bs)
  )
  LSpec.itCheck "guard_046: Empty RoleTable (v4, 0 bindings, 0 evidence) decodes and passes checkWRo" (fun () =>
    match parseWRoleTableExact emptyRoleTableBytes with
      | some t => checkWRoleTable t
      | none => false
  )
  LSpec.itCheck "guard_047: Wrong version RoleTable fails checkWRoleTable" (fun () =>
    match parseWRoleTableExact badVerRoleTableBytes with
      | some t => !checkWRoleTable t
      | none => false
  )
  LSpec.itCheck "guard_048: sharing = 0, refs = 0, univs = 1 (.var 0 = TagN2(3, 0) = 0xC0), binders " (fun () =>
    match parseWConstantExact sampleIdBytes with
      | none => false
      | some c =>
        let d1 : Addr64 := { lo := { w0 := 1, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
        match wSingletonToDecl default d1 c (.regular 1) .empty with
        | none => false
        | some d =>
          match checkDeclsPure .verified (fueledOps .verified 64) [] [d] with
          | .ok _ => true
          | .error _ => false
  )
  LSpec.itCheck "guard_049: binders = 2: root 0 (kept: 2 nodes) + root 1 (skipped: 2 nodes)" (fun () =>
    match parseWConstantAssumedWithRefs sampleAssumedThmBytes with
      | none => false
      | some pc =>
        pc.refsExact && pc.c.sharing.isEmpty && pc.c.binders.length == 1 &&
        match pc.c.info with
        | .defn d => d.kind == .thm && d.typ == sampleIdTy && d.value == .sort 0
        | _ => false
  )
  LSpec.itCheck "guard_050: 1-pass bottom-up ShareSlot & convertRootSlotCtx parity checks (valid blo" (fun () =>
    let conv : ConvCtx :=
      { refsTree := .empty, refKeysTree := .empty, recurKeysTree := .empty,
        univsTree := idxLevelInsert .empty 0 (.param 0), blobs := .empty }
    let blkOk : WBinderBlock := { shared := false, index := 0, variant := 0, nodes := [.never 0, .zero 0] }
    let blkTrail : WBinderBlock := { shared := false, index := 0, variant := 0, nodes := [.never 0, .zero 0, .never 0] }
    let r1 := convertRootSlotCtx (mkRootConvCtx conv [blkOk] []) 0 sampleIdTy
    let r2 := convertRootSlotCtx (mkRootConvCtx conv [] []) 0 sampleIdTy
    let r3 := convertRootSlotCtx (mkRootConvCtx conv [blkTrail] []) 0 sampleIdTy
    let r4 := convertRootSlotCtx (mkRootConvCtx conv [] []) 0 (.sort 0)
    let r5 := convertRootSlotCtx (mkRootConvCtx conv [{ shared := false, index := 0, variant := 0, nodes := [.never 0] }] []) 0 (.all (.sort 99) (.var 0))
    -- Chained multi-variant DAG: share[0] = plain (.sort 0), share[1] = .lam (.share 0) (.var 0) with v0=.never & v1=.zero,
    -- share[2] = .app (.share 1) (.share 1) with v0=[.share 0, .share 1], root 0 = .app (.share 2) (.share 0) with [.share 0]
    let dagSharing : List WExpr := [.sort 0, .lam (.share 0) (.var 0), .app (.share 1) (.share 1)]
    let dagBlks : List WBinderBlock := [
      { shared := true,  index := 1, variant := 0, nodes := [.never 0] },
      { shared := true,  index := 1, variant := 1, nodes := [.zero 0] },
      { shared := true,  index := 2, variant := 0, nodes := [.share 0, .share 1] },
      { shared := false, index := 0, variant := 0, nodes := [.share 0] }
    ]
    let r6 := convertRootSlotCtx (mkRootConvCtx conv dagBlks dagSharing) 0 (.app (.share 2) (.share 0))
    let ke0 : Ix.Kernel.Expr .anon := .lam (.sort (.param 0)) (.bvar 0) BinderMeta.leanNever
    let ke1 : Ix.Kernel.Expr .anon := .lam (.sort (.param 0)) (.bvar 0) BinderMeta.leanAlways
    r1 == .okPre (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1) BinderMeta.leanAlways) BinderMeta.leanNever) &&
    (match r2 with | .okUnannot _ => true | _ => false) &&
    (match r3 with | .okUnannot _ => true | _ => false) &&
    r4 == .okPre (.sort (.param 0)) &&
    r5 == .fail &&
    r6 == .okPre (.app (.app ke0 ke1) (.sort (.param 0)))
  )
  LSpec.itCheck "guard_051: IdxBinderTree / buildBinderTables exact first-match parity with lookupBi" (fun () =>
    let blks : List WBinderBlock := [
      { shared := false, index := 0, variant := 0, nodes := [.never 0] },
      { shared := false, index := 7, variant := 0, nodes := [.zero 0] },
      { shared := true,  index := 0, variant := 0, nodes := [.never 0] },
      { shared := true,  index := 5, variant := 0, nodes := [.zero 0] },
      { shared := true,  index := 5, variant := 2, nodes := [.never 0, .zero 0] },
      { shared := true,  index := 5, variant := 0, nodes := [.undecided 0] },
      { shared := true,  index := 19, variant := 1, nodes := [.share 0] }
    ]
    let bt := buildBinderTables blks
    lookupBinderTree bt.rootTree 0 0 == lookupBinderBlock false 0 0 blks &&
    lookupBinderTree bt.rootTree 7 0 == lookupBinderBlock false 7 0 blks &&
    lookupBinderTree bt.rootTree 3 0 == lookupBinderBlock false 3 0 blks &&
    lookupBinderTree bt.sharedTree 0 0 == lookupBinderBlock true 0 0 blks &&
    lookupBinderTree bt.sharedTree 5 0 == lookupBinderBlock true 5 0 blks &&
    lookupBinderTree bt.sharedTree 5 2 == lookupBinderBlock true 5 2 blks &&
    lookupBinderTree bt.sharedTree 5 1 == lookupBinderBlock true 5 1 blks &&
    lookupBinderTree bt.sharedTree 19 1 == lookupBinderBlock true 19 1 blks &&
    lookupBinderTree bt.sharedTree 19 0 == lookupBinderBlock true 19 0 blks &&
    lookupBinderTree bt.sharedTree 5 0 == some [.zero 0]
  )
  LSpec.itCheck "guard_052: validAllModeCode / validDefAssertsCode exact parity checks across 0..63" (fun () =>
    (List.range 64).all (fun c => validAllModeCode c == (c < 32 && c % 8 != 7))
  )
  LSpec.itCheck "guard_053: validAllModeCode / validDefAssertsCode exact parity checks across 0..63" (fun () =>
    (List.range 64).all (fun c => validDefAssertsCode c == (c == 0 || c == 1 || c == 2 || c == 4 || c == 5 || c == 6))
  )
  LSpec.itCheck "guard_054: O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..10" (fun () =>
    Role.all.length == 108
  )
  LSpec.itCheck "guard_055: O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..10" (fun () =>
    Role.all.zipIdx.all (fun p => roleIdx p.1 == p.2 && roleOfIdx? p.2 == some p.1)
  )
  LSpec.itCheck "guard_056: O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..10" (fun () =>
    (roleOfIdx? 108).isNone
  )
  LSpec.itCheck "guard_057: splitRadix6Fast exact d0..d5 parity with Wire.splitRadix6 (zero ixcc.gue" (fun () =>
      let ws : List Nat :=
        [0, 1, 2, 3, 4, 15, 16, 63, 64, 255, 256, 1023, 1024, 4095, 4096, 65535,
         0x12345678, 0xCAFEBABE, 0xFFFFFFFF]
      ws.all fun w =>
        let a := splitRadix6Fast w
        let b := IxCCAiur.IxVM.Wire.splitRadix6 w
        a.d0 == b.d0 && a.d1 == b.d1 && a.d2 == b.d2 &&
        a.d3 == b.d3 && a.d4 == b.d4 && a.d5 == b.d5
  )
  LSpec.itCheck "guard_058: (covering .ref mono/poly, .prj/.prjTail, .letE/.letTail, .str, .nat, .ap" (fun () =>
      let ePrj : WExpr := .prj 3 (.prjTail 2 (.var 0))
      let eLet0 : WExpr := .letE 0 (.letTail (.sort 0) (.letTail (.nat 4) (.var 0)))
      let eLet1 : WExpr := .letE 5 (.letTail (.sort 0) (.letTail (.str 7) (.app (.ref 1 (.cons 0 .nil)) (.var 0))))
      let eFull : WExpr := .all (.ref 2 .nil) (.lam (.var 0) (.app (.app ePrj eLet0) (.app eLet1 (.share 0))))
      let bs := serWExpr eFull
      let p := parseWExprFuel wireParseFuel emptyWConstRefs bs
      p.ok && p.rest == .nil && p.val == eFull &&
      wLetHdrNonDep 0 == false && wLetHdrNonDep 5 == true &&
      p.refs.hasNatLit && p.refs.hasStrLit &&
      p.refs.blobRefs.length == 2 && p.refs.constRefs.length == 3
  )
  LSpec.itCheck "guard_059: .defn+.indc, .defn+.recr, and .recr+.defn while accepting homogeneous bl" (fun () =>
      let sort0 := serWExpr (.sort 0)
      let ref0 := serWExpr (.ref 0 .nil)
      let indBody : ByteList :=
        .cons 0 (.cons 0 (.cons 0 (.cons 0 (byteListAppend sort0 (.cons 0 .nil)))))
      let defBody : ByteList :=
        .cons 9 (.cons 0 (byteListAppend ref0 sort0))
      let recBody : ByteList :=
        .cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (byteListAppend sort0 (.cons 0 .nil)))))))
      let tagInd : ByteList := .cons 1 indBody
      let tagDef : ByteList := .cons 0 defBody
      let tagRec : ByteList := .cons 2 recBody
      -- Sanity: each individual entry parses cleanly
      (parseWInd 64 emptyWConstRefs indBody).ok &&
      (parseWDef 64 emptyWConstRefs defBody).ok &&
      (parseWRec 64 emptyWConstRefs recBody).ok &&
      -- Negative controls: ALL mixed blocks rejected fail-closed!
      !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagInd tagDef)).ok &&
      !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagDef tagInd)).ok &&
      !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagDef tagRec)).ok &&
      !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagRec tagDef)).ok &&
      -- Positive controls: homogeneous all-.defn and .indc+.recr blocks still parse cleanly!
      let pHomDef := parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagDef tagDef)
      let pHomInd := parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagInd tagRec)
      pHomDef.ok && wMutConstsAllDefn pHomDef.vals && wMutConstsHomogeneous pHomDef.vals &&
      pHomInd.ok && wMutConstsNoDefn pHomInd.vals && wMutConstsHomogeneous pHomInd.vals
  )

end IxonWireSection

namespace ClaimVerifySection
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open Ix.Kernel

private def testHAcc (a b : Nat) : ByteList → Nat × Nat
  | .nil => (a, b)
  | .cons x xs => testHAcc ((a * 131 + x + 1) % 4294967291) ((b * 257 + x + 7) % 4294967291) xs

private def mkTestHash (a b : Nat) : ByteList → Addr64 := fun bs =>
  let p := testHAcc a b bs
  { lo := { w0 := p.1, w1 := p.2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
    hi := zeroDigestWords }

def suite : LSpec.Spec := LSpec.describe "IxVM.ClaimVerify" do
  LSpec.itCheck "effPreForDecls respects natDiv gating" (fun () =>
    let dOther : Declaration .anon :=
      .defnDecl { name := natAddName, levelParams := [], type := .sort .zero } (.sort .zero) (.regular 1)
    let dDiv : Declaration .anon :=
      .defnDecl { name := natDivName, levelParams := [], type := .sort .zero } (.sort .zero) (.regular 1)
    effPreForDecls true false [dOther] == true &&
    effPreForDecls true false [dDiv] == false &&
    effPreForDecls true true [dDiv] == true &&
    effPreForDecls false true [dOther] == false
  )
  LSpec.itCheck "V1: only assumed-binding validators 4 and 11 permit native prims" (fun () =>
    !validatorAllowsNativePrims 0 &&
    !validatorAllowsNativePrims 3 &&
    validatorAllowsNativePrims 4 &&
    !validatorAllowsNativePrims 10 &&
    validatorAllowsNativePrims 11
  )
  LSpec.itCheck "V5: keyIsNeverInstalled matches exact 6 inert/compiler-trust roles" (fun () =>
    keyIsNeverInstalled (roleKey .sorryAx) &&
    keyIsNeverInstalled (roleKey .trustCompiler) &&
    keyIsNeverInstalled (roleKey .reduceBool) &&
    keyIsNeverInstalled (roleKey .reduceNat) &&
    keyIsNeverInstalled (roleKey .ofReduceBool) &&
    keyIsNeverInstalled (roleKey .ofReduceNat) &&
    !keyIsNeverInstalled (roleKey .propext) &&
    !keyIsNeverInstalled (roleKey .choice) &&
    !keyIsNeverInstalled (roleKey .nat)
  )
  LSpec.itCheck "B2-6: roleExactTySpec? covers roles 59..102 and outerLamPwOkFO checks pw" (fun () =>
    (roleExactTySpec? 58).isNone &&
    (roleExactTySpec? 103).isNone &&
    ((List.range 44).all fun k => (roleExactTySpec? (59 + k)).isSome) &&
    outerLamPwOkFO (.lam (.sort .zero) (.bvar 0) { pw := .never }) (.succ .zero) &&
    !outerLamPwOkFO (.lam (.sort .zero) (.bvar 0) { pw := .ifAllZero [] }) (.succ .zero) &&
    outerLamPwOkFO (.lam (.sort .zero) (.bvar 0) { pw := .ifAllZero [0] }) (.param 0)
  )
  LSpec.itCheck "Finding 23 & 24 defense-in-depth exploit rejection controls (Layers 1-4)" (fun () =>
    let hFn := mkTestHash 1 2
    let falseAddr : Addr64 := { lo := { w0 := 101, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let bEmptyAddr : Addr64 := { lo := { w0 := 201, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let bPunitAddr : Addr64 := { lo := { w0 := 202, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let mrAddr : Addr64 := { lo := { w0 := 203, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let bHomDefAddr : Addr64 := { lo := { w0 := 204, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let punitCtor : WCtor :=
      { isUnsafe := false, lvls := 1, cidx := 0, params := 0, fields := 0,
        listedModes := false, fieldModes := .nil, typ := .recur 0 (.cons 1 .nil) }
    let punitInd : WInd :=
      { isUnsafe := false, lvls := 1, params := 0, indices := 0, typ := .sort 0, ctors := [punitCtor] }
    let emptyInd : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
    let evilThm : WDef := { kind := .thm, safety := .safe, assertsCode := 0, lvls := 0, typ := .ref 0 .nil, value := .sort 0 }
    let bEmptyMs : List WMutConst := [.indc emptyInd, .defn evilThm]
    let bPunitMs : List WMutConst := [.indc punitInd, .defn evilThm]
    let bHomDefMs : List WMutConst := [.defn evilThm]
    let bEmptyC : WConstant := { info := .muts bEmptyMs, sharing := [], refs := [falseAddr], univs := [.succ .zero], binders := [] }
    let bPunitC : WConstant := { info := .muts bPunitMs, sharing := [], refs := [falseAddr], univs := [.succ (.var 0), .var 0], binders := [] }
    let bHomDefC : WConstant := { info := .muts bHomDefMs, sharing := [], refs := [falseAddr], univs := [.zero], binders := [] }
    let emptyAddr := mutMemberProjAddr hFn bEmptyAddr 0 (.indc emptyInd)
    let evilDPrjAddr := mutMemberProjAddr hFn bEmptyAddr 1 (.defn evilThm)
    let punitAddr := mutMemberProjAddr hFn bPunitAddr 0 (.indc punitInd)
    let punitUnitAddr := mutCtorProjAddr hFn bPunitAddr 0 0
    let homEvilAddr := mutMemberProjAddr hFn bHomDefAddr 0 (.defn evilThm)
    let rEvil : WRec := {
      k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
      typ := .all (.ref 0 (.cons 0 .nil)) (.ref 1 .nil),
      rules := [{ fields := 0, rhs := .sort 0 }]
    }
    let mrMs : List WMutConst := [.recr rEvil, .recr rEvil]
    let mrC : WConstant := { info := .muts mrMs, sharing := [], refs := [punitAddr, falseAddr], univs := [.zero], binders := [] }
    let mrEvilAddr := mutMemberProjAddr hFn mrAddr 0 (.recr rEvil)
    let rt : WRoleTable := {
      version := 4,
      bound := [
        { roleIdx := 11, addr := punitAddr },
        { roleIdx := 12, addr := punitUnitAddr },
        { roleIdx := 14, addr := emptyAddr },
        { roleIdx := 15, addr := evilDPrjAddr },
        { roleIdx := 16, addr := falseAddr }
      ],
      evidence := [],
      byAddr :=
        addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert .empty
          punitAddr 12) punitUnitAddr 13) emptyAddr 15) evilDPrjAddr 16) falseAddr 17
    }
    let rtHom : WRoleTable := {
      version := 4,
      bound := [{ roleIdx := 15, addr := homEvilAddr }, { roleIdx := 16, addr := falseAddr }],
      evidence := [],
      byAddr := addrNatInsert (addrNatInsert .empty homEvilAddr 16) falseAddr 17
    }
    let rtMr : WRoleTable := {
      version := 4,
      bound := [
        { roleIdx := 11, addr := punitAddr },
        { roleIdx := 12, addr := punitUnitAddr },
        { roleIdx := 15, addr := mrEvilAddr },
        { roleIdx := 16, addr := falseAddr }
      ],
      evidence := [],
      byAddr :=
        addrNatInsert (addrNatInsert (addrNatInsert (addrNatInsert .empty
          punitAddr 12) punitUnitAddr 13) mrEvilAddr 16) falseAddr 17
    }
    let mkProjWC (info : WConstInfo) : WConstant :=
      { info, sharing := [], refs := [], univs := [], binders := [] }
    let evilLC : LoadedConst := { addr := evilDPrjAddr, c := mkProjWC (.dPrj 1 bEmptyAddr), hintTag := 0 }
    let homEvilLC : LoadedConst := { addr := homEvilAddr, c := mkProjWC (.dPrj 0 bHomDefAddr), hintTag := 0 }
    let mrLC : LoadedConst := { addr := mrAddr, c := mrC, hintTag := 0 }
    let mrEvilLC : LoadedConst := { addr := mrEvilAddr, c := mkProjWC (.rPrj 0 mrAddr), hintTag := 0 }
    let st : LoadedEnv :=
      recordLoadedConst { addr := bEmptyAddr, c := bEmptyC, hintTag := 0 }
        (recordLoadedConst { addr := bPunitAddr, c := bPunitC, hintTag := 0 }
          (recordLoadedConst { addr := bHomDefAddr, c := bHomDefC, hintTag := 0 }
            (recordLoadedConst evilLC
              (recordLoadedConst homEvilLC
                (recordLoadedConst mrLC
                  (recordLoadedConst mrEvilLC
                    (recordLoadedConst { addr := punitAddr, c := mkProjWC (.iPrj 0 bPunitAddr), hintTag := 0 }
                      default)))))))
    let falseTrie : FinalTrie .anon := overlayCisList KeyTrie.empty BasisKind.falseK.declsA
    let punitFalseTrie : FinalTrie .anon := overlayCisList falseTrie BasisKind.punitK.declsA
    lookupRoleByAddr rt evilDPrjAddr == some .emptyRec &&
    lookupRoleByAddr rtHom homEvilAddr == some .emptyRec &&
    lookupRoleByAddr rtMr mrEvilAddr == some .emptyRec &&
    (convertMutsIndBlock rt hFn st none bEmptyAddr bEmptyC bEmptyMs).isNone &&
    (buildOwnedDeclsAt rt hFn st .empty bPunitAddr punitFalseTrie).isNone &&
    (buildAssumedOneMutsDefnCis rt hFn st evilDPrjAddr evilLC 1 bEmptyAddr falseTrie).isNone &&
    (buildAssumedOneMutsDefnCis default hFn st evilDPrjAddr evilLC 1 bEmptyAddr falseTrie).isNone &&
    (buildAssumedOneMutsDefnCis rtHom hFn st homEvilAddr homEvilLC 0 bHomDefAddr falseTrie).isNone &&
    (collectExternalRecs rtMr hFn st 0 0 1 (some false) punitAddr [punitUnitName] [mrLC]).isNone &&
    (buildAssumedMutsRecsCis rtMr hFn st mrAddr mrC mrMs punitFalseTrie).isNone &&
    !roleBindingKindOk rt hFn st { roleIdx := 15, addr := evilDPrjAddr } &&
    !roleBindingKindOk rtMr hFn st { roleIdx := 15, addr := mrEvilAddr } &&
    !assumedReservedBasisOkFO (md := .anon) (.thmInfo ⟨emptyRecName, [], .const falseName []⟩ (.sort .zero)) &&
    !assumedReservedBasisOkFO (md := .anon)
      (.recInfo ⟨emptyRecName, [], .forallE (.const punitName [.zero]) (.const falseName []) .leanNever⟩ 0 0 []) &&
    assumedReservedBasisListOkFO (BasisKind.emptyK.declsA (md := .anon)) &&
    assumedReservedBasisListOkFO (BasisKind.punitK.declsA (md := .anon))
  )
  LSpec.itCheck "uniform assumed block capability and projection-table population" (fun () =>
    let hFn := mkTestHash 3 5
    let blkAddr : Addr64 := { lo := { w0 := 303, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let ctor0 : WCtor :=
      { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
        listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }
    let ind0 : WInd :=
      { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [ctor0] }
    let ms : List WMutConst := [.indc ind0]
    let blkC : WConstant :=
      { info := .muts ms, sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
    let tKey := keyOfAddr default (mutMemberProjAddr hFn blkAddr 0 (.indc ind0))
    let cKey := keyOfAddr default (mutCtorProjAddr hFn blkAddr 0 0)
    match buildAssumedMutsIndCis default hFn default blkAddr blkC ms .empty with
    | some [.indInfo _ caps, .ctorInfo _ _ _, .projInfo tbl] =>
      caps.unitlike && caps.eta && caps.all == [tKey] && caps.ctors == [cKey] &&
      caps.nparams == 0 && tbl.structName == tKey
    | _ => false
  )
  LSpec.itCheck "Finding 41: poisoned WBinderBlocks in assumed ind/axiom re-annotated to .never" (fun () =>
    let hFn := mkTestHash 7 11
    let natAddr : Addr64 := { lo := { w0 := 401, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let bEvilAddr : Addr64 := { lo := { w0 := 402, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let axAddr : Addr64 := { lo := { w0 := 403, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let ctorTyp : WExpr := .all (.ref 0 .nil) (.recur 0 .nil)
    let c0 : WCtor := { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 1, listedModes := false, fieldModes := .nil, typ := ctorTyp }
    let c1 : WCtor := { isUnsafe := false, lvls := 0, cidx := 1, params := 0, fields := 1, listedModes := false, fieldModes := .nil, typ := ctorTyp }
    let evilInd : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [c0, c1] }
    let bEvilMs : List WMutConst := [.indc evilInd]
    let poisonedBlks : List WBinderBlock := [
      { shared := false, index := 1, variant := 0, nodes := [.zero 0] },
      { shared := false, index := 2, variant := 0, nodes := [.zero 0] }
    ]
    let bEvilC : WConstant :=
      { info := .muts bEvilMs, sharing := [], refs := [natAddr], univs := [.succ .zero], binders := poisonedBlks }
    let axPoisonC : WConstant :=
      { info := .axio ⟨false, 0, .all (.ref 0 .nil) (.ref 0 .nil)⟩, sharing := [], refs := [natAddr], univs := [],
        binders := [{ shared := false, index := 0, variant := 0, nodes := [.zero 0] }] }
    let rtNat : WRoleTable :=
      { version := 4, bound := [{ roleIdx := 0, addr := natAddr }], evidence := [],
        byAddr := addrNatInsert .empty natAddr 1 }
    let natTrie : FinalTrie .anon := overlayCisList KeyTrie.empty BasisKind.natK.declsA
    let stEvil : LoadedEnv :=
      recordLoadedConst { addr := bEvilAddr, c := bEvilC, hintTag := 0 } default
    let checkCtorNever : Option (List (ConstantInfo .anon)) → Bool
      | some [.indInfo _ _, .ctorInfo cv0 _ _, .ctorInfo cv1 _ _] =>
        match cv0.type, cv1.type with
        | .forallE _ _ mb0, .forallE _ _ mb1 =>
          Ix.Kernel.pwEqFO mb0.pw .never && Ix.Kernel.pwEqFO mb1.pw .never
        | _, _ => false
      | _ => false
    let checkAxNever : Option (List (ConstantInfo .anon)) → Bool
      | some [.axiomInfo cv] =>
        match cv.type with
        | .forallE _ _ mb => Ix.Kernel.pwEqFO mb.pw .never
        | _ => false
      | _ => false
    checkCtorNever (buildAssumedMutsIndCis rtNat hFn stEvil bEvilAddr bEvilC bEvilMs natTrie) &&
    checkAxNever (buildAssumedSingletonCis rtNat hFn stEvil axAddr { addr := axAddr, c := axPoisonC, hintTag := 0 } natTrie)
  )
  LSpec.itCheck "nested-inductive multi-recursor block registration and assumed-owner fail-closed controls" (fun () =>
    let hFn := mkTestHash 13 17
    let bNestedAddr : Addr64 := { lo := { w0 := 501, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let bContAddr : Addr64 := { lo := { w0 := 503, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let recBlkAddr : Addr64 := { lo := { w0 := 505, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let rogueBlkAddr : Addr64 := { lo := { w0 := 506, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let mkIndBlk (typ : WExpr) : WConstant :=
      let ind : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ, ctors := [] }
      { info := .muts [.indc ind], sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
    let ind0 : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [] }
    let nestedIPrj := mutMemberProjAddr hFn bNestedAddr 0 (.indc ind0)
    let contIPrj := mutMemberProjAddr hFn bContAddr 0 (.indc ind0)
    let mkProjWC (info : WConstInfo) : WConstant :=
      { info, sharing := [], refs := [], univs := [], binders := [] }
    let recPrimary : WRec :=
      { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 2, minors := 0,
        typ := .all (.sort 0) (.all (.sort 0) (.all (.ref 0 .nil) (.sort 0))), rules := [] }
    let recAux : WRec :=
      { k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 2, minors := 0,
        typ := .all (.sort 0) (.all (.sort 0) (.all (.ref 1 .nil) (.sort 0))), rules := [] }
    let recMs : List WMutConst := [.recr recPrimary, .recr recAux]
    let recC : WConstant :=
      { info := .muts recMs, sharing := [], refs := [nestedIPrj, contIPrj], univs := [.zero], binders := [] }
    let stBase : LoadedEnv :=
      recordLoadedConst { addr := bNestedAddr, c := mkIndBlk (.sort 1), hintTag := 0 }
        (recordLoadedConst { addr := nestedIPrj, c := mkProjWC (.iPrj 0 bNestedAddr), hintTag := 0 }
          (recordLoadedConst { addr := bContAddr, c := mkIndBlk (.sort 1), hintTag := 0 }
            (recordLoadedConst { addr := contIPrj, c := mkProjWC (.iPrj 0 bContAddr), hintTag := 0 }
              { (default : LoadedEnv) with assumedSet := addrSetInsert .empty bContAddr })))
    let stBound : LoadedEnv :=
      recordLoadedConst { addr := recBlkAddr, c := recC, hintTag := 0 } stBase
    -- Unpromoted assumed owner: block, its `.iPrj`, and the rec block are ALL in `assumedSet`.
    let stAssumedRecAndOwner : LoadedEnv :=
      { stBound with
        assumedSet := addrSetInsert
          (addrSetInsert (addrSetInsert stBound.assumedSet bNestedAddr) nestedIPrj) recBlkAddr }
    -- Promoted owner: `bNestedAddr` and `recBlkAddr` assumed, but `nestedIPrj` remains owned.
    let stPromotedOwner : LoadedEnv :=
      { stBound with
        assumedSet := addrSetInsert (addrSetInsert stBound.assumedSet bNestedAddr) recBlkAddr }
    -- 1. Registered nested multi-recr block passes even though auxiliary major `bContAddr` is assumed
    allMutsRecsMajorNoAsm default hFn stBound recBlkAddr recC recMs &&
    allMutsRecsMajorOk default hFn stBound recBlkAddr recC true recMs &&
    -- 2. Unregistered / rogue multi-recr block fails closed
    !allMutsRecsMajorNoAsm default hFn stBase recBlkAddr recC recMs &&
    !allMutsRecsMajorNoAsm default hFn stBound rogueBlkAddr recC recMs &&
    !allMutsRecsMajorOk default hFn stBase recBlkAddr recC true recMs &&
    !allMutsRecsMajorOk default hFn stBound rogueBlkAddr recC true recMs &&
    -- 3. Unpromoted assumed owner with assumed rec block fails closed when `checkAssumed = true`
    !allMutsRecsMajorOk default hFn stAssumedRecAndOwner recBlkAddr recC true recMs &&
    -- 4. Promoted owner (`nestedIPrj` owned) passes when `checkAssumed = true`
    allMutsRecsMajorOk default hFn stPromotedOwner recBlkAddr recC true recMs
  )
  LSpec.itCheck "IX-10: constructor cidx must equal 0-based position in ind.ctors" (fun () =>
    let hFn := mkTestHash 19 23
    let blkAddr : Addr64 := { lo := { w0 := 601, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
    let mkCtor (cidx : Nat) : WCtor :=
      { isUnsafe := false, lvls := 0, cidx, params := 0, fields := 0,
        listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }
    let c0 := mkCtor 0
    let c1 := mkCtor 1
    let c2 := mkCtor 2
    -- Valid `.muts` inductive block (no inline `.recr`, which `convertMutsIndBlock` /
    -- `buildAssumedMutsIndCis` reject via `mutsHasRecr`).
    let mkBlk (ctors : List WCtor) : WConstant × List WMutConst :=
      let ind : WInd :=
        { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors }
      let ms : List WMutConst := [.indc ind]
      ({ info := .muts ms, sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }, ms)
    let (goodC, goodMs) := mkBlk [c0, c1]
    let (badStartC, badStartMs) := mkBlk [c1]
    let (badGapC, badGapMs) := mkBlk [c0, c2]
    let (badDupC, badDupMs) := mkBlk [c0, c0]
    let st : LoadedEnv := default
    (convertMutsIndBlock default hFn st none blkAddr goodC goodMs).isSome &&
    (buildAssumedMutsIndCis default hFn st blkAddr goodC goodMs .empty).isSome &&
    (convertMutsIndBlock default hFn st none blkAddr badStartC badStartMs).isNone &&
    (buildAssumedMutsIndCis default hFn st blkAddr badStartC badStartMs .empty).isNone &&
    (convertMutsIndBlock default hFn st none blkAddr badGapC badGapMs).isNone &&
    (buildAssumedMutsIndCis default hFn st blkAddr badGapC badGapMs .empty).isNone &&
    (convertMutsIndBlock default hFn st none blkAddr badDupC badDupMs).isNone &&
    (buildAssumedMutsIndCis default hFn st blkAddr badDupC badDupMs .empty).isNone
  )
  LSpec.itCheck "planDeclCisFinal inductive installer negative controls (Gate G5 & #645)" (fun () =>
    let fooK : Key .anon := .id (addressOfWords 701 0 0 0 0 0 0 0)
    let fooMkK : Key .anon := .id (addressOfWords 702 0 0 0 0 0 0 0)
    let fooRecK : Key .anon := .id (addressOfWords 703 0 0 0 0 0 0 0)
    let u0 : Level := .param 0
    let v1 : Level := .param 1
    let fooTy : Ix.Kernel.Expr .anon := .forallE (.sort u0) (.sort u0) default
    let fooApp0 : Ix.Kernel.Expr .anon := .app (.const fooK [u0]) (.bvar 0)
    let fooApp1 : Ix.Kernel.Expr .anon := .app (.const fooK [u0]) (.bvar 1)
    let fooMkTy : Ix.Kernel.Expr .anon := .forallE (.sort u0) (.forallE (.bvar 0) fooApp1 default) default
    let mkFooRec (large : Bool) : ConstantInfo .anon :=
      let rlps := if large then [1, 0] else [0]
      let mlvl := if large then v1 else .zero
      let motTy : Ix.Kernel.Expr .anon := .forallE fooApp0 (.sort mlvl) default
      let mkApp : Ix.Kernel.Expr .anon := .app (.app (.const fooMkK [u0]) (.bvar 2)) (.bvar 0)
      let minTy : Ix.Kernel.Expr .anon := .forallE (.bvar 1) (.app (.bvar 1) mkApp) default
      let recTy : Ix.Kernel.Expr .anon :=
        .forallE (.sort u0) (.forallE motTy (.forallE minTy (.forallE (.app (.const fooK [u0]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)) default) default) default) default
      let rhs : Ix.Kernel.Expr .anon :=
        .lam (.sort u0) (.lam motTy (.lam minTy (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)) default) default) default) default
      .recInfo ⟨fooRecK, rlps, recTy⟩ 3 3 [{ ctor := fooMkK, nfields := 1, ctorParams := 0, fire := .inert, rhs := rhs }]
    let fooSmall : Declaration .anon :=
      .indDecl [.indInfo ⟨fooK, [0], fooTy⟩ {}, .ctorInfo ⟨fooMkK, [0], fooMkTy⟩ 1 1, mkFooRec false] 1
    let fooBig : Declaration .anon :=
      .indDecl [.indInfo ⟨fooK, [0], fooTy⟩ {}, .ctorInfo ⟨fooMkK, [0], fooMkTy⟩ 1 1, mkFooRec true] 1
    let acc0 : PlanAcc := { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
    let mcK : Key .anon := .id (addressOfWords 711 0 0 0 0 0 0 0)
    let moK : Key .anon := .id (addressOfWords 712 0 0 0 0 0 0 0)
    let mcR : Key .anon := .id (addressOfWords 713 0 0 0 0 0 0 0)
    let mcB : Key .anon := .id (addressOfWords 714 0 0 0 0 0 0 0)
    let moX : Key .anon := .id (addressOfWords 715 0 0 0 0 0 0 0)
    let mcRecK : Key .anon := .id (addressOfWords 716 0 0 0 0 0 0 0)
    let moRecK : Key .anon := .id (addressOfWords 717 0 0 0 0 0 0 0)
    let t1 : Ix.Kernel.Expr .anon := .sort (.succ .zero)
    let mcE : Ix.Kernel.Expr .anon := .const mcK []
    let moE : Ix.Kernel.Expr .anon := .const moK []
    let motC : Ix.Kernel.Expr .anon := .forallE mcE (.sort (.param 0)) default
    let motO : Ix.Kernel.Expr .anon := .forallE moE (.sort (.param 0)) default
    let minR : Ix.Kernel.Expr .anon := .app (.bvar 1) (.const mcR [])
    let minB : Ix.Kernel.Expr .anon := .app (.bvar 2) (.const mcB [])
    let minX : Ix.Kernel.Expr .anon := .app (.bvar 2) (.const moX [])
    let wrapPre (e : Ix.Kernel.Expr .anon) (isLam : Bool) : Ix.Kernel.Expr .anon :=
      if isLam then
        .lam motC (.lam motO (.lam minR (.lam minB (.lam minX e default) default) default) default) default
      else
        .forallE motC (.forallE motO (.forallE minR (.forallE minB (.forallE minX e default) default) default) default) default
    let mcRecTy := wrapPre (.forallE mcE (.app (.bvar 5) (.bvar 0)) default) false
    let moRecTy := wrapPre (.forallE moE (.app (.bvar 4) (.bvar 0)) default) false
    let selfCallR : Ix.Kernel.Expr .anon :=
      .app (.app (.app (.app (.app (.app (.const mcRecK [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.const mcR [])
    let mcHonestRec : ConstantInfo .anon :=
      .recInfo ⟨mcRecK, [0], mcRecTy⟩ 5 5
        [{ ctor := mcR, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 2) true },
         { ctor := mcB, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 1) true }]
    let mcForgedRec : ConstantInfo .anon :=
      .recInfo ⟨mcRecK, [0], mcRecTy⟩ 5 5
        [{ ctor := mcR, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre selfCallR true },
         { ctor := mcB, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 1) true }]
    let moRec : ConstantInfo .anon :=
      .recInfo ⟨moRecK, [0], moRecTy⟩ 5 5
        [{ ctor := moX, nfields := 0, ctorParams := 0, fire := .inert, rhs := wrapPre (.bvar 0) true }]
    let mcHonest : Declaration .anon :=
      .indDecl [.indInfo ⟨mcK, [], t1⟩ {}, .indInfo ⟨moK, [], t1⟩ {},
                .ctorInfo ⟨mcR, [], mcE⟩ 0 0, .ctorInfo ⟨mcB, [], mcE⟩ 0 0, .ctorInfo ⟨moX, [], moE⟩ 0 0,
                mcHonestRec, moRec] 0
    let mcForged : Declaration .anon :=
      .indDecl [.indInfo ⟨mcK, [], t1⟩ {}, .indInfo ⟨moK, [], t1⟩ {},
                .ctorInfo ⟨mcR, [], mcE⟩ 0 0, .ctorInfo ⟨mcB, [], mcE⟩ 0 0, .ctorInfo ⟨moX, [], moE⟩ 0 0,
                mcForgedRec, moRec] 0
    (planDeclCisFinal false acc0 fooSmall).isSome &&
    (planDeclCisFinal false acc0 fooBig).isNone &&
    (planDeclCisFinal false acc0 mcHonest).isSome &&
    (planDeclCisFinal false acc0 mcForged).isNone
  )

end ClaimVerifySection

def suite : LSpec.Spec := LSpec.describe "IxVMGuards" do
  Blake3LinearSection.suite
  WireSection.suite
  IxonWireSection.suite
  ClaimVerifySection.suite

end IxCCAiurTests.IxVMGuardsTests
