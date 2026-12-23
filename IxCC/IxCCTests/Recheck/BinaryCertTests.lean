import IxCC.Recheck.Proof.BinaryCert
import IxCC.Target.VerifyOnly

/-!
# Unified Binary Certificate (`E9 09` `[0x00, 0x06]`), `FpContract` & Verify-Only Gate Tests

Covers:
1. Standard-axiom verification (`#guard_msgs in #print axioms`) for
   `decode_encode_recheckBodyV1`, `recheckBodyV1_ct_verified_preserved`,
   `FpContract` injectivity / reserved-byte rejection, `encodeUnifiedV1_injective`,
   `decodeUnifiedBodyV1_bad_fpContract`, `admitClosure_sound`,
   `admitClosure_rejects_violation`, and `admitBinaryCert_*`.
2. `Recheck` body (`encodeRecheckBodyV1` / `decodeRecheckBodyV1`) round-trips
   inside `UnifiedBinaryCertV1` (`PayloadKind.recheckCert`), including multi-function,
   `ctVerified`, `TargetClass`, large `CompactNat` boundary values, and `Recheck.Cert` interop.
3. `FpContract` (`0x00` `noHwFp`, `0x01` `ieeeRne1f80Det`, `>= 0x02` fail-closed)
   round-trips & negative checks, plus rejection of the retired 20-byte FNV-1a
   top-level header (`bytes[4] ∈ {0x00, 0x01}`).
4. Fail-closed negative controls on both `decodeUnifiedV1` and `decodeRecheckBodyV1`.
5. `VerifyOnly.admitClosure` & `admitBinaryCert` positive admission and fail-closed
   rejection on `wasm32` / `wasm64`.
-/

set_option autoImplicit false

namespace IxCCTests.Recheck.BinaryCertTests

open IxCC.Recheck
open IxCC.Recheck.BinaryCert
open IxCC.Target.VerifyOnly

/-! ## 1. Standard-axiom fences -/

/-- info: 'IxCC.Recheck.BinaryCert.decode_encode_recheckBodyV1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decode_encode_recheckBodyV1

/-- info: 'IxCC.Recheck.BinaryCert.recheckBodyV1_ct_verified_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.recheckBodyV1_ct_verified_preserved

/-- info: 'IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_truncated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_truncated

/-- info: 'IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_bad_targetClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_bad_targetClass

/-- info: 'IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_trailing

/-- info: 'IxCC.Recheck.BinaryCert.FpContract.toUInt8_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.FpContract.toUInt8_injective

/-- info: 'IxCC.Recheck.BinaryCert.FpContract.ofUInt8?_none_of_ge_two' does not depend on any axioms -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.FpContract.ofUInt8?_none_of_ge_two

/-- info: 'IxCC.Recheck.BinaryCert.decodeUnifiedBodyV1_bad_fpContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeUnifiedBodyV1_bad_fpContract

/-- info: 'IxCC.Recheck.BinaryCert.encodeUnifiedV1_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.encodeUnifiedV1_injective

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitClosure_sound

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_rejects_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitClosure_rejects_violation

/--
info: 'IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_records_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeRecheckBodyV1_records_consistent

/-- info: 'IxCC.Recheck.BinaryCert.toCertBackHalf_rejects_mismatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.toCertBackHalf_rejects_mismatch

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_nodup_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitClosure_nodup_ids

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_rejects_duplicate_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitClosure_rejects_duplicate_id

/-- info: 'IxCC.X86.Ct.checkInvariantsE_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.X86.Ct.checkInvariantsE_ok_iff

/--
info: 'IxCC.Recheck.BinaryCert.validateFuncCt_ok_implies_checkInvariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.validateFuncCt_ok_implies_checkInvariants

/-- info: 'IxCC.Recheck.BinaryCert.validateBinaryCertCt_ok_implies_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.validateBinaryCertCt_ok_implies_ct

/-- info: 'IxCC.Target.VerifyOnly.admitBinaryCert_verifyOnly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitBinaryCert_verifyOnly_sound

/--
info: 'IxCC.Target.VerifyOnly.admitBinaryCert_rejects_secret_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitBinaryCert_rejects_secret_closure

/--
info: 'IxCC.Target.VerifyOnly.admitBinaryCert_verifyOnly_requires_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitBinaryCert_verifyOnly_requires_closure

/-- info: 'IxCC.Target.VerifyOnly.admitBinaryCert_native_ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitBinaryCert_native_ct_sound

/-! ## 2. Fixtures for `E9 09` binary certificates -/

private def sampleAlloc0 : IxCC.Xv.Alloc.Output :=
  { numSlots := 3
    blocks := [
      { locs := [[.reg .rax, .reg .rdi], [.slot 0, .reg .rsi], [.reg .r12, .inArg 0, .outArg 1]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.slot 0) (.reg .rdi)), (2, .move (.reg .rax) (.slot 0))]
        cert := [(.reg .rdi, [0, 1]), (.slot 0, [2]), (.reg .r12, [3, 4])] },
      { locs := [[.reg .rcx, .reg .rdx], [.slot 1, .slot 2]]
        termLocs := [.reg .rcx, .reg .rdx]
        edits := [(1, .move (.reg .rcx) (.slot 1))]
        cert := [(.slot 1, [5]), (.slot 2, [6])] }
    ] }

private def sampleAlloc1 : IxCC.Xv.Alloc.Output :=
  { numSlots := 2
    blocks := [
      { locs := [[.reg .r8, .reg .r9], [.reg .r10, .slot 0], [.reg .r11, .reg .r13]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.slot 0) (.reg .r8)), (1, .move (.reg .r14) (.slot 1))]
        cert := [(.reg .r8, [10, 11]), (.reg .r9, [12]), (.slot 0, [13])] }
    ] }

private def sampleFrame0 : IxCC.Xv.Stacking.FrameLayout :=
  { size := 48
    slotOff := [8, 16, 24]
    saveOff := [(.rbx, 32), (.r12, 40)]
    outArgs := 1 }

private def sampleFrame1 : IxCC.Xv.Stacking.FrameLayout :=
  { size := 32
    slotOff := [0, 8]
    saveOff := [(.r13, 16), (.r14, 24)]
    outArgs := 0 }

private def sampleRecheckCert : Cert :=
  { alloc := [sampleAlloc0, sampleAlloc1]
    frames := [sampleFrame0, sampleFrame1]
    order := [[0, 1], [2, 3, 4]]
    allowRbp := true }

private def sampleBinaryCertNative : BinaryCert :=
  BinaryCert.ofCert sampleRecheckCert .native true

private def sampleBinaryCertVerifyOnly : BinaryCert :=
  { targetClass := .verifyOnly
    ctVerified := false
    allowRbp := false
    functions := [
      { funId := 0, alloc := some sampleAlloc0, frame := some sampleFrame0, allowRbp := false, ctVerified := false },
      { funId := 1, alloc := some sampleAlloc1, frame := none, allowRbp := false, ctVerified := true },
      { funId := 2, alloc := none, frame := some sampleFrame1, allowRbp := false, ctVerified := false },
      { funId := 3, alloc := none, frame := none, allowRbp := false, ctVerified := false }
    ]
    order := [[0, 253], [70000, 5000000000]] }

/-! ## 3. Positive unified `E9 09` & `Recheck` body round-trip, `FpContract`, metadata -/

private def testCoreRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure "binary-cert-test-core-v1".toUTF8

private def testPropClaim : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure "binary-cert-test-prop-v1".toUTF8

private def wrapRecheckUnified (inner : ByteArray) (ctVerified : Bool := false)
    (fpContract : FpContract := .noHwFp) : ByteArray :=
  encodeUnifiedV1 {
    kind := .recheckCert
    payload := {
      coreB2m16Root := testCoreRoot
      publicPropertyClaim := testPropClaim
      isaFeatureMask := 0x07
      ctVerified
      fpContract
      bounds := { maxStackBytes := 65536, seccompEnabled := true, allowedSyscallMask := 0x0B }
      privateComm? := none
      innerPayload := inner
    }
  }

private def encodedNativeBody : ByteArray := encodeRecheckBodyV1 sampleBinaryCertNative
private def encodedVerifyOnlyBody : ByteArray := encodeRecheckBodyV1 sampleBinaryCertVerifyOnly
private def encodedNative : ByteArray := wrapRecheckUnified encodedNativeBody (ctVerified := true)
private def encodedVerifyOnly : ByteArray := wrapRecheckUnified encodedVerifyOnlyBody (ctVerified := false)

-- Exact Ix 0.6 TagN(4) E9 09 magic + IxVersion 00 06 + PayloadKind.recheckCert (0x01)
#guard encodedNative.size >= unifiedHeaderSizeV1
#guard encodedNative.data[0]! == 0xE9
#guard encodedNative.data[1]! == 0x09
#guard encodedNative.data[2]! == 0x00
#guard encodedNative.data[3]! == 0x06
#guard encodedNative.data[4]! == 0x01

-- Exact lossless round-trip for native & verify-only bodies (including 1/2/4/8-byte CompactNat tiers)
#guard (decodeRecheckBodyV1 encodedNativeBody).toOption == some sampleBinaryCertNative
#guard (decodeRecheckBodyV1 encodedVerifyOnlyBody).toOption == some sampleBinaryCertVerifyOnly
#guard (decodeRecheckBodyV1 (encodeRecheckBodyV1 {})).toOption == some {}

-- Exact lossless round-trip for unified envelope with both FpContract values
#guard match decodeUnifiedV1 (wrapRecheckUnified encodedNativeBody true .noHwFp) with
  | .ok u =>
      u.kind == .recheckCert &&
      u.payload.fpContract == .noHwFp &&
      (decodeRecheckBodyV1 u.payload.innerPayload).toOption == some sampleBinaryCertNative
  | .error _ => false
#guard match decodeUnifiedV1 (wrapRecheckUnified encodedNativeBody true .ieeeRne1f80Det) with
  | .ok u =>
      u.kind == .recheckCert &&
      u.payload.fpContract == .ieeeRne1f80Det &&
      u.payload.ctVerified == true &&
      (decodeRecheckBodyV1 u.payload.innerPayload).toOption == some sampleBinaryCertNative
  | .error _ => false

-- ctVerified & targetClass metadata preserved identically
#guard match decodeRecheckBodyV1 encodedNativeBody with
  | .ok bc => bc.ctVerified == true && bc.targetClass == .native && bc.targetClass.toString == "native"
  | .error _ => false
#guard match decodeRecheckBodyV1 encodedVerifyOnlyBody with
  | .ok bc =>
      bc.ctVerified == false &&
      bc.targetClass == .verifyOnly &&
      bc.targetClass.toString == "verify-only" &&
      bc.functions.map (·.ctVerified) == [false, true, false, false]
  | .error _ => false

-- Back-half slice interop with `Recheck.Cert`
#guard match sampleBinaryCertNative.toCertBackHalf with
  | .ok projected =>
      projected.alloc == sampleRecheckCert.alloc &&
      projected.frames == sampleRecheckCert.frames &&
      projected.order == sampleRecheckCert.order &&
      projected.allowRbp == sampleRecheckCert.allowRbp
  | .error _ => false

-- Mismatched alloc/frame presence fails closed in `toCertBackHalf` (no silent `filterMap` shift)
#guard sampleBinaryCertVerifyOnly.toCertBackHalf.isOk == false

/-! ## 4. Fail-closed negative controls (≥15) -/

private def setByteAt (bytes : ByteArray) (idx : Nat) (b : UInt8) : ByteArray :=
  ByteArray.mk (bytes.data.set! idx b)

private def slicePrefix (bytes : ByteArray) (n : Nat) : ByteArray :=
  ByteArray.mk (bytes.data.extract 0 n)

private def rewrapUnifiedBody (kindByte : UInt8) (body : ByteArray) : ByteArray :=
  let digest := IxCC.Crypto.B2M16.AddressV1.b2m16Pure body
  let hdr0 := (appendBytes magicTag4 ixVersion).push kindByte
  let hdr1 := putNatLE 8 hdr0 body.size
  appendBytes (appendBytes hdr1 digest.hash) body

-- (1) Empty byte stream
#guard (decodeUnifiedV1 ByteArray.empty).isOk == false
#guard (decodeRecheckBodyV1 ByteArray.empty).isOk == false

-- (2) Truncated 77-byte unified header (1, 3, 4, 19, 76 bytes)
#guard (decodeUnifiedV1 (slicePrefix encodedNative 1)).isOk == false
#guard (decodeUnifiedV1 (slicePrefix encodedNative 3)).isOk == false
#guard (decodeUnifiedV1 (slicePrefix encodedNative 4)).isOk == false
#guard (decodeUnifiedV1 (slicePrefix encodedNative 19)).isOk == false
#guard (decodeUnifiedV1 (slicePrefix encodedNative 76)).isOk == false

-- (3) Bad magic bytes (E8 09 and E9 08)
#guard (decodeUnifiedV1 (setByteAt encodedNative 0 0xE8)).isOk == false
#guard (decodeUnifiedV1 (setByteAt encodedNative 1 0x08)).isOk == false

-- (4) Bad IxVersion bytes (02 06, 00 01, 01 00, 00 05, 00 07)
#guard (decodeUnifiedV1 (setByteAt encodedNative 2 0x02)).isOk == false
#guard (decodeUnifiedV1 (setByteAt encodedNative 3 0x01)).isOk == false
#guard (decodeUnifiedV1 (setByteAt (setByteAt encodedNative 2 0x01) 3 0x00)).isOk == false
#guard (decodeUnifiedV1 (setByteAt encodedNative 3 0x05)).isOk == false
#guard (decodeUnifiedV1 (setByteAt encodedNative 3 0x07)).isOk == false

-- (5) Retired 20-byte FNV-1a top-level format rejected (no collision at bytes[4] = 0x00 / 0x01)
private def fakeLegacy20Byte (tcByte : UInt8) : ByteArray :=
  let body := encodeRecheckBodyV1 { targetClass := if tcByte == 0 then .native else .verifyOnly }
  let hdr := putNatLE 8 (putNatLE 8 (appendBytes magicTag4 ixVersion) body.size) 0
  appendBytes hdr body

#guard (decodeUnifiedV1 (fakeLegacy20Byte 0x00)).isOk == false
#guard (decodeUnifiedV1 (fakeLegacy20Byte 0x01)).isOk == false

-- (6) Truncated payload & trailing extra byte
#guard (decodeUnifiedV1 (slicePrefix encodedNative (encodedNative.size - 1))).isOk == false
#guard (decodeUnifiedV1 (encodedNative.push 0x00)).isOk == false
#guard (decodeRecheckBodyV1 (slicePrefix encodedNativeBody (encodedNativeBody.size - 1))).isOk == false
#guard (decodeRecheckBodyV1 (encodedNativeBody.push 0x00)).isOk == false

-- (7) Corrupted payload byte and corrupted B2M16 digest byte
#guard (decodeUnifiedV1 (setByteAt encodedNative unifiedHeaderSizeV1
  (encodedNative.data[unifiedHeaderSizeV1]! ^^^ 0x01))).isOk == false
#guard (decodeUnifiedV1 (setByteAt encodedNative 13 (encodedNative.data[13]! ^^^ 0xFF))).isOk == false

-- (8) Invalid FpContract (>= 0x02) rejected even with valid recomputed B2M16 digest!
-- Body offset of fpContract: 64 (core) + 64 (prop) + 8 (isa) + 1 (ct) = 137.
#guard FpContract.ofUInt8? 0x00 == some .noHwFp
#guard FpContract.ofUInt8? 0x01 == some .ieeeRne1f80Det
#guard FpContract.ofUInt8? 0x02 == none
#guard FpContract.ofUInt8? 0x03 == none
#guard FpContract.ofUInt8? 0x7F == none
#guard FpContract.ofUInt8? 0xFF == none
#guard
  let baseBody := encodeUnifiedBodyV1 {
    coreB2m16Root := testCoreRoot
    publicPropertyClaim := testPropClaim
    innerPayload := encodedNativeBody
  }
  [0x02, 0x03, 0x7F, 0xFF].all fun badFp =>
    let tampered := setByteAt baseBody 137 badFp
    !(decodeUnifiedBodyV1 .recheckCert tampered).isOk &&
    !(decodeUnifiedV1 (rewrapUnifiedBody 0x01 tampered)).isOk

-- (9) Corrupted per-function record length inside recheck body
#guard
  -- Offset 11 inside body is the first byte of record 0's 8-byte `recordByteLen`
  -- (0: targetClass, 1: ctVerified, 2: allowRbp, 3..11: funcCount u64, 11..19: recLen u64)
  let badBody := setByteAt encodedNativeBody 11 (encodedNativeBody.data[11]! + 1)
  (decodeRecheckBodyV1 badBody).isOk == false

-- (10) Invalid targetClass tag (0x02) and invalid Bool tag (0x02) in recheck body
#guard (decodeRecheckBodyV1 (setByteAt encodedNativeBody 0 0x02)).isOk == false
#guard (decodeRecheckBodyV1 (setByteAt encodedNativeBody 1 0x02)).isOk == false

-- (11) Non-canonical 16-bit CompactNat ([0xFD, 0x05, 0x00])
#guard (getCompactNat (ByteArray.mk #[0xFD, 0x05, 0x00]) 0).isOk == false

-- (12) Excessive alloc numSlots (> maxAllocSlots = 4096) rejected
#guard
  let badCert : BinaryCert :=
    { functions := [{ funId := 0, alloc := some { numSlots := 4097, blocks := [] },
                      frame := none, allowRbp := false, ctVerified := false }] }
  (decodeRecheckBodyV1 (encodeRecheckBodyV1 badCert)).isOk == false

-- (13) Excessive `Loc` slot / inArg / outArg indices (>= maxAllocSlots) rejected
#guard (getLoc (putLoc ByteArray.empty (.slot maxAllocSlots)) 0).isOk == false
#guard (getLoc (putLoc ByteArray.empty (.inArg maxAllocSlots)) 0).isOk == false
#guard (getLoc (putLoc ByteArray.empty (.outArg maxAllocSlots)) 0).isOk == false

-- (14) Excessive `FrameLayout` size / offsets / outArgs rejected
#guard
  let badFrame : IxCC.Xv.Stacking.FrameLayout :=
    { size := maxFrameSize + 1, slotOff := [], saveOff := [], outArgs := 0 }
  (getFrameLayout (putFrameLayout ByteArray.empty badFrame) 0).isOk == false
#guard
  let badFrameOff : IxCC.Xv.Stacking.FrameLayout :=
    { size := 64, slotOff := [maxFrameSize + 1], saveOff := [], outArgs := 0 }
  (getFrameLayout (putFrameLayout ByteArray.empty badFrameOff) 0).isOk == false
#guard
  let badFrameOut : IxCC.Xv.Stacking.FrameLayout :=
    { size := 64, slotOff := [], saveOff := [], outArgs := maxAllocSlots + 1 }
  (getFrameLayout (putFrameLayout ByteArray.empty badFrameOut) 0).isOk == false

-- (15) Non-contiguous `funId` rejected by `decodeRecheckBodyV1`
#guard
  let badGap : BinaryCert :=
    { functions := [
        { funId := 0, alloc := none, frame := none, allowRbp := false, ctVerified := false },
        { funId := 2, alloc := none, frame := none, allowRbp := false, ctVerified := false }
      ] }
  (decodeRecheckBodyV1 (encodeRecheckBodyV1 badGap)).isOk == false

-- (16) Per-record `allowRbp` mismatch rejected by `decodeRecheckBodyV1`
#guard
  let badRbp : BinaryCert :=
    { allowRbp := false
      functions := [
        { funId := 0, alloc := none, frame := none, allowRbp := true, ctVerified := false }
      ] }
  (decodeRecheckBodyV1 (encodeRecheckBodyV1 badRbp)).isOk == false

-- (17) Per-record `ctVerified = false` under header `ctVerified = true` rejected
#guard
  let badCt : BinaryCert :=
    { ctVerified := true
      functions := [
        { funId := 0, alloc := none, frame := none, allowRbp := false, ctVerified := false }
      ] }
  (decodeRecheckBodyV1 (encodeRecheckBodyV1 badCt)).isOk == false

-- (18) Sliced record boundary prevents reading past `recLen` into following bytes
#guard
  let r : FuncCertRecord :=
    { funId := 0, alloc := none, frame := none, allowRbp := false, ctVerified := false }
  let body := putFuncRecordBody ByteArray.empty r
  -- Claim recLen = 2 (shorter than actual body length 5) with full bytes still trailing
  let crafted := appendBytes (putNatLE 8 ByteArray.empty 2) body
  (getFuncRecord crafted 0).isOk == false

/-! ## 5. `VerifyOnlyTarget` (`wasm32` / `wasm64`) fail-closed closure gate -/

private def pureVerifierEnv : ClosureEnv :=
  { decls := [
      { id := 1, name := "Ixon.decodeClaim", referencedTypes := ["ByteArray", "UInt64"], callees := [2, 3] },
      { id := 2, name := "CertiFRI.verify", referencedTypes := ["Array", "Nat"], callees := [3, 4] },
      { id := 3, name := "BlackQuartz.verify", referencedTypes := ["ByteArray", "Bool"], callees := [4] },
      { id := 4, name := "Poseidon.hashPublic", referencedTypes := ["UInt64"], callees := [] }
    ] }

-- Pure verifier closures admitted on both wasm32 and wasm64
#guard (admitClosure .wasm32 pureVerifierEnv [1]).isOk == true
#guard (admitClosure .wasm64 pureVerifierEnv [1, 2, 3]).isOk == true
#guard VerifyOnlyTarget.wasm32.targetClass == .verifyOnly
#guard VerifyOnlyTarget.wasm64.targetClass == .verifyOnly

private def isVerifyOnlyViolation (res : Except VerifyOnlyError ClosureCert)
    (expectedKind : ViolationKind) : Bool :=
  match res with
  | .error e => e.code == "wasm.verify_only_violation" && e.kind == expectedKind
  | .ok _ => false

-- (A) Direct `@[constant_time]` root rejected
private def envDirectCt : ClosureEnv :=
  { decls := [
      { id := 10, name := "Crypto.ctEq", isConstantTime := true, callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envDirectCt [10]) .constantTimeAttr
#guard isVerifyOnlyViolation (admitClosure .wasm64 envDirectCt [10]) .constantTimeAttr

-- (B) Transitive 3-hop `@[constant_time]` helper rejected
private def envTransitiveCt : ClosureEnv :=
  { decls := [
      { id := 1, name := "Verifier.entry", callees := [2] },
      { id := 2, name := "Verifier.step", callees := [3] },
      { id := 3, name := "Verifier.leaf", callees := [4] },
      { id := 4, name := "Crypto.ctSwap", isConstantTime := true, callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envTransitiveCt [1]) .constantTimeAttr

-- (C) Direct `Secret` / `SecretBuf` parameter or constructor rejected (by type name & by flag)
private def envDirectSecretName : ClosureEnv :=
  { decls := [
      { id := 20, name := "Key.derive", referencedTypes := ["IxCC.SecretBuf", "UInt64"], callees := [] }
    ] }
private def envDirectSecretFlag : ClosureEnv :=
  { decls := [
      { id := 21, name := "Key.wrap", usesSecretType := true, callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envDirectSecretName [20]) .secretType
#guard isVerifyOnlyViolation (admitClosure .wasm64 envDirectSecretFlag [21]) .secretType

-- (D) Transitive `Secret` helper rejected
private def envTransitiveSecret : ClosureEnv :=
  { decls := [
      { id := 1, name := "CertiFRI.badVerify", callees := [2] },
      { id := 2, name := "Helper.unmask", referencedTypes := ["Secret"], callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm64 envTransitiveSecret [1]) .secretType

-- (E) Direct & transitive secret-key entry rejected
private def envSecretKeyEntry : ClosureEnv :=
  { decls := [
      { id := 1, name := "App.verifyWrapper", callees := [2] },
      { id := 2, name := "BlackQuartz.signWithSecretKey", isSecretKeyEntry := true, callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envSecretKeyEntry [2]) .secretKeyEntry
#guard isVerifyOnlyViolation (admitClosure .wasm64 envSecretKeyEntry [1]) .secretKeyEntry

-- (F) Unresolved callee inside transitive closure fails closed
private def envUnresolved : ClosureEnv :=
  { decls := [
      { id := 1, name := "Verifier.entry", callees := [999] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envUnresolved [1]) .unresolvedDecl

-- (G) Cyclic call graph with hidden `@[constant_time]` node terminates & rejects
private def envCyclicCt : ClosureEnv :=
  { decls := [
      { id := 1, name := "Loop.a", callees := [2] },
      { id := 2, name := "Loop.b", callees := [1, 3] },
      { id := 3, name := "Loop.secret", isConstantTime := true, callees := [1] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envCyclicCt [1]) .constantTimeAttr

-- (H) Pure cyclic verifier graph terminates & admits
private def envCyclicClean : ClosureEnv :=
  { decls := [
      { id := 1, name := "Ixon.parseNode", referencedTypes := ["Array UInt64", "Option (ByteArray)"], callees := [2] },
      { id := 2, name := "Ixon.parseList", referencedTypes := ["Prod Nat Bool"], callees := [1] }
    ] }
#guard (admitClosure .wasm64 envCyclicClean [1]).isOk == true

-- (I) Applied `Secret` / `SecretBuf` type expressions cannot bypass `isSecretTypeName`
#guard isSecretTypeName "Secret UInt64" == true
#guard isSecretTypeName "Array (Secret UInt8)" == true
#guard isSecretTypeName "IxCC.SecretBuf 32" == true
#guard isSecretTypeName "Option (Prod UInt64 IxCC.Secret)" == true
#guard isSecretTypeName "Array UInt64" == false
#guard isSecretTypeName "SecretKeyMetadata" == false

private def envAppliedSecret : ClosureEnv :=
  { decls := [
      { id := 1, name := "Verifier.entry", callees := [2] },
      { id := 2, name := "Helper.leaky", referencedTypes := ["Array (Secret UInt8)"], callees := [] }
    ] }
private def envAppliedSecretBuf : ClosureEnv :=
  { decls := [
      { id := 1, name := "Key.buf", referencedTypes := ["IxCC.SecretBuf 32"], callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envAppliedSecret [1]) .secretType
#guard isVerifyOnlyViolation (admitClosure .wasm64 envAppliedSecretBuf [1]) .secretType

-- (J) Duplicate `d.id` in `ClosureEnv.decls` (clean entry shadowing secret entry) fails closed
private def envDuplicateId : ClosureEnv :=
  { decls := [
      { id := 1, name := "Verifier.cleanDecoy", callees := [] },
      { id := 1, name := "Crypto.hiddenSecret", isConstantTime := true, usesSecretType := true, callees := [] }
    ] }
#guard isVerifyOnlyViolation (admitClosure .wasm32 envDuplicateId [1]) .duplicateDeclId
#guard isVerifyOnlyViolation (admitClosure .wasm64 envDuplicateId [1]) .duplicateDeclId

/-! ## 6. Unified `BinaryCert` (`E9 09` `[0x00, 0x06]`) + `X86.Ct.checkInvariants` + `VerifyOnly` gate -/

private def sampleCtPolicy : IxCC.X86.Ct.CtPolicy := {}
private def sampleCtBase : IxCC.X86.Word := 0x400000
-- Single x86-64 `ret` instruction (`0xC3`), trivially constant-time with empty-policy entry state.
private def sampleCtRetBytes : ByteArray := ByteArray.mk #[0xC3]
private def sampleCtRetInv : IxCC.X86.Ct.InvMap :=
  [(0, IxCC.X86.Ct.AbsState.ofPolicy sampleCtPolicy)]

#guard IxCC.X86.Ct.checkInvariants sampleCtRetBytes sampleCtBase 0 sampleCtPolicy sampleCtRetInv == true

private def sampleCtArt0 : CtArtifact :=
  { funId := 0
    text := sampleCtRetBytes
    textBase := sampleCtBase
    entryOff := 0
    policy := sampleCtPolicy
    invariants := sampleCtRetInv }

private def sampleCtArt1 : CtArtifact := { sampleCtArt0 with funId := 1 }

private def sampleCtArtBad : CtArtifact :=
  { sampleCtArt0 with invariants := [] }

private def verifyOnlyCleanCert : BinaryCert :=
  { targetClass := .verifyOnly
    ctVerified := false
    allowRbp := false
    functions := [
      { funId := 0, alloc := some sampleAlloc0, frame := some sampleFrame0,
        allowRbp := false, ctVerified := false }
    ]
    order := [[0]] }

private def verifyOnlyCtFlagCert : BinaryCert :=
  { targetClass := .verifyOnly
    ctVerified := false
    allowRbp := false
    functions := [
      { funId := 0, alloc := some sampleAlloc0, frame := some sampleFrame0,
        allowRbp := false, ctVerified := true }
    ]
    order := [[0]] }

-- Native `E9 09` cert with `ctVerified = true` passes iff matching valid `X86.Ct.checkInvariants` artifacts exist
#guard match admitBinaryCert encodedNative [sampleCtArt0, sampleCtArt1] none with
  | .ok (bc, none) => bc == sampleBinaryCertNative
  | _ => false
#guard (admitBinaryCert encodedNative [] none).isOk == false
#guard (admitBinaryCert encodedNative [sampleCtArt0] none).isOk == false
#guard (admitBinaryCert encodedNative [sampleCtArtBad, sampleCtArt1] none).isOk == false

-- Verify-only `E9 09` cert with `ctVerified = false` and pure verifier closure admits on wasm32/wasm64
private def encodedVerifyOnlyClean : ByteArray :=
  wrapRecheckUnified (encodeRecheckBodyV1 verifyOnlyCleanCert) (ctVerified := false)
#guard match admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm32, pureVerifierEnv, [1])) with
  | .ok (bc, some cert) => bc == verifyOnlyCleanCert && cert.target == .wasm32
  | _ => false
#guard match admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm64, pureVerifierEnv, [1, 2])) with
  | .ok (bc, some cert) => bc == verifyOnlyCleanCert && cert.target == .wasm64
  | _ => false

-- Verify-only `E9 09` cert missing closure metadata fails closed
#guard (admitBinaryCert encodedVerifyOnlyClean [] none).isOk == false

-- Verify-only `E9 09` cert carrying `ctVerified = true` fails closed even with valid CT proof
#guard (admitBinaryCert (wrapRecheckUnified (encodeRecheckBodyV1 verifyOnlyCtFlagCert) (ctVerified := false))
  [sampleCtArt0] (some (.wasm32, pureVerifierEnv, [1]))).isOk == false

-- Envelope vs inner body `ctVerified` mismatch fails closed
#guard (admitBinaryCert (wrapRecheckUnified encodedNativeBody (ctVerified := false))
  [sampleCtArt0, sampleCtArt1] none).isOk == false

-- Non-`recheckCert` unified discriminator (`0x02`) fails closed in `admitBinaryCert`
#guard (admitBinaryCert (encodeUnifiedV1 {
  kind := .transparentPqArg
  payload := {
    coreB2m16Root := testCoreRoot
    publicPropertyClaim := testPropClaim
    innerPayload := ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]
  }
}) [] none).isOk == false

-- Verify-only `E9 09` cert with secret-bearing / CT / secret-key / unresolved / duplicate closures rejected
private def errStartsWithVerifyOnly (res : Except String (BinaryCert × Option ClosureCert)) : Bool :=
  match res with
  | .error msg => msg.startsWith "wasm.verify_only_violation"
  | .ok _ => false

#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm32, envDirectCt, [10])))
#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm32, envTransitiveCt, [1])))
#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm64, envDirectSecretName, [20])))
#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm64, envTransitiveSecret, [1])))
#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm32, envSecretKeyEntry, [1])))
#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm32, envUnresolved, [1])))
#guard errStartsWithVerifyOnly (admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm64, envDuplicateId, [1])))
-- Native-tagged cert routed through verify-only target with secret closure also fails closed
#guard errStartsWithVerifyOnly (admitBinaryCert encodedNative [sampleCtArt0, sampleCtArt1]
  (some (.wasm32, envTransitiveSecret, [1])))

end IxCCTests.Recheck.BinaryCertTests
