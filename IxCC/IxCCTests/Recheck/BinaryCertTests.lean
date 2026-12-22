import IxCC.Recheck.Proof.BinaryCert
import IxCC.Target.VerifyOnly

/-!
# Streamed Binary Certificate (`E9 09`) & Verify-Only Gate Tests

Covers:
1. Standard-axiom verification (`#guard_msgs in #print axioms`) for
   `decode_encode_binaryCert`, `binaryCert_ct_verified_preserved`,
   fail-closed rejection theorems, `admitClosure_sound`, and
   `admitClosure_rejects_violation`.
2. `E9 09` binary certificate round-trip (multi-function, `ctVerified`,
   `TargetClass`, large `CompactNat` boundary values, `Recheck.Cert` interop).
3. Fail-closed negative controls (≥10): empty stream, truncated header,
   bad magic (`E8 09`, `E9 08`), bad version (`01 01`, `02 00`), truncated
   payload, corrupted payload byte (checksum mismatch), corrupted header
   checksum, trailing extra byte, corrupted per-function record length,
   non-canonical `CompactNat`, invalid tag bytes, and `numSlots > maxAllocSlots`.
4. `VerifyOnly.admitClosure` positive admission for pure verifier closures
   (`CertiFRI`, `BlackQuartz.verify`, `Ixon`) on `wasm32` & `wasm64`, and
   100% fail-closed rejection (`wasm.verify_only_violation`) on direct &
   transitive `@[constant_time]`, `Secret`/`SecretBuf`, secret-key entries,
   unresolved callees, and cyclic call graphs containing a secret node.
-/

set_option autoImplicit false

namespace IxCCTests.Recheck.BinaryCertTests

open IxCC.Recheck
open IxCC.Recheck.BinaryCert
open IxCC.Target.VerifyOnly

/-! ## 1. Standard-axiom fences -/

/-- info: 'IxCC.Recheck.BinaryCert.decode_encode_binaryCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decode_encode_binaryCert

/-- info: 'IxCC.Recheck.BinaryCert.binaryCert_ct_verified_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.binaryCert_ct_verified_preserved

/-- info: 'IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_magic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_magic

/-- info: 'IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_checksum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_checksum

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitClosure_sound

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_rejects_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Target.VerifyOnly.admitClosure_rejects_violation

/-- info: 'IxCC.Recheck.BinaryCert.decodeBinaryCert_records_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeBinaryCert_records_consistent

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

/-! ## 3. Positive `E9 09` round-trip, header, metadata & size savings -/

private def encodedNative : ByteArray := encodeBinaryCert sampleBinaryCertNative
private def encodedVerifyOnly : ByteArray := encodeBinaryCert sampleBinaryCertVerifyOnly

-- Exact Ix 1.0 TagN(4) E9 09 magic + IxVersion 01 00 prefix
#guard encodedNative.size >= headerSize
#guard encodedNative.data[0]! == 0xE9
#guard encodedNative.data[1]! == 0x09
#guard encodedNative.data[2]! == 0x01
#guard encodedNative.data[3]! == 0x00

-- Exact lossless round-trip for native & verify-only certificates (including 1/2/4/8-byte CompactNat tiers)
#guard (decodeBinaryCert encodedNative).toOption == some sampleBinaryCertNative
#guard (decodeBinaryCert encodedVerifyOnly).toOption == some sampleBinaryCertVerifyOnly
#guard (decodeBinaryCert (encodeBinaryCert {})).toOption == some {}

-- ctVerified & targetClass metadata preserved identically
#guard match decodeBinaryCert encodedNative with
  | .ok bc => bc.ctVerified == true && bc.targetClass == .native && bc.targetClass.toString == "native"
  | .error _ => false
#guard match decodeBinaryCert encodedVerifyOnly with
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

/-! ## 4. Fail-closed negative controls (≥10) -/

private def setByteAt (bytes : ByteArray) (idx : Nat) (b : UInt8) : ByteArray :=
  ByteArray.mk (bytes.data.set! idx b)

private def slicePrefix (bytes : ByteArray) (n : Nat) : ByteArray :=
  ByteArray.mk (bytes.data.extract 0 n)

-- (1) Empty byte stream
#guard (decodeBinaryCert ByteArray.empty).isOk == false

-- (2) Truncated header (1 byte, 3 bytes, 19 bytes)
#guard (decodeBinaryCert (slicePrefix encodedNative 1)).isOk == false
#guard (decodeBinaryCert (slicePrefix encodedNative 3)).isOk == false
#guard (decodeBinaryCert (slicePrefix encodedNative 19)).isOk == false

-- (3) Bad magic bytes (E8 09 and E9 08)
#guard (decodeBinaryCert (setByteAt encodedNative 0 0xE8)).isOk == false
#guard (decodeBinaryCert (setByteAt encodedNative 1 0x08)).isOk == false

-- (4) Bad IxVersion bytes (02 00 and 01 01)
#guard (decodeBinaryCert (setByteAt encodedNative 2 0x02)).isOk == false
#guard (decodeBinaryCert (setByteAt encodedNative 3 0x01)).isOk == false

-- (5) Truncated payload (1 byte missing from end)
#guard (decodeBinaryCert (slicePrefix encodedNative (encodedNative.size - 1))).isOk == false

-- (6) Trailing extra byte appended past declared payload length
#guard (decodeBinaryCert (encodedNative.push 0x00)).isOk == false

-- (7) Corrupted payload byte (checksum mismatch)
#guard (decodeBinaryCert (setByteAt encodedNative headerSize (encodedNative.data[headerSize]! ^^^ 0x01))).isOk == false

-- (8) Corrupted header checksum byte
#guard (decodeBinaryCert (setByteAt encodedNative 12 (encodedNative.data[12]! ^^^ 0xFF))).isOk == false

-- (9) Valid outer checksum, corrupted per-function record length
private def rewrapBody (body : ByteArray) : ByteArray :=
  let hash := fnv1aRange body 0 body.size
  let hdr := putU64LE (putNatLE 8 (appendBytes magicTag4 ixVersion) body.size) hash
  appendBytes hdr body

#guard
  let body := putBody ByteArray.empty sampleBinaryCertNative
  -- Offset 11 inside body is the first byte of record 0's 8-byte `recordByteLen`
  -- (0: targetClass, 1: ctVerified, 2: allowRbp, 3..11: funcCount u64, 11..19: recLen u64)
  let badBody := setByteAt body 11 (body.data[11]! + 1)
  (decodeBinaryCert (rewrapBody badBody)).isOk == false

-- (10) Valid outer checksum, invalid targetClass tag (0x02)
#guard
  let body := putBody ByteArray.empty sampleBinaryCertNative
  (decodeBinaryCert (rewrapBody (setByteAt body 0 0x02))).isOk == false

-- (11) Valid outer checksum, invalid Bool tag (0x02)
#guard
  let body := putBody ByteArray.empty sampleBinaryCertNative
  (decodeBinaryCert (rewrapBody (setByteAt body 1 0x02))).isOk == false

-- (12) Valid outer checksum, non-canonical 16-bit CompactNat ([0xFD, 0x05, 0x00])
#guard (getCompactNat (ByteArray.mk #[0xFD, 0x05, 0x00]) 0).isOk == false

-- (13) Excessive alloc numSlots (> maxAllocSlots = 4096) rejected
#guard
  let badCert : BinaryCert :=
    { functions := [{ funId := 0, alloc := some { numSlots := 4097, blocks := [] },
                      frame := none, allowRbp := false, ctVerified := false }] }
  (decodeBinaryCert (encodeBinaryCert badCert)).isOk == false

-- (14) Excessive `Loc` slot / inArg / outArg indices (>= maxAllocSlots) rejected
#guard (getLoc (putLoc ByteArray.empty (.slot maxAllocSlots)) 0).isOk == false
#guard (getLoc (putLoc ByteArray.empty (.inArg maxAllocSlots)) 0).isOk == false
#guard (getLoc (putLoc ByteArray.empty (.outArg maxAllocSlots)) 0).isOk == false

-- (15) Excessive `FrameLayout` size / offsets / outArgs rejected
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

-- (16) Non-contiguous `funId` rejected by `decodeBinaryCert`
#guard
  let badGap : BinaryCert :=
    { functions := [
        { funId := 0, alloc := none, frame := none, allowRbp := false, ctVerified := false },
        { funId := 2, alloc := none, frame := none, allowRbp := false, ctVerified := false }
      ] }
  (decodeBinaryCert (encodeBinaryCert badGap)).isOk == false

-- (17) Per-record `allowRbp` mismatch rejected by `decodeBinaryCert`
#guard
  let badRbp : BinaryCert :=
    { allowRbp := false
      functions := [
        { funId := 0, alloc := none, frame := none, allowRbp := true, ctVerified := false }
      ] }
  (decodeBinaryCert (encodeBinaryCert badRbp)).isOk == false

-- (18) Per-record `ctVerified = false` under header `ctVerified = true` rejected
#guard
  let badCt : BinaryCert :=
    { ctVerified := true
      functions := [
        { funId := 0, alloc := none, frame := none, allowRbp := false, ctVerified := false }
      ] }
  (decodeBinaryCert (encodeBinaryCert badCt)).isOk == false

-- (19) Sliced record boundary prevents reading past `recLen` into following bytes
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

/-! ## 6. Unified `BinaryCert` (`E9 09` `[0x01, 0x00]`) + `X86.Ct.checkInvariants` + `VerifyOnly` gate -/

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
private def encodedVerifyOnlyClean : ByteArray := encodeBinaryCert verifyOnlyCleanCert
#guard match admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm32, pureVerifierEnv, [1])) with
  | .ok (bc, some cert) => bc == verifyOnlyCleanCert && cert.target == .wasm32
  | _ => false
#guard match admitBinaryCert encodedVerifyOnlyClean [] (some (.wasm64, pureVerifierEnv, [1, 2])) with
  | .ok (bc, some cert) => bc == verifyOnlyCleanCert && cert.target == .wasm64
  | _ => false

-- Verify-only `E9 09` cert missing closure metadata fails closed
#guard (admitBinaryCert encodedVerifyOnlyClean [] none).isOk == false

-- Verify-only `E9 09` cert carrying `ctVerified = true` fails closed even with valid CT proof
#guard (admitBinaryCert (encodeBinaryCert verifyOnlyCtFlagCert) [sampleCtArt0]
  (some (.wasm32, pureVerifierEnv, [1]))).isOk == false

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
