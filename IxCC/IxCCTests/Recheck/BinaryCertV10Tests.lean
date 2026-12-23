import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.CompileClaim

/-!
# `W3-A` Tests: Unified `E9 09 [0x00, 0x06]` `B2M16` `BinaryCert` & `CompileClaimV1`

Covers:
1. Pure `IxCC.Crypto.B2M16` RFC 7693 KATs (`""`, `"abc"`), `B2M16` chunk boundaries,
   and single-block 128 B `CommV1` (`0xE1`) commitment.
2. `UnifiedBinaryCertV1` (`E9 09 [0x00, 0x06] [0x01|0x02|0x03] [len] [B2M16]`)
   round-trips, discriminator disjointness, `F9 00` / `F9 02` inner prefix enforcement,
   optional `0xE1` `CommV1` slot, and 1-bit tamper rejections.
3. `checkCoreAndSledV1` positive test + planted non-`0xCC` RX page-tail smuggling rejection.
4. `CompileClaimV1` (`#[0xE8, 0x05, 0x00, 0x06, 0x07]` + 64B `B2M16`) round-trips
   (unbound 200 B, role-bound 264 B, all `TagN(0)` rungs), legacy `0x04` and dev `0xFF`
   rejections, and binary `IxON` (`E9 13 00 06`, `CompileEquations`) `Src.Hints` ingress round-trip.
5. Exact `#print axioms` fences (strictly standard axioms).
-/

set_option autoImplicit false

namespace IxCCTests.Recheck.BinaryCertV10Tests

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC

/-! ## Axiom fences -/

/-- info: 'IxCC.Crypto.B2M16.Digest64.toBytes_size' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Crypto.B2M16.Digest64.toBytes_size

/-- info: 'IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size

/-- info: 'IxCC.Crypto.B2M16.AddressV1.commV1Commit_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Crypto.B2M16.AddressV1.commV1Commit_size

/-- info: 'IxCC.Recheck.BinaryCert.PayloadKind.toUInt8_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.PayloadKind.toUInt8_injective

/-- info: 'IxCC.Recheck.BinaryCert.decodeUnifiedV1_encodeUnifiedV1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeUnifiedV1_encodeUnifiedV1

/-- info: 'IxCC.Recheck.BinaryCert.decodeUnifiedV1_truncated_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeUnifiedV1_truncated_header

/-- info: 'IxCC.Recheck.BinaryCert.decodeUnifiedV1_bad_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeUnifiedV1_bad_kind

/-- info: 'IxCC.Recheck.BinaryCert.decodeUnifiedV1_digest_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.decodeUnifiedV1_digest_mismatch

/--
info: 'IxCC.Recheck.BinaryCert.checkCoreAndSledV1_ok_implies_core_and_sled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.checkCoreAndSledV1_ok_implies_core_and_sled

/-- info: 'IxCC.Recheck.BinaryCert.hasNoDupNat_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.hasNoDupNat_eq_true_iff

/--
info: 'IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1_ok_implies_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1_ok_implies_bound

/-- info: 'IxCC.CompileClaimV1.ofClaimBytes_toClaimBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.CompileClaimV1.ofClaimBytes_toClaimBytes

/-- info: 'IxCC.CompileClaimV1.ofClaimBytes_rejects_legacy_v05' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.CompileClaimV1.ofClaimBytes_rejects_legacy_v05

/-- info: 'IxCC.CompileClaimV1.ofClaimBytes_rejects_dev_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.CompileClaimV1.ofClaimBytes_rejects_dev_version

/-- info: 'IxCC.CompileClaimV1.commitV1_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.CompileClaimV1.commitV1_size

/-! ## RFC 7693 `BLAKE2b-512` & `B2M16` checks -/

#guard IxCC.Crypto.B2M16.hash ByteArray.empty == katDigestEmpty
#guard IxCC.Crypto.B2M16.hash katBytesAbc == katDigestAbc
#guard (AddressV1.b2m16Pure ByteArray.empty).hash.size == 64
#guard AddressV1.b2m16Pure (ByteArray.mk (Array.replicate 16384 0x42)) !=
       AddressV1.b2m16Pure (ByteArray.mk (Array.replicate 16385 0x42))

private def secAddr : IxCC.Crypto.B2M16.AddressV1 := AddressV1.b2m16Pure (ByteArray.mk #[0x01, 0x02, 0x03])
private def payAddr : IxCC.Crypto.B2M16.AddressV1 := AddressV1.b2m16Pure (ByteArray.mk #[0x04, 0x05, 0x06])
private def commDig : IxCC.Crypto.B2M16.AddressV1 := AddressV1.commV1Commit secAddr payAddr

#guard commDig.hash.size == 64
#guard commDig != AddressV1.b2m16Pure (secAddr.hash ++ payAddr.hash)

/-! ## Unified `E9 09 [0x00, 0x06]` `BinaryCert` checks -/

private def sampleBounds : StackSeccompBounds := {
  maxStackBytes := 65536
  seccompEnabled := true
  allowedSyscallMask := 0x0000_0000_0000_000B
}

private def certRecheck : UnifiedBinaryCertV1 := {
  kind := .recheckCert
  payload := {
    coreB2m16Root := secAddr
    publicPropertyClaim := payAddr
    isaFeatureMask := 0x07
    ctVerified := false
    bounds := sampleBounds
    privateComm? := none
    innerPayload := ByteArray.mk #[0xCA, 0xFE, 0xBA, 0xBE]
  }
}

private def certTransPq : UnifiedBinaryCertV1 := {
  kind := .transparentPqArg
  payload := {
    coreB2m16Root := secAddr
    publicPropertyClaim := payAddr
    isaFeatureMask := 0x0F
    ctVerified := false
    bounds := sampleBounds
    privateComm? := some commDig
    innerPayload := ByteArray.mk #[0xF9, 0x00, 0x00, 0x06, 0xAA, 0xBB]
  }
}

private def certZkPq : UnifiedBinaryCertV1 := {
  kind := .zkPqArg
  payload := {
    coreB2m16Root := secAddr
    publicPropertyClaim := payAddr
    isaFeatureMask := 0x1F
    ctVerified := false
    bounds := sampleBounds
    privateComm? := some commDig
    innerPayload := ByteArray.mk #[0xF9, 0x02, 0x00, 0x06, 0xCC, 0xDD]
  }
}

private def flipAt (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then
    bs.set! idx (bs.data[idx] ^^^ mask)
  else bs

private def encRecheck : ByteArray := encodeUnifiedV1 certRecheck
private def encTransPq : ByteArray := encodeUnifiedV1 certTransPq
private def encZkPq : ByteArray := encodeUnifiedV1 certZkPq

-- Exact headers & discriminators (`0x01`, `0x02`, `0x03`)
#guard encRecheck.extract 0 5 == ByteArray.mk #[0xE9, 0x09, 0x00, 0x06, 0x01]
#guard encTransPq.extract 0 5 == ByteArray.mk #[0xE9, 0x09, 0x00, 0x06, 0x02]
#guard encZkPq.extract 0 5 == ByteArray.mk #[0xE9, 0x09, 0x00, 0x06, 0x03]
#guard encRecheck.size == unifiedHeaderSizeV1 + (encodeUnifiedBodyV1 certRecheck.payload).size

-- Lossless round-trips for all 3 payload kinds (with and without `0xE1` `CommV1`)
#guard (decodeUnifiedV1 encRecheck).toOption == some certRecheck
#guard (decodeUnifiedV1 encTransPq).toOption == some certTransPq
#guard (decodeUnifiedV1 encZkPq).toOption == some certZkPq

-- Fail-closed rejections: bad magic, dev version, bad discriminator, truncation, trailing
#guard !(decodeUnifiedV1 (flipAt encRecheck 0)).isOk
#guard !(decodeUnifiedV1 (encRecheck.set! 2 0xFF)).isOk
#guard !(decodeUnifiedV1 (encRecheck.set! 2 0x04)).isOk
#guard !(decodeUnifiedV1 ((encRecheck.set! 2 0x01).set! 3 0x00)).isOk
#guard !(decodeUnifiedV1 (encRecheck.set! 3 0x05)).isOk
#guard !(decodeUnifiedV1 (encRecheck.set! 3 0x07)).isOk
#guard !(decodeUnifiedV1 (encRecheck.set! 4 0x00)).isOk
#guard !(decodeUnifiedV1 (encRecheck.set! 4 0x04)).isOk
#guard !(decodeUnifiedV1 (encRecheck.extract 0 76)).isOk
#guard !(decodeUnifiedV1 (encRecheck.push 0x00)).isOk

-- 1-bit tamper rejection in B2M16 digest (byte 20) and in body (last byte)
#guard !(decodeUnifiedV1 (flipAt encTransPq 20)).isOk
#guard !(decodeUnifiedV1 (flipAt encTransPq (encTransPq.size - 1))).isOk
#guard !(decodeUnifiedV1 (flipAt encZkPq 13)).isOk

-- Inner PQ prefix mismatch rejected even with recomputed B2M16 digest
#guard !(decodeUnifiedV1 (encodeUnifiedV1 { certTransPq with
    payload := { certTransPq.payload with innerPayload := ByteArray.mk #[0xF9, 0x02, 0x00] } })).isOk
#guard !(decodeUnifiedV1 (encodeUnifiedV1 { certZkPq with
    payload := { certZkPq.payload with innerPayload := ByteArray.mk #[0xF9, 0x00, 0x00] } })).isOk

-- `checkCoreAndSledV1`: clean 0xCC sled accepted; 1-byte non-0xCC smuggling rejected
private def fakeCore : ByteArray :=
  let raw := ByteArray.mk (Array.replicate 128 0x90)
  X86.Exe.Cert.zeroShdr raw

private def fakeImage : ByteArray :=
  fakeCore ++ ByteArray.mk (Array.replicate (4096 - fakeCore.size) 0xCC)

private def fakeCoreRoot : IxCC.Crypto.B2M16.AddressV1 := AddressV1.b2m16Pure fakeCore

#guard (checkCoreAndSledV1 fakeImage fakeCore.size fakeCoreRoot).isOk
#guard !(checkCoreAndSledV1 (fakeImage.set! fakeCore.size 0x90) fakeCore.size fakeCoreRoot).isOk
#guard !(checkCoreAndSledV1 (fakeImage.set! 4095 0x00) fakeCore.size fakeCoreRoot).isOk
#guard !(checkCoreAndSledV1 fakeImage fakeCore.size secAddr).isOk

-- `verifyUnifiedCertAgainstElfV1`: RX `PT_LOAD` byte binding, W^X & funId coverage enforcement
private def mkMiniElfCore (pFlags : UInt8) (codeByte : UInt8 := 0xC3) : ByteArray :=
  let ehdr : Array UInt8 := #[
    0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    2, 0, 0x3E, 0, 1, 0, 0, 0,
    0x78, 0x00, 0x40, 0x00, 0, 0, 0, 0,
    64, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0,
    64, 0, 56, 0, 1, 0, 64, 0, 0, 0, 0, 0
  ]
  let phdr : Array UInt8 := #[
    1, 0, 0, 0, pFlags, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0x00, 0x00, 0x40, 0x00, 0, 0, 0, 0,
    0x00, 0x00, 0x40, 0x00, 0, 0, 0, 0,
    128, 0, 0, 0, 0, 0, 0, 0,
    128, 0, 0, 0, 0, 0, 0, 0,
    0x00, 0x10, 0, 0, 0, 0, 0, 0
  ]
  let code : Array UInt8 := #[codeByte, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]
  X86.Exe.Cert.zeroShdr (ByteArray.mk (ehdr ++ phdr ++ code))

private def rxCore : ByteArray := mkMiniElfCore 0x05
private def rxImage : ByteArray := rxCore ++ ByteArray.mk (Array.replicate (4096 - rxCore.size) 0xCC)
private def rxCoreRoot : IxCC.Crypto.B2M16.AddressV1 := AddressV1.b2m16Pure rxCore
private def rwxCore : ByteArray := mkMiniElfCore 0x07
private def rwxImage : ByteArray := rwxCore ++ ByteArray.mk (Array.replicate (4096 - rwxCore.size) 0xCC)
private def rwxCoreRoot : IxCC.Crypto.B2M16.AddressV1 := AddressV1.b2m16Pure rwxCore

private def rxCtCert (root : IxCC.Crypto.B2M16.AddressV1) : UnifiedBinaryCertV1 := {
  kind := .recheckCert
  payload := {
    coreB2m16Root := root
    publicPropertyClaim := payAddr
    isaFeatureMask := 0x07
    ctVerified := true
    bounds := sampleBounds
    privateComm? := none
    innerPayload := ByteArray.mk #[0xCA, 0xFE]
  }
}

private def ctRetArt (fid : Nat := 0) (base : X86.Word := 0x400078)
    (bytes : ByteArray := ByteArray.mk #[0xC3]) (entryOff : Nat := 0) : CtArtifact := {
  funId := fid
  text := bytes
  textBase := base
  entryOff := entryOff
  policy := {}
  invariants := [(0, X86.Ct.AbsState.ofPolicy {})]
}

private def rxCtCertBytes : ByteArray := encodeUnifiedV1 (rxCtCert rxCoreRoot)
#guard (verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0]).isOk
#guard (verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0] (some [0])).isOk
#guard (verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 1, ctRetArt 0]).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes []).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0 (bytes := ByteArray.mk #[0x90])]).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0 (base := 0x400079)]).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0 (entryOff := 1)]).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0, ctRetArt 0]).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0, ctRetArt 2]).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rxImage rxCore.size rxCtCertBytes [ctRetArt 0] (some [0, 1])).isOk
#guard !(verifyUnifiedCertAgainstElfV1 rwxImage rwxCore.size (encodeUnifiedV1 (rxCtCert rwxCoreRoot)) [ctRetArt 0]).isOk

/-! ## `CompileClaimV1` (`#[0xE8, 0x05, 0x00, 0x06, 0x07]` + 64B `B2M16`) & Binary `IxON` Hints -/

private def sampleClaimUnbound : CompileClaimV1 := {
  env := secAddr
  roleTable := none
  target := payAddr
  policy := .immortal
  abiArity := 3
  elfHash := fakeCoreRoot
}

private def sampleClaimBound : CompileClaimV1 := {
  env := secAddr
  roleTable := some commDig
  target := payAddr
  policy := .plainRc
  abiArity := 16512
  elfHash := fakeCoreRoot
}

private def ccUnboundBytes : ByteArray := sampleClaimUnbound.toClaimBytes
private def ccBoundBytes : ByteArray := sampleClaimBound.toClaimBytes

#guard ccUnboundBytes.extract 0 5 == ByteArray.mk #[0xE8, 0x05, 0x00, 0x06, 0x07]
#guard ccUnboundBytes.size == 200
#guard ccBoundBytes.size == 266  -- 5 + 64 + 65 + 64 + 1 + 3 + 64 = 266
#guard ({ sampleClaimBound with abiArity := 5 }.toClaimBytes).size == 264

#guard CompileClaimV1.ofClaimBytes ccUnboundBytes == some sampleClaimUnbound
#guard CompileClaimV1.ofClaimBytes ccBoundBytes == some sampleClaimBound
#guard CompileClaimV1.ofClaimBytes (ccUnboundBytes.push 0x00) == none
#guard CompileClaimV1.ofClaimBytes (ByteArray.mk #[0xE8, 0x05, 0x04, 0x07] ++ ccUnboundBytes.extract 4 ccUnboundBytes.size) == none
#guard CompileClaimV1.ofClaimBytes (ByteArray.mk #[0xE8, 0x05, 0xFF, 0x00, 0x07] ++ ccUnboundBytes.extract 5 ccUnboundBytes.size) == none
#guard (CompileClaimV1.commitV1 sampleClaimUnbound).hash.size == 64

-- Binary IxON (`E9 13 00 06`, `CompileEquations`) `Src.Hints` codec round-trip & rejections
private def dummyA32 : IxCC.Ixon.Address := ⟨ByteArray.mk (Array.replicate 32 0x11), by simp [ByteArray.size]⟩
private def sampleHints : IxCC.Src.Hints := {
  roots := #[(dummyA32, some "Main.entry")]
  proposals := #[{ kind := .eqn, subject := dummyA32, theorem? := some dummyA32, name? := some "eq1" }]
}
private def hintsBytes : ByteArray := CompileClaimV1.encodeHintsIxon sampleHints

#guard hintsBytes.extract 0 4 == ByteArray.mk #[0xE9, 0x13, 0x00, 0x06]
#guard match CompileClaimV1.decodeHintsIxon hintsBytes with
  | .ok h => h.roots == sampleHints.roots && h.proposals.size == 1 && h.proposals[0]!.name? == some "eq1"
  | .error _ => false
#guard !(CompileClaimV1.decodeHintsIxon (hintsBytes.push 0x00)).isOk
#guard !(CompileClaimV1.decodeHintsIxon (hintsBytes.set! 1 0x14)).isOk
#guard !(CompileClaimV1.decodeHintsIxon (hintsBytes.set! 2 0x04)).isOk
#guard !(CompileClaimV1.decodeHintsIxon (hintsBytes.set! 2 0xFF)).isOk

end IxCCTests.Recheck.BinaryCertV10Tests
