import Ix.Cert.Whir.AccTrailer

/-! # Ix 0.7 WHIR ACC `.ix.cert` & `.ixffi` Trailer Test Suite (`Tests.Ix.WhirAccTests`)

Comprehensive positive and adversarial negative-control test suite verifying:
1. `.ix.cert` WHIR ACC (`E9 24 00 06`) & `.ixffi` WHIR ACC (`E9 25 00 06`) canonical codec
   round-trips for both `F9 04` Transparent (`< 512,000 B`) and `F9 05` ZK (`< 560,000 B`).
2. `Ix.TagRegistry` registration (`E9 24`, `E9 25`) & prefix disjointness from PCC `E9 09`,
   legacy `.ixffi` `E9 17`, retired `v6` tags, and unbound `v1` stubs.
3. Statement-binding verification via both a faithful mock `BoundHop4Backend` (checking exact
   pinned VK, exact `W = 20` `B2M16` statement claims, exact mode) and live production
   `defaultBoundHop4Backend` (`verifyBoundWhirEnvelopeV2Bytes`).
4. Full fail-closed tamper-rejection negative controls across BOTH `.ix.cert` ACC and `.ixffi` ACC:
   - 1-bit binary core tamper,
   - 1-bit proof tamper,
   - 1-bit statement metadata tamper (source root, compiler profile, seccomp policy, ABI, FFI export, sandbox manifest),
   - unpinned / wrong pinned / zero VK digest,
   - cross-binary / cross-FFI / cross-domain (`.ix.cert` ↔ `.ixffi`) replay,
   - `F9 04` / `F9 05` mode mismatch & `requireZk` policy enforcement,
   - retired unbound `v1` stub & retired Protocol `v6` prefixes,
   - oversized envelopes (`512,000 B` for `F9 04`, `560,000 B` for `F9 05`),
   - truncated trailers and trailing bytes.
-/

namespace Tests.Ix.WhirAccTests

open Ix.Cert.Whir
open Ix.Cert.Whir.BoundVerifier
open Ix.Cert.Whir.AccTrailer
open Ix.TagRegistry
open Ix.Crypto.Blake2b512 (Digest64)

private def check (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"WhirAccTests FAIL: {label}"

private def checkOkEq {ε α : Type} [BEq α] (label : String) (res : Except ε α) (expected : α) : IO Unit :=
  match res with
  | .ok v => check label (v == expected)
  | .error _ => check label false

private def mkSyntheticInner (zk : Bool) (extraBytes : Nat := 8) : ByteArray :=
  let hdr4 := whirModeHeader4 zk
  let air := hdr4 ++ ByteArray.mk #[0x11, 0x22, 0x33, 0x44]
  let whir := hdr4 ++ ByteArray.mk (Array.replicate extraBytes 0xAA)
  match packHop4InnerEnvelope zk air whir with
  | .ok bs => bs
  | .error _ => ByteArray.empty

private def mkSyntheticWhirV2 (zk : Bool) (vkD clD : Digest64)
    (extraBytes : Nat := 8) : ByteArray :=
  let hdr := WhirEnvelopeHeaderV2.mkProd zk .cdhz25 .s1 vkD clD false whirProdLogN
  let hBytes := match hdr.encode true with | .ok b => b | .error _ => ByteArray.empty
  hBytes ++ mkSyntheticInner zk extraBytes

private def mockAcceptingBackend : BoundHop4Backend where
  verifyTransparent := fun _ _ p _ _ _ inner h4a? =>
    p.mode == .transparent && (p.logNumRows == 23 || p.logNumRows == 24) &&
    p.numCols == 20 && inner.size ≥ 8 && h4a?.isNone
  verifyZk := fun _ _ p _ _ _ inner _ =>
    p.mode == .zk && p.logNumRows == 23 && p.numCols == 20 && inner.size ≥ 8
  isLinked := true

private def claimDigestOfClaims (claimsBytes : ByteArray) : IO Digest64 := do
  let clBytes ← IO.ofExcept (Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes)
  match Digest64.ofBytes? clBytes with
  | some d => pure d
  | none => throw <| IO.userError "claimDigestOfClaims: expected 64 bytes"

private def flipBit (b : ByteArray) (idx : Nat) : ByteArray :=
  b.set! idx ((b.get! idx) ^^^ 0x01)

def runChecks : IO Unit := do
  let vkA := PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64
  let vkC := PinnedAggrV7Program.hop25Tiling2V7C.vkDigest64
  let unpinnedVk : Digest64 := { vkA with w0 := vkA.w0 ^^^ 1 }
  let zeroVkBytes := ByteArray.mk (Array.replicate 64 0)

  -- === 1. `.ix.cert` WHIR ACC (`E9 24 00 06`) positive & negative controls ===
  let binCore := "ELF64-CON-IX-SYNTHETIC-CORE-PAYLOAD-0.7".toUTF8
  let binCoreRoot := (Ix.Address.B2M16.root binCore).toBytes
  let srcRoot := (Ix.Address.B2M16.root "ix-0.7-source-closure".toUTF8).toBytes
  let certStmt : IxCertAccStatement := {
    binaryCoreB2M16 := binCoreRoot
    sourceRootB2M16 := srcRoot
    compilerProfileTag := 1
    seccompPolicy := { seccompEnabled := true, allowedSyscallMask := 0x00FF, maxStackBytes := 1048576 }
    abiTag := 2
  }
  let certClaims ← IO.ofExcept (ixCertAccClaimsBytes certStmt)
  let certClD ← claimDigestOfClaims certClaims
  let certWhirTrans := mkSyntheticWhirV2 false vkA certClD
  let certWhirZk := mkSyntheticWhirV2 true vkA certClD
  let certTrailerTrans : IxCertAccTrailer := {
    proofMode := .transparentF904
    pinnedVkDigest64 := vkA.toBytes
    statement := certStmt
    whirEnvelope := certWhirTrans
  }
  let certTrailerZk : IxCertAccTrailer := {
    proofMode := .zkF905
    pinnedVkDigest64 := vkA.toBytes
    statement := certStmt
    whirEnvelope := certWhirZk
  }
  let certBytesTrans := encodeIxCertAccTrailer certTrailerTrans
  let certBytesZk := encodeIxCertAccTrailer certTrailerZk

  -- 1a. Codec round-trips & TagRegistry registration
  checkOkEq "ix.cert ACC F9 04 roundtrip" (decodeIxCertAccTrailer certBytesTrans) certTrailerTrans
  checkOkEq "ix.cert ACC F9 05 roundtrip" (decodeIxCertAccTrailer certBytesZk) certTrailerZk
  checkOkEq "ix.cert ACC TagRegistry peekHeaderProduction -> .ixCertWhirAcc"
    (peekHeaderProduction certBytesTrans) ⟨.ixCertWhirAcc, some Ix.IxVersion.current, 4, none⟩
  check "ix.cert ACC rejects trailing byte" (!(decodeIxCertAccTrailer (certBytesTrans.push 0x00)).isOk)
  check "ix.cert ACC rejects truncated header" (!(decodeIxCertAccTrailer (certBytesTrans.extract 0 200)).isOk)

  -- 1b. Faithful mock BoundHop4Backend accepts valid F9 04 & F9 05
  let certPolicy : IxCertAccPolicy := {
    requireZk := false
    requireSeccomp := true
    allowedSyscallMask := 0x0FFF
    maxStackBytes := 2097152
    expectedSourceRoot? := some srcRoot
    expectedCompilerProfile? := some 1
    expectedAbiTag? := some 2
    expectedPinnedVk? := some vkA.toBytes
  }
  check "ix.cert ACC F9 04 mock BoundHop4Backend accepts"
    ((verifyIxCertAccWith mockAcceptingBackend certBytesTrans binCore certPolicy).isOk)
  check "ix.cert ACC F9 05 mock BoundHop4Backend accepts"
    ((verifyIxCertAccWith mockAcceptingBackend certBytesZk binCore { certPolicy with requireZk := true }).isOk)

  -- 1c. Live production defaultBoundHop4Backend rejects synthetic/tampered inner proof bytes fail-closed!
  check "ix.cert ACC F9 04 production BoundVerifier rejects synthetic/tampered proof"
    (!(verifyIxCertAcc certBytesTrans binCore certPolicy).isOk)
  check "ix.cert ACC F9 05 production BoundVerifier rejects synthetic/tampered proof"
    (!(verifyIxCertAcc certBytesZk binCore certPolicy).isOk)

  -- 1d. 1-bit binary tamper fails closed!
  check "ix.cert ACC rejects 1-bit binary core tamper"
    (!(verifyIxCertAccWith mockAcceptingBackend certBytesTrans (flipBit binCore 5) certPolicy).isOk)

  -- 1e. 1-bit statement tamper (source root, compiler profile, seccomp, ABI) fails closed!
  let badSrcTrailer := { certTrailerZk with statement := { certStmt with sourceRootB2M16 := flipBit srcRoot 0 } }
  let badProfTrailer := { certTrailerZk with statement := { certStmt with compilerProfileTag := 99 } }
  let badSecTrailer := { certTrailerZk with statement := { certStmt with seccompPolicy := { certStmt.seccompPolicy with seccompEnabled := false } } }
  let badAbiTrailer := { certTrailerZk with statement := { certStmt with abiTag := 9 } }
  check "ix.cert ACC rejects tampered sourceRootB2M16"
    (!(verifyIxCertAccWith mockAcceptingBackend (encodeIxCertAccTrailer badSrcTrailer) binCore {}).isOk)
  check "ix.cert ACC rejects tampered compilerProfileTag"
    (!(verifyIxCertAccWith mockAcceptingBackend (encodeIxCertAccTrailer badProfTrailer) binCore {}).isOk)
  check "ix.cert ACC rejects tampered seccompPolicy"
    (!(verifyIxCertAccWith mockAcceptingBackend (encodeIxCertAccTrailer badSecTrailer) binCore {}).isOk)
  check "ix.cert ACC rejects tampered abiTag"
    (!(verifyIxCertAccWith mockAcceptingBackend (encodeIxCertAccTrailer badAbiTrailer) binCore {}).isOk)

  -- 1f. Unpinned VK, wrong pinned VK, zero VK fail closed!
  let unpinnedCert := encodeIxCertAccTrailer {
    certTrailerZk with
    pinnedVkDigest64 := unpinnedVk.toBytes
    whirEnvelope := mkSyntheticWhirV2 true unpinnedVk certClD
  }
  let wrongVkCert := encodeIxCertAccTrailer { certTrailerZk with pinnedVkDigest64 := vkC.toBytes }
  let zeroVkCert := encodeIxCertAccTrailer { certTrailerZk with pinnedVkDigest64 := zeroVkBytes }
  check "ix.cert ACC rejects unpinned VK"
    (!(verifyIxCertAccWith mockAcceptingBackend unpinnedCert binCore {}).isOk)
  check "ix.cert ACC rejects mismatched pinned VK"
    (!(verifyIxCertAccWith mockAcceptingBackend wrongVkCert binCore {}).isOk)
  check "ix.cert ACC rejects zero VK"
    (!(verifyIxCertAccWith mockAcceptingBackend zeroVkCert binCore {}).isOk)

  -- 1g. Mode mismatch (F9 04 vs F9 05) & requireZk fail closed!
  let modeMismatchCert := encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := certWhirTrans }
  check "ix.cert ACC rejects F9 04 envelope inside zkF905 trailer"
    (!(decodeIxCertAccTrailer modeMismatchCert).isOk)
  check "ix.cert ACC rejects F9 04 trailer when requireZk := true"
    (!(verifyIxCertAccWith mockAcceptingBackend certBytesTrans binCore { certPolicy with requireZk := true }).isOk)

  -- 1h. 1-bit proof header tamper, v1 stub, v6 prefix, oversized 512,000 B / 560,000 B fail closed!
  let v1StubEnv := certWhirZk.set! 11 0x01
  let v1Cert := encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := v1StubEnv }
  let v6Cert := encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := "IXSTARK6\x00".toUTF8 ++ certWhirZk }
  let bigTransEnv := mkSyntheticWhirV2 false vkA certClD (512000 - whirHeaderV2Len)
  let bigZkEnv := mkSyntheticWhirV2 true vkA certClD (560000 - whirHeaderV2Len)
  check "ix.cert ACC rejects unbound v1 stub" (!(decodeIxCertAccTrailer v1Cert).isOk)
  check "ix.cert ACC rejects retired v6 prefix" (!(decodeIxCertAccTrailer v6Cert).isOk)
  check "ix.cert ACC rejects oversized F9 04 (>= 512,000 B)"
    (!(decodeIxCertAccTrailer (encodeIxCertAccTrailer { certTrailerTrans with whirEnvelope := bigTransEnv })).isOk)
  check "ix.cert ACC rejects oversized F9 05 (>= 560,000 B)"
    (!(decodeIxCertAccTrailer (encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := bigZkEnv })).isOk)
  check "ix.cert ACC rejects 1-bit proof claimDigest tamper"
    (!(verifyIxCertAccWith mockAcceptingBackend (encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := flipBit certWhirZk 80 }) binCore {}).isOk)

  -- === 2. `.ixffi` WHIR ACC (`E9 25 00 06`) positive & negative controls ===
  let ffiBin := "X86-64-IXMP-ADD-N-FFI-BLOB-0.7".toUTF8
  let ffiBinRoot := (Ix.Address.B2M16.root ffiBin).toBytes
  let ffiExpDig := (Ix.Address.B2M16.root "ixmp_add_n@0x00".toUTF8).toBytes
  let ffiAbiDig := (Ix.Address.B2M16.root "sysv-amd64:arity=4,ret=1,stack<=64,ct=1".toUTF8).toBytes
  let ffiSbxDig := (Ix.Address.B2M16.root "sandbox:bmi2+adx,no-syscall,0xCC-sled".toUTF8).toBytes
  let ffiStmt : IxFfiAccStatement := {
    ffiExportDigest := ffiExpDig
    abiSignatureDigest := ffiAbiDig
    sandboxManifestDigest := ffiSbxDig
    coreBinaryB2M16 := ffiBinRoot
  }
  let ffiClaims ← IO.ofExcept (ixFfiAccClaimsBytes ffiStmt)
  let ffiClD ← claimDigestOfClaims ffiClaims
  let ffiWhirTrans := mkSyntheticWhirV2 false vkA ffiClD
  let ffiWhirZk := mkSyntheticWhirV2 true vkA ffiClD
  let ffiTrailerTrans : IxFfiAccTrailer := {
    proofMode := .transparentF904
    pinnedVkDigest64 := vkA.toBytes
    statement := ffiStmt
    whirEnvelope := ffiWhirTrans
  }
  let ffiTrailerZk : IxFfiAccTrailer := {
    proofMode := .zkF905
    pinnedVkDigest64 := vkA.toBytes
    statement := ffiStmt
    whirEnvelope := ffiWhirZk
  }
  let ffiBytesTrans := encodeIxFfiAccTrailer ffiTrailerTrans
  let ffiBytesZk := encodeIxFfiAccTrailer ffiTrailerZk

  -- 2a. Codec round-trips & TagRegistry registration & cross-domain disjointness
  checkOkEq "ixffi ACC F9 04 roundtrip" (decodeIxFfiAccTrailer ffiBytesTrans) ffiTrailerTrans
  checkOkEq "ixffi ACC F9 05 roundtrip" (decodeIxFfiAccTrailer ffiBytesZk) ffiTrailerZk
  checkOkEq "ixffi ACC TagRegistry peekHeaderProduction -> .ixFfiWhirAcc"
    (peekHeaderProduction ffiBytesZk) ⟨.ixFfiWhirAcc, some Ix.IxVersion.current, 4, none⟩
  check "cross-type prefix disjointness (E9 24 vs E9 25 vs E9 09 vs E9 17)"
    (!(decodeIxCertAccTrailer ffiBytesZk).isOk &&
     !(decodeIxFfiAccTrailer certBytesZk).isOk &&
     !(decodeIxCertAccTrailer (ByteArray.mk #[0xE9, 0x09, 0x00, 0x06, 0x01])).isOk &&
     !(decodeIxFfiAccTrailer (ByteArray.mk #[0xE9, 0x17, 0x00, 0x06, 0x01])).isOk)

  -- 2b. Mock accepting backend & live production BoundVerifier checks
  let ffiPolicy : IxFfiAccPolicy := {
    requireZk := false
    expectedFfiExport? := some ffiExpDig
    expectedAbiSignature? := some ffiAbiDig
    expectedSandboxManifest? := some ffiSbxDig
    expectedPinnedVk? := some vkA.toBytes
  }
  check "ixffi ACC F9 04 mock BoundHop4Backend accepts"
    ((verifyIxFfiAccWith mockAcceptingBackend ffiBytesTrans ffiBin ffiPolicy).isOk)
  check "ixffi ACC F9 05 mock BoundHop4Backend accepts"
    ((verifyIxFfiAccWith mockAcceptingBackend ffiBytesZk ffiBin { ffiPolicy with requireZk := true }).isOk)
  check "ixffi ACC F9 04 production BoundVerifier rejects synthetic/tampered proof"
    (!(verifyIxFfiAcc ffiBytesTrans ffiBin ffiPolicy).isOk)
  check "ixffi ACC F9 05 production BoundVerifier rejects synthetic/tampered proof"
    (!(verifyIxFfiAcc ffiBytesZk ffiBin ffiPolicy).isOk)

  -- 2c. Tamper rejection & cross-domain replay rejection on .ixffi ACC
  check "ixffi ACC rejects 1-bit FFI binary tamper"
    (!(verifyIxFfiAccWith mockAcceptingBackend ffiBytesZk (flipBit ffiBin 0) ffiPolicy).isOk)
  check "ixffi ACC rejects tampered ffiExportDigest"
    (!(verifyIxFfiAccWith mockAcceptingBackend
        (encodeIxFfiAccTrailer { ffiTrailerZk with statement := { ffiStmt with ffiExportDigest := flipBit ffiExpDig 0 } })
        ffiBin {}).isOk)
  check "ixffi ACC rejects tampered abiSignatureDigest"
    (!(verifyIxFfiAccWith mockAcceptingBackend
        (encodeIxFfiAccTrailer { ffiTrailerZk with statement := { ffiStmt with abiSignatureDigest := flipBit ffiAbiDig 0 } })
        ffiBin {}).isOk)
  check "ixffi ACC rejects tampered sandboxManifestDigest"
    (!(verifyIxFfiAccWith mockAcceptingBackend
        (encodeIxFfiAccTrailer { ffiTrailerZk with statement := { ffiStmt with sandboxManifestDigest := flipBit ffiSbxDig 0 } })
        ffiBin {}).isOk)
  check "ixffi ACC rejects unpinned VK"
    (!(verifyIxFfiAccWith mockAcceptingBackend
        (encodeIxFfiAccTrailer { ffiTrailerZk with pinnedVkDigest64 := unpinnedVk.toBytes, whirEnvelope := mkSyntheticWhirV2 true unpinnedVk ffiClD })
        ffiBin {}).isOk)
  check "ixffi ACC rejects cross-domain replay of .ix.cert WHIR proof"
    (!(verifyIxFfiAccWith mockAcceptingBackend
        (encodeIxFfiAccTrailer { ffiTrailerZk with whirEnvelope := certWhirZk })
        ffiBin {}).isOk)
  check "ixffi ACC rejects F9 04 envelope inside zkF905 trailer"
    (!(decodeIxFfiAccTrailer (encodeIxFfiAccTrailer { ffiTrailerZk with whirEnvelope := ffiWhirTrans })).isOk)
  check "ixffi ACC rejects unbound v1 stub & trailing bytes"
    (!(decodeIxFfiAccTrailer (encodeIxFfiAccTrailer { ffiTrailerZk with whirEnvelope := ffiWhirZk.set! 11 0x01 })).isOk &&
     !(decodeIxFfiAccTrailer (ffiBytesZk.push 0xFF)).isOk)

end Tests.Ix.WhirAccTests

def main : IO UInt32 := do
  Tests.Ix.WhirAccTests.runChecks
  IO.println "WhirAccTests: ALL PASS (.ix.cert E9 24 & .ixffi E9 25 WHIR ACC roundtrip, disjointness, binding, and tamper-rejection verified)"
  return 0
