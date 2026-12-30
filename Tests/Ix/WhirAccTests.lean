import Ix.Cert.Whir.AccTrailer

/-! # Ix 0.7 WHIR ACC `.ix.cert` & `.ixffi` Trailer & Unified ELF64 Test Suite (`Tests.Ix.WhirAccTests`)

Comprehensive positive and adversarial negative-control test suite verifying:
1. `.ix.cert` WHIR ACC (`E9 24 00 06`) & `.ixffi` WHIR ACC (`E9 25 00 06`) zero-copy fixed-header
   canonical codec round-trips for both `F9 04` Transparent (`< 512,000 B`) and `F9 05` ZK (`< 560,000 B`).
2. `Ix.TagRegistry` registration (`E9 24`, `E9 25`) & prefix disjointness from PCC `E9 09`,
   legacy `.ixffi` `E9 17`, retired `v6` tags, and unbound `v1` stubs.
3. End-to-end unified `ELF64 || 0xCC-sled || E9 24` binary verification (`verifyIxCertAccElf` &
   `verifyIxCertAccDetachedElf`): positive acceptance (F9 04 & F9 05), live production fail-closed
   rejection of synthetic proofs, 1-byte ELF core tamper, 1-byte `0xCC` sled tamper, trailer swap,
   missing/wrong/duplicate `PT_NOTE` rejection.
4. Strict pinned-VK & bounded policy enforcement (`P1-2`):
   - Rejects another frozen VK (`vkC`) when policy pins `vkA` (prevents untrusted trailer VK choice!),
   - Rejects `u64::MAX` wildcard `allowedSyscallMask` and `maxStackBytes` policies,
   - Rejects trailer syscall mask > `0x3F` or stack > `16 MiB` under default certified policy.
5. Full fail-closed tamper-rejection negative controls across BOTH `.ix.cert` ACC and `.ixffi` ACC:
   - 1-bit binary core / FFI tamper,
   - 1-bit proof tamper,
   - 1-bit statement metadata tamper (source root, compiler profile, seccomp policy, ABI, FFI export, sandbox manifest),
   - unpinned / wrong pinned / zero VK digest,
   - cross-domain (`.ix.cert` ↔ `.ixffi`) replay,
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

private def u16le (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)]

private def mkPhdrBytes (kind flags off addr phys fsz msz align : Nat) : List UInt8 :=
  encU32LE (UInt32.ofNat kind) ++
  encU32LE (UInt32.ofNat flags) ++
  encU64LE (UInt64.ofNat off) ++
  encU64LE (UInt64.ofNat addr) ++
  encU64LE (UInt64.ofNat phys) ++
  encU64LE (UInt64.ofNat fsz) ++
  encU64LE (UInt64.ofNat msz) ++
  encU64LE (UInt64.ofNat align)

private def mkGnuIxccNote (digest64 : ByteArray) : ByteArray :=
  let name := ByteArray.mk ("IXCC".toUTF8.data.push 0) -- 5 B -> pad 3 B to 8 B
  let namePad := ByteArray.mk #[0, 0, 0]
  let desc := "ixcc/x86-object-provenance/1".toUTF8 ++ ByteArray.mk #[0x00, 0x01] ++ digest64 -- 28+2+64=94 B -> pad 2 B to 96 B
  let descPad := ByteArray.mk #[0, 0]
  ByteArray.mk (encU32LE (UInt32.ofNat name.size) ++
    encU32LE (UInt32.ofNat desc.size) ++
    encU32LE (UInt32.ofNat 0x43495801)).toArray ++
    name ++ namePad ++ desc ++ descPad

/-- Build a minimal genuine static Linux x86-64 `ELF64` core image (`ET_EXEC`, `EM_X86_64`,
RX `PT_LOAD[0]`, non-exec `PT_GNU_STACK`, and `0`/`1`/`2` GNU `PT_NOTE` PHDRs). -/
private def mkSyntheticElfCore (noteDigest64 : ByteArray) (noteCount : Nat := 1) : ByteArray :=
  let noteBytes := mkGnuIxccNote noteDigest64
  let phCount := 2 + noteCount
  let phOff := 64
  let noteOff := phOff + 56 * phCount
  let codeBytes : ByteArray := ByteArray.mk #[0x48, 0x31, 0xC0, 0xC3] -- xor rax, rax; ret
  let body := (if noteCount > 0 then noteBytes else ByteArray.empty) ++ codeBytes
  let coreSz := noteOff + body.size
  let ident : List UInt8 := [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let ehdr : List UInt8 :=
    ident ++
    u16le 2 ++             -- ET_EXEC
    u16le 62 ++            -- EM_X86_64
    encU32LE 1 ++          -- EV_CURRENT
    encU64LE (UInt64.ofNat (0x400000 + noteOff + (if noteCount > 0 then noteBytes.size else 0))) ++
    encU64LE (UInt64.ofNat phOff) ++
    encU64LE 0 ++          -- e_shoff = 0 (clean core)
    encU32LE 0 ++          -- e_flags
    u16le 64 ++            -- e_ehsize
    u16le 56 ++            -- e_phentsize
    u16le phCount ++       -- e_phnum
    u16le 64 ++            -- e_shentsize
    u16le 0 ++             -- e_shnum = 0
    u16le 0                -- e_shstrndx = 0
  let phLoad := mkPhdrBytes elfPtLoad 5 0 0x400000 0x400000 coreSz coreSz 0x1000
  let phStack := mkPhdrBytes elfPtGnuStack 6 0 0 0 0 0 16
  let phNote := mkPhdrBytes elfPtNote 4 noteOff (0x400000 + noteOff) (0x400000 + noteOff)
    noteBytes.size noteBytes.size 4
  let phNotes := (List.range noteCount).flatMap (fun _ => phNote)
  ByteArray.mk (ehdr ++ phLoad ++ phStack ++ phNotes).toArray ++ body

def runChecks : IO Unit := do
  let vkA := PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64
  let vkC := PinnedAggrV7Program.hop25Tiling2V7C.vkDigest64
  let unpinnedVk : Digest64 := { vkA with w0 := vkA.w0 ^^^ 1 }
  let zeroVkBytes := ByteArray.mk (Array.replicate 64 0)

  -- === 1. `.ix.cert` WHIR ACC (`E9 24 00 06`) unit positive & negative controls ===
  let binCore := "ELF64-CON-IX-SYNTHETIC-CORE-PAYLOAD-0.7".toUTF8
  let binCoreRoot := (Ix.Address.B2M16.root binCore).toBytes
  let srcRoot := (Ix.Address.B2M16.root "ix-0.7-source-closure".toUTF8).toBytes
  let certStmt : IxCertAccStatement := {
    binaryCoreB2M16 := binCoreRoot
    sourceRootB2M16 := srcRoot
    compilerProfileTag := 1
    seccompPolicy := { seccompEnabled := true, allowedSyscallMask := 0x003F, maxStackBytes := 1048576 }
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

  -- 1a. Zero-copy fixed-header codec round-trips & TagRegistry registration
  check "ix.cert ACC header size == 230 + envLen" (certBytesTrans.size == 230 + certWhirTrans.size)
  checkOkEq "ix.cert ACC F9 04 roundtrip" (decodeIxCertAccTrailer certBytesTrans) certTrailerTrans
  checkOkEq "ix.cert ACC F9 05 roundtrip" (decodeIxCertAccTrailer certBytesZk) certTrailerZk
  checkOkEq "ix.cert ACC TagRegistry peekHeaderProduction -> .ixCertWhirAcc"
    (peekHeaderProduction certBytesTrans) ⟨.ixCertWhirAcc, some Ix.IxVersion.current, 4, none⟩
  check "ix.cert ACC rejects trailing byte" (!(decodeIxCertAccTrailer (certBytesTrans.push 0x00)).isOk)
  check "ix.cert ACC rejects truncated header" (!(decodeIxCertAccTrailer (certBytesTrans.extract 0 200)).isOk)

  -- 1b. Faithful mock BoundHop4Backend accepts valid F9 04 & F9 05 under strict certified policy
  let certPolicy : IxCertAccPolicy := {
    requireZk := false
    requireSeccomp := true
    requireUniquePtNote := true
    allowedSyscallMask := defaultAccAllowedSyscallMask
    maxStackBytes := defaultAccMaxStackBytes
    expectedSourceRoot? := some srcRoot
    expectedCompilerProfile? := some 1
    expectedAbiTag? := some 2
    expectedPinnedVk := vkA.toBytes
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

  -- 1d. P1-2: Strict pinned-VK & bounded policy enforcement (zero untrusted VK selection, zero u64::MAX wildcard!)
  let vkCEnv := mkSyntheticWhirV2 true vkC certClD
  let vkCTrailer := encodeIxCertAccTrailer { certTrailerZk with pinnedVkDigest64 := vkC.toBytes, whirEnvelope := vkCEnv }
  check "ix.cert ACC P1-2 rejects alternate frozen VK (vkC) when policy pins default vkA"
    (!(verifyIxCertAccWith mockAcceptingBackend vkCTrailer binCore {}).isOk)
  check "ix.cert ACC P1-2 accepts vkC ONLY when policy explicitly pins vkC"
    ((verifyIxCertAccWith mockAcceptingBackend vkCTrailer binCore { expectedPinnedVk := vkC.toBytes }).isOk)
  check "ix.cert ACC P1-2 rejects u64::MAX wildcard allowedSyscallMask policy"
    (!(verifyIxCertAccWith mockAcceptingBackend certBytesZk binCore { allowedSyscallMask := accWildcardU64 }).isOk)
  check "ix.cert ACC P1-2 rejects u64::MAX wildcard maxStackBytes policy"
    (!(verifyIxCertAccWith mockAcceptingBackend certBytesZk binCore { maxStackBytes := accWildcardU64 }).isOk)
  let wideSysStmt := { certStmt with seccompPolicy := { certStmt.seccompPolicy with allowedSyscallMask := 0x0040 } }
  let wideSysCl ← claimDigestOfClaims (← IO.ofExcept (ixCertAccClaimsBytes wideSysStmt))
  let wideSysTrailer := encodeIxCertAccTrailer {
    proofMode := .zkF905, pinnedVkDigest64 := vkA.toBytes,
    statement := wideSysStmt, whirEnvelope := mkSyntheticWhirV2 true vkA wideSysCl
  }
  check "ix.cert ACC P1-2 rejects trailer syscall mask exceeding certified default 0x3F"
    (!(verifyIxCertAccWith mockAcceptingBackend wideSysTrailer binCore {}).isOk)
  let bigStkStmt := { certStmt with seccompPolicy := { certStmt.seccompPolicy with maxStackBytes := defaultAccMaxStackBytes + 1 } }
  let bigStkCl ← claimDigestOfClaims (← IO.ofExcept (ixCertAccClaimsBytes bigStkStmt))
  let bigStkTrailer := encodeIxCertAccTrailer {
    proofMode := .zkF905, pinnedVkDigest64 := vkA.toBytes,
    statement := bigStkStmt, whirEnvelope := mkSyntheticWhirV2 true vkA bigStkCl
  }
  check "ix.cert ACC P1-2 rejects trailer maxStackBytes exceeding certified default 16 MiB"
    (!(verifyIxCertAccWith mockAcceptingBackend bigStkTrailer binCore {}).isOk)

  -- 1e. 1-bit binary tamper & statement metadata tamper fail closed!
  check "ix.cert ACC rejects 1-bit binary core tamper"
    (!(verifyIxCertAccWith mockAcceptingBackend certBytesTrans (flipBit binCore 5) certPolicy).isOk)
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

  -- 1f. Unpinned VK, wrong pinned VK, zero VK, mode mismatch, v1/v6, oversized fail closed!
  let unpinnedCert := encodeIxCertAccTrailer {
    certTrailerZk with
    pinnedVkDigest64 := unpinnedVk.toBytes
    whirEnvelope := mkSyntheticWhirV2 true unpinnedVk certClD
  }
  let zeroVkCert := encodeIxCertAccTrailer { certTrailerZk with pinnedVkDigest64 := zeroVkBytes }
  check "ix.cert ACC rejects unpinned VK (even if policy matches unpinned VK)"
    (!(verifyIxCertAccWith mockAcceptingBackend unpinnedCert binCore { expectedPinnedVk := unpinnedVk.toBytes }).isOk)
  check "ix.cert ACC rejects zero VK"
    (!(verifyIxCertAccWith mockAcceptingBackend zeroVkCert binCore { expectedPinnedVk := zeroVkBytes }).isOk)
  check "ix.cert ACC rejects F9 04 envelope inside zkF905 trailer"
    (!(decodeIxCertAccTrailer (encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := certWhirTrans })).isOk)
  check "ix.cert ACC rejects F9 04 trailer when requireZk := true"
    (!(verifyIxCertAccWith mockAcceptingBackend certBytesTrans binCore { certPolicy with requireZk := true }).isOk)
  let v1Cert := encodeIxCertAccTrailer { certTrailerZk with whirEnvelope := certWhirZk.set! 11 0x01 }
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

  -- === 2. P1-1 E2E Unified `ELF64 || 0xCC-sled || E9 24` Binary Verification ===
  let noteClaim64 := (Ix.Address.B2M16.root "ixcc/con-ix-native-elf/whir-acc-e2e-claim".toUTF8).toBytes
  let elfCore := mkSyntheticElfCore noteClaim64 1
  let elfCoreNormRoot := (Ix.Address.B2M16.root (zeroShdr elfCore)).toBytes
  let elfStmt : IxCertAccStatement := {
    binaryCoreB2M16 := elfCoreNormRoot
    sourceRootB2M16 := srcRoot
    compilerProfileTag := 1
    seccompPolicy := { seccompEnabled := true, allowedSyscallMask := 0x003F, maxStackBytes := 4194304 }
    abiTag := 2
  }
  let elfClD ← claimDigestOfClaims (← IO.ofExcept (ixCertAccClaimsBytes elfStmt))
  let elfTrailerTrans := encodeIxCertAccTrailer {
    proofMode := .transparentF904, pinnedVkDigest64 := vkA.toBytes,
    statement := elfStmt, whirEnvelope := mkSyntheticWhirV2 false vkA elfClD
  }
  let elfTrailerZk := encodeIxCertAccTrailer {
    proofMode := .zkF905, pinnedVkDigest64 := vkA.toBytes,
    statement := elfStmt, whirEnvelope := mkSyntheticWhirV2 true vkA elfClD
  }
  let elfImgTrans ← IO.ofExcept (attachElfIxCertTrailer elfCore elfTrailerTrans)
  let elfImgZk ← IO.ofExcept (attachElfIxCertTrailer elfCore elfTrailerZk)
  let elfPolicy : IxCertAccPolicy := {
    certPolicy with
    expectedNoteRoot? := some noteClaim64
  }
  check "E2E ELF64 || 0xCC-sled || E9 24 (F9 04) mock BoundHop4Backend accepts"
    ((verifyIxCertAccElfWith mockAcceptingBackend elfImgTrans elfPolicy).isOk)
  check "E2E ELF64 || 0xCC-sled || E9 24 (F9 05) mock BoundHop4Backend accepts"
    ((verifyIxCertAccElfWith mockAcceptingBackend elfImgZk { elfPolicy with requireZk := true }).isOk)
  check "E2E detached ELF64 core + E9 24 mock BoundHop4Backend accepts"
    ((verifyIxCertAccDetachedElfWith mockAcceptingBackend elfTrailerZk elfCore elfPolicy).isOk)
  check "E2E ELF64 || E9 24 production BoundVerifier rejects synthetic inner proof fail-closed"
    (!(verifyIxCertAccElf elfImgZk elfPolicy).isOk)
  -- E2E negative controls: 1-byte ELF core tamper, 1-byte 0xCC sled tamper, trailer swap, wrong/dup/missing PT_NOTE!
  check "E2E ELF64 || E9 24 rejects 1-byte ELF core code tamper"
    (!(verifyIxCertAccElfWith mockAcceptingBackend (flipBit elfImgZk (elfCore.size - 1)) elfPolicy).isOk)
  check "E2E ELF64 || E9 24 rejects 1-byte 0xCC RX page-tail sled tamper"
    (!(verifyIxCertAccElfWith mockAcceptingBackend (elfImgZk.set! (elfCore.size + 7) 0x90) elfPolicy).isOk)
  let swappedTrailerImg ← IO.ofExcept (attachElfIxCertTrailer elfCore certBytesZk)
  check "E2E ELF64 || E9 24 rejects swapped E9 24 trailer from different binary"
    (!(verifyIxCertAccElfWith mockAcceptingBackend swappedTrailerImg elfPolicy).isOk)
  check "E2E ELF64 || E9 24 rejects wrong expectedNoteRoot? (--acc-claim mismatch)"
    (!(verifyIxCertAccElfWith mockAcceptingBackend elfImgZk { elfPolicy with expectedNoteRoot? := some (flipBit noteClaim64 0) }).isOk)
  let elfCoreNoNote := mkSyntheticElfCore noteClaim64 0
  let noNoteStmt := { elfStmt with binaryCoreB2M16 := (Ix.Address.B2M16.root (zeroShdr elfCoreNoNote)).toBytes }
  let noNoteClD ← claimDigestOfClaims (← IO.ofExcept (ixCertAccClaimsBytes noNoteStmt))
  let noNoteTrailer := encodeIxCertAccTrailer {
    proofMode := .zkF905, pinnedVkDigest64 := vkA.toBytes,
    statement := noNoteStmt, whirEnvelope := mkSyntheticWhirV2 true vkA noNoteClD
  }
  let noNoteImg ← IO.ofExcept (attachElfIxCertTrailer elfCoreNoNote noNoteTrailer)
  check "E2E ELF64 || E9 24 rejects missing PT_NOTE when requireUniquePtNote := true"
    (!(verifyIxCertAccElfWith mockAcceptingBackend noNoteImg certPolicy).isOk)
  let elfCoreDupNote := mkSyntheticElfCore noteClaim64 2
  let dupNoteStmt := { elfStmt with binaryCoreB2M16 := (Ix.Address.B2M16.root (zeroShdr elfCoreDupNote)).toBytes }
  let dupNoteClD ← claimDigestOfClaims (← IO.ofExcept (ixCertAccClaimsBytes dupNoteStmt))
  let dupNoteTrailer := encodeIxCertAccTrailer {
    proofMode := .zkF905, pinnedVkDigest64 := vkA.toBytes,
    statement := dupNoteStmt, whirEnvelope := mkSyntheticWhirV2 true vkA dupNoteClD
  }
  let dupNoteImg ← IO.ofExcept (attachElfIxCertTrailer elfCoreDupNote dupNoteTrailer)
  check "E2E ELF64 || E9 24 unconditionally rejects duplicate (>1) PT_NOTE PHDRs"
    (!(verifyIxCertAccElfWith mockAcceptingBackend dupNoteImg { certPolicy with requireUniquePtNote := false }).isOk)

  -- === 3. `.ixffi` WHIR ACC (`E9 25 00 06`) positive & negative controls ===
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

  -- 3a. Codec round-trips & TagRegistry registration & cross-domain disjointness
  check "ixffi ACC header size == 333 + envLen" (ffiBytesZk.size == 333 + ffiWhirZk.size)
  checkOkEq "ixffi ACC F9 04 roundtrip" (decodeIxFfiAccTrailer ffiBytesTrans) ffiTrailerTrans
  checkOkEq "ixffi ACC F9 05 roundtrip" (decodeIxFfiAccTrailer ffiBytesZk) ffiTrailerZk
  checkOkEq "ixffi ACC TagRegistry peekHeaderProduction -> .ixFfiWhirAcc"
    (peekHeaderProduction ffiBytesZk) ⟨.ixFfiWhirAcc, some Ix.IxVersion.current, 4, none⟩
  check "cross-type prefix disjointness (E9 24 vs E9 25 vs E9 09 vs E9 17)"
    (!(decodeIxCertAccTrailer ffiBytesZk).isOk &&
     !(decodeIxFfiAccTrailer certBytesZk).isOk &&
     !(decodeIxCertAccTrailer (ByteArray.mk #[0xE9, 0x09, 0x00, 0x06, 0x01])).isOk &&
     !(decodeIxFfiAccTrailer (ByteArray.mk #[0xE9, 0x17, 0x00, 0x06, 0x01])).isOk)

  -- 3b. Mock accepting backend & live production BoundVerifier checks
  let ffiPolicy : IxFfiAccPolicy := {
    requireZk := false
    expectedFfiExport? := some ffiExpDig
    expectedAbiSignature? := some ffiAbiDig
    expectedSandboxManifest? := some ffiSbxDig
    expectedPinnedVk := vkA.toBytes
  }
  check "ixffi ACC F9 04 mock BoundHop4Backend accepts"
    ((verifyIxFfiAccWith mockAcceptingBackend ffiBytesTrans ffiBin ffiPolicy).isOk)
  check "ixffi ACC F9 05 mock BoundHop4Backend accepts"
    ((verifyIxFfiAccWith mockAcceptingBackend ffiBytesZk ffiBin { ffiPolicy with requireZk := true }).isOk)
  check "ixffi ACC F9 04 production BoundVerifier rejects synthetic/tampered proof"
    (!(verifyIxFfiAcc ffiBytesTrans ffiBin ffiPolicy).isOk)
  check "ixffi ACC F9 05 production BoundVerifier rejects synthetic/tampered proof"
    (!(verifyIxFfiAcc ffiBytesZk ffiBin ffiPolicy).isOk)

  -- 3c. Tamper rejection, P1-2 VK pinning & cross-domain replay rejection on .ixffi ACC
  let ffiVkC := encodeIxFfiAccTrailer {
    ffiTrailerZk with pinnedVkDigest64 := vkC.toBytes, whirEnvelope := mkSyntheticWhirV2 true vkC ffiClD
  }
  check "ixffi ACC P1-2 rejects alternate frozen VK (vkC) when policy pins default vkA"
    (!(verifyIxFfiAccWith mockAcceptingBackend ffiVkC ffiBin {}).isOk)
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
        ffiBin { expectedPinnedVk := unpinnedVk.toBytes }).isOk)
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
  IO.println "WhirAccTests: ALL PASS (.ix.cert E9 24 + E2E ELF64||0xCC||E9 24 + .ixffi E9 25 WHIR ACC roundtrip, disjointness, VK/policy pinning, and tamper-rejection verified)"
  return 0
