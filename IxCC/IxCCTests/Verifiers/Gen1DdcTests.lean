import IxCC.Verifiers.RecheckSelfHost
import IxCC.Verifiers.IxckVerifySelfHost
import IxCC.X86.Exe.Write

/-!
# Gen-1 Diverse Double-Compilation (`DDC`) & Self-Hosted Verifier Tests (`W4-C`)

Proves and verifies:
1. Bit-for-bit reproducibility & identical 64-byte `B2M16` digest between two
   independent ELF64 + `.ix.cert` trailer emitters (`X86.Exe.Cert.attachTrailerRaw`
   vs. clean-room System V gABI `specAttachTrailer`).
2. Real static Linux `x86-64` ELF64 executable emitted through `IxCC.X86.Exe.planFor`
   + `assembleFor` (`mov rax, 60; mov rdi, 0; syscall; ud2`), zero `PT_INTERP`,
   zero `PT_DYNAMIC`, non-writable `PF_R | PF_X` `PT_LOAD`, strict `0xCC` RX tail
   sled, verified end-to-end by `RecheckSelfHost.verifyRecheckImage`.
3. Fail-closed rejections across 1-bit ELF core tamper, `0xCC` sled smuggling,
   `E9 09` digest tamper, property-claim mismatch, injected `PT_DYNAMIC`/`PT_INTERP`,
   and malformed inner `Recheck` `BinaryCert` & `IxckVerifySelfHost` binding digest.
4. Canonical `IxON` `E9 0F 00 06` (`VerifyReport`) binary report emission (zero JSON).
-/

set_option autoImplicit false

namespace IxCCTests.Verifiers.Gen1DdcTests

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Verifiers.RecheckSelfHost
open IxCC.Verifiers.IxckVerifySelfHost

/-! ## Axiom fences (strictly standard axioms) -/

/--
info: 'IxCC.Verifiers.RecheckSelfHost.checkElfStaticNoRust_no_dynamic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.RecheckSelfHost.checkElfStaticNoRust_no_dynamic

/--
info: 'IxCC.Verifiers.RecheckSelfHost.checkElfStaticNoRust_no_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.RecheckSelfHost.checkElfStaticNoRust_no_interp

/-- info: 'IxCC.Verifiers.RecheckSelfHost.checkElfStaticNoRust_has_rx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Verifiers.RecheckSelfHost.checkElfStaticNoRust_has_rx

/--
info: 'IxCC.Verifiers.RecheckSelfHost.verifyRecheckImage_rejects_dynamic_or_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.RecheckSelfHost.verifyRecheckImage_rejects_dynamic_or_interp

/--
info: 'IxCC.Verifiers.RecheckSelfHost.verifyRecheckImage_ok_implies_static_and_unified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.RecheckSelfHost.verifyRecheckImage_ok_implies_static_and_unified

/--
info: 'IxCC.Verifiers.RecheckSelfHost.ixccRecheckExitCode_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.RecheckSelfHost.ixccRecheckExitCode_eq_zero_iff

/--
info: 'IxCC.Verifiers.IxckVerifySelfHost.hashB2M16Key_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.IxckVerifySelfHost.hashB2M16Key_size

/--
info: 'IxCC.Verifiers.IxckVerifySelfHost.verifyIxckBindingV1_rejects_bad_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.IxckVerifySelfHost.verifyIxckBindingV1_rejects_bad_digest

/--
info: 'IxCC.Verifiers.IxckVerifySelfHost.verifyIxckBindingV1_ok_implies_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.IxckVerifySelfHost.verifyIxckBindingV1_ok_implies_admitted

/--
info: 'IxCC.Verifiers.IxckVerifySelfHost.verifyIxckAdmissionV1_ok_implies_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.IxckVerifySelfHost.verifyIxckAdmissionV1_ok_implies_checked

/--
info: 'IxCC.Verifiers.IxckVerifySelfHost.ixckVerifyExitCode_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Verifiers.IxckVerifySelfHost.ixckVerifyExitCode_eq_zero_iff

/-! ## Clean-room independent gABI ELF64 trailer spec (`DDC` Path B) -/

private def specLeBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: specLeBytes k (n / 256)

private def specAlign (x a : Nat) : Nat := (x + a - 1) / a * a

private def specShstrtab : ByteArray :=
  -- "\0.ix.cert\0.shstrtab\0"
  ByteArray.mk #[
    0,
    46, 105, 120, 46, 99, 101, 114, 116, 0,
    46, 115, 104, 115, 116, 114, 116, 97, 98, 0
  ]

private def specShdr (nameOff shType shFlags shAddr shOff shSize shLink shInfo shAlign shEnt : Nat) :
    List UInt8 :=
  specLeBytes 4 nameOff ++ specLeBytes 4 shType ++ specLeBytes 8 shFlags ++
    specLeBytes 8 shAddr ++ specLeBytes 8 shOff ++ specLeBytes 8 shSize ++
    specLeBytes 4 shLink ++ specLeBytes 4 shInfo ++ specLeBytes 8 shAlign ++
    specLeBytes 8 shEnt

/-- Clean-room ELF64 `.ix.cert` v1 trailer emitter (independent of `X86.Exe.Cert.attachTrailerRaw`). -/
def specAttachTrailer (core payload : ByteArray) : ByteArray :=
  if core.size < 64 then core
  else
    let pageEnd := specAlign core.size 4096
    let sled := ByteArray.mk (Array.replicate (pageEnd - core.size) 0xCC)
    let shstrOff := pageEnd + payload.size
    let shstrEnd := shstrOff + specShstrtab.size
    let shoff := specAlign shstrEnd 8
    let shPad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0x00)
    let patched :=
      core.extract 0 40 ++
      ByteArray.mk (specLeBytes 8 shoff).toArray ++
      core.extract 48 60 ++
      ByteArray.mk (specLeBytes 2 3 ++ specLeBytes 2 2).toArray ++
      core.extract 64 core.size
    let sht := ByteArray.mk (
      specShdr 0 0 0 0 0 0 0 0 0 0 ++
      specShdr 1 1 0 0 pageEnd payload.size 0 0 8 0 ++
      specShdr 10 3 0 0 shstrOff specShstrtab.size 0 0 1 0
    ).toArray
    patched ++ sled ++ payload ++ specShstrtab ++ shPad ++ sht

private theorem ofNat_mod_256 (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [UInt8.ofNat, BitVec.toNat_ofNat]))

private theorem specLe2_eq (n : Nat) : specLeBytes 2 n = IxCC.X86.Exe.le16 n := by
  simp [specLeBytes, IxCC.X86.Exe.le16, ofNat_mod_256]

private theorem specLe4_eq (n : Nat) : specLeBytes 4 n = IxCC.X86.Exe.le32 n := by
  simp [specLeBytes, IxCC.X86.Exe.le32, List.range_succ, Nat.div_div_eq_div_mul, ofNat_mod_256]

private theorem specLe8_eq (n : Nat) : specLeBytes 8 n = IxCC.X86.Exe.le64 n := by
  simp [specLeBytes, IxCC.X86.Exe.le64, List.range_succ, Nat.div_div_eq_div_mul, ofNat_mod_256]

/-- **DDC byte-for-byte equivalence:** for every ELF64 core (`64 ≤ core.size`) and payload,
the clean-room gABI emitter `specAttachTrailer` produces the exact same bytes as
`IxCC.X86.Exe.Cert.attachTrailerRaw`. -/
theorem specAttachTrailer_eq_attachTrailerRaw {core payload : ByteArray} (hsz : 64 ≤ core.size) :
    specAttachTrailer core payload = IxCC.X86.Exe.Cert.attachTrailerRaw core payload := by
  have hnotlt : ¬ core.size < 64 := by omega
  have halign : ∀ x a, specAlign x a = IxCC.X86.Exe.alignUp x a := fun _ _ => rfl
  have hshstr : specShstrtab = IxCC.X86.Exe.Cert.shstrtabBytes := rfl
  have hshdr : ∀ a b c d e f g h i j,
      specShdr a b c d e f g h i j = IxCC.X86.Exe.Cert.shdrBytes a b c d e f g h i j := by
    intros
    simp only [specShdr, IxCC.X86.Exe.Cert.shdrBytes, specLe4_eq, specLe8_eq]
  unfold specAttachTrailer IxCC.X86.Exe.Cert.attachTrailerRaw IxCC.X86.Exe.Cert.patchShdr
    IxCC.X86.Exe.Cert.sectionTableBytes
  simp only [hnotlt, ↓reduceIte, halign, hshstr, hshdr, specLe2_eq, specLe8_eq]
  rfl

/-- **DDC digest-equivalence corollary:** both independent emitters always yield identical
64-byte `B2M16` digests on every valid ELF64 core (`64 ≤ core.size`) and payload. -/
theorem ddc_spec_b2m16_eq_attachTrailerRaw {core payload : ByteArray} (hsz : 64 ≤ core.size) :
    IxCC.Crypto.B2M16.AddressV1.b2m16Pure (specAttachTrailer core payload) =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.attachTrailerRaw core payload) := by
  rw [specAttachTrailer_eq_attachTrailerRaw hsz]

/--
info: 'IxCCTests.Verifiers.Gen1DdcTests.specAttachTrailer_eq_attachTrailerRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCCTests.Verifiers.Gen1DdcTests.specAttachTrailer_eq_attachTrailerRaw

/--
info: 'IxCCTests.Verifiers.Gen1DdcTests.ddc_spec_b2m16_eq_attachTrailerRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCCTests.Verifiers.Gen1DdcTests.ddc_spec_b2m16_eq_attachTrailerRaw

/-! ## Real static zero-Rust Linux `x86-64` executable emitted via `IxCC.X86.Exe` -/

private def staticExit0Frame : IxCC.X86.Exe.Frame where
  data := fun _ => ByteArray.empty
  code := fun _ => {
    blocks := #[{
      instructions := #[
        .instr (IxCC.X86.Instr.mov .w64 .rax (.imm 60)),
        .instr (IxCC.X86.Instr.mov .w64 .rdi (.imm 0)),
        .syscall,
        .ud2
      ]
      terminator := .ret
    }]
  }
  exports := []
  segments := []

private def dummyParts : IxCC.X86.Exe.ObjectParts where
  text := ByteArray.mk #[0xC3]
  note := ByteArray.mk #[0x00, 0x00, 0x00, 0x00]
  offsets := []

def emitStaticSelfHostCore : Except String ByteArray := do
  let pl ← (IxCC.X86.Exe.planFor staticExit0Frame dummyParts).mapError (·.render)
  pure (IxCC.X86.Exe.assembleFor staticExit0Frame dummyParts pl)

private def propClaim : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure "w4c-gen1-ddc-property-v1".toUTF8

private def secretClaim : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure "w4c-gen1-ddc-secret-v1".toUTF8

private def commSlot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.commV1Commit secretClaim propClaim

private def innerLegacyCert : ByteArray :=
  encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false, functions := [], order := [] }

private def mkUnifiedPayload (core : ByteArray) (kind : PayloadKind := .recheckCert)
    (inner : ByteArray := innerLegacyCert) (comm? : Option IxCC.Crypto.B2M16.AddressV1 := none) :
    ByteArray :=
  encodeUnifiedV1 {
    kind
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr core)
      publicPropertyClaim := propClaim
      isaFeatureMask := 0x07
      ctVerified := false
      bounds := { maxStackBytes := 65536, seccompEnabled := true, allowedSyscallMask := 0x0B }
      privateComm? := comm?
      innerPayload := inner
    }
  }

def buildDdcImages : Except String (ByteArray × ByteArray × ByteArray) := do
  let core ← emitStaticSelfHostCore
  let payload := mkUnifiedPayload core
  let imgA ← (IxCC.X86.Exe.Cert.attachTrailer core payload).mapError (·.render)
  let imgB := specAttachTrailer core payload
  pure (core, imgA, imgB)

private def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then bs.set! i (bs.data[i] ^^^ 0x01) else bs

def checkAll : IO ByteArray := do
  let (core, imgA, imgB) ← IO.ofExcept buildDdcImages
  -- 1. Gen-0 vs independent gABI Path B byte-for-byte & B2M16 parity
  unless imgA == imgB do
    throw (IO.userError "DDC mismatch: attachTrailerRaw != specAttachTrailer bytes")
  let digA := IxCC.Crypto.B2M16.AddressV1.b2m16Pure imgA
  let digB := IxCC.Crypto.B2M16.AddressV1.b2m16Pure imgB
  unless digA == digB && digA.hash.size == 64 do
    throw (IO.userError "DDC mismatch: B2M16 digests differ")
  let payload := mkUnifiedPayload core
  unless IxCC.X86.Exe.Cert.checkTrailer core payload imgA do
    throw (IO.userError "checkTrailer failed on emitted static self-host executable")

  -- 2. Positive RecheckSelfHost checks (0x01 recheckCert, 0x02 F9 00, 0x03 F9 02)
  let sum1 ← IO.ofExcept (verifyRecheckImage imgA (some propClaim))
  unless sum1.staticZeroInterpZeroDynamic && sum1.kind == .recheckCert &&
      ixccRecheckExitCode imgA (some propClaim) == 0 do
    throw (IO.userError "verifyRecheckImage failed on valid 0x01 image")
  let imgF900 ← IO.ofExcept ((IxCC.X86.Exe.Cert.attachTrailer core
    (mkUnifiedPayload core .transparentPqArg (ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]) (some commSlot))).mapError (·.render))
  let sum2 ← IO.ofExcept (verifyRecheckImage imgF900 (some propClaim))
  unless sum2.kind == .transparentPqArg && sum2.hasPrivateComm do
    throw (IO.userError "verifyRecheckImage failed on valid 0x02 F9 00 image")
  let imgF902 ← IO.ofExcept ((IxCC.X86.Exe.Cert.attachTrailer core
    (mkUnifiedPayload core .zkPqArg (ByteArray.mk #[0xF9, 0x02, 0x00, 0x06]) (some commSlot))).mapError (·.render))
  let sum3 ← IO.ofExcept (verifyRecheckImage imgF902 (some propClaim))
  unless sum3.kind == .zkPqArg && sum3.hasPrivateComm do
    throw (IO.userError "verifyRecheckImage failed on valid 0x03 F9 02 image")

  -- 3. Fail-closed negative controls (core, 0xCC sled, E9 09 digest, propClaim, inner cert incl. garbage/short, PT_DYNAMIC/PT_INTERP)
  let wrongProp := IxCC.Crypto.B2M16.AddressV1.b2m16Pure "wrong-prop".toUTF8
  let badInnerImg ← IO.ofExcept ((IxCC.X86.Exe.Cert.attachTrailer core
    (mkUnifiedPayload core .recheckCert (ByteArray.mk #[0xE9, 0x09, 0xFF, 0x00]))).mapError (·.render))
  let garbageInnerImg ← IO.ofExcept ((IxCC.X86.Exe.Cert.attachTrailer core
    (mkUnifiedPayload core .recheckCert (ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF]))).mapError (·.render))
  let shortE9InnerImg ← IO.ofExcept ((IxCC.X86.Exe.Cert.attachTrailer core
    (mkUnifiedPayload core .recheckCert (ByteArray.mk #[0xE9]))).mapError (·.render))
  unless !(verifyRecheckImage (flipByte imgA 80)).isOk &&
         !(verifyRecheckImage (flipByte imgA core.size)).isOk &&
         !(verifyRecheckImage (flipByte imgA 4116)).isOk &&
         !(verifyRecheckImage imgA (some wrongProp)).isOk &&
         !(verifyRecheckImage badInnerImg (some propClaim)).isOk &&
         !(verifyRecheckImage garbageInnerImg (some propClaim)).isOk &&
         !(verifyRecheckImage shortE9InnerImg (some propClaim)).isOk &&
         ixccRecheckExitCode (flipByte imgA core.size) == 1 &&
         ixccRecheckExitCode garbageInnerImg (some propClaim) == 1 &&
         ixccRecheckExitCode shortE9InnerImg (some propClaim) == 1 do
    throw (IO.userError "fail-closed tamper rejection failed in RecheckSelfHost")
  let some v := IxCC.X86.Exe.Read.parse core
    | throw (IO.userError "unreadable core")
  let dynPh : IxCC.X86.Exe.Read.ProgramHeader :=
    { kind := 2, flags := 6, offset := 0, address := 0, physical := 0, fileSize := 0, memorySize := 0, alignment := 8 }
  let interpPh : IxCC.X86.Exe.Read.ProgramHeader :=
    { kind := 3, flags := 4, offset := 0, address := 0, physical := 0, fileSize := 0, memorySize := 0, alignment := 1 }
  unless checkElfStaticNoRust core.size v.programs &&
         !checkElfStaticNoRust core.size (dynPh :: v.programs) &&
         !checkElfStaticNoRust core.size (interpPh :: v.programs) do
    throw (IO.userError "checkElfStaticNoRust failed to reject PT_DYNAMIC/PT_INTERP")

  -- 4. IxckVerifySelfHost positive RoleTable admission & fail-closed binding checks
  let emptyTable : Ix.Kernel.RoleTable :=
    { version := Ix.Kernel.specVersion, bound := #[], evidence := #[] }
  let validBindBytes := emptyTable.toBytes
  let validBindDig := IxCC.Crypto.B2M16.AddressV1.b2m16Pure validBindBytes
  let admitted ← IO.ofExcept (verifyIxckBindingV1 validBindDig validBindBytes)
  unless admitted.version == Ix.Kernel.specVersion &&
         admitted.bound.isEmpty && admitted.evidence.isEmpty do
    throw (IO.userError "IxckVerifySelfHost returned unexpected RoleTable")
  let fakeBind := ByteArray.mk #[0x01, 0x02, 0x03]
  let bindDig := IxCC.Crypto.B2M16.AddressV1.b2m16Pure fakeBind
  unless (hashB2M16Key fakeBind).hash.size == 64 &&
         !(verifyIxckBindingV1 wrongProp validBindBytes).isOk &&
         !(verifyIxckBindingV1 wrongProp fakeBind).isOk &&
         !(verifyIxckBindingV1 bindDig fakeBind).isOk do
    throw (IO.userError "IxckVerifySelfHost binding negative check failed")

  pure imgA

def runAndEmit (exePath reportPath : String) : IO Unit := do
  let imgA ← checkAll
  IO.FS.writeBinFile exePath imgA
  let digHex := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure imgA).toHex
  let report := encodeVerifyReportE90F true 0 "w4c-gen1-ddc"
    "ixcc-recheck+ixck-verify" (some digHex)
    s!"W4-C DDC PASS: imgBytes={imgA.size} static_zero_interp_zero_dynamic=true paths=2/2"
  IO.FS.writeBinFile reportPath report
  IO.println s!"W4C_GEN1_DDC_OK imgBytes={imgA.size} reportBytes={report.size} b2m16={digHex.take 16}..."

end IxCCTests.Verifiers.Gen1DdcTests
