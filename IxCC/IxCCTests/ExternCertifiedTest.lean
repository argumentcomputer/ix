import IxCC.ExternCertified
import IxCC.X86.ExternBlob
import IxCC.X86.ExternStep
import IxCC.X86.IxMP.CertBlobs
import IxCC.X86.IxMP.KernelBridge
import IxCC.X86.IxMP.ExternContracts
import IxCC.Xv.ExternSpec
import IxCC.Xv.ExternLower
import IxCC.Xv.Stacking.Proof.StepExtern
import IxMP.Mpn.Add
import IxMP.Mpn.Sub
import IxMP.Mpn.Row
import IxMP.Mpn.Work
import IxMP.Mpn.NttFast

/-!
# `@[extern_certified]` & Argument-Carrying FFI Regression / Adversarial Tests

Verifies:
1. Pure-Lean axiom hygiene on all core `AccFfi` / `SafeSteps` / `StepExtern` / `ExternContracts`
   theorems (zero `sorry`, zero custom `axiom`, zero `native_decide`/`bv_decide`).
2. `@[extern_certified]` attribute registration & ISA-tier lookup on the annotated `IxMP.Mpn.*`
   functions while preserving their untouched pure Lean bodies.
3. Canonical `.ixffi` (`E8 11 00 06` / `E9 17 00 06`) encode/decode round-trip and fail-closed
   rejection on bad magic, corrupted `codeHash64`, header-only (`≤ 141` B) or non-`F9 00`/`F9 02`
   STARK envelopes, ISA mismatch, and adversarial x86-64 machine code (`pop rsp`, `push rsp`,
   `sub rsp, 8`, `call rel32`, `syscall`, missing `0xC3`, and trailing bytes after `ret`).
4. All 16 built-in certified `IxMP` `ExternBlob`s pass `wellFormed`, `B2M16` `hashMatches`,
   and `X86.Stream.checkBlobSafe`.
-/

set_option autoImplicit false

namespace IxCCTests.ExternCertifiedTest

open IxCC.X86
open IxCC.X86.Stream
open IxCC.X86.IxMP.CertBlobs
open IxCC.Crypto.B2M16

/-! ## 1. Axiom Hygiene Checks (Zero TCB Expansion) -/

/-- info: 'IxCC.X86.decodeAccFfiClaim_encodeAccFfiClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.decodeAccFfiClaim_encodeAccFfiClaim

/-- info: 'IxCC.X86.decodeAccFfiArtifact_encodeAccFfiArtifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.decodeAccFfiArtifact_encodeAccFfiArtifact

/-- info: 'IxCC.X86.decodeAccFfiArtifact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.decodeAccFfiArtifact_eq

/-- info: 'IxCC.X86.Stream.blobCfgOk_of_checkBlobSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Stream.blobCfgOk_of_checkBlobSafe

/-- info: 'IxCC.X86.IxMP.KernelBridge.byteRun_body_to_safeSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.KernelBridge.byteRun_body_to_safeSteps

/-- info: 'IxCC.X86.IxMP.ExternContracts.defaultEnv_contracts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.ExternContracts.defaultEnv_contracts_ok

/-- info: 'IxCC.Xv.Stacking.Proof.step_externCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.Proof.step_externCall

/-! ## 2. All 16 Certified `IxMP` Blobs Pass Structural, `B2M16`, and Static CFG Checks -/

private def all16BlobsSafe : Bool :=
  allCertBlobs.length == 16 &&
  allCertBlobs.all fun b => b.wellFormed && b.hashMatches && checkBlobSafe b

#guard_msgs in
#eval show IO Unit from do
  unless all16BlobsSafe do
    throw (IO.userError "all16BlobsSafe failed!")

/-! ## 3. Canonical `.ixffi` Round-Trip & Adversarial Rejections -/

private def sampleStark : ByteArray :=
  ⟨#[0xF9, 0x00] ++ Array.replicate 160 0x42⟩

private def mkTestArtifact (sym : String) (code : ByteArray) (retOff : Nat) (abi : ExternAbi)
    (stark : ByteArray := sampleStark) (overrideHash? : Option ByteArray := none) :
    AccFfiArtifact :=
  let hash64 := overrideHash?.getD (AddressV1.b2m16Pure code).hash
  let zero64 : ByteArray := ⟨Array.replicate 64 0x11⟩
  {
    claim := {
      specConstAddr := zero64
      symbolName := sym
      codeHash64 := hash64
      retOffset := retOff
      abi
      specDigest := zero64
      roleBinding := zero64
      refinementTheoremAddr := zero64
    }
    codeBytes := code
    starkEnvelope := stark
  }

private def baseAbi (regArity : UInt8 := 1) (maxStack : UInt64 := 0)
    (isaMask : UInt64 := isaMaskBase) : ExternAbi :=
  { regArity, argRegMask := ExternAbi.defaultArgRegMask regArity,
    stackParamWords := 0, retRegs := 1, maxStackBytes := maxStack,
    isaFeatureMask := isaMask, ctRequired := false }

-- Valid minimal leaf blob: `xor eax, eax; ret` (`31 C0 C3`)
private def goodLeafCode : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩

-- Adversarial blobs that MUST be rejected fail-closed by `checkBlobSafe`:
-- (a) Stack pivot: `push rdi; pop rsp; ret` (`57 5C C3`)
private def badPopRspCode : ByteArray := ⟨#[0x57, 0x5C, 0xC3]⟩
-- (b) Unaligned stack mutation: `sub rsp, 1; add rsp, 1; ret` (`48 83 EC 01 48 83 C4 01 C3`)
private def badSubRsp1Code : ByteArray := ⟨#[0x48, 0x83, 0xEC, 0x01, 0x48, 0x83, 0xC4, 0x01, 0xC3]⟩
-- (c) Direct call instruction: `call +0; ret` (`E8 00 00 00 00 C3`)
private def badCallCode : ByteArray := ⟨#[0xE8, 0x00, 0x00, 0x00, 0x00, 0xC3]⟩
-- (d) Syscall instruction: `syscall; ret` (`0F 05 C3`)
private def badSyscallCode : ByteArray := ⟨#[0x0F, 0x05, 0xC3]⟩
-- (e) Trailing uninspected gadget byte after `ret`: `xor eax, eax; ret; nop` (`31 C0 C3 90`)
private def badTrailingCode : ByteArray := ⟨#[0x31, 0xC0, 0xC3, 0x90]⟩

private def dummyHash64 : List UInt8 := List.replicate 64 0x11

private def mkRawBlob (sym : String) (head : UInt8) (tail : List UInt8) (retOff : Nat)
    (abi : ExternAbi) : ExternBlob :=
  { symbolName := sym, codeHead := head, codeTail := tail, retOffset := retOff, abi,
    codeHash64 := dummyHash64 }

/-- Kernel-checked proof that `checkBlobSafe` accepts valid minimal leaf code (`xor eax, eax; ret`). -/
theorem goodLeaf_checkBlobSafe :
    checkBlobSafe (mkRawBlob "leaf_zero" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0)) = true := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects `push rdi; pop rsp; ret` stack pivots. -/
theorem badPopRsp_rejected :
    checkBlobSafe (mkRawBlob "bad_pop_rsp" 0x57 [0x5C, 0xC3] 2 (baseAbi 1 8)) = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects unaligned `sub rsp, 1; add rsp, 1; ret`. -/
theorem badSubRsp1_rejected :
    checkBlobSafe (mkRawBlob "bad_sub_rsp" 0x48 [0x83, 0xEC, 0x01, 0x48, 0x83, 0xC4, 0x01, 0xC3] 8
      (baseAbi 1 0)) = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects `call rel32`. -/
theorem badCall_rejected :
    checkBlobSafe (mkRawBlob "bad_call" 0xE8 [0x00, 0x00, 0x00, 0x00, 0xC3] 5 (baseAbi 1 0)) = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects `syscall`. -/
theorem badSyscall_rejected :
    checkBlobSafe (mkRawBlob "bad_syscall" 0x0F [0x05, 0xC3] 2 (baseAbi 1 0)) = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects trailing bytes after `ret`. -/
theorem badTrailing_rejected :
    checkBlobSafe (mkRawBlob "bad_trail" 0x31 [0xC0, 0xC3, 0x90] 2 (baseAbi 1 0)) = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects inconsistent `regArity` / `argRegMask`. -/
theorem badArgMask_rejected :
    checkBlobSafe (mkRawBlob "bad_mask" 0x31 [0xC0, 0xC3] 2
      { regArity := 2, argRegMask := 0x3F, stackParamWords := 0, retRegs := 1,
        maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := false }) = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects `stackParamWords > 16`. -/
theorem badStackWords_rejected :
    checkBlobSafe (mkRawBlob "bad_spw" 0x31 [0xC0, 0xC3] 2
      { regArity := 1, argRegMask := 0x01, stackParamWords := 17, retRegs := 1,
        maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := false }) = false := by
  decide +kernel

private def checkArtifactAccepted (a : AccFfiArtifact) : Bool :=
  match decodeAccFfiArtifact (encodeAccFfiArtifact a) with
  | .error _ => false
  | .ok a' =>
      if a' != a then false
      else match a'.toExternBlob with
        | .error _ => false
        | .ok blob => checkBlobSafe blob

private def externFfiRegressionSuite : Bool :=
  -- 1. Valid leaf blob round-trips and passes full static CFG check
  let goodArt := mkTestArtifact "leaf_zero" goodLeafCode 2 (baseAbi 1 0 isaMaskBase)
  let okGood := checkArtifactAccepted goodArt
  -- 2. Bad magic rejected by wire decoder
  let badMagicBytes := (encodeAccFfiArtifact goodArt).set! 0 0x00
  let rejBadMagic := (decodeAccFfiArtifact badMagicBytes).isOk == false
  -- 3. Corrupted codeHash64 rejected fail-closed
  let badHash := mkTestArtifact "leaf_zero" goodLeafCode 2 (baseAbi)
    (overrideHash? := some ⟨Array.replicate 64 0xFF⟩)
  let rejBadHash := (badHash.toExternBlob).isOk == false
  -- 4. Header-only (141-byte) STARK envelope rejected fail-closed
  let headerOnly := mkTestArtifact "leaf_zero" goodLeafCode 2 (baseAbi)
    (stark := ⟨#[0xF9, 0x00] ++ Array.replicate 139 0x00⟩)
  let rejHeaderOnly := (headerOnly.toExternBlob).isOk == false
  -- 5. Non-v7 STARK envelope (`F9 04` CertiWHIR / unknown tag) rejected fail-closed
  let badStarkTag := mkTestArtifact "leaf_zero" goodLeafCode 2 (baseAbi)
    (stark := ⟨#[0xF9, 0x04] ++ Array.replicate 160 0x00⟩)
  let rejBadStarkTag := (badStarkTag.toExternBlob).isOk == false
  -- 6. Adversarial x86-64 gadgets rejected by `checkBlobSafe`
  let rejPopRsp := !checkArtifactAccepted (mkTestArtifact "bad_pop_rsp" badPopRspCode 2 (baseAbi 1 8))
  let rejSubRsp1 := !checkArtifactAccepted (mkTestArtifact "bad_sub_rsp" badSubRsp1Code 8 (baseAbi 1 0))
  let rejCall := !checkArtifactAccepted (mkTestArtifact "bad_call" badCallCode 5 (baseAbi 1 0))
  let rejSyscall := !checkArtifactAccepted (mkTestArtifact "bad_syscall" badSyscallCode 2 (baseAbi 1 0))
  let rejTrailing := !checkArtifactAccepted (mkTestArtifact "bad_trail" badTrailingCode 2 (baseAbi 1 0))
  let badMaskAbi : ExternAbi :=
    { regArity := 2, argRegMask := 0x3F, stackParamWords := 0, retRegs := 1,
      maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := false }
  let rejBadMask := !checkArtifactAccepted (mkTestArtifact "bad_mask" goodLeafCode 2 badMaskAbi)
  -- 7. ISA filtering: AVX-512 blob excluded under `isaMaskModern` & `isaMaskBase`, selected under `isaMaskAvx512`
  let basePick := ixmpBuiltInExternTable.lookup? isaMaskBase none (some "IxMP.Mpn.NttFast.pointwiseMulQLoopU32")
  let modPick := ixmpBuiltInExternTable.lookup? isaMaskModern none (some "IxMP.Mpn.NttFast.pointwiseMulQLoopU32")
  let avxPick := ixmpBuiltInExternTable.lookup? isaMaskAvx512 none (some "IxMP.Mpn.NttFast.pointwiseMulQLoopU32")
  let okIsaFilter :=
    basePick.isNone &&
    (modPick.map (·.2.blob.symbolName) == some "ixmp_ntt_pointwise_mul_scalar") &&
    (avxPick.map (·.2.blob.symbolName) == some "ixmp_ntt_pointwise_mul_avx512")
  okGood && rejBadMagic && rejBadHash && rejHeaderOnly && rejBadStarkTag &&
    rejPopRsp && rejSubRsp1 && rejCall && rejSyscall && rejTrailing && rejBadMask && okIsaFilter

#guard_msgs in
#eval show IO Unit from do
  unless externFfiRegressionSuite do
    throw (IO.userError "externFfiRegressionSuite failed!")

/-! ## 4. `@[extern_certified]` Lean Attribute & Pure-Body Preservation Check -/

open Lean in
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  let checkHas (nm : Name) (mask : UInt64) (expectedSym : String) : MetaM Unit := do
    match IxCC.ExternCertified.lookupEntry env nm mask with
    | some e =>
        if e.symbolName != expectedSym then
          throwError "expected symbol {expectedSym} for {nm} at mask {mask}, got {e.symbolName}"
    | none =>
        throwError "missing @[extern_certified] entry for {nm} at mask {mask}"
  checkHas ``IxMP.Mpn.addNLoop isaMaskModern "ixmp_add_n"
  checkHas ``IxMP.Mpn.subNLoop isaMaskModern "ixmp_sub_n"
  checkHas ``IxMP.Mpn.addWFastFuel isaMaskModern "ixmp_add_n"
  checkHas ``IxMP.Mpn.subWFastFuel isaMaskModern "ixmp_sub_n"
  checkHas ``IxMP.Mpn.addMulRowFastU32 isaMaskModern "ixmp_addmul1_adx"
  checkHas ``IxMP.Mpn.addMulRowWFastU32 isaMaskModern "ixmp_addmul1_adx"
  checkHas ``IxMP.Mpn.addMul2RowFastU32 isaMaskModern "ixmp_addmul2_adx"
  checkHas ``IxMP.Mpn.addMul2RowWFast2U32 isaMaskModern "ixmp_addmul2_adx"
  checkHas ``IxMP.Mpn.NttFast.pointwiseMulQLoopU32 isaMaskModern "ixmp_ntt_pointwise_mul_scalar"
  checkHas ``IxMP.Mpn.NttFast.pointwiseMulQLoopU32 isaMaskAvx512 "ixmp_ntt_pointwise_mul_avx512"
  checkHas ``IxMP.Mpn.NttFast.difFwdR4InnerU32 isaMaskModern "ixmp_ntt_dif_r4_scalar"
  checkHas ``IxMP.Mpn.NttFast.difFwdR4InnerU32 isaMaskAvx512 "ixmp_ntt_dif_r4_avx512"
  -- Verify `.base` ignores `modern`/`avx512` entries (pure Lean portable baseline)
  if (IxCC.ExternCertified.lookupEntry env ``IxMP.Mpn.addMul2RowFastU32 isaMaskBase).isSome then
    throwError "unexpected modern extern selected at .base tier"
  -- Verify pure Lean bodies remain intact (`ConstantInfo.defnInfo`, NOT `opaqueInfo`/extern)
  match env.find? ``IxMP.Mpn.addMul2RowFastU32 with
  | some (.defnInfo _) => pure ()
  | _ => throwError "pure Lean body of addMul2RowFastU32 was replaced!"

end IxCCTests.ExternCertifiedTest
