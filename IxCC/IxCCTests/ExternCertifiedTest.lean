import IxCC.ExternCertified
import IxCC.Cli
import IxCC.Exe.Cert.CellsGrounded
import IxCC.Src.AutoHints
import IxCC.X86.ExternBlob
import IxCC.X86.ExternStep
import IxCC.X86.IxMP.CertBlobs
import IxCC.X86.IxMP.KernelBridge
import IxCC.X86.IxMP.ExternContracts
import IxCC.Xv.ExternSpec
import IxCC.Xv.ExternLower
import IxCC.Xv.Stacking.Proof.StepExtern
import IxCCTests.Support.Bound
import IxCCTests.IxonV3.Builder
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

/--
info: 'IxCC.X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty

/-- info: 'IxCC.Xv.ExternLower.run_grounded_ignores_addrNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.ExternLower.run_grounded_ignores_addrNames

/--
info: 'IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns_refines

/-- info: 'IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns_parts

/--
info: 'IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesWithExterns_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesWithExterns_refines

/--
info: 'IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesWithExterns_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesWithExterns_parts

/--
info: 'IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns_refines

/--
info: 'IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4WithExterns_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4WithExterns_refines

/-! ## 2. All 16 Certified `IxMP` Blobs Pass Structural, `B2M16`, and Static CFG Checks -/

private def all16BlobsSafe : Bool :=
  allCertBlobs.length == 16 &&
  blobAddN.abi.ctRequired &&
  blobSubN.abi.ctRequired &&
  blobAddMul1Adx.abi.ctRequired &&
  blobAddMul2Adx.abi.ctRequired &&
  pinnedCertBlobHashes.all (fun (b, expectedHash) => b.codeHash64 == expectedHash) &&
  allCertBlobs.all fun b => b.wellFormed && b.hashMatches && checkBlobSafe b && isCertifiedBuiltInBlob b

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
    (isaMask : UInt64 := isaMaskBase) (ctRequired : Bool := false) : ExternAbi :=
  { regArity, argRegMask := ExternAbi.defaultArgRegMask regArity,
    stackParamWords := 0, retRegs := 1, maxStackBytes := maxStack,
    isaFeatureMask := isaMask, ctRequired }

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
-- (f) Return-address overwrite: `mov [rsp], rdi; ret` (`48 89 3C 24 C3`)
private def badWriteRspCode : ByteArray := ⟨#[0x48, 0x89, 0x3C, 0x24, 0xC3]⟩
-- (g) Stack-alias overwrite: `lea rax, [rsp]; mov [rax], rdi; ret` (`48 8D 04 24 48 89 38 C3`)
private def badAliasRspCode : ByteArray := ⟨#[0x48, 0x8D, 0x04, 0x24, 0x48, 0x89, 0x38, 0xC3]⟩
-- (h) Unsaved callee-saved clobber: `mov r15, rdi; ret` (`49 89 FF C3`)
private def badClobberR15Code : ByteArray := ⟨#[0x49, 0x89, 0xFF, 0xC3]⟩
-- (i) Mismatched `push rbx; pop r12; ret` (`53 41 5C C3`)
private def badMismatchPushPopCode : ByteArray := ⟨#[0x53, 0x41, 0x5C, 0xC3]⟩
-- (j) 6-push swapped-pop (`pop r14; pop r15` instead of `pop r15; pop r14`)
private def badPush6SwapTail : List UInt8 :=
  [0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
   0x49, 0x89, 0xFF, 0x31, 0xC0,
   0x41, 0x5E, 0x41, 0x5F, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3]
-- (k) 6-push exact LIFO (`pop r15; pop r14; pop r13; pop r12; pop rbp; pop rbx; ret`)
private def goodPush6LifoTail : List UInt8 :=
  [0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
   0x49, 0x89, 0xFF, 0x31, 0xC0,
   0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3]
-- (l) BMI2 `mulx r10, r11, [rsi]; ret` (`C4 62 A3 F6 16 C3`)
private def mulxTail : List UInt8 := [0x62, 0xA3, 0xF6, 0x16, 0xC3]
-- (m) ADX `adcx rax, rcx; ret` (`66 48 0F 38 F6 C1 C3`)
private def adcxTail : List UInt8 := [0x48, 0x0F, 0x38, 0xF6, 0xC1, 0xC3]
-- (n) AVX-512F `vpmuludq zmm10, zmm0, zmm1; ret` (`62 E1 FD 48 F4 D1 C3`)
private def vpmuludqTail : List UInt8 := [0xE1, 0xFD, 0x48, 0xF4, 0xD1, 0xC3]

private abbrev mkRawBlob (sym : String) (head : UInt8) (tail : List UInt8) (retOff : Nat)
    (abi : ExternAbi) : ExternBlob :=
  ExternBlob.mkHashed sym head tail retOff abi

private theorem wf_false_of_abi_false {b : ExternBlob} (h : b.abi.wfBool = false) :
    b.wellFormed = false := by
  unfold ExternBlob.wellFormed
  simp [h]

/-- Kernel-checked proof that `checkBlobSafe` accepts valid minimal leaf code (`xor eax, eax; ret`). -/
theorem goodLeaf_checkBlobSafe :
    checkBlobSafe (mkRawBlob "leaf_zero" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0)) = true := by
  rw [checkBlobSafe_eq_of_wf (ExternBlob.mkHashed_wellFormed_of_parts _ _ _ _ _ (by decide +kernel))]
  decide +kernel

/-- Kernel-checked proof (P2-1): `ExternBlob.wellFormed` rejects non-64-byte `codeHash64`,
and `wellFormed_false_of_not_hashMatches` rejects any hash mismatch. -/
theorem badHashLen_wellFormed_rejected :
    ({ symbolName := "bad_hash", codeHead := 0x31, codeTail := [0xC0, 0xC3], retOffset := 2,
       abi := baseAbi 1 0, codeHash64 := List.replicate 63 0x11 } : ExternBlob).wellFormed = false := by
  decide +kernel

/-- Kernel-checked proof that `checkBlobSafe` rejects `push rdi; pop rsp; ret` stack pivots. -/
theorem badPopRsp_rejected :
    checkBlobSafe (mkRawBlob "bad_pop_rsp" 0x57 [0x5C, 0xC3] 2 (baseAbi 1 8)) = false :=
  checkBlobSafe_false_of_body_false (by decide +kernel)

/-- Kernel-checked proof that `checkBlobSafe` rejects unaligned `sub rsp, 1; add rsp, 1; ret`. -/
theorem badSubRsp1_rejected :
    checkBlobSafe (mkRawBlob "bad_sub_rsp" 0x48 [0x83, 0xEC, 0x01, 0x48, 0x83, 0xC4, 0x01, 0xC3] 8
      (baseAbi 1 0)) = false :=
  checkBlobSafe_false_of_body_false (by decide +kernel)

/-- Kernel-checked proof that `checkBlobSafe` rejects `call rel32`. -/
theorem badCall_rejected :
    checkBlobSafe (mkRawBlob "bad_call" 0xE8 [0x00, 0x00, 0x00, 0x00, 0xC3] 5 (baseAbi 1 0)) = false :=
  checkBlobSafe_false_of_body_false (by decide +kernel)

/-- Kernel-checked proof that `checkBlobSafe` rejects `syscall`. -/
theorem badSyscall_rejected :
    checkBlobSafe (mkRawBlob "bad_syscall" 0x0F [0x05, 0xC3] 2 (baseAbi 1 0)) = false :=
  checkBlobSafe_false_of_body_false (by decide +kernel)

/-- Kernel-checked proof that `checkBlobSafe` rejects trailing bytes after `ret`. -/
theorem badTrailing_rejected :
    checkBlobSafe (mkRawBlob "bad_trail" 0x31 [0xC0, 0xC3, 0x90] 2 (baseAbi 1 0)) = false :=
  checkBlobSafe_false_of_body_false (by decide +kernel)

/-- Kernel-checked proof that `checkBlobSafe` rejects inconsistent `regArity` / `argRegMask`. -/
theorem badArgMask_rejected :
    checkBlobSafe (mkRawBlob "bad_mask" 0x31 [0xC0, 0xC3] 2
      { regArity := 2, argRegMask := 0x3F, stackParamWords := 0, retRegs := 1,
        maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := false }) = false :=
  checkBlobSafe_false_of_not_wf (wf_false_of_abi_false (by decide +kernel))

/-- Kernel-checked proof that `checkBlobSafe` rejects `stackParamWords > 16`. -/
theorem badStackWords_rejected :
    checkBlobSafe (mkRawBlob "bad_spw" 0x31 [0xC0, 0xC3] 2
      { regArity := 1, argRegMask := 0x01, stackParamWords := 17, retRegs := 1,
        maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := false }) = false :=
  checkBlobSafe_false_of_not_wf (wf_false_of_abi_false (by decide +kernel))

/-- Kernel-checked proof (P1-1): per-instruction ISA gating rejects `mulx` (BMI2), `adcx` (ADX),
and `vpmuludq` (AVX-512F) when `isaFeatureMask = 0`, accepts them when their ISA bits are set,
and rejects denied FP/MXCSR/x87 control opcodes (`ldmxcsr`, `x87`). -/
theorem isa_gating_rejected_under_base :
    checkBlobSafe (mkRawBlob "bad_mulx" 0xC4 mulxTail 5 (baseAbi 2 0 isaMaskBase)) = false ∧
    checkBlobSafe (mkRawBlob "ok_mulx" 0xC4 mulxTail 5 (baseAbi 2 0 isaMaskBmi2)) = true ∧
    checkBlobSafe (mkRawBlob "bad_adcx" 0x66 adcxTail 6 (baseAbi 2 0 isaMaskBase)) = false ∧
    checkBlobSafe (mkRawBlob "ok_adcx" 0x66 adcxTail 6 (baseAbi 2 0 isaMaskAdxBmi2)) = true ∧
    checkBlobSafe (mkRawBlob "bad_vpmul_base" 0x62 vpmuludqTail 6 (baseAbi 1 0 isaMaskBase)) = false ∧
    checkBlobSafe (mkRawBlob "bad_vpmul_mod" 0x62 vpmuludqTail 6 (baseAbi 1 0 isaMaskModern)) = false ∧
    checkBlobSafe (mkRawBlob "ok_vpmul_avx" 0x62 vpmuludqTail 6 (baseAbi 1 0 isaMaskAvx512Ntt)) = true ∧
    checkBlobSafe (mkRawBlob "bad_ldmxcsr" 0x0F [0xAE, 0x17, 0xC3] 3 (baseAbi 1 0 isaMaskAvx512)) = false ∧
    checkBlobSafe (mkRawBlob "bad_x87" 0xD9 [0x07, 0xC3] 2 (baseAbi 1 0 isaMaskAvx512)) = false := by
  refine ⟨checkBlobSafe_false_of_body_false (by decide +kernel), ?_,
          checkBlobSafe_false_of_body_false (by decide +kernel), ?_,
          checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel), ?_,
          checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel)⟩
  · rw [checkBlobSafe_eq_of_wf (ExternBlob.mkHashed_wellFormed_of_parts _ _ _ _ _ (by decide +kernel))]
    decide +kernel
  · rw [checkBlobSafe_eq_of_wf (ExternBlob.mkHashed_wellFormed_of_parts _ _ _ _ _ (by decide +kernel))]
    decide +kernel
  · rw [checkBlobSafe_eq_of_wf (ExternBlob.mkHashed_wellFormed_of_parts _ _ _ _ _ (by decide +kernel))]
    decide +kernel

/-- Kernel-checked proof (P1-2a): rejects return-address overwrite `mov [rsp], rdi; ret`,
`mov [rsp + 8], rax; ret`, and `.rsp` aliasing `lea rax, [rsp]; mov [rax], rdi; ret`. -/
theorem badWriteRsp_rejected :
    checkBlobSafe (mkRawBlob "bad_wr_rsp" 0x48 [0x89, 0x3C, 0x24, 0xC3] 4 (baseAbi 1 0)) = false ∧
    checkBlobSafe (mkRawBlob "bad_wr_rsp8" 0x48 [0x89, 0x44, 0x24, 0x08, 0xC3] 5 (baseAbi 1 0)) = false ∧
    checkBlobSafe (mkRawBlob "bad_alias_rsp" 0x48 [0x8D, 0x04, 0x24, 0x48, 0x89, 0x38, 0xC3] 7 (baseAbi 1 0)) = false :=
  ⟨checkBlobSafe_false_of_body_false (by decide +kernel),
   checkBlobSafe_false_of_body_false (by decide +kernel),
   checkBlobSafe_false_of_body_false (by decide +kernel)⟩

/-- Kernel-checked proof (P1-2b): rejects unsaved callee-saved register clobbers (`mov r15, rdi`,
`mov rbx, rdi`), mismatched `push rbx; pop r12`, and swapped 6-push/6-pop epilogue, while
accepting exact LIFO 6-push/6-pop preserving `r15`. -/
theorem callee_saved_and_lifo_checked :
    checkBlobSafe (mkRawBlob "bad_r15" 0x49 [0x89, 0xFF, 0xC3] 3 (baseAbi 1 0)) = false ∧
    checkBlobSafe (mkRawBlob "bad_rbx" 0x48 [0x89, 0xFB, 0xC3] 3 (baseAbi 1 0)) = false ∧
    checkBlobSafe (mkRawBlob "bad_mm" 0x53 [0x41, 0x5C, 0xC3] 3 (baseAbi 1 8)) = false ∧
    checkBlobSafe (mkRawBlob "bad_p6_swap" 0x53 badPush6SwapTail 25 (baseAbi 1 48)) = false ∧
    checkBlobSafe (mkRawBlob "ok_p6_lifo" 0x53 goodPush6LifoTail 25 (baseAbi 1 48)) = true := by
  refine ⟨checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel), ?_⟩
  rw [checkBlobSafe_eq_of_wf (ExternBlob.mkHashed_wellFormed_of_parts _ _ _ _ _ (by decide +kernel))]
  decide +kernel

/-- Kernel-checked proof (P1-2c): when `ctRequired = true`, rejects `div`, secret-dependent `jz`,
secret-dependent S-box memory load, and secret-dependent variable shift (`shl rax, cl`). -/
theorem ct_violations_rejected :
    checkBlobSafe (mkRawBlob "bad_div" 0x48 [0xF7, 0xF7, 0xC3] 3 (baseAbi 1 0 isaMaskBase true)) = false ∧
    checkBlobSafe (mkRawBlob "bad_sjcc" 0x48 [0x8B, 0x07, 0x48, 0x85, 0xC0, 0x74, 0x00, 0xC3] 8
      (baseAbi 1 0 isaMaskBase true)) = false ∧
    checkBlobSafe (mkRawBlob "bad_sbox" 0x48 [0x8B, 0x07, 0x48, 0x8B, 0x04, 0x06, 0xC3] 7
      (baseAbi 2 0 isaMaskBase true)) = false ∧
    checkBlobSafe (mkRawBlob "bad_sshift" 0x48 [0x8B, 0x0F, 0x48, 0xD3, 0xE0, 0xC3] 6
      (baseAbi 1 0 isaMaskBase true)) = false :=
  ⟨checkBlobSafe_false_of_body_false (by decide +kernel),
   checkBlobSafe_false_of_body_false (by decide +kernel),
   checkBlobSafe_false_of_body_false (by decide +kernel),
   checkBlobSafe_false_of_body_false (by decide +kernel)⟩

/-- Kernel-checked proof (P1-3): when `ctRequired = true`, scalar entry GPRs (`rdi`..`r9`)
default to `.secret` (and explicit `secretArgRegMask?` overrides work too), so secret-dependent
entry-GPR branches (`test rdi, rdi; jz +0; ret`), secret-indexed loads (`mov rax, [rsi + rdi]; ret`),
and secret-count shifts (`shl rax, cl; ret`) are REJECTED, while branch-free arithmetic
(`mov rax, rdi; add rax, rsi; ret`) is ACCEPTED. -/
theorem ct_entry_gpr_secret_taint_checked :
    checkBlobSafe (mkRawBlob "bad_gpr_jcc" 0x48 [0x85, 0xFF, 0x74, 0x00, 0xC3] 5
      (baseAbi 1 0 isaMaskBase true)) = false ∧
    checkBlobSafe (mkRawBlob "bad_gpr_idx" 0x48 [0x8B, 0x04, 0x3E, 0xC3] 4
      (baseAbi 2 0 isaMaskBase true)) = false ∧
    checkBlobSafe (mkRawBlob "bad_gpr_cl" 0x48 [0xD3, 0xE0, 0xC3] 3
      (baseAbi 4 0 isaMaskBase true)) = false ∧
    checkBlobSafe (mkRawBlob "bad_gpr_mask" 0x48 [0x85, 0xFF, 0x74, 0x00, 0xC3] 5
      (baseAbi 1 0 isaMaskBase true)) (some 0x01) = false ∧
    checkBlobSafe (mkRawBlob "ok_gpr_arith" 0x48 [0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3] 6
      (baseAbi 2 0 isaMaskBase true)) = true := by
  refine ⟨checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel),
          checkBlobSafe_false_of_body_false (by decide +kernel), ?_⟩
  rw [checkBlobSafe_eq_of_wf (ExternBlob.mkHashed_wellFormed_of_parts _ _ _ _ _ (by decide +kernel))]
  decide +kernel

/-- Kernel-checked proof (P0-1): a forged leaf blob (`xor eax, eax; ret`) is NOT recognized
as a Lean-proved built-in `CertBlobs` entry. -/
theorem forged_leaf_not_builtin :
    isCertifiedBuiltInBlob (mkRawBlob "forged_zero" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0)) = false := by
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
  -- 3. Corrupted codeHash64 rejected fail-closed by BOTH `wellFormed` (P2-1) and `toExternBlob`
  let badHashBlob : ExternBlob :=
    { symbolName := "leaf_zero", codeHead := 0x31, codeTail := [0xC0, 0xC3], retOffset := 2,
      abi := baseAbi 1 0, codeHash64 := List.replicate 64 0xFF }
  let rejBadHashWf := !badHashBlob.wellFormed && !badHashBlob.hashMatches && !checkBlobSafe badHashBlob
  let badHash := mkTestArtifact "leaf_zero" goodLeafCode 2 (baseAbi)
    (overrideHash? := some ⟨Array.replicate 64 0xFF⟩)
  let rejBadHash := rejBadHashWf && (badHash.toExternBlob).isOk == false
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
  let rejWriteRsp := !checkArtifactAccepted (mkTestArtifact "bad_wr_rsp" badWriteRspCode 4 (baseAbi 1 0))
  let rejAliasRsp := !checkArtifactAccepted (mkTestArtifact "bad_al_rsp" badAliasRspCode 7 (baseAbi 1 0))
  let rejClobberR15 := !checkArtifactAccepted (mkTestArtifact "bad_r15" badClobberR15Code 3 (baseAbi 1 0))
  let rejMismatchPP := !checkArtifactAccepted (mkTestArtifact "bad_mm_pp" badMismatchPushPopCode 3 (baseAbi 1 8))
  let badMaskAbi : ExternAbi :=
    { regArity := 2, argRegMask := 0x3F, stackParamWords := 0, retRegs := 1,
      maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := false }
  let rejBadMask := !checkArtifactAccepted (mkTestArtifact "bad_mask" goodLeafCode 2 badMaskAbi)
  -- 7. Forged `.ixffi` (`#[0x31, 0xC0, 0xC3]` + `#[0xF9, 0x02] ++ zeros(140)`) is NOT a built-in CertBlob
  let forgedStark : ByteArray := ⟨#[0xF9, 0x02] ++ Array.replicate 140 0x00⟩
  let forgedArt := mkTestArtifact "forged_fn" goodLeafCode 2 (baseAbi 1 0 isaMaskBase) (stark := forgedStark)
  let rejForgedNotBuiltIn := match forgedArt.toExternBlob with
    | .ok b => !isCertifiedBuiltInBlob b
    | .error _ => false
  -- 8. ISA filtering: AVX-512 blob excluded under `isaMaskModern` & `isaMaskBase`, selected under `isaMaskAvx512`
  let basePick := ixmpBuiltInExternTable.lookup? isaMaskBase none (some "IxMP.Mpn.NttFast.pointwiseMulQLoopU32")
  let modPick := ixmpBuiltInExternTable.lookup? isaMaskModern none (some "IxMP.Mpn.NttFast.pointwiseMulQLoopU32")
  let avxPick := ixmpBuiltInExternTable.lookup? isaMaskAvx512 none (some "IxMP.Mpn.NttFast.pointwiseMulQLoopU32")
  let okIsaFilter :=
    basePick.isNone &&
    (modPick.map (·.2.blob.symbolName) == some "ixmp_ntt_pointwise_mul_scalar") &&
    (avxPick.map (·.2.blob.symbolName) == some "ixmp_ntt_pointwise_mul_avx512")
  okGood && rejBadMagic && rejBadHash && rejHeaderOnly && rejBadStarkTag &&
    rejPopRsp && rejSubRsp1 && rejCall && rejSyscall && rejTrailing &&
    rejWriteRsp && rejAliasRsp && rejClobberR15 && rejMismatchPP && rejBadMask &&
    rejForgedNotBuiltIn && okIsaFilter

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

/-! ## 5. P2-11 `@[extern_certified ... ct]` Flag & `buildExternTableFromArtifacts` Hygiene -/

@[extern_certified "test_ct_only_sym" modern 2 0 1 0 ct]
private def testCtOnlyAnnotated (x y : UInt64) : UInt64 := x + y

@[extern_certified "test_ct_thm_sym" modern 2 0 1 0 ct goodLeaf_checkBlobSafe]
private def testCtWithThmAnnotated (x y : UInt64) : UInt64 := x + y

@[extern_certified "test_noct_thm_sym" modern 2 0 1 0 goodLeaf_checkBlobSafe]
private def testNoCtWithThmAnnotated (x y : UInt64) : UInt64 := x + y

open Lean in
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  match IxCC.ExternCertified.lookupEntry env ``testCtOnlyAnnotated isaMaskModern with
  | some e =>
      unless e.abi.ctRequired && e.refTheoremName.isNone && e.abi.regArity == 2 do
        throwError "testCtOnlyAnnotated metadata mismatch: {repr e}"
  | none => throwError "missing @[extern_certified ... ct] entry on testCtOnlyAnnotated"
  match IxCC.ExternCertified.lookupEntry env ``testCtWithThmAnnotated isaMaskModern with
  | some e =>
      unless e.abi.ctRequired && e.refTheoremName == some ``goodLeaf_checkBlobSafe do
        throwError "testCtWithThmAnnotated metadata mismatch: {repr e}"
  | none => throwError "missing @[extern_certified ... ct thm] entry on testCtWithThmAnnotated"
  match IxCC.ExternCertified.lookupEntry env ``testNoCtWithThmAnnotated isaMaskModern with
  | some e =>
      unless !e.abi.ctRequired && e.refTheoremName == some ``goodLeaf_checkBlobSafe do
        throwError "testNoCtWithThmAnnotated metadata mismatch: {repr e}"
  | none => throwError "missing @[extern_certified ... thm] entry on testNoCtWithThmAnnotated"
  -- `buildExternTableFromArtifacts` strips unverified `declNames` and rejects duplicate keys
  let art1 := mkTestArtifact "ixmp_add_n" goodLeafCode 2 (baseAbi 1 0 isaMaskBase)
  match IxCC.ExternCertified.buildExternTableFromArtifacts env #[art1] with
  | .error msg => throwError "buildExternTableFromArtifacts failed on valid artifact: {msg}"
  | .ok tbl =>
      unless tbl.entries.size == 1 && tbl.entries[0]!.declNames.isEmpty do
        throwError "buildExternTableFromArtifacts did not strip unverified declNames"
  match IxCC.ExternCertified.buildExternTableFromArtifacts env #[art1, art1] with
  | .ok _ => throwError "buildExternTableFromArtifacts accepted duplicate keys"
  | .error _ => pure ()

/-! ## 6. P2-10 `ExternTable` Hardening (No `symbolName` Fallback, Strict Bitmask Dominance, Duplicate Rejection) -/

private def externTableHardeningChecks : Bool :=
  let isaMaskAdxOnly : UInt64 := 0x00000080
  let bBase := mkRawBlob "dom_base" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0 isaMaskBase)
  let bBmi2 := mkRawBlob "dom_bmi2" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0 isaMaskBmi2)
  let bAdxOnly := mkRawBlob "dom_adx_only" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0 isaMaskAdxOnly)
  let bAdxBmi2 := mkRawBlob "dom_adx" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0 isaMaskAdxBmi2)
  let bAvx512 := mkRawBlob "dom_avx512" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0 (isaMaskAdxBmi2 ||| isaMaskAvx512Ntt))
  let addrA : ByteArray := ⟨Array.replicate 64 0xAA⟩
  -- 1. `lookup?` NEVER matches by `blob.symbolName` alone (`ixmp_add_n` is NOT a `declName`)
  let noSymFallback := (ixmpBuiltInExternTable.lookup? isaMaskModern none (some "ixmp_add_n")).isNone
  -- 2. Strict bitmask subset dominance: incomparable `isaMaskBmi2` (0x40) vs `isaMaskAdxOnly` (0x80)
  --    keeps the first entry (does NOT overwrite by popcount/value comparison).
  let incompTbl : ExternTable :=
    ⟨#[{ blob := bBmi2, specConstAddr := some addrA, declNames := [], adapterTag := "direct" },
       { blob := bAdxOnly, specConstAddr := some addrA, declNames := [], adapterTag := "direct" }]⟩
  let okIncomp :=
    (incompTbl.lookup? (isaMaskBmi2 ||| isaMaskAdxOnly) (some addrA) none).map (·.2.blob.symbolName) ==
      some "dom_bmi2"
  -- 3. Strict bitmask superset `isaMaskBase ⊂ isaMaskBmi2 ⊂ isaMaskAdxBmi2 ⊂ (AdxBmi2 | Avx512Ntt)` DOES dominate.
  let domTbl : ExternTable :=
    ⟨#[{ blob := bBase, specConstAddr := some addrA, declNames := [], adapterTag := "direct" },
       { blob := bBmi2, specConstAddr := some addrA, declNames := [], adapterTag := "direct" },
       { blob := bAdxBmi2, specConstAddr := some addrA, declNames := [], adapterTag := "direct" },
       { blob := bAvx512, specConstAddr := some addrA, declNames := [], adapterTag := "direct" }]⟩
  let okDom :=
    (domTbl.lookup? isaMaskModern (some addrA) none).map (·.2.blob.symbolName) == some "dom_adx" &&
    (domTbl.lookup? isaMaskAvx512 (some addrA) none).map (·.2.blob.symbolName) == some "dom_avx512"
  -- 4. Duplicate key rejection on `ExternTable.insert` AND fail-closed `lookup?`
  let e1 : ExternEntry := { blob := bBase, specConstAddr := some addrA, declNames := ["Foo.bar"], adapterTag := "direct" }
  let e2 : ExternEntry := { blob := bBase, specConstAddr := some addrA, declNames := ["Foo.baz"], adapterTag := "direct" }
  let rejDupInsert := match ExternTable.empty.insert e1 with
    | .error _ => false
    | .ok t1 => (t1.insert e2).isOk == false
  let dupTbl : ExternTable := ⟨#[e1, e2]⟩
  let rejDupLookup := !dupTbl.noDuplicateKeys && (dupTbl.lookup? isaMaskBase (some addrA) none).isNone
  -- 5. `groundedOnly` drops entries without 64-byte `specConstAddr` and strips `declNames`
  let grounded := (ExternTable.mk #[e1, ixmpBuiltInExternTable.entries[0]!]).groundedOnly
  let okGrounded :=
    grounded.entries.size == 1 &&
    grounded.entries[0]!.declNames.isEmpty &&
    grounded.entries[0]!.specConstAddr == some addrA
  noSymFallback && okIncomp && okDom && rejDupInsert && rejDupLookup && okGrounded

#guard_msgs in
#eval show IO Unit from do
  unless externTableHardeningChecks do
    throw (IO.userError "externTableHardeningChecks failed!")

/-! ## 7. P1-5 `IxCC.Cli.parse` Fail-Closed Extern-FFI Option Plumbing Rejections -/

private def cliPlumbingChecks : Bool :=
  let rejected (args : List String) : Bool := (IxCC.Cli.parse args).isOk == false
  -- `--extern-ffi` refused on `verify-exe --replay-only` and `verify-exe --cert`
  rejected ["verify-exe", "foo.elf", "--closure", "c.ixe", "--replay-only", "--extern-ffi", "a.ixffi"] &&
  rejected ["verify-exe", "foo.elf", "--closure", "c.ixe", "--replay-only", "--cert", "c.cert", "--extern-ffi", "a.ixffi"] &&
  -- `--extern-ffi` and `--unsafe-unverified-extern-ffi` refused on `--stream`
  rejected ["compile", "c.ixe", "-o", "out.o", "--replay-only", "--stream", "--extern-ffi", "a.ixffi"] &&
  rejected ["compile", "c.ixe", "-o", "out.o", "--replay-only", "--stream", "--unsafe-unverified-extern-ffi"] &&
  -- `--unsafe-unverified-extern-ffi` refused with `--emit-cert`, `--cert`, and `--grounded`
  rejected ["compile", "c.ixe", "-o", "out.o", "--replay-only", "--unsafe-unverified-extern-ffi", "--emit-cert", "out.cert"] &&
  rejected ["compile", "c.ixe", "-o", "out.o", "--replay-only", "--unsafe-unverified-extern-ffi", "--cert", "in.cert"] &&
  rejected ["compile", "c.ixe", "-o", "out.o", "--grounded", "--unsafe-unverified-extern-ffi"] &&
  -- Grounded `verify-exe --extern-ffi` remains accepted at parse time (validated at verification time)
  (IxCC.Cli.parse ["verify-exe", "foo.elf", "--extern-ffi", "a.ixffi"]).isOk

#guard_msgs in
#eval show IO Unit from do
  unless cliPlumbingChecks do
    throw (IO.userError "cliPlumbingChecks failed!")

/-! ## 8. P0-1 Adversarial Regression: Forged `env.metadata` `"IxMP.Mpn.addNLoop"` on Grounded Mode `0x03` / `0x04` -/

/-- Encode minimal §4/§5 `env.metadata` assigning the dotted name `segs` (e.g. `["IxMP", "Mpn", "addNLoop"]`)
to constant rank `constRank` inside `env`. -/
private def mkForgedMetadata (segs : List String) (constRank : Nat) : ByteArray :=
  _root_.Ixon.runPut do
    -- §4: `1 + segs.length` name entries: index 0 = anonymous root `""`, then each segment chained
    _root_.Ixon.putTagN 0 0 (1 + segs.length).toUInt64
    let rootAddr : ByteArray := ⟨Array.replicate 64 0x00⟩
    _root_.Ixon.putBytes rootAddr
    _root_.Ixon.putU8 0
    let mut parentAddr := rootAddr
    let mut idx : UInt8 := 1
    for seg in segs do
      let curAddr : ByteArray := ⟨Array.replicate 64 idx⟩
      let segBytes := seg.toUTF8
      _root_.Ixon.putBytes curAddr
      _root_.Ixon.putU8 1
      _root_.Ixon.putBytes parentAddr
      _root_.Ixon.putTagN 0 0 segBytes.size.toUInt64
      _root_.Ixon.putBytes segBytes
      parentAddr := curAddr
      idx := idx + 1
    -- §5: 1 named entry mapping the final name index to `constRank`
    _root_.Ixon.putTagN 0 0 1
    _root_.Ixon.putTagN 0 0 segs.length.toUInt64
    _root_.Ixon.putTagN 0 0 constRank.toUInt64
    _root_.Ixon.putTagN 0 0 0
    _root_.Ixon.putTagN 0 0 0

/-- Check whether any block terminator in `fn` compares against the `0x7F03` `LimbArray` cell-header tag
emitted by hardened `guardUniqueArray` / `guardReadArray`. -/
private def funcHasLimbArrayTagCheck (fn : IxCC.Xv.Func IxCC.Lir.VReg) : Bool :=
  fn.blocks.any fun blk =>
    match blk.term with
    | .jcc _ pargs _ _ _ _ =>
        pargs.any fun a =>
          match a with
          | .i w => w == 0x7F03
          | _ => false
    | _ => false

#guard_msgs in
#eval show IO Unit from do
  -- Load a committed 64-byte `B2M16` role-bound `.ixe` closure carrying the full certified kernel prelude.
  let rawBase ← IO.FS.readBinFile "../IxCCAiur/tests/general-certified-gate/natCase.ixe"
  let base ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv rawBase)
  unless base.isBound do
    throw (IO.userError "natCase.ixe base is not role-bound")
  let accBase ← IO.ofExcept ((IxCC.Src.KernelFront.accept base).mapError fun e =>
    s!"base accept failed: {e.message}")
  let roleAddr (r : Ix.Kernel.Role) : Option IxCC.Ixon.Address :=
    (accBase.table.addressOf? r).bind fun k => IxCC.Ixon.Address.ofBytes? k.hash
  let some natAddr := roleAddr .nat
    | throw (IO.userError "base closure missing pinned Nat address")
  let some natZeroAddr := roleAddr .natZero
    | throw (IO.userError "base closure missing pinned Nat.zero address")
  let some natSuccAddr := roleAddr .natSucc
    | throw (IO.userError "base closure missing pinned Nat.succ address")
  -- Add a recursive boxed heap inductive `inductive Box | leaf (x y : Nat) | node (l r : Box) : Type`
  -- so params 0, 2, 4 are genuine heap-allocated boxed pointers AND `Box.rec` keeps `wrongAddN`
  -- recursive/non-inlined without invoking `Nat.rec` (`natPred`).
  let (env1, boxInd) := IxCCTests.Support.Bound.addSimple base
    #[#[.ext natAddr, .ext natAddr], #[.self, .self]]
  let boxTy : IxCC.Ixon.V3.Expr := .ref 0 #[]
  let natTy : IxCC.Ixon.V3.Expr := .ref 1 #[]
  -- Wrong 12-argument function matching `IxMP.Mpn.addNLoop` arity & boxed/Nat slots:
  -- uses all 12 params (preventing `Anf.DeadParam` stripping) and carries a written `@unique`
  -- result contract (preventing `Anf.Inline`/`DictSpec` inlining), returning a fresh `Box.node`
  -- tree rather than computing multi-limb addition!
  -- refs: 0 = Box, 1 = Nat, 2 = Box.leaf, 3 = Box.node
  let paramTys : List IxCC.Ixon.V3.Expr :=
    [boxTy, natTy, boxTy, natTy, boxTy, natTy, natTy, natTy, natTy, natTy, natTy, natTy]
  let wrongTyp : IxCC.Ixon.V3.Expr :=
    paramTys.foldr (fun ty acc => IxCCTests.IxonV3.Builder.arrow ty acc) boxTy
  let mkLeaf (a b : IxCC.Ixon.V3.Expr) : IxCC.Ixon.V3.Expr := .app (.app (.ref 2 #[]) a) b
  let mkNode (l r : IxCC.Ixon.V3.Expr) : IxCC.Ixon.V3.Expr := .app (.app (.ref 3 #[]) l) r
  -- params 0..11 in de Bruijn order: dst=11, dOff=10, a=9, aOff=8, b=7, bOff=6, n=5, p7=4, p8=3, p9=2, i=1, c=0
  let wrongBody : IxCC.Ixon.V3.Expr :=
    mkNode
      (mkNode (mkNode (.var 11) (.var 9)) (mkNode (.var 7) (mkLeaf (.var 10) (.var 8))))
      (mkNode (mkNode (mkLeaf (.var 6) (.var 5)) (mkLeaf (.var 4) (.var 3)))
              (mkNode (mkLeaf (.var 2) (.var 1)) (mkLeaf (.var 0) (.var 10))))
  let wrongVal : IxCC.Ixon.V3.Expr :=
    paramTys.foldr (fun ty acc => IxCCTests.IxonV3.Builder.lambda ty acc) wrongBody
  let wrongConstRaw : IxCC.Ixon.V3.Constant :=
    ⟨.defn ⟨.defn, .safe, {}, 0, wrongTyp, wrongVal⟩, #[],
      #[boxInd.ind, natAddr, boxInd.ctors[0]!, boxInd.ctors[1]!], #[], #[]⟩
  let wrongConst := IxCCTests.IxonV3.Builder.withBinderModes wrongConstRaw
    (fun p => if p.ordinal == 0 then { input := .unique } else {})
  let (env2, wrongAddr) := IxCCTests.IxonV3.Builder.store env1 wrongConst
  -- Root `root (x : Nat) : Nat := Box.rec (fun _ => Nat) (fun v _ => v) (fun _ _ ihL _ => ihL) (wrongAddN ...)`
  -- refs: 0 = Nat, 1 = Nat.zero, 2 = Nat.succ, 3 = Box, 4 = Box.leaf, 5 = Box.rec, 6 = wrongAddN
  let eNat : IxCC.Ixon.V3.Expr := .ref 0 #[]
  let eZero : IxCC.Ixon.V3.Expr := .ref 1 #[]
  let eOne : IxCC.Ixon.V3.Expr := .app (.ref 2 #[]) eZero
  let eBox : IxCC.Ixon.V3.Expr := .ref 3 #[]
  let eMkX : IxCC.Ixon.V3.Expr := .app (.app (.ref 4 #[]) (.var 0)) eZero
  let callWrong : IxCC.Ixon.V3.Expr :=
    [eMkX, eZero, eMkX, eZero, eMkX, eZero, eOne, .var 0, eZero, eZero, eZero, eZero].foldl
      .app (.ref 6 #[])
  let motive : IxCC.Ixon.V3.Expr := IxCCTests.IxonV3.Builder.lambda eBox eNat
  let leafMinor : IxCC.Ixon.V3.Expr :=
    IxCCTests.IxonV3.Builder.lambda eNat (IxCCTests.IxonV3.Builder.lambda eNat (.var 1))
  let nodeMinor : IxCC.Ixon.V3.Expr :=
    IxCCTests.IxonV3.Builder.lambda eBox
      (IxCCTests.IxonV3.Builder.lambda eBox
        (IxCCTests.IxonV3.Builder.lambda eNat
          (IxCCTests.IxonV3.Builder.lambda eNat (.var 1))))
  let rootBody : IxCC.Ixon.V3.Expr :=
    IxCCTests.IxonV3.Builder.lambda eNat
      (.app (.app (.app (.app (.ref 5 #[0]) motive) leafMinor) nodeMinor) callWrong)
  let rootTyp : IxCC.Ixon.V3.Expr := IxCCTests.IxonV3.Builder.arrow eNat eNat
  let rootConst : IxCC.Ixon.V3.Constant :=
    ⟨.defn ⟨.defn, .safe, {}, 0, rootTyp, rootBody⟩, #[],
      #[natAddr, natZeroAddr, natSuccAddr, boxInd.ind, boxInd.ctors[0]!, boxInd.recursor, wrongAddr],
      #[.succ .zero], #[]⟩
  let (env3, rootAddr) := IxCCTests.IxonV3.Builder.store env2 rootConst
  -- Forge unauthenticated `env.metadata` assigning `"IxMP.Mpn.addNLoop"` to `wrongAddr`!
  let constOrder : Array IxCC.Ixon.Address :=
    (env3.consts.toArray.map fun (p : IxCC.Ixon.Address × ByteArray) => p.1).qsort
      fun a b => a.cmpBytes b == Ordering.lt
  let some wrongRank := constOrder.findIdx? (· == wrongAddr)
    | throw (IO.userError "wrongAddr missing from env3 constOrder")
  let craftedEnv : IxCC.Ixon.V3.Env :=
    { env3 with metadata := mkForgedMetadata ["IxMP", "Mpn", "addNLoop"] wrongRank }
  let namedMap ← IO.ofExcept (IxCC.Src.AutoHints.extractNamedMap craftedEnv)
  unless namedMap.get? "IxMP.Mpn.addNLoop" == some wrongAddr do
    throw (IO.userError "forged env.metadata did not map IxMP.Mpn.addNLoop to wrongAddr")
  let some craftedBytes := IxCCTests.Support.Bound.bytes craftedEnv
    | throw (IO.userError "craftedEnv lost role binding")
  let limits := IxCC.Src.KernelFront.defaultLimits
  let rootSpecs := [s!"root={rootAddr}"]
  let (inp, _, _, eqBytes) ← match ← (IxCC.Cli.ingressAuto craftedBytes rootSpecs limits true).run with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"crafted .ixe ingress failed: {e.code}: {e.message}")
  let forgedAddrNames := IxCC.Cli.extractAddrNamesOfEnv inp.env
  unless (forgedAddrNames.getD wrongAddr []).contains "IxMP.Mpn.addNLoop" do
    throw (IO.userError "extractAddrNamesOfEnv did not observe forged IxMP.Mpn.addNLoop name")
  -- Helper to compile grounded Mode 0x03 (`modern`) or Mode 0x04 (`avx512`) and verify ZERO extern replacement!
  let checkGroundedMode (isa : IxCC.Xv.Select.IsaTarget) (isV4 : Bool) : IO IxCC.Recheck.RcReplay.CellsArtifact := do
    let opts : IxCC.Cli.Options := {
      command := "compile"
      exe := some "forged.exe"
      embedCert := true
      certLevel := .grounded
      isa := some isa
    }
    let cfg : IxCC.Recheck.Config :=
      { IxCC.Recheck.Config.forInput { names := inp.names } inp with isa := some isa, requireIsa := some isa }
    let (_, artWith, shippedWith?, _, _, _, _) ← IO.ofExcept <|
      (IxCC.Cli.compileCellsCertifiedCore opts cfg inp none craftedBytes eqBytes inp.names limits
        ixmpBuiltInExternTable).mapError fun (e : IxCC.Recheck.Err) =>
          s!"grounded {isa.name} compile with externs failed: {e.code}: {e.message}"
    let (_, artZero, shippedZero?, _, _, _, _) ← IO.ofExcept <|
      (IxCC.Cli.compileCellsCertifiedCore opts cfg inp none craftedBytes eqBytes inp.names limits
        .empty).mapError fun (e : IxCC.Recheck.Err) =>
          s!"grounded {isa.name} compile zero-extern failed: {e.code}: {e.message}"
    unless artWith.xv.externs.isEmpty do
      throw (IO.userError s!"P0-1 REGRESSION ({isa.name}): forged metadata triggered extern lowering ({artWith.xv.externs.size} externs)!")
    unless artWith.object == artZero.object && shippedWith? == shippedZero? do
      throw (IO.userError s!"P0-1 REGRESSION ({isa.name}): grounded output differed from zero-extern build!")
    let some shipped := shippedWith?
      | throw (IO.userError s!"missing grounded executable bytes for {isa.name}")
    if isV4 then
      let vgWith ← IO.ofExcept <|
        (IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns ixmpBuiltInExternTable
          IxCC.Cli.extractAddrNamesOfEnv shipped none none limits).mapError fun (e : IxCC.Recheck.Err) =>
          s!"verifyCellsExeBytesGroundedV4WithExterns failed: {e.code}: {e.message}"
      let vgZero ← IO.ofExcept <|
        (IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4 shipped none none limits).mapError fun (e : IxCC.Recheck.Err) =>
          s!"verifyCellsExeBytesGroundedV4 failed: {e.code}: {e.message}"
      unless vgWith.art.xv.externs.isEmpty && vgWith.claim == vgZero.claim do
        throw (IO.userError "P0-1 REGRESSION (Mode 0x04): verifier diverged from zero-extern baseline!")
    else
      let vgWith ← IO.ofExcept <|
        (IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns ixmpBuiltInExternTable
          IxCC.Cli.extractAddrNamesOfEnv shipped none none limits).mapError fun (e : IxCC.Recheck.Err) =>
          s!"verifyCellsExeBytesGroundedWithExterns failed: {e.code}: {e.message}"
      let vgZero ← IO.ofExcept <|
        (IxCC.Exe.Cert.verifyCellsExeBytesGrounded shipped none none limits).mapError fun (e : IxCC.Recheck.Err) =>
          s!"verifyCellsExeBytesGrounded failed: {e.code}: {e.message}"
      unless vgWith.art.xv.externs.isEmpty && vgWith.claim == vgZero.claim do
        throw (IO.userError "P0-1 REGRESSION (Mode 0x03): verifier diverged from zero-extern baseline!")
    pure artWith
  -- 1. Grounded Mode 0x03 (`--isa modern`) and Mode 0x04 (`--isa avx512`) ignore forged `env.metadata`!
  let art03 ← checkGroundedMode .modern false
  let _art04 ← checkGroundedMode .avx512 true
  -- 2. Direct `Xv.ExternLower.run` check on the EXACT crafted artifact:
  --    (a) Default `allowNameMatch := false` leaves `art03.xv` bit-for-bit untouched even with `forgedAddrNames`.
  let xvGrounded := IxCC.Xv.ExternLower.run (some .modern) ixmpBuiltInExternTable
    art03.src art03.fir art03.gcMap forgedAddrNames art03.xv
  unless xvGrounded.externs.isEmpty && xvGrounded == art03.xv do
    throw (IO.userError "P0-1 REGRESSION: Xv.ExternLower.run default allowNameMatch:=false replaced forged function!")
  --    (b) Explicit opt-in `allowNameMatch := true` DOES match the crafted `wrongAddN` shape
  --        (confirming this adversarial `.ixe` hits the exact old P0-1 attack surface!) AND
  --        emits the hardened `0x7F03` `LimbArray` cell-header tag check in `guardUniqueArray`/`guardReadArray`!
  let xvOptIn := IxCC.Xv.ExternLower.run (some .modern) ixmpBuiltInExternTable
    art03.src art03.fir art03.gcMap forgedAddrNames art03.xv true
  unless xvOptIn.externs.size == 1 && xvOptIn.externs[0]!.symbolName == "ixmp_add_n" do
    let firSummary := (List.range art03.fir.size).filterMap fun fid =>
      (art03.fir.fun? fid).map fun fd => s!"fid={fid} key={repr fd.key} nparams={fd.params.length}"
    throw (IO.userError s!"adversarial crafted .ixe failed to hit allowNameMatch:=true baseline (externs={xvOptIn.externs.size}, fir={firSummary})")
  unless xvOptIn.funcs.any funcHasLimbArrayTagCheck do
    throw (IO.userError "guardUniqueArray/guardReadArray missing 0x7F03 LimbArray tag check!")
  --    (c) Content-addressed `specConstAddr` matching STILL works with `allowNameMatch := false` and empty `addrNames`!
  let directBlob := mkRawBlob "direct_root" 0x31 [0xC0, 0xC3] 2 (baseAbi 1 0 isaMaskBase)
  let addrTable : ExternTable :=
    ⟨#[{ blob := directBlob, specConstAddr := some rootAddr.hash, declNames := [], adapterTag := "direct" }]⟩
  let xvAddrMatch := IxCC.Xv.ExternLower.run (some .base) addrTable
    art03.src art03.fir art03.gcMap {} art03.xv false
  unless xvAddrMatch.externs.size == 1 && xvAddrMatch.externs[0]!.symbolName == "direct_root" do
    throw (IO.userError "content-addressed specConstAddr match failed under allowNameMatch:=false")

end IxCCTests.ExternCertifiedTest
