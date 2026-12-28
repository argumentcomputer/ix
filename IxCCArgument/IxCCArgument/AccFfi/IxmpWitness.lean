import IxCCArgument.AccFfi.SafeStepsBridge
import IxCCArgument.AccFfi.StaticCheck
import IxCC.X86.IxMP.LimbKernels
import IxCC.X86.IxMP.AddMulKernels

/-!
# Concrete `AccFfi` Instantiation on Stage-1 Certified `IxMP` Kernels (`IxCCArgument.AccFfi.IxmpWitness`)

Instantiates the generic `SafeStepsExternContract` and proves kernel-checked
`checkCodeSafe = true` (`decide +kernel`, zero `native_decide`, zero `bv_decide`,
zero `sorry`) directly on ALL FOUR real hand-written Stage-1 x86-64 `IxMP` kernels
already certified in `IxCC.X86.IxMP.{LimbKernels, AddMulKernels}`:

1. **`ixmp_add_n`** (`isaMaskBase`, `maxStackBytes = 0`, refining `IxMP.Mpn.addW`);
2. **`ixmp_sub_n`** (`isaMaskBase`, `maxStackBytes = 0`, refining `IxMP.Mpn.subW`);
3. **`ixmp_addmul1_adx`** (`isaMaskAdxBmi2`, `maxStackBytes = 0`, refining `IxMP.Mpn.addMulRow`);
4. **`ixmp_addmul2_adx`** (`isaMaskAdxBmi2`, `maxStackBytes = 48`, refining `IxMP.Mpn.addMul2Row`).

Also proves negative `checkCodeSafe` controls (ISA gating rejects `ixmp_addmul1_adx` under
`isaMaskBase`; stack depth gating rejects `ixmp_addmul2_adx` under `maxStackBytes = 40`),
demonstrating concretely that existing hand-written assembly refinement proofs plug straight
into the generic `SafeStepsExternContract` with zero loop matcher and zero kernel enum!
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi.IxmpWitness

open IxCC.X86
open IxCC.X86.IxMP
open IxCC.X86.IxMP.LimbKernels
open IxCC.X86.IxMP.AddMulKernels
open IxMP.Spec

/-- Convert `IxMP.LimbKernels.CalleeSavedPreserved` directly to generic `CalleeSavedOk`. -/
theorem calleeSavedOk_of_ixmp {c0 cF : Core} (h : CalleeSavedPreserved c0 cF) :
    CalleeSavedOk c0 cF :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Byte-range predicate `[base, base + n)` in 64-bit address space. -/
def inByteWindow (base : Word) (n : Nat) (a : Word) : Prop :=
  ∃ i < n, a = base + UInt64.ofNat i

/-! ## 1. `ixmp_add_n` (`isaMaskBase`, 0-byte stack frame, `IxMP.Mpn.addW`) -/

def ixmpAddNAbi : ExternAbi :=
  { regArity := 4
    argRegMask := 0x0F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := isaMaskBase
    ctRequired := true }

theorem ixmpAddNAbi_wf : ixmpAddNAbi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_add_n_bytes`! -/
theorem ixmp_add_n_codeSafe :
    checkCodeSafe ixmpAddNAbi addN_offRet ixmp_add_n_bytes = true := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_add_n`. -/
def ixmpAddNSpec (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size ∧
    b.size = a.size ∧
    DisjointRanges dstPtr a.size aPtr a.size ∧
    DisjointRanges dstPtr a.size bPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr a.size ∧
    MemArray st0.core.memory aPtr a ∧
    MemArray st0.core.memory bPtr b ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = bPtr ∧
    st0.core.readReg .rcx = UInt64.ofNat a.size ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    (dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
     (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow bPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp) 8 addr
  writeFootprint _st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size ∧
      (stF.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow a 0 a.size + natOfWindow b 0 a.size ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a ∧
      MemArray stF.core.memory bPtr b

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_add_n_bytes`!** -/
theorem ixmp_add_n_safeStepsContract (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) :
    SafeStepsExternContract (ixmpAddNSpec dstPtr aPtr bPtr dst a b) ixmp_add_n_bytes ixmpAddNAbi := by
  refine ⟨ixmpAddNAbi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hszB, hdisjA, hdisjB, hmD, hwD, hmA, hmB,
    hrdi, hrsi, hrdx, hrcx, hrspAl, hrspNo, hrspDisj⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩ :=
    ixmp_add_n_spec textBase dstPtr aPtr bPtr retAddr dst a b st0
      hszD hszB hdisjA hdisjB hrip0 hmD hwD hmA hmB hrdi hrsi hrdx hrcx
      hrspAl hrspNo hrspDisj hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩⟩

/-! ## 2. `ixmp_sub_n` (`isaMaskBase`, 0-byte stack frame, `IxMP.Mpn.subW`) -/

def ixmpSubNAbi : ExternAbi :=
  { regArity := 4
    argRegMask := 0x0F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := isaMaskBase
    ctRequired := true }

theorem ixmpSubNAbi_wf : ixmpSubNAbi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_sub_n_bytes`! -/
theorem ixmp_sub_n_codeSafe :
    checkCodeSafe ixmpSubNAbi subN_offRet ixmp_sub_n_bytes = true := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_sub_n`. -/
def ixmpSubNSpec (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size ∧
    b.size = a.size ∧
    DisjointRanges dstPtr a.size aPtr a.size ∧
    DisjointRanges dstPtr a.size bPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr a.size ∧
    MemArray st0.core.memory aPtr a ∧
    MemArray st0.core.memory bPtr b ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = bPtr ∧
    st0.core.readReg .rcx = UInt64.ofNat a.size ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    (dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
     (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow bPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp) 8 addr
  writeFootprint _st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size ∧
      (stF.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + natOfWindow b 0 a.size =
        natOfWindow a 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a ∧
      MemArray stF.core.memory bPtr b

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_sub_n_bytes`!** -/
theorem ixmp_sub_n_safeStepsContract (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) :
    SafeStepsExternContract (ixmpSubNSpec dstPtr aPtr bPtr dst a b) ixmp_sub_n_bytes ixmpSubNAbi := by
  refine ⟨ixmpSubNAbi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hszB, hdisjA, hdisjB, hmD, hwD, hmA, hmB,
    hrdi, hrsi, hrdx, hrcx, hrspAl, hrspNo, hrspDisj⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩ :=
    ixmp_sub_n_spec textBase dstPtr aPtr bPtr retAddr dst a b st0
      hszD hszB hdisjA hdisjB hrip0 hmD hwD hmA hmB hrdi hrsi hrdx hrcx
      hrspAl hrspNo hrspDisj hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩⟩

/-! ## 3. `ixmp_addmul1_adx` (`isaMaskAdxBmi2`, 0-byte stack frame, `IxMP.Mpn.addMulRow`) -/

def ixmpAddMul1Abi : ExternAbi :=
  { regArity := 4
    argRegMask := 0x0F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := isaMaskAdxBmi2
    ctRequired := true }

theorem ixmpAddMul1Abi_wf : ixmpAddMul1Abi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_addmul1_adx_bytes`! -/
theorem ixmp_addmul1_adx_codeSafe :
    checkCodeSafe ixmpAddMul1Abi am1_offRet ixmp_addmul1_adx_bytes = true := by
  decide +kernel

/-- Negative ISA-gating control: `ixmp_addmul1_adx_bytes` (uses BMI2 `mulx` + ADX `adcx`/`adox`)
is rejected fail-closed under `isaMaskBase`! -/
theorem ixmp_addmul1_adx_rejected_on_base_isa :
    checkCodeSafe { ixmpAddMul1Abi with isaFeatureMask := isaMaskBase }
      am1_offRet ixmp_addmul1_adx_bytes = false := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_addmul1_adx`. -/
def ixmpAddMul1Spec (dstPtr aPtr m : Word) (dst a : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size ∧
    DisjointRanges dstPtr a.size aPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr a.size ∧
    MemArray st0.core.memory aPtr a ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = UInt64.ofNat a.size ∧
    st0.core.readReg .rcx = m ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    (dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
     (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp) 8 addr
  writeFootprint _st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size ∧
      natOfWindow dst' 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_addmul1_adx_bytes`!** -/
theorem ixmp_addmul1_adx_safeStepsContract (dstPtr aPtr m : Word) (dst a : Array UInt64) :
    SafeStepsExternContract (ixmpAddMul1Spec dstPtr aPtr m dst a)
      ixmp_addmul1_adx_bytes ixmpAddMul1Abi := by
  refine ⟨ixmpAddMul1Abi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hdisj, hmD, hwD, hmA, hrdi, hrsi, hrdx, hrcx, hrspAl, hrspNo, hrspDisj⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hnat, hmDF, hmAF⟩ :=
    ixmp_addmul1_adx_spec textBase dstPtr aPtr m retAddr dst a st0
      hszD hdisj hrip0 hmD hwD hmA hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hnat, hmDF, hmAF⟩⟩

/-! ## 4. `ixmp_addmul2_adx` (`isaMaskAdxBmi2`, 48-byte stack frame, `IxMP.Mpn.addMul2Row`) -/

def ixmpAddMul2Abi : ExternAbi :=
  { regArity := 5
    argRegMask := 0x1F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 48
    isaFeatureMask := isaMaskAdxBmi2
    ctRequired := true }

theorem ixmpAddMul2Abi_wf : ixmpAddMul2Abi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_addmul2_adx_bytes`
(6 callee-saved pushes = 48 B peak depth, balanced to 0 at `am2_offRet`)! -/
theorem ixmp_addmul2_adx_codeSafe :
    checkCodeSafe ixmpAddMul2Abi am2_offRet ixmp_addmul2_adx_bytes = true := by
  decide +kernel

/-- Negative stack-bound control: `ixmp_addmul2_adx_bytes` (requires 48 B for 6 callee-saved
pushes) is rejected fail-closed under `maxStackBytes = 40`! -/
theorem ixmp_addmul2_adx_rejected_under_40B_stack :
    checkCodeSafe { ixmpAddMul2Abi with maxStackBytes := 40 }
      am2_offRet ixmp_addmul2_adx_bytes = false := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_addmul2_adx`. -/
def ixmpAddMul2Spec (dstPtr aPtr m0 m1 : Word) (dst a stkInit : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size + 2 ∧
    stkInit.size = 6 ∧
    DisjointRanges dstPtr (a.size + 2) aPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr (a.size + 2) ∧
    MemArray st0.core.memory aPtr a ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = UInt64.ofNat a.size ∧
    st0.core.readReg .rcx = m0 ∧
    st0.core.readReg .r8 = m1 ∧
    48 ≤ (st0.core.readReg .rsp).toNat ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit ∧
    MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6 ∧
    DisjointRanges dstPtr (a.size + 2) (st0.core.readReg .rsp - 48) 7 ∧
    DisjointRanges (st0.core.readReg .rsp - 48) 6 aPtr a.size
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * (a.size + 2)) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp - 48) 56 addr
  writeFootprint st0 addr :=
    inByteWindow dstPtr (8 * (a.size + 2)) addr ∨
    inByteWindow (st0.core.readReg .rsp - 48) 48 addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size + 2 ∧
      natOfWindow dst' 0 (a.size + 2) =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      stF.core.readReg .rax = limbAt dst' (a.size + 1) ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_addmul2_adx_bytes`!** -/
theorem ixmp_addmul2_adx_safeStepsContract (dstPtr aPtr m0 m1 : Word)
    (dst a stkInit : Array UInt64) :
    SafeStepsExternContract (ixmpAddMul2Spec dstPtr aPtr m0 m1 dst a stkInit)
      ixmp_addmul2_adx_bytes ixmpAddMul2Abi := by
  refine ⟨ixmpAddMul2Abi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hszStk, hdisj, hmD, hwD, hmA, hrdi, hrsi, hrdx, hrcx, hr8,
    hrspLo, hrspAl, hrspNo, hmStk, hwStk, hdisjStkD, hdisjStkA⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hnat, hrax, hmDF, hmAF⟩ :=
    ixmp_addmul2_adx_spec textBase dstPtr aPtr m0 m1 retAddr dst a stkInit st0
      hszD hszStk hdisj hrip0 hmD hwD hmA hrdi hrsi hrdx hrcx hr8
      hrspLo hrspAl hrspNo hmStk hwStk hdisjStkD hdisjStkA hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hnat, hrax, hmDF, hmAF⟩⟩

/-! ## 5. Canonical `AccFfiClaim` Constructors for the 4 Proved `IxMP` Kernels -/

/-- Domain-tagged 64-byte `B2M16` address helper for deterministic spec/theorem commitments. -/
def domainAddr64 (tag : String) : Address :=
  ⟨(IxCC.Crypto.B2M16.AddressV1.b2m16Pure tag.toUTF8).hash⟩

theorem domainAddr64_size (tag : String) : (domainAddr64 tag).hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size tag.toUTF8

def mkIxmpAddNClaim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.addW"
    symbolName := "ixmp_add_n"
    codeHash64 := codeHash64Of ixmp_add_n_bytes
    retOffset := addN_offRet
    abi := ixmpAddNAbi
    specDigest := domainAddr64 "ixmp.contract.ixmp_add_n_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.LimbKernels.ixmp_add_n_spec" }

def mkIxmpSubNClaim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.subW"
    symbolName := "ixmp_sub_n"
    codeHash64 := codeHash64Of ixmp_sub_n_bytes
    retOffset := subN_offRet
    abi := ixmpSubNAbi
    specDigest := domainAddr64 "ixmp.contract.ixmp_sub_n_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.LimbKernels.ixmp_sub_n_spec" }

def mkIxmpAddMul1Claim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.addMulRow"
    symbolName := "ixmp_addmul1_adx"
    codeHash64 := codeHash64Of ixmp_addmul1_adx_bytes
    retOffset := am1_offRet
    abi := ixmpAddMul1Abi
    specDigest := domainAddr64 "ixmp.contract.ixmp_addmul1_adx_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.AddMulKernels.ixmp_addmul1_adx_spec" }

def mkIxmpAddMul2Claim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.addMul2Row"
    symbolName := "ixmp_addmul2_adx"
    codeHash64 := codeHash64Of ixmp_addmul2_adx_bytes
    retOffset := am2_offRet
    abi := ixmpAddMul2Abi
    specDigest := domainAddr64 "ixmp.contract.ixmp_addmul2_adx_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.AddMulKernels.ixmp_addmul2_adx_spec" }

theorem mkIxmpAddNClaim_wf : mkIxmpAddNClaim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpAddNAbi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

theorem mkIxmpSubNClaim_wf : mkIxmpSubNClaim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpSubNAbi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

theorem mkIxmpAddMul1Claim_wf : mkIxmpAddMul1Claim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpAddMul1Abi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

theorem mkIxmpAddMul2Claim_wf : mkIxmpAddMul2Claim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpAddMul2Abi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

end IxCC.Argument.AccFfi.IxmpWitness
