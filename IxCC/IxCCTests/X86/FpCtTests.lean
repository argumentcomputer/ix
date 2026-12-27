import IxCC.Lir.Fp
import IxCC.X86.Fp.Proof
import IxCC.X86.ByteEval
import IxCC.X86.ELFValidate
import IxCC.X86.Ct.Check
import IxCC.X86.Spec.NoStuck

/-!
# FP, MXCSR, Control Denylist, `@[ct]` HW-FP Ban & Zen 5 Erratum 1625 Tests

Positive and negative unit tests plus `#print axioms` fences covering:
1. `Lir.Fp` explicit `FpFma` vs separate `mul` + `add` (`noImplicitContraction`)
2. `X86.Fp` encode/decode round-trips across SSE2, FMA3, AVX2, AVX-512, `ldmxcsr`, `stmxcsr`
3. `ByteEval.fpStep` executing `ldmxcsr [rdi]` updating `state.mxcsr` and failing closed on unmapped memory
4. `ELF.checkTextNoDeniedControl` rejecting planted `ldmxcsr`/`stmxcsr`/`vldmxcsr`/`vstmxcsr`/
   `fldcw`/`fxrstor`/`xrstor`/x87/`AMX` outside `allowedRanges`, accepting `ldmxcsr` inside
   `allowedRanges`, and not falsely rejecting `lfence`/`mfence`/`sfence`
5. `@[ct]` checker rejecting planted HW FP (`FpInstr` and raw bytes) on secret-tainted inputs
   and accepting pure integer CT and public-only FP
6. Zen 5 Erratum 1625 `zen5Erratum1625Safe` / `readFp?` guard accepting valid mapped loads
   and rejecting unmapped and page-crossing loads.
-/

set_option autoImplicit false

namespace IxCCTests.X86.FpCt

open IxCC
open IxCC.X86
open IxCC.X86.Fp
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## 1. `Lir.Fp` Explicit `FpFma` vs Separate `mul` + `add` -/

private def sampleMulAdd : List Lir.FpStmt :=
  [.bin 10 .mul .f64 0 1, .bin 11 .add .f64 10 2]

private def sampleExplicitFma : List Lir.FpStmt :=
  [.fma ⟨.f64, 11, 0, 1, 2⟩]

#guard Lir.noImplicitContraction sampleMulAdd sampleMulAdd == true
#guard Lir.noImplicitContraction sampleExplicitFma sampleExplicitFma == true
#guard Lir.noImplicitContraction sampleMulAdd sampleExplicitFma == false
#guard Lir.noImplicitContraction sampleExplicitFma sampleMulAdd == false

private def testRegOf (r : Lir.VReg) : XMM :=
  match r % 4 with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | _ => .xmm3

#guard (match Lir.lowerFpStmt testRegOf (.fma ⟨.f32, 3, 0, 1, 2⟩) with
  | some ins => ins.any FpInstr.isFma
  | none => false) == true

#guard (match Lir.lowerFpStmt testRegOf (.bin 1 .mul .f32 0 1),
              Lir.lowerFpStmt testRegOf (.bin 2 .add .f32 1 2) with
  | some i1, some i2 => !(i1 ++ i2).any FpInstr.isFma
  | _, _ => false) == true

/-! ## 2. `X86.Fp` Encode / Decode Round-Trip Tests -/

private def memRdi : MemAddr := { base := some .rdi }
private def memR8Disp : MemAddr := { base := some .r8, displacement := 0x40 }
private def memRsiIdx : MemAddr := { base := some .rsi, index := some .rcx, scale := .four, displacement := 0x80 }

private def sampleFpInstrs : List FpInstr :=
  [ .addss .xmm0 .xmm1
  , .addsd .xmm8 .xmm9
  , .subss .xmm2 .xmm10
  , .subsd .xmm11 .xmm3
  , .mulss .xmm4 .xmm5
  , .mulsd .xmm12 .xmm13
  , .divss .xmm6 .xmm7
  , .divsd .xmm14 .xmm15
  , .sqrtss .xmm0 .xmm8
  , .sqrtsd .xmm9 .xmm1
  , .movssRR .xmm2 .xmm3
  , .movssLoad .xmm4 memRdi
  , .movssStore memR8Disp .xmm5
  , .movsdRR .xmm6 .xmm7
  , .movsdLoad .xmm10 memRsiIdx
  , .movsdStore memRdi .xmm11
  , .movupsRR .xmm0 .xmm15
  , .movupsLoad .xmm12 memRdi
  , .movupsStore memR8Disp .xmm13
  , .movupdRR .xmm1 .xmm2
  , .movupdLoad .xmm3 memRsiIdx
  , .movupdStore memRdi .xmm4
  , .vfmadd213ss .xmm0 .xmm1 .xmm2
  , .vfmadd213sd .xmm8 .xmm9 .xmm10
  , .vfmadd213ps .ymm0 .ymm1 .ymm2
  , .vfmadd213pd .ymm8 .ymm9 .ymm10
  , .vaddps .ymm0 .ymm1 .ymm2
  , .vaddpd .ymm3 .ymm4 .ymm5
  , .vmulps .ymm6 .ymm7 .ymm8
  , .vmulpd .ymm9 .ymm10 .ymm11
  , .vmovupsRR .ymm12 .ymm13
  , .vmovupsLoad .ymm14 memR8Disp
  , .vmovupsStore memRsiIdx .ymm15
  , .vaddps512 .zmm0 .zmm1 .zmm2
  , .vaddpd512 .zmm16 .zmm17 .zmm18
  , .vmulps512 .zmm19 .zmm20 .zmm21
  , .vmulpd512 .zmm22 .zmm23 .zmm24
  , .vfmadd213ps512 .zmm25 .zmm26 .zmm27
  , .vfmadd213pd512 .zmm28 .zmm29 .zmm30
  , .vmovups512Load .zmm31 memR8Disp
  , .vmovups512Store memRsiIdx .zmm17
  , .ldmxcsr memRdi
  , .stmxcsr memR8Disp
  ]

#guard sampleFpInstrs.all fun i =>
  Fp.decode (Fp.encode i ++ [0x90]) == some (i, [0x90])

-- Check exact leading prefix bytes (3-byte VEX `0xC4`, 4-byte EVEX `0x62`, `0F AE /2`, `0F AE /3`).
#guard Fp.encode (.ldmxcsr memRdi) == [0x0F, 0xAE, 0x17]
#guard Fp.encode (.stmxcsr memRdi) == [0x0F, 0xAE, 0x1F]
#guard (Fp.encode (.vfmadd213ss .xmm0 .xmm1 .xmm2)).head? == some 0xC4
#guard (Fp.encode (.vaddps .ymm0 .ymm1 .ymm2)).head? == some 0xC4
#guard (Fp.encode (.vaddps512 .zmm0 .zmm1 .zmm2)).head? == some 0x62

-- Check `isHwFpOpcodeBytes` recognizes every encoded `FpInstr`.
#guard sampleFpInstrs.all fun i => Fp.isHwFpOpcodeBytes (Fp.encode i)

/-! ## 3. `ByteEval.fpStep` Executing `ldmxcsr [rdi]` -/

private def mkMemWithU32 (addr : Word) (val : UInt32) (readable : Bool) : Memory :=
  let m0 := if readable then Memory.flat else Memory.unmapped
  m0.write .w32 addr val.toUInt64

private def ldmxcsrBytes : ByteArray := Fp.encodeSeq [.ldmxcsr memRdi]

private def testFpStateMapped : ByteEval.FpState :=
  let core : Core := {
    registers := Registers.zero.set .rdi 0x2000
    memory := mkMemWithU32 0x2000 0x9FC0 true
    xmms := XMMRegisters.zero
  }
  ByteEval.FpState.ofState { core, rip := 0x1000, flags := {} }

private def testFpStateUnmapped : ByteEval.FpState :=
  let core : Core := {
    registers := Registers.zero.set .rdi 0x2000
    memory := mkMemWithU32 0x2000 0x9FC0 false
    xmms := XMMRegisters.zero
  }
  ByteEval.FpState.ofState { core, rip := 0x1000, flags := {} }

#guard (match ByteEval.fpStep ldmxcsrBytes 0x1000 testFpStateMapped with
  | .ok st' => st'.mxcsr == 0x9FC0 && st'.rip == 0x1003
  | .error _ => false)

#guard (match ByteEval.fpStep ldmxcsrBytes 0x1000 testFpStateUnmapped with
  | .error (.memory _) => true
  | _ => false)

/-! ## 4. `ELF.checkTextNoDeniedControl` `.text` Denylist Tests -/

private def baOf (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

-- Planted unauthorized encodings MUST be rejected outside `allowedRanges`:
#guard (ELF.checkTextNoDeniedControl [] (baOf [0x0F, 0xAE, 0x17])).isOk == false         -- ldmxcsr [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0x0F, 0xAE, 0x1F])).isOk == false         -- stmxcsr [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC5, 0xF8, 0xAE, 0x17])).isOk == false   -- vldmxcsr [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC5, 0xF8, 0xAE, 0x1F])).isOk == false   -- vstmxcsr [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE1, 0x78, 0xAE, 0x17])).isOk == false -- 3B VEX vldmxcsr
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE1, 0x78, 0xAE, 0x1F])).isOk == false -- 3B VEX vstmxcsr
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xD9, 0x2F])).isOk == false               -- fldcw [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0x0F, 0xAE, 0x0F])).isOk == false         -- fxrstor [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0x0F, 0xAE, 0x2F])).isOk == false         -- xrstor [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xDD, 0x07])).isOk == false               -- x87 fld qword [rdi]
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE2, 0x78, 0x49, 0xC0])).isOk == false -- AMX tilerelease
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE2, 0x7B, 0x4B, 0x04, 0x0F])).isOk == false -- AMX tileloadd
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE2, 0x7A, 0x5C, 0xC1])).isOk == false -- AMX tdpbf16ps
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE2, 0x7B, 0x5E, 0xC1])).isOk == false -- AMX tdpbssd
#guard (ELF.checkTextNoDeniedControl [] (baOf [0xC4, 0xE2, 0x78, 0xDC, 0xC1])).isOk == false -- AMX 0xDC

-- `ldmxcsr [rdi]` INSIDE `allowedRanges` is accepted, and fences (`lfence`/`mfence`/`sfence`) are not false positives:
#guard (ELF.checkTextNoDeniedControl [(0, 3)] (baOf [0x0F, 0xAE, 0x17, 0xC3])).isOk == true
#guard (ELF.checkTextNoDeniedControl [] (baOf [0x0F, 0xAE, 0xE8, 0x0F, 0xAE, 0xF0, 0x0F, 0xAE, 0xF8])).isOk == true

/-! ## 5. `@[ct]` Hardware FP Ban Tests -/

private def secretPolicy : Ct.CtPolicy :=
  { gpr := fun r => if r == .rdi then .secret else .pub }

private def pubPolicy : Ct.CtPolicy := { memDefault := .pub }

private def defaultAbs : Ct.AbsState := Ct.AbsState.ofPolicy {}
private def secretAbs : Ct.AbsState := Ct.AbsState.ofPolicy secretPolicy
private def pubAbs : Ct.AbsState := Ct.AbsState.ofPolicy pubPolicy

-- Reject planted HW FP `FpInstr` and raw FP bytes under secret `@[ct]` context:
#guard (match Ct.checkCtHwFpInstr 0 0x1000 secretAbs (.addss .xmm0 .xmm1) with
  | .error v => v.kind == .secretHwFpOp
  | .ok () => false)

#guard (match Ct.checkCtHwFpInstr 0 0x1000 secretAbs (.vfmadd213ps512 .zmm0 .zmm1 .zmm2) with
  | .error v => v.kind == .secretHwFpOp
  | .ok () => false)

#guard (match Ct.checkRawFpBytesInCt secretAbs (Fp.encodeSeq [.addss .xmm0 .xmm1]) with
  | .error v => v.kind == .secretHwFpOp
  | .ok () => false)

#guard (match Ct.checkRawFpBytesInCt secretAbs (Fp.encodeSeq [.vfmadd213ps .ymm0 .ymm1 .ymm2]) with
  | .error v => v.kind == .secretHwFpOp
  | .ok () => false)

-- Default policy (`memDefault := .secret`) fails closed on HW FP; explicit all-pub accepts; pure integer CT (`ret` = `0xC3`) accepts:
#guard (Ct.checkCtHwFpInstr 0 0x1000 defaultAbs (.addss .xmm0 .xmm1)).isOk == false
#guard (Ct.checkCtHwFpInstr 0 0x1000 pubAbs (.addss .xmm0 .xmm1)).isOk == true
#guard (Ct.checkRawFpBytesInCt pubAbs (Fp.encodeSeq [.addss .xmm0 .xmm1])).isOk == true
#guard (Ct.checkRawFpBytesInCt secretAbs (baOf [0xC3])).isOk == true

-- Verify `isHwFpOp` on existing integer ops is `false`:
#guard Ct.isHwFpOp { mn := .add, w := .w64, form := .RM, src := .w64 } == false

/-! ## 6. Zen 5 Erratum 1625 Safe FP Load Guard Tests -/

private def mappedSpecState : Spec.SpecState :=
  { gprs := Registers.zero, xmms := XMMRegisters.zero, mem := Memory.flat, rip := 0x1000 }

private def unmappedSpecState : Spec.SpecState :=
  { gprs := Registers.zero, xmms := XMMRegisters.zero, mem := Memory.unmapped, rip := 0x1000 }

#guard Spec.checkZen5Erratum1625Safe mappedSpecState 0x2000 64 == true
#guard (Spec.readFp? mappedSpecState 0x2000 64).isOk == true
#guard Spec.checkZen5Erratum1625Safe unmappedSpecState 0x2000 64 == false
#guard (Spec.readFp? unmappedSpecState 0x2000 64).isOk == false
#guard Spec.checkZen5Erratum1625Safe mappedSpecState 0x2FF0 64 == false  -- crosses 4 KiB page boundary
#guard (Spec.readFp? mappedSpecState 0x2FF0 64).isOk == false

/-! ## 7. `LDMXCSR` Reserved Bits `[31:16]` (`GAP-12` `#GP(0)` Enforcement) -/

private def dummyFpSem : Fp.FpSemantics where
  add32 := fun _ a _ => a
  sub32 := fun _ a _ => a
  mul32 := fun _ a _ => a
  div32 := fun _ a _ => a
  sqrt32 := fun _ a => a
  fma32 := fun _ a _ _ => a
  add64 := fun _ a _ => a
  sub64 := fun _ a _ => a
  mul64 := fun _ a _ => a
  div64 := fun _ a _ => a
  sqrt64 := fun _ a => a
  fma64 := fun _ a _ _ => a

private def mkMxcsrMem (addr : Word) (val : UInt32) : Memory :=
  (Memory.flat.writeLittle addr val.toNat 4)

private def mkFpStateWithMxcsrWord (val : UInt32) : Fp.FpState :=
  { gprs := fun r => if r == .rax then 0x2000 else 0
    zmms := fun _ => 0
    mem := mkMxcsrMem 0x2000 val
    rip := 0x1000
    mxcsr := 0x0000 }

private def mkByteFpStateWithMxcsrWord (val : UInt32) : ByteEval.FpState :=
  ByteEval.FpState.ofState {
    core := { registers := fun r => if r == .rax then 0x2000 else 0
              xmms := fun _ => 0
              memory := mkMxcsrMem 0x2000 val }
    rip := 0x1000
  } 0x0000

-- `ldmxcsr dword ptr [rax]` = `0F AE 10`
private def ldmxcsrRaxBytes : ByteArray := ByteArray.mk #[0x0F, 0xAE, 0x10]

-- Valid MXCSR `0x00001F80` succeeds in both `Fp.execFpInstr` and `ByteEval.fpStep`:
theorem ldmxcsr_valid_execFpInstr_ok :
    (match Fp.execFpInstr dummyFpSem (.ldmxcsr { base := some .rax }) (mkFpStateWithMxcsrWord 0x00001F80) with
      | .ok st' => st'.mxcsr == 0x00001F80
      | .error _ => false) = true := by decide

theorem ldmxcsr_valid_fpStep_ok :
    (match ByteEval.fpStep ldmxcsrRaxBytes 0x1000 (mkByteFpStateWithMxcsrWord 0x00001F80) with
      | .ok st' => st'.mxcsr == 0x00001F80 && st'.base.rip == 0x1003
      | .error _ => false) = true := by decide

-- Reserved MXCSR bits `[31:16]` nonzero (`0xFFFF1F80`, `0x00011F80`) fault fail-closed (`#GP(0)`):
theorem ldmxcsr_reserved_ffff_execFpInstr_fault :
    (match Fp.execFpInstr dummyFpSem (.ldmxcsr { base := some .rax }) (mkFpStateWithMxcsrWord 0xFFFF1F80) with
      | .error (.reservedMxcsr 0xFFFF1F80) => true
      | _ => false) = true := by decide

theorem ldmxcsr_reserved_bit16_execFpInstr_fault :
    (match Fp.execFpInstr dummyFpSem (.ldmxcsr { base := some .rax }) (mkFpStateWithMxcsrWord 0x00011F80) with
      | .error (.reservedMxcsr 0x00011F80) => true
      | _ => false) = true := by decide

theorem ldmxcsr_reserved_ffff_fpStep_fault :
    (match ByteEval.fpStep ldmxcsrRaxBytes 0x1000 (mkByteFpStateWithMxcsrWord 0xFFFF1F80) with
      | .error (.reservedMxcsr 0xFFFF1F80) => true
      | _ => false) = true := by decide

theorem ldmxcsr_reserved_bit16_fpStep_fault :
    (match ByteEval.fpStep ldmxcsrRaxBytes 0x1000 (mkByteFpStateWithMxcsrWord 0x00011F80) with
      | .error (.reservedMxcsr 0x00011F80) => true
      | _ => false) = true := by decide

/-! ## Axiom Fences (Strictly Standard Axioms Only) -/

/-- info: 'IxCC.Lir.noImplicitContraction_rejects_mul_add_to_fma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.noImplicitContraction_rejects_mul_add_to_fma

/-- info: 'IxCC.Lir.mul_add_ne_fma_witness' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Lir.mul_add_ne_fma_witness

/-- info: 'IxCC.Lir.lowerFpStmt_emits_fma_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.lowerFpStmt_emits_fma_iff

/-- info: 'IxCC.X86.Fp.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Fp.decode_encode

/-- info: 'IxCC.X86.Fp.isHwFpOpcodeBytes_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Fp.isHwFpOpcodeBytes_encode

/-- info: 'IxCC.X86.ByteEval.fpStep_ldmxcsr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ByteEval.fpStep_ldmxcsr

/-- info: 'IxCC.X86.ByteEval.fpStep_ldmxcsr_reserved_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ByteEval.fpStep_ldmxcsr_reserved_fault

/-- info: 'IxCC.X86.Fp.execFpInstr_ldmxcsr_reserved_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Fp.execFpInstr_ldmxcsr_reserved_fault

/-- info: 'IxCC.X86.ELF.checkTextNoDeniedControl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.checkTextNoDeniedControl_sound

/-- info: 'IxCC.X86.Ct.checkCtHwFpInstr_rejects_secret' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkCtHwFpInstr_rejects_secret

/-- info: 'IxCC.X86.Spec.readFp?_ok_of_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.X86.Spec.readFp?_ok_of_safe

end IxCCTests.X86.FpCt
