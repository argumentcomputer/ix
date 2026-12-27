import IxCCSdm.Proofs.Core

/-!
# Formal `ixcc_matches_sdm` Proofs — Core ALU, Moves, Sign/Zero-Extend & `BSWAP`/`CDQ`/`CQO`

Proves machine-checked equivalence between `IxCC.X86.Spec.Deterministic` (`archExec`,
`archAddFlags`, `archSubFlags`, `archLogicFlags`, `archAdcFlags`, `archSbbFlags`, `archTrunc`,
`archSignExt`, `archBswap`) and Intel SDM XML (`Instr_ADD`, `Instr_SUB`, `Instr_CMP`,
`Instr_AND`, `Instr_OR`, `Instr_XOR`, `Instr_TEST`, `Instr_ADC`, `Instr_SBB`, `Instr_NEG`,
`Instr_NOT`, `Instr_DEC`, `Instr_MOV`, `Instr_MOVZX`, `Instr_MOVSX`, `Instr_LEA`,
`Instr_BSWAP`, `Instr_SIGNEXTEND2`) across all operand widths (`w8`/`w16`/`w32`/`w64`).

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCSdm.Proofs

open IxCC.X86
open IxCC.X86.Spec
open IxCCSdm
open IxCCSdm.Spec

private theorem width_bits_pos (w : Width) : 0 < w.bits := by cases w <;> decide

/-! ## `ADD` / `SUB` / `CMP` / `ADC` / `SBB` -/

/-- `IxCC` `ADD` result and `archAddFlags` exactly match Intel SDM XML `Instr_ADD` at all 4 widths. -/
theorem ixcc_matches_sdm_add (w : Width) (l r : Word) (σ : St) :
    ((Instr_ADD (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l + r)⟩ ∧
        FlagsRefine (archAddFlags w l r) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  obtain ⟨af, hAdd⟩ := Add_exact_false w (archBv w l) (archBv w r)
  simp only [Instr_ADD, run_bind, Outcome.bind, hAdd,
    run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  refine ⟨by rw [archBv_add], ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archAddFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `SUB` result and `archSubFlags` exactly match Intel SDM XML `Instr_SUB` at all 4 widths. -/
theorem ixcc_matches_sdm_sub (w : Width) (l r : Word) (σ : St) :
    ((Instr_SUB (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l - r)⟩ ∧
        FlagsRefine (archSubFlags w l r) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  obtain ⟨af, hSub⟩ := Subtract_exact_false w (archBv w l) (archBv w r)
  simp only [Instr_SUB, run_bind, Outcome.bind, hSub,
    run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  refine ⟨by rw [archBv_sub], ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archSubFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `CMP` (`archSubFlags`) exactly matches Intel SDM XML `Instr_CMP` at all 4 widths. -/
theorem ixcc_matches_sdm_cmp (w : Width) (l r : Word) (σ : St) :
    ((Instr_CMP (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (_, σ') =>
        FlagsRefine (archSubFlags w l r) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  obtain ⟨af, hSub⟩ := Subtract_exact_false w (archBv w l) (archBv w r)
  simp only [Instr_CMP, run_bind, Outcome.bind, hSub,
    run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, Outcome.All, setStatus_eq]
  refine ⟨?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archSubFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `ADC` result and `archAdcFlags` exactly match Intel SDM XML `Instr_ADC` at all 4 widths. -/
theorem ixcc_matches_sdm_adc (w : Width) (l r : Word) (σ : St) :
    let cf := σ.rflags.getLsbD 0
    let c : Word := if cf then 1 else 0
    ((Instr_ADC (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l + r + c)⟩ ∧
        FlagsRefine (archAdcFlags w l r cf) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  intro cf c
  obtain ⟨af, hAdd⟩ := Add_exact w (archBv w l) (archBv w r) cf
  have hcfSlice : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool cf⟩ := by
    simp only [RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]; rfl
  have hcBv : BitVec.ofNat w.bits (if cf then 1 else 0) = archBv w c := archBv_ofBool w cf
  have hres : archBv w l + archBv w r + BitVec.ofNat w.bits (if cf then 1 else 0) = archBv w (l + r + c) := by
    rw [hcBv, ← archBv_add, ← archBv_add]
  simp only [Instr_ADC, run_bind, Outcome.bind, run_RFLAGS, hcfSlice, hAdd,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  refine ⟨by rw [hres], ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archAdcFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `SBB` result and `archSbbFlags` exactly match Intel SDM XML `Instr_SBB` at all 4 widths. -/
theorem ixcc_matches_sdm_sbb (w : Width) (l r : Word) (σ : St) :
    let cf := σ.rflags.getLsbD 0
    let c : Word := if cf then 1 else 0
    ((Instr_SBB (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l - r - c)⟩ ∧
        FlagsRefine (archSbbFlags w l r cf) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  intro cf c
  obtain ⟨af, hSub⟩ := Subtract_exact w (archBv w l) (archBv w r) cf
  have hcfSlice : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool cf⟩ := by
    simp only [RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]; rfl
  have hcBv : BitVec.ofNat w.bits (if cf then 1 else 0) = archBv w c := archBv_ofBool w cf
  have hres : archBv w l - archBv w r - BitVec.ofNat w.bits (if cf then 1 else 0) = archBv w (l - r - c) := by
    rw [hcBv, ← archBv_sub, ← archBv_sub]
  simp only [Instr_SBB, run_bind, Outcome.bind, run_RFLAGS, hcfSlice, hSub,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  refine ⟨by rw [hres], ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archSbbFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-! ## `AND` / `OR` / `XOR` / `TEST` -/

/-- `IxCC` `AND` result and `archLogicFlags` exactly match Intel SDM XML `Instr_AND`
for every possible choice of Intel's `UNSPECIFIED` `AF` bit. -/
theorem ixcc_matches_sdm_and (w : Width) (l r : Word) (σ : St) :
    ((Instr_AND (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l &&& r)⟩ ∧
        FlagsRefine (archLogicFlags w (l &&& r)) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
  simp only [Instr_AND, Logic.and_bits, ← archBv_and, run_bind, Outcome.bind,
    run_RFLAGS, run_liftM_unspec_1, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, h0,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  intro af
  refine ⟨trivial, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archLogicFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `OR` result and `archLogicFlags` exactly match Intel SDM XML `Instr_OR`. -/
theorem ixcc_matches_sdm_or (w : Width) (l r : Word) (σ : St) :
    ((Instr_OR (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l ||| r)⟩ ∧
        FlagsRefine (archLogicFlags w (l ||| r)) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
  simp only [Instr_OR, Logic.or_bits, ← archBv_or, run_bind, Outcome.bind,
    run_RFLAGS, run_liftM_unspec_1, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, h0,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  intro af
  refine ⟨trivial, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archLogicFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `XOR` result and `archLogicFlags` exactly match Intel SDM XML `Instr_XOR`. -/
theorem ixcc_matches_sdm_xor (w : Width) (l r : Word) (σ : St) :
    ((Instr_XOR (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l ^^^ r)⟩ ∧
        FlagsRefine (archLogicFlags w (l ^^^ r)) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
  simp only [Instr_XOR, Logic.xor_bits, ← archBv_xor, run_bind, Outcome.bind,
    run_RFLAGS, run_liftM_unspec_1, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, h0,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  intro af
  refine ⟨trivial, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archLogicFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `TEST` (`archLogicFlags w (l &&& r)`) exactly matches Intel SDM XML `Instr_TEST`. -/
theorem ixcc_matches_sdm_test (w : Width) (l r : Word) (σ : St) :
    ((Instr_TEST (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (_, σ') =>
        FlagsRefine (archLogicFlags w (l &&& r)) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
  simp only [Instr_TEST, Logic.and_bits, ← archBv_and, run_bind, Outcome.bind,
    run_RFLAGS, run_liftM_unspec_1, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, h0,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, Outcome.All, setStatus_eq]
  intro af
  refine ⟨?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archLogicFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-! ## `NOT` / `NEG` / `DEC` -/

/-- `IxCC` `NOT` (`~~~v`) exactly matches Intel SDM XML `Instr_NOT`. -/
theorem ixcc_matches_sdm_not (w : Width) (v : Word) :
    Instr_NOT (w.bits : Int) ⟨w.bits, archBv w v⟩ = ⟨w.bits, archBv w (~~~v)⟩ := by
  simp [Instr_NOT, Id.run, pure, Logic.not_bits, archBv_not]

/-- `IxCC` `NEG` (`0 - v` and `archSubFlags w 0 v`) exactly matches Intel SDM XML `Instr_NEG`. -/
theorem ixcc_matches_sdm_neg (w : Width) (v : Word) (σ : St) :
    ((Instr_NEG (w.bits : Int) ⟨w.bits, archBv w v⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (0 - v)⟩ ∧
        FlagsRefine (archSubFlags w 0 v) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  obtain ⟨af, hSub⟩ := Subtract_exact_false w (archBv w 0) (archBv w v)
  have hzero : Isa.Zero (w.bits : Int) = ⟨w.bits, archBv w 0⟩ := by
    simp only [Isa.Zero_mk, archBv, Bits.mk_inj]; cases w <;> decide
  have hcf : (if Isa.Is_Zero ⟨w.bits, archBv w v⟩ then Isa.bv 1 0x0 else Isa.bv 1 0x1) =
      ⟨1, BitVec.ofBool (decide ((archBv w 0).toNat < (archBv w v).toNat))⟩ := by
    have h0 : (archBv w 0).toNat = 0 := by cases w <;> decide
    rw [h0, Isa.Is_Zero_mk]
    by_cases hv : archBv w v = 0
    · simp [hv, Isa.bv]
    · have hpos : 0 < (archBv w v).toNat :=
        Nat.pos_of_ne_zero (fun hz => hv (BitVec.eq_of_toNat_eq (by simpa using hz)))
      have hbf : (archBv w v == 0) = false := beq_false_of_ne hv
      rw [hbf, ite_eq_right Bool.false_ne_true, decide_eq_true hpos]; rfl
  unfold Instr_NEG; dsimp only; rw [hzero, hSub, hcf]
  simp only [run_bind, Outcome.bind,
    run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  refine ⟨by rw [archBv_sub], ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
  unfold archSubFlags archPackFlags
  exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _

/-- `IxCC` `DEC` (`v - 1`, preserving `CF`, updating `ZF`/`SF`/`OF` per `archSubFlags w v 1`)
exactly matches Intel SDM XML `Instr_DEC` (Sail-unmapped row!). -/
theorem ixcc_matches_sdm_dec (w : Width) (v : Word) (fl : ByteEval.Flags) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) :
    let sf := archSubFlags w v 1
    let fl' : ByteEval.Flags := { carry := fl.carry, zero := sf.zero, sign := sf.sign, overflow := sf.overflow }
    ((Instr_DEC (w.bits : Int) ⟨w.bits, archBv w v⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (v - 1)⟩ ∧
        FlagsRefine fl' σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  intro sf fl'
  obtain ⟨af, hSub⟩ := Subtract_exact w (archBv w v) (archBv w 0) true
  have hzero : Isa.Zero (w.bits : Int) = ⟨w.bits, archBv w 0⟩ := by
    simp only [Isa.Zero_mk, archBv, Bits.mk_inj]; cases w <;> decide
  have hone : (Isa.bv 1 0x1 : Bits) = ⟨1, BitVec.ofBool true⟩ := rfl
  have h1bv : BitVec.ofNat w.bits 1 = archBv w 1 := by cases w <;> decide
  have h0bv : archBv w 0 = 0#w.bits := by cases w <;> decide
  have h0int : (archBv w 0).toInt = 0 := by cases w <;> decide
  have h1int : (archBv w 1).toInt = 1 := by cases w <;> decide
  have hres : archBv w v - archBv w 0 - BitVec.ofNat w.bits 1 = archBv w (v - 1) := by
    rw [h0bv, h1bv, BitVec.sub_zero, ← archBv_sub]
  have hofEq : decide ((archBv w (v - 1)).toInt ≠ (archBv w v).toInt - (archBv w 0).toInt - 1) =
      decide ((archBv w v - archBv w 1).toInt ≠ (archBv w v).toInt - (archBv w 1).toInt) := by
    rw [archBv_sub, h0int, h1int, Int.sub_zero]
  simp only [Instr_DEC, hzero, hone, hSub, ite_true, hres, hofEq, run_bind, Outcome.bind,
    run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    slice_msb (width_bits_pos w), Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, run_pure, Outcome.All]
  refine ⟨trivial, ?_, ?_, trivial, trivial, trivial, trivial⟩
  · constructor
    · intro b hb
      simp only [fl'] at hb
      rw [setFlag_getLsbD 2 0 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 4 0 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 6 0 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 7 0 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 11 0 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.cf b hb
    · intro b hb
      simp only [fl', sf, archSubFlags, archPackFlags] at hb
      cases hb
      rw [setFlag_getLsbD 2 6 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 4 6 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 6 6 _ _ (by decide), ite_eq_left rfl, archBv_sub]
    · intro b hb
      simp only [fl', sf, archSubFlags, archPackFlags] at hb
      cases hb
      rw [setFlag_getLsbD 2 7 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 4 7 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 6 7 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 7 7 _ _ (by decide), ite_eq_left rfl, archBv_sub]
    · intro b hb
      simp only [fl', sf, archSubFlags, archPackFlags] at hb
      cases hb
      rw [setFlag_getLsbD 2 11 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 4 11 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 6 11 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 7 11 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 11 11 _ _ (by decide), ite_eq_left rfl]
  · rw [setFlag_getLsbD 2 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 4 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 6 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 7 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]

/-! ## `MOV` / `MOVZX` / `MOVSX` / `MOVSXD` / `LEA` / `BSWAP` / `CDQ` / `CQO` -/

theorem ixcc_matches_sdm_mov (w : Width) (v : Word) :
    Instr_MOV (w.bits : Int) ⟨w.bits, archBv w v⟩ = ⟨w.bits, archBv w v⟩ := rfl

theorem ixcc_matches_sdm_lea (w : Width) (ea : Word) :
    Instr_LEA (w.bits : Int) ⟨64, ea.toBitVec⟩ = ⟨w.bits, archBv w ea⟩ := by
  cases w <;> simp [Instr_LEA, Id.run, pure, Sliceable.slice_mk, archBv]

theorem ixcc_matches_sdm_movzx (src dst : Width) (v : Word) :
    Instr_MOVZX (src.bits : Int) (dst.bits : Int) ⟨src.bits, archBv src v⟩ =
      ⟨dst.bits, archBv dst (archTrunc src v)⟩ := by
  simp only [Instr_MOVZX, Id.run, pure, Isa.Zero_Extend, Int.toNat_natCast, archBv,
    archTrunc_toBitVec, Bits.mk_inj]
  cases src <;> cases dst <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi,
      show i < 64 by dsimp only [Width.bits] at hi; omega])

theorem ixcc_matches_sdm_movsx (src dst : Width) (v : Word) :
    Instr_MOVSX (dst.bits : Int) (src.bits : Int) ⟨src.bits, archBv src v⟩ =
      ⟨dst.bits, archBv dst (archSignExt src v)⟩ := by
  simp only [Instr_MOVSX, Id.run, pure, Isa.Sign_Extend, Int.toNat_natCast, archBv,
    archSignExt_toBitVec, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by cases dst <;> dsimp only [Width.bits] at hi <;> omega
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
  simp [hi, hi64]

private theorem u64_byte_getLsbD (x shift : Word) (k : Nat) (hshift : shift.toNat < 64) (hk : k < 64) :
    (((x >>> shift) &&& 0xff).toBitVec).getLsbD k =
      (decide (k < 8) && x.toBitVec.getLsbD (shift.toNat + k)) := by
  rw [UInt64.toBitVec_and, u64_shiftRight_toBitVec x shift hshift, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, show (0xff : UInt64).toBitVec = 0xff#64 from rfl]
  by_cases h8 : k < 8
  · have ht : (0xff#64).getLsbD k = true := by revert k; decide
    rw [ht, decide_eq_true h8, Bool.and_true, Bool.true_and]
  · have hf : (0xff#64).getLsbD k = false := by
      have : k < 64 ∧ ¬ k < 8 := ⟨hk, h8⟩
      revert k; decide
    rw [hf, decide_eq_false h8, Bool.and_false, Bool.false_and]

private theorem u64_byte0_getLsbD (x : Word) (k : Nat) (hk : k < 64) :
    ((x &&& 0xff).toBitVec).getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  have := u64_byte_getLsbD x 0 k (by decide) hk
  simpa [UInt64.shiftRight_zero] using this

private theorem u64_shl_const_getLsbD (x shift : Word) (k : Nat) (hshift : shift.toNat < 64) (hk : k < 64) :
    ((x <<< shift).toBitVec).getLsbD k =
      (decide (shift.toNat ≤ k) && x.toBitVec.getLsbD (k - shift.toNat)) := by
  rw [u64_shiftLeft_toBitVec x shift hshift, BitVec.getLsbD_shiftLeft, decide_eq_true hk, Bool.true_and]
  by_cases h : k < shift.toNat
  · simp [h, show ¬ shift.toNat ≤ k by omega]
  · simp [h, show shift.toNat ≤ k by omega]

/-- `IxCC` `BSWAP` (`archBswap`) matches Intel SDM XML `Instr_BSWAP` at 32 and 64 bits. -/
theorem ixcc_matches_sdm_bswap (w : Width) (hw : w = .w32 ∨ w = .w64) (v : Word) (σ : St) :
    (Instr_BSWAP (w.bits : Int) ⟨w.bits, archBv w v⟩).run σ =
      .ok (⟨w.bits, archBv w (archBswap w v)⟩, σ) := by
  rcases hw with rfl | rfl
  · -- w32
    have hfold :
        Byte_Reverse ⟨32, archBv .w32 v⟩ 4 = ⟨32, archBv .w32 (archBswap .w32 v)⟩ := by
      have h1 := bits_lane_fold_eq 32 8 4 (by decide) (by decide)
        (fun i => ((archBv .w32 v) >>> ((3 - i) * 8)).setWidth 8)
        (archBv .w32 (archBswap .w32 v))
        (fun k hk => by
          have hk64 : k < 64 := by omega
          have hq : k / 8 < 4 := by omega
          have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
          change ((archBswap .w32 v).toBitVec.setWidth 32).getLsbD k =
            (((v.toBitVec.setWidth 32) >>> ((3 - k / 8) * 8)).setWidth 8).getLsbD (k % 8)
          simp only [archBswap, UInt64.toBitVec_or, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hk, hr, decide_true, Bool.true_and]
          rw [u64_shl_const_getLsbD _ 24 k (by decide) hk64,
              u64_shl_const_getLsbD _ 16 k (by decide) hk64,
              u64_shl_const_getLsbD _ 8 k (by decide) hk64,
              u64_byte0_getLsbD _ (k - (24 : UInt64).toNat) (by omega),
              u64_byte_getLsbD _ 8 (k - (16 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 16 (k - (8 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 24 k (by decide) hk64,
              archTrunc_toBitVec]
          simp only [show (24 : UInt64).toNat = 24 from rfl, show (16 : UInt64).toNat = 16 from rfl,
            show (8 : UInt64).toNat = 8 from rfl]
          match hdiv : k / 8, hq with
          | 0, _ =>
            simp [show ¬ (24 ≤ k) by omega, show ¬ (16 ≤ k) by omega, show ¬ (8 ≤ k) by omega,
              show k < 8 by omega, show 24 + k = (3 - 0) * 8 + k % 8 by omega,
              show 24 + k % 8 < 32 by omega, show 24 + k % 8 < 64 by omega, Width.bits]
          | 1, _ =>
            simp [show ¬ (24 ≤ k) by omega, show ¬ (16 ≤ k) by omega, show 8 ≤ k by omega,
              show k - 8 < 8 by omega, show ¬ (k < 8) by omega,
              show 16 + (k - 8) = (3 - 1) * 8 + k % 8 by omega,
              show 16 + k % 8 < 32 by omega, show 16 + k % 8 < 64 by omega, Width.bits]
          | 2, _ =>
            simp [show ¬ (24 ≤ k) by omega, show 16 ≤ k by omega, show 8 ≤ k by omega,
              show k - 16 < 8 by omega, show ¬ (k - 8 < 8) by omega, show ¬ (k < 8) by omega,
              show 8 + (k - 16) = (3 - 2) * 8 + k % 8 by omega,
              show 8 + k % 8 < 32 by omega, show 8 + k % 8 < 64 by omega, Width.bits]
          | 3, _ =>
            simp [show 24 ≤ k by omega, show 16 ≤ k by omega, show 8 ≤ k by omega,
              show ¬ (k - 16 < 8) by omega, show ¬ (k - 8 < 8) by omega, show ¬ (k < 8) by omega,
              show k - 24 = (3 - 3) * 8 + k % 8 by omega, hr,
              show k % 8 < 32 by omega, show k % 8 < 64 by omega, Width.bits])
      have hlhs : Byte_Reverse ⟨32, archBv .w32 v⟩ 4 =
          (List.range 4).foldl (fun (acc : Bits) (i : Nat) =>
            Isa.setSlice acc ((i : Int) * (8 : Int)) (8 : Int)
              ⟨8, ((archBv .w32 v) >>> ((3 - i) * 8)).setWidth 8⟩) ⟨32, 0#32⟩ := by
        unfold Byte_Reverse
        have hstep := forIn_intRange_Id 4 ⟨32, 0#32⟩ (fun i (acc : Bits) =>
          Isa.setSlice acc ((i : Int) * 8) 8 ⟨8, ((archBv .w32 v) >>> ((3 - i) * 8)).setWidth 8⟩)
        rw [← hstep]
        rfl
      exact hlhs.trans h1
    simp only [Instr_BSWAP, Width.bits, IsaEq.eq_decide, show ((32 : Nat) : Int) = 32 from rfl,
      show decide ((32 : Int) = 16) = false from rfl, Bool.false_eq_true, ite_false,
      run_bind, Outcome.bind, show Isa.div 32 8 = .ok 4 from rfl, run_lift_ok, run_pure, hfold]
  · -- w64
    have hfold :
        Byte_Reverse ⟨64, archBv .w64 v⟩ 8 = ⟨64, archBv .w64 (archBswap .w64 v)⟩ := by
      have h1 := bits_lane_fold_eq 64 8 8 (by decide) (by decide)
        (fun i => ((archBv .w64 v) >>> ((7 - i) * 8)).setWidth 8)
        (archBv .w64 (archBswap .w64 v))
        (fun k hk => by
          have hq : k / 8 < 8 := by omega
          have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
          change ((archBswap .w64 v).toBitVec.setWidth 64).getLsbD k =
            (((v.toBitVec.setWidth 64) >>> ((7 - k / 8) * 8)).setWidth 8).getLsbD (k % 8)
          simp only [archBswap, UInt64.toBitVec_or, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hk, hr, decide_true, Bool.true_and]
          rw [u64_shl_const_getLsbD _ 56 k (by decide) hk,
              u64_shl_const_getLsbD _ 48 k (by decide) hk,
              u64_shl_const_getLsbD _ 40 k (by decide) hk,
              u64_shl_const_getLsbD _ 32 k (by decide) hk,
              u64_shl_const_getLsbD _ 24 k (by decide) hk,
              u64_shl_const_getLsbD _ 16 k (by decide) hk,
              u64_shl_const_getLsbD _ 8 k (by decide) hk,
              u64_byte0_getLsbD _ (k - (56 : UInt64).toNat) (by omega),
              u64_byte_getLsbD _ 8 (k - (48 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 16 (k - (40 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 24 (k - (32 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 32 (k - (24 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 40 (k - (16 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 48 (k - (8 : UInt64).toNat) (by decide) (by omega),
              u64_byte_getLsbD _ 56 k (by decide) hk,
              archTrunc_toBitVec]
          simp only [show (56 : UInt64).toNat = 56 from rfl, show (48 : UInt64).toNat = 48 from rfl,
            show (40 : UInt64).toNat = 40 from rfl, show (32 : UInt64).toNat = 32 from rfl,
            show (24 : UInt64).toNat = 24 from rfl, show (16 : UInt64).toNat = 16 from rfl,
            show (8 : UInt64).toNat = 8 from rfl]
          match hdiv : k / 8, hq with
          | 0, _ =>
            simp [show ¬ (56 ≤ k) by omega, show ¬ (48 ≤ k) by omega, show ¬ (40 ≤ k) by omega,
              show ¬ (32 ≤ k) by omega, show ¬ (24 ≤ k) by omega, show ¬ (16 ≤ k) by omega,
              show ¬ (8 ≤ k) by omega, show k < 8 by omega,
              show 56 + k = (7 - 0) * 8 + k % 8 by omega, show 56 + k % 8 < 64 by omega, Width.bits]
          | 1, _ =>
            simp [show ¬ (56 ≤ k) by omega, show ¬ (48 ≤ k) by omega, show ¬ (40 ≤ k) by omega,
              show ¬ (32 ≤ k) by omega, show ¬ (24 ≤ k) by omega, show ¬ (16 ≤ k) by omega,
              show 8 ≤ k by omega, show k - 8 < 8 by omega, show ¬ (k < 8) by omega,
              show 48 + (k - 8) = (7 - 1) * 8 + k % 8 by omega, show 48 + k % 8 < 64 by omega, Width.bits]
          | 2, _ =>
            simp [show ¬ (56 ≤ k) by omega, show ¬ (48 ≤ k) by omega, show ¬ (40 ≤ k) by omega,
              show ¬ (32 ≤ k) by omega, show ¬ (24 ≤ k) by omega, show 16 ≤ k by omega,
              show 8 ≤ k by omega, show k - 16 < 8 by omega, show ¬ (k - 8 < 8) by omega,
              show ¬ (k < 8) by omega,
              show 40 + (k - 16) = (7 - 2) * 8 + k % 8 by omega, show 40 + k % 8 < 64 by omega, Width.bits]
          | 3, _ =>
            simp [show ¬ (56 ≤ k) by omega, show ¬ (48 ≤ k) by omega, show ¬ (40 ≤ k) by omega,
              show ¬ (32 ≤ k) by omega, show 24 ≤ k by omega, show 16 ≤ k by omega,
              show 8 ≤ k by omega, show k - 24 < 8 by omega, show ¬ (k - 16 < 8) by omega,
              show ¬ (k - 8 < 8) by omega, show ¬ (k < 8) by omega,
              show 32 + (k - 24) = (7 - 3) * 8 + k % 8 by omega, show 32 + k % 8 < 64 by omega, Width.bits]
          | 4, _ =>
            simp [show ¬ (56 ≤ k) by omega, show ¬ (48 ≤ k) by omega, show ¬ (40 ≤ k) by omega,
              show 32 ≤ k by omega, show 24 ≤ k by omega, show 16 ≤ k by omega,
              show 8 ≤ k by omega, show k - 32 < 8 by omega, show ¬ (k - 24 < 8) by omega,
              show ¬ (k - 16 < 8) by omega, show ¬ (k - 8 < 8) by omega, show ¬ (k < 8) by omega,
              show 24 + (k - 32) = (7 - 4) * 8 + k % 8 by omega, show 24 + k % 8 < 64 by omega, Width.bits]
          | 5, _ =>
            simp [show ¬ (56 ≤ k) by omega, show ¬ (48 ≤ k) by omega, show 40 ≤ k by omega,
              show 32 ≤ k by omega, show 24 ≤ k by omega, show 16 ≤ k by omega,
              show 8 ≤ k by omega, show k - 40 < 8 by omega, show ¬ (k - 32 < 8) by omega,
              show ¬ (k - 24 < 8) by omega, show ¬ (k - 16 < 8) by omega, show ¬ (k - 8 < 8) by omega,
              show ¬ (k < 8) by omega,
              show 16 + (k - 40) = (7 - 5) * 8 + k % 8 by omega, show 16 + k % 8 < 64 by omega, Width.bits]
          | 6, _ =>
            simp [show ¬ (56 ≤ k) by omega, show 48 ≤ k by omega, show 40 ≤ k by omega,
              show 32 ≤ k by omega, show 24 ≤ k by omega, show 16 ≤ k by omega,
              show 8 ≤ k by omega, show k - 48 < 8 by omega, show ¬ (k - 40 < 8) by omega,
              show ¬ (k - 32 < 8) by omega, show ¬ (k - 24 < 8) by omega, show ¬ (k - 16 < 8) by omega,
              show ¬ (k - 8 < 8) by omega, show ¬ (k < 8) by omega,
              show 8 + (k - 48) = (7 - 6) * 8 + k % 8 by omega, show 8 + k % 8 < 64 by omega, Width.bits]
          | 7, _ =>
            simp [show 56 ≤ k by omega, show 48 ≤ k by omega, show 40 ≤ k by omega,
              show 32 ≤ k by omega, show 24 ≤ k by omega, show 16 ≤ k by omega,
              show 8 ≤ k by omega, show ¬ (k - 48 < 8) by omega,
              show ¬ (k - 40 < 8) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 24 < 8) by omega,
              show ¬ (k - 16 < 8) by omega, show ¬ (k - 8 < 8) by omega, show ¬ (k < 8) by omega,
              show k - 56 = (7 - 7) * 8 + k % 8 by omega, hr, show k % 8 < 64 by omega, Width.bits])
      have hlhs : Byte_Reverse ⟨64, archBv .w64 v⟩ 8 =
          (List.range 8).foldl (fun (acc : Bits) (i : Nat) =>
            Isa.setSlice acc ((i : Int) * (8 : Int)) (8 : Int)
              ⟨8, ((archBv .w64 v) >>> ((7 - i) * 8)).setWidth 8⟩) ⟨64, 0#64⟩ := by
        unfold Byte_Reverse
        have hstep := forIn_intRange_Id 8 ⟨64, 0#64⟩ (fun i (acc : Bits) =>
          Isa.setSlice acc ((i : Int) * 8) 8 ⟨8, ((archBv .w64 v) >>> ((7 - i) * 8)).setWidth 8⟩)
        rw [← hstep]
        rfl
      exact hlhs.trans h1
    simp only [Instr_BSWAP, Width.bits, IsaEq.eq_decide, show ((64 : Nat) : Int) = 64 from rfl,
      show decide ((64 : Int) = 16) = false from rfl, Bool.false_eq_true, ite_false,
      run_bind, Outcome.bind, show Isa.div 64 8 = .ok 8 from rfl, run_lift_ok, run_pure, hfold]

private theorem u64_allOnes_toBitVec : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := by
  have h64 : 2 ^ 64 = 18446744073709551616 := by
    have h8 : 2 ^ 8 = 256 := rfl
    have h16 : 2 ^ 16 = 65536 := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, h8]
    have h32 : 2 ^ 32 = 4294967296 := by rw [show 32 = 16 + 16 from rfl, Nat.pow_add, h16]
    rw [show 64 = 32 + 32 from rfl, Nat.pow_add, h32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes, h64]; rfl

/-- `IxCC` `CDQ` (`specExec` on `RelSpec`) exactly matches Intel SDM XML `Instr_SIGNEXTEND2 32` (Sail-unmapped!). -/
theorem ixcc_matches_sdm_cdq (st : SpecState) (σ : St) (hrel : RelSpec st σ) :
    ∃ st', specExec { op := { mn := .cdq, w := .w32, form := .ZO }, args := [], length := 1 } st = .ok st' ∧
      (Instr_SIGNEXTEND2 32).run σ =
        .ok ((), { σ with gpr := update σ.gpr (gprIndex .rdx) (st'.gprs .rdx).toBitVec }) := by
  let v_rdx : Word := if (archBv .w32 (st.gprs .rax)).msb then 0xffffffffffffffff else 0
  let st' : SpecState := { archWriteReg st .w32 .rdx v_rdx with rip := st.rip + 1 }
  have hspec : specExec { op := { mn := .cdq, w := .w32, form := .ZO }, args := [], length := 1 } st = .ok st' := rfl
  refine ⟨st', hspec, ?_⟩
  have hrax : σ.gpr 0 = (st.gprs .rax).toBitVec := hrel.gpr .rax
  have hall32 : ((0xffffffffffffffff : UInt64).toBitVec.setWidth 32) = BitVec.allOnes 32 := by
    rw [u64_allOnes_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk]
  have hval : ((BitVec.signExtend 64 ((st.gprs .rax).toBitVec.setWidth 32)) >>> 32).setWidth 32 =
      archBv .w32 v_rdx := by
    dsimp only [v_rdx]
    change ((BitVec.signExtend 64 (archBv .w32 (st.gprs .rax))) >>> 32).setWidth 32 = _
    cases hmsb : (archBv .w32 (st.gprs .rax)).msb
    · simp only [Bool.false_eq_true, ite_false]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend]
      simp [Width.bits, hk, show 32 + k < 64 by omega, archBv]
      exact hmsb
    · simp only [ite_true, archBv_eq, Width.bits, hall32]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend]
      simp only [BitVec.getLsbD_allOnes, hk, decide_true, Bool.true_and,
        show 32 + k < 64 by omega, show ¬ (32 + k < 32) by omega, ite_false]
      exact hmsb
  have hslice : Sliceable.slice
      (Isa.Sign_Extend (Sliceable.slice (⟨64, σ.gpr 0⟩ : Bits) (0 : Int) (32 : Int)) ((32 : Int) * (2 : Int)))
      (32 : Int) (32 : Int) = ⟨Width.w32.bits, archBv .w32 v_rdx⟩ := by
    rw [hrax]
    simp only [Sliceable.slice_mk, Isa.Sign_Extend,
      show Int.toNat (0 : Int) = 0 from rfl, show Int.toNat (32 : Int) = 32 from rfl,
      BitVec.ushiftRight_zero]
    exact congrArg (Bits.mk 32) hval
  simp only [Instr_SIGNEXTEND2, Write_RDX, RAX, RDX, RDX_write, gprRead, gprWrite,
    run_bind, run_get, run_pure, Outcome.bind, hslice, Merge_GPR_eq .w32, Bits.as_mk,
    run_lift_ok, run_modify]
  have hupd : mergeRegVal .w32 (σ.gpr 2) (archBv .w32 v_rdx) = (st'.gprs .rdx).toBitVec := by
    change mergeRegVal .w32 (σ.gpr 2) (archBv .w32 v_rdx) = ((archWriteReg st .w32 .rdx v_rdx).gprs .rdx).toBitVec
    rw [archWriteReg_toBitVec]; rfl
  rw [hupd]; rfl

/-- `IxCC` `CQO` (`specExec` on `RelSpec`) exactly matches Intel SDM XML `Instr_SIGNEXTEND2 64` (Sail-unmapped!). -/
theorem ixcc_matches_sdm_cqo (st : SpecState) (σ : St) (hrel : RelSpec st σ) :
    ∃ st', specExec { op := { mn := .cqo, w := .w64, form := .ZO }, args := [], length := 2 } st = .ok st' ∧
      (Instr_SIGNEXTEND2 64).run σ =
        .ok ((), { σ with gpr := update σ.gpr (gprIndex .rdx) (st'.gprs .rdx).toBitVec }) := by
  let v_rdx : Word := if (archBv .w64 (st.gprs .rax)).msb then 0xffffffffffffffff else 0
  let st' : SpecState := { archWriteReg st .w64 .rdx v_rdx with rip := st.rip + 2 }
  have hspec : specExec { op := { mn := .cqo, w := .w64, form := .ZO }, args := [], length := 2 } st = .ok st' := rfl
  refine ⟨st', hspec, ?_⟩
  have hrax : σ.gpr 0 = (st.gprs .rax).toBitVec := hrel.gpr .rax
  have hall64 : ((0xffffffffffffffff : UInt64).toBitVec.setWidth 64) = BitVec.allOnes 64 := by
    rw [u64_allOnes_toBitVec, BitVec.setWidth_eq]
  have hval : ((BitVec.signExtend 128 ((st.gprs .rax).toBitVec.setWidth 64)) >>> 64).setWidth 64 =
      archBv .w64 v_rdx := by
    dsimp only [v_rdx]
    change ((BitVec.signExtend 128 (archBv .w64 (st.gprs .rax))) >>> 64).setWidth 64 = _
    cases hmsb : (archBv .w64 (st.gprs .rax)).msb
    · simp only [Bool.false_eq_true, ite_false]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend]
      simp [Width.bits, hk, show 64 + k < 128 by omega, archBv]
      exact hmsb
    · simp only [ite_true, archBv_eq, Width.bits, hall64]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend]
      simp only [BitVec.getLsbD_allOnes, hk, decide_true, Bool.true_and,
        show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega, ite_false]
      exact hmsb
  have hslice : Sliceable.slice
      (Isa.Sign_Extend (Sliceable.slice (⟨64, σ.gpr 0⟩ : Bits) (0 : Int) (64 : Int)) ((64 : Int) * (2 : Int)))
      (64 : Int) (64 : Int) = ⟨Width.w64.bits, archBv .w64 v_rdx⟩ := by
    rw [hrax]
    simp only [Sliceable.slice_mk, Isa.Sign_Extend,
      show Int.toNat (0 : Int) = 0 from rfl, show Int.toNat (64 : Int) = 64 from rfl,
      BitVec.ushiftRight_zero]
    exact congrArg (Bits.mk 64) hval
  simp only [Instr_SIGNEXTEND2, Write_RDX, RAX, RDX, RDX_write, gprRead, gprWrite,
    run_bind, run_get, run_pure, Outcome.bind, hslice, Merge_GPR_eq .w64, Bits.as_mk,
    run_lift_ok, run_modify]
  have hupd : mergeRegVal .w64 (σ.gpr 2) (archBv .w64 v_rdx) = (st'.gprs .rdx).toBitVec := by
    change mergeRegVal .w64 (σ.gpr 2) (archBv .w64 v_rdx) = ((archWriteReg st .w64 .rdx v_rdx).gprs .rdx).toBitVec
    rw [archWriteReg_toBitVec]; rfl
  rw [hupd]; rfl

end IxCCSdm.Proofs
