import IxCCSdm.Proofs.Core

/-!
# Formal `ixcc_matches_sdm` Proofs — ADX (`ADCX`/`ADOX`) & BMI1/BMI2/ABM (`MULX`/`RORX`/`SHLX`/`SHRX`/`SARX`/`LZCNT`/`TZCNT`/`POPCNT`/`BSR`)

Proves machine-checked equivalence between `IxCC.X86.Spec.Deterministic` and Intel SDM XML
for the entire Sail-unmapped ADX / BMI1 / BMI2 / ABM instruction suite (11 mnemonics),
including full architectural `Spec.step (FormName.run ...)` theorems on `RelSpec` for 64-bit
`ADCX`, `ADOX`, and `MULX` (explicitly proving `dstLo = dstHi` aliasing!).

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCSdm.Proofs

open IxCC.X86
open IxCC.X86.Spec
open IxCCSdm
open IxCCSdm.Spec

/-! ## ADX: `ADCX` and `ADOX` -/

/-- `IxCC` `ADCX` result and carry-only flag update (`archAdcFlags` carry into `CF`,
all other flags preserved) exactly match Intel SDM XML `Instr_ADCX` at `w32` and `w64`. -/
theorem ixcc_matches_sdm_adcx (w : Width) (l r : Word) (fl : ByteEval.Flags) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) :
    let cf := σ.rflags.getLsbD 0
    let c : Word := if cf then 1 else 0
    let fl' : ByteEval.Flags := { fl with carry := (archAdcFlags w l r cf).carry }
    (Instr_ADCX (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ =
      .ok (⟨w.bits, archBv w (l + r + c)⟩,
           { σ with rflags := setFlag 0 (decide (2 ^ w.bits ≤ (archBv w l).toNat + (archBv w r).toNat + (if cf then 1 else 0))) σ.rflags }) ∧
    FlagsRefine fl' (setFlag 0 (decide (2 ^ w.bits ≤ (archBv w l).toNat + (archBv w r).toNat + (if cf then 1 else 0))) σ.rflags) ∧
    (setFlag 0 (decide (2 ^ w.bits ≤ (archBv w l).toNat + (archBv w r).toNat + (if cf then 1 else 0))) σ.rflags).getLsbD 18 = σ.rflags.getLsbD 18 := by
  intro cf c fl'
  obtain ⟨af, hAdd⟩ := Add_exact w (archBv w l) (archBv w r) cf
  have hcfSlice : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool cf⟩ := by
    simp only [RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]; rfl
  have hcBv : BitVec.ofNat w.bits (if cf then 1 else 0) = archBv w c := archBv_ofBool w cf
  have hres : archBv w l + archBv w r + BitVec.ofNat w.bits (if cf then 1 else 0) = archBv w (l + r + c) := by
    rw [hcBv, ← archBv_add, ← archBv_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Instr_ADCX, run_bind, Outcome.bind, run_RFLAGS, hcfSlice, hAdd, hres,
      RFLAGS_Type.set_CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      setSlice_bv1, run_RFLAGS_write, run_pure]
  · refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := fun b hb => ?_ }
    · simp only [fl', archAdcFlags, archPackFlags] at hb
      cases hb
      rw [setFlag_getLsbD 0 0 _ _ (by decide)]; rfl
    · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.zf b hb
    · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.sf b hb
    · rw [setFlag_getLsbD 0 11 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.of_ b hb
  · rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide)]

/-- `IxCC` `ADOX` result and overflow-only flag update (`archAdcFlags` carry into `OF`,
all other flags preserved) exactly match Intel SDM XML `Instr_ADOX` at `w32` and `w64`. -/
theorem ixcc_matches_sdm_adox (w : Width) (l r : Word) (fl : ByteEval.Flags) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) :
    let ov := σ.rflags.getLsbD 11
    let c : Word := if ov then 1 else 0
    let fl' : ByteEval.Flags := { fl with overflow := (archAdcFlags w l r ov).carry }
    (Instr_ADOX (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ =
      .ok (⟨w.bits, archBv w (l + r + c)⟩,
           { σ with rflags := setFlag 11 (decide (2 ^ w.bits ≤ (archBv w l).toNat + (archBv w r).toNat + (if ov then 1 else 0))) σ.rflags }) ∧
    FlagsRefine fl' (setFlag 11 (decide (2 ^ w.bits ≤ (archBv w l).toNat + (archBv w r).toNat + (if ov then 1 else 0))) σ.rflags) ∧
    (setFlag 11 (decide (2 ^ w.bits ≤ (archBv w l).toNat + (archBv w r).toNat + (if ov then 1 else 0))) σ.rflags).getLsbD 18 = σ.rflags.getLsbD 18 := by
  intro ov c fl'
  obtain ⟨af, hAdd⟩ := Add_exact w (archBv w l) (archBv w r) ov
  have hovSlice : RFLAGS_Type.OF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool ov⟩ := by
    simp only [RFLAGS_Type.OF, show ((11 : Int)) = ((11 : Nat) : Int) from rfl, slice_bit]; rfl
  have hcBv : BitVec.ofNat w.bits (if ov then 1 else 0) = archBv w c := archBv_ofBool w ov
  have hres : archBv w l + archBv w r + BitVec.ofNat w.bits (if ov then 1 else 0) = archBv w (l + r + c) := by
    rw [hcBv, ← archBv_add, ← archBv_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Instr_ADOX, run_bind, Outcome.bind, run_RFLAGS, hovSlice, hAdd, hres,
      RFLAGS_Type.set_OF, show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
      setSlice_bv1, run_RFLAGS_write, run_pure]
  · refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := fun b hb => ?_ }
    · rw [setFlag_getLsbD 11 0 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.cf b hb
    · rw [setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.zf b hb
    · rw [setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
      exact hfl.sf b hb
    · simp only [fl', archAdcFlags, archPackFlags] at hb
      cases hb
      rw [setFlag_getLsbD 11 11 _ _ (by decide)]; rfl
  · rw [setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]

/-- Full architectural step equivalence for 64-bit `ADCX dst, src`
(`Form.ADCX_GPR64q_GPR64q` ↔ `IxCC.X86.Spec.specExec`) on `RelSpec`! -/
theorem ixcc_matches_sdm_adcx_form64 (dst src : GPR) (len : Nat) (cf : Bool)
    (st : SpecState) (σ : St) (hinv : Inv σ) (hrel : RelSpec st σ)
    (hcf : st.flags.carry = some cf) (dc : Decode)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = gprBits dst)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = gprBits src)
    (hlock : dc.context.lock_prefix_present = false)
    (hW : dc.context.rex_w = Isa.bv 1 1)
    (hrep : dc.context.rep_prefix = 0)
    (hip : dc.ip = ⟨64, (st.rip + UInt64.ofNat len).toBitVec⟩) :
    ∃ st' σ',
      specExec { op := { mn := .adcx, w := .w64, form := .RM },
                 args := [.reg dst, .reg src], length := len } st = .ok st' ∧
      (Spec.step (FormName.run .ADCX_GPR64q_GPR64q dc)).run σ = .ok ((), σ') ∧
      Inv σ' ∧ RelSpec st' σ' := by
  have hcfBit : σ.rflags.getLsbD 0 = cf := hrel.flags.cf cf hcf
  let c : Word := if cf then 1 else 0
  let st' : SpecState :=
    { archWriteReg st .w64 dst (st.gprs dst + st.gprs src + c) with
      rip := st.rip + UInt64.ofNat len
      flags := { st.flags with carry := (archAdcFlags .w64 (st.gprs dst) (st.gprs src) cf).carry } }
  have hspec : specExec { op := { mn := .adcx, w := .w64, form := .RM },
                          args := [.reg dst, .reg src], length := len } st = .ok st' := by
    simp only [specExec, archExec, archReadWord, archWriteWord, hcf, bind, Except.bind, st', c]
  let σ0 : St := { σ with branchTaken := false, defaultErrorCode := 0 }
  have hinv0 : Inv σ0 := { hinv with }
  have hds : Data_Size_Of_Current_Mode.run σ0 = .ok (64, σ0) :=
    Data_Size_Of_Current_Mode_run σ0 hinv0
  have hadx : («cond_CPUID(ADX)» dc.context).run σ0 = .ok (false, σ0) := by
    simp only [«cond_CPUID(ADX)», CPUID_ADX, run_bind, run_get, run_pure, Outcome.bind, σ0,
      hinv.adx, Bool.not_true]
  have hvw0 : (cond_VEX_W_0 dc.context).run σ0 = .ok (false, σ0) := by
    unfold cond_VEX_W_0; rw [hW]; rfl
  have hrep0 : (cond_REP_Not0 dc.context).run σ0 = .ok (false, σ0) := by
    unfold cond_REP_Not0; rw [hrep]; rfl
  have hdstVal : (σ0.gpr (gprIndex dst)).setWidth 64 = archBv .w64 (st.gprs dst) := by
    change (σ.gpr (gprIndex dst)).setWidth 64 = (st.gprs dst).toBitVec
    rw [hrel.gpr dst, BitVec.setWidth_eq]
  have hsrcVal : (σ0.gpr (gprIndex src)).setWidth 64 = archBv .w64 (st.gprs src) := by
    change (σ.gpr (gprIndex src)).setWidth 64 = (st.gprs src).toBitVec
    rw [hrel.gpr src, BitVec.setWidth_eq]
  let σ1 : St := { σ0 with nextIp := (st.rip + UInt64.ofNat len).toBitVec }
  have hinv1 : Inv σ1 := { hinv0 with }
  obtain ⟨hExec, hFl', hAc'⟩ := ixcc_matches_sdm_adcx .w64 (st.gprs dst) (st.gprs src) st.flags σ1 hrel.flags
  rw [show σ1.rflags.getLsbD 0 = cf from hcfBit] at hExec hFl' hAc'
  let rf' := setFlag 0 (decide (2 ^ 64 ≤ (archBv .w64 (st.gprs dst)).toNat + (archBv .w64 (st.gprs src)).toNat + (if cf then 1 else 0))) σ1.rflags
  let σ2 : St := { σ1 with rflags := rf' }
  have hinv2 : Inv σ2 := hinv1.with_rflags hAc'
  let σ3 : St := { σ2 with gpr := update σ2.gpr (gprIndex dst) (mergeRegVal .w64 (σ2.gpr (gprIndex dst)) (archBv .w64 (st.gprs dst + st.gprs src + c))) }
  let σ' : St := { σ3 with rip := (st.rip + UInt64.ofNat len).toBitVec }
  refine ⟨st', σ', hspec, ?_, { hinv2 with }, ?_⟩
  · rw [FormName.run_ADCX_GPR64q_GPR64q]
    simp only [Spec.step, Form.ADCX_GPR64q_GPR64q, run_bind, run_Branch_Taken_write,
      run_modify, Outcome.bind, Outcome.bind_assoc, hdst, hsrc, hip]
    change (((Read_GPR (gprBits dst) ((64 : Nat) : Int)).run σ0).bind _) = _
    rw [Read_GPR_run σ0 hinv0 dst 64, hdstVal]
    simp only [Outcome.bind]
    change (((Read_GPR (gprBits src) ((64 : Nat) : Int)).run σ0).bind _) = _
    rw [Read_GPR_run σ0 hinv0 src 64, hsrcVal]
    simp only [Outcome.bind, Outcome.bind_assoc, hds, IsaEq.eq_decide, decide_true, Logic.not_bool, Bool.not_true,
      Bool.false_eq_true, ite_false, run_bind, run_pure, cond_LockPrefix, hlock, hvw0, hrep0, hadx,
      run_Next_IP_write]
    change (((Instr_ADCX (Width.w64.bits : Int) ⟨Width.w64.bits, archBv .w64 (st.gprs dst)⟩
              ⟨Width.w64.bits, archBv .w64 (st.gprs src)⟩).run σ1).bind _) = _
    rw [hExec]
    simp only [Outcome.bind]
    change (((Write_GPR (gprBits dst) ⟨Width.w64.bits, archBv .w64 (st.gprs dst + st.gprs src + c)⟩).run σ2).bind _) = _
    rw [Write_GPR_run σ2 hinv2 dst .w64 (archBv .w64 (st.gprs dst + st.gprs src + c))]
    simp only [Outcome.bind, run_Branch_Taken, σ2, σ1, σ0, Bool.false_eq_true, ite_false,
      run_bind, run_Next_IP, run_RIP_write]
    rfl
  · refine { gpr := fun r => ?_, xmm := hrel.xmm, flags := hFl', rip := rfl, mem := hrel.mem }
    simp only [σ', σ3, σ2, σ1, σ0, st', update, archWriteReg, mergeRegVal, archBv, Width.bits,
      gprIndex_inj, BitVec.setWidth_eq]
    by_cases h1 : r = dst
    · subst h1; simp [c]
    · simp [h1, hrel.gpr r]

/-- Full architectural step equivalence for 64-bit `ADOX dst, src`
(`Form.ADOX_GPR64q_GPR64q` ↔ `IxCC.X86.Spec.specExec`) on `RelSpec`! -/
theorem ixcc_matches_sdm_adox_form64 (dst src : GPR) (len : Nat) (ov : Bool)
    (st : SpecState) (σ : St) (hinv : Inv σ) (hrel : RelSpec st σ)
    (hov : st.flags.overflow = some ov) (dc : Decode)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = gprBits dst)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = gprBits src)
    (hlock : dc.context.lock_prefix_present = false)
    (hW : dc.context.rex_w = Isa.bv 1 1)
    (hip : dc.ip = ⟨64, (st.rip + UInt64.ofNat len).toBitVec⟩) :
    ∃ st' σ',
      specExec { op := { mn := .adox, w := .w64, form := .RM },
                 args := [.reg dst, .reg src], length := len } st = .ok st' ∧
      (Spec.step (FormName.run .ADOX_GPR64q_GPR64q dc)).run σ = .ok ((), σ') ∧
      Inv σ' ∧ RelSpec st' σ' := by
  have hovBit : σ.rflags.getLsbD 11 = ov := hrel.flags.of_ ov hov
  let c : Word := if ov then 1 else 0
  let st' : SpecState :=
    { archWriteReg st .w64 dst (st.gprs dst + st.gprs src + c) with
      rip := st.rip + UInt64.ofNat len
      flags := { st.flags with overflow := (archAdcFlags .w64 (st.gprs dst) (st.gprs src) ov).carry } }
  have hspec : specExec { op := { mn := .adox, w := .w64, form := .RM },
                          args := [.reg dst, .reg src], length := len } st = .ok st' := by
    simp only [specExec, archExec, archReadWord, archWriteWord, hov, bind, Except.bind, st', c]
  let σ0 : St := { σ with branchTaken := false, defaultErrorCode := 0 }
  have hinv0 : Inv σ0 := { hinv with }
  have hds : Data_Size_Of_Current_Mode.run σ0 = .ok (64, σ0) :=
    Data_Size_Of_Current_Mode_run σ0 hinv0
  have hadx : («cond_CPUID(ADX)» dc.context).run σ0 = .ok (false, σ0) := by
    simp only [«cond_CPUID(ADX)», CPUID_ADX, run_bind, run_get, run_pure, Outcome.bind, σ0,
      hinv.adx, Bool.not_true]
  have hvw0 : (cond_VEX_W_0 dc.context).run σ0 = .ok (false, σ0) := by
    unfold cond_VEX_W_0; rw [hW]; rfl
  have hdstVal : (σ0.gpr (gprIndex dst)).setWidth 64 = archBv .w64 (st.gprs dst) := by
    change (σ.gpr (gprIndex dst)).setWidth 64 = (st.gprs dst).toBitVec
    rw [hrel.gpr dst, BitVec.setWidth_eq]
  have hsrcVal : (σ0.gpr (gprIndex src)).setWidth 64 = archBv .w64 (st.gprs src) := by
    change (σ.gpr (gprIndex src)).setWidth 64 = (st.gprs src).toBitVec
    rw [hrel.gpr src, BitVec.setWidth_eq]
  let σ1 : St := { σ0 with nextIp := (st.rip + UInt64.ofNat len).toBitVec }
  have hinv1 : Inv σ1 := { hinv0 with }
  obtain ⟨hExec, hFl', hAc'⟩ := ixcc_matches_sdm_adox .w64 (st.gprs dst) (st.gprs src) st.flags σ1 hrel.flags
  rw [show σ1.rflags.getLsbD 11 = ov from hovBit] at hExec hFl' hAc'
  let rf' := setFlag 11 (decide (2 ^ 64 ≤ (archBv .w64 (st.gprs dst)).toNat + (archBv .w64 (st.gprs src)).toNat + (if ov then 1 else 0))) σ1.rflags
  let σ2 : St := { σ1 with rflags := rf' }
  have hinv2 : Inv σ2 := hinv1.with_rflags hAc'
  let σ3 : St := { σ2 with gpr := update σ2.gpr (gprIndex dst) (mergeRegVal .w64 (σ2.gpr (gprIndex dst)) (archBv .w64 (st.gprs dst + st.gprs src + c))) }
  let σ' : St := { σ3 with rip := (st.rip + UInt64.ofNat len).toBitVec }
  refine ⟨st', σ', hspec, ?_, { hinv2 with }, ?_⟩
  · rw [FormName.run_ADOX_GPR64q_GPR64q]
    simp only [Spec.step, Form.ADOX_GPR64q_GPR64q, run_bind, run_Branch_Taken_write,
      run_modify, Outcome.bind, Outcome.bind_assoc, hdst, hsrc, hip]
    change (((Read_GPR (gprBits dst) ((64 : Nat) : Int)).run σ0).bind _) = _
    rw [Read_GPR_run σ0 hinv0 dst 64, hdstVal]
    simp only [Outcome.bind]
    change (((Read_GPR (gprBits src) ((64 : Nat) : Int)).run σ0).bind _) = _
    rw [Read_GPR_run σ0 hinv0 src 64, hsrcVal]
    simp only [Outcome.bind, Outcome.bind_assoc, hds, IsaEq.eq_decide, decide_true, Logic.not_bool, Bool.not_true,
      Bool.false_eq_true, ite_false, run_bind, run_pure, cond_LockPrefix, hlock, hvw0, hadx,
      run_Next_IP_write]
    change (((Instr_ADOX (Width.w64.bits : Int) ⟨Width.w64.bits, archBv .w64 (st.gprs dst)⟩
              ⟨Width.w64.bits, archBv .w64 (st.gprs src)⟩).run σ1).bind _) = _
    rw [hExec]
    simp only [Outcome.bind]
    change (((Write_GPR (gprBits dst) ⟨Width.w64.bits, archBv .w64 (st.gprs dst + st.gprs src + c)⟩).run σ2).bind _) = _
    rw [Write_GPR_run σ2 hinv2 dst .w64 (archBv .w64 (st.gprs dst + st.gprs src + c))]
    simp only [Outcome.bind, run_Branch_Taken, σ2, σ1, σ0, Bool.false_eq_true, ite_false,
      run_bind, run_Next_IP, run_RIP_write]
    rfl
  · refine { gpr := fun r => ?_, xmm := hrel.xmm, flags := hFl', rip := rfl, mem := hrel.mem }
    simp only [σ', σ3, σ2, σ1, σ0, st', update, archWriteReg, mergeRegVal, archBv, Width.bits,
      gprIndex_inj, BitVec.setWidth_eq]
    by_cases h1 : r = dst
    · subst h1; simp [c]
    · simp [h1, hrel.gpr r]

/-! ## BMI2: `MULX`, `RORX`, `SHLX`, `SHRX`, `SARX` -/

/-- `IxCC` `archUmul` (`MULX` widening unsigned multiply) exactly matches Intel SDM XML
`Instr_MULX` at `w32` and `w64` (including `(hi, lo)` order, zero flags touched). -/
theorem ixcc_matches_sdm_mulx (w : Width) (hw : w = .w32 ∨ w = .w64) (factor : Word) (σ : St) :
    let rdxWord : Word := UInt64.ofBitVec (σ.gpr (gprIndex .rdx))
    let (lo, hi) := archUmul w factor rdxWord
    (Instr_MULX (w.bits : Int) ⟨w.bits, archBv w factor⟩).run σ =
      .ok ((⟨w.bits, archBv w hi⟩, ⟨w.bits, archBv w lo⟩), σ) := by
  have htr : ∀ x : Word, (archTrunc w x).toNat = (archBv w x).toNat := by
    intro x
    have h1 := archTrunc_toBitVec w x
    have h2 : (archTrunc w x).toNat = (archTrunc w x).toBitVec.toNat := rfl
    rw [h2, h1, BitVec.toNat_setWidth]
    have hlt : (archBv w x).toNat < 2 ^ 64 := by
      have := (archBv w x).isLt
      rcases hw with rfl | rfl <;> dsimp [Width.bits] at this ⊢ <;> omega
    exact Nat.mod_eq_of_lt hlt
  have hrdx : (σ.gpr 2).setWidth w.bits = archBv w (UInt64.ofBitVec (σ.gpr (gprIndex .rdx))) := by
    simp [archBv, gprIndex]
  have hmulLo : BitVec.ofInt w.bits (((archBv w factor).toNat : Int) * ((σ.gpr 2).setWidth w.bits).toNat) =
      archBv w (UInt64.ofNat (((archTrunc w factor).toNat * (archTrunc w (UInt64.ofBitVec (σ.gpr (gprIndex .rdx)))).toNat) % 2 ^ w.bits)) := by
    rw [htr, htr, ← hrdx, ← Int.natCast_mul, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hmod : (((archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat) % 2 ^ w.bits) < 2 ^ 64 := by
      have h1 := Nat.mod_lt ((archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat) (show 0 < 2 ^ w.bits by rcases hw with rfl | rfl <;> decide)
      rcases hw with rfl | rfl <;> dsimp [Width.bits] at h1 ⊢ <;> omega
    rw [archBv_eq w (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_ofNat]
    rw [BitVec.toNat_setWidth (x := BitVec.ofNat 64 _), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmod, Nat.mod_mod]
  have hmulHi : BitVec.ofInt w.bits ((((archBv w factor).toNat : Int) * ((σ.gpr 2).setWidth w.bits).toNat) >>> w.bits) =
      archBv w (UInt64.ofNat (((archTrunc w factor).toNat * (archTrunc w (UInt64.ofBitVec (σ.gpr (gprIndex .rdx)))).toNat) / 2 ^ w.bits)) := by
    rw [htr, htr, ← hrdx, ← Int.natCast_mul]
    have hsr : ((((archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat : Nat) : Int) >>> w.bits) =
        ((((archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat) / 2 ^ w.bits : Nat) : Int) := by
      change Int.shiftRight (Int.ofNat _) w.bits = _
      simp only [Int.shiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    rw [hsr, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hlt : ((archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat) / 2 ^ w.bits < 2 ^ 64 := by
      have ha := (archBv w factor).isLt
      have hb := ((σ.gpr 2).setWidth w.bits).isLt
      have hprod : (archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat < 2 ^ w.bits * 2 ^ w.bits :=
        Nat.mul_lt_mul'' ha hb
      have hdiv : ((archBv w factor).toNat * ((σ.gpr 2).setWidth w.bits).toNat) / 2 ^ w.bits < 2 ^ w.bits :=
        Nat.div_lt_of_lt_mul hprod
      rcases hw with rfl | rfl <;> dsimp [Width.bits] at hdiv ⊢ <;> omega
    rw [archBv_eq w (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_ofNat]
    rw [BitVec.toNat_setWidth (x := BitVec.ofNat 64 _), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt]
  simp only [Instr_MULX, RDX, gprRead, run_bind, run_get, run_pure, Outcome.bind,
    Sliceable.slice_mk, Isa.Unsigned_mk, Sliceable.slice_int,
    show Int.toNat 0 = 0 from rfl, Int.toNat_natCast, BitVec.ushiftRight_zero,
    Int.shiftRight_zero, archUmul]
  rw [hmulLo, hmulHi]

/-- Full architectural step equivalence for 64-bit `MULX dstLo, dstHi, src`
(`Form.MULX_GPR64q_GPR64q_GPR64q` ↔ `IxCC.X86.Spec.specExec`), explicitly proving BOTH
distinct destinations AND `dstLo = dstHi` aliasing (where `hi` overwrites `lo` last)! -/
theorem ixcc_matches_sdm_mulx_form64 (dstLo dstHi src : GPR) (len : Nat)
    (st : SpecState) (σ : St) (hinv : Inv σ) (hrel : RelSpec st σ) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = gprBits src)
    (hhi  : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = gprBits dstHi)
    (hlo  : dc.context.evex_v4 ++ dc.context.vvvv = gprBits dstLo)
    (hpp  : dc.context.vex_pp = Isa.bv 2 3) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 1)
    (hip  : dc.ip = ⟨64, (st.rip + UInt64.ofNat len).toBitVec⟩) :
    ∃ st' σ',
      specExec { op := { mn := .mulx, w := .w64, form := .VRM },
                 args := [.reg dstLo, .reg dstHi, .reg src], length := len } st = .ok st' ∧
      (Spec.step (FormName.run .MULX_GPR64q_GPR64q_GPR64q dc)).run σ = .ok ((), σ') ∧
      Inv σ' ∧ RelSpec st' σ' := by
  let st' : SpecState :=
    let (lo, hi) := archUmul .w64 (st.gprs src) (st.gprs .rdx)
    let st1 := archWriteReg st .w64 dstLo lo
    let st2 := archWriteReg st1 .w64 dstHi hi
    { st2 with rip := st.rip + UInt64.ofNat len }
  have hspec : specExec { op := { mn := .mulx, w := .w64, form := .VRM },
                          args := [.reg dstLo, .reg dstHi, .reg src], length := len } st = .ok st' := rfl
  let σ0 : St := { σ with branchTaken := false, defaultErrorCode := 0 }
  have hinv0 : Inv σ0 := { hinv with }
  have hpe : CR0_Type.PE ⟨64, σ0.cr0⟩ = Isa.bv 1 1 := by
    simp only [CR0_Type.PE, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]
    rw [show σ0.cr0 = σ.cr0 from rfl, hinv.paging.2.1]; rfl
  have hlma : IA32_EFER_Type.LMA ⟨64, σ0.efer⟩ = Isa.bv 1 1 := by
    simp only [IA32_EFER_Type.LMA, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, slice_bit]
    rw [show σ0.efer = σ.efer from rfl, hinv.longMode.2]; rfl
  have hmrv : (cond_ModeRealOrVirtual dc.context).run σ0 = .ok (false, σ0) := by
    simp only [cond_ModeRealOrVirtual, run_bind, run_CR0, Outcome.bind, hpe,
      show Isa.Is_Zero (Isa.bv 1 1) = false from rfl, Bool.false_eq_true, ite_false,
      run_EFER, hlma, show Isa.Is_All_Ones (Isa.bv 1 1) = true from rfl, ite_true, run_pure]
  have hbmi : («cond_CPUID(BMI2)» dc.context).run σ0 = .ok (false, σ0) := by
    simp only [«cond_CPUID(BMI2)», CPUID_BMI2, run_bind, run_get, run_pure, Outcome.bind, σ0,
      hinv.bmi2, Bool.not_true]
  have hvw0 : (cond_VEX_W_0 dc.context).run σ0 = .ok (false, σ0) := by
    unfold cond_VEX_W_0; rw [hW]; rfl
  have hvl1 : (cond_VEX_L_1 dc.context).run σ0 = .ok (false, σ0) := by
    unfold cond_VEX_L_1; rw [hLL]; rfl
  have hchk : Logic.not (Logic.and (IsaEq.eq dc.context.vex_pp (Isa.bv 2 0x3))
      (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0))) = false := by
    rw [hpp, hLL]; decide
  have hsrcVal : (σ0.gpr (gprIndex src)).setWidth 64 = archBv .w64 (st.gprs src) := by
    change (σ.gpr (gprIndex src)).setWidth 64 = (st.gprs src).toBitVec
    rw [hrel.gpr src, BitVec.setWidth_eq]
  have hrdxEq : UInt64.ofBitVec (σ0.gpr (gprIndex .rdx)) = st.gprs .rdx := by
    change UInt64.ofBitVec (σ.gpr (gprIndex .rdx)) = st.gprs .rdx
    rw [hrel.gpr .rdx]
  let σ1 : St := { σ0 with nextIp := (st.rip + UInt64.ofNat len).toBitVec }
  have hinv1 : Inv σ1 := { hinv0 with }
  have hmul := ixcc_matches_sdm_mulx .w64 (.inr rfl) (st.gprs src) σ1
  rw [show σ1.gpr (gprIndex .rdx) = σ0.gpr (gprIndex .rdx) from rfl, hrdxEq] at hmul
  let lo := (archUmul .w64 (st.gprs src) (st.gprs .rdx)).1
  let hi := (archUmul .w64 (st.gprs src) (st.gprs .rdx)).2
  let σ2 : St := { σ1 with gpr := update σ1.gpr (gprIndex dstLo) (mergeRegVal .w64 (σ1.gpr (gprIndex dstLo)) (archBv .w64 lo)) }
  have hinv2 : Inv σ2 := { hinv1 with }
  let σ3 : St := { σ2 with gpr := update σ2.gpr (gprIndex dstHi) (mergeRegVal .w64 (σ2.gpr (gprIndex dstHi)) (archBv .w64 hi)) }
  let σ' : St := { σ3 with rip := (st.rip + UInt64.ofNat len).toBitVec }
  refine ⟨st', σ', hspec, ?_, { hinv2 with }, ?_⟩
  · rw [FormName.run_MULX_GPR64q_GPR64q_GPR64q]
    simp only [Spec.step, Form.MULX_GPR64q_GPR64q_GPR64q, run_bind, run_Branch_Taken_write,
      run_modify, Outcome.bind, Outcome.bind_assoc, hsrc, hhi, hlo, hip, hchk]
    change ((((Read_GPR (gprBits src) ((64 : Nat) : Int)).run σ0).bind _)) = _
    rw [Read_GPR_run σ0 hinv0 src 64, hsrcVal]
    simp only [Outcome.bind, Bool.false_eq_true, ite_false, run_pure, run_bind,
      cond_LockPrefix, hlock, hmrv, hvw0, hbmi, hvl1, run_Next_IP_write, Outcome.bind_assoc]
    change (((Instr_MULX (Width.w64.bits : Int) ⟨Width.w64.bits, archBv .w64 (st.gprs src)⟩).run σ1).bind _) = _
    rw [hmul]
    simp only [Outcome.bind]
    change (((Write_GPR (gprBits dstLo) ⟨Width.w64.bits, archBv .w64 lo⟩).run σ1).bind _) = _
    rw [Write_GPR_run σ1 hinv1 dstLo .w64 (archBv .w64 lo)]
    simp only [Outcome.bind]
    change (((Write_GPR (gprBits dstHi) ⟨Width.w64.bits, archBv .w64 hi⟩).run σ2).bind _) = _
    rw [Write_GPR_run σ2 hinv2 dstHi .w64 (archBv .w64 hi)]
    simp only [Outcome.bind, run_Branch_Taken, σ2, σ1, σ0, Bool.false_eq_true, ite_false,
      run_bind, run_Next_IP, run_RIP_write]
    rfl
  · refine { gpr := fun r => ?_, xmm := hrel.xmm, flags := hrel.flags, rip := rfl, mem := hrel.mem }
    simp only [σ', σ3, σ2, σ1, σ0, st', update, archWriteReg, mergeRegVal, archBv, Width.bits,
      gprIndex_inj, BitVec.setWidth_eq]
    by_cases h1 : r = dstHi
    · subst h1; simp [hi]
    · by_cases h2 : r = dstLo
      · subst h2; simp [h1, lo]
      · simp [h1, h2, hrel.gpr r]

theorem shiftCount_eq (w : Width) (hw : w = .w32 ∨ w = .w64) (cnt : Word) :
    (archShiftCount w cnt : Int) =
      if IsaEq.eq (w.bits : Int) 64 then
        Isa.Unsigned (Sliceable.slice (⟨w.bits, archBv w cnt⟩ : Bits) 0 6)
      else
        Isa.Unsigned (Sliceable.slice (⟨w.bits, archBv w cnt⟩ : Bits) 0 5) := by
  rcases hw with rfl | rfl
  · simp only [archShiftCount, archBv, Width.bits, IsaEq.eq_decide,
      Bool.false_eq_true, ite_false, Sliceable.slice_mk, Isa.Unsigned_mk,
      show Int.toNat 0 = 0 from rfl, BitVec.ushiftRight_zero, show (Width.w32 == .w64) = false from rfl]
    congr 1
    change (cnt &&& 31).toBitVec.toNat = ((cnt.toBitVec.setWidth 32).setWidth 5).toNat
    have h5 : (cnt &&& 31).toBitVec = ((cnt.toBitVec.setWidth 32).setWidth 5).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 5
      · have h31 : (31#64).getLsbD i = true := by revert i; decide
        simp [hlt, h31, show i < 32 by omega]
      · have h31 : (31#64).getLsbD i = false := by
          have : i < 64 ∧ ¬ i < 5 := ⟨hi, hlt⟩; revert i; decide
        simp [hlt, h31]
    rw [h5, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ((cnt.toBitVec.setWidth 32).setWidth 5).isLt; omega)]
  · simp only [archShiftCount, archBv, Width.bits, IsaEq.eq_decide,
      ite_true, Sliceable.slice_mk, Isa.Unsigned_mk, show Int.toNat 0 = 0 from rfl,
      BitVec.ushiftRight_zero, show (Width.w64 == .w64) = true from rfl]
    congr 1
    change (cnt &&& 63).toBitVec.toNat = (cnt.toBitVec.setWidth 6).toNat
    have h6 : (cnt &&& 63).toBitVec = (cnt.toBitVec.setWidth 6).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 6
      · have h63 : (63#64).getLsbD i = true := by revert i; decide
        simp [hlt, h63]
      · have h63 : (63#64).getLsbD i = false := by
          have : i < 64 ∧ ¬ i < 6 := ⟨hi, hlt⟩; revert i; decide
        simp [hlt, h63]
    rw [h6, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (cnt.toBitVec.setWidth 6).isLt; omega)]

/-- `IxCC` `RORX` (`archRotateVal .ror`) exactly matches Intel SDM XML `Instr_RORX` at `w32`/`w64`. -/
theorem ixcc_matches_sdm_rorx (w : Width) (hw : w = .w32 ∨ w = .w64) (v imm : Word) :
    Instr_RORX (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨8, archBv .w8 imm⟩ =
      ⟨w.bits, archRotateVal .ror w v (archShiftCount w imm)⟩ := by
  have hcnt : (archShiftCount w imm : Int) =
      if IsaEq.eq (w.bits : Int) 64 then
        Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 imm⟩ : Bits) 0 6)
      else
        Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 imm⟩ : Bits) 0 5) := by
    rw [shiftCount_eq w hw imm]
    rcases hw with rfl | rfl
    · change Int.ofNat (((archBv .w32 imm >>> 0).setWidth 5).toNat) =
             Int.ofNat (((archBv .w8 imm >>> 0).setWidth 5).toNat)
      rw [BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]
      apply congrArg Int.ofNat; apply congrArg BitVec.toNat
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [archBv, Width.bits]
    · change Int.ofNat (((archBv .w64 imm >>> 0).setWidth 6).toNat) =
             Int.ofNat (((archBv .w8 imm >>> 0).setWidth 6).toNat)
      rw [BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]
      apply congrArg Int.ofNat; apply congrArg BitVec.toNat
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [archBv, Width.bits, show i < 64 by omega]
  simp only [Instr_RORX, Id.run, pure, ← hcnt, Isa.Rotate_Right, checked_eq, Int.toNat_natCast,
    archRotateVal, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hpos : 0 < w.bits := by rcases hw with rfl | rfl <;> decide
  let r := archShiftCount w imm % w.bits
  have hrlt : r < w.bits := Nat.mod_lt _ hpos
  change (BitVec.rotateRight (archBv w v) (archShiftCount w imm)).getLsbD i =
    (if (r == 0) = true then archBv w v
     else archBv w v >>> r ||| archBv w v <<< (w.bits - r)).getLsbD i
  by_cases hr0 : r = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hr0), BitVec.getLsbD_rotateRight]
    rw [show archShiftCount w imm % w.bits = 0 from hr0]
    simp [hi]
  · rw [ite_eq_right (by simp [hr0]), BitVec.getLsbD_rotateRight, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
    rw [show archShiftCount w imm % w.bits = r from rfl]
    by_cases hlt : i + r < w.bits
    · simp [show i < w.bits - r by omega, Nat.add_comm]
    · have hge1 : (archBv w v).getLsbD (r + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [show ¬ (i < w.bits - r) by omega, hge1]

/-- `IxCC` `SHLX` (`archShiftVal .shl`) exactly matches Intel SDM XML `Instr_SHLX` at `w32`/`w64`. -/
theorem ixcc_matches_sdm_shlx (w : Width) (hw : w = .w32 ∨ w = .w64) (v cnt : Word) :
    Instr_SHLX (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨w.bits, archBv w cnt⟩ =
      ⟨w.bits, archShiftVal .shl w v (archShiftCount w cnt)⟩ := by
  simp only [Instr_SHLX, Id.run, pure, ← shiftCount_eq w hw cnt, Isa.Shift_Left_Logical,
    checked_eq, Int.toNat_natCast, archShiftVal]

/-- `IxCC` `SHRX` (`archShiftVal .shr`) exactly matches Intel SDM XML `Instr_SHRX` at `w32`/`w64`. -/
theorem ixcc_matches_sdm_shrx (w : Width) (hw : w = .w32 ∨ w = .w64) (v cnt : Word) :
    Instr_SHRX (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨w.bits, archBv w cnt⟩ =
      ⟨w.bits, archShiftVal .shr w v (archShiftCount w cnt)⟩ := by
  simp only [Instr_SHRX, Id.run, pure, ← shiftCount_eq w hw cnt, Isa.Shift_Right_Logical,
    checked_eq, Int.toNat_natCast, archShiftVal]

/-- `IxCC` `SARX` (`archShiftVal .sar`) exactly matches Intel SDM XML `Instr_SARX` at `w32`/`w64`. -/
theorem ixcc_matches_sdm_sarx (w : Width) (hw : w = .w32 ∨ w = .w64) (v cnt : Word) :
    Instr_SARX (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨w.bits, archBv w cnt⟩ =
      ⟨w.bits, archShiftVal .sar w v (archShiftCount w cnt)⟩ := by
  simp only [Instr_SARX, Id.run, pure, ← shiftCount_eq w hw cnt, Isa.Shift_Right_Arithmetic,
    checked_eq, Int.toNat_natCast, archShiftVal]

/-! ## ABM / BMI1 / SSE4.2: `LZCNT`, `TZCNT`, `POPCNT`, `BSR` -/

private theorem u64_bit_k_eq (v : Word) (k : Nat) (hk : k < 64) :
    ((v >>> UInt64.ofNat k) &&& 1).toBitVec = (BitVec.ofBool (v.toBitVec.getLsbD k)).setWidth 64 := by
  have hkNat : (UInt64.ofNat k).toNat = k := by
    simp [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  rw [UInt64.toBitVec_and, u64_shiftRight_toBitVec v (UInt64.ofNat k) (by omega), hkNat]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and, show (1 : UInt64).toBitVec = 1#64 from rfl]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have h1f : (1#64).getLsbD i = false := by
      have : i < 64 ∧ i ≠ 0 := ⟨hi, hi0⟩; revert i; decide
    have hof : (BitVec.ofBool (v.toBitVec.getLsbD k)).getLsbD i = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    rw [h1f, hof, Bool.and_false]

private theorem u64_bit_k_bne (v : Word) (k : Nat) (hk : k < 64) :
    (((v >>> UInt64.ofNat k) &&& 1) != 0) = v.toBitVec.getLsbD k := by
  have h1 := u64_bit_k_eq v k hk
  cases hb : v.toBitVec.getLsbD k
  · rw [hb] at h1
    have h2 : (v >>> UInt64.ofNat k) &&& 1 = UInt64.ofBitVec ((BitVec.ofBool false).setWidth 64) :=
      UInt64.eq_of_toBitVec_eq h1
    rw [h2]; decide
  · rw [hb] at h1
    have h2 : (v >>> UInt64.ofNat k) &&& 1 = UInt64.ofBitVec ((BitVec.ofBool true).setWidth 64) :=
      UInt64.eq_of_toBitVec_eq h1
    rw [h2]; decide

private theorem u64_shiftRight_succ (v : Word) (k : Nat) (hk : k + 1 < 64) :
    (v >>> UInt64.ofNat k) >>> 1 = v >>> UInt64.ofNat (k + 1) := by
  have hk0 : (UInt64.ofNat k).toNat = k := by
    simp [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  have hk1 : (UInt64.ofNat (k + 1)).toNat = k + 1 := by
    simp [Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)]
  apply UInt64.eq_of_toBitVec_eq
  rw [u64_shiftRight_toBitVec _ 1 (by decide), u64_shiftRight_toBitVec v (UInt64.ofNat k) (by omega),
      u64_shiftRight_toBitVec v (UInt64.ofNat (k + 1)) (by omega), hk0, hk1]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, show (1 : UInt64).toNat = 1 from rfl]
  rw [show k + (1 + i) = k + 1 + i by omega]

private theorem lzcnt_go_eq (v : Word) : ∀ (n acc : Nat), n ≤ 64 →
    archLzcnt.go v n acc =
      acc + ((List.range n).reverse.takeWhile (fun i => !v.toBitVec.getLsbD i)).length
  | 0, acc, _ => by simp [archLzcnt.go]
  | k + 1, acc, hk => by
    have hbit := u64_bit_k_bne v k (by omega)
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.takeWhile_cons]
    simp only [archLzcnt.go, hbit]
    cases hv : v.toBitVec.getLsbD k
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.length_cons]
      rw [lzcnt_go_eq v k (acc + 1) (by omega)]; omega
    · simp

private theorem tzcnt_go_eq (v : Word) : ∀ (n k acc : Nat), n + k ≤ 64 →
    archTzcnt.go n (v >>> UInt64.ofNat k) acc =
      acc + (((List.range n).map (· + k)).takeWhile (fun i => !v.toBitVec.getLsbD i)).length
  | 0, k, acc, _ => by simp [archTzcnt.go]
  | n + 1, k, acc, hnk => by
    have hbit := u64_bit_k_bne v k (by omega)
    have hrange : (List.range (n + 1)).map (· + k) = k :: (List.range n).map (· + (k + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add, Function.comp_def]
      congr 1; apply List.map_congr_left; intro j _; omega
    rw [hrange, List.takeWhile_cons]
    simp only [archTzcnt.go, hbit]
    cases hv : v.toBitVec.getLsbD k
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.length_cons]
      cases n with
      | zero => simp [archTzcnt.go]
      | succ m =>
        rw [u64_shiftRight_succ v k (by omega), tzcnt_go_eq v (m + 1) (k + 1) (acc + 1) (by omega)]
        omega
    · simp

private theorem popcnt_go_eq (v : Word) : ∀ (n k acc : Nat), n + k ≤ 64 →
    archPopcnt.go n (v >>> UInt64.ofNat k) acc =
      acc + ((List.range n).map (· + k)).countP (v.toBitVec.getLsbD ·)
  | 0, k, acc, _ => by simp [archPopcnt.go]
  | n + 1, k, acc, hnk => by
    have hbitNat : ((v >>> UInt64.ofNat k) &&& 1).toNat = (v.toBitVec.getLsbD k).toNat := by
      change ((v >>> UInt64.ofNat k) &&& 1).toBitVec.toNat = _
      rw [u64_bit_k_eq v k (by omega)]
      cases v.toBitVec.getLsbD k <;> rfl
    have hrange : (List.range (n + 1)).map (· + k) = k :: (List.range n).map (· + (k + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add, Function.comp_def]
      congr 1; apply List.map_congr_left; intro j _; omega
    rw [hrange, List.countP_cons]
    simp only [archPopcnt.go, hbitNat]
    cases n with
    | zero =>
      simp only [archPopcnt.go, List.range_zero, List.map_nil, List.countP_nil]
      cases v.toBitVec.getLsbD k <;> simp <;> omega
    | succ m =>
      rw [u64_shiftRight_succ v k (by omega),
          popcnt_go_eq v (m + 1) (k + 1) (acc + (v.toBitVec.getLsbD k).toNat) (by omega)]
      cases v.toBitVec.getLsbD k <;> simp <;> omega

/-- `IxCC` `LZCNT` (`archLzcnt` + `CF`/`ZF`) matches Intel SDM XML `Instr_LZCNT` at all widths `w16`/`w32`/`w64`. -/
theorem ixcc_matches_sdm_lzcnt (w : Width) (src : Word) (σ : St) :
    let v := archTrunc w src
    let cnt := archLzcnt w v
    let fl : ByteEval.Flags := { carry := some (v == 0), zero := some (cnt == 0), sign := none, overflow := none }
    ((Instr_LZCNT (w.bits : Int) ⟨w.bits, archBv w src⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w cnt⟩ ∧
        FlagsRefine fl σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  intro v cnt fl
  have hvTrunc : archTrunc w v = v := archTrunc_idem w src
  have hbits : ∀ i ∈ (List.range w.bits).reverse,
      (!v.toBitVec.getLsbD i) = (!(archBv w src).getLsbD i) := by
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    simp [v, archTrunc_toBitVec, archBv, hi,
      show i < 64 by cases w <;> dsimp [Width.bits] at hi ⊢ <;> omega]
  have htake : ((List.range w.bits).reverse.takeWhile (fun i => !v.toBitVec.getLsbD i)) =
      ((List.range w.bits).reverse.takeWhile (fun i => !(archBv w src).getLsbD i)) := by
    have hgen : ∀ (l : List Nat), (∀ i ∈ l, (!v.toBitVec.getLsbD i) = (!(archBv w src).getLsbD i)) →
        l.takeWhile (fun i => !v.toBitVec.getLsbD i) = l.takeWhile (fun i => !(archBv w src).getLsbD i) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.takeWhile_cons, hl x List.mem_cons_self]
        split
        · congr 1; exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        · rfl
    exact hgen _ hbits
  have hle : ((List.range w.bits).reverse.takeWhile (fun i => !(archBv w src).getLsbD i)).length ≤ w.bits := by
    have h1 := length_takeWhile_le (fun i => !(archBv w src).getLsbD i) (List.range w.bits).reverse
    simpa using h1
  have hlt : ((List.range w.bits).reverse.takeWhile (fun i => !(archBv w src).getLsbD i)).length < 2 ^ w.bits := by
    cases w <;> dsimp [Width.bits] at hle ⊢ <;> omega
  have hlt64 : ((List.range w.bits).reverse.takeWhile (fun i => !(archBv w src).getLsbD i)).length < 2 ^ 64 := by
    cases w <;> dsimp [Width.bits] at hle ⊢ <;> omega
  have hcntVal : cnt = UInt64.ofNat ((List.range w.bits).reverse.takeWhile (fun i => !(archBv w src).getLsbD i)).length := by
    simp only [cnt, archLzcnt, hvTrunc, lzcnt_go_eq v w.bits 0 (by cases w <;> decide), Nat.zero_add, htake]
  have hcntEq : archBv w cnt = BitVec.ofInt w.bits (Isa.Count_Leading_Zero_Bits ⟨w.bits, archBv w src⟩) := by
    rw [hcntVal, Isa.Count_Leading_Zero_Bits, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt]
  have hzeroSrc : (v == 0) = (archBv w src == 0) := by
    apply bool_eq_of_iff
    simp only [beq_iff_eq]
    constructor
    · intro h
      have hbv := congrArg UInt64.toBitVec h
      rw [archTrunc_toBitVec] at hbv
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbi := congrArg (fun x : BitVec 64 => x.getLsbD i) hbv
      simp [archBv, hi,
        show i < 64 by cases w <;> dsimp [Width.bits] at hi ⊢ <;> omega] at hbi ⊢
      exact hbi
    · intro h
      apply UInt64.eq_of_toBitVec_eq
      rw [archTrunc_toBitVec, show src.toBitVec.setWidth w.bits = archBv w src from rfl, h]
      simp
  have hzeroCnt : (cnt == 0) = (archBv w cnt == 0) := by
    apply bool_eq_of_iff
    simp only [beq_iff_eq]
    rw [hcntVal]
    constructor
    · intro h; rw [h]; simp [archBv]
    · intro h
      have hnat := congrArg BitVec.toNat h
      rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt, show (0 : BitVec w.bits).toNat = 0 from rfl] at hnat
      rw [hnat]; rfl
  simp only [Instr_LZCNT, Sliceable.slice_int, Int.toNat_natCast,
    Int.shiftRight_zero, ← hcntEq, run_bind, Outcome.bind, run_RFLAGS, run_liftM_unspec_1,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
    RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  intro of_ sf af pf
  refine ⟨trivial, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
  refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := nofun, of_ := nofun }
  · simp only [fl] at hb; cases hb; rw [hzeroSrc]
    exact setStatus_getLsbD_0 σ.rflags _ _ _ _ _ _
  · simp only [fl] at hb; cases hb; rw [hzeroCnt]
    exact setStatus_getLsbD_6 σ.rflags _ _ _ _ _ _

/-- `IxCC` `TZCNT` (`archTzcnt` + `CF`/`ZF`) matches Intel SDM XML `Instr_TZCNT` at all widths. -/
theorem ixcc_matches_sdm_tzcnt (w : Width) (src : Word) (σ : St) :
    let v := archTrunc w src
    let cnt := archTzcnt w v
    let fl : ByteEval.Flags := { carry := some (v == 0), zero := some (cnt == 0), sign := none, overflow := none }
    ((Instr_TZCNT (w.bits : Int) ⟨w.bits, archBv w src⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w cnt⟩ ∧
        FlagsRefine fl σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  intro v cnt fl
  have hvTrunc : archTrunc w v = v := archTrunc_idem w src
  have hmap0 : (List.range w.bits).map (· + 0) = List.range w.bits := by simp
  have hsh0 : v >>> UInt64.ofNat 0 = v := by
    apply UInt64.eq_of_toBitVec_eq; simp
  have hbits : ∀ i ∈ List.range w.bits,
      (!v.toBitVec.getLsbD i) = (!(archBv w src).getLsbD i) := by
    intro i hi
    simp only [List.mem_range] at hi
    simp [v, archTrunc_toBitVec, archBv, hi,
      show i < 64 by cases w <;> dsimp [Width.bits] at hi ⊢ <;> omega]
  have htake : ((List.range w.bits).takeWhile (fun i => !v.toBitVec.getLsbD i)) =
      ((List.range w.bits).takeWhile (fun i => !(archBv w src).getLsbD i)) := by
    have hgen : ∀ (l : List Nat), (∀ i ∈ l, (!v.toBitVec.getLsbD i) = (!(archBv w src).getLsbD i)) →
        l.takeWhile (fun i => !v.toBitVec.getLsbD i) = l.takeWhile (fun i => !(archBv w src).getLsbD i) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.takeWhile_cons, hl x List.mem_cons_self]
        split
        · congr 1; exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        · rfl
    exact hgen _ hbits
  have hcntVal : cnt = UInt64.ofNat ((List.range w.bits).takeWhile (fun i => !(archBv w src).getLsbD i)).length := by
    simp only [cnt, archTzcnt, hvTrunc]
    have htz := tzcnt_go_eq v w.bits 0 0 (by cases w <;> decide)
    rw [hsh0, hmap0, Nat.zero_add, htake] at htz
    rw [htz]
  have hle : ((List.range w.bits).takeWhile (fun i => !(archBv w src).getLsbD i)).length ≤ w.bits := by
    have h1 := length_takeWhile_le (fun i => !(archBv w src).getLsbD i) (List.range w.bits)
    simpa using h1
  have hlt : ((List.range w.bits).takeWhile (fun i => !(archBv w src).getLsbD i)).length < 2 ^ w.bits := by
    cases w <;> dsimp [Width.bits] at hle ⊢ <;> omega
  have hlt64 : ((List.range w.bits).takeWhile (fun i => !(archBv w src).getLsbD i)).length < 2 ^ 64 := by
    cases w <;> dsimp [Width.bits] at hle ⊢ <;> omega
  have hcntEq : archBv w cnt = BitVec.ofInt w.bits (Isa.Count_Trailing_Zero_Bits ⟨w.bits, archBv w src⟩) := by
    rw [hcntVal, Isa.Count_Trailing_Zero_Bits, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt]
  have hzeroSrc : (v == 0) = (archBv w src == 0) := by
    apply bool_eq_of_iff
    simp only [beq_iff_eq]
    constructor
    · intro h
      have hbv := congrArg UInt64.toBitVec h
      rw [archTrunc_toBitVec] at hbv
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbi := congrArg (fun x : BitVec 64 => x.getLsbD i) hbv
      simp [archBv, hi,
        show i < 64 by cases w <;> dsimp [Width.bits] at hi ⊢ <;> omega] at hbi ⊢
      exact hbi
    · intro h
      apply UInt64.eq_of_toBitVec_eq
      rw [archTrunc_toBitVec, show src.toBitVec.setWidth w.bits = archBv w src from rfl, h]
      simp
  have hzeroCnt : (cnt == 0) = (archBv w cnt == 0) := by
    apply bool_eq_of_iff
    simp only [beq_iff_eq]
    rw [hcntVal]
    constructor
    · intro h; rw [h]; simp [archBv]
    · intro h
      have hnat := congrArg BitVec.toNat h
      rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt, show (0 : BitVec w.bits).toNat = 0 from rfl] at hnat
      rw [hnat]; rfl
  simp only [Instr_TZCNT, Sliceable.slice_int, Int.toNat_natCast,
    Int.shiftRight_zero, ← hcntEq, run_bind, Outcome.bind, run_RFLAGS, run_liftM_unspec_1,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
    RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  intro of_ sf af pf
  refine ⟨trivial, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
  refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := nofun, of_ := nofun }
  · simp only [fl] at hb; cases hb; rw [hzeroSrc]
    exact setStatus_getLsbD_0 σ.rflags _ _ _ _ _ _
  · simp only [fl] at hb; cases hb; rw [hzeroCnt]
    exact setStatus_getLsbD_6 σ.rflags _ _ _ _ _ _

/-- `IxCC` `POPCNT` (`archPopcnt` + flags) exactly matches Intel SDM XML `Instr_POPCNT` at all widths. -/
theorem ixcc_matches_sdm_popcnt (w : Width) (src : Word) (σ : St) :
    let v := archTrunc w src
    let res := archPopcnt v
    let fl : ByteEval.Flags := { carry := some false, zero := some (v == 0), sign := some false, overflow := some false }
    ((Instr_POPCNT (w.bits : Int) ⟨w.bits, archBv w src⟩).run σ).All
      (fun (r, σ') =>
        r = ⟨w.bits, archBv w res⟩ ∧
        FlagsRefine fl σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  intro v res fl
  have hsh0 : v >>> UInt64.ofNat 0 = v := by
    apply UInt64.eq_of_toBitVec_eq; simp
  have hcount : (List.range 64).countP (v.toBitVec.getLsbD ·) =
      (List.range w.bits).countP ((archBv w src).getLsbD ·) := by
    have hsplit : List.range 64 = List.range w.bits ++ (List.range (64 - w.bits)).map (· + w.bits) := by
      cases w <;> decide
    rw [hsplit, List.countP_append]
    have hhi : ((List.range (64 - w.bits)).map (· + w.bits)).countP (v.toBitVec.getLsbD ·) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j, _, rfl⟩ := hx
      simp [v, archTrunc_toBitVec, BitVec.getLsbD_setWidth]
    have hlo : (List.range w.bits).countP (v.toBitVec.getLsbD ·) =
        (List.range w.bits).countP ((archBv w src).getLsbD ·) := by
      have hgen : ∀ (l : List Nat), (∀ i ∈ l, v.toBitVec.getLsbD i = (archBv w src).getLsbD i) →
          l.countP (v.toBitVec.getLsbD ·) = l.countP ((archBv w src).getLsbD ·) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.countP_cons, hl x List.mem_cons_self]
          rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
      apply hgen
      intro i hi
      simp only [List.mem_range] at hi
      simp [v, archTrunc_toBitVec, archBv, hi,
        show i < 64 by cases w <;> dsimp [Width.bits] at hi ⊢ <;> omega]
    rw [hhi, hlo, Nat.add_zero]
  have hresVal : res = UInt64.ofNat ((List.range w.bits).countP ((archBv w src).getLsbD ·)) := by
    simp only [res, archPopcnt]
    have hp := popcnt_go_eq v 64 0 0 (by decide)
    simp only [hsh0, Nat.add_zero, Nat.zero_add, List.map_id'] at hp
    rw [hp, hcount]
  have hle : (List.range w.bits).countP ((archBv w src).getLsbD ·) ≤ w.bits := by
    have := List.countP_le_length (p := ((archBv w src).getLsbD ·)) (l := List.range w.bits)
    simpa using this
  have hlt : (List.range w.bits).countP ((archBv w src).getLsbD ·) < 2 ^ w.bits := by
    cases w <;> dsimp [Width.bits] at hle ⊢ <;> omega
  have hlt64 : (List.range w.bits).countP ((archBv w src).getLsbD ·) < 2 ^ 64 := by
    cases w <;> dsimp [Width.bits] at hle ⊢ <;> omega
  have hresEq : archBv w res = BitVec.ofInt w.bits (Isa.Count_Set_Bits ⟨w.bits, archBv w src⟩) := by
    rw [hresVal, Isa.Count_Set_Bits, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt]
  have hzeroEq : (v == 0) = (archBv w res == 0) := by
    apply bool_eq_of_iff
    simp only [beq_iff_eq]
    rw [hresVal]
    constructor
    · intro h
      have hcp : (List.range w.bits).countP ((archBv w src).getLsbD ·) = 0 := by
        rw [← hcount, h]
        rw [List.countP_eq_zero]; intro i _; simp
      rw [hcp]; simp [archBv]
    · intro h
      have hnat := congrArg BitVec.toNat h
      rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt, show (0 : BitVec w.bits).toNat = 0 from rfl] at hnat
      rw [← hcount, List.countP_eq_zero] at hnat
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hnat i (List.mem_range.mpr hi)
      simp_all
  have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
  simp only [Instr_POPCNT, Sliceable.slice_int, Int.toNat_natCast,
    Int.shiftRight_zero, ← hresEq, run_bind, Outcome.bind, run_RFLAGS, h0,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
    RFLAGS_Type.set_PF, RFLAGS_Type.set_CF, Isa.Is_Zero_mk, Isa.Bit_eq,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bv1, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  refine ⟨trivial, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
  simp only [fl, hzeroEq]
  exact flagsRefine_setStatus σ.rflags false false false (archBv w res == 0) false false

private theorem log2_bounds (n : Nat) (hn : 0 < n) :
    2 ^ n.log2 ≤ n ∧ n < 2 ^ (n.log2 + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.log2_def]
    by_cases h2 : 2 ≤ n
    · simp only [h2, ite_true]
      have hhalf := ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    · simp only [h2, ite_false]; omega

private theorem clz_eq_sub_log2 : ∀ (n : Nat) (x : BitVec n), x ≠ 0 →
    ((List.range n).reverse.takeWhile (fun i => !x.getLsbD i)).length = n - 1 - x.toNat.log2 ∧
    x.toNat.log2 < n := by
  intro n x hx
  have hxpos : 0 < x.toNat :=
    Nat.pos_of_ne_zero (fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h)))
  have ⟨hpow, hltSucc⟩ := log2_bounds x.toNat hxpos
  have hlogLt : x.toNat.log2 < n := by
    have hlt := x.isLt
    exact Nat.lt_of_not_ge fun hge => by
      have h2 : 2 ^ n ≤ 2 ^ x.toNat.log2 := Nat.pow_le_pow_right (by decide) hge
      omega
  have hbitTop : x.getLsbD x.toNat.log2 = true := by
    rw [BitVec.getLsbD_eq_getElem hlogLt, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : x.toNat / 2 ^ x.toNat.log2 = 1 := by
      have hge1 : 1 ≤ x.toNat / 2 ^ x.toNat.log2 := Nat.div_pos hpow (Nat.pow_pos (by decide))
      have hlt2 : x.toNat / 2 ^ x.toNat.log2 < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        simpa [Nat.pow_succ, Nat.mul_comm] using hltSucc
      omega
    simp [hdiv]
  have hbitAbove : ∀ j, x.toNat.log2 < j → j < n → x.getLsbD j = false := by
    intro j hj hjn
    rw [BitVec.getLsbD_eq_getElem hjn, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hle : 2 ^ (x.toNat.log2 + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv0 : x.toNat / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv0]
  have hgo : ∀ (m : Nat), x.toNat.log2 < m → m ≤ n →
      ((List.range m).reverse.takeWhile (fun i => !x.getLsbD i)).length = m - 1 - x.toNat.log2 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro hlt hle
      rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, List.takeWhile_cons]
      by_cases hEq : k = x.toNat.log2
      · subst hEq; simp [hbitTop]
      · have hgt : x.toNat.log2 < k := by omega
        rw [hbitAbove k hgt (by omega)]
        simp only [Bool.not_false, ite_true, List.length_cons, ih hgt (by omega)]
        omega
  exact ⟨hgo n hlogLt (Nat.le_refl n), hlogLt⟩

/-- `IxCC` `BSR` (`archBsr`) on any non-zero input matches Intel SDM XML `Instr_BSR`
(`highest_bit = operand_size - 1 - CLZ`, `write_result = true`, `ZF = 0`) at all widths! -/
theorem ixcc_matches_sdm_bsr_nonzero (w : Width) (src : Word) (hne : archTrunc w src ≠ 0) (σ : St) :
    let v := (archTrunc w src).toNat
    let fl : ByteEval.Flags := { carry := none, zero := some false, sign := none, overflow := none }
    archBsr w src = .ok (UInt64.ofNat v.log2, fl) ∧
    ((Instr_BSR (w.bits : Int) ⟨w.bits, archBv w src⟩).run σ).All
      (fun ((res, wr), σ') =>
        wr = true ∧
        res = ⟨w.bits, archBv w (UInt64.ofNat v.log2)⟩ ∧
        FlagsRefine fl σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  intro v fl
  have htrNat : v = (archBv w src).toNat := by
    change (archTrunc w src).toBitVec.toNat = (archBv w src).toNat
    rw [archTrunc_toBitVec, BitVec.toNat_setWidth]
    have hlt : (archBv w src).toNat < 2 ^ 64 := by
      have := (archBv w src).isLt
      cases w <;> dsimp [Width.bits] at this ⊢ <;> omega
    exact Nat.mod_eq_of_lt hlt
  have hbvNe : archBv w src ≠ 0 := by
    intro h
    apply hne
    apply UInt64.eq_of_toBitVec_eq
    rw [archTrunc_toBitVec, show src.toBitVec.setWidth w.bits = archBv w src from rfl, h]
    simp
  have hvNe : v ≠ 0 := by
    rw [htrNat]; intro h; exact hbvNe (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨hclzEq, hlogLt0⟩ := clz_eq_sub_log2 w.bits (archBv w src) hbvNe
  have hlogLt : v.log2 < w.bits := by rw [htrNat]; exact hlogLt0
  have hlogEq : ((w.bits : Int) - 1 - Isa.Count_Leading_Zero_Bits ⟨w.bits, archBv w src⟩) = (v.log2 : Int) := by
    simp only [Isa.Count_Leading_Zero_Bits, hclzEq, htrNat]
    omega
  have hresEq : BitVec.ofInt w.bits (v.log2 : Int) = archBv w (UInt64.ofNat v.log2) := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hltW : v.log2 < 2 ^ w.bits := by cases w <;> dsimp [Width.bits] at hlogLt ⊢ <;> omega
    have hlt64 : v.log2 < 2 ^ 64 := by cases w <;> dsimp [Width.bits] at hlogLt ⊢ <;> omega
    rw [archBv_eq, u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hltW]
  have hnotZ : (archBv w src == 0) = false := beq_false_of_ne hbvNe
  refine ⟨by simp [archBsr, v, beq_false_of_ne hvNe, fl], ?_⟩
  have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
  simp only [Instr_BSR, Isa.Is_Zero_mk, hnotZ, Bool.false_eq_true, ite_false, hlogEq,
    Sliceable.slice_int, Int.toNat_natCast, Int.shiftRight_zero,
    hresEq, h0, run_bind, Outcome.bind, run_RFLAGS, run_liftM_unspec_1,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF,
    RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All]
  intro of_ sf af pf cf
  refine ⟨trivial, trivial, ?_, ?_⟩
  · refine { cf := nofun, zf := fun b hb => ?_, sf := nofun, of_ := nofun }
    simp only [fl] at hb; cases hb
    rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 2 6 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 4 6 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 7 6 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 6 6 _ _ (by decide), ite_eq_left rfl]
  · rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 2 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 4 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 7 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide),
        setFlag_getLsbD 6 18 _ _ (by decide), ite_eq_right (by decide)]

end IxCCSdm.Proofs
