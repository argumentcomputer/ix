import IxCC.Xv.Stacking.Proof.StepTerm

/-!
# The machine steps of a call

A direct call (`Straight.Segment.safe_call`), a callee's stack check
(`check_steps`: `lea r11, [rsp − (size + slack)]`, then `cmp r11,
[r15 − 56]; jb fail₂`), and its prologue (`prologue_steps`: `sub rsp,
size` and one store per saved register), each as checked steps.
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-- A direct call: one checked step that pushes the return address, adds
its slot to the holes and records the return frame. -/
theorem Straight.Segment.safe_call {checked : Checked} {block target : BlockId} {offset : Nat}
    (segment : Straight.Segment checked block offset [.call target]) (fits : offset + 1 < UInt32.size)
    (valid : checked.program.hasBlock target = true) (runtime : Runtime) {holes : Holes}
    {returns : List ReturnFrame} {core : Core} (aligned : SysV.callSiteAligned (core.readReg .rsp) = true)
    (writable : Memory.rangeAllowed core.memory.writable (core.readReg .rsp - 8) 8 = true)
    (disjoint : FramesDisjoint returns (core.readReg .rsp - 8) 8) :
    SafeSteps runtime checked 1 holes (inFrame core block offset returns) (addRange holes (core.readReg .rsp - 8) 8)
      (inFrame (callCore core block offset) target 0 (callFrame core block offset :: returns)) := by
  obtain ⟨code, found, reads⟩ := segment
  have head := reads 0 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero] at head
  have hoff : (UInt32.ofNat offset).toNat = offset := UInt32.toNat_ofNat_of_lt' (by omega)
  have hsafe : SafeAt checked.program holes (inFrame core block offset returns) := by
    simp only [SafeAt, inFrame, hoff, found, head]
    exact ⟨aligned, writable, disjoint⟩
  have hholes : holeStep checked.program (inFrame core block offset returns) holes =
      addRange holes (core.readReg .rsp - 8) 8 := by
    simp only [holeStep, inFrame, hoff, found, head]
  rw [← hholes]
  exact SafeSteps.single hsafe (call_inFrame ⟨code, found, reads⟩ fits valid runtime core returns aligned writable)

/-! ## The stack check -/

theorem lea_foot (d : GPR) (m : MemAddr) (core : Core) :
    Stream.operationReads (Encode.instructionOperation (Instr.lea d m)) core = [] ∧
      Stream.operationWrites (Encode.instructionOperation (Instr.lea d m)) core = [] := by
  simp [Instr.lea, Encode.instructionOperation, Stream.operationReads, Stream.operationWrites, Op.reads,
    Op.writes, Op.pops, Op.pushes, desc, Table.leaDesc, Table.regSlot, slotReads, slotWrites, Arg.accessBytes]

/-- `cmp r, [m]`: the carry is the unsigned comparison. -/
theorem cmp_exec (r : GPR) (m : MemAddr) (core : Core) {v : Word} (h : core.memory.read? .w64 (m.eval core) = .ok v) :
    cmpRM.exec [.reg r, .mem m] core {} =
      .ok (core, ByteEval.Flags.merge Table.allSet {} (ByteEval.aluFlags .sub .w64 (core.readReg r) v)) := by
  simp [cmpRM, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.arithDesc, Table.cmpArith, Table.Arith.sem,
      Table.Arith.role, Table.cmpSem, Table.rmSlot, Table.regSlot, readSlots, writeSlots, Arg.load,
      Except.mapError, h, bind, Except.bind, pure, Except.pure]

theorem cmp_test (a b : Word) :
    (ByteEval.Flags.merge Table.allSet {} (ByteEval.aluFlags .sub .w64 a b)).test .unsignedLt =
      some (decide (a.toNat < b.toNat)) := by
  simp [ByteEval.Flags.test, ByteEval.Flags.merge, Table.allSet, FlagEffect.pick, ByteEval.aluFlags,
      ByteEval.subFlags, ByteEval.resultFlags, BitVec.usubOverflow, Width.bits]

theorem cmp_foot (r : GPR) (m : MemAddr) (core : Core) :
    Op.reads cmpRM [.reg r, .mem m] core = [⟨m.eval core, 8⟩] ∧ Op.writes cmpRM [.reg r, .mem m] core = [] := by
  simp [cmpRM, Op.reads, Op.writes, Op.pops, Op.pushes, desc, Table.arithDesc, Table.cmpArith, Table.Arith.role,
    Table.rmSlot, Table.regSlot, slotReads, slotWrites, Arg.accessBytes, Slot.bytes, Width.bytes]

/-- A checked function's stack check from `rsp = R`: `lea` then the branch,
two checked steps to `fail₂` when `R − (size + slack)` is below the limit
and to `next` otherwise; only `r11` changes. -/
theorem check_steps {cs : Checked} {block fail₂ next : BlockId} {l : FrameLayout}
    (code : BlockCode cs block [Instr.lea .r11 (rspBelow (l.size + slack))]
      (.branch cmpRM [.reg .r11, .mem stackLimitCell] .unsignedLt fail₂ next))
    (hbound : l.size + slack ≤ 2 ^ 31) (h2 : cs.program.hasBlock fail₂ = true) (hn : cs.program.hasBlock next = true)
    {holes : Holes} {returns : List ReturnFrame} {core : Core} {lim : Word}
    (hlim : core.memory.read64? (core.readReg .r15 - 56) = .ok lim)
    (hdata : ReadableData holes (core.readReg .r15 - 56) 8) :
    SafeSteps Runtime.rejecting cs 2 holes (inFrame core block 0 returns) holes
      (inFrame (core.setReg .r11 (core.readReg .rsp - UInt64.ofNat (l.size + slack)))
        (if (core.readReg .rsp - UInt64.ofNat (l.size + slack)).toNat < lim.toNat then fail₂ else next) 0 returns) := by
  have hseg : Straight.Segment cs block 0 [Instr.lea .r11 (rspBelow (l.size + slack))] := code.segment
  have hlea := seg_safe_reg hseg (by simp [UInt32.size]) (fun _ => nofun) (fun _ => nofun) rfl Runtime.rejecting
    (holes := holes) (R := returns) (core := core)
    (core' := core.setReg .r11 (core.readReg .rsp - UInt64.ofNat (l.size + slack))) (lea_foot _ _ core) (by
      rw [executeInstr_lea, rspBelow_eval hbound]; rfl)
  obtain ⟨core₁, hcore₁⟩ : ∃ c, c = core.setReg .r11 (core.readReg .rsp - UInt64.ofNat (l.size + slack)) :=
    ⟨_, rfl⟩
  rw [← hcore₁] at hlea ⊢
  have hc' : core₁.readReg .r15 = core.readReg .r15 := by rw [hcore₁]; simp [Validate.readReg_setReg]
  have hm' : core₁.memory = core.memory := by rw [hcore₁]; rfl
  have hr11 : core₁.readReg .r11 = core.readReg .rsp - UInt64.ofNat (l.size + slack) := by
    rw [hcore₁]; simp [Validate.readReg_setReg]
  have hev : stackLimitCell.eval core₁ = core.readReg .r15 - 56 := by rw [stackLimitCell_eval, hc']
  have hex := cmp_exec .r11 stackLimitCell core₁ (v := lim) (by rw [hev, hm']; exact hlim)
  have htest := cmp_test (core₁.readReg .r11) lim
  have hacc : OperationSafe holes returns (.op cmpRM [.reg .r11, .mem stackLimitCell]) core₁ := by
    refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
    · simp only [Stream.operationReads, (cmp_foot .r11 stackLimitCell core₁).1, List.mem_singleton] at hacc
      subst hacc
      rw [hev]; exact hdata
    · simp [Stream.operationWrites, (cmp_foot .r11 stackLimitCell core₁).2] at hacc
  have hvalid : cs.program.hasBlock (if decide ((core₁.readReg .r11).toNat < lim.toNat)
      then fail₂ else next) = true := by split <;> assumption
  have hbr := code.safe_branch Runtime.rejecting core₁ returns holes hacc hex htest hvalid
  have hkeep : Stream.nextHoles holes (.op cmpRM [.reg .r11, .mem stackLimitCell]) core₁ = holes := by
    simp [Stream.nextHoles, Stream.operationWrites, (cmp_foot .r11 stackLimitCell core₁).2, Stream.clearAccesses]
  rw [hkeep, hr11] at hbr
  have := hlea.append hbr
  simpa using this

/-! ## Stores of saved registers -/

theorem store_exec_ok {core : Core} {a : Word} {r : GPR} (hw : ∀ i < 8, core.memory.writable (a + UInt64.ofNat i) = true) :
    core.memory.write? .w64 a (core.readReg r) = .ok (core.memory.write .w64 a (core.readReg r)) := by
  have h := (rangeAllowed_iff core.memory.writable a 8).2 hw
  simp [Memory.write?, w64_bytes, h]

/-- Stores of registers to `rsp`-relative cells, one checked step each: the
cells hold the registers, no other byte changes, registers are kept, and
the stored cells are no longer holes. -/
theorem stores_steps {cs : Checked} {block : BlockId} {returns : List ReturnFrame} :
    ∀ (L : List (GPR × Nat)) {off : Nat} {holes : Holes} {core : Core},
      Straight.Segment cs block off (L.map fun p => Instr.store .w64 (rspAt p.2) p.1) →
      off + L.length < UInt32.size → (∀ p ∈ L, p.2 < 2 ^ 31) →
      (∀ p ∈ L, ∀ i < 8, core.memory.writable (core.readReg .rsp + UInt64.ofNat p.2 + UInt64.ofNat i) = true) →
      (∀ p ∈ L, FramesDisjoint returns (core.readReg .rsp + UInt64.ofNat p.2) 8) →
      L.Pairwise (fun p q => ∀ i < 8, ∀ j < 8,
        core.readReg .rsp + UInt64.ofNat p.2 + UInt64.ofNat i ≠ core.readReg .rsp + UInt64.ofNat q.2 + UInt64.ofNat j) →
      ∃ mem' holes', SafeSteps Runtime.rejecting cs L.length holes (inFrame core block off returns) holes'
          (inFrame { core with memory := mem' } block (off + L.length) returns) ∧
        mem'.readable = core.memory.readable ∧ mem'.writable = core.memory.writable ∧
        (∀ x, (∀ p ∈ L, ∀ i < 8, x ≠ core.readReg .rsp + UInt64.ofNat p.2 + UInt64.ofNat i) →
          mem'.bytes x = core.memory.bytes x) ∧
        (∀ p ∈ L, mem'.read64 (core.readReg .rsp + UInt64.ofNat p.2) = core.readReg p.1) ∧
        (∀ x, holes' x → holes x) ∧ (∀ p ∈ L, ReadableData holes' (core.readReg .rsp + UInt64.ofNat p.2) 8)
  | [], off, holes, core, _, _, _, _, _, _ =>
      ⟨core.memory, holes, by simpa using SafeSteps.refl holes (inFrame core block off returns), rfl, rfl,
        fun _ _ => rfl, by simp, fun _ h => h, by simp⟩
  | (r, o) :: L, off, holes, core, hseg, hfits, hoff, hw, hdis, hpw => by
      have hseg' : Straight.Segment cs block off
          ([Instr.store .w64 (rspAt o) r] ++ L.map fun p => Instr.store .w64 (rspAt p.2) p.1) := by simpa using hseg
      have hev : (rspAt o).eval core = core.readReg .rsp + UInt64.ofNat o := rspAt_eval (hoff (r, o) (by simp)) core
      have hwr := store_exec_ok (core := core) (a := core.readReg .rsp + UInt64.ofNat o) (r := r) (hw (r, o) (by simp))
      have hfoot := store64_foot (rspAt o) r core
      have hsafe : OperationSafe holes returns (Encode.instructionOperation (Instr.store .w64 (rspAt o) r)) core := by
        refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
        · simp [Instr.store, Encode.instructionOperation, Stream.operationReads, hfoot.1] at hacc
        · simp only [Instr.store, Encode.instructionOperation, Stream.operationWrites, hfoot.2,
            List.mem_singleton] at hacc
          subst hacc
          rw [hev]; exact hdis (r, o) (by simp)
      have hone := hseg'.left.safe_exec (by simp at hfits; omega) (fun _ => nofun) (fun _ => nofun) rfl
        Runtime.rejecting
        (core' := { core with memory := core.memory.write .w64 (core.readReg .rsp + UInt64.ofNat o) (core.readReg r) })
        hsafe rfl (by
          rw [executeInstr_store]
          simp only [inFrame, Core.storeReg?, hev, hwr, bind, Except.bind, pure, Except.pure])
      have hnext : Stream.nextHoles holes (Encode.instructionOperation (Instr.store .w64 (rspAt o) r)) core =
          clearRange holes (core.readReg .rsp + UInt64.ofNat o) 8 := by
        simp [Instr.store, Encode.instructionOperation, Stream.nextHoles, Stream.operationWrites, hfoot.2,
          Stream.clearAccesses, hev]
      rw [hnext] at hone
      have hpw' := List.pairwise_cons.1 hpw
      obtain ⟨mem', holes', hrest, hr', hw', hb', hv', hh', hd'⟩ := stores_steps L (off := off + 1)
        (holes := clearRange holes (core.readReg .rsp + UInt64.ofNat o) 8)
        (core := { core with memory := core.memory.write .w64 (core.readReg .rsp + UInt64.ofNat o) (core.readReg r) })
        (by simpa using hseg'.right) (by simp at hfits ⊢; omega) (fun p hp => hoff p (by simp [hp]))
        (fun p hp i hi => by simpa [Core.readReg] using hw p (by simp [hp]) i hi)
        (fun p hp => hdis p (by simp [hp])) hpw'.2
      refine ⟨mem', holes', ?_, by rw [hr']; simp, by rw [hw']; simp, fun x hx => ?_, fun p hp => ?_,
        fun x hx => (hh' x hx).1, fun p hp => ?_⟩
      · have := hone.append hrest
        rw [show off + 1 + L.length = off + ((r, o) :: L).length by simp; omega,
          show 1 + L.length = ((r, o) :: L).length by simp; omega] at this
        exact this
      · rw [hb' x (fun p hp i hi => hx p (by simp [hp]) i hi)]
        exact Memory.writeLittle_bytes_outside _ _ _ _ _ fun i hi => hx (r, o) (by simp) i hi
      · rcases List.mem_cons.1 hp with rfl | hp
        · show mem'.read64 (core.readReg .rsp + UInt64.ofNat o) = core.readReg r
          rw [read64_congr (m := core.memory.write .w64 (core.readReg .rsp + UInt64.ofNat o) (core.readReg r))
            (m' := mem') (fun i hi => hb' _ (fun q hq j hj => hpw'.1 q hq i hi j hj))]
          exact Memory.read64_write64 _ _ _
        · exact hv' p hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · intro i hi hx
          exact (hh' _ hx).2 ⟨i, hi, rfl⟩
        · exact hd' p hp

/-! ## Pushes of saved registers -/

theorem push_footprint (r : GPR) (core : Core) :
    Stream.operationReads (Encode.instructionOperation (Instr.push r)) core = [] ∧
      Stream.operationWrites (Encode.instructionOperation (Instr.push r)) core =
        [⟨core.readReg .rsp - 8, 8⟩] := by
  simp [Instr.push, Encode.instructionOperation, Stream.operationReads, Stream.operationWrites, Op.reads,
    Op.writes, Op.pops, Op.pushes, slotReads, slotWrites, desc, Table.pushDesc, Table.regSlot, Arg.accessBytes]

private theorem word_sub_sub_nat (x : Word) (a b : Nat) :
    x - UInt64.ofNat a - UInt64.ofNat b = x - UInt64.ofNat (a + b) := by
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.sub_sub]

private theorem setReg_rsp_twice (core : Core) (v₁ v₂ : Word) (mem₁ mem₂ : Memory) :
    ({ ({ core.setReg .rsp v₁ with memory := mem₁ }).setReg .rsp v₂ with memory := mem₂ } : Core) =
      { core.setReg .rsp v₂ with memory := mem₂ } := by
  obtain ⟨regs, mem⟩ := core
  simp only [Core.setReg, Core.mk.injEq, and_true]
  funext q
  by_cases h : q = .rsp <;> simp [Registers.set, h]

/-- Pushes of registers below `rsp`, one checked step each: `rsp` moves down by
`8 * L.length`, each pushed word sits at `rsp - 8 * (i + 1)`, no bytes outside
`[rsp - 8 * L.length, rsp)` change, and all pushed cells are cleared from `holes`. -/
theorem pushes_steps_framed {cs : Checked} {block : BlockId} {returns : List ReturnFrame} :
    ∀ (L : List GPR) {off : Nat} {holes : Holes} {core : Core},
      Straight.Segment cs block off (L.map Instr.push) →
      off + L.length < UInt32.size → GPR.rsp ∉ L →
      8 * L.length ≤ (core.readReg .rsp).toNat →
      (∀ x : Word, (core.readReg .rsp).toNat - 8 * L.length ≤ x.toNat → x.toNat < (core.readReg .rsp).toNat →
        core.memory.writable x = true) →
      (∀ frame ∈ returns, ∀ i < 8, (core.readReg .rsp).toNat ≤ (frame.returnSlot + UInt64.ofNat i).toNat) →
      ∃ mem' holes', SafeSteps Runtime.rejecting cs L.length holes (inFrame core block off returns) holes'
          (inFrame { core.setReg .rsp (core.readReg .rsp - UInt64.ofNat (8 * L.length)) with memory := mem' }
            block (off + L.length) returns) ∧
        mem'.readable = core.memory.readable ∧ mem'.writable = core.memory.writable ∧
        (∀ x : Word, ¬((core.readReg .rsp).toNat - 8 * L.length ≤ x.toNat ∧ x.toNat < (core.readReg .rsp).toNat) →
          mem'.bytes x = core.memory.bytes x) ∧
        (∀ i r, L[i]? = some r → mem'.read64 (core.readReg .rsp - UInt64.ofNat (8 * (i + 1))) = core.readReg r) ∧
        (∀ x, holes' x → holes x) ∧
        (∀ i < L.length, ReadableData holes' (core.readReg .rsp - UInt64.ofNat (8 * (i + 1))) 8)
  | [], off, holes, core, _, _, _, _, _, _ => by
      have hcore : ({ core.setReg .rsp (core.readReg .rsp - UInt64.ofNat (8 * 0)) with memory := core.memory } : Core) = core := by
        obtain ⟨regs, mem⟩ := core
        simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero, Core.setReg, Core.readReg,
          Core.mk.injEq, and_true]
        funext q
        by_cases h : q = .rsp <;> simp [Registers.set, h]
      refine ⟨core.memory, holes, ?_, rfl, rfl, fun _ _ => rfl, by simp, fun _ h => h, by simp⟩
      simp only [List.length_nil, Nat.add_zero]
      rw [hcore]
      exact SafeSteps.refl _ _
  | r :: L, off, holes, core, hseg, hfits, hnr, hroom, hw, hdis => by
      simp only [List.mem_cons, not_or] at hnr
      simp only [List.length_cons] at hfits hroom hw ⊢
      have hlt : (core.readReg .rsp).toNat < 2 ^ 64 := (core.readReg .rsp).toBitVec.isLt
      have hR8 : (core.readReg .rsp - 8).toNat = (core.readReg .rsp).toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; change 8 ≤ _; omega)]
        rfl
      have hb8 : ∀ j < 8, (core.readReg .rsp - 8 + UInt64.ofNat j).toNat = (core.readReg .rsp).toNat - 8 + j :=
        fun j hj => by rw [addr_toNat (by rw [hR8]; omega), hR8]
      have hwr : core.memory.write64? (core.readReg .rsp - 8) (core.readReg r) =
          .ok (core.memory.write64 (core.readReg .rsp - 8) (core.readReg r)) := by
        have h := (rangeAllowed_iff core.memory.writable (core.readReg .rsp - 8) 8).2
          fun j hj => hw _ (by rw [hb8 j hj]; omega) (by rw [hb8 j hj]; omega)
        simp [Memory.write64?, Memory.write?, w64_bytes, h, Memory.write64]
      have hfoot := push_footprint r core
      have hsafe : OperationSafe holes returns (Encode.instructionOperation (Instr.push r)) core := by
        refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
        · rw [hfoot.1] at hacc
          simp at hacc
        · rw [hfoot.2] at hacc
          simp only [List.mem_singleton] at hacc
          subst hacc
          intro frame hfr i hi j hj e
          simp only at hj e
          have h1 := hdis frame hfr i hi
          have h2 := hb8 j hj
          rw [e] at h1
          omega
      have hseg' : Straight.Segment cs block off ([Instr.push r] ++ L.map Instr.push) := by simpa using hseg
      let core₁ : Core := { core.setReg .rsp (core.readReg .rsp - 8) with
        memory := core.memory.write64 (core.readReg .rsp - 8) (core.readReg r) }
      have hone := hseg'.left.safe_exec (by omega) (fun _ => nofun) (fun _ => nofun) rfl
        Runtime.rejecting (core' := core₁) hsafe rfl (by
          rw [executeInstr_push]
          simp only [inFrame, hwr]
          rfl)
      have hnext : Stream.nextHoles holes (Encode.instructionOperation (Instr.push r)) core =
          clearRange holes (core.readReg .rsp - 8) 8 := by
        simp [Stream.nextHoles, hfoot.2, Stream.clearAccesses]
      rw [hnext] at hone
      have hrsp₁ : core₁.readReg .rsp = core.readReg .rsp - 8 := by
        simp [core₁, Core.readReg, Core.setReg, Registers.set]
      obtain ⟨mem', holes', hrest, hr', hw', hb', hv', hh', hd'⟩ :=
        pushes_steps_framed L (off := off + 1) (holes := clearRange holes (core.readReg .rsp - 8) 8)
          (core := core₁) (by simpa using hseg'.right) (by omega) hnr.2 (by rw [hrsp₁, hR8]; omega)
          (fun x h₁ h₂ => by
            show (core.memory.write64 _ _).writable x = true
            rw [Memory.write64_writable]
            rw [hrsp₁, hR8] at h₁ h₂
            exact hw x (by omega) (by omega))
          (fun frame hfr i hi => by
            rw [hrsp₁, hR8]
            have := hdis frame hfr i hi
            omega)
      have hsubEq : core₁.readReg .rsp - UInt64.ofNat (8 * L.length) =
          core.readReg .rsp - UInt64.ofNat (8 * (L.length + 1)) := by
        rw [hrsp₁, show (8 : Word) = UInt64.ofNat 8 from rfl, word_sub_sub_nat,
          show 8 + 8 * L.length = 8 * (L.length + 1) by omega]
      have hcoreEq : ({ core₁.setReg .rsp (core₁.readReg .rsp - UInt64.ofNat (8 * L.length)) with memory := mem' } : Core) =
          { core.setReg .rsp (core.readReg .rsp - UInt64.ofNat (8 * (L.length + 1))) with memory := mem' } := by
        rw [hsubEq]
        exact setReg_rsp_twice core _ _ _ _
      refine ⟨mem', holes', ?_, by rw [hr']; exact Memory.write64_readable _ _ _,
        by rw [hw']; exact Memory.write64_writable _ _ _, fun x hx => ?_, fun i q hq => ?_,
        fun x hx => (hh' x hx).1, fun i hi => ?_⟩
      · rw [hcoreEq] at hrest
        have := hone.append hrest
        rw [show off + 1 + L.length = off + (L.length + 1) by omega,
          show 1 + L.length = L.length + 1 by omega] at this
        exact this
      · rw [hb' x (by rw [hrsp₁, hR8]; omega)]
        exact Memory.write64_bytes_outside _ _ _ _ fun j hj e => by
          have := hb8 j hj
          rw [← e] at this
          omega
      · cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            have h1 : UInt64.ofNat (8 * (0 + 1)) = 8 := rfl
            rw [h1]
            rw [read64_congr (m := core.memory.write64 (core.readReg .rsp - 8) (core.readReg r))
              (m' := mem') (fun j hj => hb' _ (by rw [hrsp₁, hR8, hb8 j hj]; omega))]
            exact Memory.read64_write64 _ _ _
        | succ k =>
            simp only [List.getElem?_cons_succ] at hq
            have hqne : q ≠ .rsp := fun e => hnr.2 (e ▸ List.mem_of_getElem? hq)
            have hstep := hv' k q hq
            rw [hrsp₁, show (8 : Word) = UInt64.ofNat 8 from rfl, word_sub_sub_nat] at hstep
            have hreg : core₁.readReg q = core.readReg q := by
              simp [core₁, Core.readReg, Core.setReg, Registers.set, hqne]
            rw [hreg] at hstep
            have hmul : 8 + 8 * (k + 1) = 8 * (k + 1 + 1) := by omega
            rwa [hmul] at hstep
      · cases i with
        | zero =>
            have h1 : UInt64.ofNat (8 * (0 + 1)) = 8 := rfl
            rw [h1]
            intro j hj hx
            exact (hh' _ hx).2 ⟨j, hj, rfl⟩
        | succ k =>
            have hstep := hd' k (by omega)
            rw [hrsp₁, show (8 : Word) = UInt64.ofNat 8 from rfl, word_sub_sub_nat] at hstep
            have hmul : 8 + 8 * (k + 1) = 8 * (k + 1 + 1) := by omega
            rwa [hmul] at hstep

end IxCC.Xv.Stacking.Proof
