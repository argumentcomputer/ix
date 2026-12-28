import IxCC.Xv.Stacking.Proof.ShrinkWrap

/-!
# Generic Certified External Calls (`Inst.externCall`) in Stacking Simulation

Open, enum-free Stacking simulation for arbitrary certified external machine-code
blobs (`X86.ExternBlob` / `Xv.Inst.externCall id args rets`).

Design:
- Zero `IxMP` or per-kernel imports: this module depends ONLY on `X86.ExternBlob`,
  `Xv.ExternSpec.ExternOp`, and `X86.Stream.SafeSteps`.
- **`SafeStepsExternContract blob op`** states the exact machine-code refinement
  contract linking any well-formed `ExternBlob` to its abstract memory specification
  `op : ExternSpec.ExternOp`:
  * Satisfied by all 16 Stage-1 machine-code-proved `IxMP` kernels
    (`IxCC.X86.IxMP.ExternContracts`), AND
  * Satisfied by any user-supplied `.ixffi` Pure-`v7` STARK verified by
    `IxCCArgument.AccFfi`.
- **`step_externCall`** composes `extern_call_entry` (optional `mov r9, rsp` for
  parameter-block blobs + `call blk`), any `SafeStepsExternContract blob op`, and
  `extern_finish` into a single generic `Match`-preserving simulation step.
-/

set_option autoImplicit false

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-! ## 1. Callee-Saved Register Preservation -/

/-- All six SysV AMD64 callee-saved registers (`rbx, rbp, r12, r13, r14, r15`) are
preserved from `c0` to `c1`. -/
def CalleeSavedPreserved (c0 c1 : Core) : Prop :=
  c1.readReg .rbx = c0.readReg .rbx ∧
  c1.readReg .rbp = c0.readReg .rbp ∧
  c1.readReg .r12 = c0.readReg .r12 ∧
  c1.readReg .r13 = c0.readReg .r13 ∧
  c1.readReg .r14 = c0.readReg .r14 ∧
  c1.readReg .r15 = c0.readReg .r15

theorem calleeSaved_trans {c0 c1 c2 : Core}
    (h1 : CalleeSavedPreserved c0 c1) (h2 : CalleeSavedPreserved c1 c2) :
    CalleeSavedPreserved c0 c2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem calleeSavedPreserved_get {c0 c1 : Core} (h : CalleeSavedPreserved c0 c1)
    {r : GPR} (hr : r ∈ SysV.calleeSaved.toList) : c1.readReg r = c0.readReg r := by
  simp only [SysV.calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

/-! ## 2. Generic `SafeStepsExternContract` -/

/-- Machine and caller-ABI invariants holding at the entry of an external leaf blob
(`pc = ⟨blk, 0⟩`), immediately after `[mov r9, rsp;] call blk`. -/
structure ExternCallEntry (blob : ExternBlob) (holes0 : Holes) (frame : ReturnFrame)
    (rest : List ReturnFrame) (core0 : Core) (sMem mMem : Memory)
    (argVals : List Word) (spCaller : Word) : Prop where
  rsp : core0.readReg .rsp = spCaller - 8
  spMod16 : spCaller.toNat % 16 = 0
  spLow : 56 ≤ spCaller.toNat
  spHigh : spCaller.toNat ≤ 2 ^ 64
  slot : frame.returnSlot = spCaller - 8
  retVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode
  retHole : holes0 (core0.readReg .rsp)
  csSnap : core0.calleeSavedMatch frame.calleeSaved = true
  memWrite : core0.memory = mMem.write64 (spCaller - 8) frame.continuation.encode
  inside : Inside sMem mMem
  holesFree : ∀ x, holes0 x → sMem.readable x = false ∧ sMem.writable x = false
  stk56 : ∀ x, spCaller.toNat - 56 ≤ x.toNat → x.toNat < spCaller.toNat →
    sMem.readable x = false ∧ sMem.writable x = false
  stkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true
  stkWrite : ∀ off < 48, core0.memory.writable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true
  stkFrames : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48
  retFramesStack : ∀ frm ∈ rest, ∀ i < 8,
    sMem.readable (frm.returnSlot + UInt64.ofNat i) = false ∧
    sMem.writable (frm.returnSlot + UInt64.ofNat i) = false
  regArg : ∀ (i : Nat) (r : GPR) (v : Word),
    Lir.Conv.argRegs[i]? = some r → argVals[i]? = some v →
    (blob.usesParPtr = false → i < 6 → core0.readReg r = v) ∧
    (blob.usesParPtr = true → i < 5 → core0.readReg r = v)
  r9ParPtr : blob.usesParPtr = true → core0.readReg .r9 = spCaller
  parPtrWord : blob.usesParPtr = true → ∀ (i : Nat) (v : Word), argVals[7 + i]? = some v →
    spCaller.toNat + 8 * (i + 1) < 2 ^ 64 ∧
    core0.memory.read64 (spCaller + UInt64.ofNat (8 * i)) = v ∧
    (∀ off < 8, core0.memory.readable (spCaller + UInt64.ofNat (8 * i + off)) = true) ∧
    ReadableData holes0 (spCaller + UInt64.ofNat (8 * i)) 8 ∧
    (∀ off < 8, sMem.readable (spCaller + UInt64.ofNat (8 * i + off)) = false ∧
      sMem.writable (spCaller + UInt64.ofNat (8 * i + off)) = false)

/-- Post-condition established when an external leaf blob returns to `frame.continuation`. -/
structure ExternCallExit (holes0 holesF : Holes) (core0 coreF : Core)
    (sMem mMem memAfter : Memory) (retVals : List Word) (spCaller : Word) : Prop where
  rsp : coreF.readReg .rsp = spCaller
  cs : CalleeSavedPreserved core0 coreF
  readable : coreF.memory.readable = core0.memory.readable
  writable : coreF.memory.writable = core0.memory.writable
  holesSub : ∀ x, holesF x → holes0 x
  inside : Inside memAfter coreF.memory
  bytesOut : ∀ x, sMem.writable x = false →
    ¬ (spCaller.toNat - 56 ≤ x.toNat ∧ x.toNat < spCaller.toNat) →
    coreF.memory.bytes x = mMem.bytes x
  retReg : ∀ (i : Nat) (r : GPR) (v : Word),
    Lir.Conv.resultRegs[i]? = some r → retVals[i]? = some v → coreF.readReg r = v

/-- Generic machine-code refinement contract linking any certified `ExternBlob`
to its abstract `ExternSpec.ExternOp` through `X86.Stream.SafeSteps`. -/
def SafeStepsExternContract (blob : ExternBlob) (op : ExternSpec.ExternOp) : Prop :=
  blob.wellFormed = true ∧
  op.abi = blob.abi ∧
  ∀ (cs : Checked) (blk : BlockId) (holes0 : Holes) (frame : ReturnFrame)
    (rest : List ReturnFrame) (core0 : Core) (sMem mMem memAfter : Memory)
    (argVals retVals : List Word) (spCaller : Word),
    cs.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blob } →
    op.exec sMem argVals = some (retVals, memAfter) →
    ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller →
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      ExternCallExit holes0 holesF core0 coreF sMem mMem memAfter retVals spCaller

/-- Every external slot in `p.externs` that resolves in `ext` satisfies
`SafeStepsExternContract`. Vacuously true when `p.externs = #[]`. -/
def ExternContractsOk (p : LProgram) (ext : ExternSpec.ExternEnv) : Prop :=
  ∀ (id : Nat) (blob : ExternBlob) (op : ExternSpec.ExternOp),
    p.externs[id]? = some blob →
    ext id = some op →
    SafeStepsExternContract blob op

theorem ExternContractsOk.of_empty (p : LProgram) (h : p.externs = #[])
    (ext : ExternSpec.ExternEnv) : ExternContractsOk p ext := by
  intro id blob op hget _
  rw [h] at hget
  simp at hget

/-! ## 3. Generic Stacking Entry & Exit Helpers -/

private theorem facts_calls_extern {f : Func Loc} {b : Block Loc} (hb : b ∈ f.blocks.toList)
    {id : Nat} {args rets : List Loc} (hi : Inst.externCall id args rets ∈ b.body.toList) :
    f.facts.calls = true :=
  facts_gets (fun a => a.calls = true)
    (fun a l h => by cases l <;> simpa [Facts.noteLoc] using h)
    (fun a l h => by
      cases l with
      | reg r => simp only [Facts.noteDef]; split <;> simpa using h
      | _ => simpa [Facts.noteDef, Facts.noteLoc] using h)
    (fun a _ => rfl) f hb hi (fun _ => rfl)

private theorem externClobbers_allowed {S : Stk} {fn : Lir.FunId} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    (hf : FnAt S fn f l pl) {b : Block Loc} (hb : b ∈ f.blocks.toList)
    {id : Nat} {args rets : List Loc} (hi : Inst.externCall id args rets ∈ b.body.toList)
    {r : GPR} (hr : r ∈ SysV.callerSaved.toList) :
    r ∈ allowedChanges S.env fn f := by
  refine mayChange_allowed hf (List.mem_append_left _ ?_)
  simp only [mayChange, List.mem_append]
  right
  simp only [externClobbers, List.mem_flatMap]
  exact ⟨b, hb, .externCall id args rets, hi, hr⟩

private theorem gpr_trichotomy (r : GPR) :
    r = .rsp ∨ r ∈ SysV.calleeSaved.toList ∨ r ∈ SysV.callerSaved.toList := by
  cases r <;> decide

private theorem guard_some_elim {p : Prop} [Decidable p] {α : Type} {f : PUnit → Option α} {x : α}
    (h : ((guard p : Option PUnit) >>= f) = some x) : p ∧ f PUnit.unit = some x := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp, pure] using h⟩
  · simp [guard, hp, failure] at h

private theorem mov_r9_rsp_exec (core : Core) :
    ({ mn := .mov, w := .w64, form := .MR } : Op).exec [.reg .r9, .reg .rsp] core {} =
      .ok (core.setReg .r9 (core.readReg .rsp), {}) := by
  simp [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.movDesc, Table.rmSlot, Table.regSlot,
    Table.moveSem, readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg,
    Except.mapError, bind, Except.bind, pure, Except.pure, ByteEval.Flags.merge, FlagEffect.pick]

private theorem mov_r9_rsp_foot (core : Core) :
    Op.reads { mn := .mov, w := .w64, form := .MR } [.reg .r9, .reg .rsp] core = [] ∧
    Op.writes { mn := .mov, w := .w64, form := .MR } [.reg .r9, .reg .rsp] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, desc, Table.movDesc, Table.rmSlot, Table.regSlot,
    slotReads, slotWrites, Arg.accessBytes]

private theorem inst_externCall_elim {c : FnCtx} {id : Nat} {args rets : List Loc} {code : List Instr}
    (h : c.inst (.externCall id args rets) = .ok code) :
    ∃ (blk : Nat) (blob : ExternBlob), c.externBlocks id = some (blk, blob) ∧
      blob.wellFormed = true ∧ args.length = blob.arity ∧ rets.length = blob.results ∧
      code = if blob.usesParPtr then [Instr.mov .w64 .r9 (.reg .rsp), .call (UInt32.ofNat blk)]
             else [.call (UInt32.ofNat blk)] := by
  unfold FnCtx.inst at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · unfold FnCtx.externTarget at h
    cases hbk : c.externBlocks id with
    | none => simp [hbk, throw, throwThe, MonadExceptOf.throw] at h
    | some pair =>
        obtain ⟨blk, blob⟩ := pair
        simp only [hbk, pure, Except.pure] at h
        split at h
        · rename_i hwf
          split at h
          · rename_i har
            simp only [Bool.and_eq_true, beq_iff_eq] at har
            split at h
            · rename_i hp; simp only [Except.ok.injEq] at h
              exact ⟨blk, blob, rfl, hwf, har.1, har.2, by simp [hp, h]⟩
            · rename_i hp; simp only [Except.ok.injEq] at h
              exact ⟨blk, blob, rfl, hwf, har.1, har.2, by simp [hp, h]⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Execute the stacked entry sequence of `.externCall id args rets`: optional `mov r9, rsp`
followed by `call target`, landing at `{ core := core0, pc := ⟨blk, 0⟩, returns := frame :: m.returns }`. -/
private theorem extern_call_entry {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {id : Nat} {args rets : List Loc}
    (hx : b.body[fr.pos]? = some (.externCall id args rets)) :
    ∃ (blk nCall : Nat) (blob : ExternBlob) (core0 : Core) (frame : ReturnFrame),
      S.p.externs[id]? = some blob ∧
      S.cs.program.blocks[(UInt32.ofNat blk).toNat]? = some { instructions := #[], terminator := .externBlob blob } ∧
      SafeSteps Runtime.rejecting S.cs nCall holes m (addRange holes (a.sp - 8) 8)
        { core := core0, pc := ⟨UInt32.ofNat blk, 0⟩, returns := frame :: m.returns, status := .running, kernel := none } ∧
      core0.readReg .rsp = a.sp - 8 ∧
      (∀ r, r ≠ .rsp → r ≠ .r9 → core0.readReg r = m.core.readReg r) ∧
      (blob.usesParPtr = false → core0.readReg .r9 = m.core.readReg .r9) ∧
      (blob.usesParPtr = true → core0.readReg .r9 = a.sp) ∧
      core0.memory = m.core.memory.write64 (a.sp - 8) frame.continuation.encode ∧
      frame.returnSlot = a.sp - 8 ∧
      frame.continuation = pcOf S pl fr.label (offsetOf l fr.label (fr.pos + 1) codes) ∧
      core0.calleeSavedMatch frame.calleeSaved = true ∧
      CalleeSavedPreserved m.core core0 := by
  have hg := hm.global
  have hf := htop.fn
  have hs := hf.checks.1
  have hact := htop.act
  have span := hact.span hg.top
  have hbmem : b ∈ f.blocks.toList := List.mem_of_getElem? (by simpa using hpos.block)
  have himem : Inst.externCall id args rets ∈ b.body.toList := List.mem_of_getElem? (by simpa using hx)
  have hcalls : f.facts.calls = true := facts_calls_extern hbmem himem
  have hSc := hs.calls hcalls
  have hroomC := htop.room hcalls
  have hal16 := hs.aligned16 hSc
  have hlo := hg.low
  simp only [maxFrame, slack] at hlo hroomC
  have hspLt := UInt64.toNat_lt a.sp
  have hhigh := span.high
  have hal := hact.align
  have hRsp : m.core.readReg .rsp = a.sp := htop.rsp
  have hRsp' : m.core.registers .rsp = a.sp := hRsp
  have hR8 : (a.sp - 8).toNat = a.sp.toNat - 8 := sub8_toNat (by omega)
  have hRmod : a.sp.toNat % 16 = 0 := by omega
  have hInStack8 : ∀ x, a.sp.toNat - 8 ≤ x.toNat → x.toNat < a.sp.toNat → W.InStack x :=
    fun x h₁ h₂ => ⟨by omega, by omega⟩
  have hbyte8 : ∀ i < 8, (a.sp - 8 + UInt64.ofNat i).toNat = a.sp.toNat - 8 + i := fun i hi => by
    rw [addr_toNat (by rw [hR8]; omega), hR8]
  have haligned : SysV.callSiteAligned a.sp = true := by
    simp only [SysV.callSiteAligned, beq_iff_eq]
    apply word_eq; rw [UInt64.toNat_mod]; simpa using hRmod
  have hwritable : Memory.rangeAllowed m.core.memory.writable (a.sp - 8) 8 = true := by
    refine (rangeAllowed_iff _ _ _).2 fun i hi => ?_
    exact (hg.stack _ (hInStack8 _ (by rw [hbyte8 i hi]; omega) (by rw [hbyte8 i hi]; omega))).2.2.2
  have hdisjoint : FramesDisjoint m.returns (a.sp - 8) 8 := by
    refine disjoint_below (B := a.sp.toNat) (fun frm hfrm i hi => ?_) (fun j hj => by rw [hbyte8 j hj]; omega)
    obtain ⟨-, h⟩ := hm.slot htop hfrm hi
    rcases h with h | h <;> omega
  obtain ⟨code, hcode, hinst⟩ := hpos.instsRaw fr.pos _ hx
  obtain ⟨blk, blob, hblkMap, -, -, -, hcodeEq⟩ := inst_externCall_elim hinst
  obtain ⟨hblkAt, hblkLt, hInExt⟩ := externBlob_at S.ok hblkMap
  have hblkAt' : S.cs.program.blocks[(UInt32.ofNat blk).toNat]? = some { instructions := #[], terminator := .externBlob blob } := by
    rw [UInt32.toNat_ofNat_of_lt' hblkLt]; exact hblkAt
  have hvalid : S.cs.program.hasBlock (UInt32.ofNat blk) = true := by
    simp only [Program.hasBlock, decide_eq_true_eq]
    exact (Array.getElem?_eq_some_iff.1 hblkAt').1
  obtain ⟨hseg, hfits⟩ := hpos.segment hcode
  rw [hcodeEq] at hseg hfits
  cases hpar : blob.usesParPtr with
  | false =>
      simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hseg hfits
      have hcall := Straight.Segment.safe_call hseg (by simpa [UInt32.size] using hfits) hvalid Runtime.rejecting (holes := holes)
        (by rw [hRsp]; exact haligned) (by rw [hRsp]; exact hwritable) (by rw [hRsp]; exact hdisjoint)
      rw [← machine_at hm.running hm.kernel hpc, hRsp] at hcall
      refine ⟨blk, 1, blob, _, _, hInExt, hblkAt', hcall,
        (by simp [callCore, Core.readReg, Core.setReg, Registers.set, hRsp']),
        (fun r hr _ => by simp [callCore, Core.readReg, Core.setReg, Registers.set, hr]),
        (fun _ => by simp [callCore, Core.readReg, Core.setReg, Registers.set]),
        (fun h => absurd (hpar.symm.trans h) (by decide)),
        (by simp [callCore, callFrame, hRsp]),
        (by simp [callFrame, hRsp]),
        (by simp [callFrame, pcOf, offsetOf_succ hcode, hcodeEq, hpar]),
        (by simp [callFrame, Core.calleeSavedMatch, Core.calleeSavedSnapshot, SysV.calleeSaved, callCore, Core.setReg, Core.readReg, Registers.set]),
        ⟨by simp [callCore, Core.readReg, Core.setReg, Registers.set], by simp [callCore, Core.readReg, Core.setReg, Registers.set],
         by simp [callCore, Core.readReg, Core.setReg, Registers.set], by simp [callCore, Core.readReg, Core.setReg, Registers.set],
         by simp [callCore, Core.readReg, Core.setReg, Registers.set], by simp [callCore, Core.readReg, Core.setReg, Registers.set]⟩⟩
  | true =>
      simp only [hpar, ↓reduceIte] at hseg hfits
      have hseg2 : Straight.Segment S.cs (UInt32.ofNat ((ctxOf S.placed pl).labelBase + fr.label))
          (offsetOf l fr.label fr.pos codes) ([Instr.mov .w64 .r9 (.reg .rsp)] ++ [.call (UInt32.ofNat blk)]) := hseg
      obtain ⟨hsafeM, hkeepM⟩ := OperationSafe.of_noMemory (o := { mn := .mov, w := .w64, form := .MR })
        (args := [.reg .r9, .reg .rsp]) (core := m.core) (holes := holes) (returns := m.returns)
        (mov_r9_rsp_foot m.core).1 (mov_r9_rsp_foot m.core).2
      have hmov := hseg2.left.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting hsafeM (mov_r9_rsp_exec m.core)
      rw [hkeepM, ← machine_at hm.running hm.kernel hpc] at hmov
      let core1 := m.core.setReg .r9 (m.core.readReg .rsp)
      have hrsp1 : core1.readReg .rsp = a.sp := by simp [core1, Validate.readReg_setReg, hRsp]
      have hcall := Straight.Segment.safe_call (core := core1) (returns := m.returns) hseg2.right
        (by simp [UInt32.size] at hfits ⊢; omega) hvalid Runtime.rejecting (holes := holes)
        (by rw [hrsp1]; exact haligned) (by rw [hrsp1]; exact hwritable) (by rw [hrsp1]; exact hdisjoint)
      rw [hrsp1] at hcall
      have hboth := hmov.append hcall
      refine ⟨blk, 2, blob, _, _, hInExt, hblkAt', hboth,
        (by simp [callCore, Core.readReg, Core.setReg, Registers.set, core1, hRsp']),
        (fun r hr1 hr2 => by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set, hr1, hr2]),
        (fun h => absurd (hpar.symm.trans h) (by decide)),
        (fun _ => by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set, hRsp']),
        (by simp [callCore, callFrame, core1, Core.readReg, Core.setReg, Registers.set, hRsp']),
        (by simp [callFrame, hrsp1]),
        (by simp [callFrame, pcOf, offsetOf_succ hcode, hcodeEq, hpar, Nat.add_assoc]),
        (by simp [callFrame, Core.calleeSavedMatch, Core.calleeSavedSnapshot, SysV.calleeSaved, callCore, Core.setReg, Core.readReg, Registers.set]),
        ⟨by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set], by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set],
         by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set], by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set],
         by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set], by simp [callCore, core1, Core.readReg, Core.setReg, Registers.set]⟩⟩

/-- Restore `Match` after any certified external leaf blob finishes and returns to `fr.pos + 1`. -/
private theorem extern_finish {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t)
    {id : Nat} {args rets : List Loc}
    (hx : b.body[fr.pos]? = some (.externCall id args rets))
    {retVals : List Word} {mem' : Memory}
    (hperms : mem'.readable = s.mem.readable ∧ mem'.writable = s.mem.writable)
    {coreF : Core} {holesF : Holes}
    (hrspF : coreF.readReg .rsp = a.sp)
    (hcsF : CalleeSavedPreserved m.core coreF)
    (hrF : coreF.memory.readable = m.core.memory.readable)
    (hwF : coreF.memory.writable = m.core.memory.writable)
    (hholesSub : ∀ x, holesF x → addRange holes (a.sp - 8) 8 x)
    (hinsideF : Inside mem' coreF.memory)
    (hbytesOutF : ∀ x, s.mem.writable x = false → ¬ (a.sp.toNat - 56 ≤ x.toNat ∧ x.toNat < a.sp.toNat) →
      coreF.memory.bytes x = m.core.memory.bytes x)
    (hretReg : ∀ (i : Nat) (r : GPR) (v : Word), Lir.Conv.resultRegs[i]? = some r → retVals[i]? = some v → coreF.readReg r = v) :
    Match S W
      { s with mem := mem', regs := Xl.returnRegs s.regs SysV.callerSaved.toList retVals,
               xmms := X86.Xmms.empty,
               stack := { fr with outArgs := {}, pos := fr.pos + 1 } :: below.map (·.1) }
      { core := coreF, pc := pcOf S pl fr.label (offsetOf l fr.label (fr.pos + 1) codes),
        returns := m.returns, status := .running, kernel := none }
      holesF { fr with outArgs := {}, pos := fr.pos + 1 } a ret below := by
  have hg := hm.global
  have hf := htop.fn
  have hs := hf.checks.1
  have hact := htop.act
  have span := hact.span hg.top
  have hbmem : b ∈ f.blocks.toList := List.mem_of_getElem? (by simpa using hpos.block)
  have himem : Inst.externCall id args rets ∈ b.body.toList := List.mem_of_getElem? (by simpa using hx)
  have hcalls : f.facts.calls = true := facts_calls_extern hbmem himem
  have hroomC := htop.room hcalls
  have hlo := hg.low
  simp only [maxFrame, slack] at hlo hroomC
  have hspLt := UInt64.toNat_lt a.sp
  have hR8 : (a.sp - 8).toNat = a.sp.toNat - 8 := sub8_toNat (by omega)
  have hbyte8 : ∀ i < 8, (a.sp - 8 + UInt64.ofNat i).toNat = a.sp.toNat - 8 + i := fun i hi => by
    rw [addr_toNat (by rw [hR8]; omega), hR8]
  have hholesSplit : ∀ x, holesF x → holes x ∨ (a.sp.toNat - 8 ≤ x.toNat ∧ x.toNat < a.sp.toNat) := fun x hx => by
    rcases hholesSub x hx with h | ⟨i, hi, rfl⟩
    · exact .inl h
    · exact .inr (by rw [hbyte8 i hi]; omega)
  have hInStack56 : ∀ x, a.sp.toNat - 56 ≤ x.toNat → x.toNat < a.sp.toNat → W.InStack x := fun x h1 h2 =>
    ⟨by omega, by have := span.high; omega⟩
  have hkeepStackUp : ∀ x, a.sp.toNat ≤ x.toNat → x.toNat < W.entrySp.toNat + 64 →
      coreF.memory.bytes x = m.core.memory.bytes x := fun x h1 h2 =>
    hbytesOutF x (hg.stack x ⟨by have := span.low; omega, h2⟩).2.1 (by omega)
  have hkeepCtx : ∀ i < 16, coreF.memory.bytes (W.ctx - 64 + UInt64.ofNat i) =
      m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) := fun i hi =>
    hbytesOutF _ (hg.ctxCells i hi).2.1 (fun ⟨h1, h2⟩ => hg.apart i hi (hInStack56 _ h1 h2))
  have hctxH : ∀ i < 16, holesF (W.ctx - 64 + UInt64.ofNat i) → holes (W.ctx - 64 + UInt64.ofNat i) := fun i hi hh => by
    rcases hholesSplit _ hh with h | ⟨h1, h2⟩
    · exact h
    · exact absurd (hInStack56 _ (by omega) h2) (hg.apart i hi)
  have h15 : coreF.readReg .r15 = W.ctx := hcsF.2.2.2.2.2.trans htop.agree.ctxReg
  have hglob : Global W mem'
      { core := coreF, pc := pcOf S pl fr.label (offsetOf l fr.label (fr.pos + 1) codes),
        returns := m.returns, status := .running, kernel := none } holesF := by
    have he := hg.entry
    refine ⟨fun x hx => by rw [hperms.1, hperms.2, hrF, hwF]; exact hg.stack x hx,
      fun i hi => by rw [hperms.1, hperms.2, hrF, hwF]; exact hg.ctxCells i hi,
      hg.apart,
      fun x hx => ?_,
      ⟨?_, fun i hi hh => he.cellData i hi (hctxH i (by omega) hh), he.outer,
       fun i hi => ?_, fun i hi j hj hh => ?_, h15, he.rsp0⟩,
      ?_, fun i hi hh => ?_, hg.top, hg.low, hg.room⟩
    · rw [hperms.1, hperms.2]
      rcases hholesSplit x hx with h | ⟨h1, h2⟩
      · exact hg.holesFree x h
      · have hst := hg.stack x (hInStack56 x (by omega) h2); exact ⟨hst.1, hst.2.1⟩
    · rw [← he.cell]; exact read64?_keep hrF fun i hi => hkeepCtx i (by omega)
    · rw [← he.saves i hi]
      refine read64?_keep hrF fun j hj => ?_
      have hb := entry_save_toNat hg.top hi hj
      exact hkeepStackUp _ (by rw [hb]; have := span.high; omega) (by rw [hb]; omega)
    · rcases hholesSplit _ hh with h | ⟨_, h2⟩
      · exact he.savesData i hi j hj h
      · have hb := entry_save_toNat hg.top hi hj; have := span.high; omega
    · rw [← hg.limit, ctx_56]
      exact read64_keep fun j hj => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]; exact hkeepCtx (8 + j) (by omega)
    · have hctxEq : W.ctx - 56 + UInt64.ofNat i = W.ctx - 64 + UInt64.ofNat (8 + i) := by
        rw [ctx_56, UInt64.add_assoc, ← UInt64.ofNat_add]
      rw [hctxEq] at hh
      have h' := hctxH (8 + i) (by omega) hh
      rw [← hctxEq] at h'
      exact hg.limitData i hi h'
  obtain ⟨hsizeR, hgetR⟩ := returnRegs_spec htop.agree.size SysV.callerSaved.toList retVals
  have hpos1 : fr.pos < b.body.size := (List.getElem?_eq_some_iff.1 (by simpa using hx)).1
  have hpos' : XlPos S { fr with outArgs := {}, pos := fr.pos + 1 } f l pl b codes post t :=
    ⟨hpos.block, hpos.found, hpos.len, hpos.instsRaw, hpos.term, by show fr.pos + 1 ≤ b.body.size; omega⟩
  refine ⟨rfl, rfl, rfl, hm.returns, hm.ctx, ⟨f, l, pl, ?_⟩, ?_, hglob⟩
  · refine ⟨hf, ⟨b, codes, post, t, hpos', rfl⟩, ⟨hsizeR, ?_, h15, hinsideF, ?_,
        frameCells_of hglob hs span hf.play hf.pfacts hrspF⟩, hrspF, ?_, ?_, ?_,
      htop.room, htop.inArgs, X86.Xmms.size_empty, fun _ _ hv => by simp [X86.Xmms.get_empty] at hv⟩
    · intro r hr v hv
      rcases hgetR r v hv with ⟨i, hri, hvi⟩ | ⟨_, hncl, hsv⟩
      · exact hretReg i r v hri hvi
      · have hrsp : r ≠ .rsp := by intro e; subst e; simp [Xl.reserved] at hr
        have hcs : r ∈ SysV.calleeSaved.toList := by
          rcases gpr_trichotomy r with h | h | h
          · exact absurd h hrsp
          · exact h
          · have hc := List.contains_iff_mem.2 h; rw [hncl] at hc; cases hc
        rw [calleeSavedPreserved_get hcsF hcs]
        exact htop.agree.regsRel r hr v hsv
    · intro x hx v hv
      have hv' : Xl.read s.regs fr x = some v := by
        cases x with
        | reg _ => simp [Loc.isCell] at hx
        | outArg _ => simp [Xl.read] at hv
        | _ => simpa [Xl.read] using hv
      obtain ⟨mm, hmm, hmv⟩ := htop.agree.cells x hx v hv'
      obtain ⟨o', -, -, -, hb'⟩ := span.cell hs hf.play hf.pfacts hmm htop.rsp
      refine ⟨mm, hmm, ?_⟩
      rw [cell_rsp hmm (hrspF.trans htop.rsp.symm), ← hmv]
      exact read64_keep fun j hj => hkeepStackUp _ (by rw [(hb' j hj).1]; omega) (by have := (hb' j hj).2.2; exact this)
    · intro r hr hrsp
      rcases gpr_trichotomy r with h | h | h
      · exact absurd h hrsp
      · rw [calleeSavedPreserved_get hcsF h]; exact htop.kept r hr hrsp
      · exact absurd (hact.allowed r (externClobbers_allowed hf hbmem himem h)) hr
    · exact ActFacts.mono hact hf rfl hg.top (B := a.sp.toNat) (by omega)
        (fun x h1 h2 => hkeepStackUp x h1 (by omega))
        (fun x hx => by rcases hholesSplit x hx with h | ⟨_, h2⟩; exact .inl h; exact .inr h2)
    · intro x hx v hv mm hmm
      have hv' : Xl.read s.regs fr x = some v := by
        cases x with
        | reg _ => simp [Loc.isCell] at hx
        | outArg _ => simp [Xl.read] at hv
        | _ => simpa [Xl.read] using hv
      obtain ⟨o', -, -, -, hb'⟩ := span.cell hs hf.play hf.pfacts hmm htop.rsp
      rw [cell_rsp hmm (hrspF.trans htop.rsp.symm)]
      exact ReadableData.keep (B := a.sp.toNat) (htop.cellsData x hx v hv' mm hmm)
        (fun j hj => by rw [(hb' j hj).1]; omega)
        (fun z hz => by rcases hholesSplit z hz with h | ⟨_, h2⟩; exact .inl h; exact .inr h2)
  · refine Chain.mono (B := a.sp.toNat + l.size + 8 + 8 * f.facts.inArgs) hg.top
      (fun x h1 h2 => hkeepStackUp x (by omega) (by omega))
      (fun x hx => by rcases hholesSplit x hx with h | ⟨_, h2⟩; exact .inl h; exact .inr (by omega))
      (Chain.retop (fr := fr) (fr' := { fr with outArgs := {}, pos := fr.pos + 1 }) rfl hm.chain) ?_
    intro fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁
    have hc := hm.chain; rw [e] at hc
    obtain ⟨-, hlink, -⟩ := hc
    exact (hlink f l pl hf f₁ l₁ pl₁ hf₁).1.room

/-! ## 4. Generic Main Theorem: `step_externCall` -/

/-- One Xl `.externCall id args rets` step simulated by checked machine steps of its
certified external leaf blob for ANY `(blob, op)` satisfying `SafeStepsExternContract`. -/
theorem step_externCall {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    {ext : ExternSpec.ExternEnv}
    (hExt : ExternContractsOk S.p ext)
    (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {id : Nat} {args rets : List Loc}
    (hx : b.body[fr.pos]? = some (.externCall id args rets))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.externCall id args rets) ext = some (regs', fr'', xmms', mem')) :
    ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  unfold Xl.execInst at hexec
  have ⟨hconv, hexec⟩ := guard_some_elim hexec
  simp only [Bool.and_eq_true] at hconv
  obtain ⟨hconvA, hconvR⟩ := hconv
  simp only [bind, Option.bind_eq_some_iff] at hexec
  obtain ⟨op, hop, _, _, argVals, hread, ⟨retVals, mem1⟩, hexecK, ⟨⟩, _, htail⟩ := hexec
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at htail
  obtain ⟨rfl, rfl, rfl, rfl⟩ := htail
  have hperms := op.exec_perms hexecK
  obtain ⟨hlenV, hgetV⟩ := readAll_get hread
  -- Execute call entry (`[mov r9, rsp;] call blk`)
  obtain ⟨blk, nCall, blob, core0, frame, hInExt, hblkAt, hcallSteps, hrsp0, hregs0, hr9No, hr9Yes,
    hmem0, hslot0, hcont0, hcs0, hcsPres0⟩ := extern_call_entry hm htop hpos hpc hx
  have hcontract := hExt id blob op hInExt hop
  -- Build the generic `ExternCallEntry` invariant from caller's `Match`/`Top`
  have hg := hm.global
  have hf := htop.fn
  have hs := hf.checks.1
  have hact := htop.act
  have span := hact.span hg.top
  have hbmem : b ∈ f.blocks.toList := List.mem_of_getElem? (by simpa using hpos.block)
  have himem : Inst.externCall id args rets ∈ b.body.toList := List.mem_of_getElem? (by simpa using hx)
  have hcalls : f.facts.calls = true := facts_calls_extern hbmem himem
  have hSc := hs.calls hcalls
  have hroomC := htop.room hcalls
  have hal16 := hs.aligned16 hSc
  have hlo := hg.low
  simp only [maxFrame, slack] at hlo hroomC
  have hspLt := UInt64.toNat_lt a.sp
  have hRmod : a.sp.toNat % 16 = 0 := by have := hact.align; omega
  have hR8 : (a.sp - 8).toNat = a.sp.toNat - 8 := sub8_toNat (by omega)
  have hR56 : (a.sp - 8 - 48).toNat = a.sp.toNat - 56 := by
    rw [show (48 : Word) = UInt64.ofNat 48 from rfl, sub_ofNat_toNat (by rw [hR8]; omega), hR8]; omega
  have hInStack56 : ∀ x, a.sp.toNat - 56 ≤ x.toNat → x.toNat < a.sp.toNat → W.InStack x := fun x h1 h2 =>
    ⟨by omega, by have := span.high; omega⟩
  have hstk56 : ∀ x, a.sp.toNat - 56 ≤ x.toNat → x.toNat < a.sp.toNat →
      s.mem.readable x = false ∧ s.mem.writable x = false := fun x h1 h2 =>
    let h := hg.stack x (hInStack56 x h1 h2); ⟨h.1, h.2.1⟩
  have hstk8 : ∀ off < 8, s.mem.readable (a.sp - 8 + UInt64.ofNat off) = false ∧
      s.mem.writable (a.sp - 8 + UInt64.ofNat off) = false :=
    fun off hoff => hstk56 _ (by rw [addr_toNat (by rw [hR8]; omega), hR8]; omega)
      (by rw [addr_toNat (by rw [hR8]; omega), hR8]; omega)
  have hretHole : addRange holes (a.sp - 8) 8 (core0.readReg .rsp) := by
    rw [hrsp0]; exact Or.inr ⟨0, by decide, by rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]⟩
  have hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode := by
    rw [hrsp0, hmem0]
    have hall : Memory.rangeAllowed m.core.memory.readable (a.sp - 8) 8 = true :=
      (rangeAllowed_iff _ _ _).2 fun off hoff =>
        (hg.stack _ (hInStack56 _ (by rw [addr_toNat (by rw [hR8]; omega), hR8]; omega)
          (by rw [addr_toNat (by rw [hR8]; omega), hR8]; omega))).2.2.1
    simp only [Memory.read64?, Memory.read?, w64_bytes, Memory.write64_readable, hall, ↓reduceIte, Except.ok.injEq]
    exact Memory.read64_write64 _ _ _
  have hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true := fun off hoff => by
    rw [hrsp0, hmem0, Memory.write64_readable]
    exact (hg.stack _ (hInStack56 _ (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)
      (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega))).2.2.1
  have hstkWrite : ∀ off < 48, core0.memory.writable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true := fun off hoff => by
    rw [hrsp0, hmem0, Memory.write64_writable]
    exact (hg.stack _ (hInStack56 _ (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)
      (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega))).2.2.2
  have hfrStk : FramesDisjoint (frame :: m.returns) (core0.readReg .rsp - 48) 48 := by
    rw [hrsp0]
    refine disjoint_below (B := a.sp.toNat - 8) (fun frm hfrm i hi => ?_)
      (fun j hj => by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)
    rcases List.mem_cons.1 hfrm with rfl | hfrm
    · rw [hslot0, addr_toNat (by rw [hR8]; omega), hR8]; omega
    · obtain ⟨-, h⟩ := hm.slot htop hfrm hi; rcases h with h | h <;> omega
  have getRegArg : ∀ (i : Nat) (r : GPR) (v : Word),
      Lir.Conv.argRegs[i]? = some r → argVals[i]? = some v → m.core.readReg r = v := fun i r v hri hvi => by
    have hilt : i < args.length := by rw [← hlenV]; exact (List.getElem?_eq_some_iff.1 hvi).1
    have harg := conventionArgs_get hconvA hilt
    rw [argLoc_reg hri] at harg
    obtain ⟨v', hv', hrd⟩ := hgetV i _ harg
    have ev : v' = v := Option.some.inj (hv'.symm.trans hvi); subst ev
    have hres : Xl.reserved r = false := by
      have hrm : r ∈ Lir.Conv.argRegs := List.mem_of_getElem? hri
      simp only [Lir.Conv.argRegs, List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [Xl.read_reg hres] at hrd
    exact htop.agree.regsRel r hres v' hrd
  have hEntry : ExternCallEntry blob (addRange holes (a.sp - 8) 8) frame m.returns core0 s.mem m.core.memory argVals a.sp := {
    rsp := hrsp0
    spMod16 := hRmod
    spLow := by omega
    spHigh := by have := span.high; have := hg.top; omega
    slot := hslot0
    retVal := hretVal
    retHole := hretHole
    csSnap := hcs0
    memWrite := hmem0
    inside := htop.agree.inside
    holesFree := fun x hx => by
      rcases hx with h | ⟨i, hi, rfl⟩
      · exact hg.holesFree x h
      · exact hstk8 i hi
    stk56 := hstk56
    stkRead := hstkRead
    stkWrite := hstkWrite
    stkFrames := hfrStk
    retFramesStack := fun frm hfrm i hi => by
      obtain ⟨hin, -⟩ := hm.slot htop hfrm hi
      have hst := hg.stack _ hin
      exact ⟨hst.1, hst.2.1⟩
    regArg := fun i r v hri hvi => by
      have hmVal := getRegArg i r v hri hvi
      have hneRsp : r ≠ .rsp := by
        have hrm : r ∈ Lir.Conv.argRegs := List.mem_of_getElem? hri
        simp only [Lir.Conv.argRegs, List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine ⟨fun hno _ => ?_, fun _ hilt5 => ?_⟩
      · by_cases hr9 : r = .r9
        · subst hr9; rw [hr9No hno, hmVal]
        · rw [hregs0 r hneRsp hr9, hmVal]
      · have hne9 : r ≠ .r9 := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> (simp [Lir.Conv.argRegs] at hri; subst hri; decide)
        rw [hregs0 r hneRsp hne9, hmVal]
    r9ParPtr := hr9Yes
    parPtrWord := fun _ i v hvi => by
      have hilt : 7 + i < args.length := by rw [← hlenV]; exact (List.getElem?_eq_some_iff.1 hvi).1
      have harg := conventionArgs_get hconvA hilt
      rw [argLoc_out (by simp [Xl.nArgRegs, Lir.Conv.argRegs]),
          show 7 + i - Xl.nArgRegs = i from by simp [Xl.nArgRegs, Lir.Conv.argRegs]] at harg
      obtain ⟨v', hv', hrd⟩ := hgetV (7 + i) _ harg
      have ev : v' = v := Option.some.inj (hv'.symm.trans hvi); subst ev
      obtain ⟨mm, hmm, hmv⟩ := htop.agree.cells (.outArg i) rfl v' hrd
      obtain ⟨o, hco, rfl⟩ := cell_off hmm
      rw [hf.play] at hco
      cases hco with
      | outArg hi =>
          have hbd := hs.bounded
          have houtFit := hs.outArgsFit
          simp only [maxFrame, slack] at hbd
          have hnoPar : a.sp.toNat + 8 * (i + 1) < 2 ^ 64 := by
            have := span.high; have := hg.top; omega
          have hev : (rspAt (8 * i)).eval m.core = a.sp + UInt64.ofNat (8 * i) := by
            rw [rspAt_eval (by omega), htop.rsp]
          rw [hev] at hmv
          have hdata0 : ReadableData holes (a.sp + UInt64.ofNat (8 * i)) 8 := by
            rw [← hev]; exact htop.cellsData (.outArg i) rfl v' hrd _ hmm
          have hcore0Rd : core0.memory.read64 (a.sp + UInt64.ofNat (8 * i)) = v' := by
            rw [hmem0, ← hmv]
            apply Memory.readLittle_congr
            intro off hoff
            apply Memory.write64_bytes_outside
            intro j hj heq
            have h1 := congrArg UInt64.toNat heq
            have hw8 : Width.w64.bytes = 8 := rfl
            rw [UInt64.add_assoc, ← UInt64.ofNat_add, addr_toNat (by omega), addr_toNat (by rw [hR8]; omega), hR8] at h1
            omega
          have hparStack : ∀ off < 8, W.InStack (a.sp + UInt64.ofNat (8 * i + off)) := fun off hoff =>
            ⟨by rw [addr_toNat (by omega)]; have := span.low; omega,
             by rw [addr_toNat (by omega)]; have := span.high; omega⟩
          refine ⟨hnoPar, hcore0Rd, ?_, ?_, ?_⟩
          · intro off hoff
            rw [hmem0, Memory.write64_readable]
            exact (hg.stack _ (hparStack off hoff)).2.2.1
          · intro off hoff hh
            rcases hh with h | ⟨j, hj, heq⟩
            · exact hdata0 off hoff h
            · have h1 := congrArg UInt64.toNat heq
              rw [UInt64.add_assoc, ← UInt64.ofNat_add, addr_toNat (by omega), addr_toNat (by rw [hR8]; omega), hR8] at h1
              omega
          · intro off hoff
            have hst := hg.stack _ (hparStack off hoff)
            exact ⟨hst.1, hst.2.1⟩
  }
  -- Invoke the generic `SafeStepsExternContract` for `(blob, op)`
  obtain ⟨steps, holesF, coreF, hstepsK, hExit⟩ :=
    hcontract.2.2 S.cs (UInt32.ofNat blk) (addRange holes (a.sp - 8) 8) frame m.returns
      core0 s.mem m.core.memory mem1 argVals retVals a.sp hblkAt hexecK hEntry
  rw [hcont0] at hstepsK
  refine ⟨nCall + steps, holesF, _, hcallSteps.append hstepsK,
    extern_finish hm htop hpos hx hperms hExit.rsp (calleeSaved_trans hcsPres0 hExit.cs)
      (by rw [hExit.readable, hmem0]; rfl) (by rw [hExit.writable, hmem0]; rfl)
      hExit.holesSub hExit.inside hExit.bytesOut hExit.retReg⟩

end IxCC.Xv.Stacking.Proof
