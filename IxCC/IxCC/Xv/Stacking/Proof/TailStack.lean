import IxCC.Xv.Stacking.TailStack
import IxCC.Xv.Stacking.Proof.TailStep

/-!
# Soundness of arbitrary-arity (`> 7` arguments) stack tail calls

Proves `emitStackTailTransfer_sound`: executing `emitStackTailTransfer p`
(parallel-move-safe register and stack-argument transfer, followed by
`epilogue p.layout` and the direct `.tailCall p.target` jump) via checked
`Stream.SafeSteps`:
- restores `rsp` to the caller's entry stack pointer `rsp₀ = sp + p.layout.size`
  (preserving 16-byte stack alignment),
- restores all saved callee-saved registers from `[sp + saveOff]` and preserves
  unsaved callee-saved registers and `r15`,
- installs exact register arguments `0..6` (`argRegs`) and stack arguments
  `7..N-1` at `[rsp₀ + 8 + 8*k]`,
- preserves the return address `[rsp₀]` and all memory outside the callee's
  incoming stack-argument slots,
- keeps the active return stack `returns` unchanged (`O(1)` stack depth across
  arbitrary iterations, `emitStackTailTransfer_o1_stack_depth`), and
- emits strictly direct `jmp rel32` control flow (`emitStackTailTransfer_d20`).
-/

set_option autoImplicit false

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-! ## Location reading and offset invariants -/

/-- Read the 64-bit word currently held by a location in `core` relative to
`core.readReg .rsp`. -/
def readLoc (l : FrameLayout) (callerInArgs : Nat) (core : Core) : Loc → Word
  | .reg r => core.readReg r
  | c =>
      match cellOff? l callerInArgs c with
      | some o => core.memory.read64 (core.readReg .rsp + UInt64.ofNat o)
      | none => 0

theorem tailScratch_ne_cycleScratch : tailScratch ≠ tailCycleScratch := by decide
theorem tailScratch_ne_rsp : tailScratch ≠ .rsp := by decide
theorem tailScratch_ne_r15 : tailScratch ≠ .r15 := by decide
theorem tailCycleScratch_ne_rsp : tailCycleScratch ≠ .rsp := by decide
theorem tailCycleScratch_ne_r15 : tailCycleScratch ≠ .r15 := by decide

theorem argRegs_nodup : Lir.Conv.argRegs.Nodup := by decide

theorem argReg_ne_rsp {r : GPR} (h : r ∈ Lir.Conv.argRegs) : r ≠ .rsp := by
  intro e; subst e; simp [Lir.Conv.argRegs] at h

theorem argReg_ne_r15 {r : GPR} (h : r ∈ Lir.Conv.argRegs) : r ≠ .r15 := by
  intro e; subst e; simp [Lir.Conv.argRegs] at h

theorem argReg_ne_scratch {r : GPR} (h : r ∈ Lir.Conv.argRegs) : r ≠ tailScratch := by
  intro e; subst e; simp [Lir.Conv.argRegs, tailScratch] at h

theorem argReg_ne_cycleScratch {r : GPR} (h : r ∈ Lir.Conv.argRegs) : r ≠ tailCycleScratch := by
  intro e; subst e; simp [Lir.Conv.argRegs, tailCycleScratch] at h

theorem argReg_not_calleeSaved {r : GPR} (h : r ∈ Lir.Conv.argRegs) : r ∉ calleeSaved := by
  intro hs
  simp only [Lir.Conv.argRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved] at hs

theorem calleeSaved_ne_scratch {r : GPR} (h : r ∈ calleeSaved) : r ≠ tailScratch := by
  intro e; subst e; simp [calleeSaved, tailScratch] at h

theorem calleeSaved_ne_cycleScratch {r : GPR} (h : r ∈ calleeSaved) : r ≠ tailCycleScratch := by
  intro e; subst e; simp [calleeSaved, tailCycleScratch] at h

theorem calleeSaved_ne_rsp {r : GPR} (h : r ∈ calleeSaved) : r ≠ .rsp := by
  intro e; subst e; simp [calleeSaved] at h

theorem saved_subset_calleeSaved {l : FrameLayout} {a : Facts} (hs : l.Sound a) {r : GPR}
    (hr : r ∈ l.saved) : r ∈ calleeSaved := by
  have := (hs.savesExact r).1 hr
  simp only [saves, List.mem_filter] at this
  exact this.1

theorem paramLoc_inj {i j : Nat} (h : Xl.paramLoc i = Xl.paramLoc j) : i = j := by
  unfold Xl.paramLoc at h
  cases hi : Lir.Conv.argRegs[i]? with
  | some ri =>
      cases hj : Lir.Conv.argRegs[j]? with
      | some rj =>
          simp only [hi, hj, Loc.reg.injEq] at h
          subst h
          exact nodup_getElem?_inj argRegs_nodup hi hj
      | none => simp [hi, hj] at h
  | none =>
      cases hj : Lir.Conv.argRegs[j]? with
      | some rj => simp [hi, hj] at h
      | none =>
          simp only [hi, hj, Loc.inArg.injEq] at h
          have hni : Xl.nArgRegs ≤ i := by
            have := List.getElem?_eq_none_iff.1 hi
            simpa [Xl.nArgRegs] using this
          have hnj : Xl.nArgRegs ≤ j := by
            have := List.getElem?_eq_none_iff.1 hj
            simpa [Xl.nArgRegs] using this
          omega

theorem paramLoc_mem_reg {i : Nat} {r : GPR} (h : Xl.paramLoc i = .reg r) :
    r ∈ Lir.Conv.argRegs := by
  unfold Xl.paramLoc at h
  cases hi : Lir.Conv.argRegs[i]? with
  | some ri =>
      simp only [hi, Loc.reg.injEq] at h
      subst h
      exact List.mem_of_getElem? hi
  | none => simp [hi] at h

theorem paramLoc_inArg_eq {k : Nat} : Xl.paramLoc (Xl.nArgRegs + k) = .inArg k := by
  unfold Xl.paramLoc
  have hnone : Lir.Conv.argRegs[Xl.nArgRegs + k]? = none :=
    List.getElem?_eq_none (by simp [Xl.nArgRegs])
  simp [hnone]

theorem paramLoc_reg_of_getElem? {i : Nat} {r : GPR} (h : Lir.Conv.argRegs[i]? = some r) :
    Xl.paramLoc i = .reg r := by
  simp [Xl.paramLoc, h]

theorem paramLoc_inArg_lt {i j n : Nat} (hi : i < n) (h : Xl.paramLoc i = .inArg j) :
    j < n - Xl.nArgRegs := by
  unfold Xl.paramLoc at h
  cases hg : Lir.Conv.argRegs[i]? with
  | some _ => simp [hg] at h
  | none =>
      simp only [hg, Loc.inArg.injEq] at h
      have hge : Xl.nArgRegs ≤ i := by
        have := List.getElem?_eq_none_iff.1 hg
        simpa [Xl.nArgRegs] using this
      omega

theorem cellOff?_cellAt {l : FrameLayout} {callerInArgs : Nat} {c : Loc} {o : Nat}
    (h : cellOff? l callerInArgs c = some o) : CellAt l callerInArgs c o := by
  cases c with
  | reg r => simp [cellOff?] at h
  | slot i =>
      simp only [cellOff?] at h
      exact .slot h
  | outArg i =>
      simp only [cellOff?] at h
      split at h
      · rename_i hi
        cases h
        exact .outArg hi
      · cases h
  | inArg i =>
      simp only [cellOff?] at h
      split at h
      · rename_i hi
        cases h
        exact .inArg hi
      · cases h

theorem cellOff?_range {l : FrameLayout} {a : Facts} (hs : l.Sound a) {callerInArgs : Nat}
    {c : Loc} {o : Nat} (h : cellOff? l callerInArgs c = some o) :
    o % 8 = 0 ∧ o + 8 ≤ l.size + 8 + 8 * callerInArgs ∧ (o + 8 ≤ l.size ∨ l.size + 8 ≤ o) :=
  (cellOff?_cellAt h).range hs

theorem cellOff?_inArg {l : FrameLayout} {callerInArgs j : Nat} (hj : j < callerInArgs) :
    cellOff? l callerInArgs (.inArg j) = some (inArgOff l j) := by
  simp [cellOff?, hj]

theorem inArg_apart_cell {l : FrameLayout} {a : Facts} (hs : l.Sound a) {callerInArgs j : Nat}
    (hj : j < callerInArgs) {c : Loc} {o : Nat} (hc : cellOff? l callerInArgs c = some o)
    (hne : c ≠ .inArg j) :
    inArgOff l j + 8 ≤ o ∨ o + 8 ≤ inArgOff l j := by
  have h1 : CellAt l callerInArgs (.inArg j) (inArgOff l j) := .inArg hj
  have h2 : CellAt l callerInArgs c o := cellOff?_cellAt hc
  exact h1.apart hs h2 (Ne.symm hne)

theorem inArg_apart_save {l : FrameLayout} {a : Facts} (hs : l.Sound a) {r : GPR} {o j : Nat}
    (hro : (r, o) ∈ l.saveOff) : o + 8 ≤ inArgOff l j := by
  have := (save_range hs hro).2.2
  unfold inArgOff
  omega

theorem inArg_apart_ret {l : FrameLayout} {j : Nat} : l.size + 8 ≤ inArgOff l j := by
  unfold inArgOff
  omega

/-! ## Extracting facts from `checkStackTailTransfer` -/

/-- Decoded consequences of `checkStackTailTransfer a p = true`. -/
structure CheckSpec (a : Facts) (p : StackTailPlan) : Prop where
  layoutOk : p.layout.check a = true
  sound : p.layout.Sound a
  inArgsEq : p.callerInArgs = a.inArgs
  fits : p.calleeInArgs ≤ p.callerInArgs
  dispBound : p.layout.size + 8 + 8 * p.callerInArgs < 2 ^ 31
  sourcesOk : ∀ src ∈ p.args, sourceValid p.layout p.callerInArgs src = true

theorem checkStackTailTransfer_spec {a : Facts} {p : StackTailPlan}
    (h : checkStackTailTransfer a p = true) : CheckSpec a p := by
  simp only [checkStackTailTransfer, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hl, hin⟩, hfit⟩, hdisp⟩, hsrc⟩ := h
  exact ⟨hl, FrameLayout.check_sound hl, hin, hfit, hdisp, hsrc⟩

/-! ## Valid destinations and sources for parallel moves -/

/-- Valid single-move target: either a non-reserved GPR other than `tailScratch`
(covering `argRegs` and `tailCycleScratch`) or an incoming stack argument `< calleeInArgs`. -/
def ValidDst (calleeInArgs : Nat) : Loc → Prop
  | .reg r => r ≠ .rsp ∧ r ≠ .r15 ∧ r ≠ tailScratch
  | .inArg j => j < calleeInArgs
  | _ => False

/-- Strict tail-call destination: an argument register or an incoming stack argument `< calleeInArgs`. -/
def IsTailDst (calleeInArgs : Nat) : Loc → Prop
  | .reg r => r ∈ Lir.Conv.argRegs
  | .inArg j => j < calleeInArgs
  | _ => False

/-- Valid move source: a non-reserved GPR other than `tailScratch`, or an in-bounds frame cell. -/
def ValidSrc (l : FrameLayout) (callerInArgs : Nat) : Loc → Prop
  | .reg r => r ≠ .rsp ∧ r ≠ .r15 ∧ r ≠ tailScratch
  | c => ∃ o, cellOff? l callerInArgs c = some o

theorem IsTailDst.validDst {calleeInArgs : Nat} {d : Loc} (h : IsTailDst calleeInArgs d) :
    ValidDst calleeInArgs d := by
  cases d with
  | reg r => exact ⟨argReg_ne_rsp h, argReg_ne_r15 h, argReg_ne_scratch h⟩
  | inArg j => exact h
  | slot _ | outArg _ => exact False.elim h

theorem IsTailDst.validSrc {l : FrameLayout} {calleeInArgs callerInArgs : Nat}
    (hfit : calleeInArgs ≤ callerInArgs) {d : Loc} (h : IsTailDst calleeInArgs d) :
    ValidSrc l callerInArgs d := by
  cases d with
  | reg r => exact ⟨argReg_ne_rsp h, argReg_ne_r15 h, argReg_ne_scratch h⟩
  | inArg j => exact ⟨inArgOff l j, cellOff?_inArg (Nat.lt_of_lt_of_le h hfit)⟩
  | slot _ | outArg _ => exact False.elim h

theorem IsTailDst.ne_scratch {calleeInArgs : Nat} {d : Loc} (h : IsTailDst calleeInArgs d) :
    d ≠ .reg tailScratch := by
  cases d with
  | reg r => intro e; cases e; exact argReg_ne_scratch h rfl
  | inArg _ => intro e; cases e
  | slot _ | outArg _ => exact False.elim h

theorem IsTailDst.ne_cycleScratch {calleeInArgs : Nat} {d : Loc} (h : IsTailDst calleeInArgs d) :
    d ≠ .reg tailCycleScratch := by
  cases d with
  | reg r => intro e; cases e; exact argReg_ne_cycleScratch h rfl
  | inArg _ => intro e; cases e
  | slot _ | outArg _ => exact False.elim h

theorem sourceValid_spec {l : FrameLayout} {callerInArgs : Nat} {s : Loc}
    (h : sourceValid l callerInArgs s = true) : ValidSrc l callerInArgs s := by
  cases s with
  | reg r =>
      simp only [sourceValid, Bool.and_eq_true, Bool.not_eq_true', Xl.reserved, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, bne_iff_ne, ne_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
  | slot i | outArg i | inArg i =>
      simp only [sourceValid, Option.isSome_iff_exists] at h
      exact h

/-! ## Single-move execution (`emitSingleMove_steps`) -/

private theorem emitSingleMove_reg_cell {l : FrameLayout} {callerInArgs os : Nat}
    {d : GPR} {src : Loc} (hos : cellOff? l callerInArgs src = some os) :
    emitSingleMove l callerInArgs (.reg d) src =
      [.op { mn := .mov, w := .w64, form := .RM } [.reg d, .mem (rspAt os).normalize]] := by
  cases src with
  | reg _ => simp [cellOff?] at hos
  | slot _ | outArg _ | inArg _ =>
      simp [emitSingleMove, hos, Instr.load]

private theorem emitSingleMove_cell_cell {l : FrameLayout} {callerInArgs j os : Nat}
    {src : Loc} (hne : Loc.inArg j ≠ src) (hj : j < callerInArgs)
    (hos : cellOff? l callerInArgs src = some os) :
    emitSingleMove l callerInArgs (.inArg j) src =
      [.op { mn := .mov, w := .w64, form := .RM } [.reg tailScratch, .mem (rspAt os).normalize]] ++
      [.op { mn := .mov, w := .w64, form := .MR } [.mem (rspAt (inArgOff l j)).normalize, .reg tailScratch]] := by
  have hbeq : (Loc.inArg j == src) = false := beq_false_of_ne hne
  have hod : cellOff? l callerInArgs (.inArg j) = some (inArgOff l j) := cellOff?_inArg hj
  cases src with
  | reg _ => simp [cellOff?] at hos
  | slot _ | outArg _ | inArg _ =>
      simp [emitSingleMove, hbeq, hos, hod, Instr.load, Instr.store]

/-- Executing `emitSingleMove l callerInArgs dst src` via checked `SafeSteps`:
updates `dst` to hold the pre-move value of `src`, keeps `rsp` fixed, changes at most
`dst` and `tailScratch` (for mem-to-mem moves), preserves all bytes outside `dst`'s cell,
and clears `dst`'s cell from `holes` when `dst` is a stack cell. -/
theorem emitSingleMove_steps {cs : Checked} {block : BlockId} {off : Nat}
    {l : FrameLayout} {a : Facts} (hs : l.Sound a) {callerInArgs calleeInArgs : Nat}
    (hfit : calleeInArgs ≤ callerInArgs)
    (hdisp : l.size + 8 + 8 * callerInArgs < 2 ^ 31)
    {returns : List ReturnFrame} {holes : Holes} {core : Core} {sp : Word}
    (hrsp : core.readReg .rsp = sp)
    {dst src : Loc} (hdst : ValidDst calleeInArgs dst) (hsrc : ValidSrc l callerInArgs src)
    (hseg : Straight.Segment cs block off (emitSingleMove l callerInArgs dst src))
    (hfits : off + (emitSingleMove l callerInArgs dst src).length < UInt32.size)
    (hrd : ∀ o, cellOff? l callerInArgs src = some o →
      (∀ i < 8, core.memory.readable (sp + UInt64.ofNat o + UInt64.ofNat i) = true) ∧
      ReadableData holes (sp + UInt64.ofNat o) 8)
    (hwr : ∀ j, dst = .inArg j →
      (∀ i < 8, core.memory.writable (sp + UInt64.ofNat (inArgOff l j) + UInt64.ofNat i) = true) ∧
      FramesDisjoint returns (sp + UInt64.ofNat (inArgOff l j)) 8) :
    ∃ core' holes',
      SafeSteps Runtime.rejecting cs (emitSingleMove l callerInArgs dst src).length holes
        (inFrame core block off returns) holes'
        (inFrame core' block (off + (emitSingleMove l callerInArgs dst src).length) returns) ∧
      core'.readReg .rsp = sp ∧
      core'.memory.readable = core.memory.readable ∧
      core'.memory.writable = core.memory.writable ∧
      (∀ x, holes' x → holes x) ∧
      readLoc l callerInArgs core' dst = readLoc l callerInArgs core src ∧
      (∀ r, Loc.reg r ≠ dst → r ≠ tailScratch → core'.readReg r = core.readReg r) ∧
      (∀ x, (∀ j, dst = .inArg j → ∀ i < 8, x ≠ sp + UInt64.ofNat (inArgOff l j) + UInt64.ofNat i) →
        core'.memory.bytes x = core.memory.bytes x) ∧
      (∀ j, dst = .inArg j → ReadableData holes' (sp + UInt64.ofNat (inArgOff l j)) 8) := by
  by_cases heq : dst = src
  · subst heq
    have hempty : emitSingleMove l callerInArgs dst dst = [] := by simp [emitSingleMove]
    rw [hempty]
    refine ⟨core, holes, by simpa using SafeSteps.refl holes (inFrame core block off returns),
      hrsp, rfl, rfl, fun _ h => h, rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro j hj
    subst hj
    have hcell : cellOff? l callerInArgs (.inArg j) = some (inArgOff l j) :=
      cellOff?_inArg (Nat.lt_of_lt_of_le hdst hfit)
    exact (hrd (inArgOff l j) hcell).2
  · have hbeq : (dst == src) = false := beq_false_of_ne heq
    cases dst with
    | slot _ | outArg _ => exact False.elim hdst
    | reg d =>
        obtain ⟨hd_rsp, -, -⟩ := hdst
        cases src with
        | reg s =>
            have hemit : emitSingleMove l callerInArgs (.reg d) (.reg s) =
                [.op { mn := .mov, w := .w64, form := .MR } [.reg d, .reg s]] := by
              simp [emitSingleMove, hbeq, Instr.mov]
            rw [hemit] at hseg hfits ⊢
            obtain ⟨fl, hex⟩ := movRR_exec d s core
            have hfoot := movRR_foot d s core
            have hsafe : OperationSafe holes returns
                (.op { mn := .mov, w := .w64, form := .MR } [.reg d, .reg s]) core := by
              refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
              · simp [Stream.operationReads, hfoot.1] at hacc
              · simp [Stream.operationWrites, hfoot.2] at hacc
            have hone := hseg.safe_op hfits Runtime.rejecting hsafe hex
            have hkeep : Stream.nextHoles holes
                (.op { mn := .mov, w := .w64, form := .MR } [.reg d, .reg s]) core = holes := by
              simp [Stream.nextHoles, Stream.operationWrites, hfoot.2, Stream.clearAccesses]
            rw [hkeep] at hone
            refine ⟨core.setReg d (core.readReg s), holes, hone, ?_, rfl, rfl, fun _ h => h, ?_, ?_,
              fun _ _ => rfl, fun _ h => by cases h⟩
            · simp [Validate.readReg_setReg, Ne.symm hd_rsp, hrsp]
            · simp [readLoc, Validate.readReg_setReg]
            · intro r hr _
              have hrd' : r ≠ d := fun e => hr (by rw [e])
              simp [Validate.readReg_setReg, hrd']
        | slot i | outArg i | inArg i =>
            obtain ⟨os, hos⟩ := hsrc
            rw [emitSingleMove_reg_cell hos] at hseg hfits ⊢
            have hos_range := cellOff?_range hs hos
            have hev : (rspAt os).eval core = sp + UInt64.ofNat os := by
              rw [rspAt_eval (by omega), hrsp]
            obtain ⟨hread, hdata⟩ := hrd os hos
            have hrd' : core.memory.read? .w64 ((rspAt os).eval core) =
                .ok (core.memory.read64 (sp + UInt64.ofNat os)) := by
              rw [hev]
              have h := (rangeAllowed_iff core.memory.readable (sp + UInt64.ofNat os) 8).2 hread
              simp [Memory.read?, w64_bytes, h, Memory.read64]
            obtain ⟨fl, hex⟩ := load64_exec d (rspAt os) core hrd'
            have hfoot := load64_foot d (rspAt os) core
            have hsafe : OperationSafe holes returns
                (.op { mn := .mov, w := .w64, form := .RM } [.reg d, .mem (rspAt os).normalize]) core := by
              refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
              · simp only [Stream.operationReads, hfoot.1, List.mem_singleton] at hacc
                subst hacc; rw [hev]; exact hdata
              · simp [Stream.operationWrites, hfoot.2] at hacc
            have hone := hseg.safe_op hfits Runtime.rejecting hsafe hex
            have hkeep : Stream.nextHoles holes
                (.op { mn := .mov, w := .w64, form := .RM } [.reg d, .mem (rspAt os).normalize]) core = holes := by
              simp [Stream.nextHoles, Stream.operationWrites, hfoot.2, Stream.clearAccesses]
            rw [hkeep] at hone
            refine ⟨core.setReg d (core.memory.read64 (sp + UInt64.ofNat os)), holes, hone, ?_, rfl, rfl,
              fun _ h => h, ?_, ?_, fun _ _ => rfl, fun _ h => by cases h⟩
            · simp [Validate.readReg_setReg, Ne.symm hd_rsp, hrsp]
            · simp [readLoc, hos, hrsp, Validate.readReg_setReg]
            · intro r hr _
              have hrd' : r ≠ d := fun e => hr (by rw [e])
              simp [Validate.readReg_setReg, hrd']
    | inArg j =>
        have hj : j < calleeInArgs := hdst
        have hjc : j < callerInArgs := Nat.lt_of_lt_of_le hj hfit
        have hod : cellOff? l callerInArgs (.inArg j) = some (inArgOff l j) := cellOff?_inArg hjc
        have hod_lt : inArgOff l j < 2 ^ 31 := by unfold inArgOff; omega
        obtain ⟨hwrite, hdis⟩ := hwr j rfl
        cases src with
        | reg s =>
            have hemit : emitSingleMove l callerInArgs (.inArg j) (.reg s) =
                [.op { mn := .mov, w := .w64, form := .MR } [.mem (rspAt (inArgOff l j)).normalize, .reg s]] := by
              simp [emitSingleMove, hbeq, hod, Instr.store]
            rw [hemit] at hseg hfits ⊢
            have hev : (rspAt (inArgOff l j)).eval core = sp + UInt64.ofNat (inArgOff l j) := by
              rw [rspAt_eval hod_lt, hrsp]
            have hwr' : core.memory.write? .w64 ((rspAt (inArgOff l j)).eval core) (core.readReg s) =
                .ok (core.memory.write .w64 (sp + UInt64.ofNat (inArgOff l j)) (core.readReg s)) := by
              rw [hev]
              have h := (rangeAllowed_iff core.memory.writable (sp + UInt64.ofNat (inArgOff l j)) 8).2 hwrite
              simp [Memory.write?, w64_bytes, h]
            obtain ⟨fl, hex⟩ := store64_exec (rspAt (inArgOff l j)) s core hwr'
            have hfoot := store64_foot (rspAt (inArgOff l j)) s core
            have hsafe : OperationSafe holes returns
                (.op { mn := .mov, w := .w64, form := .MR } [.mem (rspAt (inArgOff l j)).normalize, .reg s]) core := by
              refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
              · simp [Stream.operationReads, hfoot.1] at hacc
              · simp only [Stream.operationWrites, hfoot.2, List.mem_singleton] at hacc
                subst hacc; rw [hev]; exact hdis
            have hone := hseg.safe_op hfits Runtime.rejecting hsafe hex
            have hnext : Stream.nextHoles holes
                (.op { mn := .mov, w := .w64, form := .MR } [.mem (rspAt (inArgOff l j)).normalize, .reg s]) core =
                clearRange holes (sp + UInt64.ofNat (inArgOff l j)) 8 := by
              simp [Stream.nextHoles, Stream.operationWrites, hfoot.2, Stream.clearAccesses, hev]
            rw [hnext] at hone
            let mem' : Memory := core.memory.write .w64 (sp + UInt64.ofNat (inArgOff l j)) (core.readReg s)
            refine ⟨{ core with memory := mem' },
              clearRange holes (sp + UInt64.ofNat (inArgOff l j)) 8, hone,
              hrsp, by simp [mem'], by simp [mem'], fun x hx => hx.1, ?_, fun _ _ _ => rfl, ?_, ?_⟩
            · simp only [readLoc, hod]
              show mem'.read64 (core.readReg .rsp + UInt64.ofNat (inArgOff l j)) = core.readReg s
              rw [hrsp]
              exact Memory.read64_write64 _ _ _
            · intro x hx
              exact Memory.writeLittle_bytes_outside _ _ _ _ _ fun i hi => hx j rfl i hi
            · intro j' hj' i hi hx
              cases hj'
              exact hx.2 ⟨i, hi, rfl⟩
        | slot i | outArg i | inArg i =>
            obtain ⟨os, hos⟩ := hsrc
            rw [emitSingleMove_cell_cell heq hjc hos] at hseg hfits ⊢
            have hos_range := cellOff?_range hs hos
            have hev1 : (rspAt os).eval core = sp + UInt64.ofNat os := by
              rw [rspAt_eval (by omega), hrsp]
            obtain ⟨hread, hdata⟩ := hrd os hos
            have hrd1 : core.memory.read? .w64 ((rspAt os).eval core) =
                .ok (core.memory.read64 (sp + UInt64.ofNat os)) := by
              rw [hev1]
              have h := (rangeAllowed_iff core.memory.readable (sp + UInt64.ofNat os) 8).2 hread
              simp [Memory.read?, w64_bytes, h, Memory.read64]
            obtain ⟨fl1, hex1⟩ := load64_exec tailScratch (rspAt os) core hrd1
            have hfoot1 := load64_foot tailScratch (rspAt os) core
            have hsafe1 : OperationSafe holes returns
                (.op { mn := .mov, w := .w64, form := .RM } [.reg tailScratch, .mem (rspAt os).normalize]) core := by
              refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
              · simp only [Stream.operationReads, hfoot1.1, List.mem_singleton] at hacc
                subst hacc; rw [hev1]; exact hdata
              · simp [Stream.operationWrites, hfoot1.2] at hacc
            have hone := hseg.left.safe_op (by simp at hfits; omega) Runtime.rejecting hsafe1 hex1
            have hkeep1 : Stream.nextHoles holes
                (.op { mn := .mov, w := .w64, form := .RM } [.reg tailScratch, .mem (rspAt os).normalize]) core =
                holes := by
              simp [Stream.nextHoles, Stream.operationWrites, hfoot1.2, Stream.clearAccesses]
            rw [hkeep1] at hone
            let core₁ : Core := core.setReg tailScratch (core.memory.read64 (sp + UInt64.ofNat os))
            have hrsp₁ : core₁.readReg .rsp = sp := by
              simp [core₁, Validate.readReg_setReg, Ne.symm tailScratch_ne_rsp, hrsp]
            have htmp₁ : core₁.readReg tailScratch = core.memory.read64 (sp + UInt64.ofNat os) := by
              simp [core₁, Validate.readReg_setReg]
            have hev2 : (rspAt (inArgOff l j)).eval core₁ = sp + UInt64.ofNat (inArgOff l j) := by
              rw [rspAt_eval hod_lt, hrsp₁]
            let mem' : Memory :=
              core.memory.write .w64 (sp + UInt64.ofNat (inArgOff l j)) (core.memory.read64 (sp + UInt64.ofNat os))
            have hwr2 : core₁.memory.write? .w64 ((rspAt (inArgOff l j)).eval core₁) (core₁.readReg tailScratch) =
                .ok mem' := by
              rw [hev2, htmp₁]
              have h := (rangeAllowed_iff core.memory.writable (sp + UInt64.ofNat (inArgOff l j)) 8).2 hwrite
              simp [core₁, Core.setReg, mem', Memory.write?, w64_bytes, h]
            obtain ⟨fl2, hex2⟩ := store64_exec (rspAt (inArgOff l j)) tailScratch core₁ hwr2
            have hfoot2 := store64_foot (rspAt (inArgOff l j)) tailScratch core₁
            have hsafe2 : OperationSafe holes returns
                (.op { mn := .mov, w := .w64, form := .MR } [.mem (rspAt (inArgOff l j)).normalize, .reg tailScratch])
                core₁ := by
              refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
              · simp [Stream.operationReads, hfoot2.1] at hacc
              · simp only [Stream.operationWrites, hfoot2.2, List.mem_singleton] at hacc
                subst hacc; rw [hev2]; exact hdis
            have htwo := hseg.right.safe_op (by simp at hfits ⊢; omega) Runtime.rejecting hsafe2 hex2
            have hnext2 : Stream.nextHoles holes
                (.op { mn := .mov, w := .w64, form := .MR } [.mem (rspAt (inArgOff l j)).normalize, .reg tailScratch])
                core₁ = clearRange holes (sp + UInt64.ofNat (inArgOff l j)) 8 := by
              simp [Stream.nextHoles, Stream.operationWrites, hfoot2.2, Stream.clearAccesses, hev2]
            rw [hnext2] at htwo
            refine ⟨{ core₁ with memory := mem' },
              clearRange holes (sp + UInt64.ofNat (inArgOff l j)) 8, ?_, hrsp₁,
              by simp [mem'], by simp [mem'], fun x hx => hx.1, ?_, ?_, ?_, ?_⟩
            · have := hone.append htwo
              simpa [List.length_append, Nat.add_assoc] using this
            · simp only [readLoc, hod, hos]
              show mem'.read64 (core₁.readReg .rsp + UInt64.ofNat (inArgOff l j)) =
                core.memory.read64 (core.readReg .rsp + UInt64.ofNat os)
              rw [hrsp₁, hrsp]
              exact Memory.read64_write64 _ _ _
            · intro r _ hrsc
              show core₁.readReg r = core.readReg r
              simp [core₁, Validate.readReg_setReg, hrsc]
            · intro x hx
              exact Memory.writeLittle_bytes_outside _ _ _ _ _ fun i hi => hx j rfl i hi
            · intro j' hj' i hi hx
              cases hj'
              exact hx.2 ⟨i, hi, rfl⟩

/-- Any location distinct from `dst` and `tailScratch` keeps its exact `readLoc` value
after a single move. -/
theorem readLoc_preserved_of_single {l : FrameLayout} {a : Facts} (hs : l.Sound a)
    {callerInArgs : Nat} {sp : Word} {core core' : Core}
    (hrsp : core.readReg .rsp = sp) (hrsp' : core'.readReg .rsp = sp)
    (hnoWrap : sp.toNat + l.size + 8 + 8 * callerInArgs ≤ 2 ^ 64)
    {dst : Loc} (hdstIn : ∀ j, dst = .inArg j → j < callerInArgs)
    (hregs : ∀ r, Loc.reg r ≠ dst → r ≠ tailScratch → core'.readReg r = core.readReg r)
    (hbytes : ∀ x, (∀ j, dst = .inArg j → ∀ i < 8, x ≠ sp + UInt64.ofNat (inArgOff l j) + UInt64.ofNat i) →
      core'.memory.bytes x = core.memory.bytes x)
    {loc : Loc} (hne : loc ≠ dst) (hnsc : loc ≠ .reg tailScratch) :
    readLoc l callerInArgs core' loc = readLoc l callerInArgs core loc := by
  cases loc with
  | reg r =>
      simp only [readLoc]
      exact hregs r hne (fun e => hnsc (by rw [e]))
  | slot i | outArg i | inArg i =>
      simp only [readLoc]
      cases hc : cellOff? l callerInArgs _ with
      | none => rfl
      | some o =>
          rw [hrsp, hrsp']
          apply read64_congr
          intro k hk
          apply hbytes
          intro j hdj i' hi'
          have hjc : j < callerInArgs := hdstIn j hdj
          have hsep := inArg_apart_cell hs hjc hc (by rw [← hdj]; exact hne)
          have hor := (cellOff?_range hs hc).2.1
          have hjo : inArgOff l j + 8 ≤ l.size + 8 + 8 * callerInArgs := by
            unfold inArgOff; omega
          exact Ne.symm (ranges_apart (by omega) (by omega) hsep i' hi' k hk)

/-! ## Pigeonhole and `pickReadyMove` properties -/

/-- Finite-list pigeonhole: if `D` has no duplicates, `D.length = S.length`, and every
element of `D` appears in `S`, then every element of `S` appears in `D`. -/
theorem mem_of_nodup_subset_same_len {α : Type} [DecidableEq α] :
    ∀ {D S : List α}, D.Nodup → D.length = S.length → (∀ x ∈ D, x ∈ S) → ∀ s ∈ S, s ∈ D
  | [], [], _, _, _, s, hs => by simp at hs
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | a :: D', S, hnd, hlen, hsub, s, hs => by
      by_cases hsa : s = a
      · simp [hsa]
      · have haS : a ∈ S := hsub a (by simp)
        have hnd' := List.nodup_cons.1 hnd
        have hsE : s ∈ S.erase a := (List.mem_erase_of_ne hsa).2 hs
        have hlen' : D'.length = (S.erase a).length := by
          rw [List.length_erase_of_mem haS]
          simp only [List.length_cons] at hlen
          omega
        have hsub' : ∀ x ∈ D', x ∈ S.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h => hnd'.1 (by subst h; exact hx))).2 (hsub x (by simp [hx]))
        exact List.mem_cons_of_mem a (mem_of_nodup_subset_same_len hnd'.2 hlen' hsub' s hsE)

theorem pickReadyMove_some {all : List (Loc × Loc)} :
    ∀ {xs : List (Loc × Loc)} {m : Loc × Loc} {rest : List (Loc × Loc)},
      pickReadyMove all xs = some (m, rest) →
      m ∈ xs ∧ (∀ p ∈ all, p.2 ≠ m.1) ∧ rest.length + 1 = xs.length ∧
      (∀ p, p ∈ xs ↔ p = m ∨ p ∈ rest) ∧
      ((xs.map Prod.fst).Nodup → m.1 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup)
  | [], _, _, h => by simp [pickReadyMove] at h
  | (d, s) :: tail, m, rest, h => by
      simp only [pickReadyMove] at h
      split at h
      · rename_i hready
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.not_eq_true', List.any_eq_false] at hready
        refine ⟨by simp, fun p hp heq => hready p hp (beq_iff_eq.2 heq), by simp, fun p => by simp, fun hnd => ?_⟩
        exact List.nodup_cons.1 hnd
      · cases hrec : pickReadyMove all tail with
        | none => simp [hrec] at h
        | some pr =>
            obtain ⟨picked, rest'⟩ := pr
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hmem, hnotSrc, hlen, hiff, hndF⟩ := pickReadyMove_some hrec
            refine ⟨List.mem_cons_of_mem _ hmem, hnotSrc, by simp; omega, fun p => ?_, fun hnd => ?_⟩
            · simp only [List.mem_cons]
              constructor
              · rintro (rfl | ht)
                · exact .inr (.inl rfl)
                · rcases (hiff p).1 ht with rfl | hr
                  · exact .inl rfl
                  · exact .inr (.inr hr)
              · rintro (rfl | rfl | hr)
                · exact .inr hmem
                · exact .inl rfl
                · exact .inr ((hiff p).2 (.inr hr))
            · have hnd' := List.nodup_cons.1 hnd
              obtain ⟨hpNot, hrestNd⟩ := hndF hnd'.2
              refine ⟨?_, List.nodup_cons.2 ⟨?_, hrestNd⟩⟩
              · simp only [List.map_cons, List.mem_cons, not_or]
                refine ⟨?_, hpNot⟩
                intro heq
                exact hnd'.1 (heq ▸ List.mem_map.2 ⟨picked, hmem, rfl⟩)
              · intro hdIn
                obtain ⟨q, hq, hqd⟩ := List.mem_map.1 hdIn
                exact hnd'.1 (List.mem_map.2 ⟨q, (hiff q).2 (.inr hq), hqd⟩)

theorem pickReadyMove_none {all : List (Loc × Loc)} :
    ∀ {xs : List (Loc × Loc)}, pickReadyMove all xs = none →
      ∀ p ∈ xs, p.1 ∈ all.map Prod.snd
  | [], _, _, h => by simp at h
  | (d, s) :: tail, h, p, hp => by
      simp only [pickReadyMove] at h
      split at h
      · simp at h
      · rename_i hnotReady
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at hnotReady
        cases hrec : pickReadyMove all tail with
        | some pr => simp [hrec] at h
        | none =>
            rcases List.mem_cons.1 hp with rfl | hp'
            · obtain ⟨q, hq, hqd⟩ := hnotReady
              exact List.mem_map.2 ⟨q, hq, hqd⟩
            · exact pickReadyMove_none hrec p hp'

/-- When `pickReadyMove P P = none` and destinations are distinct, every source in `P`
is also a destination in `P`, so `tailCycleScratch` cannot appear as a source. -/
theorem no_ready_srcs_subset_dsts {P : List (Loc × Loc)} (hnd : (P.map Prod.fst).Nodup)
    (hnone : pickReadyMove P P = none) :
    (∀ p ∈ P, p.1 ∈ P.map Prod.snd) ∧ (∀ s ∈ P.map Prod.snd, s ∈ P.map Prod.fst) := by
  have hall : ∀ p ∈ P, p.1 ∈ P.map Prod.snd := pickReadyMove_none hnone
  refine ⟨hall, mem_of_nodup_subset_same_len hnd (by simp) ?_⟩
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact hall p hp

/-! ## Parallel-move scheduler soundness (`scheduleParallelMoves_steps`) -/

/-- Executing `scheduleParallelMoves l callerInArgs fuel pending` via checked `SafeSteps`:
installs the exact parallel-move semantics `readLoc core' d = readLoc core s` for every
`(d, s) ∈ pending`, keeps `rsp` fixed, preserves non-destination registers (other than
the two scratches) and all memory outside the written `inArg` cells, and clears written
`inArg` cells from `holes`. -/
theorem scheduleParallelMoves_steps {cs : Checked} {block : BlockId}
    {l : FrameLayout} {a : Facts} (hs : l.Sound a) {callerInArgs calleeInArgs : Nat}
    (hfit : calleeInArgs ≤ callerInArgs)
    (hdisp : l.size + 8 + 8 * callerInArgs < 2 ^ 31)
    {returns : List ReturnFrame} {sp : Word}
    (hnoWrap : sp.toNat + l.size + 8 + 8 * callerInArgs ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (pending : List (Loc × Loc)) {off : Nat} {holes : Holes} {core : Core},
      pending.length ≤ fuel →
      (pending.map Prod.fst).Nodup →
      (∀ p ∈ pending, p.1 ≠ p.2) →
      (∀ p ∈ pending, IsTailDst calleeInArgs p.1) →
      (∀ p ∈ pending, ValidSrc l callerInArgs p.2) →
      core.readReg .rsp = sp →
      Straight.Segment cs block off (scheduleParallelMoves l callerInArgs fuel pending) →
      off + (scheduleParallelMoves l callerInArgs fuel pending).length < UInt32.size →
      (∀ p ∈ pending, ∀ o, cellOff? l callerInArgs p.2 = some o →
        (∀ i < 8, core.memory.readable (sp + UInt64.ofNat o + UInt64.ofNat i) = true) ∧
        ReadableData holes (sp + UInt64.ofNat o) 8) →
      (∀ j, Loc.inArg j ∈ pending.map Prod.fst →
        (∀ i < 8, core.memory.writable (sp + UInt64.ofNat (inArgOff l j) + UInt64.ofNat i) = true) ∧
        FramesDisjoint returns (sp + UInt64.ofNat (inArgOff l j)) 8) →
      ∃ core' holes',
        SafeSteps Runtime.rejecting cs (scheduleParallelMoves l callerInArgs fuel pending).length holes
          (inFrame core block off returns) holes'
          (inFrame core' block (off + (scheduleParallelMoves l callerInArgs fuel pending).length) returns) ∧
        core'.readReg .rsp = sp ∧
        core'.memory.readable = core.memory.readable ∧
        core'.memory.writable = core.memory.writable ∧
        (∀ x, holes' x → holes x) ∧
        (∀ p ∈ pending, readLoc l callerInArgs core' p.1 = readLoc l callerInArgs core p.2) ∧
        (∀ r, Loc.reg r ∉ pending.map Prod.fst → r ≠ tailScratch → r ≠ tailCycleScratch →
          core'.readReg r = core.readReg r) ∧
        (∀ x, (∀ j, Loc.inArg j ∈ pending.map Prod.fst → ∀ i < 8,
            x ≠ sp + UInt64.ofNat (inArgOff l j) + UInt64.ofNat i) →
          core'.memory.bytes x = core.memory.bytes x) ∧
        (∀ j, Loc.inArg j ∈ pending.map Prod.fst →
          ReadableData holes' (sp + UInt64.ofNat (inArgOff l j)) 8)
  | 0, pending, off, holes, core, hlen, _, _, _, _, hrsp, _, _, _, _ => by
      have hnil : pending = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨core, holes, by simpa [scheduleParallelMoves] using SafeSteps.refl holes (inFrame core block off returns),
        hrsp, rfl, rfl, fun _ h => h, by simp, fun _ _ _ _ => rfl, fun _ _ => rfl, by simp⟩
  | fuel + 1, [], off, holes, core, _, _, _, _, _, hrsp, _, _, _, _ =>
      ⟨core, holes, by simpa [scheduleParallelMoves] using SafeSteps.refl holes (inFrame core block off returns),
        hrsp, rfl, rfl, fun _ h => h, by simp, fun _ _ _ _ => rfl, fun _ _ => rfl, by simp⟩
  | fuel + 1, p0 :: tail, off, holes, core, hlen, hnd, hne, hdsts, hsrcs, hrsp, hseg, hfits, hrd, hwr => by
      let pending := p0 :: tail
      change pending.length ≤ fuel + 1 at hlen
      cases hpick : pickReadyMove pending pending with
      | some pr =>
          obtain ⟨⟨d, s⟩, rest⟩ := pr
          obtain ⟨hmem, hnotSrc, hrestLen, hiff, hndRest⟩ := pickReadyMove_some hpick
          obtain ⟨hdNotRest, hrestNd⟩ := hndRest hnd
          have heqSched : scheduleParallelMoves l callerInArgs (fuel + 1) pending =
              emitSingleMove l callerInArgs d s ++ scheduleParallelMoves l callerInArgs fuel rest := by
            simp [scheduleParallelMoves, pending, hpick]
          rw [heqSched] at hseg hfits ⊢
          have hdDst : IsTailDst calleeInArgs d := hdsts (d, s) hmem
          have hsSrc : ValidSrc l callerInArgs s := hsrcs (d, s) hmem
          obtain ⟨core₁, holes₁, hstep1, hrsp₁, hrm₁, hwm₁, hh₁, hval₁, hregs₁, hbytes₁, hclear₁⟩ :=
            emitSingleMove_steps hs hfit hdisp hrsp hdDst.validDst hsSrc hseg.left
              (by simp at hfits; omega)
              (fun o ho => hrd (d, s) hmem o ho)
              (fun j hdj => hwr j (List.mem_map.2 ⟨(d, s), hmem, by simp [hdj]⟩))
          have hdstIn : ∀ j, d = .inArg j → j < callerInArgs := fun j hdj => by
            rw [hdj] at hdDst; exact Nat.lt_of_lt_of_le hdDst hfit
          have hsrcKeep : ∀ p ∈ rest, readLoc l callerInArgs core₁ p.2 = readLoc l callerInArgs core p.2 := by
            intro p hp
            have hpP : p ∈ pending := (hiff p).2 (.inr hp)
            have hpne : p.2 ≠ d := hnotSrc p hpP
            have hpnsc : p.2 ≠ .reg tailScratch := by
              have hv := hsrcs p hpP
              cases hps : p.2 with
              | reg r =>
                  rw [hps] at hv
                  intro e; cases e; exact hv.2.2 rfl
              | _ => intro e; cases e
            exact readLoc_preserved_of_single hs hrsp hrsp₁ hnoWrap hdstIn hregs₁ hbytes₁ hpne hpnsc
          obtain ⟨core₂, holes₂, hstep2, hrsp₂, hrm₂, hwm₂, hh₂, hval₂, hregs₂, hbytes₂, hclear₂⟩ :=
            scheduleParallelMoves_steps hs hfit hdisp hnoWrap fuel rest
              (off := off + (emitSingleMove l callerInArgs d s).length) (holes := holes₁) (core := core₁)
              (by omega) hrestNd
              (fun p hp => hne p ((hiff p).2 (.inr hp)))
              (fun p hp => hdsts p ((hiff p).2 (.inr hp)))
              (fun p hp => hsrcs p ((hiff p).2 (.inr hp)))
              hrsp₁ hseg.right (by simp at hfits ⊢; omega)
              (fun p hp o ho => by
                obtain ⟨h1, h2⟩ := hrd p ((hiff p).2 (.inr hp)) o ho
                exact ⟨fun i hi => by rw [hrm₁]; exact h1 i hi, fun i hi hx => h2 i hi (hh₁ _ hx)⟩)
              (fun j hj => by
                obtain ⟨q, hq, hqj⟩ := List.mem_map.1 hj
                obtain ⟨h1, h2⟩ := hwr j (List.mem_map.2 ⟨q, (hiff q).2 (.inr hq), hqj⟩)
                exact ⟨fun i hi => by rw [hwm₁]; exact h1 i hi, h2⟩)
          refine ⟨core₂, holes₂, ?_, hrsp₂, hrm₂.trans hrm₁, hwm₂.trans hwm₁,
            fun x hx => hh₁ x (hh₂ x hx), ?_, ?_, ?_, ?_⟩
          · have := hstep1.append hstep2
            simpa [List.length_append, Nat.add_assoc] using this
          · intro p hp
            rcases (hiff p).1 hp with rfl | hpR
            · rw [← hval₁]
              cases hd : d with
              | reg r =>
                  simp only [readLoc]
                  rw [hd] at hdDst hdNotRest
                  exact hregs₂ r hdNotRest (argReg_ne_scratch hdDst) (argReg_ne_cycleScratch hdDst)
              | inArg j =>
                  rw [hd] at hdDst hdNotRest
                  have hjc : j < callerInArgs := Nat.lt_of_lt_of_le hdDst hfit
                  simp only [readLoc, cellOff?_inArg hjc, hrsp₁, hrsp₂]
                  apply read64_congr
                  intro i hi
                  apply hbytes₂
                  intro j' hj' i' hi'
                  have hjne : j' ≠ j := fun e => hdNotRest (e ▸ hj')
                  have hj'c : j' < callerInArgs := by
                    obtain ⟨q, hq, hqq⟩ := List.mem_map.1 hj'
                    have hqD := hdsts q ((hiff q).2 (.inr hq))
                    rw [hqq] at hqD
                    exact Nat.lt_of_lt_of_le hqD hfit
                  have hsep : inArgOff l j' + 8 ≤ inArgOff l j ∨ inArgOff l j + 8 ≤ inArgOff l j' := by
                    unfold inArgOff; omega
                  exact Ne.symm (ranges_apart (by unfold inArgOff; omega) (by unfold inArgOff; omega) hsep i' hi' i hi)
              | slot _ | outArg _ => rw [hd] at hdDst; exact False.elim hdDst
            · rw [hval₂ p hpR, hsrcKeep p hpR]
          · intro r hr hsc hcy
            have hrNotRest : Loc.reg r ∉ rest.map Prod.fst := fun hm => by
              obtain ⟨q, hq, hqr⟩ := List.mem_map.1 hm
              exact hr (List.mem_map.2 ⟨q, (hiff q).2 (.inr hq), hqr⟩)
            have hrNeD : Loc.reg r ≠ d := fun e =>
              hr (List.mem_map.2 ⟨(d, s), hmem, e.symm⟩)
            rw [hregs₂ r hrNotRest hsc hcy, hregs₁ r hrNeD hsc]
          · intro x hx
            rw [hbytes₂ x (fun j hj i hi => by
              obtain ⟨q, hq, hqj⟩ := List.mem_map.1 hj
              exact hx j (List.mem_map.2 ⟨q, (hiff q).2 (.inr hq), hqj⟩) i hi)]
            exact hbytes₁ x (fun j hdj i hi =>
              hx j (List.mem_map.2 ⟨(d, s), hmem, by simp [hdj]⟩) i hi)
          · intro j hj
            obtain ⟨q, hq, hqj⟩ := List.mem_map.1 hj
            rcases (hiff q).1 hq with rfl | hqR
            · intro i hi hx
              exact hclear₁ j hqj i hi (hh₂ _ hx)
            · exact hclear₂ j (List.mem_map.2 ⟨q, hqR, hqj⟩)
      | none =>
          obtain ⟨d₀, s₀⟩ := p0
          have hnd' := List.nodup_cons.1 hnd
          obtain ⟨hallSrc, hsrcSubDst⟩ := no_ready_srcs_subset_dsts hnd hpick
          have hd₀InSrcs : d₀ ∈ pending.map Prod.snd := hallSrc (d₀, s₀) (by simp)
          have hcyNotDst : Loc.reg tailCycleScratch ∉ pending.map Prod.fst := by
            intro hm
            obtain ⟨q, hq, hqcy⟩ := List.mem_map.1 hm
            exact (hdsts q hq).ne_cycleScratch hqcy
          have hcyNotSrc : Loc.reg tailCycleScratch ∉ pending.map Prod.snd :=
            fun hm => hcyNotDst (hsrcSubDst _ hm)
          let rest' : List (Loc × Loc) := tail.map fun (d, s) =>
            (d, if s == d₀ then .reg tailCycleScratch else s)
          have heqSched : scheduleParallelMoves l callerInArgs (fuel + 1) pending =
              (emitSingleMove l callerInArgs (.reg tailCycleScratch) d₀ ++
                emitSingleMove l callerInArgs d₀ s₀) ++
                scheduleParallelMoves l callerInArgs fuel rest' := by
            simp [scheduleParallelMoves, pending, hpick, rest', List.append_assoc]
          rw [heqSched] at hseg hfits ⊢
          have hd₀Dst : IsTailDst calleeInArgs d₀ := hdsts (d₀, s₀) (by simp)
          have hs₀Src : ValidSrc l callerInArgs s₀ := hsrcs (d₀, s₀) (by simp)
          have hcyValidDst : ValidDst calleeInArgs (.reg tailCycleScratch) :=
            ⟨tailCycleScratch_ne_rsp, tailCycleScratch_ne_r15, Ne.symm tailScratch_ne_cycleScratch⟩
          -- Step 1: save d₀ into tailCycleScratch
          obtain ⟨core₁, holes₁, hstep1, hrsp₁, hrm₁, hwm₁, hh₁, hval₁, hregs₁, hbytes₁, _⟩ :=
            emitSingleMove_steps hs hfit hdisp hrsp hcyValidDst (hd₀Dst.validSrc hfit)
              hseg.left.left (by simp at hfits; omega)
              (fun o ho => by
                obtain ⟨q, hq, hqd₀⟩ := List.mem_map.1 hd₀InSrcs
                exact hrd q hq o (by rw [hqd₀]; exact ho))
              (fun _ h => by cases h)
          have hcyVal₁ : core₁.readReg tailCycleScratch = readLoc l callerInArgs core d₀ := hval₁
          have hmem₁ : ∀ x, core₁.memory.bytes x = core.memory.bytes x :=
            fun x => hbytes₁ x (fun _ h => by cases h)
          have hkeep₁ : ∀ loc, loc ≠ .reg tailCycleScratch → loc ≠ .reg tailScratch →
              readLoc l callerInArgs core₁ loc = readLoc l callerInArgs core loc := fun loc h1 h2 =>
            readLoc_preserved_of_single hs hrsp hrsp₁ hnoWrap (fun _ h => by cases h) hregs₁ hbytes₁ h1 h2
          -- Step 2: move d₀ ← s₀
          have hs₀NeCy : s₀ ≠ .reg tailCycleScratch :=
            fun e => hcyNotSrc (List.mem_map.2 ⟨(d₀, s₀), List.mem_cons_self, e⟩)
          have hs₀NeSc : s₀ ≠ .reg tailScratch := by
            cases hs₀ : s₀ with
            | reg r => rw [hs₀] at hs₀Src; intro e; cases e; exact hs₀Src.2.2 rfl
            | _ => intro e; cases e
          obtain ⟨core₂, holes₂, hstep2, hrsp₂, hrm₂, hwm₂, hh₂, hval₂, hregs₂, hbytes₂, hclear₂⟩ :=
            emitSingleMove_steps hs hfit hdisp hrsp₁ hd₀Dst.validDst hs₀Src
              hseg.left.right (by simp at hfits ⊢; omega)
              (fun o ho => by
                obtain ⟨h1, h2⟩ := hrd (d₀, s₀) (by simp) o ho
                exact ⟨fun i hi => by rw [hrm₁]; exact h1 i hi, fun i hi hx => h2 i hi (hh₁ _ hx)⟩)
              (fun j hdj => by
                obtain ⟨h1, h2⟩ := hwr j (List.mem_map.2 ⟨(d₀, s₀), by simp, by simp [hdj]⟩)
                exact ⟨fun i hi => by rw [hwm₁]; exact h1 i hi, h2⟩)
          have hd₀In : ∀ j, d₀ = .inArg j → j < callerInArgs := fun j hdj => by
            rw [hdj] at hd₀Dst; exact Nat.lt_of_lt_of_le hd₀Dst hfit
          have hcyVal₂ : core₂.readReg tailCycleScratch = readLoc l callerInArgs core d₀ := by
            rw [hregs₂ tailCycleScratch (Ne.symm hd₀Dst.ne_cycleScratch) (Ne.symm tailScratch_ne_cycleScratch), hcyVal₁]
          have hd₀Val₂ : readLoc l callerInArgs core₂ d₀ = readLoc l callerInArgs core s₀ := by
            rw [hval₂, hkeep₁ s₀ hs₀NeCy hs₀NeSc]
          -- Step 3: recurse on rest'
          have hrestMapFst : rest'.map Prod.fst = tail.map Prod.fst := by
            simp [rest', List.map_map]
          have hrestLen : rest'.length ≤ fuel := by
            simp only [rest', List.length_map]
            simp only [pending, List.length_cons] at hlen
            omega
          have hrestSrcVal : ∀ d s, (d, s) ∈ tail →
              readLoc l callerInArgs core₂ (if s == d₀ then .reg tailCycleScratch else s) =
                readLoc l callerInArgs core s := by
            intro d s hds
            by_cases hsd : s = d₀
            · subst hsd
              simp only [beq_self_eq_true, ↓reduceIte, readLoc]
              exact hcyVal₂
            · have hbeq : (s == d₀) = false := beq_false_of_ne hsd
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              have hsNeCy : s ≠ .reg tailCycleScratch :=
                fun e => hcyNotSrc (List.mem_map.2 ⟨(d, s), List.mem_cons_of_mem _ hds, e⟩)
              have hsNeSc : s ≠ .reg tailScratch := by
                have hv := hsrcs (d, s) (by simp [hds])
                cases hsc : s with
                | reg r => rw [hsc] at hv; intro e; cases e; exact hv.2.2 rfl
                | _ => intro e; cases e
              rw [readLoc_preserved_of_single hs hrsp₁ hrsp₂ hnoWrap hd₀In hregs₂ hbytes₂ hsd hsNeSc,
                hkeep₁ s hsNeCy hsNeSc]
          have hseg3 : Straight.Segment cs block
              (off + (emitSingleMove l callerInArgs (.reg tailCycleScratch) d₀).length +
                (emitSingleMove l callerInArgs d₀ s₀).length)
              (scheduleParallelMoves l callerInArgs fuel rest') := by
            simpa [List.length_append, Nat.add_assoc] using hseg.right
          obtain ⟨core₃, holes₃, hstep3, hrsp₃, hrm₃, hwm₃, hh₃, hval₃, hregs₃, hbytes₃, hclear₃⟩ :=
            scheduleParallelMoves_steps hs hfit hdisp hnoWrap fuel rest'
              (off := off + (emitSingleMove l callerInArgs (.reg tailCycleScratch) d₀).length +
                (emitSingleMove l callerInArgs d₀ s₀).length)
              (holes := holes₂) (core := core₂) hrestLen (by rw [hrestMapFst]; exact hnd'.2)
              (fun p hp => by
                obtain ⟨⟨d, s⟩, hds, rfl⟩ := List.mem_map.1 hp
                dsimp only
                split
                · exact (hdsts (d, s) (by simp [hds])).ne_cycleScratch
                · exact hne (d, s) (by simp [hds]))
              (fun p hp => by
                obtain ⟨⟨d, s⟩, hds, rfl⟩ := List.mem_map.1 hp
                exact hdsts (d, s) (by simp [hds]))
              (fun p hp => by
                obtain ⟨⟨d, s⟩, hds, rfl⟩ := List.mem_map.1 hp
                dsimp only
                split
                · exact ⟨tailCycleScratch_ne_rsp, tailCycleScratch_ne_r15, Ne.symm tailScratch_ne_cycleScratch⟩
                · exact hsrcs (d, s) (by simp [hds]))
              hrsp₂ hseg3 (by simp at hfits ⊢; omega)
              (fun p hp o ho => by
                obtain ⟨⟨d, s⟩, hds, rfl⟩ := List.mem_map.1 hp
                dsimp only at ho
                split at ho
                · simp [cellOff?] at ho
                · obtain ⟨h1, h2⟩ := hrd (d, s) (by simp [hds]) o ho
                  exact ⟨fun i hi => by rw [hrm₂, hrm₁]; exact h1 i hi,
                    fun i hi hx => h2 i hi (hh₁ _ (hh₂ _ hx))⟩)
              (fun j hj => by
                rw [hrestMapFst] at hj
                obtain ⟨q, hq, hqj⟩ := List.mem_map.1 hj
                obtain ⟨h1, h2⟩ := hwr j (List.mem_map.2 ⟨q, by simp [hq], hqj⟩)
                exact ⟨fun i hi => by rw [hwm₂, hwm₁]; exact h1 i hi, h2⟩)
          refine ⟨core₃, holes₃, ?_, hrsp₃, hrm₃.trans (hrm₂.trans hrm₁), hwm₃.trans (hwm₂.trans hwm₁),
            fun x hx => hh₁ x (hh₂ x (hh₃ x hx)), ?_, ?_, ?_, ?_⟩
          · have h12 := hstep1.append hstep2
            have h123 := h12.append hstep3
            simpa [List.length_append, Nat.add_assoc] using h123
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hpT
            · rw [← hd₀Val₂]
              have hd₀NotRest' : d₀ ∉ rest'.map Prod.fst := by rw [hrestMapFst]; exact hnd'.1
              cases hd : d₀ with
              | reg r =>
                  simp only [readLoc]
                  rw [hd] at hd₀Dst hd₀NotRest'
                  exact hregs₃ r hd₀NotRest' (argReg_ne_scratch hd₀Dst) (argReg_ne_cycleScratch hd₀Dst)
              | inArg j =>
                  rw [hd] at hd₀Dst hd₀NotRest'
                  have hjc : j < callerInArgs := Nat.lt_of_lt_of_le hd₀Dst hfit
                  simp only [readLoc, cellOff?_inArg hjc, hrsp₂, hrsp₃]
                  apply read64_congr
                  intro i hi
                  apply hbytes₃
                  intro j' hj' i' hi'
                  have hjne : j' ≠ j := fun e => hd₀NotRest' (e ▸ hj')
                  rw [hrestMapFst] at hj'
                  obtain ⟨q, hq, hqq⟩ := List.mem_map.1 hj'
                  have hqD := hdsts q (by simp [hq])
                  rw [hqq] at hqD
                  have hj'c : j' < callerInArgs := Nat.lt_of_lt_of_le hqD hfit
                  have hsep : inArgOff l j' + 8 ≤ inArgOff l j ∨ inArgOff l j + 8 ≤ inArgOff l j' := by
                    unfold inArgOff; omega
                  exact Ne.symm (ranges_apart (by unfold inArgOff; omega) (by unfold inArgOff; omega) hsep i' hi' i hi)
              | slot _ | outArg _ => rw [hd] at hd₀Dst; exact False.elim hd₀Dst
            · obtain ⟨d, s⟩ := p
              have hmemR : (d, if s == d₀ then .reg tailCycleScratch else s) ∈ rest' :=
                List.mem_map.2 ⟨(d, s), hpT, rfl⟩
              rw [hval₃ _ hmemR, hrestSrcVal d s hpT]
          · intro r hr hsc hcy
            simp only [List.map_cons, List.mem_cons, not_or] at hr
            rw [hregs₃ r (by rw [hrestMapFst]; exact hr.2) hsc hcy,
              hregs₂ r hr.1 hsc, hregs₁ r (fun e => hcy (Loc.reg.inj e)) hsc]
          · intro x hx
            rw [hbytes₃ x (fun j hj i hi => by
              rw [hrestMapFst] at hj
              exact hx j (by simp [hj]) i hi)]
            rw [hbytes₂ x (fun j hdj i hi =>
              hx j (by simp [hdj]) i hi)]
            exact hmem₁ x
          · intro j hj
            simp only [List.map_cons, List.mem_cons] at hj
            rcases hj with hdj | hjT
            · intro i hi hx
              exact hclear₂ j hdj.symm i hi (hh₃ _ hx)
            · exact hclear₃ j (by rw [hrestMapFst]; exact hjT)

/-! ## `emitTailMoves` soundness -/

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hnd' := List.nodup_cons.1 hnd
      refine List.nodup_cons.2 ⟨?_, nodup_map_inj hinj hnd'.2⟩
      intro hm
      obtain ⟨y, hy, hfy⟩ := List.mem_map.1 hm
      exact hnd'.1 (hinj y x hfy ▸ hy)

theorem moves_nodup_fst (p : StackTailPlan) : (p.moves.map Prod.fst).Nodup := by
  unfold StackTailPlan.moves
  rw [List.map_map]
  have hmap : (p.args.zipIdx.map fun x => Xl.paramLoc x.2) =
      (List.range p.args.length).map Xl.paramLoc := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
    by_cases hi : i < p.args.length
    · have hget : p.args[i]? = some p.args[i] := List.getElem?_eq_getElem hi
      rw [hget, List.getElem?_range hi]
      simp [Nat.zero_add]
    · have hge : p.args.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none hge, List.getElem?_eq_none (by simp; omega)]
      rfl
  show (p.args.zipIdx.map fun x => Xl.paramLoc x.2).Nodup
  rw [hmap]
  exact nodup_map_inj (fun _ _ h => paramLoc_inj h) List.nodup_range

theorem moves_getElem? (p : StackTailPlan) {i : Nat} {src : Loc} (h : p.args[i]? = some src) :
    (Xl.paramLoc i, src) ∈ p.moves := by
  unfold StackTailPlan.moves
  exact List.mem_map.2 ⟨(src, i), List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zipIdx, h]⟩, rfl⟩

theorem moves_isTailDst (p : StackTailPlan) {m : Loc × Loc} (hm : m ∈ p.moves) :
    IsTailDst p.calleeInArgs m.1 := by
  unfold StackTailPlan.moves at hm
  obtain ⟨⟨src, i⟩, hzi, rfl⟩ := List.mem_map.1 hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hzi
  simp only [List.getElem?_zipIdx, Nat.zero_add, Option.map_eq_some_iff, Prod.mk.injEq] at hj
  obtain ⟨src', hget, _, rfl⟩ := hj
  have hjlt : j < p.args.length := (List.getElem?_eq_some_iff.1 hget).1
  dsimp only
  cases hd : Xl.paramLoc j with
  | reg r => exact paramLoc_mem_reg hd
  | inArg k => exact paramLoc_inArg_lt hjlt hd
  | slot _ => unfold Xl.paramLoc at hd; cases hg : Lir.Conv.argRegs[j]? <;> simp [hg] at hd
  | outArg _ => unfold Xl.paramLoc at hd; cases hg : Lir.Conv.argRegs[j]? <;> simp [hg] at hd

theorem moves_src_mem (p : StackTailPlan) {m : Loc × Loc} (hm : m ∈ p.moves) : m.2 ∈ p.args := by
  unfold StackTailPlan.moves at hm
  obtain ⟨⟨src, i⟩, hzi, rfl⟩ := List.mem_map.1 hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hzi
  simp only [List.getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq] at hj
  obtain ⟨src', hget, rfl, _⟩ := hj
  exact List.mem_of_getElem? hget

private theorem nodup_map_fst_filter {P : List (Loc × Loc)} {f : Loc × Loc → Bool}
    (hnd : (P.map Prod.fst).Nodup) : ((P.filter f).map Prod.fst).Nodup := by
  induction P with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm
        obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hm
        exact hnd.1 (List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, hqx⟩)
      · exact ih hnd.2

theorem emitTailMoves_steps {cs : Checked} {block : BlockId} {off : Nat}
    {a : Facts} {p : StackTailPlan} (hcheck : checkStackTailTransfer a p = true)
    {returns : List ReturnFrame} {holes : Holes} {core : Core} {sp : Word}
    (hrsp : core.readReg .rsp = sp)
    (hnoWrap : sp.toNat + p.layout.size + 8 + 8 * p.callerInArgs ≤ 2 ^ 64)
    (hseg : Straight.Segment cs block off (emitTailMoves p))
    (hfits : off + (emitTailMoves p).length < UInt32.size)
    (hrd : ∀ src ∈ p.args, ∀ o, cellOff? p.layout p.callerInArgs src = some o →
      (∀ i < 8, core.memory.readable (sp + UInt64.ofNat o + UInt64.ofNat i) = true) ∧
      ReadableData holes (sp + UInt64.ofNat o) 8)
    (hwr : ∀ j < p.calleeInArgs,
      (∀ i < 8, core.memory.writable (sp + UInt64.ofNat (inArgOff p.layout j) + UInt64.ofNat i) = true) ∧
      FramesDisjoint returns (sp + UInt64.ofNat (inArgOff p.layout j)) 8) :
    ∃ core' holes',
      SafeSteps Runtime.rejecting cs (emitTailMoves p).length holes
        (inFrame core block off returns) holes'
        (inFrame core' block (off + (emitTailMoves p).length) returns) ∧
      core'.readReg .rsp = sp ∧
      core'.memory.readable = core.memory.readable ∧
      core'.memory.writable = core.memory.writable ∧
      (∀ x, holes' x → holes x) ∧
      (∀ i src, p.args[i]? = some src →
        readLoc p.layout p.callerInArgs core' (Xl.paramLoc i) = readLoc p.layout p.callerInArgs core src) ∧
      (∀ r, r ∉ Lir.Conv.argRegs → r ≠ tailScratch → r ≠ tailCycleScratch →
        core'.readReg r = core.readReg r) ∧
      (∀ x, (∀ j < p.calleeInArgs, ∀ i < 8, x ≠ sp + UInt64.ofNat (inArgOff p.layout j) + UInt64.ofNat i) →
        core'.memory.bytes x = core.memory.bytes x) ∧
      (∀ j < p.calleeInArgs, ∀ src, p.args[Xl.nArgRegs + j]? = some src →
        ReadableData holes' (sp + UInt64.ofNat (inArgOff p.layout j)) 8) := by
  have hsp := checkStackTailTransfer_spec hcheck
  let active := p.moves.filter fun (d, s) => d != s
  have hndM : (p.moves.map Prod.fst).Nodup := moves_nodup_fst p
  have hndA : (active.map Prod.fst).Nodup := nodup_map_fst_filter hndM
  obtain ⟨core', holes', hsteps, hrsp', hrm', hwm', hh', hval', hregs', hbytes', hclear'⟩ :=
    scheduleParallelMoves_steps hsp.sound hsp.fits hsp.dispBound hnoWrap active.length active
      (off := off) (holes := holes) (core := core) (Nat.le_refl _) hndA
      (fun q hq => by
        have := (List.mem_filter.1 hq).2
        simpa using this)
      (fun q hq => moves_isTailDst p (List.mem_filter.1 hq).1)
      (fun q hq => sourceValid_spec (hsp.sourcesOk q.2 (moves_src_mem p (List.mem_filter.1 hq).1)))
      hrsp hseg hfits
      (fun q hq o ho => hrd q.2 (moves_src_mem p (List.mem_filter.1 hq).1) o ho)
      (fun j hj => by
        obtain ⟨q, hq, hqj⟩ := List.mem_map.1 hj
        have hqD := moves_isTailDst p (List.mem_filter.1 hq).1
        rw [hqj] at hqD
        exact hwr j hqD)
  have hnotInActive_of_eq : ∀ q ∈ p.moves, q.1 = q.2 → q.1 ∉ active.map Prod.fst := by
    intro q hq heq hm
    obtain ⟨q', hq', hqq'⟩ := List.mem_map.1 hm
    obtain ⟨hq'M, hq'Ne⟩ := List.mem_filter.1 hq'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hq'M
    have hiF : (p.moves.map Prod.fst)[i]? = some q.1 := by rw [List.getElem?_map, hi]; rfl
    have hjF : (p.moves.map Prod.fst)[j]? = some q.1 := by rw [List.getElem?_map, hj]; simp [hqq']
    have hij : i = j := nodup_getElem?_inj hndM hiF hjF
    subst hij
    have hqq : q = q' := Option.some.inj (hi.symm.trans hj)
    subst hqq
    simp [heq] at hq'Ne
  refine ⟨core', holes', hsteps, hrsp', hrm', hwm', hh', ?_, ?_, ?_, ?_⟩
  · intro i src hsrc
    have hmem : (Xl.paramLoc i, src) ∈ p.moves := moves_getElem? p hsrc
    by_cases heq : Xl.paramLoc i = src
    · have hnotA : Xl.paramLoc i ∉ active.map Prod.fst := hnotInActive_of_eq _ hmem heq
      have hdst : IsTailDst p.calleeInArgs (Xl.paramLoc i) := moves_isTailDst p hmem
      rw [← heq]
      cases hd : Xl.paramLoc i with
      | reg r =>
          rw [hd] at hnotA hdst
          simp only [readLoc]
          exact hregs' r hnotA (argReg_ne_scratch hdst) (argReg_ne_cycleScratch hdst)
      | inArg j =>
          rw [hd] at hnotA hdst
          have hjc : j < p.callerInArgs := Nat.lt_of_lt_of_le hdst hsp.fits
          simp only [readLoc, cellOff?_inArg hjc, hrsp, hrsp']
          apply read64_congr
          intro k hk
          apply hbytes'
          intro j' hj' i' hi'
          have hjne : j' ≠ j := fun e => hnotA (e ▸ hj')
          obtain ⟨q, hq, hqj'⟩ := List.mem_map.1 hj'
          have hqD := moves_isTailDst p (List.mem_filter.1 hq).1
          rw [hqj'] at hqD
          have hj'c : j' < p.callerInArgs := Nat.lt_of_lt_of_le hqD hsp.fits
          have hsep : inArgOff p.layout j' + 8 ≤ inArgOff p.layout j ∨
              inArgOff p.layout j + 8 ≤ inArgOff p.layout j' := by unfold inArgOff; omega
          exact Ne.symm (ranges_apart (by unfold inArgOff; omega) (by unfold inArgOff; omega) hsep i' hi' k hk)
      | slot _ | outArg _ => rw [hd] at hdst; exact False.elim hdst
    · have hmemA : (Xl.paramLoc i, src) ∈ active :=
        List.mem_filter.2 ⟨hmem, by simpa using heq⟩
      exact hval' (Xl.paramLoc i, src) hmemA
  · intro r hr hsc hcy
    apply hregs' r _ hsc hcy
    intro hm
    obtain ⟨q, hq, hqr⟩ := List.mem_map.1 hm
    have hqD := moves_isTailDst p (List.mem_filter.1 hq).1
    rw [hqr] at hqD
    exact hr hqD
  · intro x hx
    apply hbytes' x
    intro j hj i hi
    obtain ⟨q, hq, hqj⟩ := List.mem_map.1 hj
    have hqD := moves_isTailDst p (List.mem_filter.1 hq).1
    rw [hqj] at hqD
    exact hx j hqD i hi
  · intro j hj src hsrc
    have hmem : (Loc.inArg j, src) ∈ p.moves := by
      rw [← paramLoc_inArg_eq]
      exact moves_getElem? p hsrc
    by_cases heq : Loc.inArg j = src
    · subst heq
      have hjc : j < p.callerInArgs := Nat.lt_of_lt_of_le hj hsp.fits
      have hdata := (hrd (.inArg j) (List.mem_of_getElem? hsrc) (inArgOff p.layout j) (cellOff?_inArg hjc)).2
      exact fun i hi hx => hdata i hi (hh' _ hx)
    · have hmemA : (Loc.inArg j, src) ∈ active := List.mem_filter.2 ⟨hmem, by simpa using heq⟩
      exact hclear' j (List.mem_map.2 ⟨(Loc.inArg j, src), hmemA, rfl⟩)

/-! ## Main soundness theorem (`emitStackTailTransfer_sound`) -/

private theorem word_add_inArgOff (sp : Word) (l : FrameLayout) (k : Nat) :
    sp + UInt64.ofNat l.size + UInt64.ofNat (8 + 8 * k) = sp + UInt64.ofNat (inArgOff l k) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  unfold inArgOff
  rw [Nat.add_assoc]

/-- Main soundness theorem for arbitrary-arity (`> 7` args) stack tail calls.

Starting at the transfer sequence of a block `pre ++ (emitStackTailTransfer p).1`
closed by `(emitStackTailTransfer p).2 = .tailCall p.target`, checked execution
reaches the callee entry `inFrame core' p.target 0 returns` with:
1. `returns` unchanged (`O(1)` stack depth),
2. `rsp` restored to caller's entry `rsp₀ = sp + p.layout.size`,
3. every saved callee-saved register restored from `[sp + o]`, every unsaved
   callee-saved register and `r15` preserved,
4. every register argument `0..6` holding its exact source value,
5. every stack argument `7..N-1` installed at `[rsp₀ + 8 + 8*k]` (and cleared from `holes'`),
6. the return address `[rsp₀]` and every byte outside `[rsp₀ + 8, rsp₀ + 8 + 8*calleeInArgs)`
   unchanged, and `holes' ⊆ holes`. -/
theorem emitStackTailTransfer_sound {cs : Checked} {block : BlockId} {pre : List Instr}
    {a : Facts} {p : StackTailPlan} (hcheck : checkStackTailTransfer a p = true)
    (hcode : BlockCode cs block (pre ++ (emitStackTailTransfer p).1) (emitStackTailTransfer p).2)
    (hvalid : cs.program.hasBlock p.target = true)
    {returns : List ReturnFrame} {holes : Holes} {core : Core} {sp : Word}
    (hrsp : core.readReg .rsp = sp)
    (hnoWrap : sp.toNat + p.layout.size + 8 + 8 * p.callerInArgs ≤ 2 ^ 64)
    (hrdArgs : ∀ src ∈ p.args, ∀ o, cellOff? p.layout p.callerInArgs src = some o →
      (∀ i < 8, core.memory.readable (sp + UInt64.ofNat o + UInt64.ofNat i) = true) ∧
      ReadableData holes (sp + UInt64.ofNat o) 8)
    (hrdSaves : ∀ r o, (r, o) ∈ p.layout.saveOff →
      (∀ i < 8, core.memory.readable (sp + UInt64.ofNat o + UInt64.ofNat i) = true) ∧
      ReadableData holes (sp + UInt64.ofNat o) 8)
    (hwrDst : ∀ j < p.calleeInArgs,
      (∀ i < 8, core.memory.writable (sp + UInt64.ofNat (inArgOff p.layout j) + UInt64.ofNat i) = true) ∧
      FramesDisjoint returns (sp + UInt64.ofNat (inArgOff p.layout j)) 8) :
    let rsp₀ : Word := sp + UInt64.ofNat p.layout.size
    ∃ core' holes',
      SafeSteps Runtime.rejecting cs ((emitStackTailTransfer p).1.length + 1) holes
        (inFrame core block pre.length returns) holes'
        (inFrame core' p.target 0 returns) ∧
      core'.readReg .rsp = rsp₀ ∧
      (∀ r o, (r, o) ∈ p.layout.saveOff → core'.readReg r = core.memory.read64 (sp + UInt64.ofNat o)) ∧
      (∀ r, r ∈ calleeSaved → r ∉ p.layout.saved → core'.readReg r = core.readReg r) ∧
      core'.readReg .r15 = core.readReg .r15 ∧
      (∀ (i : Nat) r src, Lir.Conv.argRegs[i]? = some r → p.args[i]? = some src →
        core'.readReg r = readLoc p.layout p.callerInArgs core src) ∧
      (∀ k src, p.args[Xl.nArgRegs + k]? = some src →
        core'.memory.read64 (rsp₀ + UInt64.ofNat (8 + 8 * k)) = readLoc p.layout p.callerInArgs core src ∧
        ReadableData holes' (rsp₀ + UInt64.ofNat (8 + 8 * k)) 8) ∧
      core'.memory.read64 rsp₀ = core.memory.read64 rsp₀ ∧
      core'.memory.readable = core.memory.readable ∧
      core'.memory.writable = core.memory.writable ∧
      (∀ x, (∀ j < p.calleeInArgs, ∀ i < 8, x ≠ rsp₀ + UInt64.ofNat (8 + 8 * j) + UInt64.ofNat i) →
        core'.memory.bytes x = core.memory.bytes x) ∧
      (∀ x, holes' x → holes x) := by
  intro rsp₀
  have hsp := checkStackTailTransfer_spec hcheck
  have hsegAll : Straight.Segment cs block pre.length (emitTailMoves p ++ epilogue p.layout) := by
    have hlist : (X86.Block.mk (pre ++ (emitStackTailTransfer p).1).toArray
        (emitStackTailTransfer p).2).instructions.toList =
        pre ++ (emitTailMoves p ++ epilogue p.layout) ++ [] := by
      simp [emitStackTailTransfer]
    exact Straight.Segment.of_block hcode.found hlist
  have hfitsAll : pre.length + (emitTailMoves p ++ epilogue p.layout).length < UInt32.size := by
    have := hcode.fits
    simpa [emitStackTailTransfer, List.length_append] using this
  -- Phase 1: parallel argument transfer
  obtain ⟨core₁, holes₁, hmoves, hrsp₁, hrm₁, hwm₁, hh₁, hval₁, hregs₁, hbytes₁, hclear₁⟩ :=
    emitTailMoves_steps hcheck hrsp hnoWrap hsegAll.left (by simp at hfitsAll; omega) hrdArgs hwrDst
  -- Phase 2: epilogue restores callee-saved registers and frees the caller's frame
  obtain ⟨core₂, hepi, hmem₂, hrsp₂, hsaves₂, hkept₂⟩ :=
    epilogue_steps hsp.sound hsegAll.right (by simp at hfitsAll ⊢; omega) hrsp₁
      (fun r o hro i hi => by
        rw [hrm₁]
        exact (hrdSaves r o hro).1 i hi)
      (fun r o hro i hi hx => (hrdSaves r o hro).2 i hi (hh₁ _ hx))
  -- Phase 3: direct `.tailCall p.target` jump (`jmp rel32`)
  have hcode' : BlockCode cs block (pre ++ (emitStackTailTransfer p).1) (.tailCall p.target) := hcode
  have hjmp := tailCall_safe hcode' hvalid Runtime.rejecting core₂ returns holes₁
  have hlenEq : pre.length + (emitTailMoves p).length + (epilogue p.layout).length =
      (pre ++ (emitStackTailTransfer p).1).length := by
    simp [emitStackTailTransfer, List.length_append, Nat.add_assoc]
  rw [hlenEq] at hepi
  refine ⟨core₂, holes₁, ?_, hrsp₂, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hmem₂, hrm₁], by rw [hmem₂, hwm₁], ?_, hh₁⟩
  · have hsteps := (hmoves.append hepi).append hjmp
    simpa [emitStackTailTransfer, List.length_append, Nat.add_assoc] using hsteps
  · intro r o hro
    rw [hsaves₂ r o hro]
    apply read64_congr
    intro i hi
    apply hbytes₁
    intro j hj i' hi'
    have hsr := save_range hsp.sound hro
    have hjc : j < p.callerInArgs := Nat.lt_of_lt_of_le hj hsp.fits
    have hsep : o + 8 ≤ inArgOff p.layout j := inArg_apart_save hsp.sound hro
    exact ranges_apart (by omega) (by unfold inArgOff; omega) (.inl hsep) i hi i' hi'
  · intro r hcs hns
    rw [hkept₂ r (calleeSaved_ne_rsp hcs) hns]
    exact hregs₁ r (fun ha => argReg_not_calleeSaved ha hcs)
      (calleeSaved_ne_scratch hcs) (calleeSaved_ne_cycleScratch hcs)
  · have h15ns : GPR.r15 ∉ p.layout.saved := fun hm => by
      have := saved_subset_calleeSaved hsp.sound hm
      simp [calleeSaved] at this
    rw [hkept₂ .r15 (by decide) h15ns]
    exact hregs₁ .r15 (by decide) (by decide) (by decide)
  · intro i r src hri hsrc
    have hrmem : r ∈ Lir.Conv.argRegs := List.mem_of_getElem? hri
    have hrns : r ∉ p.layout.saved := fun hm =>
      argReg_not_calleeSaved hrmem (saved_subset_calleeSaved hsp.sound hm)
    rw [hkept₂ r (argReg_ne_rsp hrmem) hrns]
    have hv := hval₁ i src hsrc
    rw [paramLoc_reg_of_getElem? hri] at hv
    exact hv
  · intro k src hsrc
    have hklt : Xl.nArgRegs + k < p.args.length := (List.getElem?_eq_some_iff.1 hsrc).1
    have hkc : k < p.calleeInArgs := by unfold StackTailPlan.calleeInArgs; omega
    have hkc' : k < p.callerInArgs := Nat.lt_of_lt_of_le hkc hsp.fits
    rw [word_add_inArgOff sp p.layout k]
    constructor
    · rw [hmem₂]
      have hv := hval₁ (Xl.nArgRegs + k) src hsrc
      rw [paramLoc_inArg_eq] at hv
      simpa [readLoc, cellOff?_inArg hkc', hrsp₁] using hv
    · exact hclear₁ k hkc src hsrc
  · rw [hmem₂]
    apply read64_congr
    intro i hi
    apply hbytes₁
    intro j hj i' hi'
    have hjc : j < p.callerInArgs := Nat.lt_of_lt_of_le hj hsp.fits
    exact ranges_apart (by omega) (by unfold inArgOff; omega) (.inl inArg_apart_ret) i hi i' hi'
  · intro x hx
    rw [hmem₂]
    apply hbytes₁ x
    intro j hj i hi
    have := hx j hj i hi
    rwa [word_add_inArgOff sp p.layout j] at this

/-! ## D20 compliance, 16-byte alignment, and `O(1)` stack depth corollaries -/

private theorem emitSingleMove_all_op (l : FrameLayout) (callerInArgs : Nat) (dst src : Loc) :
    ∀ ins ∈ emitSingleMove l callerInArgs dst src, ∃ o args, ins = .op o args := by
  intro ins hins
  unfold emitSingleMove at hins
  split at hins
  · simp at hins
  · cases dst <;> cases src <;> simp only at hins
    · simp only [List.mem_singleton] at hins; subst hins; exact ⟨_, _, rfl⟩
    · split at hins <;> simp only [List.mem_singleton, List.not_mem_nil] at hins
      subst hins; exact ⟨_, _, rfl⟩
    · split at hins <;> simp only [List.mem_singleton, List.not_mem_nil] at hins
      subst hins; exact ⟨_, _, rfl⟩
    · split at hins <;> simp only [List.mem_singleton, List.not_mem_nil] at hins
      subst hins; exact ⟨_, _, rfl⟩
    · split at hins <;> simp only [List.mem_singleton, List.not_mem_nil] at hins
      subst hins; exact ⟨_, _, rfl⟩
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins <;> simp only [List.mem_singleton, List.not_mem_nil] at hins
      subst hins; exact ⟨_, _, rfl⟩
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins <;> simp only [List.mem_singleton, List.not_mem_nil] at hins
      subst hins; exact ⟨_, _, rfl⟩
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins
    · split at hins
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · simp at hins

private theorem scheduleParallelMoves_all_op (l : FrameLayout) (callerInArgs : Nat) :
    ∀ fuel pending, ∀ ins ∈ scheduleParallelMoves l callerInArgs fuel pending, ∃ o args, ins = .op o args
  | 0, _, _, h => by simp [scheduleParallelMoves] at h
  | _ + 1, [], _, h => by simp [scheduleParallelMoves] at h
  | fuel + 1, p0 :: tail, ins, hins => by
      simp only [scheduleParallelMoves] at hins
      cases hpick : pickReadyMove (p0 :: tail) (p0 :: tail) with
      | some pr =>
          obtain ⟨⟨d, s⟩, rest⟩ := pr
          simp only [hpick, List.mem_append] at hins
          rcases hins with h1 | h2
          · exact emitSingleMove_all_op l callerInArgs d s ins h1
          · exact scheduleParallelMoves_all_op l callerInArgs fuel rest ins h2
      | none =>
          obtain ⟨d₀, s₀⟩ := p0
          simp only [hpick, List.mem_append] at hins
          rcases hins with (h1 | h2) | h3
          · exact emitSingleMove_all_op l callerInArgs (.reg tailCycleScratch) d₀ ins h1
          · exact emitSingleMove_all_op l callerInArgs d₀ s₀ ins h2
          · exact scheduleParallelMoves_all_op l callerInArgs fuel _ ins h3

private theorem epilogue_all_op (l : FrameLayout) :
    ∀ ins ∈ epilogue l, ∃ o args, ins = .op o args := by
  intro ins hins
  unfold epilogue at hins
  cases hpp : pushPopPads? l with
  | some bp =>
      obtain ⟨botPad, topPad⟩ := bp
      simp only [hpp, List.mem_append] at hins
      rcases hins with (h1 | h2) | h3
      · split at h1 <;> simp at h1
        subst h1; exact ⟨_, _, rfl⟩
      · obtain ⟨⟨r, o⟩, -, rfl⟩ := List.mem_map.1 h2
        exact ⟨_, _, rfl⟩
      · split at h3 <;> simp at h3
        subst h3; exact ⟨_, _, rfl⟩
  | none =>
      simp only [hpp, List.mem_append] at hins
      rcases hins with h1 | h2
      · obtain ⟨⟨r, o⟩, -, rfl⟩ := List.mem_map.1 h1
        exact ⟨_, _, rfl⟩
      · split at h2 <;> simp at h2
        subst h2; exact ⟨_, _, rfl⟩

/-- D20 compliance: `emitStackTailTransfer` emits exclusively linear `.op` instructions
and a direct `.tailCall p.target` terminator encoded as `jmp rel32` (zero indirect jumps). -/
theorem emitStackTailTransfer_d20 (p : StackTailPlan) :
    (∀ ins ∈ (emitStackTailTransfer p).1, ∃ o args, ins = .op o args) ∧
    (emitStackTailTransfer p).2 = .tailCall p.target ∧
    Encode.encodeTerminator (emitStackTailTransfer p).2 =
      Encode.rel32 Op.jmpRel32 (.block p.target) := by
  refine ⟨fun ins hins => ?_, rfl, rfl⟩
  simp only [emitStackTailTransfer, List.mem_append] at hins
  rcases hins with h1 | h2
  · exact scheduleParallelMoves_all_op p.layout p.callerInArgs _ _ ins h1
  · exact epilogue_all_op p.layout ins h2

/-- 16-byte stack alignment preservation: restoring `rsp₀ = sp + p.layout.size`
preserves SysV function-entry alignment (`(rsp₀.toNat + 8) % 16 = 0`) for both
framed (`sp.toNat % 16 = 0`) and frameless (`size = 0`, `(sp.toNat + 8) % 16 = 0`) callers. -/
theorem emitStackTailTransfer_align16 {a : Facts} {p : StackTailPlan}
    (hcheck : checkStackTailTransfer a p = true) {sp : Word}
    (hnoWrap : sp.toNat + p.layout.size + 8 ≤ 2 ^ 64)
    (hpre : if p.layout.size = 0 then (sp.toNat + 8) % 16 = 0 else sp.toNat % 16 = 0) :
    ((sp + UInt64.ofNat p.layout.size).toNat + 8) % 16 = 0 := by
  have hs := (checkStackTailTransfer_spec hcheck).sound
  rw [addr_toNat (by omega)]
  by_cases hz : p.layout.size = 0
  · simp only [hz, ↓reduceIte] at hpre
    simpa [hz] using hpre
  · simp only [hz, ↓reduceIte] at hpre
    have hal := hs.aligned16 hz
    omega

/-- Constant `O(1)` stack depth across arbitrary `iters` tail-call iterations:
whenever each single tail-recursive iteration preserves `rsp = rsp₀` and `returns`
(as established by prologue + body + `emitStackTailTransfer_sound`), `iters` iterations
execute in checked `SafeSteps` ending at the exact same `rsp₀` and `returns` (zero stack
growth, independent of `iters`). -/
theorem emitStackTailTransfer_o1_stack_depth {cs : Checked} {entry : BlockId}
    {returns : List ReturnFrame} {rsp₀ : Word}
    (Inv : Core → Holes → Prop)
    (hInvRsp : ∀ core holes, Inv core holes → core.readReg .rsp = rsp₀)
    (hstep : ∀ core holes, Inv core holes →
      ∃ n core' holes',
        SafeSteps Runtime.rejecting cs n holes (inFrame core entry 0 returns) holes'
          (inFrame core' entry 0 returns) ∧
        Inv core' holes') :
    ∀ (_ : Nat) {core : Core} {holes : Holes}, Inv core holes →
      ∃ n core' holes',
        SafeSteps Runtime.rejecting cs n holes (inFrame core entry 0 returns) holes'
          (inFrame core' entry 0 returns) ∧
        core'.readReg .rsp = rsp₀ ∧
        Inv core' holes'
  | 0, core, holes, hinv =>
      ⟨0, core, holes, SafeSteps.refl holes _, hInvRsp core holes hinv, hinv⟩
  | iters + 1, core, holes, hinv => by
      obtain ⟨n₁, core₁, holes₁, hs₁, hinv₁⟩ := hstep core holes hinv
      obtain ⟨n₂, core₂, holes₂, hs₂, hrsp₂, hinv₂⟩ :=
        emitStackTailTransfer_o1_stack_depth Inv hInvRsp hstep iters hinv₁
      exact ⟨n₁ + n₂, core₂, holes₂, hs₁.append hs₂, hrsp₂, hinv₂⟩

end IxCC.Xv.Stacking.Proof
