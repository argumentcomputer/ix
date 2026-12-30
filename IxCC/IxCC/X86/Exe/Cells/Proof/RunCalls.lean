import IxCC.X86.Exe.Cells.Proof.RunArgs
import IxCC.X86.Exe.Machine.Proof.Glue

/-! # The cells shell's two calls

The cells shell calls `cx_init` from block 8 and the root from block 10, each with the stack
pointer at `stackTop` (`r13`) and returning to the instruction after the call. This file gives the
drivers of the two calls (`cellsInitDriver`, `cellsRootSite`) and the shell's side of each:

* `cells_callInit_at`: block 8 to `cx_init`'s call (`AtCall`);
* `cells_init_back`: from `cx_init`'s return, a nonzero status is reported (block 33) and status 0
  reaches the placement (block 50) in `ArgsDone`, with the memory `cx_init` left;
* `cells_callRoot_at`: block 10 with the slot words `ws` to the root's call on `ws`;
* `cells_root_back`: from the root's return, a nonzero status is reported and status 0 reaches
  block 12 with the returned word in `rdx`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (ReportsMsg writeSeq_nil failMessage)
open IxCC.X86.Exe.Shell (blockOffset instrOffset)
open SB CB

private theorem sx_ofNat' {d : Nat} (hd : d < 2 ^ 31) : signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
  have hd32 : (UInt32.ofNat d).toNat = d := UInt32.toNat_ofNat_of_lt' (by show d < 4294967296; omega)
  have hlt32 : UInt32.ofNat d < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, hd32]; show d < 2147483648; omega
  simp only [signExtend32, hlt32, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, hd32, toNat_small (by omega)]

/-- The end of block `b` (where its terminator starts) lies in the file. -/
theorem ShellAt.term_lt (P : ShellAt) {b : Nat} (hb : b < P.prog.blocks.size) :
    fileBase + (P.origin + blockOffset P.prog b + instrOffset (blockAt P.prog b) (blockAt P.prog b).instructions.size) <
      fileBase + P.image.size := by
  have ht := P.valid.term b _ (P.get hb)
  cases h : (blockAt P.prog b).terminator with
  | ret =>
    rw [h] at ht
    have := decodeAt_lt (decodes_some ht)
    omega
  | jump target =>
    rw [h] at ht
    simp only [Shell.terminatorMatches, Shell.targets, Bool.and_eq_true] at ht
    have := decodeAt_lt (decodes_some ht.2)
    omega
  | branch o args cond yes no kind =>
    rw [h] at ht
    cases kind with
    | rel32 =>
      simp only [Shell.terminatorMatches, Bool.and_eq_true] at ht
      have := decodeAt_lt (decodes_some ht.1.1)
      omega
    | fall =>
      simp [Shell.terminatorMatches] at ht
  | tailCall target =>
    rw [h] at ht
    simp only [Shell.terminatorMatches, Shell.targets, Bool.and_eq_true] at ht
    have := decodeAt_lt (decodes_some ht.2)
    omega
  | externBlob _ =>
    rw [h] at ht
    simp [Shell.terminatorMatches] at ht

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-- The address of instruction `j` of block `b` of the cells shell, as a natural. -/
def cellsRet (b j : Nat) : Nat :=
  fileBase + (ce.plan.placement.shellOffset + blockOffset (cellsAt ce).prog b +
    instrOffset (blockAt (cellsAt ce).prog b) j)

theorem cellsRet_addr (b j : Nat) : (cellsAt ce).addr b j = UInt64.ofNat (cellsRet ce b j) := rfl

private theorem hb8 : blockAt (cellsAt ce).prog 8 = blockAt (X86.Exe.shell (cellsSpec ce)) 8 :=
  (cellsExeAt ce).block 8 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hb10 : blockAt (cellsAt ce).prog 10 = blockAt (X86.Exe.shell (cellsSpec ce)) 10 :=
  (cellsExeAt ce).block 10 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hb11 : blockAt (cellsAt ce).prog 11 = blockAt (X86.Exe.shell (cellsSpec ce)) 11 :=
  (cellsExeAt ce).block 11 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hb9 : blockAt (cellsAt ce).prog 9 =
    ⟨#[mI .rsp input.layout.shellTop], ifNz .rax 33 50⟩ := by
  rw [cellsAt_prog]; exact CBk.block_initBack _

private theorem cellsRet_lt {b : Nat} (hb : b < 103) {j : Nat}
    (hj : (blockAt (cellsAt ce).prog b).instructions.size = j) : cellsRet ce b j < dataBase := by
  have ff := cellsFileFacts ce
  have h := ShellAt.term_lt (cellsAt ce) (b := b) (by rw [cellsAt_size]; exact hb)
  rw [hj] at h
  have := ff.below
  simp only [cellsAt_image, ff.size] at h
  unfold cellsRet
  exact Nat.lt_of_lt_of_le h this

private theorem cellsRet_text (b j : Nat) :
    fileBase + ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ cellsRet ce b j := by
  have ff := cellsFileFacts ce
  have := ff.textEnd; have := ff.dataEnd
  unfold cellsRet
  omega

/-! ## The drivers -/

/-- The driver of `cx_init`'s call at block 8 (return address: block 8's end), from the state
`s₀` at the call. -/
def cellsInitDriver (s₀ : ByteEval.State) : Driver :=
  { input.layout.driverAt ce.plan.placement.textOffset (cellsRet ce 8 10)
      s₀.core.memory.bytes s₀.flags s₀.core.registers with
    otherXmm := s₀.core.xmms, otherZmm := s₀.core.zmms }

/-- The root's call site at block 10 (return address: block 10's end), from the core `c` at
block 10's start and the flags `fl` there: the registers `c`'s with `r10` and `r11` zero (the
shell clears them). -/
def cellsRootSite (c : Core) (fl : ByteEval.Flags) : Driver.Site :=
  ⟨UInt64.ofNat (cellsRet ce 10 10), fl, (c.registers.set .r10 0).set .r11 0, c.xmms, c.zmms⟩

theorem cellsInitDriver_ok (s₀ : ByteEval.State) :
    (cellsInitDriver ce s₀).Ok ce.plan.placement.textSize := by
  have ff := cellsFileFacts ce
  have hhi : cellsRet ce 8 10 < dataBase :=
    cellsRet_lt ce (by decide) (by rw [hb8, Plain.PB.block_callInit]; rfl)
  have h := (input.layout.driverAt_canonicalOk ff.layoutCheck (cellsRet_text ce 8 10) hhi
    s₀.core.memory.bytes s₀.flags s₀.core.registers).toOk
  exact ⟨h.aligned, h.minSize, h.below, h.spAlign, h.spTop, h.budgetMin, h.spLow, h.apart, h.retOut⟩

theorem cellsRootDriver_ok (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) :
    ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).Ok ce.plan.placement.textSize := by
  have ff := cellsFileFacts ce
  have hhi : cellsRet ce 10 10 < dataBase :=
    cellsRet_lt ce (by decide) (by rw [hb10, Plain.PB.block_callRoot]; rfl)
  have h := (input.layout.driverAt_canonicalOk ff.layoutCheck (cellsRet_text ce 10 10) hhi
    s₀.core.memory.bytes fl c.registers).toOk
  exact (cellsInitDriver_ok ce s₀).withSite h.retOut

theorem cells_sp_add8 (s₀ : ByteEval.State) :
    (cellsInitDriver ce s₀).sp + 8 = UInt64.ofNat input.layout.stackTop := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  show UInt64.ofNat (input.layout.stackTop - 8) + UInt64.ofNat 8 = UInt64.ofNat input.layout.stackTop
  rw [← UInt64.ofNat_add, Nat.sub_add_cancel (by omega)]

private theorem cellsInitDriver_ctx_sub48 (s₀ : ByteEval.State) :
    (cellsInitDriver ce s₀).ctx - 48 = UInt64.ofNat input.layout.regionStart + 16 := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  show ((UInt64.ofNat input.layout.regionStart + 64) - 48).toNat = (UInt64.ofNat input.layout.regionStart + 16).toNat
  have h64 : (UInt64.ofNat input.layout.regionStart + 64).toNat = input.layout.regionStart + 64 := by
    rw [show (64 : Word) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h64, show (48 : Word).toNat = 48 from rfl]; omega),
    h64, show (48 : Word).toNat = 48 from rfl,
    show (16 : Word) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  omega

/-- The calls map neither the bytes outside the data segments nor the shell's scratch area. -/
theorem cellsInitDriver_unmapped (s₀ : ByteEval.State) {a : Word}
    (h : OutsideSegments input.layout.segments a ∨
      (input.layout.stackTop ≤ a.toNat ∧ a.toNat < input.layout.shellTop)) :
    (cellsInitDriver ce s₀).mapped a = false := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have e1 : (cellsInitDriver ce s₀).region.toNat = input.layout.regionStart :=
    toNat_small (show input.layout.regionStart < 2 ^ 64 by omega)
  have e2 : (cellsInitDriver ce s₀).size.toNat = input.layout.region :=
    toNat_small (show input.layout.region < 2 ^ 64 by omega)
  have e3 : (cellsInitDriver ce s₀).sp.toNat = input.layout.stackTop - 8 :=
    toNat_small (show input.layout.stackTop - 8 < 2 ^ 64 by omega)
  have e4 : (cellsInitDriver ce s₀).budget.toNat = input.layout.budget :=
    toNat_small (show input.layout.budget < 2 ^ 64 by omega)
  simp only [Driver.mapped, Driver.inRegion, Driver.inStack, e1, e2, e3, e4,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with h | h
  · have h1 := h (dataBase, input.layout.stackArea) (by simp [Layout.segments])
    have h2 := h (input.layout.regionStart, input.layout.regionArea) (by simp [Layout.segments])
    simp only at h1 h2
    omega
  · omega

/-- A file byte lies outside the data segments. -/
theorem cells_file_outside {i : Nat} (hi : i < ce.bytes.size) :
    OutsideSegments input.layout.segments (UInt64.ofNat (fileBase + i)) := by
  have ff := cellsFileFacts ce
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have hbel := ff.below
  rw [ff.size] at hi
  intro seg hseg
  simp only [Layout.segments, List.mem_cons, List.not_mem_nil, or_false] at hseg
  rw [toNat_small (by omega)]
  rcases hseg with rfl | rfl <;> (left; omega)

/-! ## `cx_init` (blocks 8 and 9) -/

/-- **From block 8 to `cx_init`'s call**: the budget stored at `region + 16`, the call's
registers set, and the process at the call in `AtCall` for `cellsInitDriver` at that state. -/
theorem cells_callInit_at {core : Core} {fl : ByteEval.Flags}
    (hr13 : core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cellsAt ce).addr 8 0, fl⟩ σ) :
    σ = [] ∨ ∃ s₀ n', TraceN ce.bytes n' s₀ σ ∧
      s₀.core.memory = core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
        (UInt64.ofNat input.layout.budget) ∧
      (∀ r ∈ SysV.calleeSaved, s₀.core.readReg r = core.readReg r) ∧
      (cellsInitDriver ce s₀).initBytes = s₀.core.memory.bytes ∧
      AtCall ce.bytes input.object Rt.Procs.initSymbol (cellsInitDriver ce s₀)
        [(cellsInitDriver ce s₀).size, (cellsInitDriver ce s₀).budget] (cellsInitDriver ce s₀).initBytes s₀ := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have h8 : 8 < (cellsAt ce).prog.blocks.size := by rw [cellsAt_size]; decide
  have e0 := ShellAt.step_movI (P := cellsAt ce) (b := 8) (j := 0) h8 (r := .rax) (v := input.layout.budget)
    (by rw [hb8, Plain.PB.block_callInit]; rfl) core fl
  let c0 := core.setReg .rax (UInt64.ofNat input.layout.budget)
  rcases TraceN.through (run_one e0) ht with rfl | ⟨-, ht0⟩
  · exact .inl rfl
  rcases ShellAt.step_store64 (P := cellsAt ce) (b := 8) (j := 1) h8 (by rw [hb8, Plain.PB.block_callInit]; rfl)
      c0 fl with ⟨mem1, hw1, e1⟩ | ⟨_, efault⟩
  · let c1 : Core := { c0 with memory := mem1 }
    have e2 := ShellAt.step_movR (P := cellsAt ce) (b := 8) (j := 2) h8 (d := .rdi) (s := .r14)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c1 fl
    rw [show c1.readReg .r14 = UInt64.ofNat input.layout.regionStart from hr14] at e2
    let c2 := c1.setReg .rdi (UInt64.ofNat input.layout.regionStart)
    have e3 := ShellAt.step_movI (P := cellsAt ce) (b := 8) (j := 3) h8 (r := .rsi) (v := input.layout.region)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c2 fl
    let c3 := c2.setReg .rsi (UInt64.ofNat input.layout.region)
    have e4 := ShellAt.step_movI (P := cellsAt ce) (b := 8) (j := 4) h8 (r := .rdx) (v := input.layout.budget)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c3 fl
    let c4 := c3.setReg .rdx (UInt64.ofNat input.layout.budget)
    have e5 := ShellAt.step_movI (P := cellsAt ce) (b := 8) (j := 5) h8 (r := .rcx) (v := 0)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c4 fl
    let c5 := c4.setReg .rcx 0
    have e6 := ShellAt.step_movI (P := cellsAt ce) (b := 8) (j := 6) h8 (r := .r8) (v := 0)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c5 fl
    let c6 := c5.setReg .r8 0
    have e7 := ShellAt.step_movI (P := cellsAt ce) (b := 8) (j := 7) h8 (r := .r9) (v := 0)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c6 fl
    let c7 := c6.setReg .r9 0
    have e8 := ShellAt.step_movR (P := cellsAt ce) (b := 8) (j := 8) h8 (d := .rsp) (s := .r13)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) c7 fl
    rw [show c7.readReg .r13 = UInt64.ofNat input.layout.stackTop from hr13] at e8
    let c8 := c7.setReg .rsp (UInt64.ofNat input.layout.stackTop)
    have hrun8 := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7) (run_one e8)))))))
    rcases TraceN.through hrun8 ht0 with rfl | ⟨-, ht1⟩
    · exact .inl rfl
    let s₀ : ByteEval.State := ⟨c8, (cellsAt ce).addr 8 9, fl⟩
    let D0 := cellsInitDriver ce s₀
    have hmem1Eq : mem1 = core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
        (UInt64.ofNat input.layout.budget) := by
      have heval : (SB.at_ .r14 16).eval c0 = UInt64.ofNat input.layout.regionStart + 16 := by
        rw [eval_at c0 .r14 (by decide)]; exact congrArg (· + 16) hr14
      rw [heval] at hw1; exact write?_ok hw1
    have hinitBytesEq : D0.initBytes = s₀.core.memory.bytes := by
      unfold Driver.initBytes
      rw [cellsInitDriver_ctx_sub48 ce s₀]
      funext a
      have hbud : D0.budget = UInt64.ofNat input.layout.budget := rfl
      have hinit : D0.init = mem1.bytes := rfl
      change _ = mem1.bytes a
      rw [hbud, hinit, hmem1Eq]
      exact congrFun (write_twice_bytes core.memory (fun _ => true) (fun _ => true)
        (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)) a
    obtain ⟨offInit, hoffInit, hcallsInit⟩ := cells_callsTo ce (b := 8) (j := 9) (by decide)
      (by rw [hb8, Plain.PB.block_callInit]; rfl) (s := s₀) rfl
    have hAtInit : AtCall ce.bytes input.object Rt.Procs.initSymbol D0 [D0.size, D0.budget] D0.initBytes s₀ := by
      refine ⟨⟨offInit, hoffInit, hcallsInit⟩, ?_, ?_, ?_, hinitBytesEq.symm, rfl, rfl, rfl⟩
      · show UInt64.ofNat (cellsRet ce 8 10) = (cellsAt ce).addr 8 9 + 5
        exact (next_addr (p := (cellsAt ce).prog) (origin := ce.plan.placement.shellOffset) (b := 8)
          (j := 9) (i := .callExport initSymbol) (by rw [hb8, Plain.PB.block_callInit]; rfl)).symm
      · intro reg hreg
        cases reg <;> simp [Driver.core, Driver.regs, D0, cellsInitDriver, Layout.driverAt, s₀,
          c8, c7, c6, c5, c4, c3, c2, c1, c0, Core.readReg, Core.setReg, Registers.set] at hreg ⊢
      · show c8.readReg .rsp = D0.sp + 8
        rw [show c8.readReg .rsp = UInt64.ofNat input.layout.stackTop from rfl]
        exact (cells_sp_add8 ce s₀).symm
    refine .inr ⟨s₀, _, ht1, hmem1Eq, ?_, hinitBytesEq, hAtInit⟩
    intro r hr
    simp [SysV.calleeSaved] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact .inl (TraceN.nil_of_step_fault efault ht0)

/-- **From `cx_init`'s return** (status `w`): a nonzero status is reported (`fail`, block 33);
status 0 sets `rsp` to `shellTop` and reaches the placement (block 50) with `cx_init`'s memory,
the callee-saved registers of block 8, and `ArgsDone` as at block 8. -/
theorem cells_init_back {sp0 : Word} {args : List (List Nat)} {ns : List Nat} {core : Core}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core) {s₀ : ByteEval.State}
    (hs0mem : s₀.core.memory = core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
      (UInt64.ofNat input.layout.budget))
    (hs0saved : ∀ r ∈ SysV.calleeSaved, s₀.core.readReg r = core.readReg r)
    (hinit : (cellsInitDriver ce s₀).initBytes = s₀.core.memory.bytes)
    {w : Word} {s₁ : ByteEval.State}
    (hr : Returned (cellsInitDriver ce s₀) (cellsInitDriver ce s₀).initBytes w s₁)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n s₁ σ) :
    (w ≠ 0 ∧ ReportsMsg input.arity (failMessage w) σ) ∨
    (w = 0 ∧ (σ = [] ∨ ∃ c fl n', TraceN ce.bytes n' ⟨c, (cellsAt ce).addr 50 0, fl⟩ σ ∧
      c.memory = s₁.core.memory ∧ (∀ r ∈ SysV.calleeSaved, c.readReg r = core.readReg r) ∧
      ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns c)) := by
  have hE := cellsExeAt ce
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hkeep : ∀ a, (OutsideSegments input.layout.segments a ∨
      (input.layout.stackTop ≤ a.toNat ∧ a.toNat < input.layout.shellTop)) →
      s₁.core.memory.bytes a = core.memory.bytes a := by
    intro a ha
    rw [hr.frame a (cellsInitDriver_unmapped ce s₀ ha), hinit, hs0mem]
    apply write_bytes_apart
    intro j hj heq
    have h1 := congrArg UInt64.toNat heq
    rw [show (16 : Word) = UInt64.ofNat 16 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
      toNat_small (by simp [Width.bytes] at hj; omega)] at h1
    simp [Width.bytes] at hj
    rcases ha with ha | ha
    · have h2 := ha (input.layout.regionStart, input.layout.regionArea) (by simp [Layout.segments])
      simp only at h2
      omega
    · omega
  have hfile1 : FileIn (cellsAt ce) s₁.core.memory := fun i hi =>
    (hkeep _ (.inl (cells_file_outside ce hi))).trans (hA.file i hi)
  have hsaved1 : ∀ r ∈ SysV.calleeSaved, s₁.core.readReg r = core.readReg r :=
    fun r h => (hr.saved r h).trans (hs0saved r h)
  have hrsp1 : s₁.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hr.rsp.trans (cells_sp_add8 ce s₀)
  have hr13_1 : s₁.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved1 .r13 (by simp [SysV.calleeSaved])).trans hA.r13
  have h8 : 8 < (cellsAt ce).prog.blocks.size := by rw [cellsAt_size]; decide
  have h9 : 9 < (cellsAt ce).prog.blocks.size := by rw [cellsAt_size]; decide
  have hc8 : Condition.holds .ne .w64 (s₁.core.readReg .rsp) (s₁.core.readReg .r13) = false := by
    rw [hrsp1, hr13_1]; simp [Condition.holds]
  obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cellsAt ce) (b := 8) (j := 10) h8
    (by rw [hb8, Plain.PB.block_callInit]; rfl) (by rw [hb8, Plain.PB.block_callInit]) s₁.core s₁.flags hc8
  have e1' : ByteEval.run ce.bytes fetchBase 3 s₁ = .ok ⟨s₁.core, (cellsAt ce).addr 9 0, f1⟩ := by
    have hrip : s₁.rip = (cellsAt ce).addr 8 10 := hr.rip
    rw [show s₁ = ⟨s₁.core, (cellsAt ce).addr 8 10, s₁.flags⟩ from by rw [← hrip]]; exact e1
  have e2 := ShellAt.step_movI (P := cellsAt ce) (b := 9) (j := 0) h9 (r := .rsp) (v := input.layout.shellTop)
    (by rw [hb9]; rfl) s₁.core f1
  let c2 := s₁.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax : c2.readReg .rax = w := hr.rax
  by_cases hw : w = 0
  · refine .inr ⟨hw, ?_⟩
    obtain ⟨f3, e3⟩ := ShellAt.run_ifNz (P := cellsAt ce) (b := 9) (j := 1) h9 (by rw [hb9]; rfl)
      (by rw [hb9]; try rfl) c2 f1 (taken := false) (by rw [hax, hw]; rfl)
    rcases TraceN.through (run_comp e1' (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact .inl rfl
    have hreg : ∀ r, r ≠ .rsp → c2.readReg r = s₁.core.readReg r := by
      intro r hr'; cases r <;> first | exact absurd rfl hr' | rfl
    have hsv : ∀ r ∈ SysV.calleeSaved, c2.readReg r = core.readReg r := fun r h =>
      (hreg r (by intro e; subst e; simp [SysV.calleeSaved] at h)).trans (hsaved1 r h)
    refine .inr ⟨c2, _, _, ht1, rfl, hsv, ?_⟩
    have hmem : c2.memory = s₁.core.memory := rfl
    refine ⟨(hsv .rbp (by simp [SysV.calleeSaved])).trans hA.rbp,
      (hsv .r12 (by simp [SysV.calleeSaved])).trans hA.r12,
      (hsv .r13 (by simp [SysV.calleeSaved])).trans hA.r13,
      (hsv .r14 (by simp [SysV.calleeSaved])).trans hA.r14, rfl, ?_, hfile1, ?_⟩
    · intro k hk
      have hst : (cellsSpec ce).layout.stackTop = input.layout.stackTop := rfl
      rw [hmem, ← hA.slots k hk]
      apply Memory.readLittle_congr
      intro j hj
      apply hkeep
      right
      rw [← UInt64.ofNat_add, toNat_small (by simp [Width.bytes] at hj; omega)]
      simp [Width.bytes] at hj
      omega
    · exact argBlock_congr (fun a ha => hkeep a (.inl ha.1)) hA.argv
  · refine .inl ⟨hw, ?_⟩
    obtain ⟨f3, e3⟩ := ShellAt.run_ifNz (P := cellsAt ce) (b := 9) (j := 1) h9 (by rw [hb9]; rfl)
      (by rw [hb9]; try rfl) c2 f1 (taken := true) (by rw [hax]; simpa using hw)
    rcases TraceN.through (run_comp e1' (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    have hp := exe_fail_path hE (core := c2) hfile1 ht1
    rw [hax] at hp
    exact hp

/-! ## The root (blocks 10 and 11) -/

/-- **From block 10 to the root's call**: with the slot words `ws` at `stackTop`, the next nine
instructions reach the root's call in `AtCall` on `ws` for the root's site of `c` and `fl` (any
`s₀` gives the init driver's layout), or fault on memory. -/
theorem cells_callRoot_at (s₀ : ByteEval.State) {c : Core} {fl : ByteEval.Flags} {ws : List Word}
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hslots : ∀ k < 5, c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) = ws.getD k 0) :
    (∃ s₂, ByteEval.run ce.bytes fetchBase 9 ⟨c, (cellsAt ce).addr 10 0, fl⟩ = .ok s₂ ∧
      AtCall ce.bytes input.object input.root ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl))
        ws c.memory.bytes s₂) ∨
    FaultsWithin ce.bytes ⟨c, (cellsAt ce).addr 10 0, fl⟩ 9 := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have h10 : 10 < (cellsAt ce).prog.blocks.size := by rw [cellsAt_size]; decide
  have hevalSlot : ∀ (k : Core) (d : Nat), k.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      d < 2 ^ 31 → (SB.at_ .rbp d).eval k = UInt64.ofNat (input.layout.stackTop + d) := by
    intro k d hrb hd'
    rw [eval_at k .rbp (sx_ofNat' hd'), hrb, ← UInt64.ofNat_add]
  have e0 := ShellAt.step_movR (P := cellsAt ce) (b := 10) (j := 0) h10 (d := .rdi) (s := .r14)
    (by rw [hb10, Plain.PB.block_callRoot]; rfl) c fl
  rw [hr14] at e0
  let k3 := c.setReg .rdi (UInt64.ofNat input.layout.regionStart)
  rcases ShellAt.step_load64 (P := cellsAt ce) (b := 10) (j := 1) h10 (by rw [hb10, Plain.PB.block_callRoot]; rfl)
      k3 fl with ⟨v0, hv0, e5⟩ | ⟨f, ef⟩
  · let k4 := k3.setReg .rsi v0
    rcases ShellAt.step_load64 (P := cellsAt ce) (b := 10) (j := 2) h10
        (by rw [hb10, Plain.PB.block_callRoot]; rfl) k4 fl with ⟨v1, hv1, e6⟩ | ⟨f, ef⟩
    · let k5 := k4.setReg .rdx v1
      rcases ShellAt.step_load64 (P := cellsAt ce) (b := 10) (j := 3) h10
          (by rw [hb10, Plain.PB.block_callRoot]; rfl) k5 fl with ⟨v2, hv2, e7⟩ | ⟨f, ef⟩
      · let k6 := k5.setReg .rcx v2
        rcases ShellAt.step_load64 (P := cellsAt ce) (b := 10) (j := 4) h10
            (by rw [hb10, Plain.PB.block_callRoot]; rfl) k6 fl with ⟨v3, hv3, e8⟩ | ⟨f, ef⟩
        · let k7 := k6.setReg .r8 v3
          rcases ShellAt.step_load64 (P := cellsAt ce) (b := 10) (j := 5) h10
              (by rw [hb10, Plain.PB.block_callRoot]; rfl) k7 fl with ⟨v4, hv4, e9⟩ | ⟨f, ef⟩
          · let k8 := k7.setReg .r9 v4
            have e10 := ShellAt.step_movI (P := cellsAt ce) (b := 10) (j := 6) h10 (r := .r10) (v := 0)
              (by rw [hb10, Plain.PB.block_callRoot]; rfl) k8 fl
            let k9 := k8.setReg .r10 0
            have e11 := ShellAt.step_movI (P := cellsAt ce) (b := 10) (j := 7) h10 (r := .r11) (v := 0)
              (by rw [hb10, Plain.PB.block_callRoot]; rfl) k9 fl
            let k10 := k9.setReg .r11 0
            have e12 := ShellAt.step_movR (P := cellsAt ce) (b := 10) (j := 8) h10 (d := .rsp) (s := .r13)
              (by rw [hb10, Plain.PB.block_callRoot]; rfl) k10 fl
            rw [show k10.readReg .r13 = UInt64.ofNat input.layout.stackTop from hr13] at e12
            let k11 := k10.setReg .rsp (UInt64.ofNat input.layout.stackTop)
            have hrun9 : ByteEval.run ce.bytes fetchBase 9 ⟨c, (cellsAt ce).addr 10 0, fl⟩ =
                .ok ⟨k11, (cellsAt ce).addr 10 9, fl⟩ :=
              run_comp (run_one e0) (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7)
                (run_comp (run_one e8) (run_comp (run_one e9) (run_comp (run_one e10)
                  (run_comp (run_one e11) (run_one e12))))))))
            have hv0Eq : v0 = ws.getD 0 0 := by
              rw [read64?_value hv0, hevalSlot k3 0 hrbp (by decide)]; exact hslots 0 (by decide)
            have hv1Eq : v1 = ws.getD 1 0 := by
              rw [read64?_value hv1, hevalSlot k4 8 hrbp (by decide)]; exact hslots 1 (by decide)
            have hv2Eq : v2 = ws.getD 2 0 := by
              rw [read64?_value hv2, hevalSlot k5 16 hrbp (by decide)]; exact hslots 2 (by decide)
            have hv3Eq : v3 = ws.getD 3 0 := by
              rw [read64?_value hv3, hevalSlot k6 24 hrbp (by decide)]; exact hslots 3 (by decide)
            have hv4Eq : v4 = ws.getD 4 0 := by
              rw [read64?_value hv4, hevalSlot k7 32 hrbp (by decide)]; exact hslots 4 (by decide)
            obtain ⟨off, hoff, hcalls⟩ := cells_callsTo ce (b := 10) (j := 9) (by decide)
              (by rw [hb10, Plain.PB.block_callRoot]; rfl) (s := ⟨k11, (cellsAt ce).addr 10 9, fl⟩) rfl
            refine .inl ⟨⟨k11, (cellsAt ce).addr 10 9, fl⟩, hrun9, ⟨off, hoff, hcalls⟩, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
            · show UInt64.ofNat (cellsRet ce 10 10) = (cellsAt ce).addr 10 9 + 5
              exact (next_addr (p := (cellsAt ce).prog) (origin := ce.plan.placement.shellOffset) (b := 10)
                (j := 9) (i := .callExport input.root) (by rw [hb10, Plain.PB.block_callRoot]; rfl)).symm
            · intro r hr'
              cases r with
              | rsp => exact absurd rfl hr'
              | rdi => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, cellsInitDriver, Layout.driverAt]
              | rsi => simp [k11, k10, k9, k8, k7, k6, k5, k4, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, hv0Eq]
              | rdx => simp [k11, k10, k9, k8, k7, k6, k5, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, hv1Eq]
              | rcx => simp [k11, k10, k9, k8, k7, k6, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, hv2Eq]
              | r8 => simp [k11, k10, k9, k8, k7, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, hv3Eq]
              | r9 => simp [k11, k10, k9, k8, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, hv4Eq]
              | _ => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, Core.readReg, Core.setReg, Registers.set,
                  Driver.withSite, Driver.core, Driver.regs, cellsRootSite]
            · show k11.readReg .rsp = ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).sp + 8
              exact (cells_sp_add8 ce s₀).symm
          · exact .inr ⟨5, by decide, _, f, run_comp (run_one e0) (run_comp (run_one e5) (run_comp (run_one e6)
              (run_comp (run_one e7) (run_one e8)))), ef⟩
        · exact .inr ⟨4, by decide, _, f, run_comp (run_one e0) (run_comp (run_one e5) (run_comp (run_one e6)
            (run_one e7))), ef⟩
      · exact .inr ⟨3, by decide, _, f, run_comp (run_one e0) (run_comp (run_one e5) (run_one e6)), ef⟩
    · exact .inr ⟨2, by decide, _, f, run_comp (run_one e0) (run_one e5), ef⟩
  · exact .inr ⟨1, by decide, _, f, run_one e0, ef⟩

/-- **From the root's return** (status `w`, from the bytes of `m`): a nonzero status is reported
(`fail`, block 33); status 0 sets `rsp` to `shellTop` and reaches block 12 with the returned
memory, the returned `rdx`, the callee-saved registers of block 10, and the file. -/
theorem cells_root_back (s₀ : ByteEval.State) {c : Core} {fl : ByteEval.Flags}
    (hr13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    {m : Memory} (hfile : FileIn (cellsAt ce) m) {w : Word} {s' : ByteEval.State}
    (hr : Returned ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)) m.bytes w s')
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n s' σ) :
    (w ≠ 0 ∧ ReportsMsg input.arity (failMessage w) σ) ∨
    (w = 0 ∧ (σ = [] ∨ ∃ c' fl' n', TraceN ce.bytes n' ⟨c', (cellsAt ce).addr 12 0, fl'⟩ σ ∧
      c'.memory = s'.core.memory ∧ c'.readReg .rdx = s'.core.readReg .rdx ∧
      c'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
      (∀ r ∈ SysV.calleeSaved, c'.readReg r = c.readReg r) ∧ FileIn (cellsAt ce) c'.memory)) := by
  have hE := cellsExeAt ce
  have hsaved : ∀ r ∈ SysV.calleeSaved, s'.core.readReg r = c.readReg r := by
    intro r h
    rw [hr.saved r h]
    simp [SysV.calleeSaved] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Driver.withSite, cellsRootSite, Registers.set, Core.readReg]
  have hfile1 : FileIn (cellsAt ce) s'.core.memory := by
    intro i hi
    have hu : ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).mapped (UInt64.ofNat (fileBase + i)) = false :=
      by rw [Driver.withSite_mapped]; exact cellsInitDriver_unmapped ce s₀ (.inl (cells_file_outside ce hi))
    rw [hr.frame _ hu]
    exact hfile i hi
  have hrsp1 : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hr.rsp.trans (cells_sp_add8 ce s₀)
  have hr13_1 : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved .r13 (by simp [SysV.calleeSaved])).trans hr13
  have h10 : 10 < (cellsAt ce).prog.blocks.size := by rw [cellsAt_size]; decide
  have h11 : 11 < (cellsAt ce).prog.blocks.size := by rw [cellsAt_size]; decide
  have hc : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
    rw [hrsp1, hr13_1]; simp [Condition.holds]
  obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cellsAt ce) (b := 10) (j := 10) h10
    (by rw [hb10, Plain.PB.block_callRoot]; rfl) (by rw [hb10, Plain.PB.block_callRoot]) s'.core s'.flags hc
  have e1' : ByteEval.run ce.bytes fetchBase 3 s' = .ok ⟨s'.core, (cellsAt ce).addr 11 0, f1⟩ := by
    have hrip : s'.rip = (cellsAt ce).addr 10 10 := hr.rip
    rw [show s' = ⟨s'.core, (cellsAt ce).addr 10 10, s'.flags⟩ from by rw [← hrip]]; exact e1
  have e2 := ShellAt.step_movI (P := cellsAt ce) (b := 11) (j := 0) h11 (r := .rsp) (v := input.layout.shellTop)
    (by rw [hb11, Plain.PB.block_rootBack]; rfl) s'.core f1
  let c2 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax : c2.readReg .rax = w := hr.rax
  by_cases hw : w = 0
  · refine .inr ⟨hw, ?_⟩
    obtain ⟨f3, e3⟩ := ShellAt.run_ifNz (P := cellsAt ce) (b := 11) (j := 1) h11
      (by rw [hb11, Plain.PB.block_rootBack]; rfl) (by rw [hb11, Plain.PB.block_rootBack]) c2 f1
      (taken := false) (by rw [hax, hw]; rfl)
    rcases TraceN.through (run_comp e1' (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact .inl rfl
    have hreg : ∀ r, r ≠ .rsp → c2.readReg r = s'.core.readReg r := by
      intro r hr'; cases r <;> first | exact absurd rfl hr' | rfl
    exact .inr ⟨c2, _, _, ht1, rfl, hreg .rdx (by decide), rfl,
      fun r h => (hreg r (by intro e; subst e; simp [SysV.calleeSaved] at h)).trans (hsaved r h), hfile1⟩
  · refine .inl ⟨hw, ?_⟩
    obtain ⟨f3, e3⟩ := ShellAt.run_ifNz (P := cellsAt ce) (b := 11) (j := 1) h11
      (by rw [hb11, Plain.PB.block_rootBack]; rfl) (by rw [hb11, Plain.PB.block_rootBack]) c2 f1
      (taken := true) (by rw [hax]; simpa using hw)
    rcases TraceN.through (run_comp e1' (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    have hp := exe_fail_path hE (core := c2) hfile1 ht1
    rw [hax] at hp
    exact hp

end

end IxCC.X86.Exe.Cells
