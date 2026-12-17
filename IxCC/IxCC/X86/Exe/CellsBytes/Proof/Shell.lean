import IxCC.X86.Exe.CellsBytes.Proof.Report
import IxCC.X86.Exe.Bytes.Proof.Build

/-! # Counted-cells standard-input shell: confinement, arguments, read loop, and cell builder

Proves the prefix of `CellsBytes.shell` identical to `Bytes.shell`:
- `cb_confine_run` (blocks 0–1);
- `cb_args_run` (block 2);
- `cb_read_loop` (blocks 3–7);
- `cb_build_loop` and `cb_build` (blocks 23–32), reusing `Bytes.LoopCtx`, `Bytes.LoopAt`,
  `Bytes.writeCells`, `Bytes.layList`, `Bytes.ReadRegs`, and `Bytes.BufferHolds`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.CellsBytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (writeSeq_nil)
open IxCC.X86.Exe.Bytes (ReportsMsg ReadRegs BufferHolds ByteRefused startedB ReadsTo fprogAddr
  inputCap inputBase heap heapEnd signedLt_zero sub_toNat_wrap LoopCtx LoopAt writeCells
  writeCells_addr writeCells_outside writeCells_snoc write3_bytes read8?_value cellBytes
  nilWord consHeader byteWord layList)
open IxCC.X86.Exe.Cells (ShellAt FileIn)

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

private theorem cb_lt49 {input : X86.Exe.Input} (ce : Certified input) {b : Nat} (hb : b < 49) :
    b < (cbAt ce).prog.blocks.size := by
  rw [cbAt_size]; omega

local macro "cbb " ce:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [cbAt_prog, cb_block_bytes (cbSpec $ce) (b := $b) (by decide) (by decide), $l:term]; try rfl))

private theorem cb_holds_eq (a b : Word) : Condition.holds .eq .w64 a b = (a == b) := by
  simp [Condition.holds]

private theorem cb_holds_ne (a b : Word) : Condition.holds .ne .w64 a b = (a != b) := by
  simp [Condition.holds]

private theorem cb_holds_unsignedLt (a b : Word) :
    Condition.holds .unsignedLt .w64 a b = decide (a.toNat < b.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

private theorem cb_holds_unsignedGt (a b : Word) :
    Condition.holds .unsignedGt .w64 a b = decide (b.toNat < a.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

private theorem cb_holds_unsignedGe (a b : Word) :
    Condition.holds .unsignedGe .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp [Condition.holds, UInt64.le_iff_toNat_le]

private theorem and7_toNat (v : Word) : (v &&& 7).toNat = v.toNat % 8 := by
  rw [UInt64.toNat_and, show (UInt64.toNat 7) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

section
variable {input : X86.Exe.Input} (ce : Certified input)
include ce

/-! ## Step 1: Confinement (blocks 0 and 1) -/

theorem cb_confine_run (core : Core) (fl : ByteEval.Flags) (hfile : FileIn (cbAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 0 0, fl⟩ σ) :
    ByteRefused (fileBase + ce.plan.placement.dataOffset) σ ∨
    σ <+: startedB (fileBase + ce.plan.placement.dataOffset) ∨
    ∃ core' fl' n' σ', σ = startedB (fileBase + ce.plan.placement.dataOffset) ++ σ' ∧
      TraceN ce.bytes n' ⟨core', (cbAt ce).addr 2 0, fl'⟩ σ' ∧
      core'.memory = core.memory ∧ core'.readReg .rsp = core.readReg .rsp := by
  let D := fileBase + ce.plan.placement.dataOffset
  have e1 := ShellAt.step_movI (P := cbAt ce) (b := 0) (j := 0) (cb_lt49 ce (by decide))
    (r := .rax) (v := 157) (by cbb ce 0 Bytes.BBk.block_start) core fl
  let k1 := core.setReg .rax 157
  have e2 := ShellAt.step_movI (P := cbAt ce) (b := 0) (j := 1) (cb_lt49 ce (by decide))
    (r := .rdi) (v := 38) (by cbb ce 0 Bytes.BBk.block_start) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := ShellAt.step_movI (P := cbAt ce) (b := 0) (j := 2) (cb_lt49 ce (by decide))
    (r := .rsi) (v := 1) (by cbb ce 0 Bytes.BBk.block_start) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := ShellAt.step_movI (P := cbAt ce) (b := 0) (j := 3) (cb_lt49 ce (by decide))
    (r := .rdx) (v := 0) (by cbb ce 0 Bytes.BBk.block_start) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := ShellAt.step_movI (P := cbAt ce) (b := 0) (j := 4) (cb_lt49 ce (by decide))
    (r := .r10) (v := 0) (by cbb ce 0 Bytes.BBk.block_start) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := ShellAt.step_movI (P := cbAt ce) (b := 0) (j := 5) (cb_lt49 ce (by decide))
    (r := .r8) (v := 0) (by cbb ce 0 Bytes.BBk.block_start) k5 fl
  let k6 := k5.setReg .r8 0
  have hrun0 := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
    (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6)))))
  obtain ⟨hd0, hb0, hnext0⟩ := ShellAt.syscall_at (P := cbAt ce) (b := 0) (j := 6) (cb_lt49 ce (by decide))
    (by cbb ce 0 Bytes.BBk.block_start) (s := ⟨k6, (cbAt ce).addr 0 6, fl⟩) rfl
  rcases TraceN.through hrun0 ht with rfl | ⟨-, ht1⟩
  · exact .inr (.inl List.nil_prefix)
  rcases TraceN.prctl (s := ⟨k6, (cbAt ce).addr 0 6, fl⟩) hd0 hb0 rfl rfl ht1 with
    rfl | ⟨r, rcx, r11, fl1, σ1, rfl, -, ht2⟩
  · exact .inr (.inl List.nil_prefix)
  let s2 := returned ⟨k6, (cbAt ce).addr 0 6, fl⟩ r rcx r11 fl1
  by_cases hr : r = 0
  · subst hr
    obtain ⟨f3, e7⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 0) (j := 7) (cb_lt49 ce (by decide))
      (by cbb ce 0 Bytes.BBk.block_start) (by cbb ce 0 Bytes.BBk.block_start) s2.core s2.flags
      (taken := false) rfl
    have e7' : ByteEval.run ce.bytes fetchBase 3 s2 = .ok ⟨s2.core, (cbAt ce).addr 1 0, f3⟩ := by
      have hs2 : s2 = ⟨s2.core, (cbAt ce).addr 0 7, s2.flags⟩ := by unfold s2 returned; dsimp only; rw [hnext0]
      rw [hs2]; exact e7
    rcases TraceN.through e7' ht2 with rfl | ⟨-, ht3⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    have g1 := ShellAt.step_movI (P := cbAt ce) (b := 1) (j := 0) (cb_lt49 ce (by decide))
      (r := .rax) (v := 317) (by cbb ce 1 Bytes.BBk.block_seccomp) s2.core f3
    let m1 := s2.core.setReg .rax 317
    have g2 := ShellAt.step_movI (P := cbAt ce) (b := 1) (j := 1) (cb_lt49 ce (by decide))
      (r := .rdi) (v := 1) (by cbb ce 1 Bytes.BBk.block_seccomp) m1 f3
    let m2 := m1.setReg .rdi 1
    have g3 := ShellAt.step_movI (P := cbAt ce) (b := 1) (j := 2) (cb_lt49 ce (by decide))
      (r := .rsi) (v := 0) (by cbb ce 1 Bytes.BBk.block_seccomp) m2 f3
    let m3 := m2.setReg .rsi 0
    have g4 := ShellAt.step_movI (P := cbAt ce) (b := 1) (j := 3) (cb_lt49 ce (by decide))
      (r := .rdx) (v := Bytes.fprogAddr D) (by cbb ce 1 Bytes.BBk.block_seccomp) m3 f3
    let m4 := m3.setReg .rdx (UInt64.ofNat (Bytes.fprogAddr D))
    have hrun1 := run_comp (run_one g1) (run_comp (run_one g2) (run_comp (run_one g3) (run_one g4)))
    obtain ⟨hd1, hb1, hnext1⟩ := ShellAt.syscall_at (P := cbAt ce) (b := 1) (j := 4) (cb_lt49 ce (by decide))
      (by cbb ce 1 Bytes.BBk.block_seccomp) (s := ⟨m4, (cbAt ce).addr 1 4, f3⟩) rfl
    rcases TraceN.through hrun1 ht3 with rfl | ⟨-, ht4⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    rcases TraceN.seccomp (s := ⟨m4, (cbAt ce).addr 1 4, f3⟩) hd1 hb1 rfl rfl rfl ht4 with
      rfl | ⟨r2, rcx2, r112, fl2, σ2, rfl, -, ht5⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    let s3 := returned ⟨m4, (cbAt ce).addr 1 4, f3⟩ r2 rcx2 r112 fl2
    by_cases hr2 : r2 = 0
    · subst hr2
      obtain ⟨f4, e8⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 1) (j := 5) (cb_lt49 ce (by decide))
        (by cbb ce 1 Bytes.BBk.block_seccomp) (by cbb ce 1 Bytes.BBk.block_seccomp) s3.core s3.flags
        (taken := false) rfl
      have e8' : ByteEval.run ce.bytes fetchBase 3 s3 = .ok ⟨s3.core, (cbAt ce).addr 2 0, f4⟩ := by
        have hs3 : s3 = ⟨s3.core, (cbAt ce).addr 1 5, s3.flags⟩ := by unfold s3 returned; dsimp only; rw [hnext1]
        rw [hs3]; exact e8
      rcases TraceN.through e8' ht5 with rfl | ⟨-, ht6⟩
      · exact .inr (.inl (List.prefix_refl _))
      exact .inr (.inr ⟨s3.core, f4, _, σ2, rfl, ht6, rfl, rfl⟩)
    · have hne2 : (s3.core.readReg .rax != 0) = true := by change (r2 != 0) = true; simpa using hr2
      obtain ⟨f4, e8⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 1) (j := 5) (cb_lt49 ce (by decide))
        (by cbb ce 1 Bytes.BBk.block_seccomp) (by cbb ce 1 Bytes.BBk.block_seccomp) s3.core s3.flags hne2
      have e8' : ByteEval.run ce.bytes fetchBase 2 s3 = .ok ⟨s3.core, (cbAt ce).addr 46 0, f4⟩ := by
        have hs3 : s3 = ⟨s3.core, (cbAt ce).addr 1 5, s3.flags⟩ := by unfold s3 returned; dsimp only; rw [hnext1]
        rw [hs3]; exact e8
      rcases TraceN.through e8' ht5 with rfl | ⟨-, ht6⟩
      · exact .inl (.inr ⟨r2, [], hr2, writeSeq_nil 2 _ _, List.prefix_refl _⟩)
      exact .inl (.inr ⟨r2, σ2, hr2, cb_report_path_at ce .confine rfl (core := s3.core) (fl := f4) hfile ht6,
        List.prefix_refl _⟩)
  · have hne1 : (s2.core.readReg .rax != 0) = true := by change (r != 0) = true; simpa using hr
    obtain ⟨f3, e7⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 0) (j := 7) (cb_lt49 ce (by decide))
      (by cbb ce 0 Bytes.BBk.block_start) (by cbb ce 0 Bytes.BBk.block_start) s2.core s2.flags hne1
    have e7' : ByteEval.run ce.bytes fetchBase 2 s2 = .ok ⟨s2.core, (cbAt ce).addr 46 0, f3⟩ := by
      have hs2 : s2 = ⟨s2.core, (cbAt ce).addr 0 7, s2.flags⟩ := by unfold s2 returned; dsimp only; rw [hnext0]
      rw [hs2]; exact e7
    rcases TraceN.through e7' ht2 with rfl | ⟨-, ht3⟩
    · exact .inl (.inl ⟨r, [], hr, writeSeq_nil 2 _ _, List.prefix_refl _⟩)
    exact .inl (.inl ⟨r, σ1, hr, cb_report_path_at ce .confine rfl (core := s2.core) (fl := f3) hfile ht3,
      List.prefix_refl _⟩)

/-! ## Step 2: Argument count (block 2) -/

theorem cb_args_run {args : List (List Nat)} {core : Core} {fl : ByteEval.Flags}
    (hab : ArgBlock core.memory (core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a))
    (hfile : FileIn (cbAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 2 0, fl⟩ σ) :
    ReportsMsg .count σ ∨
    (args = [] ∧ ∃ core' fl' n', TraceN ce.bytes n' ⟨core', (cbAt ce).addr 3 0, fl'⟩ σ ∧
      core'.memory = core.memory ∧ ReadRegs input core' 0) := by
  rcases ShellAt.step_load64 (P := cbAt ce) (b := 2) (j := 0) (cb_lt49 ce (by decide))
    (by cbb ce 2 Bytes.BBk.block_args) core fl with ⟨argcW, hargcW, e0⟩ | ⟨_, efault⟩
  · let a1 := core.setReg .rbx argcW
    have e1 := ShellAt.step_movI (P := cbAt ce) (b := 2) (j := 1) (cb_lt49 ce (by decide))
      (r := .rsp) (v := input.layout.shellTop) (by cbb ce 2 Bytes.BBk.block_args) a1 fl
    let a2 := a1.setReg .rsp (UInt64.ofNat input.layout.shellTop)
    have e2 := ShellAt.step_movI (P := cbAt ce) (b := 2) (j := 2) (cb_lt49 ce (by decide))
      (r := .rbp) (v := input.layout.stackTop) (by cbb ce 2 Bytes.BBk.block_args) a2 fl
    let a3 := a2.setReg .rbp (UInt64.ofNat input.layout.stackTop)
    have e3 := ShellAt.step_movI (P := cbAt ce) (b := 2) (j := 3) (cb_lt49 ce (by decide))
      (r := .r14) (v := input.layout.regionStart) (by cbb ce 2 Bytes.BBk.block_args) a3 fl
    let a4 := a3.setReg .r14 (UInt64.ofNat input.layout.regionStart)
    have e4 := ShellAt.step_movI (P := cbAt ce) (b := 2) (j := 4) (cb_lt49 ce (by decide))
      (r := .r13) (v := input.layout.stackTop) (by cbb ce 2 Bytes.BBk.block_args) a4 fl
    let a5 := a4.setReg .r13 (UInt64.ofNat input.layout.stackTop)
    have e5 := ShellAt.step_movI (P := cbAt ce) (b := 2) (j := 5) (cb_lt49 ce (by decide))
      (r := .r12) (v := inputBase input.layout) (by cbb ce 2 Bytes.BBk.block_args) a5 fl
    let a6 := a5.setReg .r12 (UInt64.ofNat (inputBase input.layout))
    have e6 := ShellAt.step_movI (P := cbAt ce) (b := 2) (j := 6) (cb_lt49 ce (by decide))
      (r := .r15) (v := 0) (by cbb ce 2 Bytes.BBk.block_args) a6 fl
    let a7 := a6.setReg .r15 (UInt64.ofNat 0)
    have hrun := run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6))))))
    rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
    · exact .inl (writeSeq_nil 2 _ _)
    have hargc : argcW = core.memory.read64 (core.readReg .rsp) := by
      have h := read64?_value hargcW; rw [h, eval_at core .rsp (by decide)]; simp
    obtain ⟨argc, hargc61, hargcRd, hcase, -⟩ := hab
    have hrbx : a7.readReg .rbx = UInt64.ofNat argc := by show argcW = _; rw [hargc, hargcRd]
    by_cases h1 : argc = 1
    · have hc : Condition.holds .ne .w64 (a7.readReg .rbx) (signExtend32 (UInt32.ofNat 1)) = false := by
        rw [cb_holds_ne, show signExtend32 (UInt32.ofNat 1) = 1 by decide, hrbx, h1]; rfl
      obtain ⟨f1, e7⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 2) (j := 7) (cb_lt49 ce (by decide))
        (by cbb ce 2 Bytes.BBk.block_args) (by cbb ce 2 Bytes.BBk.block_args) a7 fl hc
      rcases TraceN.through e7 ht1 with rfl | ⟨-, ht2⟩
      · exact .inl (writeSeq_nil 2 _ _)
      have hargs : args = [] := by
        rcases hcase with ⟨h0, _⟩ | h
        · omega
        · rw [h1] at h; exact List.length_eq_zero_iff.mp (by omega)
      refine .inr ⟨hargs, a7, f1, _, ht2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have hc : Condition.holds .ne .w64 (a7.readReg .rbx) (signExtend32 (UInt32.ofNat 1)) = true := by
        rw [hrbx]
        have hne : UInt64.ofNat argc ≠ 1 := by
          intro h; have := congrArg UInt64.toNat h; rw [toNat_small (by omega)] at this; exact h1 this
        rw [cb_holds_ne, show signExtend32 (UInt32.ofNat 1) = 1 by decide]; simpa using hne
      obtain ⟨f1, e7⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 2) (j := 7) (cb_lt49 ce (by decide))
        (by cbb ce 2 Bytes.BBk.block_args) (by cbb ce 2 Bytes.BBk.block_args) a7 fl hc
      rcases TraceN.through e7 ht1 with rfl | ⟨-, ht2⟩
      · exact .inl (writeSeq_nil 2 _ _)
      exact .inl (cb_report_path_at ce .count rfl (core := a7) (fl := f1) hfile ht2)
  · have := TraceN.nil_of_step_fault efault ht; subst this; exact .inl (writeSeq_nil 2 _ _)

/-! ## Step 3: Read loop (blocks 3–7) -/

omit ce in
/-- State reaching `callInit` (block 8) after reading `bs`. -/
def CbAtCallInit (ce : Certified input) (bs : List UInt8) (ρ : List Sys) : Prop :=
  ∃ core fl n, TraceN ce.bytes n ⟨core, (cbAt ce).addr 8 0, fl⟩ ρ ∧ ReadRegs input core bs.length ∧
    BufferHolds input core.memory bs ∧ FileIn (cbAt ce) core.memory ∧ bs.length < inputCap input.layout

theorem cb_read_loop : ∀ (fuel : Nat) (acc : List UInt8) {core : Core} {fl : ByteEval.Flags} {n : Nat}
    {σ : List Sys},
    inputCap input.layout - acc.length < fuel →
    ReadRegs input core acc.length →
    BufferHolds input core.memory acc →
    FileIn (cbAt ce) core.memory →
    acc.length ≤ inputCap input.layout →
    TraceN ce.bytes n ⟨core, (cbAt ce).addr 3 0, fl⟩ σ →
    (∃ out ρr, ReadsTo (inputCap input.layout) acc out ρr ∧ σ <+: ρr) ∨
    ∃ out ρr ρ', ReadsTo (inputCap input.layout) acc out ρr ∧ σ = ρr ++ ρ' ∧
      match out with
      | .full => ReportsMsg .tooLarge ρ'
      | .error => ReportsMsg .readFail ρ'
      | .eof bs => CbAtCallInit ce bs ρ'
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, acc, core, fl, n, σ, hfuel, hregs, hbuf, hfile, hcap, ht => by
    have hnum := cbBuffer_numbers ce
    have hL := cbLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    have e0 := ShellAt.step_movI (P := cbAt ce) (b := 3) (j := 0) (cb_lt49 ce (by decide))
      (r := .rax) (v := inputCap input.layout) (by cbb ce 3 Bytes.BBk.block_readHead) core fl
    let c0 := core.setReg .rax (UInt64.ofNat (inputCap input.layout))
    have hge : Condition.holds .unsignedGe .w64 (c0.readReg .r15) (c0.readReg .rax) =
        decide (inputCap input.layout ≤ acc.length) := by
      rw [cb_holds_unsignedGe]
      show decide ((UInt64.ofNat (inputCap input.layout)).toNat ≤ (core.readReg .r15).toNat) = _
      rw [hregs.r15, toNat_small (by omega), toNat_small (by omega)]
    by_cases hfull : inputCap input.layout ≤ acc.length
    · obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 3) (j := 1) (cb_lt49 ce (by decide))
        (by cbb ce 3 Bytes.BBk.block_readHead) (by cbb ce 3 Bytes.BBk.block_readHead) c0 fl
        (taken := true) (by rw [hge]; exact decide_eq_true hfull)
      rcases TraceN.through (run_comp (run_one e0) e1) ht with rfl | ⟨-, ht1⟩
      · exact .inl ⟨.full, [], .full hfull, List.nil_prefix⟩
      exact .inr ⟨.full, [], σ, .full hfull, rfl,
        cb_report_path_at ce .tooLarge rfl (core := c0) (fl := f1) hfile ht1⟩
    have hroom : acc.length < inputCap input.layout := by omega
    have hnilPre : ∃ out ρr, ReadsTo (inputCap input.layout) acc out ρr ∧ ([] : List Sys) <+: ρr :=
      ⟨.eof acc, _, .eof hroom, List.nil_prefix⟩
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 3) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 3 Bytes.BBk.block_readHead) (by cbb ce 3 Bytes.BBk.block_readHead) c0 fl
      (taken := false) (by rw [hge]; exact decide_eq_false hfull)
    rcases TraceN.through (run_comp (run_one e0) e1) ht with rfl | ⟨-, ht1⟩
    · exact .inl hnilPre
    have g0 := ShellAt.step_movI (P := cbAt ce) (b := 4) (j := 0) (cb_lt49 ce (by decide))
      (r := .rax) (v := 0) (by cbb ce 4 Bytes.BBk.block_readSys) c0 f1
    let d0 := c0.setReg .rax 0
    have g1 := ShellAt.step_movI (P := cbAt ce) (b := 4) (j := 1) (cb_lt49 ce (by decide))
      (r := .rdi) (v := 0) (by cbb ce 4 Bytes.BBk.block_readSys) d0 f1
    let d1 := d0.setReg .rdi 0
    have g2 := ShellAt.step_lea (P := cbAt ce) (b := 4) (j := 2) (cb_lt49 ce (by decide))
      (r := .rsi) (a := Cells.CB.atIdx .r12 0 .r15 .one) (by cbb ce 4 Bytes.BBk.block_readSys) d1 f1
    have hbuf0 : (Cells.CB.atIdx .r12 0 .r15 .one).eval d1 = UInt64.ofNat (inputBase input.layout + acc.length) := by
      have h12 : d1.readReg .r12 = UInt64.ofNat (inputBase input.layout) := hregs.r12
      have h15 : d1.readReg .r15 = UInt64.ofNat acc.length := hregs.r15
      simp only [MemAddr.eval, h12, IndexReg.gpr, h15, Scale.word]
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.mul_one, UInt64.add_zero, ← UInt64.ofNat_add]
    let d2 := d1.setReg .rsi (UInt64.ofNat (inputBase input.layout + acc.length))
    rw [hbuf0] at g2
    have g3 := ShellAt.step_movI (P := cbAt ce) (b := 4) (j := 3) (cb_lt49 ce (by decide))
      (r := .rdx) (v := inputCap input.layout) (by cbb ce 4 Bytes.BBk.block_readSys) d2 f1
    let d3 := d2.setReg .rdx (UInt64.ofNat (inputCap input.layout))
    obtain ⟨f4, g4⟩ := ShellAt.step_alu (P := cbAt ce) (b := 4) (j := 4) (cb_lt49 ce (by decide))
      (op := .sub) (w := .w64) (r := .rdx) (src := .reg .r15) (by cbb ce 4 Bytes.BBk.block_readSys) d3 f1
    have hcount : AluOp.sub.eval (d3.readReg .rdx) ((AluSource.reg .r15).eval d3) =
        UInt64.ofNat (inputCap input.layout - acc.length) := by
      show UInt64.ofNat (inputCap input.layout) - d3.readReg .r15 = _
      rw [show d3.readReg .r15 = UInt64.ofNat acc.length from hregs.r15]
      have hle : UInt64.ofNat acc.length ≤ UInt64.ofNat (inputCap input.layout) := by
        rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ hle, toNat_small (by omega), toNat_small (by omega),
        toNat_small (by omega)]
    let d4 := d3.setReg .rdx (UInt64.ofNat (inputCap input.layout - acc.length))
    have g4' : ByteEval.step ce.bytes fetchBase ⟨d3, (cbAt ce).addr 4 4, f1⟩ = .ok ⟨d4, (cbAt ce).addr 4 5, f4⟩ := by
      rw [← cbAt_image ce, g4, hcount] <;> rfl
    have hrunR := run_comp (run_one g0) (run_comp (run_one g1) (run_comp (run_one g2)
      (run_comp (run_one g3) (run_one g4'))))
    rcases TraceN.through hrunR ht1 with rfl | ⟨-, ht2⟩
    · exact .inl hnilPre
    obtain ⟨hdS, hbS, hnextS⟩ := ShellAt.syscall_at (P := cbAt ce) (b := 4) (j := 5) (cb_lt49 ce (by decide))
      (by cbb ce 4 Bytes.BBk.block_readSys) (s := ⟨d4, (cbAt ce).addr 4 5, f4⟩) rfl
    rcases TraceN.read (s := ⟨d4, (cbAt ce).addr 4 5, f4⟩) hdS hbS rfl ht2 with
      rfl | ⟨res, rcx, r11, fl3, data, fill, σ', rfl, hcnt, herr, -, ht3⟩
    · exact .inl hnilPre
    obtain ⟨cR, hcR⟩ : ∃ cR, cR = (returnedRead ⟨d4, (cbAt ce).addr 4 5, f4⟩ res rcx r11 fl3 data fill).core :=
      ⟨_, rfl⟩
    have hsR : returnedRead ⟨d4, (cbAt ce).addr 4 5, f4⟩ res rcx r11 fl3 data fill = ⟨cR, (cbAt ce).addr 4 6, fl3⟩ := by
      rw [hcR, ← hnextS] <;> rfl
    rw [hsR] at ht3
    have hrax : cR.readReg .rax = res := by rw [hcR]; exact Bytes.returnedRead_rax ..
    have hregsR : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → cR.readReg r = d4.readReg r := by
      intro r h1 h2 h3; rw [hcR]; exact Bytes.returnedRead_other _ _ _ _ _ _ _ r h1 h2 h3
    have hrdx : cR.readReg .rdx = UInt64.ofNat (inputCap input.layout - acc.length) :=
      hregsR .rdx (by decide) (by decide) (by decide)
    have hmemR : cR.memory = readInto core.memory (UInt64.ofNat (inputBase input.layout + acc.length))
        (UInt64.ofNat (inputCap input.layout - acc.length)) data fill := by rw [hcR]; rfl
    have hfileR : FileIn (cbAt ce) cR.memory := by
      intro i hi
      rw [cbAt_image] at hi ⊢
      rw [hmemR, readInto_apart]
      · exact hfile i hi
      · rw [sub_toNat_wrap (by omega) (by omega) (by omega), toNat_small (by omega)]; omega
    have hbufR : ∀ j < acc.length, cR.memory.bytes (UInt64.ofNat (inputBase input.layout + j)) = acc[j]! := by
      intro j hj
      rw [hmemR, readInto_apart]
      · exact hbuf j hj
      · rw [sub_toNat_wrap (by omega) (by omega) (by omega), toNat_small (by omega)]; omega
    have hlt := signedLt_zero res
    by_cases hneg : 2 ^ 63 ≤ res.toNat
    · obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 4) (j := 6) (cb_lt49 ce (by decide))
        (by cbb ce 4 Bytes.BBk.block_readSys) (by cbb ce 4 Bytes.BBk.block_readSys) cR fl3
        (taken := true) (by rw [hrax, hlt]; exact decide_eq_true hneg)
      have hdata : data = [] := herr hneg; subst hdata
      have hev : (⟨d4, (cbAt ce).addr 4 5, f4⟩ : ByteEval.State).core.readReg .rdi = 0 := rfl
      rw [hev]
      rcases TraceN.through e5 ht3 with rfl | ⟨-, ht4⟩
      · exact .inl ⟨.error, _, .error hroom hneg, List.prefix_refl _⟩
      exact .inr ⟨.error, _, σ', .error hroom hneg, rfl,
        cb_report_path_at ce .readFail rfl (core := cR) (fl := f5) hfileR ht4⟩
    have hres63 : res.toNat < 2 ^ 63 := by omega
    obtain ⟨hdlen, hdle⟩ := hcnt hres63
    have hev : (⟨d4, (cbAt ce).addr 4 5, f4⟩ : ByteEval.State).core.readReg .rdi = 0 := rfl
    rw [hev]
    obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 4) (j := 6) (cb_lt49 ce (by decide))
      (by cbb ce 4 Bytes.BBk.block_readSys) (by cbb ce 4 Bytes.BBk.block_readSys) cR fl3
      (taken := false) (by rw [hrax, hlt]; exact decide_eq_false hneg)
    have hdx : (⟨d4, (cbAt ce).addr 4 5, f4⟩ : ByteEval.State).core.readReg .rdx =
        UInt64.ofNat (inputCap input.layout - acc.length) := rfl
    rw [hdx, toNat_small (by omega)] at hdle
    have hpre1 : ∃ out ρr, ReadsTo (inputCap input.layout) acc out ρr ∧ [Sys.read 0 data res] <+: ρr := by
      by_cases hz0 : res.toNat = 0
      · have hd0 : data = [] := List.length_eq_zero_iff.mp (by omega); subst hd0
        have hr0 : res = 0 := UInt64.toNat_inj.mp (by rw [hz0]; rfl); subst hr0
        exact ⟨.eof acc, _, .eof hroom, List.prefix_refl _⟩
      · by_cases hroom' : (acc ++ data).length < inputCap input.layout
        · exact ⟨.eof (acc ++ data), _, .more hroom (by omega) hdle hdlen (.eof hroom'), ⟨[_], rfl⟩⟩
        · exact ⟨.full, _, .more hroom (by omega) hdle hdlen (.full (by simp [hdlen] at hroom' ⊢; omega)),
            List.prefix_refl _⟩
    rcases TraceN.through e5 ht3 with rfl | ⟨-, ht4⟩
    · exact .inl hpre1
    by_cases hz : res = 0
    · subst hz
      have hdnil : data = [] := List.length_eq_zero_iff.mp (by rw [hdlen]; rfl); subst hdnil
      obtain ⟨f6, e6⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 5) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 5 Bytes.BBk.block_readGot) (by cbb ce 5 Bytes.BBk.block_readGot) cR f5
        (taken := true) (by rw [cb_holds_eq, hrax]; rfl)
      have hregs8 : ReadRegs input cR acc.length :=
        ⟨by rw [hregsR .rsp (by decide) (by decide) (by decide)]; exact hregs.rsp,
         by rw [hregsR .rbp (by decide) (by decide) (by decide)]; exact hregs.rbp,
         by rw [hregsR .r12 (by decide) (by decide) (by decide)]; exact hregs.r12,
         by rw [hregsR .r13 (by decide) (by decide) (by decide)]; exact hregs.r13,
         by rw [hregsR .r14 (by decide) (by decide) (by decide)]; exact hregs.r14,
         by rw [hregsR .r15 (by decide) (by decide) (by decide)]; exact hregs.r15⟩
      rcases TraceN.through e6 ht4 with rfl | ⟨-, ht5⟩
      · exact .inl ⟨.eof acc, _, .eof hroom, List.prefix_refl _⟩
      exact .inr ⟨.eof acc, _, σ', .eof hroom, rfl, cR, f6, _, ht5, hregs8, hbufR, hfileR, hroom⟩
    · have hpos : 0 < res.toNat := by
        rcases Nat.eq_zero_or_pos res.toNat with h | h
        · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hz
        · exact h
      obtain ⟨f6, e6⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 5) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 5 Bytes.BBk.block_readGot) (by cbb ce 5 Bytes.BBk.block_readGot) cR f5
        (taken := false) (by rw [cb_holds_eq, hrax]; simpa using hz)
      have hgt : Condition.holds .unsignedGt .w64 (cR.readReg .rax) (cR.readReg .rdx) = false := by
        rw [cb_holds_unsignedGt, hrax, hrdx, toNat_small (by omega)]; exact decide_eq_false (by omega)
      obtain ⟨f7, e7⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 6) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 6 Bytes.BBk.block_readAdv) (by cbb ce 6 Bytes.BBk.block_readAdv) cR f6
        (taken := false) hgt
      obtain ⟨f8, e8⟩ := ShellAt.step_alu (P := cbAt ce) (b := 7) (j := 0) (cb_lt49 ce (by decide))
        (op := .add) (w := .w64) (r := .r15) (src := .reg .rax)
        (by cbb ce 7 Bytes.BBk.block_readStep) cR f7
      let c8 := cR.setReg .r15 (UInt64.ofNat (acc.length + res.toNat))
      have hadd : cR.writeReg .w64 .r15 (AluOp.add.eval (cR.readReg .r15)
          ((AluSource.reg .rax).eval cR)) = c8 := by
        have h15 : cR.readReg .r15 = UInt64.ofNat acc.length :=
          (hregsR .r15 (by decide) (by decide) (by decide)).trans hregs.r15
        have hsum : UInt64.ofNat acc.length + res = UInt64.ofNat (acc.length + res.toNat) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toNat_small (by omega), toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [Core.writeReg, AluOp.eval, AluSource.eval, h15, hrax, hsum] <;> rfl
      rw [hadd] at e8
      have e9 := ShellAt.step_jump (P := cbAt ce) (b := 7) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 3)
        (by cbb ce 7 Bytes.BBk.block_readStep) (s := ⟨c8, (cbAt ce).addr 7 1, f8⟩)
        (by cbb ce 7 Bytes.BBk.block_readStep)
      have hrunM := run_comp e6 (run_comp e7 (run_comp (run_one e8) (run_one e9)))
      rcases TraceN.through hrunM ht4 with rfl | ⟨-, ht5⟩
      · exact .inl hpre1
      let acc' := acc ++ data
      have hlen' : acc'.length = acc.length + res.toNat := by simp [acc', hdlen]
      have hregs' : ReadRegs input c8 acc'.length :=
        ⟨by rw [Core.readReg, show c8.registers .rsp = cR.readReg .rsp from rfl,
            hregsR .rsp (by decide) (by decide) (by decide)]; exact hregs.rsp,
         by rw [Core.readReg, show c8.registers .rbp = cR.readReg .rbp from rfl,
            hregsR .rbp (by decide) (by decide) (by decide)]; exact hregs.rbp,
         by rw [Core.readReg, show c8.registers .r12 = cR.readReg .r12 from rfl,
            hregsR .r12 (by decide) (by decide) (by decide)]; exact hregs.r12,
         by rw [Core.readReg, show c8.registers .r13 = cR.readReg .r13 from rfl,
            hregsR .r13 (by decide) (by decide) (by decide)]; exact hregs.r13,
         by rw [Core.readReg, show c8.registers .r14 = cR.readReg .r14 from rfl,
            hregsR .r14 (by decide) (by decide) (by decide)]; exact hregs.r14,
         by rw [hlen']; rfl⟩
      have hbuf' : BufferHolds input c8.memory acc' := by
        intro j hj
        show cR.memory.bytes _ = _
        have hj' : j < (acc ++ data).length := by simpa [acc', hlen'] using hj
        rw [show acc' = acc ++ data from rfl, getElem!_pos (acc ++ data) j hj']
        by_cases hja : j < acc.length
        · rw [hbufR j hja, getElem!_pos acc j hja, List.getElem_append_left hja]
        · have hjd : j - acc.length < data.length := by simp at hj'; omega
          rw [show UInt64.ofNat (inputBase input.layout + j) =
              UInt64.ofNat (inputBase input.layout + acc.length) + UInt64.ofNat (j - acc.length) by
            rw [← UInt64.ofNat_add]; congr 1; omega]
          rw [hmemR, readInto_data hjd (by rw [toNat_small (by omega)]; omega) (by rw [toNat_small (by omega)]; omega)]
          rw [List.getElem_append_right (by omega)]
      rcases cb_read_loop fuel acc' (by rw [hlen']; omega) hregs' hbuf' hfileR (by rw [hlen']; omega) ht5 with
        ⟨out, ρr, hrd, hpre⟩ | ⟨out, ρr, ρ', hrd, heq, hrest⟩
      · obtain ⟨t, ht⟩ := hpre
        exact .inl ⟨out, _, .more hroom hpos (by omega) hdlen hrd, ⟨t, by rw [List.cons_append, ht]⟩⟩
      · exact .inr ⟨out, _, ρ', .more hroom hpos (by omega) hdlen hrd, by rw [heq]; rfl, hrest⟩

/-! ## Step 4: Cell builder (blocks 23–32) -/

theorem cb_build_loop {m₀ : Word → UInt8} {bump : Word} {bs : List UInt8} {c₀ : Core}
    (hctx : LoopCtx input m₀ bump bs) :
    ∀ (i : Nat) {c : Core} {fl : ByteEval.Flags}, i ≤ bs.length → LoopAt input m₀ bump bs c₀ c i →
      (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, (cbAt ce).addr 29 0, fl⟩ =
          .ok ⟨c', (cbAt ce).addr 32 0, fl'⟩ ∧
        LoopAt input m₀ bump bs c₀ c' 0) ∨
      ∃ m, FaultsWithin ce.bytes ⟨c, (cbAt ce).addr 29 0, fl⟩ m
  | 0, c, fl, _, hat => by
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 29) (j := 0) (cb_lt49 ce (by decide))
      (by cbb ce 29 Bytes.BBk.block_loopHead) (by cbb ce 29 Bytes.BBk.block_loopHead) c fl
      (taken := true) (by rw [cb_holds_eq, hat.rcx]; rfl)
    exact .inl ⟨_, c, f1, e1, hat⟩
  | i + 1, c, fl, hi, hat => by
    have hn := hctx.clear; have hfit := hctx.fit
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 29) (j := 0) (cb_lt49 ce (by decide))
      (by cbb ce 29 Bytes.BBk.block_loopHead) (by cbb ce 29 Bytes.BBk.block_loopHead) c fl
      (taken := false) (by
        rw [cb_holds_eq, hat.rcx, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have := congrArg UInt64.toNat h; rw [toNat_small (by omega)] at this; cases this)
    obtain ⟨f2, e2⟩ := ShellAt.step_alu (P := cbAt ce) (b := 30) (j := 0) (cb_lt49 ce (by decide))
      (op := .sub) (w := .w64) (r := .rcx) (src := .imm (UInt32.ofNat 1))
      (by cbb ce 30 Bytes.BBk.block_loopBody) c f1
    let c1 := c.setReg .rcx (UInt64.ofNat i)
    have hc1 : c.writeReg .w64 .rcx (AluOp.sub.eval (c.readReg .rcx) ((AluSource.imm (UInt32.ofNat 1)).eval c)) = c1 := by
      show c.setReg .rcx (c.readReg .rcx - signExtend32 (UInt32.ofNat 1)) = _
      rw [hat.rcx, show signExtend32 (UInt32.ofNat 1) = 1 by decide]
      congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega)]; show 1 ≤ i + 1; omega),
        toNat_small (by omega), toNat_small (by omega)]; rfl
    rw [hc1] at e2
    rcases ShellAt.step_load8 (P := cbAt ce) (b := 30) (j := 1) (cb_lt49 ce (by decide))
      (r := .rax) (a := Cells.CB.atIdx .r12 0 .rcx .one)
      (by cbb ce 30 Bytes.BBk.block_loopBody) c1 f2 with ⟨v, hv, e3⟩ | ⟨_, ef⟩
    · have haddr : (Cells.CB.atIdx .r12 0 .rcx .one).eval c1 = UInt64.ofNat (inputBase input.layout + i) := by
        have h12 : c1.readReg .r12 = UInt64.ofNat (inputBase input.layout) := hat.r12
        have hcx : c1.readReg .rcx = UInt64.ofNat i := rfl
        simp only [MemAddr.eval, h12, IndexReg.gpr, hcx, Scale.word]
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.mul_one, UInt64.add_zero, ← UInt64.ofNat_add]
      let W := writeCells m₀ bump nilWord (bs.reverse.take (bs.length - (i + 1)))
      have hbyte : c1.memory.bytes (UInt64.ofNat (inputBase input.layout + i)) = bs[i]! := by
        show c.memory.bytes _ = _
        rw [hat.mem, writeCells_outside]
        · exact hctx.buf i (by omega)
        · intro j hjl heq
          rw [List.length_take, List.length_reverse, Nat.min_eq_left (by omega)] at hjl
          have h1 := congrArg UInt64.toNat heq
          rw [toNat_small (by omega), UInt64.toNat_add, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          omega
      have hvb : (Width.w8.truncate v).toNat = bs[i]!.toNat := by
        rw [read8?_value hv, load8_toNat, haddr, hbyte]
      let c2 := c1.setReg .rax (Width.w8.truncate v)
      have e4 := ShellAt.step_lea (P := cbAt ce) (b := 30) (j := 2) (cb_lt49 ce (by decide))
        (r := .rax) (a := Cells.CB.atIdx .rax 1 .rax .one)
        (by cbb ce 30 Bytes.BBk.block_loopBody) c2 f2
      have hword : (Cells.CB.atIdx .rax 1 .rax .one).eval c2 = byteWord bs[i]! := by
        have hax : c2.readReg .rax = Width.w8.truncate v := rfl
        simp only [MemAddr.eval, hax, IndexReg.gpr, Scale.word]
        rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide, UInt64.mul_one]
        apply UInt64.toNat_inj.mp
        have hb := bs[i]!.toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_add, hvb, show (1 : Word).toNat = 1 from rfl]
        unfold byteWord; rw [toNat_small (by omega)]; omega
      rw [hword] at e4
      let c3 := c2.setReg .rax (byteWord bs[i]!)
      rcases ShellAt.step_store64 (P := cbAt ce) (b := 30) (j := 3) (cb_lt49 ce (by decide))
        (a := SB.at_ .r8) (r := .r10) (by cbb ce 30 Bytes.BBk.block_loopBody) c3 f2 with ⟨mA, hwA, e5⟩ | ⟨_, ef⟩
      · let c4 : Core := { c3 with memory := mA }
        rcases ShellAt.step_store64 (P := cbAt ce) (b := 30) (j := 4) (cb_lt49 ce (by decide))
          (a := SB.at_ .r8 8) (r := .rax) (by cbb ce 30 Bytes.BBk.block_loopBody) c4 f2 with ⟨mB, hwB, e6⟩ | ⟨_, ef⟩
        · let c5 : Core := { c4 with memory := mB }
          rcases ShellAt.step_store64 (P := cbAt ce) (b := 30) (j := 5) (cb_lt49 ce (by decide))
            (a := SB.at_ .r8 16) (r := .rdx) (by cbb ce 30 Bytes.BBk.block_loopBody) c5 f2 with ⟨mC, hwC, e7⟩ | ⟨_, ef⟩
          · let c6 : Core := { c5 with memory := mC }
            have e8 := ShellAt.step_jump (P := cbAt ce) (b := 30) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 31)
              (by cbb ce 30 Bytes.BBk.block_loopBody) (s := ⟨c6, (cbAt ce).addr 30 6, f2⟩)
              (by cbb ce 30 Bytes.BBk.block_loopBody)
            have e9 := ShellAt.step_movR (P := cbAt ce) (b := 31) (j := 0) (cb_lt49 ce (by decide))
              (d := .rdx) (s := .r8) (by cbb ce 31 Bytes.BBk.block_loopNext) c6 f2
            let c7 := c6.setReg .rdx (c6.readReg .r8)
            obtain ⟨f3, e10⟩ := ShellAt.step_alu (P := cbAt ce) (b := 31) (j := 1) (cb_lt49 ce (by decide))
              (op := .add) (w := .w64) (r := .r8) (src := .imm (UInt32.ofNat 24))
              (by cbb ce 31 Bytes.BBk.block_loopNext) c7 f2
            let c8 := c7.writeReg .w64 .r8 (AluOp.add.eval (c7.readReg .r8) ((AluSource.imm (UInt32.ofNat 24)).eval c7))
            have e11 := ShellAt.step_jump (P := cbAt ce) (b := 31) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 29)
              (by cbb ce 31 Bytes.BBk.block_loopNext) (s := ⟨c8, (cbAt ce).addr 31 2, f3⟩)
              (by cbb ce 31 Bytes.BBk.block_loopNext)
            have hrun := run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3) (run_comp (run_one e4)
              (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7) (run_comp (run_one e8)
              (run_comp (run_one e9) (run_comp (run_one e10) (run_one e11))))))))))
            have hr8 : c3.readReg .r8 = W.2.1 := hat.r8
            have hrdx3 : c3.readReg .rdx = W.2.2 := hat.rdx
            have hr10 : c3.readReg .r10 = consHeader := hat.r10
            have htake : bs.reverse.take (bs.length - i) = bs.reverse.take (bs.length - (i + 1)) ++ [bs[i]!] := by
              rw [show bs.length - i = bs.length - (i + 1) + 1 by omega, List.take_add_one,
                List.getElem?_reverse (by omega), show bs.length - 1 - (bs.length - (i + 1)) = i by omega,
                List.getElem?_eq_getElem (by omega), getElem!_pos bs i (by omega)]; rfl
            have hsnoc := writeCells_snoc (bs.reverse.take (bs.length - (i + 1))) m₀ bump nilWord bs[i]!
            have hmemC : mC.bytes = cellBytes W.1 W.2.1 W.2.2 bs[i]! := by
              rw [write?_ok hwC]; change (mB.write .w64 _ _).bytes = _
              rw [write?_ok hwB]; change ((mA.write .w64 _ _).write .w64 _ _).bytes = _
              rw [write?_ok hwA]
              have hA : (SB.at_ .r8).eval c3 = W.2.1 := by rw [eval_at c3 .r8 (by decide)]; simp [hr8]
              have hB : (SB.at_ .r8 8).eval c4 = W.2.1 + 8 := by
                rw [eval_at c4 .r8 (by decide)]; exact congrArg (· + _) hr8
              have hC : (SB.at_ .r8 16).eval c5 = W.2.1 + 16 := by
                rw [eval_at c5 .r8 (by decide)]; exact congrArg (· + _) hr8
              rw [hA, hB, hC, show c3.readReg .r10 = consHeader from hr10,
                show c4.readReg .rax = byteWord bs[i]! from rfl, show c5.readReg .rdx = W.2.2 from hrdx3]
              unfold cellBytes; exact write3_bytes hat.mem _ _ _ _ _ _
            have hat' : LoopAt input m₀ bump bs c₀ c8 i := by
              refine ⟨rfl, ?_, ?_, ?_, hat.r10, hat.r12, ?_⟩
              · show mC.bytes = _; rw [htake, hsnoc]; exact hmemC
              · show c7.readReg .r8 + signExtend32 (UInt32.ofNat 24) = _
                rw [htake, hsnoc, show signExtend32 (UInt32.ofNat 24) = 24 by decide]
                exact congrArg (· + 24) hr8
              · show c6.readReg .r8 = _; rw [htake, hsnoc]; exact hr8
              · intro r h1 h2 h3 h4
                rw [← hat.kept r h1 h2 h3 h4]
                cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
                  exact absurd rfl h4 | rfl
            rcases cb_build_loop hctx i (by omega) (fl := f3) hat' with ⟨m, c', fl', hr', hat''⟩ | ⟨m, hf⟩
            · exact .inl ⟨_, c', fl', run_comp hrun hr', hat''⟩
            · exact .inr ⟨_, FaultsWithin.shift hrun hf⟩
          · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3)
              (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6))))), ef⟩
        · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3)
            (run_comp (run_one e4) (run_one e5)))), ef⟩
      · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3)
          (run_one e4))), ef⟩
    · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_one e2), ef⟩

theorem cb_build {D : Driver} (hDreg : D.region = UInt64.ofNat input.layout.regionStart)
    (hDsize : D.size = UInt64.ofNat (heap input.layout))
    {bs : List UInt8} (hlen : bs.length < inputCap input.layout)
    {c : Core} {fl : ByteEval.Flags}
    (hr12 : c.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : c.readReg .r15 = UInt64.ofNat bs.length)
    (hbuf : ∀ k < bs.length, c.memory.bytes (UInt64.ofNat (inputBase input.layout + k)) = bs[k]!) :
    (layList D c.memory.bytes bs = none →
      (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, (cbAt ce).addr 23 0, fl⟩ =
          .ok ⟨c', (cbAt ce).addr 40 0, fl'⟩ ∧
        c'.memory = c.memory) ∨ ∃ m, FaultsWithin ce.bytes ⟨c, (cbAt ce).addr 23 0, fl⟩ m) ∧
    (∀ bytes' w, layList D c.memory.bytes bs = some (bytes', w) →
      (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, (cbAt ce).addr 23 0, fl⟩ =
          .ok ⟨c', (cbAt ce).addr 10 0, fl'⟩ ∧
        c'.memory.bytes = bytes' ∧ c'.readReg .rdx = w ∧
        ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → c'.readReg r = c.readReg r) ∨
      ∃ m, FaultsWithin ce.bytes ⟨c, (cbAt ce).addr 23 0, fl⟩ m) := by
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have mkF : ∀ {k : Nat} {s' : ByteEval.State} {f : MemoryFault},
      ByteEval.run ce.bytes fetchBase k ⟨c, (cbAt ce).addr 23 0, fl⟩ = .ok s' →
      ByteEval.step ce.bytes fetchBase s' = .error (.memory f) →
      ∃ m, FaultsWithin ce.bytes ⟨c, (cbAt ce).addr 23 0, fl⟩ m :=
    fun hr he => ⟨_, _, Nat.lt_succ_self _, _, _, hr, he⟩
  have hRn : D.region.toNat = input.layout.regionStart := by rw [hDreg, toNat_small (by omega)]
  have hHn : D.size.toNat = heap input.layout := by rw [hDsize, toNat_small (by omega)]
  rcases ShellAt.step_load64 (P := cbAt ce) (b := 23) (j := 0) (cb_lt49 ce (by decide))
    (r := .r8) (a := SB.at_ .r14 24) (by cbb ce 23 Bytes.BBk.block_build0) c fl with ⟨vB, hvB, e0⟩ | ⟨_, ef⟩
  case inr => exact ⟨fun _ => .inr (mkF (k := 0) rfl ef), fun _ _ _ => .inr (mkF (k := 0) rfl ef)⟩
  have hvB' : vB = c.memory.read64 (D.region + 24) := by
    rw [read64?_value hvB, eval_at c .r14 (by decide), hr14, hDreg]; rfl
  let c1 := c.setReg .r8 vB
  rcases ShellAt.step_load64 (P := cbAt ce) (b := 23) (j := 1) (cb_lt49 ce (by decide))
    (r := .r9) (a := SB.at_ .r14 32) (by cbb ce 23 Bytes.BBk.block_build0) c1 fl with ⟨vL, hvL, e1⟩ | ⟨_, ef⟩
  case inr => exact ⟨fun _ => .inr (mkF (run_one e0) ef), fun _ _ _ => .inr (mkF (run_one e0) ef)⟩
  have hvL' : vL = c.memory.read64 (D.region + 32) := by
    rw [read64?_value hvL, eval_at c1 .r14 (by decide), show c1.readReg .r14 = c.readReg .r14 from rfl,
      hr14, hDreg]; rfl
  let c2 := c1.setReg .r9 vL
  have e2 := ShellAt.step_movR (P := cbAt ce) (b := 23) (j := 2) (cb_lt49 ce (by decide))
    (d := .rax) (s := .r8) (by cbb ce 23 Bytes.BBk.block_build0) c2 fl
  let c3 := c2.setReg .rax vB
  obtain ⟨f4, e3⟩ := ShellAt.step_alu (P := cbAt ce) (b := 23) (j := 3) (cb_lt49 ce (by decide))
    (op := .and) (w := .w64) (r := .rax) (src := .imm (UInt32.ofNat 7))
    (by cbb ce 23 Bytes.BBk.block_build0) c3 fl
  let c4 := c3.setReg .rax (vB &&& 7)
  have hc4 : c3.writeReg .w64 .rax (AluOp.and.eval (c3.readReg .rax) ((AluSource.imm (UInt32.ofNat 7)).eval c3)) = c4 := by
    show c3.setReg .rax (c2.readReg .r8 &&& signExtend32 (UInt32.ofNat 7)) = _
    rw [show signExtend32 (UInt32.ofNat 7) = 7 by decide]; rfl
  rw [hc4] at e3
  have hrun4 := run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2) (run_one e3)))
  let cond := vB.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ vB.toNat ∧
    vL.toNat ≤ input.layout.regionStart + heap input.layout ∧ vB.toNat ≤ vL.toNat ∧
    24 * bs.length ≤ vL.toNat - vB.toNat
  have hmem : ∀ a, (⟨c.memory.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 a = c.memory.read64 a := fun _ => rfl
  have hlayN : ¬ cond → layList D c.memory.bytes bs = none := by
    intro hc; unfold layList; simp only [hmem, ← hvB', ← hvL', hRn, hHn]; exact ite_eq_right (fun h => absurd h hc)
  have hlayS : cond → layList D c.memory.bytes bs =
      some (((⟨(writeCells c.memory.bytes vB nilWord bs.reverse).1, fun _ => true, fun _ => true⟩ : Memory).write
        .w64 (D.region + 24) (writeCells c.memory.bytes vB nilWord bs.reverse).2.1).bytes,
        (writeCells c.memory.bytes vB nilWord bs.reverse).2.2) := by
    intro hc; unfold layList; simp only [hmem, ← hvB', ← hvL', hRn, hHn, hc, cond, and_self, ↓reduceIte]
  have toHeap : ∀ {k : Nat} {c' : Core} {fl' : ByteEval.Flags},
      ByteEval.run ce.bytes fetchBase k ⟨c, (cbAt ce).addr 23 0, fl⟩ = .ok ⟨c', (cbAt ce).addr 40 0, fl'⟩ →
      c'.memory = c.memory → ¬ cond → _ := fun hr hm hc =>
    (⟨fun _ => .inl ⟨_, _, _, hr, hm⟩, fun _ _ hs => absurd (hs.symm.trans (hlayN hc)) (by simp)⟩ :
      (layList D c.memory.bytes bs = none →
        (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, (cbAt ce).addr 23 0, fl⟩ =
            .ok ⟨c', (cbAt ce).addr 40 0, fl'⟩ ∧
          c'.memory = c.memory) ∨ ∃ m, FaultsWithin ce.bytes ⟨c, (cbAt ce).addr 23 0, fl⟩ m) ∧
      (∀ bytes' w, layList D c.memory.bytes bs = some (bytes', w) →
        (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, (cbAt ce).addr 23 0, fl⟩ =
            .ok ⟨c', (cbAt ce).addr 10 0, fl'⟩ ∧
          c'.memory.bytes = bytes' ∧ c'.readReg .rdx = w ∧
          ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → c'.readReg r = c.readReg r) ∨
        ∃ m, FaultsWithin ce.bytes ⟨c, (cbAt ce).addr 23 0, fl⟩ m))
  by_cases h1 : vB.toNat % 8 = 0
  case neg =>
    obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 23) (j := 4) (cb_lt49 ce (by decide))
      (by cbb ce 23 Bytes.BBk.block_build0) (by cbb ce 23 Bytes.BBk.block_build0) c4 f4
      (taken := true) (by
        rw [cb_holds_ne, show c4.readReg .rax = vB &&& 7 from rfl, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
        simp only [bne_iff_ne, ne_eq]; intro h; apply h1; rw [← and7_toNat, h]; rfl)
    exact toHeap (run_comp hrun4 e5) rfl (fun hc => h1 hc.1)
  obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 23) (j := 4) (cb_lt49 ce (by decide))
    (by cbb ce 23 Bytes.BBk.block_build0) (by cbb ce 23 Bytes.BBk.block_build0) c4 f4
    (taken := false) (by
      rw [cb_holds_ne, show c4.readReg .rax = vB &&& 7 from rfl, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
      simp only [bne_eq_false_iff_eq]; apply UInt64.toNat_inj.mp; rw [and7_toNat, h1]; rfl)
  have e6 := ShellAt.step_lea (P := cbAt ce) (b := 24) (j := 0) (cb_lt49 ce (by decide))
    (r := .rax) (a := SB.at_ .r14 640) (by cbb ce 24 Bytes.BBk.block_build1) c4 f5
  have h640 : (SB.at_ .r14 640).eval c4 = UInt64.ofNat (input.layout.regionStart + 640) := by
    rw [eval_at c4 .r14 (by decide), show c4.readReg .r14 = c.readReg .r14 from rfl, hr14, ← UInt64.ofNat_add]
  rw [h640] at e6
  let c6 := c4.setReg .rax (UInt64.ofNat (input.layout.regionStart + 640))
  have hrun6 := run_comp hrun4 (run_comp e5 (run_one e6))
  by_cases h2 : input.layout.regionStart + 640 ≤ vB.toNat
  case neg =>
    obtain ⟨f7, e7⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 24) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 24 Bytes.BBk.block_build1) (by cbb ce 24 Bytes.BBk.block_build1) c6 f5
      (taken := true) (by
        rw [cb_holds_unsignedLt, show c6.readReg .r8 = vB from rfl,
          show c6.readReg .rax = UInt64.ofNat (input.layout.regionStart + 640) from rfl, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun6 e7) rfl (fun hc => h2 hc.2.1)
  obtain ⟨f7, e7⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 24) (j := 1) (cb_lt49 ce (by decide))
    (by cbb ce 24 Bytes.BBk.block_build1) (by cbb ce 24 Bytes.BBk.block_build1) c6 f5
    (taken := false) (by
      rw [cb_holds_unsignedLt, show c6.readReg .r8 = vB from rfl,
        show c6.readReg .rax = UInt64.ofNat (input.layout.regionStart + 640) from rfl, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  have e8 := ShellAt.step_movI (P := cbAt ce) (b := 25) (j := 0) (cb_lt49 ce (by decide))
    (r := .rax) (v := heapEnd input.layout) (by cbb ce 25 Bytes.BBk.block_build2) c6 f7
  let c8 := c6.setReg .rax (UInt64.ofNat (heapEnd input.layout))
  have hrun8 := run_comp hrun6 (run_comp e7 (run_one e8))
  by_cases h3 : vL.toNat ≤ input.layout.regionStart + heap input.layout
  case neg =>
    obtain ⟨f9, e9⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 25) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 25 Bytes.BBk.block_build2) (by cbb ce 25 Bytes.BBk.block_build2) c8 f7
      (taken := true) (by
        rw [cb_holds_unsignedGt, show c8.readReg .r9 = vL from rfl,
          show c8.readReg .rax = UInt64.ofNat (heapEnd input.layout) from rfl, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun8 e9) rfl (fun hc => h3 hc.2.2.1)
  obtain ⟨f9, e9⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 25) (j := 1) (cb_lt49 ce (by decide))
    (by cbb ce 25 Bytes.BBk.block_build2) (by cbb ce 25 Bytes.BBk.block_build2) c8 f7
    (taken := false) (by
      rw [cb_holds_unsignedGt, show c8.readReg .r9 = vL from rfl,
        show c8.readReg .rax = UInt64.ofNat (heapEnd input.layout) from rfl, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  by_cases h4 : vB.toNat ≤ vL.toNat
  case neg =>
    obtain ⟨f10, e10⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 26) (j := 0) (cb_lt49 ce (by decide))
      (by cbb ce 26 Bytes.BBk.block_build3) (by cbb ce 26 Bytes.BBk.block_build3) c8 f9
      (taken := true) (by
        rw [cb_holds_unsignedGt, show c8.readReg .r8 = vB from rfl, show c8.readReg .r9 = vL from rfl]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun8 (run_comp e9 e10)) rfl (fun hc => h4 hc.2.2.2.1)
  obtain ⟨f10, e10⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 26) (j := 0) (cb_lt49 ce (by decide))
    (by cbb ce 26 Bytes.BBk.block_build3) (by cbb ce 26 Bytes.BBk.block_build3) c8 f9
    (taken := false) (by
      rw [cb_holds_unsignedGt, show c8.readReg .r8 = vB from rfl, show c8.readReg .r9 = vL from rfl]
      exact decide_eq_false (by omega))
  have e11 := ShellAt.step_movR (P := cbAt ce) (b := 27) (j := 0) (cb_lt49 ce (by decide))
    (d := .rax) (s := .r9) (by cbb ce 27 Bytes.BBk.block_build4) c8 f10
  let c11 := c8.setReg .rax vL
  obtain ⟨f12, e12⟩ := ShellAt.step_alu (P := cbAt ce) (b := 27) (j := 1) (cb_lt49 ce (by decide))
    (op := .sub) (w := .w64) (r := .rax) (src := .reg .r8) (by cbb ce 27 Bytes.BBk.block_build4) c11 f10
  let c12 := c11.setReg .rax (vL - vB)
  rw [show c11.writeReg .w64 .rax (AluOp.sub.eval (c11.readReg .rax) ((AluSource.reg .r8).eval c11)) = c12 from rfl] at e12
  have e13 := ShellAt.step_lea (P := cbAt ce) (b := 27) (j := 2) (cb_lt49 ce (by decide))
    (r := .rcx) (a := Cells.CB.atIdx .r15 0 .r15 .two) (by cbb ce 27 Bytes.BBk.block_build4) c12 f12
  have h3n : (Cells.CB.atIdx .r15 0 .r15 .two).eval c12 = UInt64.ofNat (3 * bs.length) := by
    have h15 : c12.readReg .r15 = UInt64.ofNat bs.length := hr15
    simp only [MemAddr.eval, h15, IndexReg.gpr, Scale.word]
    rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.add_zero, show (2 : Word) = UInt64.ofNat 2 from rfl,
      ← UInt64.ofNat_mul, ← UInt64.ofNat_add]; congr 1; omega
  rw [h3n] at e13
  let c13 := c12.setReg .rcx (UInt64.ofNat (3 * bs.length))
  have hdbl : ∀ (k : Nat), UInt64.ofNat k + UInt64.ofNat k = UInt64.ofNat (2 * k) := by
    intro k; rw [← UInt64.ofNat_add]; congr 1; omega
  obtain ⟨f14, e14⟩ := ShellAt.step_alu (P := cbAt ce) (b := 27) (j := 3) (cb_lt49 ce (by decide))
    (op := .add) (w := .w64) (r := .rcx) (src := .reg .rcx) (by cbb ce 27 Bytes.BBk.block_build4) c13 f12
  let c14 := c13.setReg .rcx (UInt64.ofNat (6 * bs.length))
  rw [show c13.writeReg .w64 .rcx (AluOp.add.eval (c13.readReg .rcx) ((AluSource.reg .rcx).eval c13)) = c14 by
    show c13.setReg .rcx (UInt64.ofNat (3 * bs.length) + UInt64.ofNat (3 * bs.length)) = _
    rw [hdbl]; congr 2; omega] at e14
  obtain ⟨f15, e15⟩ := ShellAt.step_alu (P := cbAt ce) (b := 27) (j := 4) (cb_lt49 ce (by decide))
    (op := .add) (w := .w64) (r := .rcx) (src := .reg .rcx) (by cbb ce 27 Bytes.BBk.block_build4) c14 f14
  let c15 := c14.setReg .rcx (UInt64.ofNat (12 * bs.length))
  rw [show c14.writeReg .w64 .rcx (AluOp.add.eval (c14.readReg .rcx) ((AluSource.reg .rcx).eval c14)) = c15 by
    show c14.setReg .rcx (UInt64.ofNat (6 * bs.length) + UInt64.ofNat (6 * bs.length)) = _
    rw [hdbl]; congr 2; omega] at e15
  obtain ⟨f16, e16⟩ := ShellAt.step_alu (P := cbAt ce) (b := 27) (j := 5) (cb_lt49 ce (by decide))
    (op := .add) (w := .w64) (r := .rcx) (src := .reg .rcx) (by cbb ce 27 Bytes.BBk.block_build4) c15 f15
  let c16 := c15.setReg .rcx (UInt64.ofNat (24 * bs.length))
  rw [show c15.writeReg .w64 .rcx (AluOp.add.eval (c15.readReg .rcx) ((AluSource.reg .rcx).eval c15)) = c16 by
    show c15.setReg .rcx (UInt64.ofNat (12 * bs.length) + UInt64.ofNat (12 * bs.length)) = _
    rw [hdbl]; congr 2; omega] at e16
  have hrun16 := run_comp hrun8 (run_comp e9 (run_comp e10 (run_comp (run_one e11) (run_comp (run_one e12)
    (run_comp (run_one e13) (run_comp (run_one e14) (run_comp (run_one e15) (run_one e16))))))))
  have hroom : (vL - vB).toNat = vL.toNat - vB.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h4)
  by_cases h5 : 24 * bs.length ≤ vL.toNat - vB.toNat
  case neg =>
    obtain ⟨f17, e17⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 27) (j := 6) (cb_lt49 ce (by decide))
      (by cbb ce 27 Bytes.BBk.block_build4) (by cbb ce 27 Bytes.BBk.block_build4) c16 f16
      (taken := true) (by
        rw [cb_holds_unsignedGt, show c16.readReg .rcx = UInt64.ofNat (24 * bs.length) from rfl,
          show c16.readReg .rax = vL - vB from rfl, hroom, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun16 e17) rfl (fun hc => h5 hc.2.2.2.2)
  obtain ⟨f17, e17⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 27) (j := 6) (cb_lt49 ce (by decide))
    (by cbb ce 27 Bytes.BBk.block_build4) (by cbb ce 27 Bytes.BBk.block_build4) c16 f16
    (taken := false) (by
      rw [cb_holds_unsignedGt, show c16.readReg .rcx = UInt64.ofNat (24 * bs.length) from rfl,
        show c16.readReg .rax = vL - vB from rfl, hroom, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  have hc : cond := ⟨h1, h2, h3, h4, h5⟩
  refine ⟨fun hN => absurd ((hlayS hc).symm.trans hN) (by simp), fun bytes' w hS => ?_⟩
  rw [hlayS hc] at hS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hS)
  have e18 := ShellAt.step_movI (P := cbAt ce) (b := 28) (j := 0) (cb_lt49 ce (by decide))
    (r := .rdx) (v := 1) (by cbb ce 28 Bytes.BBk.block_build5) c16 f17
  let c18 := c16.setReg .rdx 1
  have e19 := ShellAt.step_movR (P := cbAt ce) (b := 28) (j := 1) (cb_lt49 ce (by decide))
    (d := .rcx) (s := .r15) (by cbb ce 28 Bytes.BBk.block_build5) c18 f17
  let c19 := c18.setReg .rcx (c18.readReg .r15)
  have e20 := ShellAt.step_movI (P := cbAt ce) (b := 28) (j := 2) (cb_lt49 ce (by decide))
    (r := .r10) (v := consHeader.toNat) (by cbb ce 28 Bytes.BBk.block_build5) c19 f17
  let c20 := c19.setReg .r10 consHeader
  have hc20 : c19.setReg .r10 (UInt64.ofNat consHeader.toNat) = c20 := by rw [UInt64.ofNat_toNat]
  rw [hc20] at e20
  have e21 := ShellAt.step_jump (P := cbAt ce) (b := 28) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 29)
    (by cbb ce 28 Bytes.BBk.block_build5) (s := ⟨c20, (cbAt ce).addr 28 3, f17⟩)
    (by cbb ce 28 Bytes.BBk.block_build5)
  have hrun21 := run_comp hrun16 (run_comp e17 (run_comp (run_one e18) (run_comp (run_one e19)
    (run_comp (run_one e20) (run_one e21)))))
  have hctx : LoopCtx input c.memory.bytes vB bs := ⟨hbuf, by omega, by omega⟩
  have hat0 : LoopAt input c.memory.bytes vB bs c20 c20 bs.length := by
    refine ⟨hr15, ?_, ?_, ?_, rfl, hr12, fun _ _ _ _ _ => rfl⟩ <;> (rw [Nat.sub_self, List.take_zero]; rfl)
  rcases cb_build_loop ce hctx bs.length (Nat.le_refl _) (fl := f17) hat0 with ⟨m, c', fl', hr', hat'⟩ | ⟨m, hf⟩
  case inr => exact .inr ⟨_, FaultsWithin.shift hrun21 hf⟩
  have hfull : bs.reverse.take (bs.length - 0) = bs.reverse :=
    List.take_of_length_le (by rw [List.length_reverse]; omega)
  rcases ShellAt.step_store64 (P := cbAt ce) (b := 32) (j := 0) (cb_lt49 ce (by decide))
    (a := SB.at_ .r14 24) (r := .r8) (by cbb ce 32 Bytes.BBk.block_done) c' fl' with ⟨mD, hwD, e22⟩ | ⟨_, ef⟩
  case inr => exact .inr (mkF (run_comp hrun21 hr') ef)
  have e23 := ShellAt.step_jump (P := cbAt ce) (b := 32) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 10)
    (by cbb ce 32 Bytes.BBk.block_done) (s := ⟨{ c' with memory := mD }, (cbAt ce).addr 32 1, fl'⟩)
    (by cbb ce 32 Bytes.BBk.block_done)
  refine .inl ⟨_, _, _, run_comp hrun21 (run_comp hr' (run_comp (run_one e22) (run_one e23))), ?_, ?_, ?_⟩
  · show mD.bytes = _
    have h14 : c'.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
      rw [hat'.kept .r14 (by decide) (by decide) (by decide) (by decide)]; exact hr14
    rw [write?_ok hwD, eval_at c' .r14 (by decide), h14, hat'.r8, hfull, ← hDreg,
      show (UInt64.ofNat 24 : Word) = 24 from rfl]
    exact Bytes.write_bytes_congr (by rw [hat'.mem, hfull]) _ _ _
  · show c'.readReg .rdx = _; rw [hat'.rdx, hfull]
  · intro r h1 h2 h3 h4 h5 h6
    show c'.readReg r = _; rw [hat'.kept r h1 h2 h3 h4]
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 |
      exact absurd rfl h5 | exact absurd rfl h6 | rfl

end

end IxCC.X86.Exe.CellsBytes
