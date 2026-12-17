import IxCC.X86.Exe.CellsBytes.Proof.Shell
import IxCC.X86.Exe.Bytes.Proof.Main

/-! # The counted-cells standard-input shell theorem (`cellsBytes_shell_sound`)

Proves that every finite trace of an executable built by `X86.Exe.CellsBytes.writeChecked` from
`Process.Loaded` satisfies `CellsBytesShows` over the counted-cells model `callCellsBytes`:
- `cb_back_fail`: nonzero return status from `cx_init` (block 8→9) or root (block 10→11);
- `cb_root_call`: block 10 (`callRoot`) through `AtCall.lifts`, `cb_result_path`, and
  `cb_render_arms` (reusing `Cells.readNat_run`, `Cells.renderBig_run`, `Cells.obs_value`,
  `Cells.obs_notValue_odd`, `Cells.obs_notValue_enum`);
- `cb_after_init`, `cb_from_initCall_at`, `cb_from_callInit`: `cx_init` → `cb_build` (`layList`)
  → `cb_root_call`;
- `cellsBytes_shell_sound`: full process-level composition from `Process.Loaded`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.CellsBytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs Resource)
open IxCC.X86.Exe.Plain (writeSeq_nil PlainCallMatchesBig PlainRootMatches plainResultOk)
open IxCC.X86.Exe.Bytes (ReportsMsg ReadRegs BufferHolds failMessage inputCap inputBase heap
  layList layList_low)
open IxCC.X86.Exe.Cells (ShellAt FileIn obs_value obs_notValue_odd obs_notValue_enum)

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

private theorem cb_lt49 {input : X86.Exe.Input} (ce : Certified input) {b : Nat} (hb : b < 49) :
    b < (cbAt ce).prog.blocks.size := by
  rw [cbAt_size]; omega

local macro "cbb " ce:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [cbAt_prog, cb_block_bytes (cbSpec $ce) (b := $b) (by decide) (by decide), $l:term]; try rfl))

/-- What `callCellsBytes` does once `cx_init` returned the bytes `m` under driver `D`. -/
def cbAfterInit (L : LinkedAt) (D : Driver) (r : Linked.Root) (bs : List UInt8) (k : Nat)
    (m : Word → UInt8) : Result (Option Obs) :=
  match layList D m bs with
  | none => .resource .heap
  | some (bytes', w) =>
    (L.rootCallWords r [w] bytes' k).map fun v' => L.linked.observeBig r v'.1 v'.2

theorem cbAfterInit_none {L : LinkedAt} {D : Driver} {r : Linked.Root} {bs : List UInt8} {k : Nat}
    {m : Word → UInt8} (h : layList D m bs = none) :
    cbAfterInit L D r bs k m = .resource .heap := by
  simp only [cbAfterInit, h]

theorem cbAfterInit_some {L : LinkedAt} {D : Driver} {r : Linked.Root} {bs : List UInt8} {k : Nat}
    {m bytes' : Word → UInt8} {w : Word} (h : layList D m bs = some (bytes', w)) :
    cbAfterInit L D r bs k m =
      (L.rootCallWords r [w] bytes' k).map fun v' => L.linked.observeBig r v'.1 v'.2 := by
  simp only [cbAfterInit, h]

section
variable {input : X86.Exe.Input} (ce : Certified input)
include ce

private theorem cb_fileIn_frame (s₀ : ByteEval.State) {bytes : Word → UInt8}
    (hb : ∀ i < ce.bytes.size, bytes (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {m : Memory} (hfr : ∀ a, (cbInitDriver ce s₀).mapped a = false → m.bytes a = bytes a) :
    FileIn (cbAt ce) m := by
  intro i hi
  rw [cbAt_image] at hi ⊢
  have hB := cbBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  rw [hfr (UInt64.ofNat (fileBase + i)) (cbDriver_unmapped ce s₀ (.inl (by rw [toNat_small (by omega)]; omega)))]
  exact hb i hi

private theorem cbRootSite_other_saved (c : Core) (fl : ByteEval.Flags)
    {g : GPR} (hg : g ∈ SysV.calleeSaved) :
    (cbRootSite ce c fl).other g = c.registers g := by
  simp [SysV.calleeSaved] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cbRootSite, Registers.set]

/-- From a return at `cx_init` (block 8) or root (block 10) with nonzero status. -/
theorem cb_back_fail {b j next : Nat} (hb : b = 8 ∧ j = 10 ∧ next = 9 ∨ b = 10 ∧ j = 11 ∧ next = 11)
    {s : ByteEval.State} {status : Nat} (hst : status ≠ 0) (hstLt : status < 2 ^ 64)
    (hrip : s.rip = (cbAt ce).addr b j)
    (hsp : s.core.readReg .rsp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hax : s.core.readReg .rax = UInt64.ofNat status)
    (hfile : FileIn (cbAt ce) s.core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n s σ) :
    ReportsMsg (failMessage (UInt64.ofNat status)) σ := by
  have hcEq : Condition.holds .ne .w64 (s.core.readReg .rsp) (s.core.readReg .r13) = false := by
    rw [hsp, hr13]; simp [Condition.holds]
  have haxNe : (s.core.readReg .rax != 0) = true := by
    rw [hax]
    have : UInt64.ofNat status ≠ 0 := fun h => hst (by
      have := congrArg UInt64.toNat h; rwa [toNat_small hstLt] at this)
    simpa using this
  have hs : s = ⟨s.core, (cbAt ce).addr b j, s.flags⟩ := by rw [← hrip]
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 8) (j := 10) (cb_lt49 ce (by decide))
      (by cbb ce 8 Bytes.BBk.block_callInit) (by cbb ce 8 Bytes.BBk.block_callInit) s.core s.flags hcEq
    have e2 := ShellAt.step_movI (P := cbAt ce) (b := 9) (j := 0) (cb_lt49 ce (by decide))
      (r := .rsp) (v := input.layout.shellTop) (by cbb ce 9 Bytes.BBk.block_initBack) s.core f1
    obtain ⟨f3, e3⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 9) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 9 Bytes.BBk.block_initBack) (by cbb ce 9 Bytes.BBk.block_initBack)
      (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) f1
      (by change (s.core.readReg .rax != 0) = true; exact haxNe)
    rw [hs] at ht
    rcases TraceN.through (run_comp e1 (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    have hp := cb_fail_path ce (core := s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) hfile ht1
    rwa [show (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)).readReg .rax = UInt64.ofNat status
      from hax] at hp
  · obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 10) (j := 11) (cb_lt49 ce (by decide))
      (by cbb ce 10 Bytes.BBk.block_callRoot) (by cbb ce 10 Bytes.BBk.block_callRoot) s.core s.flags hcEq
    have e2 := ShellAt.step_movI (P := cbAt ce) (b := 11) (j := 0) (cb_lt49 ce (by decide))
      (r := .rsp) (v := input.layout.shellTop) (by cbb ce 11 Bytes.BBk.block_rootBack) s.core f1
    obtain ⟨f3, e3⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 11) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 11 Bytes.BBk.block_rootBack) (by cbb ce 11 Bytes.BBk.block_rootBack)
      (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) f1
      (by change (s.core.readReg .rax != 0) = true; exact haxNe)
    rw [hs] at ht
    rcases TraceN.through (run_comp e1 (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    have hp := cb_fail_path ce (core := s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) hfile ht1
    rwa [show (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)).readReg .rax = UInt64.ofNat status
      from hax] at hp

/-! ## The root's call (blocks 10–12 + big-`Nat` render blocks) -/

/-- Execute block 10 (`callRoot`) register setup and package `AtCall` for the root export. -/
private theorem cb_callRoot_setup {r : Linked.Root} (hrm : PlainRootMatches input r)
    {s₀ : ByteEval.State} {w : Word} {bytes' : Word → UInt8}
    {c : Core} {fl : ByteEval.Flags}
    (hc14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hc13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hmem : c.memory.bytes = bytes') (hrdx : c.readReg .rdx = w) :
    ∃ s₂, ByteEval.run ce.bytes fetchBase 10 ⟨c, (cbAt ce).addr 10 0, fl⟩ = .ok s₂ ∧
      AtCall ce.bytes input.object r.symbol ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl))
        [w] bytes' s₂ := by
  have e0 := ShellAt.step_movR (P := cbAt ce) (b := 10) (j := 0) (cb_lt49 ce (by decide))
    (d := .rdi) (s := .r14) (by cbb ce 10 Bytes.BBk.block_callRoot) c fl
  let k0 := c.setReg .rdi (c.readReg .r14)
  have e1 := ShellAt.step_movR (P := cbAt ce) (b := 10) (j := 1) (cb_lt49 ce (by decide))
    (d := .rsi) (s := .rdx) (by cbb ce 10 Bytes.BBk.block_callRoot) k0 fl
  let k1 := k0.setReg .rsi (k0.readReg .rdx)
  have e2 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 2) (cb_lt49 ce (by decide))
    (r := .rdx) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k1 fl
  let k2 := k1.setReg .rdx 0
  have e3 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 3) (cb_lt49 ce (by decide))
    (r := .rcx) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k2 fl
  let k3 := k2.setReg .rcx 0
  have e4 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 4) (cb_lt49 ce (by decide))
    (r := .r8) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k3 fl
  let k4 := k3.setReg .r8 0
  have e5 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 5) (cb_lt49 ce (by decide))
    (r := .r9) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k4 fl
  let k5 := k4.setReg .r9 0
  have e6 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 6) (cb_lt49 ce (by decide))
    (r := .r10) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k5 fl
  let k6 := k5.setReg .r10 0
  have e7 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 7) (cb_lt49 ce (by decide))
    (r := .r11) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k6 fl
  let k7 := k6.setReg .r11 0
  have e8 := ShellAt.step_movI (P := cbAt ce) (b := 10) (j := 8) (cb_lt49 ce (by decide))
    (r := .rax) (v := 0) (by cbb ce 10 Bytes.BBk.block_callRoot) k7 fl
  let k8 := k7.setReg .rax 0
  have e9 := ShellAt.step_movR (P := cbAt ce) (b := 10) (j := 9) (cb_lt49 ce (by decide))
    (d := .rsp) (s := .r13) (by cbb ce 10 Bytes.BBk.block_callRoot) k8 fl
  let k9 := k8.setReg .rsp (k8.readReg .r13)
  have hrun : ByteEval.run ce.bytes fetchBase 10 ⟨c, (cbAt ce).addr 10 0, fl⟩ = .ok ⟨k9, (cbAt ce).addr 10 10, fl⟩ :=
    run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7)
      (run_comp (run_one e8) (run_one e9)))))))))
  obtain ⟨tRoot, htRoot, hcalls⟩ := ShellAt.callsTo (P := cbAt ce) (b := 10) (j := 10) (cb_lt49 ce (by decide))
    (by cbb ce 10 Bytes.BBk.block_callRoot) (s := ⟨k9, (cbAt ce).addr 10 10, fl⟩) rfl
  simp only [cbAt, exportAt, Option.map_eq_some_iff] at htRoot
  obtain ⟨off, hoff, rfl⟩ := htRoot
  refine ⟨⟨k9, (cbAt ce).addr 10 10, fl⟩, hrun,
    ⟨off, by rw [hrm.1]; exact hoff, by rwa [← Nat.add_assoc, UInt64.ofNat_add] at hcalls⟩,
    ?_, ?_, ?_, hmem, rfl, rfl⟩
  · show UInt64.ofNat (cbRet ce 10 11) = (cbAt ce).addr 10 10 + 5
    exact (next_addr (p := (cbAt ce).prog) (origin := ce.plan.placement.shellOffset) (b := 10)
      (j := 10) (i := .callExport input.root) (by cbb ce 10 Bytes.BBk.block_callRoot)).symm
  · intro g hg
    cases g with
    | rsp => exact absurd rfl hg
    | rdi => exact (show k9.readReg .rdi = c.readReg .r14 from rfl).trans hc14
    | rsi => exact (show k9.readReg .rsi = c.readReg .rdx from rfl).trans hrdx
    | rdx => rfl
    | rcx => rfl
    | r8 => rfl
    | r9 => rfl
    | r10 => rfl
    | r11 => rfl
    | rax => rfl
    | rbx => rfl
    | rbp => rfl
    | r12 => rfl
    | r13 => rfl
    | r14 => rfl
    | r15 => rfl
  · exact ((show k9.readReg .rsp = c.readReg .r13 from rfl).trans hc13).trans (cb_sp_add8 ce s₀).symm

/-- One-step return-address projection avoiding unfolding `cbAt` during kernel checking. -/
private theorem cb_site_ret {s₀ : ByteEval.State} {c : Core} {fl : ByteEval.Flags} :
    ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).ret = (cbAt ce).addr 10 11 :=
  rfl

/-- From block 10's return (`s'.rip = (cbAt ce).addr 10 11`) with `rax = 0` and balanced stack to
block 12 (`B.result`). -/
private theorem cb_root_back_ok {s' : ByteEval.State}
    (hrip : s'.rip = (cbAt ce).addr 10 11)
    (hsp : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hax : s'.core.readReg .rax = 0) :
    ∃ (k : Nat) (fl' : ByteEval.Flags),
      ByteEval.run ce.bytes fetchBase k s' =
        .ok ⟨s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop), (cbAt ce).addr 12 0, fl'⟩ := by
  have hc10 : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
    rw [hsp, hr13]; simp [Condition.holds]
  obtain ⟨f10, e10⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 10) (j := 11) (cb_lt49 ce (by decide))
    (by cbb ce 10 Bytes.BBk.block_callRoot) (by cbb ce 10 Bytes.BBk.block_callRoot) s'.core s'.flags hc10
  have e10' : ByteEval.run ce.bytes fetchBase 3 s' = .ok ⟨s'.core, (cbAt ce).addr 11 0, f10⟩ := by
    rw [show s' = ⟨s'.core, (cbAt ce).addr 10 11, s'.flags⟩ from by rw [← hrip]]; exact e10
  have e11 := ShellAt.step_movI (P := cbAt ce) (b := 11) (j := 0) (cb_lt49 ce (by decide))
    (r := .rsp) (v := input.layout.shellTop) (by cbb ce 11 Bytes.BBk.block_rootBack) s'.core f10
  let c11 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax0 : (c11.readReg .rax != 0) = false := by
    change (s'.core.readReg .rax != 0) = false; rw [hax]; rfl
  obtain ⟨f12, e12⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 11) (j := 1) (cb_lt49 ce (by decide))
    (by cbb ce 11 Bytes.BBk.block_rootBack) (by cbb ce 11 Bytes.BBk.block_rootBack) c11 f10 hax0
  exact ⟨_, f12, run_comp e10' (run_comp (run_one e11) e12)⟩

omit ce in
private theorem cb_withSite_other (D : Driver) (site : Driver.Site) (g : GPR) :
    (D.withSite site).other g = site.other g := rfl

private theorem cb_root_ok_arms {r : Linked.Root} (hrm : PlainRootMatches input r)
    (L : Linked) (s₀ : ByteEval.State) (hLD : L.driver = cbInitDriver ce s₀)
    {c : Core} {fl : ByteEval.Flags} {bytes' : Word → UInt8}
    (hcBp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hc13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hfileB : ∀ i < ce.bytes.size, bytes' (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {s' : ByteEval.State} {w' : Word} {mem' : Memory}
    (hret : Returned ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)) bytes' 0 s')
    (hrdx' : s'.core.readReg .rdx = w') (hbytes' : s'.core.memory.bytes = mem'.bytes)
    {n : Nat} {σ : List Sys} (ht2 : TraceN ce.bytes n s' σ) :
    ResArmsBytes input.result (.ok (L.observeBig r w' mem')) σ := by
  have hfile' : FileIn (cbAt ce) s'.core.memory :=
    cb_fileIn_frame ce s₀ hfileB (fun a ha => hret.frame a (by rw [Driver.withSite_mapped]; exact ha))
  have hrbp' : s'.core.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
    ((hret.saved .rbp (by simp [SysV.calleeSaved])).trans
      ((cb_withSite_other _ _ .rbp).trans (cbRootSite_other_saved ce c fl (by simp [SysV.calleeSaved])))).trans hcBp
  have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    ((hret.saved .r13 (by simp [SysV.calleeSaved])).trans
      ((cb_withSite_other _ _ .r13).trans (cbRootSite_other_saved ce c fl (by simp [SysV.calleeSaved])))).trans hc13
  have hsp' : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop :=
    hret.rsp.trans (cb_sp_add8 ce s₀)
  obtain ⟨_, f12, hback⟩ := cb_root_back_ok ce (hret.rip.trans (cb_site_ret ce)) hsp' hr13' hret.rax
  let c11 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  rcases TraceN.through hback ht2 with rfl | ⟨-, ht12⟩
  · exact resArmsBytes_nil _ _
  have hres12 := cb_result_path ce (core := c11) hrbp' rfl hfile' ht12
  have hdxW : c11.readReg .rdx = w' := hrdx'
  rw [hdxW] at hres12
  rcases hres12 with ⟨hodd, hif⟩ | ⟨heven, hne, hrep⟩ | ⟨heven, hk, hrest⟩
  · cases hok : plainResultOk input.result w'
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hif
      exact .inr (.inl ⟨obs_notValue_odd hrm L mem' hodd hok, hif⟩)
    · simp only [hok, ↓reduceIte] at hif
      have hlt63 : w'.toNat / 2 < 2 ^ 63 := by
        have hlt : w'.toNat < 2 ^ 64 := w'.toBitVec.isLt
        omega
      have hlen63 : (Plain.renderPlain input.result (w'.toNat / 2)).length < 2 ^ 63 := by
        have hd := (Plain.natDecimal_length_le (w'.toNat / 2) hlt63).2
        cases input.result <;> simp [Plain.renderPlain] <;> omega
      exact .inl ⟨_, obs_value hrm L mem' hok, .inl ⟨hif, .inr hlen63⟩⟩
  · exact .inr (.inl ⟨obs_notValue_enum hrm L mem' heven hne, hrep⟩)
  · rcases hrest with rfl | ⟨c3, fl3, n3, ht3, hmem3, hkeep3⟩
    · exact resArmsBytes_nil _ _
    have hdx3 : c3.readReg .rdx = w' := (hkeep3 .rdx (by decide) (by decide)).trans hdxW
    have hres3 := cb_render_arms ce hrm hk L s₀ hLD (mem := mem')
      (by rw [hmem3]; exact hbytes') (hmem3 ▸ hfile')
      ((hkeep3 .rsp (by decide) (by decide)).trans rfl) (by rw [hdx3]; exact heven) ht3
    rw [hdx3] at hres3
    exact hres3

private theorem cb_root_res_arms {r : Linked.Root} (hrm : PlainRootMatches input r)
    (L : Linked) (s₀ : ByteEval.State) (hLD : L.driver = cbInitDriver ce s₀)
    {c : Core} {fl : ByteEval.Flags} {w : Word} {bytes' : Word → UInt8}
    (hcBp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hc13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hfileB : ∀ i < ce.bytes.size, bytes' (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {s₂ : ByteEval.State} {k : Nat}
    (hAt : AtCall ce.bytes input.object r.symbol ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl))
      [w] bytes' s₂)
    {n : Nat} (hn : n ≤ k) {σ : List Sys} (ht1 : TraceN ce.bytes n s₂ σ) :
    ResArmsBytes input.result
      ((ObjectEval.call input.object r.symbol
          ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).base
          (((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).core [w] bytes')
          ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).flags k).map
        (fun v' => L.observeBig r v'.1 v'.2)) σ := by
  obtain ⟨text, htext, htw, hfit⟩ := cb_file_text ce
  have hli := hAt.lifts htext htw hfit (cbRootDriver_ok ce s₀ c fl) rfl k
  have hfail : ∀ {s' : ByteEval.State} {st : Nat} {n' : Nat},
      st ≠ 0 → st < 2 ^ 64 →
      Returned ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)) bytes' (UInt64.ofNat st) s' →
      TraceN ce.bytes n' s' σ → ReportsMsg (failMessage (UInt64.ofNat st)) σ := by
    intro s' st n' hne hlt hret ht2
    have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
      ((hret.saved .r13 (by simp [SysV.calleeSaved])).trans
        ((cb_withSite_other _ _ .r13).trans (cbRootSite_other_saved ce c fl (by simp [SysV.calleeSaved])))).trans hc13
    exact cb_back_fail ce (b := 10) (j := 11) (next := 11) (.inr ⟨rfl, rfl, rfl⟩)
      hne hlt (hret.rip.trans (cb_site_ret ce)) (hret.rsp.trans (cb_sp_add8 ce s₀)) hr13'
      hret.rax (cb_fileIn_frame ce s₀ hfileB (fun a ha => hret.frame a (by rw [Driver.withSite_mapped]; exact ha))) ht2
  cases hres : ObjectEval.call input.object r.symbol
      ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).base
      (((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).core [w] bytes')
      ((cbInitDriver ce s₀).withSite (cbRootSite ce c fl)).flags k with
  | timeout =>
    rw [hres] at hli
    rcases hli with ⟨s', hr'⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨hle, -⟩
      · exact resArmsBytes_nil _ _
      · omega
    · rw [TraceN.nil_of_faults hf ht1]; exact resArmsBytes_nil _ _
  | stuck => exact .inr (.inr (.inr (.inr rfl)))
  | trap =>
    rw [hres] at hli
    rcases hli with ⟨_, s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact resArmsBytes_nil _ _
      have hrep := hfail (by decide) (by decide) hret ht2
      have hm4 : failMessage (UInt64.ofNat 4) = .trap := by decide
      rw [hm4] at hrep; exact .inr (.inr (.inl ⟨.trap, rfl, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]; exact resArmsBytes_nil _ _
  | resource f =>
    rw [hres] at hli
    rcases hli with ⟨_, s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact resArmsBytes_nil _ _
      cases f with
      | heap =>
        have hrep := hfail (by decide) (by decide) hret ht2
        have hm : failMessage (UInt64.ofNat 1) = .heap := by decide
        rw [hm] at hrep; exact .inr (.inr (.inl ⟨.heap, rfl, hrep⟩))
      | stack =>
        have hrep := hfail (by decide) (by decide) hret ht2
        have hm : failMessage (UInt64.ofNat 2) = .stack := by decide
        rw [hm] at hrep; exact .inr (.inr (.inl ⟨.stack, rfl, hrep⟩))
      | natOverflow =>
        have hrep := hfail (by decide) (by decide) hret ht2
        have hm : failMessage (UInt64.ofNat 3) = .natOverflow := by decide
        rw [hm] at hrep; exact .inr (.inr (.inl ⟨.natOverflow, rfl, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]; exact resArmsBytes_nil _ _
  | ok p =>
    obtain ⟨w', mem'⟩ := p
    rw [hres] at hli
    rcases hli with ⟨_, s', -, hr', hret, hrdx', hbytes', -⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact resArmsBytes_nil _ _
      exact cb_root_ok_arms ce hrm L s₀ hLD hcBp hc13 hfileB hret hrdx' hbytes' ht2
    · rw [TraceN.nil_of_faults hf ht1]; exact resArmsBytes_nil _ _

theorem cb_root_call {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8} {k : Nat}
    {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    {w : Word} {bytes' : Word → UInt8}
    (hcb : ∀ c' fl', callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')) r bs k =
      ((linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')).rootCallWords r [w] bytes' k).map
        fun v' => (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')).linked.observeBig r v'.1 v'.2)
    (hfileB : ∀ i < ce.bytes.size, bytes' (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {c : Core} {fl : ByteEval.Flags}
    (hmem : c.memory.bytes = bytes') (hrdx : c.readReg .rdx = w)
    (hsaved : ∀ g ∈ SysV.calleeSaved, c.readReg g = s₀.core.registers g)
    {n : Nat} (hn : n ≤ k) {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cbAt ce).addr 10 0, fl⟩ σ) :
    AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  have hD1 := cbInitDriver_ok ce s₀
  have hD2 := cbRootDriver_ok ce s₀ c fl
  have hc14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (hsaved .r14 (by simp [SysV.calleeSaved])).trans hr14
  have hc13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved .r13 (by simp [SysV.calleeSaved])).trans hr13
  have hcBp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
    (hsaved .rbp (by simp [SysV.calleeSaved])).trans hrbp
  obtain ⟨s₂, hrun, hAt⟩ := cb_callRoot_setup ce hrm (s₀ := s₀) hc14 hc13 hmem hrdx
  rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
  · exact ResArmsBytes.lift (k := 0) hroot0 hD1 hD2 (resArmsBytes_nil _ _)
  exact ResArmsBytes.lift hroot0 hD1 hD2 (by
    rw [hcb c fl]
    exact cb_root_res_arms ce hrm (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c fl)).linked
      s₀ rfl hcBp hc13 hfileB hAt (by omega) ht1)

/-! ## From `cx_init`'s return to the root's call -/

theorem cb_after_init {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8}
    (hlen : bs.length < inputCap input.layout) {k : Nat} {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr12 : s₀.core.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : s₀.core.readReg .r15 = UInt64.ofNat bs.length)
    (hinitBytesEq : (cbInitDriver ce s₀).initBytes = s₀.core.memory.bytes)
    (hbuf0 : BufferHolds input s₀.core.memory bs) (hfile0 : FileIn (cbAt ce) s₀.core.memory)
    {mem0 : Word → UInt8}
    (hcb : ∀ c' fl', callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')) r bs k =
      cbAfterInit (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl'))
        (cbInitDriver ce s₀) r bs k mem0)
    {s₁ : ByteEval.State}
    (hret : Returned (cbInitDriver ce s₀) (cbInitDriver ce s₀).initBytes 0 s₁)
    (hbytes : s₁.core.memory.bytes = mem0)
    {n : Nat} (hn : n ≤ k) {σ : List Sys} (ht : TraceN ce.bytes n s₁ σ) :
    AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hD1 := cbInitDriver_ok ce s₀
  have hnil : AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs [] :=
    ResArmsBytes.lift (k := 0) hroot0 hD1 (cbRootDriver_ok ce s₀ s₀.core s₀.flags) (resArmsBytes_nil _ _)
  have hsaved1 : ∀ g ∈ SysV.calleeSaved, s₁.core.readReg g = s₀.core.registers g := hret.saved
  have hsp1 : s₁.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hret.rsp.trans (cb_sp_add8 ce s₀)
  have hr13_1 : s₁.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved1 .r13 (by simp [SysV.calleeSaved])).trans hr13
  have hfile1 : FileIn (cbAt ce) s₁.core.memory :=
    cb_fileIn_frame ce s₀ (by rw [hinitBytesEq]; exact fun i hi => hfile0 i (by rw [cbAt_image]; exact hi)) hret.frame
  have hc8 : Condition.holds .ne .w64 (s₁.core.readReg .rsp) (s₁.core.readReg .r13) = false := by
    rw [hsp1, hr13_1]; simp [Condition.holds]
  obtain ⟨f1, e1⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 8) (j := 10) (cb_lt49 ce (by decide))
    (by cbb ce 8 Bytes.BBk.block_callInit) (by cbb ce 8 Bytes.BBk.block_callInit) s₁.core s₁.flags hc8
  have hrip1 : s₁.rip = (cbAt ce).addr 8 10 := hret.rip
  have e1' : ByteEval.run ce.bytes fetchBase 3 s₁ = .ok ⟨s₁.core, (cbAt ce).addr 9 0, f1⟩ := by
    rw [show s₁ = ⟨s₁.core, (cbAt ce).addr 8 10, s₁.flags⟩ from by rw [← hrip1]]; exact e1
  have e2 := ShellAt.step_movI (P := cbAt ce) (b := 9) (j := 0) (cb_lt49 ce (by decide))
    (r := .rsp) (v := input.layout.shellTop) (by cbb ce 9 Bytes.BBk.block_initBack) s₁.core f1
  let c9 := s₁.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax0 : (c9.readReg .rax != 0) = false := by
    change (s₁.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
  obtain ⟨f2, e3⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 9) (j := 1) (cb_lt49 ce (by decide))
    (by cbb ce 9 Bytes.BBk.block_initBack) (by cbb ce 9 Bytes.BBk.block_initBack) c9 f1 hax0
  rcases TraceN.through (run_comp e1' (run_comp (run_one e2) e3)) ht with rfl | ⟨_, ht9⟩
  · exact hnil
  have hr12' : c9.readReg .r12 = UInt64.ofNat (inputBase input.layout) :=
    (show c9.readReg .r12 = s₁.core.readReg .r12 from rfl).trans
      ((hsaved1 .r12 (by simp [SysV.calleeSaved])).trans hr12)
  have hr14' : c9.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (show c9.readReg .r14 = s₁.core.readReg .r14 from rfl).trans
      ((hsaved1 .r14 (by simp [SysV.calleeSaved])).trans hr14)
  have hr15' : c9.readReg .r15 = UInt64.ofNat bs.length :=
    (show c9.readReg .r15 = s₁.core.readReg .r15 from rfl).trans
      ((hsaved1 .r15 (by simp [SysV.calleeSaved])).trans hr15)
  have hbuf9 : ∀ j < bs.length, c9.memory.bytes (UInt64.ofNat (inputBase input.layout + j)) = bs[j]! := by
    intro j hj
    show s₁.core.memory.bytes _ = _
    rw [hret.frame (UInt64.ofNat (inputBase input.layout + j))
      (cbDriver_unmapped ce s₀ (.inr (.inl (by rw [toNat_small (by omega)]; omega)))), hinitBytesEq]
    exact hbuf0 j hj
  have hbuild := cb_build ce (D := cbInitDriver ce s₀) rfl rfl hlen (c := c9) (fl := f2)
    hr12' hr14' hr15' hbuf9
  have hc9mem : c9.memory.bytes = mem0 := hbytes
  rw [hc9mem] at hbuild
  cases hlay : layList (cbInitDriver ce s₀) mem0 bs with
  | none =>
    have hcall : callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce s₀.core s₀.flags))
        r bs k = .resource .heap := by rw [hcb]; exact cbAfterInit_none hlay
    apply ResArmsBytes.lift (D := cbInitDriver ce s₀) (site := cbRootSite ce s₀.core s₀.flags) (k := k)
      hroot0 hD1 (cbRootDriver_ok ce s₀ s₀.core s₀.flags)
    rw [hcall]
    rcases hbuild.1 hlay with ⟨m, c', fl', hr, hm⟩ | ⟨m, hf⟩
    · rcases TraceN.through hr ht9 with rfl | ⟨-, ht'⟩
      · exact resArmsBytes_nil _ _
      exact .inr (.inr (.inl ⟨.heap, rfl, cb_report_path_at ce .heap rfl (core := c') (fl := fl') (hm ▸ hfile1) ht'⟩))
    · rw [TraceN.nil_of_faults hf ht9]; exact resArmsBytes_nil _ _
  | some p =>
    obtain ⟨bytes', w⟩ := p
    have hcb' : ∀ c' fl', callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')) r bs k =
        ((linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')).rootCallWords r [w] bytes' k).map
          fun v' => (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')).linked.observeBig r v'.1 v'.2 :=
      fun c' fl' => by rw [hcb]; exact cbAfterInit_some hlay
    have hfileB : ∀ i < ce.bytes.size, bytes' (UInt64.ofNat (fileBase + i)) = ce.bytes[i]! := by
      intro i hi
      obtain ⟨hreg, hsz⟩ := cbInitDriver_region ce s₀
      rw [layList_low (a := UInt64.ofNat (fileBase + i)) (by rw [hreg, hsz]; omega) hlay
        (by rw [hreg, toNat_small (by omega)]; omega), ← hbytes]
      exact hfile1 i (by rw [cbAt_image]; exact hi)
    rcases hbuild.2 bytes' w hlay with ⟨m, c', fl', hr, hmem', hrdx', hkept⟩ | ⟨m, hf⟩
    · rcases TraceN.through hr ht9 with rfl | ⟨_, ht10⟩
      · exact hnil
      have hsaved' : ∀ g ∈ SysV.calleeSaved, c'.readReg g = s₀.core.registers g := by
        intro g hg
        have hgs := hsaved1 g hg
        simp [SysV.calleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hkept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      exact cb_root_call ce hroot0 hrm hrbp hr13 hr14 hcb' hfileB hmem' hrdx' hsaved' (by omega) ht10
    · rw [TraceN.nil_of_faults hf ht9]; exact hnil

theorem cb_from_initCall_at {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8}
    (hlen : bs.length < inputCap input.layout) {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr12 : s₀.core.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : s₀.core.readReg .r15 = UInt64.ofNat bs.length)
    (hinitBytesEq : (cbInitDriver ce s₀).initBytes = s₀.core.memory.bytes)
    (hbuf0 : BufferHolds input s₀.core.memory bs) (hfile0 : FileIn (cbAt ce) s₀.core.memory)
    (hAtInit : AtCall ce.bytes input.object Rt.Procs.initSymbol (cbInitDriver ce s₀)
      [(cbInitDriver ce s₀).size, (cbInitDriver ce s₀).budget] (cbInitDriver ce s₀).initBytes s₀)
    {k : Nat} {σ : List Sys} (ht1 : TraceN ce.bytes k s₀ σ) :
    AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  have hD1 := cbInitDriver_ok ce s₀
  obtain ⟨text, htext, htw, hfit⟩ := cb_file_text ce
  have hli := hAtInit.lifts htext htw hfit hD1 rfl k
  have hnil : AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs [] :=
    ResArmsBytes.lift (k := 0) hroot0 hD1 (cbRootDriver_ok ce s₀ s₀.core s₀.flags) (resArmsBytes_nil _ _)
  have hcb : ∀ c' fl', callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl')) r bs k =
      (ObjectEval.call input.object Rt.Procs.initSymbol (cbInitDriver ce s₀).base
        ((cbInitDriver ce s₀).core [(cbInitDriver ce s₀).size, (cbInitDriver ce s₀).budget]
          (cbInitDriver ce s₀).initBytes) (cbInitDriver ce s₀).flags k).bind
        fun v => cbAfterInit (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce c' fl'))
          (cbInitDriver ce s₀) r bs k v.2.bytes :=
    fun _ _ => rfl
  have hfileI : ∀ {m : Memory}, (∀ a, (cbInitDriver ce s₀).mapped a = false →
      m.bytes a = (cbInitDriver ce s₀).initBytes a) → FileIn (cbAt ce) m :=
    fun hfr => cb_fileIn_frame ce s₀ (by rw [hinitBytesEq]; exact fun i hi => hfile0 i (by rw [cbAt_image]; exact hi)) hfr
  cases hi : ObjectEval.call input.object Rt.Procs.initSymbol (cbInitDriver ce s₀).base
      ((cbInitDriver ce s₀).core [(cbInitDriver ce s₀).size, (cbInitDriver ce s₀).budget]
        (cbInitDriver ce s₀).initBytes) (cbInitDriver ce s₀).flags k with
  | timeout =>
    rw [hi] at hli
    have hcall : callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce s₀.core s₀.flags))
        r bs k = .timeout := by rw [hcb, hi]; rfl
    rcases hli with ⟨s', hr'⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨hle, -⟩
      · exact hnil
      · omega
    · rw [TraceN.nil_of_faults hf ht1]; exact hnil
  | stuck =>
    have hcall : callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce s₀.core s₀.flags))
        r bs k = .stuck := by rw [hcb, hi]; rfl
    exact ResArmsBytes.lift hroot0 hD1 (cbRootDriver_ok ce s₀ s₀.core s₀.flags) (by rw [hcall]; exact .inr (.inr (.inr (.inr rfl))))
  | trap =>
    rw [hi] at hli
    have hcall : callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce s₀.core s₀.flags))
        r bs k = .trap := by rw [hcb, hi]; rfl
    apply ResArmsBytes.lift hroot0 hD1 (cbRootDriver_ok ce s₀ s₀.core s₀.flags)
    rw [hcall]
    rcases hli with ⟨m', s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact resArmsBytes_nil _ _
      have hrep := cb_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 4)
        (by decide) (by decide) hret.rip (hret.rsp.trans (cb_sp_add8 ce s₀))
        ((hret.saved .r13 (by simp [SysV.calleeSaved])).trans hr13) hret.rax (hfileI hret.frame) ht2
      have hm4 : failMessage (UInt64.ofNat 4) = .trap := by decide
      rw [hm4] at hrep; exact .inr (.inr (.inl ⟨.trap, rfl, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]; exact resArmsBytes_nil _ _
  | resource f =>
    rw [hi] at hli
    have hcall : callCellsBytes (linkedOf input.object roots (cbInitDriver ce s₀) (cbRootSite ce s₀.core s₀.flags))
        r bs k = .resource f := by rw [hcb, hi]; rfl
    apply ResArmsBytes.lift hroot0 hD1 (cbRootDriver_ok ce s₀ s₀.core s₀.flags)
    rw [hcall]
    rcases hli with ⟨m', s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact resArmsBytes_nil _ _
      have hsp' := hret.rsp.trans (cb_sp_add8 ce s₀)
      have hr13' := (hret.saved .r13 (by simp [SysV.calleeSaved])).trans hr13
      have hfile' := hfileI hret.frame
      cases f with
      | heap =>
        have hrep := cb_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 1)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 1) = .heap := by decide
        rw [hm] at hrep; exact .inr (.inr (.inl ⟨.heap, rfl, hrep⟩))
      | stack =>
        have hrep := cb_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 2)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 2) = .stack := by decide
        rw [hm] at hrep; exact .inr (.inr (.inl ⟨.stack, rfl, hrep⟩))
      | natOverflow =>
        have hrep := cb_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 3)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 3) = .natOverflow := by decide
        rw [hm] at hrep; exact .inr (.inr (.inl ⟨.natOverflow, rfl, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]; exact resArmsBytes_nil _ _
  | ok v =>
    obtain ⟨w0, mem0⟩ := v
    rw [hi] at hli
    rcases hli with ⟨m₁, s₁, hm₁, hr₁, hret₁, -, hb₁, -⟩ | hf
    · rcases TraceN.through hr₁ ht1 with rfl | ⟨_, ht'⟩
      · exact hnil
      exact cb_after_init ce hroot0 hrm hlen hrbp hr12 hr13 hr14 hr15 hinitBytesEq hbuf0 hfile0
        (mem0 := mem0.bytes) (fun c' fl' => by rw [hcb c' fl', hi]; rfl) hret₁ hb₁ (Nat.sub_le _ _) ht'
    · rw [TraceN.nil_of_faults hf ht1]; exact hnil

/-! ## From `callInit` (block 8) -/

theorem cb_from_callInit {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8}
    {core : Core} {fl : ByteEval.Flags}
    (hregs : ReadRegs input core bs.length) (hbuf : BufferHolds input core.memory bs)
    (hfile : FileIn (cbAt ce) core.memory) (hlen : bs.length < inputCap input.layout)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 8 0, fl⟩ σ) :
    AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have e0 := ShellAt.step_movI (P := cbAt ce) (b := 8) (j := 0) (cb_lt49 ce (by decide))
    (r := .rax) (v := input.layout.budget) (by cbb ce 8 Bytes.BBk.block_callInit) core fl
  let c0 := core.setReg .rax (UInt64.ofNat input.layout.budget)
  let sDummy : ByteEval.State := ⟨core, (cbAt ce).addr 8 9, fl⟩
  have hnil : AfterCellsBytesInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs [] :=
    ResArmsBytes.lift (D := cbInitDriver ce sDummy) (site := cbRootSite ce core fl) (k := 0)
      hroot0 (cbInitDriver_ok ce sDummy) (cbRootDriver_ok ce sDummy core fl) (resArmsBytes_nil _ _)
  rcases TraceN.through (run_one e0) ht with rfl | ⟨-, ht0⟩
  · exact hnil
  rcases ShellAt.step_store64 (P := cbAt ce) (b := 8) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 8 Bytes.BBk.block_callInit) c0 fl with ⟨mem1, hw1, e1⟩ | ⟨_, efault⟩
  · let c1 : Core := { c0 with memory := mem1 }
    have e2 := ShellAt.step_movR (P := cbAt ce) (b := 8) (j := 2) (cb_lt49 ce (by decide))
      (d := .rdi) (s := .r14) (by cbb ce 8 Bytes.BBk.block_callInit) c1 fl
    rw [show c1.readReg .r14 = UInt64.ofNat input.layout.regionStart from hregs.r14] at e2
    let c2 := c1.setReg .rdi (UInt64.ofNat input.layout.regionStart)
    have e3 := ShellAt.step_movI (P := cbAt ce) (b := 8) (j := 3) (cb_lt49 ce (by decide))
      (r := .rsi) (v := heap input.layout) (by cbb ce 8 Bytes.BBk.block_callInit) c2 fl
    let c3 := c2.setReg .rsi (UInt64.ofNat (heap input.layout))
    have e4 := ShellAt.step_movI (P := cbAt ce) (b := 8) (j := 4) (cb_lt49 ce (by decide))
      (r := .rdx) (v := input.layout.budget) (by cbb ce 8 Bytes.BBk.block_callInit) c3 fl
    let c4 := c3.setReg .rdx (UInt64.ofNat input.layout.budget)
    have e5 := ShellAt.step_movI (P := cbAt ce) (b := 8) (j := 5) (cb_lt49 ce (by decide))
      (r := .rcx) (v := 0) (by cbb ce 8 Bytes.BBk.block_callInit) c4 fl
    let c5 := c4.setReg .rcx 0
    have e6 := ShellAt.step_movI (P := cbAt ce) (b := 8) (j := 6) (cb_lt49 ce (by decide))
      (r := .r8) (v := 0) (by cbb ce 8 Bytes.BBk.block_callInit) c5 fl
    let c6 := c5.setReg .r8 0
    have e7 := ShellAt.step_movI (P := cbAt ce) (b := 8) (j := 7) (cb_lt49 ce (by decide))
      (r := .r9) (v := 0) (by cbb ce 8 Bytes.BBk.block_callInit) c6 fl
    let c7 := c6.setReg .r9 0
    have e8 := ShellAt.step_movR (P := cbAt ce) (b := 8) (j := 8) (cb_lt49 ce (by decide))
      (d := .rsp) (s := .r13) (by cbb ce 8 Bytes.BBk.block_callInit) c7 fl
    rw [show c7.readReg .r13 = UInt64.ofNat input.layout.stackTop from hregs.r13] at e8
    let c8 := c7.setReg .rsp (UInt64.ofNat input.layout.stackTop)
    have hrun8 := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7)
        (run_one e8)))))))
    rcases TraceN.through hrun8 ht0 with rfl | ⟨-, ht1⟩
    · exact hnil
    let s₀ : ByteEval.State := ⟨c8, (cbAt ce).addr 8 9, fl⟩
    have hmem1Eq : mem1 = core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
        (UInt64.ofNat input.layout.budget) := by
      have heval : (SB.at_ .r14 16).eval c0 = UInt64.ofNat input.layout.regionStart + 16 := by
        rw [eval_at c0 .r14 (by decide)]; exact congrArg (· + 16) hregs.r14
      rw [heval] at hw1; exact write?_ok hw1
    have hinitBytesEq : (cbInitDriver ce s₀).initBytes = s₀.core.memory.bytes := by
      unfold Driver.initBytes
      rw [cbInitDriver_ctx_sub48 ce s₀]
      funext a
      have hbud : (cbInitDriver ce s₀).budget = UInt64.ofNat input.layout.budget := rfl
      have hinit : (cbInitDriver ce s₀).init = mem1.bytes := rfl
      change _ = mem1.bytes a
      rw [hbud, hinit, hmem1Eq]
      exact congrFun (write_twice_bytes core.memory (fun _ => true) (fun _ => true)
        (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)) a
    have hapart : ∀ x, x < 2 ^ 47 → (x < input.layout.regionStart ∨ input.layout.regionStart + 24 ≤ x) →
        mem1.bytes (UInt64.ofNat x) = core.memory.bytes (UInt64.ofNat x) := by
      intro x hx hxr
      rw [hmem1Eq, write_bytes_apart]
      intro j hj heq
      simp [Width.bytes] at hj
      have h1 := congrArg UInt64.toNat heq
      rw [show (16 : Word) = UInt64.ofNat 16 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add, toNat_small (by omega), toNat_small (by omega)] at h1
      omega
    have hbuf0 : BufferHolds input s₀.core.memory bs := by
      intro j hj
      change mem1.bytes _ = _
      rw [hapart (inputBase input.layout + j) (by omega) (.inr (by omega))]
      exact hbuf j hj
    have hfile0 : FileIn (cbAt ce) s₀.core.memory := by
      intro i hi
      rw [cbAt_image] at hi ⊢
      change mem1.bytes _ = _
      rw [hapart (fileBase + i) (by omega) (.inl (by omega))]
      exact hfile i (by rw [cbAt_image]; exact hi)
    obtain ⟨tInit, htInit, hcallsInit⟩ := ShellAt.callsTo (P := cbAt ce) (b := 8) (j := 9) (cb_lt49 ce (by decide))
      (by cbb ce 8 Bytes.BBk.block_callInit) (s := s₀) rfl
    simp only [cbAt, exportAt, Option.map_eq_some_iff] at htInit
    obtain ⟨offInit, hoffInit, rfl⟩ := htInit
    have hAtInit : AtCall ce.bytes input.object Rt.Procs.initSymbol (cbInitDriver ce s₀)
        [(cbInitDriver ce s₀).size, (cbInitDriver ce s₀).budget] (cbInitDriver ce s₀).initBytes s₀ := by
      refine ⟨⟨offInit, hoffInit, by rwa [← Nat.add_assoc, UInt64.ofNat_add] at hcallsInit⟩, ?_, ?_, ?_, hinitBytesEq.symm, rfl, rfl⟩
      · show UInt64.ofNat (cbRet ce 8 10) = (cbAt ce).addr 8 9 + 5
        exact (next_addr (p := (cbAt ce).prog) (origin := ce.plan.placement.shellOffset) (b := 8)
          (j := 9) (i := .callExport Rt.Procs.initSymbol) (by cbb ce 8 Bytes.BBk.block_callInit)).symm
      · intro reg hreg
        cases reg <;> simp [Driver.core, Driver.regs, cbInitDriver, Bytes.bytesDriverAt, Layout.driverAt, s₀,
          c8, c7, c6, c5, c4, c3, c2, c1, c0, Core.readReg, Core.setReg, Registers.set] at hreg ⊢
      · show c8.readReg .rsp = (cbInitDriver ce s₀).sp + 8
        rw [show c8.readReg .rsp = UInt64.ofNat input.layout.stackTop from rfl]
        exact (cb_sp_add8 ce s₀).symm
    exact cb_from_initCall_at ce hroot0 hrm hlen hregs.rbp hregs.r12 hregs.r13 hregs.r14 hregs.r15
      hinitBytesEq hbuf0 hfile0 hAtInit ht1
  · rw [TraceN.nil_of_step_fault efault ht0]
    exact hnil

/-! ## The counted-cells standard-input shell theorem -/

/-- Every finite trace of an executable built by `X86.Exe.CellsBytes.writeChecked` from
`Process.Loaded` satisfies `CellsBytesShows` over `callCellsBytes`. -/
theorem cellsBytes_shell_sound {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.bytes s₀ σ) :
    CellsBytesShows (linkedOf input.object roots) ce.plan.placement.textSize input.result
      (fileBase + ce.plan.placement.dataOffset) (inputCap input.layout) args σ := by
  obtain ⟨n, ht0⟩ := Trace.toN hσ
  obtain ⟨hrip0, hfile0, hab0⟩ := hload
  have hrip0' : s₀.rip = (cbAt ce).addr 0 0 := hrip0.trans (cb_entry_addr ce)
  have ht0' : TraceN ce.bytes n ⟨s₀.core, (cbAt ce).addr 0 0, s₀.flags⟩ σ := by
    have : s₀ = ⟨s₀.core, (cbAt ce).addr 0 0, s₀.flags⟩ := by cases s₀; cases hrip0'; rfl
    rwa [← this]
  rcases cb_confine_run ce s₀.core s₀.flags hfile0 ht0' with
    href | hpre | ⟨core2, fl2, n2, σ2, rfl, ht2, hmem2, hrsp2⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  have hab2 : ArgBlock core2.memory (core2.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a) := by
    rw [hmem2, hrsp2]; exact hab0
  have hfile2 : FileIn (cbAt ce) core2.memory := by rw [hmem2]; exact hfile0
  rcases cb_args_run ce hab2 hfile2 ht2 with hcount | ⟨hargs, core3, fl3, n3, ht3, hmem3, hregs3⟩
  · exact .inr (.inr ⟨σ2, rfl, .inl hcount⟩)
  have hfile3 : FileIn (cbAt ce) core3.memory := by rw [hmem3]; exact hfile2
  rcases cb_read_loop ce (inputCap input.layout + 1) [] (by simp) hregs3 (fun j hj => absurd hj (by simp))
      hfile3 (Nat.zero_le _) ht3 with hpre | ⟨out, ρr, ρ', hrd, heq, hrest⟩
  · exact .inr (.inr ⟨σ2, rfl, .inr ⟨hargs, .inl hpre⟩⟩)
  refine .inr (.inr ⟨σ2, rfl, .inr ⟨hargs, .inr ⟨out, ρr, ρ', hrd, heq, ?_⟩⟩⟩)
  cases out with
  | full => exact hrest
  | error => exact hrest
  | eof bs =>
    obtain ⟨core, fl, m, ht, hregs, hbuf, hfile, hlen⟩ := hrest
    exact cb_from_callInit ce hroot0 hrm hregs hbuf hfile hlen ht

end

end IxCC.X86.Exe.CellsBytes
