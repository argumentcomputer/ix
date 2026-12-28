import IxCC.Exe.Cells.SafeRender
import IxCC.Exe.Cells.SafeArgs
import IxCC.Exe.Cells.SafePlace
import IxCC.X86.Exe.Cells.Proof.Sound
import IxCC.Exe.Cert.Proof.CellsCheck

/-! # Memory Safety (`Kept`) and Shipped-File Soundness for Counted Cells (`IxCC.Exe.Cells.Kept`)

Closes the third `Tier2` clause (`Kept` / `OutsideSegments` preservation) and shipped `.ix.cert`
`FileTrace` / `FileRun` soundness on the counted-cells shell (`X86.Exe.Cells.Certified`):

1. **Shell-level safe run, `Kept`, and trailer transfer**:
   * `cells_shell_kept_safe`: every `Run img s_img σ t_img` under `ExecAgree ce.bytes img` and
     `HeaderEquiv s_core s_img` either satisfies `SafeRunResult` (giving exact core `Run` transfer,
     `¬ Unspecified`, and `OutsideSegments` preservation) or has passed a `.stuck` object call.
   * `cells_shell_kept`, `cells_shell_trailer_sound`, `cells_shell_trailer_unspecified`.
2. **End-to-end replay & standalone verifier theorems**:
   * `runCells_exeInput_{kept,trailer_sound,trailer_unspecified}` and
     `runOptCells_exeInput_{kept,trailer_sound,trailer_unspecified}` (parametric in
     `CellsReplayEntriesCover`, plus `_of_natLibEqns` and `_of_nil`).
   * `verifyCellsTrailedExeBytes_trailer_sound` and `verifyCellsOptTrailedExeBytes_trailer_sound`
     (plus `_of_nil`): full `PlainShowsBig ∧ PlainExeOutcomeBig ∧ Kept ∧ ¬ Unspecified` directly
     on the shipped `.ix.cert` mapped image `shippedImg`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Plain (PlainRootMatches PlainShowsBig objPlainCallBig parseArgsListBig
  parseArgsListBig_ok_length)
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Recheck
open IxCC.Recheck.RcReplay
open IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Sem (Lang Obs Result)
open SB CB

/-! ## Section 1: Driver Safety and Block Helpers -/

section CellsCalls
variable {input : X86.Exe.Input} (ce : Cells.Certified input)

private theorem c_hb8 : blockAt (cellsAt ce).prog 8 = blockAt (X86.Exe.shell (cellsSpec ce)) 8 :=
  (cellsExeAt ce).block 8 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem c_hb9 : blockAt (cellsAt ce).prog 9 =
    ⟨#[mI .rsp input.layout.shellTop], ifNz .rax 33 50⟩ := by
  rw [cellsAt_prog]; exact CBk.block_initBack _

private theorem c_hb10 : blockAt (cellsAt ce).prog 10 = blockAt (X86.Exe.shell (cellsSpec ce)) 10 :=
  (cellsExeAt ce).block 10 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem c_hb11 : blockAt (cellsAt ce).prog 11 = blockAt (X86.Exe.shell (cellsSpec ce)) 11 :=
  (cellsExeAt ce).block 11 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem c_driver_mapped_safe (s₀ : ByteEval.State) {a : Word}
    (h : (cellsInitDriver ce s₀).mapped a = true) :
    noHeaderR a = true ∧ inSegsW (cSegs input) a = true := by
  have hout : ¬ OutsideSegments (cSegs input) a := by
    intro ho
    have hu := cellsInitDriver_unmapped ce s₀ (.inl ho)
    rw [h] at hu; cases hu
  have hL := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hge : dataBase ≤ a.toNat := by
    apply Nat.le_of_not_lt; intro hlt
    apply hout
    intro seg hseg
    simp only [cSegs, Layout.segments, List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl <;> (left; omega)
  have hnh : ¬ HeaderAddr a := c_notHeader_of_ge_dataBase hge
  exact ⟨noHeaderR_true_iff.mpr hnh, inSegsW_true_iff.mpr hout⟩

include ce in
private theorem c_budget_inRegion {o : Nat} (ho : o < 8) :
    ¬ OutsideSegments (cSegs input)
      (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 + UInt64.ofNat o) := by
  have hL := cellsLayout_numbers ce
  have hRlen : 4096 ≤ input.layout.region := hL.2.2.2.2.2.2.2.2.1
  have hto : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 + UInt64.ofNat o).toNat =
      input.layout.regionStart + 16 + o := by
    rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, toNat_small (by omega)]
  apply c_region_inRegion
  · rw [hto]; omega
  · rw [hto]; unfold regionEnd; omega

include ce in
private theorem c_slot_nh {d o : Nat} (hd : d ≤ 32) (ho : o < 8) :
    ¬ HeaderAddr (UInt64.ofNat (input.layout.stackTop + d) + UInt64.ofNat o) := by
  have hL := cellsLayout_numbers ce
  have hdB : dataBase = 268435456 := rfl
  apply c_notHeader_of_ge_dataBase
  rw [← UInt64.ofNat_add, toNat_small (by omega)]; omega

private theorem c_call_addr_ge64 {b : Nat} (hb : b < 103) {sym : String}
    (hsz : (blockAt (cellsAt ce).prog b).instructions.size = 10)
    (hi : (blockAt (cellsAt ce).prog b).instructions[9]? = some (.callExport sym)) :
    64 ≤ ((cellsAt ce).addr b 9 - fetchBase).toNat := by
  have ht := shell_term_lt (P := cellsAt ce) (b := b) (by rw [cellsAt_size]; exact hb)
  rw [hsz] at ht
  have hsucc := instrOffset_succ (blk := blockAt (cellsAt ce).prog b) (j := 9) hi
  rw [show (9 + 1 : Nat) = 10 from rfl] at hsucc
  exact shell_addr_ge64 (P := cellsAt ce) (c_origin_ge64 ce) (by omega)

private theorem c_initDriver_ctx_sub48 (s₀ : ByteEval.State) :
    (cellsInitDriver ce s₀).ctx - 48 = UInt64.ofNat input.layout.regionStart + 16 := by
  have hL := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  show ((UInt64.ofNat input.layout.regionStart + 64) - 48).toNat =
    (UInt64.ofNat input.layout.regionStart + 16).toNat
  have h64 :
      (UInt64.ofNat input.layout.regionStart + 64).toNat = input.layout.regionStart + 64 := by
    rw [show (64 : Word) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  rw [UInt64.toNat_sub_of_le _ _
      (by rw [UInt64.le_iff_toNat_le, h64, show (48 : Word).toNat = 48 from rfl]; omega),
    h64, show (48 : Word).toNat = 48 from rfl,
    show (16 : Word) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  omega

private theorem c_safe_returned_fail {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {s₀ : ByteEval.State} {cRoot : Core} {flRoot : ByteEval.Flags}
    {bytes : Word → UInt8} {status : Nat} (hst : status ≠ 0) (hstLt : status < 2 ^ 64)
    {s' s_img t_img : ByteEval.State} {k : Nat} {σ : List Sys}
    (hr13 : (s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop ∧
      Returned (cellsInitDriver ce s₀) bytes (UInt64.ofNat status) s') ∨
     (cRoot.readReg .r13 = UInt64.ofNat input.layout.stackTop ∧
      Returned ((cellsInitDriver ce s₀).withSite (cellsRootSite ce cRoot flRoot)) bytes
        (UInt64.ofNat status) s'))
    (heq : HeaderEquiv s' s_img) (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (cSegs input) s' s_img t_img σ := by
  have h64 := c_origin_ge64 ce
  have hE := cellsExeAt ce
  have hres : SafeRunResult ce.bytes img (cSegs input) s' s_img t_img σ ∨ False := by
    rcases hr13 with ⟨hr13_0, hret⟩ | ⟨hr13_0, hret⟩
    · have hsp : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop :=
        hret.rsp.trans (cells_sp_add8 ce s₀)
      have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
        (hret.saved .r13 (by simp [SysV.calleeSaved])).trans hr13_0
      have hc : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
        rw [hsp, hr13']; simp [Condition.holds]
      obtain ⟨f1, e1⟩ := safe_cmpR h64 (segs := cSegs input) (b := 8) (j := 10)
        (cells_lt ce (b := 8)) (by rw [c_hb8, Plain.PB.block_callInit]; rfl)
        (by rw [c_hb8, Plain.PB.block_callInit]) s'.core s'.flags hc
      have e1' : SafeByteRun ce.bytes (cSegs input) 3 s'
          ⟨s'.core.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 9 0, f1⟩ := by
        have hrip : s'.rip = (cellsAt ce).addr 8 10 := hret.rip
        rw [show s' = ⟨s'.core, (cellsAt ce).addr 8 10, s'.flags⟩ from by rw [← hrip]]; exact e1
      have e2 := safe_movI h64 (segs := cSegs input) (b := 9) (j := 0) (cells_lt ce (b := 9))
        (r := .rsp) (v := input.layout.shellTop) (by rw [c_hb9]; rfl) s'.core f1
      let c2 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
      have haxNe : (c2.readReg .rax != 0) = true := by
        change (s'.core.readReg .rax != 0) = true
        rw [hret.rax]
        have : UInt64.ofNat status ≠ 0 := ne_of_toNat (by rw [toNat_small hstLt]; exact hst)
        simpa using this
      obtain ⟨f3, e3⟩ := safe_ifNz h64 (segs := cSegs input) (b := 9) (j := 1)
        (cells_lt ce (b := 9)) (by rw [c_hb9]; rfl) (by rw [c_hb9]) c2 f1 haxNe
      exact safeRun_through_bytes hag (e1' ⟫ e2 ⟫ e3) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (exe_safe_fail hE h64 (c_data_ge64 ce) (c_data_fit ce) hag heq1 hr1)
    · have hsp : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop :=
        hret.rsp.trans (cells_sp_add8 ce s₀)
      have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop := by
        have := hret.saved .r13 (by simp [SysV.calleeSaved])
        simpa [cellsRootSite, Driver.withSite, Registers.set, Core.readReg] using this.trans hr13_0
      have hc : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
        rw [hsp, hr13']; simp [Condition.holds]
      obtain ⟨f1, e1⟩ := safe_cmpR h64 (segs := cSegs input) (b := 10) (j := 10)
        (cells_lt ce (b := 10)) (by rw [c_hb10, Plain.PB.block_callRoot]; rfl)
        (by rw [c_hb10, Plain.PB.block_callRoot]) s'.core s'.flags hc
      have e1' : SafeByteRun ce.bytes (cSegs input) 3 s'
          ⟨s'.core.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 11 0, f1⟩ := by
        have hrip : s'.rip = (cellsAt ce).addr 10 10 := hret.rip
        rw [show s' = ⟨s'.core, (cellsAt ce).addr 10 10, s'.flags⟩ from by rw [← hrip]]; exact e1
      have e2 := safe_movI h64 (segs := cSegs input) (b := 11) (j := 0) (cells_lt ce (b := 11))
        (r := .rsp) (v := input.layout.shellTop)
        (by rw [c_hb11, Plain.PB.block_rootBack]; rfl) s'.core f1
      let c2 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
      have haxNe : (c2.readReg .rax != 0) = true := by
        change (s'.core.readReg .rax != 0) = true
        rw [hret.rax]
        have : UInt64.ofNat status ≠ 0 := ne_of_toNat (by rw [toNat_small hstLt]; exact hst)
        simpa using this
      obtain ⟨f3, e3⟩ := safe_ifNz h64 (segs := cSegs input) (b := 11) (j := 1)
        (cells_lt ce (b := 11)) (by rw [c_hb11, Plain.PB.block_rootBack]; rfl)
        (by rw [c_hb11, Plain.PB.block_rootBack]) c2 f1 haxNe
      exact safeRun_through_bytes hag (e1' ⟫ e2 ⟫ e3) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (exe_safe_fail hE h64 (c_data_ge64 ce) (c_data_fit ce) hag heq1 hr1)
  exact hres.elim id False.elim

/-! ## Section 2: Safe Simulation from `callInit` through Placement and `callRoot` -/

private theorem c_safe_callRoot_pre {ws : List Word} {c : Core} {fl : ByteEval.Flags}
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hslots : ∀ idx < 5, c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * idx)) =
      ws.getD idx 0) :
    ∃ k11 : Core,
      SafeByteRun (cellsAt ce).image (cSegs input) 9
        ⟨c, (cellsAt ce).addr 10 0, fl⟩
        ⟨k11.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 10 9, fl⟩ ∧
      k11.readReg .rdi = UInt64.ofNat input.layout.regionStart ∧
      k11.readReg .rsi = ws.getD 0 0 ∧
      k11.readReg .rdx = ws.getD 1 0 ∧
      k11.readReg .rcx = ws.getD 2 0 ∧
      k11.readReg .r8 = ws.getD 3 0 ∧
      k11.readReg .r9 = ws.getD 4 0 ∧
      k11.readReg .r10 = 0 ∧
      k11.readReg .r11 = 0 ∧
      k11.readReg .rsp = UInt64.ofNat input.layout.stackTop ∧
      (∀ reg, reg ≠ .rdi → reg ≠ .rsi → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r8 →
        reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp →
        k11.readReg reg = c.readReg reg) ∧
      k11.memory.bytes = c.memory.bytes ∧
      k11.xmms = c.xmms ∧
      k11.zmms = c.zmms := by
  have h64 := c_origin_ge64 ce
  have h10 := cells_lt ce (b := 10)
  have hevalSlot : ∀ (x : Core) (d : Nat), x.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      d < 2 ^ 31 → (SB.at_ .rbp d).eval x = UInt64.ofNat (input.layout.stackTop + d) :=
    fun x d hrb hd' => by rw [c_eval_at x .rbp hd', hrb, ← UInt64.ofNat_add]
  have e0 := safe_movR h64 (segs := cSegs input) (b := 10) (j := 0) h10 (d := .rdi) (s := .r14)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) c fl
  rw [hr14] at e0
  obtain ⟨k3, hk3⟩ : ∃ x : Core, x = c.setReg .rdi (UInt64.ofNat input.layout.regionStart) :=
    ⟨_, rfl⟩
  rw [← hk3] at e0
  have hk3_rbp : k3.readReg .rbp = UInt64.ofNat input.layout.stackTop := by rw [hk3]; exact hrbp
  have hk3_mem : k3.memory = c.memory := by rw [hk3]; rfl
  have e1 := safe_load64 h64 (segs := cSegs input) (b := 10) (j := 1) h10
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k3 fl
    (fun o ho => by rw [hevalSlot k3 0 hk3_rbp (by decide)]; exact c_slot_nh ce (by decide) ho)
  rw [hevalSlot k3 0 hk3_rbp (by decide), hk3_mem, hslots 0 (by decide)] at e1
  obtain ⟨k4, hk4⟩ : ∃ x : Core, x = k3.setReg .rsi (ws.getD 0 0) := ⟨_, rfl⟩
  rw [← hk4] at e1
  have hk4_rbp : k4.readReg .rbp = UInt64.ofNat input.layout.stackTop := by rw [hk4]; exact hk3_rbp
  have hk4_mem : k4.memory = c.memory := by rw [hk4]; exact hk3_mem
  have e2 := safe_load64 h64 (segs := cSegs input) (b := 10) (j := 2) h10
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k4 fl
    (fun o ho => by rw [hevalSlot k4 8 hk4_rbp (by decide)]; exact c_slot_nh ce (by decide) ho)
  rw [hevalSlot k4 8 hk4_rbp (by decide), hk4_mem, hslots 1 (by decide)] at e2
  obtain ⟨k5, hk5⟩ : ∃ x : Core, x = k4.setReg .rdx (ws.getD 1 0) := ⟨_, rfl⟩
  rw [← hk5] at e2
  have hk5_rbp : k5.readReg .rbp = UInt64.ofNat input.layout.stackTop := by rw [hk5]; exact hk4_rbp
  have hk5_mem : k5.memory = c.memory := by rw [hk5]; exact hk4_mem
  have e3 := safe_load64 h64 (segs := cSegs input) (b := 10) (j := 3) h10
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k5 fl
    (fun o ho => by rw [hevalSlot k5 16 hk5_rbp (by decide)]; exact c_slot_nh ce (by decide) ho)
  rw [hevalSlot k5 16 hk5_rbp (by decide), hk5_mem, hslots 2 (by decide)] at e3
  obtain ⟨k6, hk6⟩ : ∃ x : Core, x = k5.setReg .rcx (ws.getD 2 0) := ⟨_, rfl⟩
  rw [← hk6] at e3
  have hk6_rbp : k6.readReg .rbp = UInt64.ofNat input.layout.stackTop := by rw [hk6]; exact hk5_rbp
  have hk6_mem : k6.memory = c.memory := by rw [hk6]; exact hk5_mem
  have e4 := safe_load64 h64 (segs := cSegs input) (b := 10) (j := 4) h10
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k6 fl
    (fun o ho => by rw [hevalSlot k6 24 hk6_rbp (by decide)]; exact c_slot_nh ce (by decide) ho)
  rw [hevalSlot k6 24 hk6_rbp (by decide), hk6_mem, hslots 3 (by decide)] at e4
  obtain ⟨k7, hk7⟩ : ∃ x : Core, x = k6.setReg .r8 (ws.getD 3 0) := ⟨_, rfl⟩
  rw [← hk7] at e4
  have hk7_rbp : k7.readReg .rbp = UInt64.ofNat input.layout.stackTop := by rw [hk7]; exact hk6_rbp
  have hk7_mem : k7.memory = c.memory := by rw [hk7]; exact hk6_mem
  have e5 := safe_load64 h64 (segs := cSegs input) (b := 10) (j := 5) h10
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k7 fl
    (fun o ho => by rw [hevalSlot k7 32 hk7_rbp (by decide)]; exact c_slot_nh ce (by decide) ho)
  rw [hevalSlot k7 32 hk7_rbp (by decide), hk7_mem, hslots 4 (by decide)] at e5
  obtain ⟨k8, hk8⟩ : ∃ x : Core, x = k7.setReg .r9 (ws.getD 4 0) := ⟨_, rfl⟩
  rw [← hk8] at e5
  have e6 := safe_movI h64 (segs := cSegs input) (b := 10) (j := 6) h10 (r := .r10) (v := 0)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k8 fl
  obtain ⟨k9, hk9⟩ : ∃ x : Core, x = k8.setReg .r10 (UInt64.ofNat 0) := ⟨_, rfl⟩
  rw [← hk9] at e6
  have e7 := safe_movI h64 (segs := cSegs input) (b := 10) (j := 7) h10 (r := .r11) (v := 0)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k9 fl
  obtain ⟨k10, hk10⟩ : ∃ x : Core, x = k9.setReg .r11 (UInt64.ofNat 0) := ⟨_, rfl⟩
  rw [← hk10] at e7
  have hk10_r13 : k10.readReg .r13 = UInt64.ofNat input.layout.stackTop := by
    rw [hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3]; exact hr13
  have e8 := safe_movR h64 (segs := cSegs input) (b := 10) (j := 8) h10 (d := .rsp) (s := .r13)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) k10 fl
  rw [hk10_r13] at e8
  obtain ⟨k11, hk11⟩ : ∃ x : Core, x = k10.setReg .rsp (UInt64.ofNat input.layout.stackTop) :=
    ⟨_, rfl⟩
  rw [← hk11] at e8
  refine ⟨k11, e0 ⟫ e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3]; rfl
  · rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5, hk4]; rfl
  · rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5]; rfl
  · rw [hk11, hk10, hk9, hk8, hk7, hk6]; rfl
  · rw [hk11, hk10, hk9, hk8, hk7]; rfl
  · rw [hk11, hk10, hk9, hk8]; rfl
  · rw [hk11, hk10, hk9]; rfl
  · rw [hk11, hk10]; rfl
  · rw [hk11]; rfl
  · intro reg h1 h2 h3 h4 h5 h6 h7 h8 h9
    cases reg <;> first
      | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
      | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6
      | exact absurd rfl h7 | exact absurd rfl h8 | exact absurd rfl h9
      | (rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3]; rfl)
  · rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3]; rfl
  · rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3]; rfl
  · rw [hk11, hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3]; rfl

private theorem c_safe_callRoot_ok {img : ByteArray} (hag : ExecAgree ce.bytes img)
    (s₀ : ByteEval.State) {c : Core} {fl : ByteEval.Flags} {bytes : Word → UInt8}
    {s' s2_img t_img : ByteEval.State} {n2 k2 : Nat} {σ : List Sys} {s₂ : ByteEval.State}
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr' : SafeByteRun ce.bytes (cSegs input) n2 s₂ s')
    (hret : Returned ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)) bytes 0 s')
    (heq2 : HeaderEquiv s₂ s2_img) (hr2 : Cert.RunN img k2 s2_img σ t_img) :
    SafeRunResult ce.bytes img (cSegs input) s₂ s2_img t_img σ := by
  have h64 := c_origin_ge64 ce
  have h10 := cells_lt ce (b := 10)
  have h11 := cells_lt ce (b := 11)
  have hrbp' : s'.core.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
    (hret.saved .rbp (by simp [SysV.calleeSaved])).trans hrbp
  have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hret.saved .r13 (by simp [SysV.calleeSaved])).trans hr13
  have hsp' : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop :=
    hret.rsp.trans (cells_sp_add8 ce s₀)
  have hc10 : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
    rw [hsp', hr13']; simp [Condition.holds]
  obtain ⟨f10, e10⟩ := safe_cmpR h64 (segs := cSegs input) (b := 10) (j := 10) h10
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) (by rw [c_hb10, Plain.PB.block_callRoot])
    s'.core s'.flags hc10
  have e10' : SafeByteRun (cellsAt ce).image (cSegs input) 3 s'
      ⟨s'.core.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 11 0, f10⟩ := by
    have hrip : s'.rip = (cellsAt ce).addr 10 10 := hret.rip
    rw [show s' = ⟨s'.core, (cellsAt ce).addr 10 10, s'.flags⟩ from by rw [← hrip]]; exact e10
  have e11 := safe_movI h64 (segs := cSegs input) (b := 11) (j := 0) h11
    (r := .rsp) (v := input.layout.shellTop)
    (by rw [c_hb11, Plain.PB.block_rootBack]; rfl) s'.core f10
  let c11 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax0 : (c11.readReg .rax != 0) = false := by
    change (s'.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
  obtain ⟨f12, e12⟩ := safe_ifNz h64 (segs := cSegs input) (b := 11) (j := 1) h11
    (by rw [c_hb11, Plain.PB.block_rootBack]; rfl) (by rw [c_hb11, Plain.PB.block_rootBack])
    c11 f10 hax0
  have hrbp11 : (c11.withPerms noHeaderR (inSegsW (cSegs input))).readReg .rbp =
      UInt64.ofNat input.layout.stackTop := hrbp'
  have hrsp11 : (c11.withPerms noHeaderR (inSegsW (cSegs input))).readReg .rsp =
      UInt64.ofNat input.layout.shellTop := rfl
  exact (safeRun_through_bytes (P := False) hag (hr'.comp (e10' ⟫ e11 ⟫ e12)) heq2 hr2
    fun s1 heq1 _ _ hr1 => .inl (c_safe_result_path ce hag hrbp11 hrsp11 heq1 hr1)).elim
      id False.elim

private theorem withSite_base (D : Driver) (s : Driver.Site) : (D.withSite s).base = D.base := rfl
private theorem withSite_sp (D : Driver) (s : Driver.Site) : (D.withSite s).sp = D.sp := rfl
private theorem withSite_ret (D : Driver) (s : Driver.Site) : (D.withSite s).ret = s.ret := rfl
private theorem withSite_flags (D : Driver) (s : Driver.Site) : (D.withSite s).flags = s.flags :=
  rfl
private theorem withSite_otherXmm (D : Driver) (s : Driver.Site) :
    (D.withSite s).otherXmm = s.otherXmm := rfl
private theorem withSite_otherZmm (D : Driver) (s : Driver.Site) :
    (D.withSite s).otherZmm = s.otherZmm := rfl

private theorem c_callRoot_ret (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) :
    ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).ret =
      (cellsAt ce).addr 10 9 + 5 := by
  rw [withSite_ret]
  exact (next_addr (p := (cellsAt ce).prog) (origin := ce.plan.placement.shellOffset) (b := 10)
    (j := 9) (i := .callExport input.root) (by rw [c_hb10, Plain.PB.block_callRoot]; rfl)).symm

private theorem c_callRoot_regs (s₀ : ByteEval.State) {ws : List Word} {c k11 : Core}
    (fl : ByteEval.Flags)
    (hk_rdi : k11.readReg .rdi = UInt64.ofNat input.layout.regionStart)
    (hk_rsi : k11.readReg .rsi = ws.getD 0 0)
    (hk_rdx : k11.readReg .rdx = ws.getD 1 0)
    (hk_rcx : k11.readReg .rcx = ws.getD 2 0)
    (hk_r8 : k11.readReg .r8 = ws.getD 3 0)
    (hk_r9 : k11.readReg .r9 = ws.getD 4 0)
    (hk_r10 : k11.readReg .r10 = 0)
    (hk_r11 : k11.readReg .r11 = 0)
    (hk_oth : ∀ reg, reg ≠ .rdi → reg ≠ .rsi → reg ≠ .rdx → reg ≠ .rcx → reg ≠ .r8 →
      reg ≠ .r9 → reg ≠ .r10 → reg ≠ .r11 → reg ≠ .rsp → k11.readReg reg = c.readReg reg) :
    ∀ reg, reg ≠ .rsp →
      (k11.withPerms noHeaderR (inSegsW (cSegs input))).readReg reg =
        (((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).core ws
          c.memory.bytes).readReg reg := by
  intro reg hreg
  cases reg with
  | rsp => exact absurd rfl hreg
  | rdi => exact hk_rdi
  | rsi => exact hk_rsi
  | rdx => exact hk_rdx
  | rcx => exact hk_rcx
  | r8 => exact hk_r8
  | r9 => exact hk_r9
  | r10 => exact hk_r10
  | r11 => exact hk_r11
  | _ => apply hk_oth <;> decide

private theorem c_callRoot_addr_ge64 : 64 ≤ ((cellsAt ce).addr 10 9 - fetchBase).toNat :=
  c_call_addr_ge64 ce (b := 10) (by decide)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl)

private theorem c_callRoot_callsTo (s : ByteEval.State) (hs : s.rip = (cellsAt ce).addr 10 9) :
    ∃ off, ELF.symbol? input.object input.root = some off ∧
      CallsTo ce.bytes s
        (UInt64.ofNat (fileBase + ce.plan.placement.textOffset) + UInt64.ofNat off) := by
  obtain ⟨off, hoff, hcalls⟩ := cells_callsTo ce (b := 10) (j := 9) (by decide)
    (by rw [c_hb10, Plain.PB.block_callRoot]; rfl) (s := s) hs
  exact ⟨off, hoff, hcalls⟩

private theorem c_callRoot_base (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) :
    ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).base =
      UInt64.ofNat (fileBase + ce.plan.placement.textOffset) :=
  (withSite_base (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).trans rfl

private theorem c_callRoot_flags (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) :
    fl = ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).flags :=
  (withSite_flags (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).symm

private theorem c_callRoot_xmms (s₀ : ByteEval.State) {c k11 : Core} (fl : ByteEval.Flags)
    (hk : k11.xmms = c.xmms) :
    (k11.withPerms noHeaderR (inSegsW (cSegs input))).xmms =
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).otherXmm :=
  hk.trans (withSite_otherXmm (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).symm

private theorem c_callRoot_zmms (s₀ : ByteEval.State) {c k11 : Core} (fl : ByteEval.Flags)
    (hk : k11.zmms = c.zmms) :
    (k11.withPerms noHeaderR (inSegsW (cSegs input))).zmms =
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).otherZmm :=
  hk.trans (withSite_otherZmm (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).symm

private theorem c_callRoot_rsp (s₀ : ByteEval.State) {c k11 : Core} (fl : ByteEval.Flags)
    (hk : k11.readReg .rsp = UInt64.ofNat input.layout.stackTop) :
    (k11.withPerms noHeaderR (inSegsW (cSegs input))).readReg .rsp =
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).sp + 8 := by
  rw [withSite_sp]; exact hk.trans (cells_sp_add8 ce s₀).symm

private theorem c_callRoot_mapR (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) {a : Word}
    (ha : ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).mapped a = true) :
    noHeaderR a = true :=
  (c_driver_mapped_safe ce s₀ (by rw [Driver.withSite_mapped] at ha; exact ha)).1

private theorem c_callRoot_mapW (s₀ : ByteEval.State) (c : Core) (fl : ByteEval.Flags) {a : Word}
    (ha : ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).mapped a = true) :
    inSegsW (cSegs input) a = true :=
  (c_driver_mapped_safe ce s₀ (by rw [Driver.withSite_mapped] at ha; exact ha)).2

private theorem c_safe_callRoot_stuck {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {ns : List Nat} (s₀ : ByteEval.State) {kInit k : Nat} {v0 : Word × Memory}
    (hinitOk : ObjectEval.call input.object initSymbol (cellsInitDriver ce s₀).base
      ((cellsInitDriver ce s₀).core [(cellsInitDriver ce s₀).size, (cellsInitDriver ce s₀).budget]
        (cellsInitDriver ce s₀).initBytes) (cellsInitDriver ce s₀).flags kInit = .ok v0)
    {ws : List Word} {m : Memory} {c : Core} {fl : ByteEval.Flags}
    (hplace : X86.placeArgs (cellsInitDriver ce s₀) v0.2.bytes ns = some (ws, m))
    (hslotb : ∀ a, ¬ SlotByte input.layout a → c.memory.bytes a = m.bytes a)
    (hcall : ObjectEval.call input.object input.root
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).base
      (((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).core ws c.memory.bytes)
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).flags (kInit + k) = .stuck) :
    objPlainCallBig (linkedOf input.object roots) ce.plan.placement.textSize input.result
      ns .stuck := by
  let D0 := cellsInitDriver ce s₀
  let site := cellsRootSite ce c fl
  let D2 := D0.withSite site
  let K := kInit + k
  have hD1 : D0.Ok ce.plan.placement.textSize := cellsInitDriver_ok ce s₀
  have hD2 : D2.Ok ce.plan.placement.textSize := cellsRootDriver_ok ce s₀ c fl
  have hKinit : (linkedOf input.object roots D0 site).linked.initCall K = .ok v0 :=
    (ObjectEval.call_mono _ _ _ _ _ (Nat.le_add_right kInit k)
      (fun h => nomatch h.symm.trans hinitOk)).trans hinitOk
  have hcong := rootCall_map_congr
    (linkedOf input.object roots D0 site).linked r input.object r.symbol
    (D := D2) (Driver.withSite_mapped _ _) ws (b₁ := m.bytes) (b₂ := c.memory.bytes)
    (fun a ha => by
      by_cases hs : SlotByte input.layout a
      · rw [slotByte_unmapped ce s₀ _ hs] at ha; cases ha
      · exact (hslotb a hs).symm) K
  rw [hrm.1, hcall] at hcong
  have hcb : (linkedOf input.object roots D0 site).callBig r ns K = .stuck := by
    unfold LinkedAt.callBig
    rw [hKinit]
    dsimp only [Result.bind, linkedOf, D0]
    rw [hplace]
    show ((ObjectEval.call input.object r.symbol D2.base (D2.core ws m.bytes) D2.flags K).map
      fun v' => (linkedOf input.object roots D0 site).linked.observeBig r v'.1 v'.2) = .stuck
    rw [hrm.1]
    exact hcong
  exact ⟨D0, site, r, K, hroot0, hD1, hD2, hcb⟩

private theorem c_safe_from_callRoot {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {ns : List Nat} (s₀ : ByteEval.State) {kInit : Nat} {v0 : Word × Memory}
    (hinitOk : ObjectEval.call input.object initSymbol (cellsInitDriver ce s₀).base
      ((cellsInitDriver ce s₀).core [(cellsInitDriver ce s₀).size, (cellsInitDriver ce s₀).budget]
        (cellsInitDriver ce s₀).initBytes) (cellsInitDriver ce s₀).flags kInit = .ok v0)
    {ws : List Word} {m : Memory}
    (hplace : X86.placeArgs (cellsInitDriver ce s₀) v0.2.bytes ns = some (ws, m))
    {k : Nat} {c : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hslots : ∀ idx < 5, c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * idx)) =
      ws.getD idx 0)
    (hslotb : ∀ a, ¬ SlotByte input.layout a → c.memory.bytes a = m.bytes a)
    (heq : HeaderEquiv ⟨c, (cellsAt ce).addr 10 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (cSegs input) ⟨c, (cellsAt ce).addr 10 0, fl⟩ s_img t_img σ ∨
    objPlainCallBig (linkedOf input.object roots) ce.plan.placement.textSize input.result
      ns .stuck := by
  obtain ⟨k11, hpre, hk_rdi, hk_rsi, hk_rdx, hk_rcx, hk_r8, hk_r9, hk_r10, hk_r11, hk_rsp,
    hk_oth, hk_mem, hk_xmms, hk_zmms⟩ := c_safe_callRoot_pre ce hrbp hr13 hr14 hslots
  refine safeRun_through_bytes hag hpre heq hr fun s2_img heq2 _ hle2 hr2 => ?_
  obtain ⟨text, htext, htw, hfit⟩ := cells_file_text ce
  obtain ⟨off, hoff, hcalls⟩ := c_callRoot_callsTo ce
    ⟨k11.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 10 9, fl⟩ rfl
  have hcalls2 : CallsTo ce.bytes
      ⟨k11.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 10 9, fl⟩
      (((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).base + UInt64.ofNat off) := by
    rw [c_callRoot_base ce s₀ c fl]; exact hcalls
  have hlift := call_lifts_safe (core := ce.bytes) (text := text) (segs := cSegs input)
    (textOffset := ce.plan.placement.textOffset) (name := input.root)
    (D := (cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl))
    (args := ws) (bytes := c.memory.bytes)
    (s := ⟨k11.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 10 9, fl⟩)
    (checked_offsets_ge64 ce.checked).1 htext htw hfit hoff (cellsRootDriver_ok ce s₀ c fl)
    (fun _ ha => c_callRoot_mapR ce s₀ c fl ha) (fun _ ha => c_callRoot_mapW ce s₀ c fl ha)
    (c_callRoot_base ce s₀ c fl) (c_callRoot_addr_ge64 ce) hcalls2 (c_callRoot_ret ce s₀ c fl)
    (c_callRoot_regs ce s₀ fl hk_rdi hk_rsi hk_rdx hk_rcx hk_r8 hk_r9 hk_r10 hk_r11 hk_oth)
    (c_callRoot_rsp ce s₀ fl hk_rsp) hk_mem (c_callRoot_flags ce s₀ c fl)
    (c_callRoot_xmms ce s₀ fl hk_xmms) (c_callRoot_zmms ce s₀ fl hk_zmms) (kInit + k)
  cases hcall : ObjectEval.call input.object input.root
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).base
      (((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).core ws c.memory.bytes)
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).flags (kInit + k) with
  | timeout =>
    rw [hcall] at hlift
    obtain ⟨s', hr'⟩ := hlift
    exact safeRun_through_bytes hag hr' heq2 hr2 fun _ _ _ hle _ => by omega
  | stuck =>
    exact .inr (c_safe_callRoot_stuck ce hroot0 hrm s₀ hinitOk hplace hslotb hcall)
  | trap =>
    rw [hcall] at hlift
    obtain ⟨_, s', _, hr', hret⟩ := hlift
    exact safeRun_through_bytes hag hr' heq2 hr2 fun s1 heq1 _ _ hr1 =>
      .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := c) (flRoot := fl)
        (status := 4) (by decide) (by decide) (.inr ⟨hr13, hret⟩) heq1 hr1)
  | resource f =>
    rw [hcall] at hlift
    obtain ⟨_, s', _, hr', hret⟩ := hlift
    cases f with
    | heap =>
      exact safeRun_through_bytes hag hr' heq2 hr2 fun s1 heq1 _ _ hr1 =>
        .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := c) (flRoot := fl)
          (status := 1) (by decide) (by decide) (.inr ⟨hr13, hret⟩) heq1 hr1)
    | stack =>
      exact safeRun_through_bytes hag hr' heq2 hr2 fun s1 heq1 _ _ hr1 =>
        .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := c) (flRoot := fl)
          (status := 2) (by decide) (by decide) (.inr ⟨hr13, hret⟩) heq1 hr1)
    | natOverflow =>
      exact safeRun_through_bytes hag hr' heq2 hr2 fun s1 heq1 _ _ hr1 =>
        .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := c) (flRoot := fl)
          (status := 3) (by decide) (by decide) (.inr ⟨hr13, hret⟩) heq1 hr1)
  | ok _ =>
    rw [hcall] at hlift
    obtain ⟨_, s', _, hr', hret, _, _, _, _⟩ := hlift
    exact .inl (c_safe_callRoot_ok ce hag s₀ hrbp hr13 hr' hret heq2 hr2)

private theorem c_safe_callInit_pre {core : Core} {fl : ByteEval.Flags}
    (hr13 : core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : core.readReg .r14 = UInt64.ofNat input.layout.regionStart) :
    let mem1 := core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
      (UInt64.ofNat input.layout.budget)
    ∃ c8 : Core,
      SafeByteRun (cellsAt ce).image (cSegs input) 9
        ⟨core, (cellsAt ce).addr 8 0, fl⟩
        ⟨c8.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 8 9, fl⟩ ∧
      c8.readReg .rdi = UInt64.ofNat input.layout.regionStart ∧
      c8.readReg .rsi = UInt64.ofNat input.layout.region ∧
      c8.readReg .rdx = UInt64.ofNat input.layout.budget ∧
      c8.readReg .rcx = 0 ∧
      c8.readReg .r8 = 0 ∧
      c8.readReg .r9 = 0 ∧
      c8.readReg .rsp = UInt64.ofNat input.layout.stackTop ∧
      (∀ reg, reg ≠ .rax → reg ≠ .rdi → reg ≠ .rsi → reg ≠ .rdx → reg ≠ .rcx →
        reg ≠ .r8 → reg ≠ .r9 → reg ≠ .rsp →
        c8.readReg reg = core.readReg reg) ∧
      c8.memory.bytes = mem1.bytes := by
  have h64 := c_origin_ge64 ce
  have h8 := cells_lt ce (b := 8)
  have e0 := safe_movI h64 (segs := cSegs input) (b := 8) (j := 0) h8
    (r := .rax) (v := input.layout.budget) (by rw [c_hb8, Plain.PB.block_callInit]; rfl) core fl
  obtain ⟨c0, hc0⟩ : ∃ x : Core, x = core.setReg .rax (UInt64.ofNat input.layout.budget) :=
    ⟨_, rfl⟩
  rw [← hc0] at e0
  have heval16 : (SB.at_ .r14 16).eval c0 =
      UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 := by
    rw [c_eval_at c0 .r14 (by decide), hc0]; exact congrArg (· + UInt64.ofNat 16) hr14
  have e1 := safe_store64 h64 (segs := cSegs input) (b := 8) (j := 1) h8
    (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c0 fl
    (fun o ho => by rw [heval16]; exact c_budget_inRegion ce ho)
  let mem1 := core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
    (UInt64.ofNat input.layout.budget)
  obtain ⟨c1, hc1⟩ : ∃ x : Core, x = { c0 with memory := mem1 } := ⟨_, rfl⟩
  have e1' : SafeByteRun (cellsAt ce).image (cSegs input) 1 ⟨c0, (cellsAt ce).addr 8 1, fl⟩
      ⟨c1.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 8 2, fl⟩ := by
    have hc0m : c0.memory = core.memory := by rw [hc0]; rfl
    have hc0a : c0.readReg .rax = UInt64.ofNat input.layout.budget := by rw [hc0]; rfl
    have h16 : (UInt64.ofNat 16 : Word) = 16 := rfl
    rw [heval16, h16, hc0m, hc0a] at e1
    change SafeByteRun (cellsAt ce).image (cSegs input) 1 ⟨c0, (cellsAt ce).addr 8 1, fl⟩
      ⟨({ c0 with memory := mem1 } : Core).withPerms noHeaderR (inSegsW (cSegs input)),
        (cellsAt ce).addr 8 2, fl⟩ at e1
    rwa [← hc1] at e1
  have e2 := safe_movR h64 (segs := cSegs input) (b := 8) (j := 2) h8 (d := .rdi) (s := .r14)
    (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c1 fl
  have hc1r14 : c1.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
    rw [hc1, hc0]; exact hr14
  rw [hc1r14] at e2
  obtain ⟨c2, hc2⟩ : ∃ x : Core, x = c1.setReg .rdi (UInt64.ofNat input.layout.regionStart) :=
    ⟨_, rfl⟩
  rw [← hc2] at e2
  have e3 := safe_movI h64 (segs := cSegs input) (b := 8) (j := 3) h8
    (r := .rsi) (v := input.layout.region) (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c2 fl
  obtain ⟨c3, hc3⟩ : ∃ x : Core, x = c2.setReg .rsi (UInt64.ofNat input.layout.region) := ⟨_, rfl⟩
  rw [← hc3] at e3
  have e4 := safe_movI h64 (segs := cSegs input) (b := 8) (j := 4) h8
    (r := .rdx) (v := input.layout.budget) (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c3 fl
  obtain ⟨c4, hc4⟩ : ∃ x : Core, x = c3.setReg .rdx (UInt64.ofNat input.layout.budget) := ⟨_, rfl⟩
  rw [← hc4] at e4
  have e5 := safe_movI h64 (segs := cSegs input) (b := 8) (j := 5) h8
    (r := .rcx) (v := 0) (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c4 fl
  obtain ⟨c5, hc5⟩ : ∃ x : Core, x = c4.setReg .rcx (UInt64.ofNat 0) := ⟨_, rfl⟩
  rw [← hc5] at e5
  have e6 := safe_movI h64 (segs := cSegs input) (b := 8) (j := 6) h8
    (r := .r8) (v := 0) (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c5 fl
  obtain ⟨c6, hc6⟩ : ∃ x : Core, x = c5.setReg .r8 (UInt64.ofNat 0) := ⟨_, rfl⟩
  rw [← hc6] at e6
  have e7 := safe_movI h64 (segs := cSegs input) (b := 8) (j := 7) h8
    (r := .r9) (v := 0) (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c6 fl
  obtain ⟨c7, hc7⟩ : ∃ x : Core, x = c6.setReg .r9 (UInt64.ofNat 0) := ⟨_, rfl⟩
  rw [← hc7] at e7
  have hc7r13 : c7.readReg .r13 = UInt64.ofNat input.layout.stackTop := by
    rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]; exact hr13
  have e8 := safe_movR h64 (segs := cSegs input) (b := 8) (j := 8) h8 (d := .rsp) (s := .r13)
    (by rw [c_hb8, Plain.PB.block_callInit]; rfl) c7 fl
  rw [hc7r13] at e8
  obtain ⟨c8, hc8⟩ : ∃ x : Core, x = c7.setReg .rsp (UInt64.ofNat input.layout.stackTop) :=
    ⟨_, rfl⟩
  rw [← hc8] at e8
  refine ⟨c8, e0 ⟫ e1' ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5 ⟫ e6 ⟫ e7 ⟫ e8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2]; rfl
  · rw [hc8, hc7, hc6, hc5, hc4, hc3]; rfl
  · rw [hc8, hc7, hc6, hc5, hc4]; rfl
  · rw [hc8, hc7, hc6, hc5]; rfl
  · rw [hc8, hc7, hc6]; rfl
  · rw [hc8, hc7]; rfl
  · rw [hc8]; rfl
  · intro reg h1 h2 h3 h4 h5 h6 h7 h8
    cases reg <;> first
      | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
      | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6
      | exact absurd rfl h7 | exact absurd rfl h8
      | (rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]; rfl)
  · rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; rfl

private theorem c_safe_from_callInit {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {sp0 : Word} {args : List (List Nat)} {ns : List Nat}
    (hp : parseArgsListBig args = .ok ns) (hlen : args.length = input.arity)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core)
    (habNH : ArgBlock core.memory sp0 args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv ⟨core, (cellsAt ce).addr 8 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (cSegs input) ⟨core, (cellsAt ce).addr 8 0, fl⟩ s_img t_img σ ∨
    objPlainCallBig (linkedOf input.object roots) ce.plan.placement.textSize input.result
      ns .stuck := by
  have h64 := c_origin_ge64 ce
  have hE := cellsExeAt ce
  have hL := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have h8 := cells_lt ce (b := 8)
  have h9 := cells_lt ce (b := 9)
  let mem1 := core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
    (UInt64.ofNat input.layout.budget)
  obtain ⟨c8, hpre, hc_rdi, hc_rsi, hc_rdx, hc_rcx, hc_r8, hc_r9, hc_rsp, hc_oth, hc_mem⟩ :=
    c_safe_callInit_pre ce (fl := fl) hA.r13 hA.r14
  let s₀ : ByteEval.State :=
    ⟨c8.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 8 9, fl⟩
  refine safeRun_through_bytes hag hpre heq hr fun s0_img heq0 _ _ hr0 => ?_
  let D0 := cellsInitDriver ce s₀
  have hD1 : D0.Ok ce.plan.placement.textSize := cellsInitDriver_ok ce s₀
  obtain ⟨text, htext, htw, hfit⟩ := cells_file_text ce
  have hs0mem : s₀.core.memory.bytes = mem1.bytes := hc_mem
  have hinitBytesEq : D0.initBytes = s₀.core.memory.bytes := by
    unfold Driver.initBytes
    rw [c_initDriver_ctx_sub48 ce s₀]
    funext a
    have hbud : D0.budget = UInt64.ofNat input.layout.budget := rfl
    have hinit : D0.init = mem1.bytes := hs0mem
    rw [hs0mem, hbud, hinit]
    exact congrFun (write_twice_bytes core.memory (fun _ => true) (fun _ => true)
      (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)) a
  obtain ⟨offInit, hoffInit, hcallsInit⟩ := cells_callsTo ce (b := 8) (j := 9) (by decide)
    (by rw [c_hb8, Plain.PB.block_callInit]; rfl) (s := s₀) rfl
  have hret0 : D0.ret = s₀.rip + 5 :=
    (next_addr (p := (cellsAt ce).prog) (origin := ce.plan.placement.shellOffset) (b := 8)
      (j := 9) (i := .callExport initSymbol)
      (by rw [c_hb8, Plain.PB.block_callInit]; rfl)).symm
  have hregs0 : ∀ reg, reg ≠ .rsp →
      s₀.core.readReg reg = (D0.core [D0.size, D0.budget] D0.initBytes).readReg reg := by
    intro reg hreg
    cases reg with
    | rsp => exact absurd rfl hreg
    | rdi => exact hc_rdi
    | rsi => exact hc_rsi
    | rdx => exact hc_rdx
    | rcx => exact hc_rcx
    | r8 => exact hc_r8
    | r9 => exact hc_r9
    | _ => rfl
  have hrsp0 : s₀.core.readReg .rsp = D0.sp + 8 :=
    hc_rsp.trans (cells_sp_add8 ce s₀).symm
  have h64Init : 64 ≤ (s₀.rip - fetchBase).toNat :=
    c_call_addr_ge64 ce (b := 8) (by decide)
      (by rw [c_hb8, Plain.PB.block_callInit]; rfl) (by rw [c_hb8, Plain.PB.block_callInit]; rfl)
  have hs0saved : ∀ reg ∈ SysV.calleeSaved, s₀.core.readReg reg = core.readReg reg := by
    intro reg hreg; simp [SysV.calleeSaved] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hc_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have hs0r13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hs0saved .r13 (by simp [SysV.calleeSaved])).trans hA.r13
  let kInit := k - 9
  have hlift := call_lifts_safe (core := ce.bytes) (text := text) (segs := cSegs input)
    (textOffset := ce.plan.placement.textOffset) (checked_offsets_ge64 ce.checked).1
    htext htw hfit hoffInit hD1
    (fun a ha => (c_driver_mapped_safe ce s₀ ha).1)
    (fun a ha => (c_driver_mapped_safe ce s₀ ha).2)
    rfl h64Init hcallsInit hret0 hregs0 hrsp0 hinitBytesEq.symm rfl rfl rfl kInit
  cases hcall : ObjectEval.call input.object initSymbol D0.base
      (D0.core [D0.size, D0.budget] D0.initBytes) D0.flags kInit with
  | timeout =>
    rw [hcall] at hlift
    obtain ⟨s', hr'⟩ := hlift
    exact safeRun_through_bytes hag hr' heq0 hr0 fun _ _ _ hle _ => by omega
  | stuck =>
    have hD2 := cellsRootDriver_ok ce s₀ core fl
    have hcb : (linkedOf input.object roots D0 (cellsRootSite ce core fl)).callBig r ns kInit =
        .stuck := by
      unfold LinkedAt.callBig
      change (ObjectEval.call input.object initSymbol D0.base
        (D0.core [D0.size, D0.budget] D0.initBytes) D0.flags kInit).bind _ = .stuck
      rw [hcall]; rfl
    exact .inr ⟨D0, cellsRootSite ce core fl, r, kInit, hroot0, hD1, hD2, hcb⟩
  | trap =>
    rw [hcall] at hlift
    obtain ⟨m', s', -, hr', hret⟩ := hlift
    exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
      .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := core) (flRoot := fl)
        (status := 4) (by decide) (by decide) (.inl ⟨hs0r13, hret⟩) heq1 hr1)
  | resource f =>
    rw [hcall] at hlift
    obtain ⟨m', s', -, hr', hret⟩ := hlift
    cases f with
    | heap =>
      exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
        .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := core) (flRoot := fl)
          (status := 1) (by decide) (by decide) (.inl ⟨hs0r13, hret⟩) heq1 hr1)
    | stack =>
      exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
        .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := core) (flRoot := fl)
          (status := 2) (by decide) (by decide) (.inl ⟨hs0r13, hret⟩) heq1 hr1)
    | natOverflow =>
      exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
        .inl (c_safe_returned_fail ce hag (s₀ := s₀) (cRoot := core) (flRoot := fl)
          (status := 3) (by decide) (by decide) (.inl ⟨hs0r13, hret⟩) heq1 hr1)
  | ok v0 =>
    rw [hcall] at hlift
    obtain ⟨m', s₁, -, hr', hret, -, hbytes1, -⟩ := hlift
    have hsaved1 : ∀ reg ∈ SysV.calleeSaved, s₁.core.readReg reg = core.readReg reg :=
      fun reg h => (hret.saved reg h).trans (hs0saved reg h)
    have hrsp1 : s₁.core.readReg .rsp = UInt64.ofNat input.layout.stackTop :=
      hret.rsp.trans (cells_sp_add8 ce s₀)
    have hr13_1 : s₁.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
      (hsaved1 .r13 (by simp [SysV.calleeSaved])).trans hA.r13
    have hc8 : Condition.holds .ne .w64 (s₁.core.readReg .rsp) (s₁.core.readReg .r13) = false := by
      rw [hrsp1, hr13_1]; simp [Condition.holds]
    obtain ⟨f1, eb1⟩ := safe_cmpR h64 (segs := cSegs input) (b := 8) (j := 10) h8
      (by rw [c_hb8, Plain.PB.block_callInit]; rfl) (by rw [c_hb8, Plain.PB.block_callInit])
      s₁.core s₁.flags hc8
    have eb1' : SafeByteRun (cellsAt ce).image (cSegs input) 3 s₁
        ⟨s₁.core.withPerms noHeaderR (inSegsW (cSegs input)), (cellsAt ce).addr 9 0, f1⟩ := by
      have hrip : s₁.rip = (cellsAt ce).addr 8 10 := hret.rip
      rw [show s₁ = ⟨s₁.core, (cellsAt ce).addr 8 10, s₁.flags⟩ from by rw [← hrip]]; exact eb1
    have eb2 := safe_movI h64 (segs := cSegs input) (b := 9) (j := 0) h9
      (r := .rsp) (v := input.layout.shellTop) (by rw [c_hb9]; rfl) s₁.core f1
    let c50 := s₁.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
    have hax0 : (c50.readReg .rax != 0) = false := by
      change (s₁.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
    obtain ⟨f50, eb3⟩ := safe_ifNz h64 (segs := cSegs input) (b := 9) (j := 1) h9
      (by rw [c_hb9]; rfl) (by rw [c_hb9]) c50 f1 hax0
    have hkeep : ∀ a, (OutsideSegments (cSegs input) a ∨
        (input.layout.stackTop ≤ a.toNat ∧ a.toNat < input.layout.shellTop)) →
        c50.memory.bytes a = core.memory.bytes a := by
      intro a ha
      change s₁.core.memory.bytes a = core.memory.bytes a
      rw [hret.frame a (cellsInitDriver_unmapped ce s₀ ha), hinitBytesEq, hs0mem]
      apply write_bytes_apart
      intro j hj heqA
      have h1 := congrArg UInt64.toNat heqA
      rw [show (16 : Word) = UInt64.ofNat 16 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add, toNat_small (by simp [Width.bytes] at hj; omega)] at h1
      simp [Width.bytes] at hj
      rcases ha with ha | ha
      · have h2 := ha (input.layout.regionStart, input.layout.regionArea)
          (by simp [cSegs, Layout.segments])
        simp only at h2; omega
      · omega
    have hreg50 : ∀ reg, reg ≠ .rsp → c50.readReg reg = s₁.core.readReg reg := by
      intro reg hr'; cases reg <;> first | exact absurd rfl hr' | rfl
    have hsv50 : ∀ reg ∈ SysV.calleeSaved, c50.readReg reg = core.readReg reg := fun reg h =>
      (hreg50 reg (by intro e; subst e; simp [SysV.calleeSaved] at h)).trans (hsaved1 reg h)
    have hfile50 : FileIn (cellsAt ce) c50.memory := fun i hi =>
      (hkeep _ (.inl (cells_file_outside ce hi))).trans (hA.file i hi)
    have hA50 : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns c50 :=
      ⟨(hsv50 .rbp (by simp [SysV.calleeSaved])).trans hA.rbp,
       (hsv50 .r12 (by simp [SysV.calleeSaved])).trans hA.r12,
       (hsv50 .r13 (by simp [SysV.calleeSaved])).trans hA.r13,
       (hsv50 .r14 (by simp [SysV.calleeSaved])).trans hA.r14,
       rfl,
       fun idx hidx => by
         rw [← hA.slots idx hidx]
         apply Memory.readLittle_congr; intro j hj; apply hkeep; right
         dsimp only [cellsSpec]
         rw [← UInt64.ofNat_add, toNat_small (by simp [Width.bytes] at hj; omega)]
         simp [Width.bytes] at hj; omega,
       hfile50,
       argBlock_congr (fun a ha => hkeep a (.inl ha.1)) hA.argv⟩
    have hab50 := argBlock_congr (fun a ha => hkeep a (.inl ha.1)) habNH
    have hbytes50 : c50.memory.bytes = v0.2.bytes := hbytes1
    have hpl := c_safe_place_run ce (D := D0) rfl rfl hp hlen (fl := f50) hA50 hab50
    rw [hbytes50] at hpl
    cases hpa : X86.placeArgs D0 v0.2.bytes ns with
    | none =>
      rw [hpa] at hpl
      obtain ⟨n1, c1', fl1', hrun1, -, -⟩ := hpl
      exact safeRun_through_bytes hag ((hr'.comp (eb1' ⟫ eb2 ⟫ eb3)) ⟫ hrun1) heq0 hr0
        fun sH heqH _ _ hrH =>
          .inl (exe_safe_report hE h64 (c_data_ge64 ce) (c_data_fit ce) .heap hag heqH hrH)
    | some p =>
      obtain ⟨ws, m⟩ := p
      rw [hpa] at hpl
      obtain ⟨n1, c10, fl10, hrun1, hrbp1, hr13_1, hr14_1, -, hslots1, -, hslotb1, -⟩ := hpl
      refine safeRun_through_bytes hag ((hr'.comp (eb1' ⟫ eb2 ⟫ eb3)) ⟫ hrun1) heq0 hr0
        fun s10 heq10 _ _ hr10 => ?_
      have hslots1W : ∀ idx < 5,
          (c10.withPerms noHeaderR (inSegsW (cSegs input))).memory.read64
              (UInt64.ofNat (input.layout.stackTop + 8 * idx)) = ws.getD idx 0 := fun idx hidx => by
        change (c10.memory.withPerms _ _).read64 _ = _
        unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]
        exact hslots1 idx hidx
      exact c_safe_from_callRoot ce hroot0 hrm hag s₀ hcall hpa
        (c := c10.withPerms noHeaderR (inSegsW (cSegs input))) (fl := fl10)
        hrbp1 hr13_1 hr14_1 hslots1W hslotb1 heq10 hr10

/-! ## Section 3: Master Cells Shell `Kept` and Trailer Transfer Theorems -/

/-- **Master counted-cells shell safe-run theorem**: for any fetch image `img` satisfying
`ExecAgree ce.bytes img` (both the core `ce.bytes` and any shipped `.ix.cert` executable's
`execImage`), any `HeaderEquiv` loader state `s_img` with `ArgBlock` disjoint from the 64-byte ELF
header, and any finite `Run img s_img σ t_img`, either `SafeRunResult` holds (yielding exact core
`Run ce.bytes` transfer, `¬ Unspecified`, and `OutsideSegments` preservation `Kept`) or the run
has passed a `.stuck` object call. -/
theorem cells_shell_kept_safe {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    SafeRunResult ce.bytes img (cSegs input) s_core s_img t_img σ ∨
    (args.length = input.arity ∧
     ∃ ns, parseArgsListBig args = .ok ns ∧
       objPlainCallBig (linkedOf input.object roots) ce.plan.placement.textSize input.result
         ns .stuck ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨k, hrN⟩ := Cert.Run.toRunN hr
  obtain ⟨hrip0, hfile0, _⟩ := hload
  have hrip0' : s_core.rip = (cellsAt ce).addr 0 0 := hrip0.trans (cells_entry_addr ce)
  have hsEq : s_core = ⟨s_core.core, (cellsAt ce).addr 0 0, s_core.flags⟩ := by
    cases s_core; cases hrip0'; rfl
  rw [hsEq] at heq ⊢
  have hE := cellsExeAt ce
  have h64 := c_origin_ge64 ce
  refine exe_safe_confine hE h64 (c_data_ge64 ce) (c_data_fit ce) hag heq hrN
    fun k2 core2 fl2 s2 σ2 hσ2 hmem2 hrsp2 heq2 _ hr2 => ?_
  have hfile2 : FileIn (cellsAt ce) core2.memory := fun i hi =>
    (congrFun hmem2 _).trans (hfile0 i hi)
  have hab2 : ArgBlock core2.memory (core2.readReg .rsp) args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
    rw [hrsp2]
    exact argBlock_congr (fun a _ => congrFun hmem2 a) habNH
  exact exe_safe_args hE h64 (cellsArgBlocks ce) (c_data_ge64 ce) (c_data_fit ce) hargs hag
    hfile2 hab2 heq2 hr2 fun ns hlen hpa {k8 c8 fl8 si8} hdone8 hab8 heq8 _ hr8 => by
      rcases c_safe_from_callInit ce hroot0 hrm hag hpa hlen hdone8 hab8 heq8 hr8 with hres | hst
      · exact .inl hres
      · exact .inr ⟨hlen, ns, hpa, hst, ⟨σ2, hσ2.symm⟩⟩

/-- **Counted-cells shell memory-safety (`Kept`) theorem** (core and shipped `.ix.cert` images). -/
theorem cells_shell_kept {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments (cSegs input) addr →
      t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = input.arity ∧
     ∃ ns, parseArgsListBig args = .ok ns ∧
       objPlainCallBig (linkedOf input.object roots) ce.plan.placement.textSize input.result
         ns .stuck ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) :=
  (cells_shell_kept_safe ce hroot0 hrm hag hargs hload habNH heq hr).elim (fun h => .inl h.2.2) .inr

/-- **Counted-cells shell trailer soundness theorem**: transfers `PlainShowsBig` from `ce.bytes`
to any `ExecAgree`-equivalent image `img` (including any shipped `.ix.cert` image passing
`checkTrailer`). -/
theorem cells_shell_trailer_sound {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainShowsBig (linkedOf input.object roots) ce.plan.placement.textSize input.arity
      input.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  have htr := SafeRunResult.toTrace
    (hup := fun {σ₀ σ'} hst hpre =>
      ⟨hst.1, let ⟨ns, hp, ho, hs⟩ := hst.2; ⟨ns, hp, ho, hs.trans hpre⟩⟩)
    (fun hr => cells_shell_kept_safe ce hroot0 hrm hag hargs hload habNH heq hr) hσ
  rcases htr with hcore | ⟨hlen, ns, hpa, hst, ⟨ρ, hσEq⟩⟩
  · exact cells_shell_sound ce hroot0 hrm hargs (Loaded.withPerms hload _ _) hcore
  · exact .inr (.inr ⟨ρ, hσEq.symm, .inr ⟨hlen, by rw [hpa]; exact .inr (.inr (.inr (.inr hst)))⟩⟩)

/-- **Counted-cells shell `Unspecified` exclusion** on core and shipped `.ix.cert` images. -/
theorem cells_shell_trailer_unspecified {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    ¬ Unspecified img t_img ∨
    (args.length = input.arity ∧
     ∃ ns, parseArgsListBig args = .ok ns ∧
       objPlainCallBig (linkedOf input.object roots) ce.plan.placement.textSize input.result
         ns .stuck ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) :=
  (cells_shell_kept_safe ce hroot0 hrm hag hargs hload habNH heq hr).elim (fun h => .inl h.2.1) .inr

end CellsCalls

/-! ## Section 4: End-to-End Replay & Shipped `.ix.cert` Verifier Theorems -/

private theorem src_callBig_backward {src : Src.Program} {checked : Src.Relevance.Checked}
    {ctors : List Lam.CtorInfo} {ty : Option (Rt.Sig × Rt.FoTy)}
    {ns : List Nat} {c : Nat → Result (Option Obs)}
    (href : Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨⟨src, checked⟩, treeViewOf ctors (fun _ => ty)⟩ :
          Sem.Viewed Lam.Erase.Proof.CheckedProgram) (0, ns))
      (Sem.behaviour c))
    (hmono : Sem.ClockMono c) :
    (∀ k o, c k = .ok o →
      SrcCellsEval src checked ctors ty ns o ∨ SrcCellsGoesWrong src checked ctors ty ns) ∧
    (¬ SrcCellsGoesWrong src checked ctors ty ns → ∀ k, ¬ (c k).GoesWrong) := by
  let V : Sem.Viewed Lam.Erase.Proof.CheckedProgram :=
    ⟨⟨src, checked⟩, treeViewOf ctors (fun _ => ty)⟩
  have hmonoV := Lang.mono V (0, ns)
  refine ⟨fun k o hc => ?_, fun hsafe k hgw => ?_⟩
  · have hbt : Sem.behaviour c = .terminates o :=
      (Sem.behaviour_eq_terminates_iff hmono).mpr ⟨k, hc⟩
    rw [hbt] at href
    generalize hsrc : Lang.behaviour V (0, ns) = bs at href
    cases href with
    | terminates hEq =>
      subst hEq
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoV).mp hsrc
      obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok hk'
      exact .inl ⟨k', v, hv, hview⟩
    | stuck =>
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
      exact .inr ⟨k', by rw [hk']; trivial⟩
  · cases hc : c k with
    | ok _ | timeout | resource _ => rw [hc] at hgw; exact hgw
    | trap =>
      have hbt : Sem.behaviour c = .trap := (Sem.behaviour_eq_trap_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Lang.behaviour V (0, ns) = bs at href
      cases href with
      | trap =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_trap_iff hmonoV).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩
    | stuck =>
      have hbt : Sem.behaviour c = .stuck := (Sem.behaviour_eq_stuck_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Lang.behaviour V (0, ns) = bs at href
      cases href with
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩

private theorem cellsArtifact_root0_of_head {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {r : Root}
    (hfront : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hrootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    (hhead : a.roots.head? = some r)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root) :
    ∃ root sourceFunction,
      a.fir.exports[0]? = some root ∧
      (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
        (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, r.symbol) ∧
      a.fir.fun? root = some sourceFunction ∧
      r.params = sourceFunction.params.length := by
  have fp := runCellsFront_parts hfront
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hfront
  obtain ⟨-, -, hlowRoots, -, -⟩ := Cfg.Rc.Proof.Array.Cells.cells_lowerPublic_exact adm
    fp.lowerPublic
  have hexpEq : a.cfg.base.exports = a.fir.exports := Cfg.Rc.generate_exports fp.generate
  rw [hrootsEq] at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr, Recheck.rootsOf] at hhead
  | cons sr0 srs =>
    cases hes : a.cfg.base.exports with
    | nil => simp [hsr, hes, Recheck.rootsOf] at hhead
    | cons root es' =>
      cases hlr : a.lowered.runtime.roots with
      | nil => simp [hsr, hes, hlr, Recheck.rootsOf] at hhead
      | cons lr0 lrs =>
        obtain ⟨fn0, sym0⟩ := lr0
        have hrange :
            List.range (sr0 :: srs).length = 0 :: (List.range srs.length).map (· + 1) := by
          rw [List.length_cons, List.range_succ_eq_map]
        simp only [hsr, hes, hlr, hrange, List.zip_cons_cons, Recheck.rootsOf, List.head?_cons,
          Option.some.injEq] at hhead
        have hsymEq : r.symbol = sym0 := by rw [← hhead]
        have hparEq : r.params = Recheck.cfgParams a.cfg.base root := by rw [← hhead]
        have hexp0 : a.fir.exports[0]? = some root := by rw [← hexpEq, hes]; rfl
        have hnotLib := hnotLib0 root hexp0
        have hkeep :
            (!Rt.NatCells.natPrims.any fun op => a.slow.entry op == some root) = true := by
          have hany :
              (Rt.NatCells.natPrims.any fun op => a.slow.entry op == some root) = false := by
            rw [List.any_eq_false]; intro op hop; simp only [beq_iff_eq]; exact hnotLib op hop
          rw [hany]; rfl
        have hspecCons : ∃ symSpec rest,
            Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg = (root, symSpec) :: rest := by
          unfold Cfg.Rc.Native.Spec.rootsOf; rw [hes]
          simp only [List.zipIdx_cons, List.map_cons, List.lookup, beq_self_eq_true,
            Option.getD_some]
          exact ⟨_, _, rfl⟩
        obtain ⟨symSpec, rest, hspec⟩ := hspecCons
        have huserCons :
            Cfg.Rc.ArrayInline.cellsUserRoots a.slow
                (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg) =
              (root, symSpec) ::
                rest.filter fun (f, _) =>
                  !Rt.NatCells.natPrims.any fun op => a.slow.entry op == some f := by
          unfold Cfg.Rc.ArrayInline.cellsUserRoots; rw [hspec, List.filter_cons]
          simp only [hkeep, ↓reduceIte]
        have hsymSpecEq : symSpec = sym0 := by
          dsimp only [CellsArtifact.front] at hlowRoots
          rw [hlr, huserCons] at hlowRoots
          simp only [Cfg.Rc.NatCells.wrappedRoots, List.zipIdx_cons, List.map_cons,
            List.cons.injEq, Prod.mk.injEq] at hlowRoots
          exact hlowRoots.1.2.symm
        obtain ⟨sfd, hsfd⟩ := cellsFront_export_fun? hfront (List.mem_of_getElem? hexp0)
        have hlt : root < a.fir.size := Cfg.Rc.checkScopedProgramN_dense adm.scopedProgram hsfd
        obtain ⟨cfd, _, hcfd, _, source, body, hsrc, -, hlow, -, -⟩ :=
          Cfg.Rc.generate_entry fp.generate hlt
        dsimp only [CellsArtifact.front] at hcfd hsrc hlow
        have hlenEq : r.params = source.params.length := by
          rw [hparEq]
          simp only [Recheck.cfgParams, hcfd, hlow, Cfg.Rc.lowerFunction_params,
            Option.map_some, Option.getD_some, List.length_map]
        refine ⟨root, source, hexp0, ?_, hsrc, hlenEq⟩
        rw [huserCons, hsymEq, hsymSpecEq]; rfl

private theorem stuck_implies_srcCellsGoesWrong {obj : ByteArray} {roots : List Linked.Root}
    {r0 : Linked.Root} {textSize arity : Nat} {result : ResultKind} {ns : List Nat}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ctors : List Lam.CtorInfo}
    (hroot0 : roots[0]? = some r0) (_hlen : ns.length = arity)
    (hRef : ∀ (Drv : Driver) (site : Driver.Site),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      Sem.Behaviour.Refines Eq
        (Lang.behaviour
          (⟨⟨src, checked⟩, treeViewOf ctors (fun _ => r0.ty)⟩ :
            Sem.Viewed Lam.Erase.Proof.CheckedProgram) (0, ns))
        (Sem.behaviour ((linkedOf obj roots Drv site).callBig r0 ns)))
    (hst : objPlainCallBig (linkedOf obj roots) textSize result ns .stuck) :
    SrcCellsGoesWrong src checked ctors r0.ty ns := by
  obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
  rw [hrEq] at hcm
  exact Classical.byContradiction fun hsafe => by
    have hnot := (src_callBig_backward (hRef Drv site hD hR)
      ((linkedOf obj roots Drv site).callBig_mono r0 ns)).2 hsafe k
    rw [hcm] at hnot
    exact hnot trivial

private theorem runCells_ref_of_exeInput {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Cells.Certified input)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns)) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      PlainRootMatches input { symbol := input.root, params := input.arity, ty := r.ty } ∧
      ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site),
        ns.length = input.arity →
        Drv.Ok ce.checked.plan.placement.textSize →
        (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
        Sem.Behaviour.Refines Eq
          (Lang.behaviour
            (⟨⟨a.src, a.checked⟩, treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
              Sem.Viewed Lam.Erase.Proof.CheckedProgram) (0, ns))
          (Sem.behaviour
            ((linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }]
              Drv site).callBig
              { symbol := input.root, params := input.arity, ty := r.ty } ns)) := by
  have hp := runCells_parts h
  obtain ⟨r, hhead, hobj, hrootSym, harityR, -, -, hrm⟩ := cellsArtifact_exeInput_parts hinput
  obtain ⟨root, sfd, hexp0, h0, hsfd, hparEq⟩ :=
    cellsArtifact_root0_of_head hp.frontOk (runCells_roots_eq h) hhead hnotLib0
  obtain ⟨st, herase⟩ := hp.frontParts.erase
  have hF : a.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir)) := by
    show a.front.fir = _
    rw [hp.frontParts.firEq, hp.frontParts.boxedFirEq, hp.frontParts.optFirEq]; rfl
  have hts : ce.checked.plan.placement.textSize = a.backend.encoded.text.size :=
    cells_textSize_of_emit hp.emit hobj ce
  have harity : input.arity = sfd.params.length := harityR.trans hparEq
  have hle5 : sfd.params.length ≤ 5 := harity ▸ ce.arityOk
  refine ⟨r, hhead, hrm, fun ns Drv site hlen hD hsite => ?_⟩
  rw [hts] at hD hsite
  have hback := runCells_linkedAt_callBig_refines h h0 entries hsfd hle5
    (L := linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }]
      Drv site)
    (r := { symbol := input.root, params := input.arity, ty := r.ty })
    hobj rfl hrootSym hD hsite (hlen.trans harity)
  exact cells_src_callBig_refines_of (⟨a.src, a.checked⟩ : Lam.Erase.Proof.CheckedProgram)
    (Lam.Erase.Proof.erase_refines herase) hp.frontParts.anf hp.frontParts.fir hF hexp0 hsfd
    (hlen.trans harity) (hcov ns hlen) hback

private theorem runOptCells_ref_of_exeInput {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Cells.Certified input)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns)) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      PlainRootMatches input { symbol := input.root, params := input.arity, ty := r.ty } ∧
      ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site),
        ns.length = input.arity →
        Drv.Ok ce.checked.plan.placement.textSize →
        (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
        Sem.Behaviour.Refines Eq
          (Lang.behaviour
            (⟨⟨a.src, a.checked⟩, treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
              Sem.Viewed Lam.Erase.Proof.CheckedProgram) (0, ns))
          (Sem.behaviour
            ((linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }]
              Drv site).callBig
              { symbol := input.root, params := input.arity, ty := r.ty } ns)) := by
  have hp := runOptCells_parts h
  obtain ⟨r, hhead, hobj, hrootSym, harityR, -, -, hrm⟩ := cellsArtifact_exeInput_parts hinput
  obtain ⟨root, sfd, hexp0, h0, hsfd, hparEq⟩ :=
    cellsArtifact_root0_of_head hp.frontOk (runOptCells_roots_eq h) hhead hnotLib0
  obtain ⟨st, herase⟩ := hp.frontParts.erase
  have hF : a.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir)) := by
    show a.front.fir = _
    rw [hp.frontParts.firEq, hp.frontParts.boxedFirEq, hp.frontParts.optFirEq]; rfl
  have hts : ce.checked.plan.placement.textSize = a.backend.encoded.text.size :=
    cells_textSize_of_emit hp.emit hobj ce
  have harity : input.arity = sfd.params.length := harityR.trans hparEq
  have hle5 : sfd.params.length ≤ 5 := harity ▸ ce.arityOk
  refine ⟨r, hhead, hrm, fun ns Drv site hlen hD hsite => ?_⟩
  rw [hts] at hD hsite
  have hback := runOptCells_linkedAt_callBig_refines h h0 entries hsfd hle5
    (L := linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }]
      Drv site)
    (r := { symbol := input.root, params := input.arity, ty := r.ty })
    hobj rfl hrootSym hD hsite (hlen.trans harity)
  exact cells_src_callBig_refines_of (⟨a.src, a.checked⟩ : Lam.Erase.Proof.CheckedProgram)
    (Lam.Erase.Proof.erase_refines herase) hp.frontParts.anf hp.frontParts.fir hF hexp0 hsfd
    (hlen.trans harity) (hcov ns hlen) hback

/-- **Unoptimized counted-cells executable `Kept` + trailer soundness theorem** (parametric in
`CellsReplayEntriesCover`): works on both the core `ce.bytes` and any shipped `.ix.cert` image
`img` satisfying `ExecAgree ce.bytes img`. -/
theorem runCells_exeInput_trailer_kept {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Cells.Certified input)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded ce.checked args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments (cSegs input) addr ∧
              CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace img s_img σ →
            PlainShowsBig
              (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
              ce.checked.plan.placement.textSize input.arity input.result
              (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
            PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
              (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
              input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
            ((∀ addr, OutsideSegments (cSegs input) addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
              ¬ Unspecified img t_img) ∨
            (args.length = input.arity ∧
              ∃ ns, parseArgsListBig args = .ok ns ∧
                SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns ∧
                started (fileBase + ce.checked.plan.placement.dataOffset) <+: σ)) := by
  obtain ⟨r, hhead, hrm, hRef⟩ := runCells_ref_of_exeInput h hinput ce entries hnotLib0 hcov
  let r0 : Linked.Root := { symbol := input.root, params := input.arity, ty := r.ty }
  refine ⟨r, hhead, fun {args} hargs {s_core s_img} hload habNH heq => ⟨fun {σ} hσ => ?_,
    fun {σ t_img} hr => ?_⟩⟩
  · have hshows := cells_shell_trailer_sound ce (roots := [r0]) (r := r0) rfl hrm hag hargs
      hload habNH heq hσ
    refine ⟨hshows, PlainShowsBig.refines_exeBig (r0 := r0) rfl ?_ ?_ hshows⟩
    · intro ns Drv site k o hlen hD hsite hc
      exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
        ((linkedOf input.object [r0] Drv site).callBig_mono r0 ns)).1 k o hc
    · intro ns Drv site k hlen hD hsite hsafe
      exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
        ((linkedOf input.object [r0] Drv site).callBig_mono r0 ns)).2 hsafe k
  · rcases cells_shell_kept_safe ce (roots := [r0]) (r := r0) rfl hrm hag hargs hload habNH heq hr
      with hres | ⟨hlen, ns, hpa, hst, hpre⟩
    · exact .inl ⟨hres.2.2, hres.2.1⟩
    · exact .inr ⟨hlen, ns, hpa,
        stuck_implies_srcCellsGoesWrong (r0 := r0) rfl
          ((parseArgsListBig_ok_length hpa).trans hlen)
          (fun Drv site hD hsite =>
            hRef ns Drv site ((parseArgsListBig_ok_length hpa).trans hlen) hD hsite)
          hst, hpre⟩

/-- **Optimized + GC counted-cells executable `Kept` + trailer soundness theorem** (parametric in
`CellsReplayEntriesCover`). -/
theorem runOptCells_exeInput_trailer_kept {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Cells.Certified input)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded ce.checked args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments (cSegs input) addr ∧
              CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace img s_img σ →
            PlainShowsBig
              (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
              ce.checked.plan.placement.textSize input.arity input.result
              (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
            PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
              (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
              input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
            ((∀ addr, OutsideSegments (cSegs input) addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
              ¬ Unspecified img t_img) ∨
            (args.length = input.arity ∧
              ∃ ns, parseArgsListBig args = .ok ns ∧
                SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns ∧
                started (fileBase + ce.checked.plan.placement.dataOffset) <+: σ)) := by
  obtain ⟨r, hhead, hrm, hRef⟩ := runOptCells_ref_of_exeInput h hinput ce entries hnotLib0 hcov
  let r0 : Linked.Root := { symbol := input.root, params := input.arity, ty := r.ty }
  refine ⟨r, hhead, fun {args} hargs {s_core s_img} hload habNH heq => ⟨fun {σ} hσ => ?_,
    fun {σ t_img} hr => ?_⟩⟩
  · have hshows := cells_shell_trailer_sound ce (roots := [r0]) (r := r0) rfl hrm hag hargs
      hload habNH heq hσ
    refine ⟨hshows, PlainShowsBig.refines_exeBig (r0 := r0) rfl ?_ ?_ hshows⟩
    · intro ns Drv site k o hlen hD hsite hc
      exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
        ((linkedOf input.object [r0] Drv site).callBig_mono r0 ns)).1 k o hc
    · intro ns Drv site k hlen hD hsite hsafe
      exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
        ((linkedOf input.object [r0] Drv site).callBig_mono r0 ns)).2 hsafe k
  · rcases cells_shell_kept_safe ce (roots := [r0]) (r := r0) rfl hrm hag hargs hload habNH heq hr
      with hres | ⟨hlen, ns, hpa, hst, hpre⟩
    · exact .inl ⟨hres.2.2, hres.2.1⟩
    · exact .inr ⟨hlen, ns, hpa,
        stuck_implies_srcCellsGoesWrong (r0 := r0) rfl
          ((parseArgsListBig_ok_length hpa).trans hlen)
          (fun Drv site hD hsite =>
            hRef ns Drv site ((parseArgsListBig_ok_length hpa).trans hlen) hD hsite)
          hst, hpre⟩

/-- **Shipped `.ix.cert` soundness + `Kept` for `verifyCellsTrailedExeBytes`** (arbitrary
`NatLibEqns`): proves `PlainShowsBig`, `PlainExeOutcomeBig`, `Kept`, and `¬ Unspecified` directly
on the shipped file's mapped image `shippedImg`. -/
theorem verifyCellsTrailedExeBytes_trailer_sound {cfg : Config} {P : Src.Program}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {layout : X86.Exe.Layout} {imageBytes : ByteArray} {ll : ListLayout}
    {v : Exe.Cert.CellsVerified}
    (h : Exe.Cert.verifyCellsTrailedExeBytes cfg P E nUser diags layout imageBytes ll = .ok v)
    (heqLib : NatLibEqns v.art.fir v.art.slow)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns)) :
    ∃ (coreSz : Nat) (certBytes : ByteArray) (ce : Cells.Certified v.input) (r : Root),
      extractTrailer imageBytes = .ok (coreSz, certBytes) ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      checkTrailer ce.checked.bytes certBytes imageBytes = true ∧
      v.art.roots.head? = some r ∧
      let shippedImg := imageBytes.extract 0 (alignUp ce.checked.bytes.size certPageSize)
      ∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded ce.checked args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments (cSegs v.input) addr ∧
              CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace shippedImg s_img σ →
            PlainShowsBig
              (linkedOf v.input.object
                [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
              ce.checked.plan.placement.textSize v.input.arity v.input.result
              (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
            PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
              (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
              v.input.arity v.input.result
              (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
            ((∀ addr, OutsideSegments (cSegs v.input) addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
              ¬ Unspecified shippedImg t_img) ∨
            (args.length = v.input.arity ∧
              ∃ ns, parseArgsListBig args = .ok ns ∧
                SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns ∧
                started (fileBase + ce.checked.plan.placement.dataOffset) <+: σ)) := by
  obtain ⟨coreSz, certBytes, hext, -, -, hrun, hinp, ce, hce, hchk⟩ :=
    Exe.Cert.verifyCellsTrailedExeBytes_parts h
  obtain ⟨r, hhead, hall⟩ := runCells_exeInput_trailer_kept hrun hinp ce
    (Exe.Cert.cellsReplayEntriesCover_of_natLibEqns heqLib) hnotLib0 hcov (execAgree_trailer hchk)
  exact ⟨coreSz, certBytes, ce, r, hext, hce, hchk, hhead, hall⟩

/-- **Shipped `.ix.cert` soundness + `Kept` for `verifyCellsOptTrailedExeBytes`** (arbitrary
`NatLibEqns`). -/
theorem verifyCellsOptTrailedExeBytes_trailer_sound {cfg : Config} {P : Src.Program}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {layout : X86.Exe.Layout} {imageBytes : ByteArray} {ll : ListLayout}
    {v : Exe.Cert.CellsOptVerified}
    (h : Exe.Cert.verifyCellsOptTrailedExeBytes cfg P E nUser diags layout imageBytes ll = .ok v)
    (heqLib : NatLibEqns v.art.fir v.art.slow)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns)) :
    ∃ (coreSz : Nat) (certBytes : ByteArray) (ce : Cells.Certified v.input) (r : Root),
      extractTrailer imageBytes = .ok (coreSz, certBytes) ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      checkTrailer ce.checked.bytes certBytes imageBytes = true ∧
      v.art.roots.head? = some r ∧
      let shippedImg := imageBytes.extract 0 (alignUp ce.checked.bytes.size certPageSize)
      ∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded ce.checked args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments (cSegs v.input) addr ∧
              CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace shippedImg s_img σ →
            PlainShowsBig
              (linkedOf v.input.object
                [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
              ce.checked.plan.placement.textSize v.input.arity v.input.result
              (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
            PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
              (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
              v.input.arity v.input.result
              (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
            ((∀ addr, OutsideSegments (cSegs v.input) addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
              ¬ Unspecified shippedImg t_img) ∨
            (args.length = v.input.arity ∧
              ∃ ns, parseArgsListBig args = .ok ns ∧
                SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty ns ∧
                started (fileBase + ce.checked.plan.placement.dataOffset) <+: σ)) := by
  obtain ⟨coreSz, certBytes, hext, -, -, hrun, hinp, ce, hce, hchk⟩ :=
    Exe.Cert.verifyCellsOptTrailedExeBytes_parts h
  obtain ⟨r, hhead, hall⟩ := runOptCells_exeInput_trailer_kept hrun hinp ce
    (Exe.Cert.cellsReplayEntriesCover_of_natLibEqns heqLib) hnotLib0 hcov (execAgree_trailer hchk)
  exact ⟨coreSz, certBytes, ce, r, hext, hce, hchk, hhead, hall⟩

end IxCC.Exe.Cells
