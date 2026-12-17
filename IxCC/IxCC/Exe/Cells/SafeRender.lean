import IxCC.Exe.Cells.SafeRenderLoops

/-! # Safe Simulation of Result Dispatch and Cell Rendering (`IxCC.Exe.Cells.SafeRender`)

Polymorphic over `(P : ShellAt)` holding `--exe`'s blocks (`hE : ExeAt P s`) and `renderBlocks`
(`hR : RenderAt P B.render0 cellsTargets s.layout.regionStart (regionEnd s.layout)`), keeping
`P.prog` opaque so elaboration never unfolds concrete shells:
- tagged odd results (blocks 13–16, `Nat` and `enum`),
- cell validation (`renderBlocks` `big0`–`big9`, blocks 77–86),
- in-place limb division by `10^19`, decimal rendering, `write`, and `exit` (`room`–`output`,
  blocks 87–102),
- master `c_safe_result_path` from block 12 (`B.result`) for any `Cells.Certified input`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open SB CB

local macro "eb " h:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [ExeAt.block $h $b (by decide) (by decide) (by decide) (by decide)
      (by decide), $l:term]; try rfl))

section GenericRender
variable {P : ShellAt} {s : Spec} (hE : ExeAt P s) (h64 : 64 ≤ P.origin)

/-! ## Section 1: Tagged Odd Results (Blocks 13–16) -/

include hE h64 in
private theorem exe_safe_digit_loop :
    ∀ (d : Nat) {core : Core} {fl : ByteEval.Flags} {pos : Nat},
      core.readReg .rbp = UInt64.ofNat s.layout.stackTop →
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop →
      core.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat pos →
      42 + d ≤ pos → pos ≤ 103 →
      (core.readReg .rax).toNat < 10 ^ (d + 1) →
      ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags) (pos' : Nat),
        SafeByteRun P.image s.layout.segments m ⟨core, P.addr 15 0, fl⟩
          ⟨core'.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 16 0, fl'⟩ ∧
        core'.readReg .rbp = UInt64.ofNat s.layout.stackTop ∧
        core'.readReg .rsp = UInt64.ofNat s.layout.shellTop ∧
        core'.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat pos' ∧
        41 ≤ pos' ∧ pos' ≤ 102 := by
  intro d
  induction d with
  | zero =>
    intro core fl pos hrbp hrsp hsi hlo hhi haxLt
    have e0 := safe_movI h64 (segs := s.layout.segments) (b := 15) (j := 0) (hE.lt (by decide))
      (r := .rdx) (v := 0) (by eb hE 15 Plain.PB.block_digit) core fl
    let c0 := core.setReg .rdx 0
    have e1 := safe_movI h64 (segs := s.layout.segments) (b := 15) (j := 1) (hE.lt (by decide))
      (r := .rcx) (v := 10) (by eb hE 15 Plain.PB.block_digit) c0 fl
    let c1 := c0.setReg .rcx 10
    obtain ⟨f2, e2⟩ := safe_div64 h64 (segs := s.layout.segments) (b := 15) (j := 2)
      (hE.lt (by decide)) (r := .rcx) (by eb hE 15 Plain.PB.block_digit) c1 fl rfl
      (by show 0 < (10 : Word).toNat; decide)
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / 10))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % 10))
    obtain ⟨f3, e3⟩ := safe_alu h64 (segs := s.layout.segments) (b := 15) (j := 3)
      (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) c2 f2
    let c3 := c2.writeReg .w64 .rdx
      (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := safe_alu h64 (segs := s.layout.segments) (b := 15) (j := 4)
      (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) c3 f3
    let c4 := c3.writeReg .w64 .rsi
      (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (exe_scratch_bounds hE (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (exe_scratch_bounds hE (k := pos - 1) (by omega)).1]
      show s.layout.stackTop + pos - 1 = s.layout.stackTop + (pos - 1); omega
    have e5 := safe_store8 h64 (segs := s.layout.segments) (b := 15) (j := 5) (hE.lt (by decide))
      (by eb hE 15 Plain.PB.block_digit) c4 f4
      (by
        rw [c_eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi4]
        exact exe_scratch_inStack hE (by omega))
    let c5 : Core :=
      { c4 with memory := c4.memory.write .w8 ((SB.at_ .rsi).eval c4) (c4.readReg .rdx) }
    have hax0 : c5.readReg .rax = 0 := by
      show UInt64.ofNat ((core.readReg .rax).toNat / 10) = 0
      rw [Nat.div_eq_of_lt (by simpa using haxLt)]; rfl
    obtain ⟨f6, e6⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 15) (j := 6)
      (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) (by eb hE 15 Plain.PB.block_digit)
      c5 f4 (taken := false) (by rw [hax0]; rfl)
    exact ⟨_, _, f6, pos - 1, e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))))),
      hrbp, hrsp, hsi4, by omega, by omega⟩
  | succ d ih =>
    intro core fl pos hrbp hrsp hsi hlo hhi haxLt
    have e0 := safe_movI h64 (segs := s.layout.segments) (b := 15) (j := 0) (hE.lt (by decide))
      (r := .rdx) (v := 0) (by eb hE 15 Plain.PB.block_digit) core fl
    let c0 := core.setReg .rdx 0
    have e1 := safe_movI h64 (segs := s.layout.segments) (b := 15) (j := 1) (hE.lt (by decide))
      (r := .rcx) (v := 10) (by eb hE 15 Plain.PB.block_digit) c0 fl
    let c1 := c0.setReg .rcx 10
    obtain ⟨f2, e2⟩ := safe_div64 h64 (segs := s.layout.segments) (b := 15) (j := 2)
      (hE.lt (by decide)) (r := .rcx) (by eb hE 15 Plain.PB.block_digit) c1 fl rfl
      (by show 0 < (10 : Word).toNat; decide)
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / 10))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % 10))
    obtain ⟨f3, e3⟩ := safe_alu h64 (segs := s.layout.segments) (b := 15) (j := 3)
      (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) c2 f2
    let c3 := c2.writeReg .w64 .rdx
      (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := safe_alu h64 (segs := s.layout.segments) (b := 15) (j := 4)
      (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) c3 f3
    let c4 := c3.writeReg .w64 .rsi
      (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (exe_scratch_bounds hE (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (exe_scratch_bounds hE (k := pos - 1) (by omega)).1]
      show s.layout.stackTop + pos - 1 = s.layout.stackTop + (pos - 1); omega
    have e5 := safe_store8 h64 (segs := s.layout.segments) (b := 15) (j := 5) (hE.lt (by decide))
      (by eb hE 15 Plain.PB.block_digit) c4 f4
      (by
        rw [c_eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi4]
        exact exe_scratch_inStack hE (by omega))
    let c5 : Core :=
      { c4 with memory := c4.memory.write .w8 ((SB.at_ .rsi).eval c4) (c4.readReg .rdx) }
    have hpre := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))
    by_cases hq0 : c5.readReg .rax = 0
    · obtain ⟨f6, e6⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 15) (j := 6)
        (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) (by eb hE 15 Plain.PB.block_digit)
        c5 f4 (taken := false) (by rw [hq0]; rfl)
      exact ⟨_, _, f6, pos - 1, hpre ⟫ e6, hrbp, hrsp, hsi4, by omega, by omega⟩
    · obtain ⟨f6, e6⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 15) (j := 6)
        (hE.lt (by decide)) (by eb hE 15 Plain.PB.block_digit) (by eb hE 15 Plain.PB.block_digit)
        c5 f4 (taken := true) (by simpa using hq0)
      have haxNext : (c5.readReg .rax).toNat < 10 ^ (d + 1) := by
        have hlt64 : (core.readReg .rax).toNat / 10 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (core.readReg .rax).toBitVec.isLt
        show (UInt64.ofNat ((core.readReg .rax).toNat / 10)).toNat < 10 ^ (d + 1)
        rw [toNat_small hlt64]
        have hpow : 10 ^ (d + 1 + 1) = 10 ^ (d + 1) * 10 := Nat.pow_succ _ _
        rw [hpow] at haxLt
        exact Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨m', core', fl', pos', hrest, hrbp', hrsp', hsi', hlo', hhi'⟩ :=
        ih (core := c5) (fl := f6) (pos := pos - 1) hrbp hrsp hsi4 (by omega) (by omega) haxNext
      exact ⟨_, core', fl', pos', (hpre ⟫ e6) ⟫ hrest, hrbp', hrsp', hsi', hlo', hhi'⟩

include hE h64 in
private theorem exe_safe_output {img : ByteArray} (hag : ExecAgree P.image img)
    {k pos : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat pos)
    (hlo : 41 ≤ pos) (hhi : pos ≤ 102)
    (heq : HeaderEquiv ⟨core, P.addr 16 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 16 0, fl⟩ s_img t_img σ := by
  have runTail : ∀ {j0 pos' : Nat} {c : Core} {fl' : ByteEval.Flags} {k' : Nat}
      {si' : ByteEval.State} {σ' : List Sys},
      (blockAt P.prog 16).instructions[j0]? =
        some (.instr (Instr.lea .rdx (SB.at_ .rbp 104))) →
      (blockAt P.prog 16).instructions[j0 + 1]? = some (subR .rdx .rsi) →
      (blockAt P.prog 16).instructions[j0 + 2]? = some (SB.mI .rdi 1) →
      (blockAt P.prog 16).instructions[j0 + 3]? = some (.instr (.call (UInt32.ofNat 18))) →
      (blockAt P.prog 16).instructions[j0 + 4]? = some (SB.mI .rdi 0) →
      (blockAt P.prog 16).instructions.size = j0 + 5 →
      (blockAt P.prog 16).terminator = SB.jmp 17 →
      c.readReg .rbp = UInt64.ofNat s.layout.stackTop →
      c.readReg .rsp = UInt64.ofNat s.layout.shellTop →
      c.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat pos' →
      40 ≤ pos' → pos' ≤ 102 →
      HeaderEquiv ⟨c, P.addr 16 j0, fl'⟩ si' →
      Cert.RunN img k' si' σ' t_img →
      SafeRunResult P.image img s.layout.segments ⟨c, P.addr 16 j0, fl'⟩ si' t_img σ' := by
    intro j0 pos' c fl' k' si' σ' hi0 hi1 hi2 hi3 hi4 hsz htm hrbp' hrsp' hsi' hlo' hhi' heq' hr'
    have e0 := safe_lea h64 (segs := s.layout.segments) (b := 16) (j := j0)
      (hE.lt (by decide)) hi0 c fl'
    let c0 := c.setReg .rdx ((SB.at_ .rbp 104).eval c)
    obtain ⟨f1, e1⟩ := safe_alu h64 (segs := s.layout.segments) (b := 16) (j := j0 + 1)
      (hE.lt (by decide)) hi1 c0 fl'
    let c1 := c0.writeReg .w64 .rdx (AluOp.sub.eval (c0.readReg .rdx) (c0.readReg .rsi))
    have e2 := safe_movI h64 (segs := s.layout.segments) (b := 16) (j := j0 + 2)
      (hE.lt (by decide)) hi2 c1 f1
    let c2 := c1.setReg .rdi 1
    have e3 := safe_call h64 (segs := s.layout.segments) (b := 16) (j := j0 + 3)
      (hE.lt (by decide)) hi3 c2 f1
      (fun j hj => by
        rw [show c2.readReg .rsp = UInt64.ofNat s.layout.shellTop from hrsp']
        exact exe_shellTop_sub8_inStack hE hj)
    let c3 : Core := { c2.setReg .rsp (c2.readReg .rsp - 8) with
      memory := c2.memory.write .w64 (c2.readReg .rsp - 8) (P.addr 16 (j0 + 4)) }
    have hdx3 : (c3.readReg .rdx).toNat = 104 - pos' := by
      show ((SB.at_ .rbp 104).eval c - c.readReg .rsi).toNat = 104 - pos'
      rw [c_eval_at c .rbp (by decide), hrbp', hsi']
      have h1 := (exe_scratch_bounds hE (k := 104) (by decide)).1
      have h2 := (exe_scratch_bounds hE (k := pos') (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
      omega
    have hbuf3 : ∀ i < (c3.readReg .rdx).toNat,
        ¬ HeaderAddr (c3.readReg .rsi + UInt64.ofNat i) := by
      intro i hi
      rw [hdx3] at hi
      change ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat i)
      rw [hsi', UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_notHeader hE (by omega)
    have hsp3 : c3.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 := by
      show c.readReg .rsp - 8 = _; rw [hrsp']
    have hret3 : c3.memory.read64 (UInt64.ofNat s.layout.shellTop - 8) = P.addr 16 (j0 + 4) := by
      have hspC2 : c2.readReg .rsp - 8 = UInt64.ofNat s.layout.shellTop - 8 := by
        show c.readReg .rsp - 8 = _; rw [hrsp']
      change (c2.memory.write .w64 (c2.readReg .rsp - 8) (P.addr 16 (j0 + 4))).read64 _ = _
      rw [hspC2]; exact write_read64_same _ _ _
    have hres : SafeRunResult P.image img s.layout.segments
        ⟨c, P.addr 16 j0, fl'⟩ si' t_img σ' ∨ False :=
      safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) heq' hr' fun s1 heq1 _ _ hr1 =>
        .inl (exe_safe_write_loop hE h64 hag _
          (core := c3.withPerms noHeaderR (inSegsW s.layout.segments)) (fl := f1)
          (retAddr := P.addr 16 (j0 + 4)) hsp3
          (by
            change (c3.memory.withPerms noHeaderR (inSegsW s.layout.segments)).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret3)
          hbuf3 heq1 hr1
          (fun {_ cR flR siR σR} _ _ _ heqR hrR => by
            have e4 := safe_movI h64 (segs := s.layout.segments) (b := 16) (j := j0 + 4)
              (hE.lt (by decide)) hi4 cR flR
            have e5 := safe_jump h64 (segs := s.layout.segments) (b := 16) (j := j0 + 5)
              (hE.lt (by decide)) hsz htm (cR.setReg .rdi 0) flR
            have hres2 : SafeRunResult P.image img s.layout.segments
                ⟨cR, P.addr 16 (j0 + 4), flR⟩ siR t_img σR ∨ False :=
              safeRun_through_bytes hag (e4 ⟫ e5) heqR hrR fun s2 heq2 _ _ hr2 =>
                .inl (exe_safe_exit hE h64 hag heq2 hr2)
            exact hres2.elim id False.elim))
    exact hres.elim id False.elim
  have hb16 : blockAt P.prog 16 = blockAt (X86.Exe.shell s) 16 :=
    hE.block 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  cases hkind : s.result with
  | nat =>
    have hblk : blockAt P.prog 16 = _ := hb16.trans (Plain.PB.block_output_nat s hkind)
    exact runTail (j0 := 0) (pos' := pos) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
      (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
      (by rw [hblk]) hrbp hrsp hsi (by omega) hhi heq hr
  | enum n =>
    have hblk : blockAt P.prog 16 = _ := hb16.trans (Plain.PB.block_output_enum s n hkind)
    have e0 := safe_movI h64 (segs := s.layout.segments) (b := 16) (j := 0) (hE.lt (by decide))
      (r := .rdx) (v := 35) (by rw [hblk]; rfl) core fl
    let c0 := core.setReg .rdx 35
    obtain ⟨f1, e1⟩ := safe_alu h64 (segs := s.layout.segments) (b := 16) (j := 1)
      (hE.lt (by decide)) (by rw [hblk]; rfl) c0 fl
    let c1 := c0.writeReg .w64 .rsi
      (AluOp.sub.eval (c0.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi1 : c1.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (exe_scratch_bounds hE (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (exe_scratch_bounds hE (k := pos - 1) (by omega)).1]
      show s.layout.stackTop + pos - 1 = s.layout.stackTop + (pos - 1); omega
    have e2 := safe_store8 h64 (segs := s.layout.segments) (b := 16) (j := 2) (hE.lt (by decide))
      (by rw [hblk]; rfl) c1 f1
      (by
        rw [c_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi1]
        exact exe_scratch_inStack hE (by omega))
    let c2 : Core :=
      { c1 with memory := c1.memory.write .w8 ((SB.at_ .rsi).eval c1) (c1.readReg .rdx) }
    have hres : SafeRunResult P.image img s.layout.segments
        ⟨core, P.addr 16 0, fl⟩ s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ e2)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (runTail (j0 := 3) (pos' := pos - 1) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
          (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
          (by rw [hblk]) hrbp hrsp hsi1 (by omega) (by omega) heq1 hr1)
    exact hres.elim id False.elim

include hE h64 in
private theorem exe_safe_render {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (heq : HeaderEquiv ⟨core, P.addr 14 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 14 0, fl⟩ s_img t_img σ := by
  have e0 := safe_lea h64 (segs := s.layout.segments) (b := 14) (j := 0) (hE.lt (by decide))
    (by eb hE 14 Plain.PB.block_render) core fl
  let c0 := core.setReg .rsi ((SB.at_ .rbp 103).eval core)
  have hsi0 : c0.readReg .rsi = UInt64.ofNat s.layout.stackTop + UInt64.ofNat 103 := by
    show (SB.at_ .rbp 103).eval core = _; rw [c_eval_at core .rbp (by decide), hrbp]
  have e1 := safe_movI h64 (segs := s.layout.segments) (b := 14) (j := 1) (hE.lt (by decide))
    (r := .r8) (v := 10) (by eb hE 14 Plain.PB.block_render) c0 fl
  let c1 := c0.setReg .r8 10
  have e2 := safe_store8 h64 (segs := s.layout.segments) (b := 14) (j := 2) (hE.lt (by decide))
    (by eb hE 14 Plain.PB.block_render) c1 fl
    (by
      rw [c_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change ¬ OutsideSegments s.layout.segments (c0.readReg .rsi)
      rw [hsi0]; exact exe_scratch_inStack hE (by decide))
  let c2 : Core :=
    { c1 with memory := c1.memory.write .w8 ((SB.at_ .rsi).eval c1) (c1.readReg .r8) }
  have e3 := safe_jump h64 (segs := s.layout.segments) (b := 14) (j := 3) (hE.lt (by decide))
    (by eb hE 14 Plain.PB.block_render) (by eb hE 14 Plain.PB.block_render) c2 fl
  have haxLt : (c2.readReg .rax).toNat < 10 ^ (20 + 1) := by
    have h1 : (c2.readReg .rax).toNat < 2 ^ 64 := (c2.readReg .rax).toBitVec.isLt
    have h2 : 2 ^ 64 < 10 ^ 21 := by decide
    omega
  obtain ⟨_, _, _, posD, hdig, hrbpD, hrspD, hsiD, hloD, hhiD⟩ :=
    exe_safe_digit_loop hE h64 20 (core := c2) (fl := fl) (pos := 103) hrbp hrsp hsi0
      (by decide) (by decide) haxLt
  have hres : SafeRunResult P.image img s.layout.segments
      ⟨core, P.addr 14 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag ((e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) ⟫ hdig) heq hr fun s1 heq1 _ _ hr1 =>
      .inl (exe_safe_output hE h64 hag hrbpD hrspD hsiD hloD hhiD heq1 hr1)
  exact hres.elim id False.elim


end GenericRender

/-- Shell-specific safe-run continuations for the four exit targets of `Cells.renderBlocks`. -/
structure RenderHooks (P : ShellAt) (img : ByteArray) (segs : List (Nat × Nat))
    (t : RenderTargets) (shellTop : Nat) (t_img : ByteEval.State) : Prop where
  write : ∀ (k : Nat) {core : Core} {fl : ByteEval.Flags} {s_img : ByteEval.State} {σ : List Sys}
    {retAddr : Word},
    core.readReg .rsp = UInt64.ofNat shellTop - 8 →
    core.memory.read64 (UInt64.ofNat shellTop - 8) = retAddr →
    (∀ i < (core.readReg .rdx).toNat, ¬ HeaderAddr (core.readReg .rsi + UInt64.ofNat i)) →
    HeaderEquiv ⟨core, P.addr t.write 0, fl⟩ s_img →
    Cert.RunN img k s_img σ t_img →
    (∀ {k' : Nat} {c' : Core} {fl' : ByteEval.Flags} {si' : ByteEval.State} {σ' : List Sys},
      c'.readReg .rsp = UInt64.ofNat shellTop →
      c'.readReg .r15 = core.readReg .r15 →
      c'.memory.bytes = core.memory.bytes →
      HeaderEquiv ⟨c', retAddr, fl'⟩ si' →
      Cert.RunN img k' si' σ' t_img →
      SafeRunResult P.image img segs ⟨c', retAddr, fl'⟩ si' t_img σ') →
    SafeRunResult P.image img segs ⟨core, P.addr t.write 0, fl⟩ s_img t_img σ
  exit : ∀ {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img : ByteEval.State} {σ : List Sys},
    HeaderEquiv ⟨core, P.addr t.exit 0, fl⟩ s_img →
    Cert.RunN img k s_img σ t_img →
    SafeRunResult P.image img segs ⟨core, P.addr t.exit 0, fl⟩ s_img t_img σ
  notValue : ∀ {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img : ByteEval.State} {σ : List Sys},
    HeaderEquiv ⟨core, P.addr t.notValue 0, fl⟩ s_img →
    Cert.RunN img k s_img σ t_img →
    SafeRunResult P.image img segs ⟨core, P.addr t.notValue 0, fl⟩ s_img t_img σ
  heap : ∀ {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img : ByteEval.State} {σ : List Sys},
    HeaderEquiv ⟨core, P.addr t.heap 0, fl⟩ s_img →
    Cert.RunN img k s_img σ t_img →
    SafeRunResult P.image img segs ⟨core, P.addr t.heap 0, fl⟩ s_img t_img σ

section BigRenderGeneric
variable {P : ShellAt} {base : Nat} {t : RenderTargets} {segs : List (Nat × Nat)}
variable {R E shellTop : Nat}
variable (h64 : 64 ≤ P.origin) (hB : RenderBounds base t) (hReg : RenderRegion segs R E)
variable (hTopSub8 : ∀ {j : Nat}, j < 8 →
  ¬ OutsideSegments segs (UInt64.ofNat shellTop - 8 + UInt64.ofNat j))
variable (hR : RenderAt P base t R E)

include h64 hB hReg hTopSub8 hR in
private theorem render_safe_big
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hh : RenderHooks P img segs t shellTop t_img)
    {w : Word} {k0 : Nat}
    (hr8 : core.readReg .r8 = w)
    (hr9 : core.readReg .r9 = UInt64.ofNat k0)
    (hrsp : core.readReg .rsp = UInt64.ofNat shellTop)
    (hlo : R + 16 ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * k0 ≤ E)
    (hk1 : 1 ≤ k0)
    (hVpos : 1 ≤ limbsNat core.memory w k0)
    (heq : HeaderEquiv ⟨core, P.addr (base + RB.room) 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img segs
      ⟨core, P.addr (base + RB.room) 0, fl⟩ s_img t_img σ := by
  have ⟨hbase, htw, hte, htn, hth⟩ := hB
  have hRle := hReg.leEnd
  have hEend : E ≤ 2 ^ 47 := hReg.endLe
  let need := 20 * k0 + 64
  let cEnd := w.toNat + 24 + 8 * k0
  have hbRm := rb_lt' hR (i := RB.room) (by decide)
  have hbAb := rb_lt' hR (i := RB.above) (by decide)
  have hbB0 := rb_lt' hR (i := RB.below0) (by decide)
  have hbBl := rb_lt' hR (i := RB.below) (by decide)
  have hbSt := rb_lt' hR (i := RB.start) (by decide)
  have hbOut := rb_lt' hR (i := RB.output) (by decide)
  have kRm := (hR.2 RB.room (by decide)).trans (render_room _ _ _ _)
  have kAb := (hR.2 RB.above (by decide)).trans (render_above _ _ _ _)
  have kB0 := (hR.2 RB.below0 (by decide)).trans (render_below0 _ _ _ _)
  have kBl := (hR.2 RB.below (by decide)).trans (render_below _ _ _ _)
  have kSt := (hR.2 RB.start (by decide)).trans (render_start _ _ _ _)
  have kOut := (hR.2 RB.output (by decide)).trans (render_output _ _ _ _)
  have e0 := safe_lea h64 (segs := segs) hbRm (j := 0) (by rw [kRm]; rfl) core fl
  obtain ⟨c0, hc0⟩ : ∃ x : Core, x = core.setReg .rcx ((CB.atIdx .r9 0 .r9 .four).eval core) :=
    ⟨_, rfl⟩
  rw [← hc0] at e0
  have h0reg : ∀ r, r ≠ .rcx → c0.readReg r = core.readReg r := by
    intro r hr; rw [hc0]; cases r <;> first | exact absurd rfl hr | rfl
  have h0mem : c0.memory = core.memory := by rw [hc0]; rfl
  have hcx0 : c0.readReg .rcx = UInt64.ofNat (5 * k0) := by
    rw [hc0]
    show core.readReg .r9 + core.readReg .r9 * UInt64.ofNat 4 + signExtend32 0 = _
    rw [hr9, show signExtend32 0 = 0 by decide, UInt64.add_zero]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]; congr 1; omega
  obtain ⟨f1, e1⟩ := safe_alu h64 (segs := segs) hbRm (j := 1) (by rw [kRm]; rfl) c0 fl
  obtain ⟨c1, hc1⟩ : ∃ x : Core,
      x = c0.writeReg .w64 .rcx (AluOp.add.eval (c0.readReg .rcx) (c0.readReg .rcx)) := ⟨_, rfl⟩
  dsimp only [AluSource.eval] at e1; rw [← hc1] at e1
  have h1reg : ∀ r, r ≠ .rcx → c1.readReg r = c0.readReg r := by
    intro r hr; rw [hc1]; cases r <;> first | exact absurd rfl hr | rfl
  have h1mem : c1.memory = core.memory := by rw [hc1]; exact h0mem
  have hcx1 : c1.readReg .rcx = UInt64.ofNat (10 * k0) := by
    rw [hc1]; show c0.readReg .rcx + c0.readReg .rcx = _; rw [hcx0, ← UInt64.ofNat_add]
    congr 1; omega
  obtain ⟨f2, e2⟩ := safe_alu h64 (segs := segs) hbRm (j := 2) (by rw [kRm]; rfl) c1 f1
  obtain ⟨c2, hc2⟩ : ∃ x : Core,
      x = c1.writeReg .w64 .rcx (AluOp.add.eval (c1.readReg .rcx) (c1.readReg .rcx)) := ⟨_, rfl⟩
  dsimp only [AluSource.eval] at e2; rw [← hc2] at e2
  have h2reg : ∀ r, r ≠ .rcx → c2.readReg r = c1.readReg r := by
    intro r hr; rw [hc2]; cases r <;> first | exact absurd rfl hr | rfl
  have h2mem : c2.memory = core.memory := by rw [hc2]; exact h1mem
  have hcx2 : c2.readReg .rcx = UInt64.ofNat (20 * k0) := by
    rw [hc2]; show c1.readReg .rcx + c1.readReg .rcx = _; rw [hcx1, ← UInt64.ofNat_add]
    congr 1; omega
  obtain ⟨f3, e3⟩ := safe_alu h64 (segs := segs) hbRm (j := 3) (by rw [kRm]; rfl) c2 f2
  obtain ⟨c3, hc3⟩ : ∃ x : Core, x = c2.writeReg .w64 .rcx
    (AluOp.add.eval (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 64))) := ⟨_, rfl⟩
  dsimp only [AluSource.eval] at e3; rw [← hc3] at e3
  have h3reg : ∀ r, r ≠ .rcx → c3.readReg r = c2.readReg r := by
    intro r hr; rw [hc3]; cases r <;> first | exact absurd rfl hr | rfl
  have h3mem : c3.memory = core.memory := by rw [hc3]; exact h2mem
  have hcx3 : c3.readReg .rcx = UInt64.ofNat need := by
    rw [hc3]; show c2.readReg .rcx + signExtend32 (UInt32.ofNat 64) = _
    rw [hcx2, c_signExtend32_ofNat (by decide), ← UInt64.ofNat_add]
  have e4 := safe_lea h64 (segs := segs) hbRm (j := 4) (by rw [kRm]; rfl) c3 f3
  obtain ⟨c4, hc4⟩ : ∃ x : Core, x = c3.setReg .rdx ((CB.atIdx .r8 24 .r9 .eight).eval c3) :=
    ⟨_, rfl⟩
  rw [← hc4] at e4
  have h4reg : ∀ r, r ≠ .rdx → c4.readReg r = c3.readReg r := by
    intro r hr; rw [hc4]; cases r <;> first | exact absurd rfl hr | rfl
  have h4mem : c4.memory = core.memory := by rw [hc4]; exact h3mem
  have h3keep : ∀ r, r ≠ .rcx → c3.readReg r = core.readReg r := fun r h =>
    (h3reg r h).trans ((h2reg r h).trans ((h1reg r h).trans (h0reg r h)))
  have hdx4 : c4.readReg .rdx = w + UInt64.ofNat (24 + 8 * k0) := by
    rw [hc4]; show (CB.atIdx .r8 24 .r9 .eight).eval c3 = _
    rw [eval_idx8 c3 .r8 24 .r9 (by decide)]; dsimp only [IndexReg.gpr]
    rw [h3keep .r8 (by decide), hr8, h3keep .r9 (by decide), hr9, addr_limb_eq w 24 k0 (by omega)]
  have e5 := safe_movI h64 (segs := segs) hbRm (j := 5) (by rw [kRm]; rfl) c4 f3
  obtain ⟨c5, hc5⟩ : ∃ x : Core, x = c4.setReg .rax (UInt64.ofNat E) := ⟨_, rfl⟩
  rw [← hc5] at e5
  have h5reg : ∀ r, r ≠ .rax → c5.readReg r = c4.readReg r := by
    intro r hr; rw [hc5]; cases r <;> first | exact absurd rfl hr | rfl
  have h5mem : c5.memory = core.memory := by rw [hc5]; exact h4mem
  obtain ⟨f6, e6⟩ := safe_alu h64 (segs := segs) hbRm (j := 6) (by rw [kRm]; rfl) c5 f3
  obtain ⟨c6, hc6⟩ : ∃ x : Core,
      x = c5.writeReg .w64 .rax (AluOp.sub.eval (c5.readReg .rax) (c5.readReg .rdx)) := ⟨_, rfl⟩
  dsimp only [AluSource.eval] at e6; rw [← hc6] at e6
  have h6reg : ∀ r, r ≠ .rax → c6.readReg r = c5.readReg r := by
    intro r hr; rw [hc6]; cases r <;> first | exact absurd rfl hr | rfl
  have h6mem : c6.memory = core.memory := by rw [hc6]; exact h5mem
  have h6keep : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → c6.readReg r = core.readReg r :=
    fun r h1 h2 h3 => (h6reg r h1).trans ((h5reg r h1).trans ((h4reg r h3).trans (h3keep r h2)))
  have h6r8 : c6.readReg .r8 = w := (h6keep .r8 (by decide) (by decide) (by decide)).trans hr8
  have h6r9 : c6.readReg .r9 = UInt64.ofNat k0 :=
    (h6keep .r9 (by decide) (by decide) (by decide)).trans hr9
  have h6rsp : c6.readReg .rsp = UInt64.ofNat shellTop :=
    (h6keep .rsp (by decide) (by decide) (by decide)).trans hrsp
  have hpreRm := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6)))))
  have hcx6 : c6.readReg .rcx = UInt64.ofNat need :=
    (h6reg .rcx (by decide)).trans ((h5reg .rcx (by decide)).trans
      ((h4reg .rcx (by decide)).trans hcx3))
  have hax6 : c6.readReg .rax = UInt64.ofNat (E - cEnd) := by
    rw [hc6]; show c5.readReg .rax - c5.readReg .rdx = UInt64.ofNat (E - cEnd)
    have h5ax : c5.readReg .rax = UInt64.ofNat E := by rw [hc5]; rfl
    rw [h5ax, h5reg .rdx (by decide), hdx4]
    apply UInt64.toNat_inj.mp
    have h1 : (UInt64.ofNat E).toNat = E := toNat_small (by omega)
    have h2 : (w + UInt64.ofNat (24 + 8 * k0)).toNat = cEnd := by
      rw [toNat_add_small _ _ (by omega)]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2,
      toNat_small (by omega)]
  have finishStart : ∀ (bufEnd : Nat) {cB : Core} {flB : ByteEval.Flags} {kB : Nat}
      {siB : ByteEval.State} {σB : List Sys},
      R + need ≤ bufEnd → bufEnd ≤ E → (bufEnd ≤ w.toNat + 24 ∨ cEnd + need ≤ bufEnd) →
      cB.memory.bytes = core.memory.bytes →
      cB.readReg .r8 = w → cB.readReg .r9 = UInt64.ofNat k0 →
      cB.readReg .rbx = UInt64.ofNat bufEnd → cB.readReg .rsp = UInt64.ofNat shellTop →
      HeaderEquiv ⟨cB, P.addr (base + RB.start) 0, flB⟩ siB →
      Cert.RunN img kB siB σB t_img →
      SafeRunResult P.image img segs
        ⟨cB, P.addr (base + RB.start) 0, flB⟩ siB t_img σB := by
    intro bufEnd cB flB kB siB σB hRB hBE hdisj hmB hr8B hr9B hbxB hspB heqB hrB
    have s0 := safe_movR h64 (segs := segs) hbSt (j := 0) (by rw [kSt]; rfl) cB flB
    let u0 := cB.setReg .rsi (cB.readReg .rbx)
    obtain ⟨f1s, s1⟩ := safe_alu h64 (segs := segs) hbSt (j := 1)
      (by rw [kSt]; rfl) u0 flB
    let u1 := u0.writeReg .w64 .rsi
      (AluOp.sub.eval (u0.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi1 : u1.readReg .rsi = UInt64.ofNat (bufEnd - 1) := by
      show cB.readReg .rbx - signExtend32 (UInt32.ofNat 1) = UInt64.ofNat (bufEnd - 1)
      rw [hbxB, c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _
          (by rw [UInt64.le_iff_toNat_le, toNat_small (by decide), toNat_small (by omega)]; omega),
        toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)]
    have s2 := safe_movI h64 (segs := segs) hbSt (j := 2) (by rw [kSt]; rfl) u1 f1s
    let u2 := u1.setReg .rax 10
    have hev2 : (SB.at_ .rsi).eval u2 = UInt64.ofNat (bufEnd - 1) := by
      rw [c_eval_at u2 .rsi (by decide),
        show u2.readReg .rsi = UInt64.ofNat (bufEnd - 1) from hsi1,
        show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    have s3 := safe_store8 h64 (segs := segs) hbSt (j := 3) (by rw [kSt]; rfl) u2 f1s
      (by
        rw [hev2]
        exact hReg.inSeg (by rw [toNat_small (by omega)]; omega)
          (by rw [toNat_small (by omega)]; omega))
    let u3 : Core :=
      { u2 with memory := u2.memory.write .w8 ((SB.at_ .rsi).eval u2) (u2.readReg .rax) }
    have s4 := safe_movI h64 (segs := segs) hbSt (j := 4) (by rw [kSt]; rfl) u3 f1s
    let u4 := u3.setReg .r10 (UInt64.ofNat chunkBase)
    have s5 := rs_jump h64 (segs := segs) hbSt (j := 5)
      (by rw [kSt]; rfl) (by rw [kSt]) u4 f1s
    have hlimbs4 : limbsNat u4.memory w k0 = limbsNat core.memory w k0 := by
      refine limbsNat_congr (by omega) (fun y h1 h2 => ?_)
      change (cB.memory.write .w8 ((SB.at_ .rsi).eval u2) _).bytes y = core.memory.bytes y
      rw [hev2, write_bytes_apart]
      · exact congrFun hmB y
      · intro o ho heq
        have ho0 : o = 0 := by simp [Width.bytes] at ho; omega
        subst ho0
        have hEq := congrArg UInt64.toNat heq
        rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, toNat_small (by omega)] at hEq
        rcases hdisj with hd | hd <;> omega
    have hVlt : limbsNat u4.memory w k0 < 10 ^ (bufEnd - 1 - (bufEnd - need)) := by
      calc limbsNat u4.memory w k0 < 2 ^ (64 * k0) := limbsNat_lt _ _ _
        _ ≤ 10 ^ (20 * k0) := pow2_64_le_pow10_20 k0
        _ ≤ 10 ^ (bufEnd - 1 - (bufEnd - need)) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨mD, pos', cD, flD, houter, hp1, hp2, hsiD, hbxD, hspD⟩ :=
      render_safe_div_outer h64 hbase hReg hR w k0 bufEnd need hlo hhi hRB hBE hdisj
        (limbsNat u4.memory w k0) (r := k0) (pos := bufEnd - 1) (core := u4) (fl := f1s)
        rfl (by rw [hlimbs4]; exact hVpos) hk1 (Nat.le_refl _) (by omega) (by omega) hVlt
        hr8B hr9B rfl hbxB hsi1 hspB
    have o0 := safe_movR h64 (segs := segs) hbOut (j := 0) (by rw [kOut]; rfl) cD flD
    let d0 := cD.setReg .rdx (cD.readReg .rbx)
    obtain ⟨fo1, o1⟩ := safe_alu h64 (segs := segs) hbOut (j := 1)
      (by rw [kOut]; rfl) d0 flD
    let d1 := d0.writeReg .w64 .rdx (AluOp.sub.eval (d0.readReg .rdx) (d0.readReg .rsi))
    have o2 := safe_movI h64 (segs := segs) hbOut (j := 2) (by rw [kOut]; rfl) d1 fo1
    let d2 := d1.setReg .rdi 1
    have o3 := rs_call h64 (segs := segs) hbOut (j := 3) (by rw [kOut]; rfl) d2 fo1
      (fun o ho => by
        rw [show d2.readReg .rsp = UInt64.ofNat shellTop from hspD]
        exact hTopSub8 ho)
    let d3 : Core := { d2.setReg .rsp (d2.readReg .rsp - 8) with
      memory := d2.memory.write .w64 (d2.readReg .rsp - 8) (P.addr (base + RB.output) 4) }
    have hdx3 : (d3.readReg .rdx).toNat = bufEnd - pos' := by
      show (cD.readReg .rbx - cD.readReg .rsi).toNat = bufEnd - pos'
      rw [hbxD, hsiD,
        UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega),
        toNat_small (by omega), toNat_small (by omega)]
    have hbuf3 : ∀ i < (d3.readReg .rdx).toNat,
        ¬ HeaderAddr (d3.readReg .rsi + UInt64.ofNat i) := by
      intro i hi
      rw [hdx3] at hi
      change ¬ HeaderAddr (cD.readReg .rsi + UInt64.ofNat i)
      rw [hsiD, ← UInt64.ofNat_add]
      exact hReg.notHeader (by rw [toNat_small (by omega)]; omega)
    have hsp3 : d3.readReg .rsp = UInt64.ofNat shellTop - 8 := by
      show cD.readReg .rsp - 8 = _; rw [hspD]
    have hret3 : d3.memory.read64 (UInt64.ofNat shellTop - 8) =
        P.addr (base + RB.output) 4 := by
      have hspD2 : d2.readReg .rsp - 8 = UInt64.ofNat shellTop - 8 := by
        show cD.readReg .rsp - 8 = _; rw [hspD]
      change (d2.memory.write .w64 (d2.readReg .rsp - 8) _).read64 _ = _
      rw [hspD2]; exact write_read64_same _ _ _
    have hres : SafeRunResult P.image img segs
        ⟨cB, P.addr (base + RB.start) 0, flB⟩ siB t_img σB ∨ False :=
      safeRun_through_bytes hag
        ((((s0 ⟫ (s1 ⟫ (s2 ⟫ (s3 ⟫ (s4 ⟫ s5))))) ⟫ houter) ⟫ (o0 ⟫ (o1 ⟫ (o2 ⟫ o3)))))
        heqB hrB fun sW heqW _ _ hrW =>
          .inl (hh.write _
            (core := d3.withPerms noHeaderR (inSegsW segs)) (fl := fo1)
            (retAddr := P.addr (base + RB.output) 4) hsp3
            (by
              change (d3.memory.withPerms noHeaderR (inSegsW segs)).read64 _ = _
              unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret3)
            hbuf3 heqW hrW
            (fun {_ cR flR siR σR} _ _ _ heqR hrR => by
              have o4 := safe_movI h64 (segs := segs) hbOut (j := 4)
                (by rw [kOut]; rfl) cR flR
              have o5 := rs_jump h64 (segs := segs) hbOut (j := 5)
                (by rw [kOut]; rfl) (by rw [kOut]) (cR.setReg .rdi 0) flR
              have hres2 : SafeRunResult P.image img segs
                  ⟨cR, P.addr (base + RB.output) 4, flR⟩ siR t_img σR ∨ False :=
                safeRun_through_bytes hag (o4 ⟫ o5) heqR hrR fun sE heqE _ _ hrE =>
                  .inl (hh.exit heqE hrE)
              exact hres2.elim id False.elim))
    exact hres.elim id False.elim
  have hres : SafeRunResult P.image img segs
      ⟨core, P.addr (base + RB.room) 0, fl⟩ s_img t_img σ ∨ False := by
    by_cases habove : need ≤ E - cEnd
    · have hcA : Condition.holds .unsignedGe .w64 (c6.readReg .rax) (c6.readReg .rcx) = true := by
        rw [holds_unsignedGe, hax6, hcx6, toNat_small (by omega), toNat_small (by omega)]
        exact decide_eq_true habove
      obtain ⟨f7, e7⟩ := rs_cmpR h64 (segs := segs) hbRm (j := 7)
        (by rw [kRm]; rfl) (by rw [kRm]) c6 f6 hcA
      have e8 := safe_movI h64 (segs := segs) hbAb (j := 0) (by rw [kAb]; rfl) c6 f7
      let c7 := c6.setReg .rbx (UInt64.ofNat E)
      have e9 := rs_jump h64 (segs := segs) hbAb (j := 1)
        (by rw [kAb]; rfl) (by rw [kAb]) c7 f7
      exact safeRun_through_bytes hag (hpreRm ⟫ (e7 ⟫ (e8 ⟫ e9))) heq hr fun sS heqS _ _ hrS =>
        .inl (finishStart E (by omega) (Nat.le_refl _) (.inr (by omega))
          (by show c6.memory.bytes = core.memory.bytes; rw [h6mem])
          (by rw [readReg_withPerms]; exact h6r8)
          (by rw [readReg_withPerms]; exact h6r9)
          rfl
          (by rw [readReg_withPerms]; exact h6rsp)
          heqS hrS)
    · have hcA : Condition.holds .unsignedGe .w64 (c6.readReg .rax) (c6.readReg .rcx) = false := by
        rw [holds_unsignedGe, hax6, hcx6, toNat_small (by omega), toNat_small (by omega)]
        exact decide_eq_false habove
      obtain ⟨f7, e7⟩ := rs_cmpR h64 (segs := segs) hbRm (j := 7)
        (by rw [kRm]; rfl) (by rw [kRm]) c6 f6 hcA
      have b0 := safe_movR h64 (segs := segs) hbB0 (j := 0) (by rw [kB0]; rfl) c6 f7
      let d0 := c6.setReg .rax (c6.readReg .r8)
      have b1 := safe_movI h64 (segs := segs) hbB0 (j := 1) (by rw [kB0]; rfl) d0 f7
      let d1 := d0.setReg .rdx (UInt64.ofNat R)
      obtain ⟨fb2, b2⟩ := safe_alu h64 (segs := segs) hbB0 (j := 2)
        (by rw [kB0]; rfl) d1 f7
      let d2 := d1.writeReg .w64 .rax (AluOp.sub.eval (d1.readReg .rax) (d1.readReg .rdx))
      have haxD2 : d2.readReg .rax = UInt64.ofNat (w.toNat - R) := by
        show c6.readReg .r8 - UInt64.ofNat R = UInt64.ofNat (w.toNat - R)
        rw [h6keep .r8 (by decide) (by decide) (by decide), hr8]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _
            (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega)]; omega),
          toNat_small (by omega), toNat_small (by omega)]
      by_cases hbelow : need ≤ w.toNat - R
      · have hcB : Condition.holds .unsignedGe .w64 (d2.readReg .rax) (d2.readReg .rcx) = true := by
          rw [holds_unsignedGe, haxD2, show d2.readReg .rcx = UInt64.ofNat need from hcx6,
            toNat_small (by omega), toNat_small (by omega)]
          exact decide_eq_true hbelow
        obtain ⟨fb3, b3⟩ := rs_cmpR h64 (segs := segs) hbB0 (j := 3)
          (by rw [kB0]; rfl) (by rw [kB0]) d2 fb2 hcB
        have b4 := safe_movR h64 (segs := segs) hbBl (j := 0) (by rw [kBl]; rfl) d2 fb3
        let d3 := d2.setReg .rbx (d2.readReg .r8)
        have b5 := rs_jump h64 (segs := segs) hbBl (j := 1)
          (by rw [kBl]; rfl) (by rw [kBl]) d3 fb3
        exact safeRun_through_bytes hag (hpreRm ⟫ (e7 ⟫ (b0 ⟫ (b1 ⟫ (b2 ⟫ (b3 ⟫ (b4 ⟫ b5)))))))
          heq hr fun sS heqS _ _ hrS =>
            .inl (finishStart w.toNat (by omega) (by omega) (.inl (by omega))
              (by show c6.memory.bytes = core.memory.bytes; rw [h6mem])
              (by rw [readReg_withPerms]; exact h6r8)
              (by rw [readReg_withPerms]; exact h6r9)
              (by rw [readReg_withPerms]; show c6.readReg .r8 = _; rw [h6r8, UInt64.ofNat_toNat])
              (by rw [readReg_withPerms]; exact h6rsp)
              heqS hrS)
      · have hcB : Condition.holds .unsignedGe .w64
            (d2.readReg .rax) (d2.readReg .rcx) = false := by
          rw [holds_unsignedGe, haxD2, show d2.readReg .rcx = UInt64.ofNat need from hcx6,
            toNat_small (by omega), toNat_small (by omega)]
          exact decide_eq_false hbelow
        obtain ⟨fb3, b3⟩ := rs_cmpR h64 (segs := segs) hbB0 (j := 3)
          (by rw [kB0]; rfl) (by rw [kB0]) d2 fb2 hcB
        exact safeRun_through_bytes hag (hpreRm ⟫ (e7 ⟫ (b0 ⟫ (b1 ⟫ (b2 ⟫ b3)))))
          heq hr fun sH heqH _ _ hrH =>
            .inl (hh.heap heqH hrH)
  exact hres.elim id False.elim

include h64 hB hReg hTopSub8 hR in
theorem render_safe_read_nat_generic
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hh : RenderHooks P img segs t shellTop t_img)
    (hrsp : core.readReg .rsp = UInt64.ofNat shellTop)
    (heq : HeaderEquiv ⟨core, P.addr base 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img segs ⟨core, P.addr base 0, fl⟩ s_img t_img σ := by
  have ⟨hbase, htw, hte, htn, hth⟩ := hB
  have hRle := hReg.leEnd
  have hEend : E ≤ 2 ^ 47 := hReg.endLe
  let w := core.readReg .rdx
  have hb0 := rb_lt' hR (i := RB.big0) (by decide)
  have hb1 := rb_lt' hR (i := RB.big1) (by decide)
  have hb2 := rb_lt' hR (i := RB.big2) (by decide)
  have hb3 := rb_lt' hR (i := RB.big3) (by decide)
  have hb4 := rb_lt' hR (i := RB.big4) (by decide)
  have hb5 := rb_lt' hR (i := RB.big5) (by decide)
  have hb6 := rb_lt' hR (i := RB.big6) (by decide)
  have hb7 := rb_lt' hR (i := RB.big7) (by decide)
  have hb8 := rb_lt' hR (i := RB.big8) (by decide)
  have hb9 := rb_lt' hR (i := RB.big9) (by decide)
  have k0 := (hR.2 RB.big0 (by decide)).trans (render_big0 _ _ _ _)
  have k1 := (hR.2 RB.big1 (by decide)).trans (render_big1 _ _ _ _)
  have k2 := (hR.2 RB.big2 (by decide)).trans (render_big2 _ _ _ _)
  have k3 := (hR.2 RB.big3 (by decide)).trans (render_big3 _ _ _ _)
  have k4 := (hR.2 RB.big4 (by decide)).trans (render_big4 _ _ _ _)
  have k5 := (hR.2 RB.big5 (by decide)).trans (render_big5 _ _ _ _)
  have k6 := (hR.2 RB.big6 (by decide)).trans (render_big6 _ _ _ _)
  have k7 := (hR.2 RB.big7 (by decide)).trans (render_big7 _ _ _ _)
  have k8 := (hR.2 RB.big8 (by decide)).trans (render_big8 _ _ _ _)
  have k9 := (hR.2 RB.big9 (by decide)).trans (render_big9 _ _ _ _)
  have hres : SafeRunResult P.image img segs
      ⟨core, P.addr base 0, fl⟩ s_img t_img σ ∨ False := by
    have e0 := safe_movR h64 (segs := segs) hb0 (j := 0) (by rw [k0]; rfl) core fl
    let c0 := core.setReg .r8 w
    have e1 := safe_movI h64 (segs := segs) hb0 (j := 1) (by rw [k0]; rfl) c0 fl
    let c1 := c0.setReg .rax (UInt64.ofNat (R + 16))
    by_cases hlt0 : w.toNat < R + 16
    · have hc0 : Condition.holds .unsignedLt .w64 (c1.readReg .r8) (c1.readReg .rax) = true := by
        rw [holds_unsignedLt, show c1.readReg .r8 = w from rfl,
          show c1.readReg .rax = UInt64.ofNat (R + 16) from rfl, toNat_small (by omega)]
        exact decide_eq_true hlt0
      obtain ⟨f0, e2⟩ := rs_cmpR h64 (segs := segs) hb0 (j := 2)
        (by rw [k0]; rfl) (by rw [k0]) c1 fl hc0
      exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ e2)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (hh.notValue heq1 hr1)
    have hc0 : Condition.holds .unsignedLt .w64 (c1.readReg .r8) (c1.readReg .rax) = false := by
      rw [holds_unsignedLt, show c1.readReg .r8 = w from rfl,
        show c1.readReg .rax = UInt64.ofNat (R + 16) from rfl, toNat_small (by omega)]
      exact decide_eq_false hlt0
    obtain ⟨f0, e2⟩ := rs_cmpR h64 (segs := segs) hb0 (j := 2)
      (by rw [k0]; rfl) (by rw [k0]) c1 fl hc0
    have e3 := safe_movI h64 (segs := segs) hb1 (j := 0) (by rw [k1]; rfl) c1 f0
    let c2 := c1.setReg .rax (UInt64.ofNat (E - 24))
    by_cases hgt1 : E - 24 < w.toNat
    · have hc1 : Condition.holds .unsignedGt .w64 (c2.readReg .r8) (c2.readReg .rax) = true := by
        rw [holds_unsignedGt, show c2.readReg .r8 = w from rfl,
          show c2.readReg .rax = UInt64.ofNat (E - 24) from rfl, toNat_small (by omega)]
        exact decide_eq_true hgt1
      obtain ⟨f1, e4⟩ := rs_cmpR h64 (segs := segs) hb1 (j := 1)
        (by rw [k1]; rfl) (by rw [k1]) c2 f0 hc1
      exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ e4)))) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (hh.notValue heq1 hr1)
    have hc1 : Condition.holds .unsignedGt .w64 (c2.readReg .r8) (c2.readReg .rax) = false := by
      rw [holds_unsignedGt, show c2.readReg .r8 = w from rfl,
        show c2.readReg .rax = UInt64.ofNat (E - 24) from rfl, toNat_small (by omega)]
      exact decide_eq_false hgt1
    obtain ⟨f1, e4⟩ := rs_cmpR h64 (segs := segs) hb1 (j := 1)
      (by rw [k1]; rfl) (by rw [k1]) c2 f0 hc1
    have hwLo : R + 16 ≤ w.toNat := by omega
    have hwHi : w.toNat + 24 ≤ E := by omega
    have hwNH : ∀ d ≤ 24, ∀ o < 8, ¬ HeaderAddr (w + UInt64.ofNat d + UInt64.ofNat o) := by
      intro d hd o ho
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      exact hReg.notHeader (by rw [toNat_add_small _ _ (by omega)]; omega)
    have e5 := safe_load64 h64 (segs := segs) hb2 (j := 0) (by rw [k2]; rfl) c2 f1
      (fun o ho => by
        rw [c_eval_at c2 .r8 (by decide), show c2.readReg .r8 = w from rfl]
        exact hwNH 0 (by decide) o ho)
    let c3 := c2.setReg .rax (c2.memory.read64 ((SB.at_ .r8).eval c2))
    have e6 := safe_movR h64 (segs := segs) hb2 (j := 1) (by rw [k2]; rfl) c3 f1
    let c4 := c3.setReg .rcx (c3.readReg .rax)
    obtain ⟨f2, e7⟩ := safe_alu h64 (segs := segs) hb2 (j := 2) (by rw [k2]; rfl) c4 f1
    let c5 := c4.writeReg .w64 .rcx
      (AluOp.and.eval (c4.readReg .rcx) (signExtend32 (UInt32.ofNat 0xFF)))
    have hpre2 := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ e7))))))
    cases hne2 : Condition.holds .ne .w64 (c5.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) with
    | true =>
      obtain ⟨f3, e8⟩ := rs_cmpI h64 (segs := segs) hb2 (j := 3)
        (by rw [k2]; rfl) (by rw [k2]) c5 f2 hne2
      exact safeRun_through_bytes hag (hpre2 ⟫ e8) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (hh.notValue heq1 hr1)
    | false =>
      obtain ⟨f3, e8⟩ := rs_cmpI h64 (segs := segs) hb2 (j := 3)
        (by rw [k2]; rfl) (by rw [k2]) c5 f2 hne2
      have e9 := safe_movR h64 (segs := segs) hb3 (j := 0) (by rw [k3]; rfl) c5 f3
      let c6 := c5.setReg .rcx (c5.readReg .rax)
      obtain ⟨f4, e10⟩ := safe_shr h64 (segs := segs) hb3 (j := 1)
        (by rw [k3]; rfl) c6 f3
      let c7 := c6.setReg .rcx
        ⟨(ShiftOp.shr.apply .w64 (c6.readReg .rcx)
          (shiftCount .w64 (UInt64.ofNat 16))).setWidth 64⟩
      obtain ⟨f5, e11⟩ := safe_alu h64 (segs := segs) hb3 (j := 2)
        (by rw [k3]; rfl) c7 f4
      let c8 := c7.writeReg .w64 .rcx
        (AluOp.and.eval (c7.readReg .rcx) (signExtend32 (UInt32.ofNat 0xFFFF)))
      have hpre3 := hpre2 ⟫ (e8 ⟫ (e9 ⟫ (e10 ⟫ e11)))
      cases hne3 : Condition.holds .ne .w64 (c8.readReg .rcx)
          (signExtend32 (UInt32.ofNat X86.ELFRodata.tagLimbArray)) with
      | true =>
        obtain ⟨f6, e12⟩ := rs_cmpI h64 (segs := segs) hb3 (j := 3)
          (by rw [k3]; rfl) (by rw [k3]) c8 f5 hne3
        exact safeRun_through_bytes hag (hpre3 ⟫ e12) heq hr fun s1 heq1 _ _ hr1 =>
          .inl (hh.notValue heq1 hr1)
      | false =>
        obtain ⟨f6, e12⟩ := rs_cmpI h64 (segs := segs) hb3 (j := 3)
          (by rw [k3]; rfl) (by rw [k3]) c8 f5 hne3
        have e13 := safe_load64 h64 (segs := segs) hb4 (j := 0) (by rw [k4]; rfl) c8 f6
          (fun o ho => by
            rw [c_eval_at c8 .r8 (by decide), show c8.readReg .r8 = w from rfl]
            exact hwNH 8 (by decide) o ho)
        let c9 := c8.setReg .r9 (c8.memory.read64 ((SB.at_ .r8 8).eval c8))
        have e14 := safe_load64 h64 (segs := segs) hb4 (j := 1) (by rw [k4]; rfl) c9 f6
          (fun o ho => by
            rw [c_eval_at c9 .r8 (by decide), show c9.readReg .r8 = w from rfl]
            exact hwNH 16 (by decide) o ho)
        let c10 := c9.setReg .rax (c9.memory.read64 ((SB.at_ .r8 16).eval c9))
        have hpre4 := hpre3 ⟫ (e12 ⟫ (e13 ⟫ e14))
        cases hgt4 : Condition.holds .unsignedGt .w64 (c10.readReg .r9) (c10.readReg .rax) with
        | true =>
          obtain ⟨f7, e15⟩ := rs_cmpR h64 (segs := segs) hb4 (j := 2)
            (by rw [k4]; rfl) (by rw [k4]) c10 f6 hgt4
          exact safeRun_through_bytes hag (hpre4 ⟫ e15) heq hr fun s1 heq1 _ _ hr1 =>
            .inl (hh.notValue heq1 hr1)
        | false =>
          obtain ⟨f7, e15⟩ := rs_cmpR h64 (segs := segs) hb4 (j := 2)
            (by rw [k4]; rfl) (by rw [k4]) c10 f6 hgt4
          have e16 := safe_movI h64 (segs := segs) hb5 (j := 0)
            (by rw [k5]; rfl) c10 f7
          let c11 := c10.setReg .rax (UInt64.ofNat (E - 24))
          obtain ⟨f8, e17⟩ := safe_alu h64 (segs := segs) hb5 (j := 1)
            (by rw [k5]; rfl) c11 f7
          let c12 := c11.writeReg .w64 .rax (AluOp.sub.eval (c11.readReg .rax) (c11.readReg .r8))
          obtain ⟨f9, e18⟩ := safe_shr h64 (segs := segs) hb5 (j := 2)
            (by rw [k5]; rfl) c12 f8
          obtain ⟨c13, hc13⟩ : ∃ x : Core, x = c12.setReg .rax
            ⟨(ShiftOp.shr.apply .w64 (c12.readReg .rax)
              (shiftCount .w64 (UInt64.ofNat 3))).setWidth 64⟩ := ⟨_, rfl⟩
          rw [← hc13] at e18
          have hpre5 := hpre4 ⟫ (e15 ⟫ (e16 ⟫ (e17 ⟫ e18)))
          have hc13_r8 : c13.readReg .r8 = w := by rw [hc13]; rfl
          have hc13_rsp : c13.readReg .rsp = UInt64.ofNat shellTop := by
            rw [hc13]; exact hrsp
          have hax13 : (c13.readReg .rax).toNat = (E - 24 - w.toNat) / 8 := by
            rw [hc13]
            show (⟨(ShiftOp.shr.apply .w64 (UInt64.ofNat (E - 24) - w)
              (shiftCount .w64 (UInt64.ofNat 3))).setWidth 64⟩ : Word).toNat = _
            rw [shr_toNat _ _ (by decide),
              UInt64.toNat_sub_of_le _ _
                (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega)]; omega),
              toNat_small (by omega)]
          let k0 := (c13.readReg .r9).toNat
          by_cases hgt5 : (E - 24 - w.toNat) / 8 < k0
          · have hc5 : Condition.holds .unsignedGt .w64
                (c13.readReg .r9) (c13.readReg .rax) = true := by
              rw [holds_unsignedGt, hax13]; exact decide_eq_true hgt5
            obtain ⟨f10, e19⟩ := rs_cmpR h64 (segs := segs) hb5 (j := 3)
              (by rw [k5]; rfl) (by rw [k5]) c13 f9 hc5
            exact safeRun_through_bytes hag (hpre5 ⟫ e19) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (hh.notValue heq1 hr1)
          have hc5 : Condition.holds .unsignedGt .w64
              (c13.readReg .r9) (c13.readReg .rax) = false := by
            rw [holds_unsignedGt, hax13]; exact decide_eq_false hgt5
          obtain ⟨f10, e19⟩ := rs_cmpR h64 (segs := segs) hb5 (j := 3)
            (by rw [k5]; rfl) (by rw [k5]) c13 f9 hc5
          have hk0Hi : w.toNat + 24 + 8 * k0 ≤ E := by omega
          have hr9_13 : c13.readReg .r9 = UInt64.ofNat k0 := UInt64.ofNat_toNat.symm
          by_cases hk0z : k0 = 0
          · have hc6 : Condition.holds .eq .w64 (c13.readReg .r9)
                (signExtend32 (UInt32.ofNat 0)) = true := by rw [hr9_13, hk0z]; decide
            obtain ⟨f11, e20⟩ := rs_cmpI h64 (segs := segs) hb6 (j := 0)
              (by rw [k6]; rfl) (by rw [k6]) c13 f10 hc6
            exact safeRun_through_bytes hag (hpre5 ⟫ (e19 ⟫ e20)) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (hh.notValue heq1 hr1)
          have hc6 : Condition.holds .eq .w64 (c13.readReg .r9)
              (signExtend32 (UInt32.ofNat 0)) = false := by
            rw [hr9_13, show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_eq]
            simp only [beq_eq_false_iff_ne]
            intro h0; have := congrArg UInt64.toNat h0
            rw [toNat_small (by omega), show (0 : Word).toNat = 0 from rfl] at this; omega
          obtain ⟨f11, e20⟩ := rs_cmpI h64 (segs := segs) hb6 (j := 0)
            (by rw [k6]; rfl) (by rw [k6]) c13 f10 hc6
          by_cases hk01 : k0 = 1
          · have hc7 : Condition.holds .eq .w64 (c13.readReg .r9)
                (signExtend32 (UInt32.ofNat 1)) = true := by rw [hr9_13, hk01]; decide
            obtain ⟨f12, e21⟩ := rs_cmpI h64 (segs := segs) hb7 (j := 0)
              (by rw [k7]; rfl) (by rw [k7]) c13 f11 hc7
            have hev24 : (SB.at_ .r8 24).eval c13 = w + UInt64.ofNat 24 := by
              rw [c_eval_at c13 .r8 (d := 24) (by decide), hc13_r8]
            have e22 := safe_load64 h64 (segs := segs) hb8 (j := 0) (by rw [k8]; rfl)
              c13 f12 (fun o ho => by rw [hev24]; exact hwNH 24 (by decide) o ho)
            let c14 := c13.setReg .rax (c13.memory.read64 ((SB.at_ .r8 24).eval c13))
            cases hge8 : Condition.holds .signedGe .w64 (c14.readReg .rax)
                (signExtend32 (UInt32.ofNat 0)) with
            | true =>
              obtain ⟨f13, e23⟩ := rs_cmpI h64 (segs := segs) hb8 (j := 1)
                (by rw [k8]; rfl) (by rw [k8]) c14 f12 hge8
              exact safeRun_through_bytes hag (hpre5 ⟫ (e19 ⟫ (e20 ⟫ (e21 ⟫ (e22 ⟫ e23)))))
                heq hr fun s1 heq1 _ _ hr1 =>
                  .inl (hh.notValue heq1 hr1)
            | false =>
              obtain ⟨f13, e23⟩ := rs_cmpI h64 (segs := segs) hb8 (j := 1)
                (by rw [k8]; rfl) (by rw [k8]) c14 f12 hge8
              have haxNe0 : (c14.readReg .rax).toNat ≠ 0 := by
                intro h0
                have hax0 : c14.readReg .rax = 0 := UInt64.toNat_inj.mp h0
                rw [hax0] at hge8; exact absurd hge8 (by decide)
              have hVpos : 1 ≤ limbsNat c14.memory w k0 :=
                limbsNat_pos_of_top (by omega) (by
                  rw [hk01]
                  show (c13.memory.read64 (w + UInt64.ofNat 24)).toNat ≠ 0
                  rw [← hev24]; exact haxNe0)
              have hVposW : 1 ≤ limbsNat
                  (c14.withPerms noHeaderR (inSegsW segs)).memory w k0 := by
                rw [limbsNat_congr
                  (m₁ := (c14.withPerms noHeaderR (inSegsW segs)).memory)
                  (m₂ := c14.memory) (w := w) (k := k0) (by omega) (fun _ _ _ => rfl)]
                exact hVpos
              exact safeRun_through_bytes hag (hpre5 ⟫ (e19 ⟫ (e20 ⟫ (e21 ⟫ (e22 ⟫ e23)))))
                heq hr fun sR heqR _ _ hrR =>
                  .inl (render_safe_big h64 hB hReg hTopSub8 hR hag hh (w := w) (k0 := k0)
                    (by rw [readReg_withPerms]; exact hc13_r8)
                    (by rw [readReg_withPerms]; exact hr9_13)
                    (by rw [readReg_withPerms]; exact hc13_rsp)
                    hwLo hk0Hi (by omega) hVposW heqR hrR)
          · have hc7 : Condition.holds .eq .w64 (c13.readReg .r9)
                (signExtend32 (UInt32.ofNat 1)) = false := by
              rw [hr9_13, c_signExtend32_ofNat (by decide), Cells.holds_eq]
              simp only [beq_eq_false_iff_ne]
              intro h1; have := congrArg UInt64.toNat h1
              rw [toNat_small (by omega), toNat_small (by decide)] at this; omega
            obtain ⟨f12, e21⟩ := rs_cmpI h64 (segs := segs) hb7 (j := 0)
              (by rw [k7]; rfl) (by rw [k7]) c13 f11 hc7
            have hev9 : (CB.atIdx .r8 16 .r9 .eight).eval c13 =
                w + UInt64.ofNat (24 + 8 * (k0 - 1)) := by
              rw [eval_idx8 c13 .r8 16 .r9 (by decide)]; dsimp only [IndexReg.gpr]
              rw [hc13_r8, hr9_13, addr_limb_eq w 16 k0 (by omega)]
              congr 1; congr 1; omega
            have e22 := safe_load64 h64 (segs := segs) hb9 (j := 0) (by rw [k9]; rfl)
              c13 f12 (fun o ho => by
                rw [hev9, UInt64.add_assoc, ← UInt64.ofNat_add]
                exact hReg.notHeader (by rw [toNat_add_small _ _ (by omega)]; omega))
            let c14 := c13.setReg .rax (c13.memory.read64 ((CB.atIdx .r8 16 .r9 .eight).eval c13))
            by_cases htop0 : c14.readReg .rax = 0
            · obtain ⟨f13, e23⟩ := rs_ifNz h64 (segs := segs) hb9 (j := 1)
                (by rw [k9]; rfl) (by rw [k9]) c14 f12 (taken := false) (by rw [htop0]; rfl)
              exact safeRun_through_bytes hag (hpre5 ⟫ (e19 ⟫ (e20 ⟫ (e21 ⟫ (e22 ⟫ e23)))))
                heq hr fun s1 heq1 _ _ hr1 =>
                  .inl (hh.notValue heq1 hr1)
            · obtain ⟨f13, e23⟩ := rs_ifNz h64 (segs := segs) hb9 (j := 1)
                (by rw [k9]; rfl) (by rw [k9]) c14 f12 (taken := true) (by simpa using htop0)
              have hVpos : 1 ≤ limbsNat c14.memory w k0 :=
                limbsNat_pos_of_top (by omega) (by
                  intro h0; apply htop0; apply UInt64.toNat_inj.mp
                  show (c13.memory.read64 ((CB.atIdx .r8 16 .r9 .eight).eval c13)).toNat =
                    (0 : Word).toNat
                  rw [hev9, show (0 : Word).toNat = 0 from rfl]; exact h0)
              have hVposW : 1 ≤ limbsNat
                  (c14.withPerms noHeaderR (inSegsW segs)).memory w k0 := by
                rw [limbsNat_congr
                  (m₁ := (c14.withPerms noHeaderR (inSegsW segs)).memory)
                  (m₂ := c14.memory) (w := w) (k := k0) (by omega) (fun _ _ _ => rfl)]
                exact hVpos
              exact safeRun_through_bytes hag (hpre5 ⟫ (e19 ⟫ (e20 ⟫ (e21 ⟫ (e22 ⟫ e23)))))
                heq hr fun sR heqR _ _ hrR =>
                  .inl (render_safe_big h64 hB hReg hTopSub8 hR hag hh (w := w) (k0 := k0)
                    (by rw [readReg_withPerms]; exact hc13_r8)
                    (by rw [readReg_withPerms]; exact hr9_13)
                    (by rw [readReg_withPerms]; exact hc13_rsp)
                    hwLo hk0Hi (by omega) hVposW heqR hrR)
  exact hres.elim id False.elim

end BigRenderGeneric

section GenericRender
variable {P : ShellAt} {s : Spec} (hE : ExeAt P s) (h64 : 64 ≤ P.origin)

section BigRender
variable (hR : RenderAt P B.render0 cellsTargets s.layout.regionStart (regionEnd s.layout))

include hE h64 hR in
theorem render_safe_read_nat_and_render (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (heq : HeaderEquiv ⟨core, P.addr B.render0 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr B.render0 0, fl⟩ s_img t_img σ :=
  render_safe_read_nat_generic h64 ⟨by decide, by decide, by decide, by decide, by decide⟩
    (RenderRegion.ofExeAt hE) (fun ho => exe_shellTop_sub8_inStack hE ho) hR hag
    { write := fun k _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
        exe_safe_write_loop hE h64 hag k h1 h2 h3 h4 h5 h6
      exit := fun h1 h2 => exe_safe_exit hE h64 hag h1 h2
      notValue := fun h1 h2 => exe_safe_report hE h64 hdata64 hdataFit .notValue hag h1 h2
      heap := fun h1 h2 => exe_safe_report hE h64 hdata64 hdataFit .heap hag h1 h2 }
    hrsp heq hr

/-! ## Section 4: Master Result-Dispatch Theorem (Block 12) -/

include hE h64 hR in
theorem exe_safe_result_path (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    (hb12_nat : s.result = .nat → blockAt P.prog 12 =
      ⟨#[mR .rax .rdx, mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))],
        cmpI .rcx 0 .eq 77 13⟩)
    (hb12_enum : ∀ n, s.result = .enum n → blockAt P.prog 12 =
      ⟨#[mR .rax .rdx, mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))],
        cmpI .rcx 0 .eq 45 13⟩)
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (heq : HeaderEquiv ⟨core, P.addr 12 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 12 0, fl⟩ s_img t_img σ := by
  have hb12 := hE.lt (b := 12) (by decide)
  have hb13lt := hE.lt (b := 13) (by decide)
  have hb13 : blockAt P.prog 13 = blockAt (X86.Exe.shell s) 13 :=
    hE.block 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres : SafeRunResult P.image img s.layout.segments
      ⟨core, P.addr 12 0, fl⟩ s_img t_img σ ∨ False := by
    cases hkind : s.result with
    | nat =>
      have k12 := hb12_nat hkind
      have e0 := safe_movR h64 (segs := s.layout.segments) hb12 (j := 0) (d := .rax) (s := .rdx)
        (by rw [k12]; rfl) core fl
      let c0 := core.setReg .rax (core.readReg .rdx)
      have e1 := safe_movR h64 (segs := s.layout.segments) hb12 (j := 1) (d := .rcx) (s := .rdx)
        (by rw [k12]; rfl) c0 fl
      let c1 := c0.setReg .rcx (c0.readReg .rdx)
      obtain ⟨f2, e2⟩ := safe_alu h64 (segs := s.layout.segments) hb12 (j := 2)
        (by rw [k12]; rfl) c1 fl
      let c2 := c1.writeReg .w32 .rcx
        (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
      cases hcond : Condition.holds .eq .w64 (c2.readReg .rcx)
          (signExtend32 (UInt32.ofNat 0)) with
      | true =>
        obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) hb12 (j := 3)
          (by rw [k12]; rfl) (by rw [k12]) c2 f2 hcond
        exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) heq hr fun s1 heq1 _ _ hr1 =>
          .inl (render_safe_read_nat_and_render hE h64 hR hdata64 hdataFit hag hrsp heq1 hr1)
      | false =>
        obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) hb12 (j := 3)
          (by rw [k12]; rfl) (by rw [k12]) c2 f2 hcond
        have k13 := hb13.trans (Plain.PB.block_tag_nat s hkind)
        obtain ⟨f4, e4⟩ := safe_shr h64 (segs := s.layout.segments) hb13lt (j := 0)
          (by rw [k13]; rfl) c2 f3
        let c3 := c2.setReg .rax
          ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
        have e5 := safe_jump h64 (segs := s.layout.segments) hb13lt (j := 1)
          (by rw [k13]; rfl) (by rw [k13]) c3 f4
        exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))) heq hr
          fun s1 heq1 _ _ hr1 => .inl (exe_safe_render hE h64 hag hrbp hrsp heq1 hr1)
    | enum n =>
      have k12 := hb12_enum n hkind
      have e0 := safe_movR h64 (segs := s.layout.segments) hb12 (j := 0) (d := .rax) (s := .rdx)
        (by rw [k12]; rfl) core fl
      let c0 := core.setReg .rax (core.readReg .rdx)
      have e1 := safe_movR h64 (segs := s.layout.segments) hb12 (j := 1) (d := .rcx) (s := .rdx)
        (by rw [k12]; rfl) c0 fl
      let c1 := c0.setReg .rcx (c0.readReg .rdx)
      obtain ⟨f2, e2⟩ := safe_alu h64 (segs := s.layout.segments) hb12 (j := 2)
        (by rw [k12]; rfl) c1 fl
      let c2 := c1.writeReg .w32 .rcx
        (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
      cases hcond : Condition.holds .eq .w64 (c2.readReg .rcx)
          (signExtend32 (UInt32.ofNat 0)) with
      | true =>
        obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) hb12 (j := 3)
          (by rw [k12]; rfl) (by rw [k12]) c2 f2 hcond
        exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) heq hr fun s1 heq1 _ _ hr1 =>
          .inl (exe_safe_report hE h64 hdata64 hdataFit .notValue hag heq1 hr1)
      | false =>
        obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) hb12 (j := 3)
          (by rw [k12]; rfl) (by rw [k12]) c2 f2 hcond
        have k13 := hb13.trans (Plain.PB.block_tag_enum s n hkind)
        obtain ⟨f4, e4⟩ := safe_shr h64 (segs := s.layout.segments) hb13lt (j := 0)
          (by rw [k13]; rfl) c2 f3
        let c3 := c2.setReg .rax
          ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
        cases hge : Condition.holds .unsignedGe .w64 (c3.readReg .rax)
            (signExtend32 (UInt32.ofNat n)) with
        | true =>
          obtain ⟨f5, e5⟩ := safe_cmpI h64 (segs := s.layout.segments) hb13lt (j := 1)
            (by rw [k13]; rfl) (by rw [k13]) c3 f4 hge
          exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))) heq hr
            fun s1 heq1 _ _ hr1 =>
              .inl (exe_safe_report hE h64 hdata64 hdataFit .notValue hag heq1 hr1)
        | false =>
          obtain ⟨f5, e5⟩ := safe_cmpI h64 (segs := s.layout.segments) hb13lt (j := 1)
            (by rw [k13]; rfl) (by rw [k13]) c3 f4 hge
          exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))) heq hr
            fun s1 heq1 _ _ hr1 => .inl (exe_safe_render hE h64 hag hrbp hrsp heq1 hr1)
  exact hres.elim id False.elim

end BigRender
end GenericRender

theorem c_data_fit {input : X86.Exe.Input} (ce : Cells.Certified input) :
    (cellsSpec ce).data +
      (X86.Exe.dataBytes (cellsSpec ce).arity (cellsSpec ce).data).size < 2 ^ 64 := by
  have ff := cellsFileFacts ce
  have hfit := cells_file_fit ce
  have hsz := tableOffset_ge input.arity (fileBase + ce.plan.placement.dataOffset)
  have hds := dataBytes_size input.arity (fileBase + ce.plan.placement.dataOffset)
  have hfileEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.bytes.size := by
    have := ff.dataEnd; have := ff.size
    have hsh : ce.plan.placement.shellOffset + ce.plan.placement.shellSize =
        ce.plan.placement.fileSize := rfl
    omega
  have := ff.data.1
  dsimp only [cellsSpec]
  omega

/-- Safe simulation from `B.result` (block 12) for any checked cells executable `ce`. -/
theorem c_safe_result_path {input : X86.Exe.Input} (ce : Cells.Certified input)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heq : HeaderEquiv ⟨core, (cellsAt ce).addr 12 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (cSegs input) ⟨core, (cellsAt ce).addr 12 0, fl⟩ s_img t_img σ :=
  exe_safe_result_path (cellsExeAt ce) (c_origin_ge64 ce) (cells_renderAt ce)
    (c_data_ge64 ce) (c_data_fit ce)
    (fun h => by rw [cellsAt_prog]; exact CBk.block_result_nat (cellsSpec ce) h)
    (fun n h => by rw [cellsAt_prog]; exact CBk.block_result_enum (cellsSpec ce) n h)
    hag hrbp hrsp heq hr

end IxCC.Exe.Cells
