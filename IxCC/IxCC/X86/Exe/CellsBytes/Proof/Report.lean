import IxCC.X86.Exe.CellsBytes.Proof.Blocks
import IxCC.X86.Exe.Cells.Proof.GlueModel

/-! # Counted-cells standard-input shell: reporting, result dispatch, and big-`Nat` rendering

Proves the exit-bound and result-rendering paths of `CellsBytes.shell`:
- `cb_message_slice`, `cb_exit_path`, `cb_write_loop`, `cb_report_path`, `cb_fail_path`;
- `cb_result_path` (blocks 12–16: odd words rendered via the 63-bit path, even words at `.enum`
  reported as `notValue`, even words at `.nat` entering `B.render0`);
- `cb_output_big` (block `B.render0 + Cells.RB.output`);
- `cb_render_arms` (reusing `Cells.readNat_run` and `Cells.renderBig_run` on `cbRenderAt`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.CellsBytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (WriteSeq writeSeq_nil PrintsResult renderPlain natDecimal
  natDecimal_eq_step natDecimal_lt_ten natDecimal_length_le plainResultOk)
open IxCC.X86.Exe.Bytes (failMessage ReportsMsg byte_message_end_le
  byte_messageAt_fst byte_dataBytes_message)
open IxCC.X86.Exe.Cells (ShellAt RenderAt FileIn readNat_run renderBig_run obs_nat canonical_ge)

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

private theorem toNat_add_small (a : Word) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + UInt64.ofNat k).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, toNat_small (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- Rewrites block `b` (`b < 49, b ≠ 12`) of `cbAt ce` to `Bytes.shell`'s block and then to `l`. -/
local macro "cbb " ce:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [cbAt_prog, cb_block_bytes (cbSpec $ce) (b := $b) (by decide) (by decide), $l:term]; try rfl))

private theorem cb_lt49 {input : X86.Exe.Input} (ce : Certified input) {b : Nat} (hb : b < 49) :
    b < (cbAt ce).prog.blocks.size := by
  rw [cbAt_size]; omega

private theorem cb_holds_eq (a b : Word) :
    Condition.holds .eq .w64 a b = (a == b) := by
  simp [Condition.holds]

private theorem cb_holds_unsignedGt (a b : Word) :
    Condition.holds .unsignedGt .w64 a b = decide (b.toNat < a.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

private theorem cb_holds_unsignedGe (a b : Word) :
    Condition.holds .unsignedGe .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp [Condition.holds, UInt64.le_iff_toNat_le]

private theorem write8_slice_cons {mem : Memory} {pos : Word} {rest : List UInt8} {b : Word}
    (hpos : pos.toNat ≥ 1) (hhi : pos.toNat + rest.length < 2 ^ 64)
    (hslice : slice mem pos rest.length = rest) :
    slice (mem.write .w8 (pos - 1) b) (pos - 1) (rest.length + 1) =
      UInt8.ofNat b.toNat :: rest := by
  have hsub : (pos - 1).toNat = pos.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hpos)]
    rfl
  apply List.ext_getElem
  · simp [slice_length]
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      show (mem.writeLittle (pos - 1) b 1).bytes (pos - 1 + UInt64.ofNat 0) = UInt8.ofNat b.toNat
      rw [Memory.writeLittle_bytes _ _ _ (by decide) (by decide), byte_of]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hne : pos - 1 + UInt64.ofNat (i' + 1) ≠ pos - 1 := by
        intro heq
        have h1' := congrArg UInt64.toNat heq
        rw [toNat_add_small _ (i' + 1) (by rw [slice_length] at h1; omega), hsub] at h1'
        omega
      have hne' : ∀ j < Width.w8.bytes, pos - 1 + UInt64.ofNat (i' + 1) ≠ (pos - 1) + UInt64.ofNat j := by
        intro j hj
        have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
        subst hj0
        simpa using hne
      rw [write_bytes_apart hne']
      have haddr : pos - 1 + UInt64.ofNat (i' + 1) = pos + UInt64.ofNat i' := by
        apply UInt64.toNat_inj.mp
        rw [toNat_add_small _ (i' + 1) (by rw [slice_length] at h1; omega),
            toNat_add_small _ i' (by rw [slice_length] at h1; omega), hsub]
        omega
      rw [haddr]
      have hget := congrArg (fun l => l[i']?) hslice
      have hi' : i' < rest.length := by rw [slice_length] at h1; omega
      simp only [slice, List.getElem?_map, List.getElem?_range, hi',
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at hget
      exact hget

section
variable {input : X86.Exe.Input} (ce : Certified input)
include ce

/-! ## Message slices in `dataBytes` -/

theorem cb_message_slice (m : Bytes.Message) {mem : Memory} (hfile : FileIn (cbAt ce) mem) :
    slice mem (UInt64.ofNat (Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).1)
      (Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).2 =
      m.text.toUTF8.toList := by
  have ff := cbFileFacts ce
  obtain ⟨hdsize, hdata⟩ := ff.data
  have hsize := ff.size
  have hde := ff.dataEnd
  have hfs : ce.plan.placement.fileSize = ce.plan.placement.shellOffset + ce.plan.placement.shellSize := rfl
  have hend := byte_message_end_le (fileBase + ce.plan.placement.dataOffset) m
  have hP := byte_messageAt_fst (fileBase + ce.plan.placement.dataOffset) m
  have hlen : (Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).2 = m.text.utf8ByteSize := rfl
  apply List.ext_getElem
  · rw [slice_length, text_length, hlen]
  · intro i h1 _
    have hi : i < m.text.utf8ByteSize := by rw [slice_length, hlen] at h1; exact h1
    have hlt : (Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).1 -
        (fileBase + ce.plan.placement.dataOffset) + i < ce.plan.placement.dataSize := by
      rw [← hdsize]; omega
    have hidx := hdata _ hlt
    rw [byte_dataBytes_message _ m hi] at hidx
    simp only [slice, List.getElem_map, List.getElem_range]
    rw [← UInt64.ofNat_add,
      show (Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).1 + i =
        fileBase + (ce.plan.placement.dataOffset +
          ((Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).1 -
            (fileBase + ce.plan.placement.dataOffset) + i)) by omega]
    rw [hfile _ (by rw [cbAt_image]; omega), cbAt_image, getElem!_of_getElem? hidx]

theorem cb_message_length_lt (m : Bytes.Message) :
    (Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).2 < 2 ^ 64 := by
  have ff := cbFileFacts ce
  have h1 := byte_message_end_le (fileBase + ce.plan.placement.dataOffset) m
  rw [ff.data.1] at h1
  have := ff.dataEnd; have := ff.size; have := cb_file_fit ce
  have hfs : ce.plan.placement.fileSize = ce.plan.placement.shellOffset + ce.plan.placement.shellSize := rfl
  omega

/-! ## `exit` (block 17) -/

theorem cb_exit_path {s : ByteEval.State} (hrip : s.rip = (cbAt ce).addr 17 0)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n s σ) :
    σ <+: [.exit (s.core.readReg .rdi)] := by
  have e1 := ShellAt.step_movI (P := cbAt ce) (b := 17) (j := 0) (cb_lt49 ce (by decide))
    (r := .rax) (v := 60) (by cbb ce 17 Bytes.BBk.block_exit) s.core s.flags
  have e1' : ByteEval.step ce.bytes fetchBase s =
      .ok ⟨s.core.setReg .rax (UInt64.ofNat 60), (cbAt ce).addr 17 1, s.flags⟩ := by
    rw [show s = ⟨s.core, (cbAt ce).addr 17 0, s.flags⟩ from by rw [← hrip]]; exact e1
  rcases TraceN.through (run_one e1') ht with rfl | ⟨-, ht'⟩
  · exact List.nil_prefix
  · obtain ⟨hd, hb, -⟩ := ShellAt.syscall_at (P := cbAt ce) (b := 17) (j := 1) (cb_lt49 ce (by decide))
      (by cbb ce 17 Bytes.BBk.block_exit)
      (s := ⟨s.core.setReg .rax (UInt64.ofNat 60), (cbAt ce).addr 17 1, s.flags⟩) rfl
    exact TraceN.exit (s := ⟨s.core.setReg .rax (UInt64.ofNat 60), (cbAt ce).addr 17 1, s.flags⟩) hd hb rfl ht'

/-! ## Generic `write` loop (blocks 18–22, 48) -/

private theorem cb_writeErr_path {s : ByteEval.State} (hrip : s.rip = (cbAt ce).addr 22 0)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n s σ) :
    σ <+: [.exit (UInt64.ofNat writeFailed)] := by
  have e1 := ShellAt.step_movI (P := cbAt ce) (b := 22) (j := 0) (cb_lt49 ce (by decide))
    (r := .rdi) (v := writeFailed) (by cbb ce 22 Bytes.BBk.block_writeErr) s.core s.flags
  have e1' : ByteEval.step ce.bytes fetchBase s =
      .ok ⟨s.core.setReg .rdi (UInt64.ofNat writeFailed), (cbAt ce).addr 22 1, s.flags⟩ := by
    rw [show s = ⟨s.core, (cbAt ce).addr 22 0, s.flags⟩ from by rw [← hrip]]; exact e1
  have e2 := ShellAt.step_jump (P := cbAt ce) (b := 22) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 17)
    (by cbb ce 22 Bytes.BBk.block_writeErr)
    (s := ⟨s.core.setReg .rdi (UInt64.ofNat writeFailed), (cbAt ce).addr 22 1, s.flags⟩)
    (by cbb ce 22 Bytes.BBk.block_writeErr)
  rcases TraceN.through (run_comp (run_one e1') (run_one e2)) ht with rfl | ⟨-, ht'⟩
  · exact List.nil_prefix
  · exact cb_exit_path ce (s := ⟨s.core.setReg .rdi (UInt64.ofNat writeFailed), (cbAt ce).addr 17 0, s.flags⟩) rfl ht'

theorem cb_write_loop : ∀ (n : Nat) {fd : Word} {status : Nat} {retAddr : Word}
    {rest : List UInt8} {s : ByteEval.State} {σ : List Sys},
    s.rip = (cbAt ce).addr 18 0 →
    s.core.readReg .rdi = fd →
    (s.core.readReg .rdx).toNat = rest.length →
    slice s.core.memory (s.core.readReg .rsi) rest.length = rest →
    s.core.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 →
    s.core.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr →
    (∀ (c' : Core) (fl' : ByteEval.Flags) (n' : Nat) (σ' : List Sys),
      n' ≤ n →
      c'.memory = s.core.memory →
      c'.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      c'.readReg .r15 = s.core.readReg .r15 →
      TraceN ce.bytes n' ⟨c', retAddr, fl'⟩ σ' →
      σ' <+: [.exit (UInt64.ofNat status)]) →
    TraceN ce.bytes n s σ →
    ∃ ok full, WriteSeq fd status rest ok full ∧ σ <+: full := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fd status retAddr rest s σ hrip hdi hdx hbytes hrsp hret hcont ht
    have hL := cbLayout_numbers ce
    have htop8 : (UInt64.ofNat input.layout.shellTop - 8) + 8 = UInt64.ofNat input.layout.shellTop := by
      have hd : dataBase = 268435456 := rfl
      have hge : 8 ≤ input.layout.shellTop := by omega
      have hlt : input.layout.shellTop < 2 ^ 64 := by omega
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le]
      · rw [toNat_small hlt, show (8 : Word).toNat = 8 from rfl]
        rw [Nat.sub_add_cancel hge]; exact Nat.mod_eq_of_lt hlt
      · rw [UInt64.le_iff_toNat_le, toNat_small hlt, show (8 : Word).toNat = 8 from rfl]; omega
    by_cases hemp : rest = []
    · subst hemp
      have hdx0 : s.core.readReg .rdx = 0 := UInt64.toNat_inj.mp hdx
      have h0 : Condition.holds .eq .w64 (s.core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
        rw [hdx0]; decide
      obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 18) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 18 Bytes.BBk.block_write) (by cbb ce 18 Bytes.BBk.block_write) s.core s.flags h0
      have e1' : ByteEval.run ce.bytes fetchBase 2 s = .ok ⟨s.core, (cbAt ce).addr 21 0, f1⟩ := by
        rw [show s = ⟨s.core, (cbAt ce).addr 18 0, s.flags⟩ from by rw [← hrip]]; exact e1
      rcases TraceN.through e1' ht with rfl | ⟨-, ht1⟩
      · exact ⟨true, _, .done, List.nil_prefix⟩
      have eret := ShellAt.step_ret (P := cbAt ce) (b := 21) (cb_lt49 ce (by decide))
        (by cbb ce 21 Bytes.BBk.block_writeRet) (s := ⟨s.core, (cbAt ce).addr 21 0, f1⟩)
        (by cbb ce 21 Bytes.BBk.block_writeRet)
      cases hr64 : s.core.memory.read64? (s.core.readReg .rsp) with
      | error f =>
        rw [hr64] at eret
        have := TraceN.nil_of_step_fault eret ht1
        subst this
        exact ⟨true, _, .done, List.nil_prefix⟩
      | ok target =>
        rw [hr64] at eret
        have htgt : target = retAddr := by rw [read64?_value hr64, hrsp, hret]
        subst htgt
        rcases TraceN.through (run_one eret) ht1 with rfl | ⟨-, ht2⟩
        · exact ⟨true, _, .done, List.nil_prefix⟩
        have hdone := hcont (s.core.setReg .rsp (s.core.readReg .rsp + 8)) f1 (n - 2 - 1) σ
          (by omega) rfl (by show s.core.readReg .rsp + 8 = _; rw [hrsp, htop8]) rfl ht2
        exact ⟨true, _, .done, hdone⟩
    · have hdxNe : s.core.readReg .rdx ≠ 0 := by
        intro h0
        have : rest.length = 0 := by rw [← hdx, h0]; rfl
        exact hemp (List.eq_nil_of_length_eq_zero this)
      have hcond : Condition.holds .eq .w64 (s.core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, cb_holds_eq]
        simpa using hdxNe
      obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 18) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 18 Bytes.BBk.block_write) (by cbb ce 18 Bytes.BBk.block_write) s.core s.flags hcond
      have e1' : ByteEval.run ce.bytes fetchBase 3 s = .ok ⟨s.core, (cbAt ce).addr 19 0, f1⟩ := by
        rw [show s = ⟨s.core, (cbAt ce).addr 18 0, s.flags⟩ from by rw [← hrip]]; exact e1
      rcases TraceN.through e1' ht with rfl | ⟨-, ht1⟩
      · exact writeSeq_nil fd status rest
      have e2 := ShellAt.step_movI (P := cbAt ce) (b := 19) (j := 0) (cb_lt49 ce (by decide))
        (r := .rax) (v := 1) (by cbb ce 19 Bytes.BBk.block_writeSys) s.core f1
      let k1 := s.core.setReg .rax (UInt64.ofNat 1)
      rcases TraceN.through (run_one e2) ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil fd status rest
      obtain ⟨hd, hb, hnext⟩ := ShellAt.syscall_at (P := cbAt ce) (b := 19) (j := 1) (cb_lt49 ce (by decide))
        (by cbb ce 19 Bytes.BBk.block_writeSys) (s := ⟨k1, (cbAt ce).addr 19 1, f1⟩) rfl
      rcases TraceN.write (s := ⟨k1, (cbAt ce).addr 19 1, f1⟩) hd hb rfl ht2 with
        rfl | ⟨r, rcx, r11, fl2, σ2, rfl, hrcount, _, ht3⟩
      · exact writeSeq_nil fd status rest
      have hdi1 : k1.readReg .rdi = fd := hdi
      have hdx1 : k1.readReg .rdx = s.core.readReg .rdx := rfl
      have hslice1 : slice k1.memory (k1.readReg .rsi) (k1.readReg .rdx).toNat = rest := by
        change slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat = rest
        rw [hdx, hbytes]
      rw [hdi1, hslice1]
      let s3 := returned ⟨k1, (cbAt ce).addr 19 1, f1⟩ r rcx r11 fl2
      have hs3rip : s3.rip = (cbAt ce).addr 19 2 := hnext
      have hs3ax : s3.core.readReg .rax = r := rfl
      have hs3dx : s3.core.readReg .rdx = s.core.readReg .rdx := rfl
      have hs3mem : s3.core.memory = s.core.memory := rfl
      by_cases hbad : r.toNat = 0 ∨ 2 ^ 63 ≤ r.toNat
      · have hle : Condition.holds .signedLe .w64 (s3.core.readReg .rax) (signExtend32 (UInt32.ofNat 0)) = true := by
          rw [hs3ax, signedLe_zero]; exact decide_eq_true hbad
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 19) (j := 2) (cb_lt49 ce (by decide))
          (by cbb ce 19 Bytes.BBk.block_writeSys) (by cbb ce 19 Bytes.BBk.block_writeSys) s3.core s3.flags hle
        have e3' : ByteEval.run ce.bytes fetchBase 2 s3 = .ok ⟨s3.core, (cbAt ce).addr 22 0, f3⟩ := by
          rw [show s3 = ⟨s3.core, (cbAt ce).addr 19 2, s3.flags⟩ from by rw [← hs3rip]]; exact e3
        rcases TraceN.through e3' ht3 with rfl | ⟨-, ht4⟩
        · exact ⟨false, _, .refused hemp (by rcases hbad with h | h; exact .inl h; exact .inr (.inl h)),
            ⟨[_], rfl⟩⟩
        have hex := cb_writeErr_path ce (s := ⟨s3.core, (cbAt ce).addr 22 0, f3⟩) rfl ht4
        exact ⟨false, _, .refused hemp (by rcases hbad with h | h; exact .inl h; exact .inr (.inl h)),
          List.cons_prefix_cons.mpr ⟨rfl, hex⟩⟩
      · have hpos : 0 < r.toNat := by omega
        have hlt63 : r.toNat < 2 ^ 63 := by omega
        have hle_false : Condition.holds .signedLe .w64 (s3.core.readReg .rax) (signExtend32 (UInt32.ofNat 0)) = false := by
          rw [hs3ax, signedLe_zero]; exact decide_eq_false hbad
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 19) (j := 2) (cb_lt49 ce (by decide))
          (by cbb ce 19 Bytes.BBk.block_writeSys) (by cbb ce 19 Bytes.BBk.block_writeSys) s3.core s3.flags hle_false
        have e3' : ByteEval.run ce.bytes fetchBase 3 s3 = .ok ⟨s3.core, (cbAt ce).addr 20 0, f3⟩ := by
          rw [show s3 = ⟨s3.core, (cbAt ce).addr 19 2, s3.flags⟩ from by rw [← hs3rip]]; exact e3
        have hle_r : r.toNat ≤ rest.length := by
          have := hrcount hlt63; rw [hdx1, hdx] at this; exact this
        rcases TraceN.through e3' ht3 with rfl | ⟨-, ht4⟩
        · obtain ⟨ok, full', hw', hp'⟩ := writeSeq_nil fd status (rest.drop r.toNat)
          exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
        have hgt_false : Condition.holds .unsignedGt .w64 (s3.core.readReg .rax) (s3.core.readReg .rdx) = false := by
          rw [hs3ax, hs3dx, cb_holds_unsignedGt, hdx]
          exact decide_eq_false (by omega)
        obtain ⟨f4, e4⟩ := ShellAt.run_cmpR (P := cbAt ce) (b := 20) (j := 0) (cb_lt49 ce (by decide))
          (by cbb ce 20 Bytes.BBk.block_writeAdv) (by cbb ce 20 Bytes.BBk.block_writeAdv) s3.core f3 hgt_false
        rcases TraceN.through e4 ht4 with rfl | ⟨-, ht5⟩
        · obtain ⟨ok, full', hw', hp'⟩ := writeSeq_nil fd status (rest.drop r.toNat)
          exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
        obtain ⟨f5, e5⟩ := ShellAt.step_alu (P := cbAt ce) (b := 48) (j := 0) (cb_lt49 ce (by decide))
          (by cbb ce 48 Bytes.BBk.block_writeStep) s3.core f4
        let k5 := s3.core.writeReg .w64 .rsi (AluOp.add.eval (s3.core.readReg .rsi) (s3.core.readReg .rax))
        obtain ⟨f6, e6⟩ := ShellAt.step_alu (P := cbAt ce) (b := 48) (j := 1) (cb_lt49 ce (by decide))
          (by cbb ce 48 Bytes.BBk.block_writeStep) k5 f5
        let k6 := k5.writeReg .w64 .rdx (AluOp.sub.eval (k5.readReg .rdx) (k5.readReg .rax))
        have e7 := ShellAt.step_jump (P := cbAt ce) (b := 48) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 18)
          (by cbb ce 48 Bytes.BBk.block_writeStep) (s := ⟨k6, (cbAt ce).addr 48 2, f6⟩)
          (by cbb ce 48 Bytes.BBk.block_writeStep)
        rcases TraceN.through (run_comp (run_one e5) (run_comp (run_one e6) (run_one e7))) ht5 with
          rfl | ⟨-, ht6⟩
        · obtain ⟨ok, full', hw', hp'⟩ := writeSeq_nil fd status (rest.drop r.toNat)
          exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
        have hk6_si : k6.readReg .rsi = s.core.readReg .rsi + UInt64.ofNat r.toNat := by
          simp only [k6, k5, Core.writeReg, Core.readReg, Core.setReg, Registers.set,
            AluOp.eval, UInt64.ofNat_toNat]; rfl
        have hk6_dx : (k6.readReg .rdx).toNat = (rest.drop r.toNat).length := by
          have hsub : k6.readReg .rdx = s.core.readReg .rdx - r := by
            simp only [k6, k5, Core.writeReg, Core.readReg, Core.setReg, Registers.set, AluOp.eval]; rfl
          rw [hsub, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hdx]; exact hle_r), hdx,
            List.length_drop]
        have hk6_mem : k6.memory = s.core.memory := hs3mem
        have hk6_slice : slice k6.memory (k6.readReg .rsi) (rest.drop r.toNat).length = rest.drop r.toNat := by
          rw [hk6_mem, hk6_si, List.length_drop]
          exact slice_drop hbytes r.toNat
        have hlt_n : n - 3 - 1 - 1 - 3 - 3 - 3 < n := by omega
        obtain ⟨ok, full', hw', hp'⟩ := ih (n - 3 - 1 - 1 - 3 - 3 - 3) hlt_n
          (s := ⟨k6, (cbAt ce).addr 18 0, f6⟩) rfl hdi hk6_dx hk6_slice hrsp
          (by rw [hk6_mem]; exact hret)
          (fun c' fl' n' σ' hn' hm' hsp' hr15' ht' =>
            hcont c' fl' n' σ' (by omega) (by rw [hm', hk6_mem]) hsp' hr15' ht')
          ht6
        exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩

/-! ## Failure report (`B.message m` → `B.report`) -/

theorem cb_report_path (m : Bytes.Message) {core : Core} {fl : ByteEval.Flags}
    (hfile : FileIn (cbAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr (Bytes.B.message m) 0, fl⟩ σ) :
    ReportsMsg m σ := by
  let D := fileBase + ce.plan.placement.dataOffset
  let a := (Bytes.messageAt D m).1
  let len := (Bytes.messageAt D m).2
  have hbm : Bytes.B.message m < 49 := by cases m <;> decide
  have hne12 : Bytes.B.message m ≠ 12 := by cases m <;> decide
  have hblk : blockAt (cbAt ce).prog (Bytes.B.message m) = blockAt (Bytes.shell (cbSpec ce)) (Bytes.B.message m) :=
    cb_block_bytes (cbSpec ce) hbm hne12
  have e1 := ShellAt.step_movI (P := cbAt ce) (b := Bytes.B.message m) (j := 0) (cb_lt49 ce hbm)
    (r := .rsi) (v := a) (by rw [hblk, Bytes.BBk.block_message]; rfl) core fl
  let k1 := core.setReg .rsi (UInt64.ofNat a)
  have e2 := ShellAt.step_movI (P := cbAt ce) (b := Bytes.B.message m) (j := 1) (cb_lt49 ce hbm)
    (r := .rdx) (v := len) (by rw [hblk, Bytes.BBk.block_message]; rfl) k1 fl
  let k2 := k1.setReg .rdx (UInt64.ofNat len)
  have e3 := ShellAt.step_movI (P := cbAt ce) (b := Bytes.B.message m) (j := 2) (cb_lt49 ce hbm)
    (r := .r15) (v := m.status) (by rw [hblk, Bytes.BBk.block_message]; rfl) k2 fl
  let k3 := k2.setReg .r15 (UInt64.ofNat m.status)
  have e4 := ShellAt.step_jump (P := cbAt ce) (b := Bytes.B.message m) (cb_lt49 ce hbm) (t := UInt32.ofNat 37)
    (by rw [hblk, Bytes.BBk.block_message]) (s := ⟨k3, (cbAt ce).addr (Bytes.B.message m) 3, fl⟩)
    (by rw [hblk, Bytes.BBk.block_message]; rfl)
  have e5 := ShellAt.step_movI (P := cbAt ce) (b := 37) (j := 0) (cb_lt49 ce (by decide))
    (r := .rsp) (v := input.layout.shellTop) (by cbb ce 37 Bytes.BBk.block_report) k3 fl
  let k4 := k3.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have e6 := ShellAt.step_movI (P := cbAt ce) (b := 37) (j := 1) (cb_lt49 ce (by decide))
    (r := .rdi) (v := 2) (by cbb ce 37 Bytes.BBk.block_report) k4 fl
  let k5 := k4.setReg .rdi (UInt64.ofNat 2)
  have hrun := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
    (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6)))))
  rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
  · exact writeSeq_nil 2 m.status (m.text.toUTF8.toList)
  have ecall := ShellAt.step_call (P := cbAt ce) (b := 37) (j := 2) (cb_lt49 ce (by decide))
    (t := UInt32.ofNat 18) (by cbb ce 37 Bytes.BBk.block_report) (s := ⟨k5, (cbAt ce).addr 37 2, fl⟩) rfl
  cases hw : k5.memory.write64? (k5.readReg .rsp - 8) ((cbAt ce).addr 37 3) with
  | error f =>
    rw [hw] at ecall
    have := TraceN.nil_of_step_fault ecall ht1
    subst this
    exact writeSeq_nil 2 m.status (m.text.toUTF8.toList)
  | ok mem' =>
    rw [hw] at ecall
    rcases TraceN.through (run_one ecall) ht1 with rfl | ⟨-, ht2⟩
    · exact writeSeq_nil 2 m.status (m.text.toUTF8.toList)
    have hmemEq : mem' = core.memory.write .w64 (UInt64.ofNat input.layout.shellTop - 8) ((cbAt ce).addr 37 3) :=
      write?_ok hw
    have hfile' : FileIn (cbAt ce) mem' := by
      intro i hi
      rw [cbAt_image] at hi ⊢
      rw [hmemEq]
      have hff := cbFileFacts ce
      have hL := cbLayout_numbers ce
      have hd : dataBase = 268435456 := rfl
      have hfb : fileBase = 4194304 := rfl
      rw [write_bytes_apart]
      · exact hfile i hi
      · intro j hj heq
        simp [Width.bytes] at hj
        have h1 : (UInt64.ofNat (fileBase + i)).toNat = fileBase + i :=
          toNat_small (by have := hff.below; rw [hff.size] at hi; omega)
        have h2 : (UInt64.ofNat input.layout.shellTop - 8 + UInt64.ofNat j).toNat =
            input.layout.shellTop - 8 + j := by
          have hsub : (UInt64.ofNat input.layout.shellTop - 8).toNat = input.layout.shellTop - 8 := by
            rw [UInt64.toNat_sub_of_le]
            · rw [toNat_small (by omega), show (8 : Word).toNat = 8 from rfl]
            · rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (8 : Word).toNat = 8 from rfl]; omega
          rw [toNat_add_small _ j (by omega), hsub]
        have h3 := congrArg UInt64.toNat heq
        rw [h1, h2] at h3
        have := hff.below; rw [hff.size] at hi; omega
    have hdx_len : (UInt64.ofNat len).toNat = (m.text.toUTF8.toList).length := by
      rw [toNat_small (cb_message_length_lt ce m), text_length]; rfl
    have hslice := cb_message_slice ce m hfile'
    have hretW : mem'.read64 (UInt64.ofNat input.layout.shellTop - 8) = (cbAt ce).addr 37 3 := by
      rw [hmemEq]; exact write_read64_same _ _ _
    exact cb_write_loop ce _ (fd := 2) (status := m.status) (retAddr := (cbAt ce).addr 37 3)
      (rest := m.text.toUTF8.toList)
      (s := ⟨{ k5.setReg .rsp (UInt64.ofNat input.layout.shellTop - 8) with memory := mem' }, (cbAt ce).addr 18 0, fl⟩)
      rfl rfl hdx_len (by rw [text_length]; exact hslice) rfl hretW
      (fun c' fl' n' σ' _ _ _ hr15' ht' => by
        have ea := ShellAt.step_movR (P := cbAt ce) (b := 37) (j := 3) (cb_lt49 ce (by decide))
          (d := .rdi) (s := .r15) (by cbb ce 37 Bytes.BBk.block_report) c' fl'
        have eb := ShellAt.step_jump (P := cbAt ce) (b := 37) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 17)
          (by cbb ce 37 Bytes.BBk.block_report)
          (s := ⟨c'.setReg .rdi (c'.readReg .r15), (cbAt ce).addr 37 4, fl'⟩)
          (by cbb ce 37 Bytes.BBk.block_report)
        rcases TraceN.through (run_comp (run_one ea) (run_one eb)) ht' with rfl | ⟨-, ht''⟩
        · exact List.nil_prefix
        · have hx := cb_exit_path ce (s := ⟨c'.setReg .rdi (c'.readReg .r15), (cbAt ce).addr 17 0, fl'⟩) rfl ht''
          rw [show (c'.setReg .rdi (c'.readReg .r15)).readReg .rdi = UInt64.ofNat m.status from hr15'] at hx
          exact hx)
      ht2

/-! ## Fail dispatch (blocks 33–36) -/

theorem cb_report_path_at (m : Bytes.Message) {b : Nat} (hb : b = Bytes.B.message m)
    {core : Core} {fl : ByteEval.Flags} (hfile : FileIn (cbAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr b 0, fl⟩ σ) :
    ReportsMsg m σ := by
  subst hb
  exact cb_report_path ce m hfile ht

theorem cb_fail_path {core : Core} {fl : ByteEval.Flags}
    (hfile : FileIn (cbAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 33 0, fl⟩ σ) :
    ReportsMsg (failMessage (core.readReg .rax)) σ := by
  let v := core.readReg .rax
  by_cases h1 : v = 1
  · have hm : failMessage v = .heap := by rw [h1]; rfl
    rw [hm]
    have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 1)) = true := by rw [h1]; decide
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 33) (j := 0) (cb_lt49 ce (by decide))
      (by cbb ce 33 Bytes.BBk.block_fail) (by cbb ce 33 Bytes.BBk.block_fail) core fl hc
    rcases TraceN.through e1 ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    exact cb_report_path_at ce .heap rfl hfile ht1
  · have hc1 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 1)) = false := by
      rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide, cb_holds_eq]; simpa using h1
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 33) (j := 0) (cb_lt49 ce (by decide))
      (by cbb ce 33 Bytes.BBk.block_fail) (by cbb ce 33 Bytes.BBk.block_fail) core fl hc1
    rcases TraceN.through e1 ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    by_cases h2 : v = 2
    · have hm : failMessage v = .stack := by rw [h2]; rfl
      rw [hm]
      have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 2)) = true := by rw [h2]; decide
      obtain ⟨f2, e2⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 34) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 34 Bytes.BBk.block_fail2) (by cbb ce 34 Bytes.BBk.block_fail2) core f1 hc
      rcases TraceN.through e2 ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 2 _ _
      exact cb_report_path_at ce .stack rfl hfile ht2
    · have hc2 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 2)) = false := by
        rw [show signExtend32 (UInt32.ofNat 2) = 2 by decide, cb_holds_eq]; simpa using h2
      obtain ⟨f2, e2⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 34) (j := 0) (cb_lt49 ce (by decide))
        (by cbb ce 34 Bytes.BBk.block_fail2) (by cbb ce 34 Bytes.BBk.block_fail2) core f1 hc2
      rcases TraceN.through e2 ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 2 _ _
      by_cases h3 : v = 3
      · have hm : failMessage v = .natOverflow := by rw [h3]; rfl
        rw [hm]
        have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 3)) = true := by rw [h3]; decide
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 35) (j := 0) (cb_lt49 ce (by decide))
          (by cbb ce 35 Bytes.BBk.block_fail3) (by cbb ce 35 Bytes.BBk.block_fail3) core f2 hc
        rcases TraceN.through e3 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 2 _ _
        exact cb_report_path_at ce .natOverflow rfl hfile ht3
      · have hc3 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 3)) = false := by
          rw [show signExtend32 (UInt32.ofNat 3) = 3 by decide, cb_holds_eq]; simpa using h3
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 35) (j := 0) (cb_lt49 ce (by decide))
          (by cbb ce 35 Bytes.BBk.block_fail3) (by cbb ce 35 Bytes.BBk.block_fail3) core f2 hc3
        rcases TraceN.through e3 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 2 _ _
        by_cases h4 : v = 4
        · have hm : failMessage v = .trap := by rw [h4]; rfl
          rw [hm]
          have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 4)) = true := by rw [h4]; decide
          obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 36) (j := 0) (cb_lt49 ce (by decide))
            (by cbb ce 36 Bytes.BBk.block_fail4) (by cbb ce 36 Bytes.BBk.block_fail4) core f3 hc
          rcases TraceN.through e4 ht3 with rfl | ⟨-, ht4⟩
          · exact writeSeq_nil 2 _ _
          exact cb_report_path_at ce .trap rfl hfile ht4
        · have hm : failMessage v = .abi := by simp [failMessage, h1, h2, h3, h4]
          rw [hm]
          have hc4 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 4)) = false := by
            rw [show signExtend32 (UInt32.ofNat 4) = 4 by decide, cb_holds_eq]; simpa using h4
          obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 36) (j := 0) (cb_lt49 ce (by decide))
            (by cbb ce 36 Bytes.BBk.block_fail4) (by cbb ce 36 Bytes.BBk.block_fail4) core f3 hc4
          rcases TraceN.through e4 ht3 with rfl | ⟨-, ht4⟩
          · exact writeSeq_nil 2 _ _
          exact cb_report_path_at ce .abi rfl hfile ht4

/-! ## Result dispatch and 63-bit rendering (blocks 12–16) -/

private theorem cb_slice_write64_apart {mem : Memory} {pos : Nat} {val : Word}
    (hlo : 40 ≤ pos) (hhi : pos ≤ 103) :
    slice (mem.write .w64 (UInt64.ofNat input.layout.shellTop - 8) val)
      (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) =
    slice mem (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply List.ext_getElem
  · simp [slice_length]
  · intro i h1 _
    simp only [slice, List.getElem_map, List.getElem_range]
    rw [write_bytes_apart]
    intro j hj heq
    have h1' : (UInt64.ofNat (input.layout.stackTop + pos) + UInt64.ofNat i).toNat =
        input.layout.stackTop + pos + i := by
      rw [← UInt64.ofNat_add, toNat_small (by rw [slice_length] at h1; omega)]
    have h2' : (UInt64.ofNat input.layout.shellTop - 8 + UInt64.ofNat j).toNat =
        input.layout.shellTop - 8 + j := by
      have hsub : (UInt64.ofNat input.layout.shellTop - 8).toNat = input.layout.shellTop - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega),
          show (8 : Word).toNat = 8 from rfl]; omega), toNat_small (by omega)]; rfl
      rw [toNat_add_small _ j (by simp [Width.bytes] at hj; omega), hsub]
    have h3 := congrArg UInt64.toNat heq
    rw [h1', h2'] at h3
    rw [slice_length] at h1
    omega

private theorem cb_output_call_write {kind : ResultKind} {v : Nat} {j : Nat}
    {k : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hcall : (blockAt (cbAt ce).prog 16).instructions[j]? = some (.instr (.call (UInt32.ofNat 18))))
    (hmov0 : (blockAt (cbAt ce).prog 16).instructions[j + 1]? = some (SB.mI .rdi 0))
    (hsz : (blockAt (cbAt ce).prog 16).instructions.size = j + 2)
    (hjmp : (blockAt (cbAt ce).prog 16).terminator = SB.jmp 17)
    (hdi : k.readReg .rdi = 1)
    (hrsp : k.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hsi : k.readReg .rsi = UInt64.ofNat (input.layout.stackTop + pos))
    (hdx : (k.readReg .rdx).toNat = (renderPlain kind v).length)
    (hlo : 40 ≤ pos) (hhi : pos ≤ 103)
    (hlen : (renderPlain kind v).length = 104 - pos)
    (hslice : slice k.memory (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) = renderPlain kind v)
    {n : Nat} {σ : List Sys} (ht1 : TraceN ce.bytes n ⟨k, (cbAt ce).addr 16 j, fl⟩ σ) :
    PrintsResult kind v σ := by
  have ecall := ShellAt.step_call (P := cbAt ce) (b := 16) (j := j) (cb_lt49 ce (by decide))
    (t := UInt32.ofNat 18) hcall (s := ⟨k, (cbAt ce).addr 16 j, fl⟩) rfl
  cases hw : k.memory.write64? (k.readReg .rsp - 8) ((cbAt ce).addr 16 (j + 1)) with
  | error f =>
    rw [hw] at ecall
    have := TraceN.nil_of_step_fault ecall ht1
    subst this
    exact writeSeq_nil 1 0 (renderPlain kind v)
  | ok mem' =>
    rw [hw] at ecall
    rcases TraceN.through (run_one ecall) ht1 with rfl | ⟨-, ht2⟩
    · exact writeSeq_nil 1 0 (renderPlain kind v)
    have hmemEq : mem' = k.memory.write .w64 (UInt64.ofNat input.layout.shellTop - 8) ((cbAt ce).addr 16 (j + 1)) := by
      rw [hrsp] at hw; exact write?_ok hw
    have hslice' : slice mem' (k.readReg .rsi) (renderPlain kind v).length = renderPlain kind v := by
      rw [hsi, hmemEq, hlen, cb_slice_write64_apart ce hlo hhi, hslice]
    have hretW : mem'.read64 (UInt64.ofNat input.layout.shellTop - 8) = (cbAt ce).addr 16 (j + 1) := by
      rw [hmemEq]; exact write_read64_same _ _ _
    rw [hrsp] at ht2
    exact cb_write_loop ce _ (fd := 1) (status := 0) (retAddr := (cbAt ce).addr 16 (j + 1))
      (rest := renderPlain kind v)
      (s := ⟨{ k.setReg .rsp (UInt64.ofNat input.layout.shellTop - 8) with memory := mem' }, (cbAt ce).addr 18 0, fl⟩)
      rfl hdi hdx hslice' rfl hretW
      (fun c' fl' n' σ' _ _ _ _ ht' => by
        have ea := ShellAt.step_movI (P := cbAt ce) (b := 16) (j := j + 1) (cb_lt49 ce (by decide))
          (r := .rdi) (v := 0) hmov0 c' fl'
        have eb := ShellAt.step_jump (P := cbAt ce) (b := 16) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 17) hjmp
          (s := ⟨c'.setReg .rdi 0, (cbAt ce).addr 16 (j + 2), fl'⟩) (by rw [hsz])
        rcases TraceN.through (run_comp (run_one ea) (run_one eb)) ht' with rfl | ⟨-, ht''⟩
        · exact List.nil_prefix
        · exact cb_exit_path ce (s := ⟨c'.setReg .rdi 0, (cbAt ce).addr 17 0, fl'⟩) rfl ht'')
      ht2

private theorem cb_output_nat (hkind : input.result = .nat) {v : Nat}
    {core : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat (input.layout.stackTop + pos))
    (hlo : 41 ≤ pos) (hhi : pos ≤ 103)
    (hslice : slice core.memory (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 16 0, fl⟩ σ) :
    PrintsResult .nat v σ := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hlenEq : (natDecimal v ++ [10]).length = 104 - pos := by
    have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
  have e1 := ShellAt.step_lea (P := cbAt ce) (b := 16) (j := 0) (cb_lt49 ce (by decide))
    (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind)) core fl
  let k1 := core.setReg .rdx ((SB.at_ .rbp 104).eval core)
  obtain ⟨f2, e2⟩ := ShellAt.step_alu (P := cbAt ce) (b := 16) (j := 1) (cb_lt49 ce (by decide))
    (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind)) k1 fl
  let k2 := k1.writeReg .w64 .rdx (AluOp.sub.eval (k1.readReg .rdx) (k1.readReg .rsi))
  have e3 := ShellAt.step_movI (P := cbAt ce) (b := 16) (j := 2) (cb_lt49 ce (by decide))
    (r := .rdi) (v := 1) (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind)) k2 f2
  let k3 := k2.setReg .rdi 1
  rcases TraceN.through (run_comp (run_one e1) (run_comp (run_one e2) (run_one e3))) ht with
    rfl | ⟨-, ht1⟩
  · exact writeSeq_nil 1 0 (renderPlain .nat v)
  have hdxVal : (k3.readReg .rdx).toNat = (renderPlain .nat v).length := by
    have h104 : (SB.at_ .rbp 104).eval core = UInt64.ofNat (input.layout.stackTop + 104) := by
      rw [eval_at core .rbp (by decide), hrbp, ← UInt64.ofNat_add]
    have hk2dx : k3.readReg .rdx = UInt64.ofNat (input.layout.stackTop + 104) -
        UInt64.ofNat (input.layout.stackTop + pos) := by
      change (SB.at_ .rbp 104).eval core - core.readReg .rsi = _; rw [h104, hsi]
    rw [hk2dx, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega),
      toNat_small (by omega), toNat_small (by omega)]
    simp only [renderPlain]; omega
  exact cb_output_call_write ce (kind := .nat) (v := v) (j := 3) (k := k3) (fl := f2) (pos := pos)
    (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind))
    (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind))
    (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind))
    (by cbb ce 16 (Bytes.BBk.block_output_nat _ hkind))
    rfl hrsp hsi hdxVal (by omega) hhi hlenEq hslice ht1

private theorem cb_output_enum {k : Nat} (hkind : input.result = .enum k) {v : Nat}
    {core : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat (input.layout.stackTop + pos))
    (hlo : 41 ≤ pos) (hhi : pos ≤ 103)
    (hslice : slice core.memory (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 16 0, fl⟩ σ) :
    PrintsResult (.enum k) v σ := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hlenEq : (natDecimal v ++ [10]).length = 104 - pos := by
    have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
  have e0 := ShellAt.step_movI (P := cbAt ce) (b := 16) (j := 0) (cb_lt49 ce (by decide))
    (r := .rdx) (v := 35) (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind)) core fl
  let c0 := core.setReg .rdx (UInt64.ofNat 35)
  obtain ⟨f1, e1⟩ := ShellAt.step_alu (P := cbAt ce) (b := 16) (j := 1) (cb_lt49 ce (by decide))
    (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind)) c0 fl
  let c1 := c0.writeReg .w64 .rsi (AluOp.sub.eval (c0.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
  rcases TraceN.through (run_comp (run_one e0) (run_one e1)) ht with rfl | ⟨-, ht0⟩
  · exact writeSeq_nil 1 0 (renderPlain (.enum k) v)
  rcases ShellAt.step_store8 (P := cbAt ce) (b := 16) (j := 2) (cb_lt49 ce (by decide))
    (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind)) c1 f1 with
    ⟨mem0, hw0, e2⟩ | ⟨_, efault⟩
  · let c2 : Core := { c1 with memory := mem0 }
    have e3 := ShellAt.step_lea (P := cbAt ce) (b := 16) (j := 3) (cb_lt49 ce (by decide))
      (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind)) c2 f1
    let c3 := c2.setReg .rdx ((SB.at_ .rbp 104).eval c2)
    obtain ⟨f4, e4⟩ := ShellAt.step_alu (P := cbAt ce) (b := 16) (j := 4) (cb_lt49 ce (by decide))
      (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind)) c3 f1
    let c4 := c3.writeReg .w64 .rdx (AluOp.sub.eval (c3.readReg .rdx) (c3.readReg .rsi))
    have e5 := ShellAt.step_movI (P := cbAt ce) (b := 16) (j := 5) (cb_lt49 ce (by decide))
      (r := .rdi) (v := 1) (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind)) c4 f4
    let c5 := c4.setReg .rdi 1
    rcases TraceN.through (run_comp (run_one e2) (run_comp (run_one e3) (run_comp (run_one e4) (run_one e5)))) ht0 with
      rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 1 0 (renderPlain (.enum k) v)
    have heqPos : UInt64.ofNat (input.layout.stackTop + (pos - 1)) =
        UInt64.ofNat (input.layout.stackTop + pos) - 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (1 : Word).toNat = 1 from rfl]; omega),
        toNat_small (by omega), toNat_small (by omega)]
      show input.layout.stackTop + (pos - 1) = input.layout.stackTop + pos - 1; omega
    have hsi1 : c1.readReg .rsi = UInt64.ofNat (input.layout.stackTop + (pos - 1)) := by
      change core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, show signExtend32 (UInt32.ofNat 1) = 1 by decide, heqPos]
    have hmem0Eq : mem0 = core.memory.write .w8 (UInt64.ofNat (input.layout.stackTop + pos) - 1) (UInt64.ofNat 35) := by
      have heval : (SB.at_ .rsi).eval c1 = UInt64.ofNat (input.layout.stackTop + pos) - 1 := by
        rw [eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi1, heqPos]
      rw [heval] at hw0; exact write?_ok hw0
    have hslice0 : slice mem0 (UInt64.ofNat (input.layout.stackTop + (pos - 1))) (104 - (pos - 1)) =
        renderPlain (.enum k) v := by
      rw [hmem0Eq, heqPos, show 104 - (pos - 1) = (104 - pos) + 1 by omega]
      have hws := write8_slice_cons (mem := core.memory) (pos := UInt64.ofNat (input.layout.stackTop + pos))
        (rest := natDecimal v ++ [10]) (b := UInt64.ofNat 35)
        (by rw [toNat_small (by omega)]; omega) (by rw [toNat_small (by omega), hlenEq]; omega)
        (by rw [hlenEq]; exact hslice)
      rw [hlenEq] at hws; exact hws
    have hdxVal : (c5.readReg .rdx).toNat = (renderPlain (.enum k) v).length := by
      have h104 : (SB.at_ .rbp 104).eval c2 = UInt64.ofNat (input.layout.stackTop + 104) := by
        have hbp2 : c2.readReg .rbp = UInt64.ofNat input.layout.stackTop := hrbp
        rw [eval_at c2 .rbp (by decide), hbp2, ← UInt64.ofNat_add]
      have hc5dx : c5.readReg .rdx = UInt64.ofNat (input.layout.stackTop + 104) -
          UInt64.ofNat (input.layout.stackTop + (pos - 1)) := by
        change (SB.at_ .rbp 104).eval c2 - c1.readReg .rsi = _; rw [h104, hsi1]
      rw [hc5dx, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega),
        toNat_small (by omega), toNat_small (by omega)]
      simp only [renderPlain, List.cons_append, List.length_cons]
      have : (natDecimal v).length + 1 = 104 - pos := by simpa using hlenEq
      omega
    have hrlen : (renderPlain (.enum k) v).length = 104 - (pos - 1) := by
      simp only [renderPlain, List.cons_append, List.length_cons]
      have : (natDecimal v).length + 1 = 104 - pos := by simpa using hlenEq
      omega
    exact cb_output_call_write ce (kind := .enum k) (v := v) (j := 6) (k := c5) (fl := f4) (pos := pos - 1)
      (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind))
      (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind))
      (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind))
      (by cbb ce 16 (Bytes.BBk.block_output_enum _ k hkind))
      rfl hrsp hsi1 hdxVal (by omega) (by omega) hrlen hslice0 ht1
  · have := TraceN.nil_of_step_fault efault ht0
    subst this
    exact writeSeq_nil 1 0 (renderPlain (.enum k) v)

private theorem cb_output_path {kind : ResultKind} (hkind : input.result = kind) {v : Nat}
    {core : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat (input.layout.stackTop + pos))
    (hlo : 41 ≤ pos) (hhi : pos ≤ 103)
    (hslice : slice core.memory (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 16 0, fl⟩ σ) :
    PrintsResult kind v σ := by
  cases kind with
  | nat => exact cb_output_nat ce hkind hrbp hrsp hsi hlo hhi hslice ht
  | enum k => exact cb_output_enum ce hkind hrbp hrsp hsi hlo hhi hslice ht

private theorem cb_digit_loop {kind : ResultKind} (hkind : input.result = kind) {v : Nat} :
    ∀ (m : Nat) {pos : Nat} {suf : List UInt8} {core : Core} {fl : ByteEval.Flags} {n : Nat} {σ : List Sys},
      core.readReg .rax = UInt64.ofNat m →
      m < 2 ^ 63 →
      natDecimal m ++ suf = natDecimal v ++ [10] →
      core.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      core.readReg .rsi = UInt64.ofNat (input.layout.stackTop + pos) →
      41 + (natDecimal m).length ≤ pos →
      pos ≤ 103 →
      slice core.memory (UInt64.ofNat (input.layout.stackTop + pos)) (104 - pos) = suf →
      TraceN ce.bytes n ⟨core, (cbAt ce).addr 15 0, fl⟩ σ →
      PrintsResult kind v σ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro pos suf core fl n σ hax hm hdec hrbp hrsp hsi hlo hhi hslice ht
    have hL := cbLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    have e0 := ShellAt.step_movI (P := cbAt ce) (b := 15) (j := 0) (cb_lt49 ce (by decide))
      (r := .rdx) (v := 0) (by cbb ce 15 Bytes.BBk.block_digit) core fl
    let c0 := core.setReg .rdx 0
    have e1 := ShellAt.step_movI (P := cbAt ce) (b := 15) (j := 1) (cb_lt49 ce (by decide))
      (r := .rcx) (v := 10) (by cbb ce 15 Bytes.BBk.block_digit) c0 fl
    let c1 := c0.setReg .rcx 10
    have hdivArg : 0 < (c1.readReg .rcx).toNat := by change 0 < (10 : Word).toNat; decide
    obtain ⟨f2, e2⟩ := ShellAt.step_div64 (P := cbAt ce) (b := 15) (j := 2) (cb_lt49 ce (by decide))
      (by cbb ce 15 Bytes.BBk.block_digit) c1 fl rfl hdivArg
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / (c1.readReg .rcx).toNat))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % (c1.readReg .rcx).toNat))
    obtain ⟨f3, e3⟩ := ShellAt.step_alu (P := cbAt ce) (b := 15) (j := 3) (cb_lt49 ce (by decide))
      (by cbb ce 15 Bytes.BBk.block_digit) c2 f2
    let c3 := c2.writeReg .w64 .rdx (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := ShellAt.step_alu (P := cbAt ce) (b := 15) (j := 4) (cb_lt49 ce (by decide))
      (by cbb ce 15 Bytes.BBk.block_digit) c3 f3
    let c4 := c3.writeReg .w64 .rsi (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
        (run_comp (run_one e2) (run_comp (run_one e3) (run_one e4))))) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 1 0 (renderPlain kind v)
    rcases ShellAt.step_store8 (P := cbAt ce) (b := 15) (j := 5) (cb_lt49 ce (by decide))
      (by cbb ce 15 Bytes.BBk.block_digit) c4 f4 with ⟨mem', hw, e5⟩ | ⟨_, efault⟩
    · let c5 : Core := { c4 with memory := mem' }
      rcases TraceN.through (run_one e5) ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 1 0 (renderPlain kind v)
      have hc2ax : c5.readReg .rax = UInt64.ofNat (m / 10) := by
        change UInt64.ofNat ((core.readReg .rax).toNat / (10 : Word).toNat) = _
        rw [hax, toNat_small (by omega), show (10 : Word).toNat = 10 from rfl]
      have hc4dx : c4.readReg .rdx = UInt64.ofNat (m % 10 + 48) := by
        change UInt64.ofNat ((core.readReg .rax).toNat % (10 : Word).toNat) + signExtend32 (UInt32.ofNat 48) = _
        rw [hax, toNat_small (by omega), show (10 : Word).toNat = 10 from rfl,
          show signExtend32 (UInt32.ofNat 48) = UInt64.ofNat 48 by decide, ← UInt64.ofNat_add]
      have hc4si : c4.readReg .rsi = UInt64.ofNat (input.layout.stackTop + (pos - 1)) := by
        have hsub1 : UInt64.ofNat (input.layout.stackTop + pos) - signExtend32 (UInt32.ofNat 1) =
            UInt64.ofNat (input.layout.stackTop + (pos - 1)) := by
          rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (1 : Word).toNat = 1 from rfl]; omega),
            toNat_small (by omega), toNat_small (by omega)]
          show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
        change core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
        rw [hsi]; exact hsub1
      have hsufLen : suf.length = 104 - pos := by
        have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
      have hslice' : slice mem' (UInt64.ofNat (input.layout.stackTop + (pos - 1))) (104 - (pos - 1)) =
          UInt8.ofNat (m % 10 + 48) :: suf := by
        have heqPos : UInt64.ofNat (input.layout.stackTop + (pos - 1)) =
            UInt64.ofNat (input.layout.stackTop + pos) - 1 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (1 : Word).toNat = 1 from rfl]; omega),
            toNat_small (by omega), toNat_small (by omega)]
          show input.layout.stackTop + (pos - 1) = input.layout.stackTop + pos - 1; omega
        have heval : (SB.at_ .rsi).eval c4 = UInt64.ofNat (input.layout.stackTop + pos) - 1 := by
          rw [eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hc4si, heqPos]
        have hmemEq : mem' = core.memory.write .w8 (UInt64.ofNat (input.layout.stackTop + pos) - 1)
            (UInt64.ofNat (m % 10 + 48)) := by
          rw [heval, hc4dx] at hw; exact write?_ok hw
        rw [hmemEq, heqPos, show 104 - (pos - 1) = (104 - pos) + 1 by omega]
        have hws := write8_slice_cons (mem := core.memory) (pos := UInt64.ofNat (input.layout.stackTop + pos))
          (rest := suf) (b := UInt64.ofNat (m % 10 + 48))
          (by rw [toNat_small (by omega)]; omega) (by rw [toNat_small (by omega), hsufLen]; omega)
          (by rw [hsufLen]; exact hslice)
        rw [hsufLen] at hws; rw [hws, toNat_small (by omega)]
      by_cases hq : m / 10 = 0
      · have hlt10 : m < 10 := by omega
        have hax0 : (c5.readReg .rax != 0) = false := by rw [hc2ax, hq]; rfl
        obtain ⟨f6, e6⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 15) (j := 6) (cb_lt49 ce (by decide))
          (by cbb ce 15 Bytes.BBk.block_digit) (by cbb ce 15 Bytes.BBk.block_digit) c5 f4 hax0
        rcases TraceN.through e6 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 1 0 (renderPlain kind v)
        have hdec' : UInt8.ofNat (m % 10 + 48) :: suf = natDecimal v ++ [10] := by
          rw [← hdec, natDecimal_lt_ten hlt10, Nat.mod_eq_of_lt hlt10]; rfl
        have hposLo : 41 ≤ pos - 1 := by
          have : (natDecimal m).length = 1 := by rw [natDecimal_lt_ten hlt10]; rfl
          omega
        exact cb_output_path ce hkind (core := c5) (pos := pos - 1)
          hrbp hrsp hc4si hposLo (by omega)
          (by change slice mem' _ _ = _; rw [hslice', hdec']) ht3
      · have haxNz : (c5.readReg .rax != 0) = true := by
          rw [hc2ax]
          have hne : UInt64.ofNat (m / 10) ≠ 0 := by
            intro h0
            have := congrArg UInt64.toNat h0
            rw [toNat_small (by omega)] at this
            exact hq this
          simpa using hne
        obtain ⟨f6, e6⟩ := ShellAt.run_ifNz (P := cbAt ce) (b := 15) (j := 6) (cb_lt49 ce (by decide))
          (by cbb ce 15 Bytes.BBk.block_digit) (by cbb ce 15 Bytes.BBk.block_digit) c5 f4 haxNz
        rcases TraceN.through e6 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 1 0 (renderPlain kind v)
        have hdec' : natDecimal (m / 10) ++ (UInt8.ofNat (m % 10 + 48) :: suf) = natDecimal v ++ [10] := by
          rw [← hdec, natDecimal_eq_step m hq, List.append_assoc]; rfl
        have hlenStep : (natDecimal m).length = (natDecimal (m / 10)).length + 1 := by
          rw [natDecimal_eq_step m hq, List.length_append, List.length_singleton]
        exact ih (m / 10) (Nat.div_lt_self (by omega) (by decide)) (pos := pos - 1)
          (suf := UInt8.ofNat (m % 10 + 48) :: suf) (core := c5)
          hc2ax (by omega) hdec' hrbp hrsp hc4si (by omega) (by omega) hslice' ht3
    · have := TraceN.nil_of_step_fault efault ht1
      subst this
      exact writeSeq_nil 1 0 (renderPlain kind v)

private theorem cb_render_path {kind : ResultKind} (hkind : input.result = kind) {v : Nat}
    (hv : v < 2 ^ 63) {core : Core} {fl : ByteEval.Flags}
    (hax : core.readReg .rax = UInt64.ofNat v)
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 14 0, fl⟩ σ) :
    PrintsResult kind v σ := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have e0 := ShellAt.step_lea (P := cbAt ce) (b := 14) (j := 0) (cb_lt49 ce (by decide))
    (by cbb ce 14 Bytes.BBk.block_render) core fl
  let c0 := core.setReg .rsi ((SB.at_ .rbp 103).eval core)
  have e1 := ShellAt.step_movI (P := cbAt ce) (b := 14) (j := 1) (cb_lt49 ce (by decide))
    (r := .r8) (v := 10) (by cbb ce 14 Bytes.BBk.block_render) c0 fl
  let c1 := c0.setReg .r8 10
  rcases TraceN.through (run_comp (run_one e0) (run_one e1)) ht with rfl | ⟨-, ht0⟩
  · exact writeSeq_nil 1 0 (renderPlain kind v)
  rcases ShellAt.step_store8 (P := cbAt ce) (b := 14) (j := 2) (cb_lt49 ce (by decide))
    (by cbb ce 14 Bytes.BBk.block_render) c1 fl with ⟨mem', hw, e2⟩ | ⟨_, efault⟩
  · let c2 : Core := { c1 with memory := mem' }
    have e3 := ShellAt.step_jump (P := cbAt ce) (b := 14) (cb_lt49 ce (by decide)) (t := UInt32.ofNat 15)
      (by cbb ce 14 Bytes.BBk.block_render) (s := ⟨c2, (cbAt ce).addr 14 3, fl⟩)
      (by cbb ce 14 Bytes.BBk.block_render)
    rcases TraceN.through (run_comp (run_one e2) (run_one e3)) ht0 with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 1 0 (renderPlain kind v)
    have hsi : c2.readReg .rsi = UInt64.ofNat (input.layout.stackTop + 103) := by
      change (SB.at_ .rbp 103).eval core = _
      rw [eval_at core .rbp (by decide), hrbp, ← UInt64.ofNat_add]
    have hmemEq : mem' = core.memory.write .w8 (UInt64.ofNat (input.layout.stackTop + 103)) 10 := by
      have heval : (SB.at_ .rsi).eval c1 = UInt64.ofNat (input.layout.stackTop + 103) := by
        rw [eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hsi
      rw [heval] at hw; exact write?_ok hw
    have hslice : slice mem' (UInt64.ofNat (input.layout.stackTop + 103)) (104 - 103) = [10] := by
      rw [hmemEq]
      simp only [slice, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil]
      show [(core.memory.writeLittle (UInt64.ofNat (input.layout.stackTop + 103)) 10 1).bytes
        (UInt64.ofNat (input.layout.stackTop + 103) + UInt64.ofNat 0)] = [10]
      rw [Memory.writeLittle_bytes _ _ _ (by decide) (by decide), byte_of]; rfl
    have ⟨_, hlen19⟩ := natDecimal_length_le v hv
    exact cb_digit_loop ce hkind (v := v) v (pos := 103) (suf := [10]) (core := c2)
      hax hv rfl hrbp hrsp hsi (by omega) (Nat.le_refl _) hslice ht1
  · have := TraceN.nil_of_step_fault efault ht0
    subst this
    exact writeSeq_nil 1 0 (renderPlain kind v)

/-- Where block 12 sends an even word: `B.render0` at `.nat`, `B.message .notValue` at `.enum`. -/
def cbEvenTarget : ResultKind → Nat
  | .nat => B.render0
  | .enum _ => Bytes.B.message .notValue

private theorem cb_block12 :
    (blockAt (cbAt ce).prog 12).instructions =
      #[SB.mR .rax .rdx, SB.mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))] ∧
    (blockAt (cbAt ce).prog 12).terminator = SB.cmpI .rcx 0 .eq (cbEvenTarget input.result) 13 := by
  rw [cbAt_prog]
  cases hk : input.result with
  | nat => rw [cb_block_result_nat _ hk]; exact ⟨rfl, rfl⟩
  | enum k => rw [cb_block_result_enum _ k hk]; exact ⟨rfl, rfl⟩

/-- From block 12 with the root's word in `rdx`: odd words go through the 63-bit path, even words
at `.enum` report `notValue`, and even words at `.nat` enter `B.render0` preserving memory and all
registers other than `rax` and `rcx`. -/
theorem cb_result_path {core : Core} {fl : ByteEval.Flags}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hfile : FileIn (cbAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cbAt ce).addr 12 0, fl⟩ σ) :
    ((core.readReg .rdx).toNat % 2 = 1 ∧
      if plainResultOk input.result (core.readReg .rdx) then
        PrintsResult input.result ((core.readReg .rdx).toNat / 2) σ
      else ReportsMsg .notValue σ) ∨
    ((core.readReg .rdx).toNat % 2 = 0 ∧ input.result ≠ .nat ∧ ReportsMsg .notValue σ) ∨
    ((core.readReg .rdx).toNat % 2 = 0 ∧ input.result = .nat ∧
      (σ = [] ∨ ∃ c fl' n', TraceN ce.bytes n' ⟨c, (cbAt ce).addr B.render0 0, fl'⟩ σ ∧
        c.memory = core.memory ∧ ∀ r, r ≠ .rax → r ≠ .rcx → c.readReg r = core.readReg r)) := by
  have h12 := cb_block12 ce
  have hb12 : 12 < (cbAt ce).prog.blocks.size := cb_lt49 ce (by decide)
  have hb13 : 13 < (cbAt ce).prog.blocks.size := cb_lt49 ce (by decide)
  let w := core.readReg .rdx
  have hwlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have e0 := ShellAt.step_movR (P := cbAt ce) (b := 12) (j := 0) hb12 (d := .rax) (s := .rdx)
    (by rw [h12.1]; rfl) core fl
  let c0 := core.setReg .rax w
  have e1 := ShellAt.step_movR (P := cbAt ce) (b := 12) (j := 1) hb12 (d := .rcx) (s := .rdx)
    (by rw [h12.1]; rfl) c0 fl
  let c1 := c0.setReg .rcx w
  obtain ⟨f2, e2⟩ := ShellAt.step_alu (P := cbAt ce) (b := 12) (j := 2) hb12 (by rw [h12.1]; rfl) c1 fl
  let c2 := c1.writeReg .w32 .rcx (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
  have hcx : (c2.readReg .rcx).toNat = w.toNat % 2 := by
    change (Width.w32.truncate (w &&& signExtend32 (UInt32.ofNat 1))).toNat = _
    exact odd_test w
  have htgt : cbEvenTarget input.result < 2 ^ 32 := by unfold cbEvenTarget; split <;> decide
  by_cases hodd : w.toNat % 2 = 1
  · refine .inl ⟨hodd, ?_⟩
    have hcxNe : c2.readReg .rcx ≠ 0 := by
      intro h0
      have := congrArg UInt64.toNat h0
      rw [hcx] at this; change w.toNat % 2 = 0 at this; omega
    have hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, cb_holds_eq]; simpa using hcxNe
    obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 12) (j := 3) hb12 (by rw [h12.1]; rfl)
      h12.2 c2 f2 hcond htgt
    have hax3 : ∀ c3 : Core, c3 = c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩ →
        c3.readReg .rax = UInt64.ofNat (w.toNat / 2) := by
      intro c3 hc3; subst hc3
      apply UInt64.toNat_inj.mp
      change ({ toBitVec := (ShiftOp.shr.apply .w64 w (shiftCount .w64 (UInt64.ofNat 1))).setWidth 64 } : Word).toNat = _
      rw [shr_toNat w 1 (by decide), toNat_small (by omega)]
    cases hkind : input.result with
    | nat =>
      have hok : plainResultOk .nat w = true := by simp [plainResultOk, hodd]
      rw [hok]; simp only [↓reduceIte]
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · exact writeSeq_nil 1 0 (renderPlain .nat (w.toNat / 2))
      obtain ⟨f4, e4⟩ := ShellAt.step_shr (P := cbAt ce) (b := 13) (j := 0) hb13
        (by cbb ce 13 (Bytes.BBk.block_tag_nat _ hkind)) c2 f3
      let c3 := c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
      have e5 := ShellAt.step_jump (P := cbAt ce) (b := 13) hb13 (t := UInt32.ofNat 14)
        (by cbb ce 13 (Bytes.BBk.block_tag_nat _ hkind)) (s := ⟨c3, (cbAt ce).addr 13 1, f4⟩)
        (by cbb ce 13 (Bytes.BBk.block_tag_nat _ hkind))
      rcases TraceN.through (run_comp (run_one e4) (run_one e5)) ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 1 0 (renderPlain .nat (w.toNat / 2))
      exact cb_render_path ce hkind (v := w.toNat / 2) (by omega) (hax3 c3 rfl) hrbp hrsp ht2
    | enum k =>
      have hklt : k < 2 ^ 31 := by
        have hr := (cbFileFacts ce).resultOk
        rw [hkind] at hr
        simp only [Bytes.resultKindOk, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact hr.2
      have hseK : signExtend32 (UInt32.ofNat k) = UInt64.ofNat k := by
        have hk32 : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (by show k < 4294967296; omega)
        have hlt32 : UInt32.ofNat k < 2147483648 := by
          rw [UInt32.lt_iff_toNat_lt, hk32]; show k < 2147483648; omega
        simp only [signExtend32, hlt32, ↓reduceIte]
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64, hk32, toNat_small (by omega)]
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · by_cases hlt : w.toNat / 2 < k
        · have hok : plainResultOk (.enum k) w = true := by simp [plainResultOk, hodd, hlt]
          rw [hok]; simp only [↓reduceIte]; exact writeSeq_nil 1 0 (renderPlain (.enum k) (w.toNat / 2))
        · have hnok : plainResultOk (.enum k) w = false := by simp [plainResultOk, hlt]
          rw [hnok]; simp only [Bool.false_eq_true, ↓reduceIte]; exact writeSeq_nil 2 _ _
      obtain ⟨f4, e4⟩ := ShellAt.step_shr (P := cbAt ce) (b := 13) (j := 0) hb13
        (by cbb ce 13 (Bytes.BBk.block_tag_enum _ k hkind)) c2 f3
      let c3 := c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
      have hax3' := hax3 c3 rfl
      by_cases hlt : w.toNat / 2 < k
      · have hok : plainResultOk (.enum k) w = true := by simp [plainResultOk, hodd, hlt]
        rw [hok]; simp only [↓reduceIte]
        have hgeF : Condition.holds .unsignedGe .w64 (c3.readReg .rax) (signExtend32 (UInt32.ofNat k)) = false := by
          rw [hax3', hseK, cb_holds_unsignedGe, toNat_small (by omega), toNat_small (by omega)]
          exact decide_eq_false (by omega)
        obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 13) (j := 1) hb13
          (by cbb ce 13 (Bytes.BBk.block_tag_enum _ k hkind))
          (by cbb ce 13 (Bytes.BBk.block_tag_enum _ k hkind)) c3 f4 hgeF
        rcases TraceN.through (run_comp (run_one e4) e5) ht1 with rfl | ⟨-, ht2⟩
        · exact writeSeq_nil 1 0 (renderPlain (.enum k) (w.toNat / 2))
        exact cb_render_path ce hkind (v := w.toNat / 2) (by omega) hax3' hrbp hrsp ht2
      · have hnok : plainResultOk (.enum k) w = false := by simp [plainResultOk, hlt]
        rw [hnok]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hgeT : Condition.holds .unsignedGe .w64 (c3.readReg .rax) (signExtend32 (UInt32.ofNat k)) = true := by
          rw [hax3', hseK, cb_holds_unsignedGe, toNat_small (by omega), toNat_small (by omega)]
          exact decide_eq_true (by omega)
        obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 13) (j := 1) hb13
          (by cbb ce 13 (Bytes.BBk.block_tag_enum _ k hkind))
          (by cbb ce 13 (Bytes.BBk.block_tag_enum _ k hkind)) c3 f4 hgeT
        rcases TraceN.through (run_comp (run_one e4) e5) ht1 with rfl | ⟨-, ht2⟩
        · exact writeSeq_nil 2 _ _
        exact cb_report_path_at ce .notValue rfl (core := c3) hfile ht2
  · have heven : w.toNat % 2 = 0 := by omega
    have hcx0 : c2.readReg .rcx = 0 := UInt64.toNat_inj.mp (by rw [hcx]; exact heven)
    have hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = true := by
      rw [hcx0]; decide
    obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cbAt ce) (b := 12) (j := 3) hb12 (by rw [h12.1]; rfl)
      h12.2 c2 f2 hcond htgt
    have hregs : ∀ r, r ≠ .rax → r ≠ .rcx → c2.readReg r = core.readReg r := by
      intro r h1 h2
      cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    cases hkind : input.result with
    | nat =>
      rw [hkind] at e3
      refine .inr (.inr ⟨heven, rfl, ?_⟩)
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · exact .inl rfl
      exact .inr ⟨c2, f3, _, ht1, rfl, hregs⟩
    | enum k =>
      rw [hkind] at e3
      refine .inr (.inl ⟨heven, fun h => ResultKind.noConfusion h, ?_⟩)
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · exact writeSeq_nil 2 _ _
      exact cb_report_path_at ce .notValue rfl (core := c2) hfile ht1

/-! ## Big-`Nat` render output block (`B.render0 + RB.output`) -/

private theorem cb_line_call {b : Nat} (hb : b < (cbAt ce).prog.blocks.size)
    (hblk : blockAt (cbAt ce).prog b =
      ⟨#[SB.mR .rdx .rbx, SB.subR .rdx .rsi, SB.mI .rdi 1,
         Cells.CB.callB Bytes.B.write, SB.mI .rdi 0], SB.jmp Bytes.B.exit⟩)
    {k : Core} {fl : ByteEval.Flags} {v : Nat}
    (hdi : k.readReg .rdi = 1)
    (hrsp : k.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hlo : input.layout.regionStart ≤ (k.readReg .rsi).toNat)
    (hhi : (k.readReg .rsi).toNat + (natDecimal v ++ [10]).length < 2 ^ 64)
    (hdx : (k.readReg .rdx).toNat = (renderPlain .nat v).length)
    (hslice : slice k.memory (k.readReg .rsi) (natDecimal v ++ [10]).length = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht1 : TraceN ce.bytes n ⟨k, (cbAt ce).addr b 3, fl⟩ σ) :
    PrintsResult .nat v σ := by
  have hL := cbLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have ecall := ShellAt.step_call (P := cbAt ce) (b := b) (j := 3) hb
    (t := UInt32.ofNat 18) (by rw [hblk]; rfl) (s := ⟨k, (cbAt ce).addr b 3, fl⟩) rfl
  cases hw : k.memory.write64? (k.readReg .rsp - 8) ((cbAt ce).addr b (3 + 1)) with
  | error f =>
    rw [hw] at ecall
    have := TraceN.nil_of_step_fault ecall ht1
    subst this
    exact writeSeq_nil 1 0 (renderPlain .nat v)
  | ok mem' =>
    rw [hw] at ecall
    rcases TraceN.through (run_one ecall) ht1 with rfl | ⟨-, ht2⟩
    · exact writeSeq_nil 1 0 (renderPlain .nat v)
    have hmemEq : mem' = k.memory.write .w64 (UInt64.ofNat input.layout.shellTop - 8) ((cbAt ce).addr b (3 + 1)) := by
      rw [hrsp] at hw; exact write?_ok hw
    have hsub8 : (UInt64.ofNat input.layout.shellTop - 8).toNat = input.layout.shellTop - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega),
        show (8 : Word).toNat = 8 from rfl]; omega), toNat_small (by omega)]; rfl
    have hslice' : slice mem' (k.readReg .rsi) (renderPlain .nat v).length = renderPlain .nat v := by
      show slice mem' (k.readReg .rsi) (natDecimal v ++ [10]).length = natDecimal v ++ [10]
      rw [← hslice, hmemEq]
      apply List.ext_getElem
      · simp only [slice_length]
      · intro i h1 _
        simp only [slice, List.getElem_map, List.getElem_range]
        rw [write_bytes_apart]
        intro j hj heq
        have hi : i < (natDecimal v ++ [10]).length := by simpa [slice_length] using h1
        have h3 := congrArg UInt64.toNat heq
        rw [toNat_add_small _ i (by omega), toNat_add_small _ j (by simp [Width.bytes] at hj; omega), hsub8] at h3
        simp [Width.bytes] at hj; omega
    have hretW : mem'.read64 (UInt64.ofNat input.layout.shellTop - 8) = (cbAt ce).addr b (3 + 1) := by
      rw [hmemEq]; exact write_read64_same _ _ _
    rw [hrsp] at ht2
    exact cb_write_loop ce _ (fd := 1) (status := 0) (retAddr := (cbAt ce).addr b (3 + 1))
      (rest := renderPlain .nat v)
      (s := ⟨{ k.setReg .rsp (UInt64.ofNat input.layout.shellTop - 8) with memory := mem' }, (cbAt ce).addr 18 0, fl⟩)
      rfl hdi hdx hslice' rfl hretW
      (fun c' fl' n' σ' _ _ _ _ ht' => by
        have ea := ShellAt.step_movI (P := cbAt ce) (b := b) (j := 3 + 1) hb (r := .rdi) (v := 0)
          (by rw [hblk]; rfl) c' fl'
        have eb := ShellAt.step_jump (P := cbAt ce) (b := b) hb (t := UInt32.ofNat 17)
          (by rw [hblk]; rfl) (s := ⟨c'.setReg .rdi 0, (cbAt ce).addr b (3 + 1 + 1), fl'⟩)
          (by rw [hblk]; rfl)
        rcases TraceN.through (run_comp (run_one ea) (run_one eb)) ht' with rfl | ⟨-, ht''⟩
        · exact List.nil_prefix
        · exact cb_exit_path ce (s := ⟨c'.setReg .rdi 0, (cbAt ce).addr 17 0, fl'⟩) rfl ht'')
      ht2

theorem cb_output_big {c : Core} {fl : ByteEval.Flags} {v : Nat}
    (hrsp : c.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hlo : input.layout.regionStart ≤ (c.readReg .rsi).toNat)
    (hle : (c.readReg .rsi).toNat ≤ (c.readReg .rbx).toNat)
    (hslice : slice c.memory (c.readReg .rsi) ((c.readReg .rbx).toNat - (c.readReg .rsi).toNat) =
      natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cbAt ce).addr (B.render0 + Cells.RB.output) 0, fl⟩ σ) :
    PrintsResult .nat v σ := by
  have hR := cbRenderAt ce
  have hb : B.render0 + Cells.RB.output < (cbAt ce).prog.blocks.size := by
    have := hR.1; simp [Cells.RB.count, Cells.RB.output] at this ⊢; omega
  have hblk : blockAt (cbAt ce).prog (B.render0 + Cells.RB.output) =
      ⟨#[SB.mR .rdx .rbx, SB.subR .rdx .rsi, SB.mI .rdi 1,
         Cells.CB.callB Bytes.B.write, SB.mI .rdi 0], SB.jmp Bytes.B.exit⟩ := by
    rw [hR.2 Cells.RB.output (by decide)]
    exact Cells.render_output B.render0 renderTargets input.layout.regionStart (Bytes.heapEnd input.layout)
  have hlen : (natDecimal v ++ [10]).length = (c.readReg .rbx).toNat - (c.readReg .rsi).toNat := by
    have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
  have e0 := ShellAt.step_movR (P := cbAt ce) (b := B.render0 + Cells.RB.output) (j := 0) hb
    (d := .rdx) (s := .rbx) (by rw [hblk]; rfl) c fl
  let k0 := c.setReg .rdx (c.readReg .rbx)
  obtain ⟨f1, e1⟩ := ShellAt.step_alu (P := cbAt ce) (b := B.render0 + Cells.RB.output) (j := 1) hb
    (by rw [hblk]; rfl) k0 fl
  let k1 := k0.writeReg .w64 .rdx (AluOp.sub.eval (k0.readReg .rdx) (k0.readReg .rsi))
  have e2 := ShellAt.step_movI (P := cbAt ce) (b := B.render0 + Cells.RB.output) (j := 2) hb
    (r := .rdi) (v := 1) (by rw [hblk]; rfl) k1 f1
  let k2 := k1.setReg .rdi 1
  rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1) (run_one e2))) ht with rfl | ⟨-, ht1⟩
  · exact writeSeq_nil 1 0 (renderPlain .nat v)
  have hdx : (k2.readReg .rdx).toNat = (renderPlain .nat v).length := by
    have hk2 : k2.readReg .rdx = c.readReg .rbx - c.readReg .rsi := rfl
    rw [hk2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)]
    exact hlen.symm
  have hhi : (k2.readReg .rsi).toNat + (natDecimal v ++ [10]).length < 2 ^ 64 := by
    have : (c.readReg .rbx).toNat < 2 ^ 64 := (c.readReg .rbx).toBitVec.isLt
    show (c.readReg .rsi).toNat + _ < _; omega
  exact cb_line_call ce hb hblk (k := k2) rfl hrsp hlo hhi hdx (by rw [hlen]; exact hslice) ht1

/-! ## Big-`Nat` readback and rendering from `B.render0` -/

omit ce in
private theorem lirView_bytes (D : Driver) {m₁ m₂ : Memory} (h : m₁.bytes = m₂.bytes) :
    D.lirView m₁ = D.lirView m₂ := by
  simp only [Driver.lirView, h]

/-- From `B.render0` with an even word at `.nat`: satisfies `ResArmsBytes` for the model's
`observeBig` of that word. -/
theorem cb_render_arms {r : Linked.Root} (hrm : Plain.PlainRootMatches input r)
    (hkind : input.result = .nat) (L : Linked) (s₀ : ByteEval.State)
    (hLD : L.driver = cbInitDriver ce s₀)
    {mem : Memory} {c : Core} {fl : ByteEval.Flags} (hbytes : c.memory.bytes = mem.bytes)
    (hfile : FileIn (cbAt ce) c.memory)
    (hrsp : c.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heven : (c.readReg .rdx).toNat % 2 = 0)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cbAt ce).addr B.render0 0, fl⟩ σ) :
    ResArmsBytes input.result (.ok (L.observeBig r (c.readReg .rdx) mem)) σ := by
  have hobs := obs_nat hrm L hkind (c.readReg .rdx) mem
  rw [hLD, ← lirView_bytes _ hbytes] at hobs
  rw [hobs, hkind]
  have hP := cb_renderAt_driver ce s₀
  have hE := cbInitDriver_end ce s₀
  have hreg := cbInitDriver_region ce s₀
  rcases readNat_run hP (by decide) (by decide) (by omega) (core := c) (fl := fl) heven with hRN | ⟨m, hf⟩
  · cases hrb : Rt.readbackNatWord ((cbInitDriver ce s₀).lirView c.memory) (c.readReg .rdx) with
    | none =>
      rw [hrb] at hRN
      obtain ⟨k, c', fl', hrun, hmem, -⟩ := hRN
      rcases TraceN.through hrun ht with rfl | ⟨-, ht'⟩
      · exact resArmsBytes_nil _ _
      exact .inr (.inl ⟨.inl rfl, cb_report_path_at ce .notValue rfl (hmem ▸ hfile) ht'⟩)
    | some v =>
      rw [hrb] at hRN
      obtain ⟨ls, k, c', fl', hrun, hmem, hr8, hr9, hls, hcan, hv, hlo, hhi, hkeep⟩ := hRN
      rcases TraceN.through hrun ht with rfl | ⟨-, ht'⟩
      · exact resArmsBytes_nil _ _
      rw [← hmem] at hls
      have hE62 : (cbInitDriver ce s₀).region.toNat + (cbInitDriver ce s₀).size.toNat < 2 ^ 62 := by
        have hL := cbLayout_numbers ce; have hB := cbBuffer_numbers ce; omega
      obtain ⟨hroom, hnoroom⟩ := renderBig_run hP (by decide) (by decide) hE62 (core := c') (fl := fl')
        hr8 hr9 hls hcan hlo hhi
      by_cases hneed : 20 * ls.length + 64 ≤
          (cbInitDriver ce s₀).region.toNat + (cbInitDriver ce s₀).size.toNat -
            ((c.readReg .rdx).toNat + 24 + 8 * ls.length) ∨
          20 * ls.length + 64 ≤ (c.readReg .rdx).toNat - (cbInitDriver ce s₀).region.toNat
      · rcases hroom hneed with ⟨k2, c2, fl2, hrun2, hrsi, hrbx, hrbxEnd, hslice, -, -, -, hkeep2⟩ | ⟨m, hf⟩
        · rcases TraceN.through hrun2 ht' with rfl | ⟨-, ht2⟩
          · exact resArmsBytes_nil _ _
          have hrsp2 : c2.readReg .rsp = UInt64.ofNat input.layout.shellTop := by
            rw [hkeep2 .rsp (by decide), hkeep .rsp (by decide), hrsp]
          have hlen : (c2.readReg .rbx).toNat - (c2.readReg .rsi).toNat =
              (Plain.natDecimal (Rt.limbsToNatList ls)).length + 1 := by omega
          have hprint := cb_output_big ce hrsp2 (hreg.1 ▸ hrsi) (by omega)
            (by rw [hlen]; exact hslice) ht2
          rw [hv] at hprint hlen
          have : (c2.readReg .rbx).toNat ≤ (cbInitDriver ce s₀).region.toNat + (cbInitDriver ce s₀).size.toNat := hrbxEnd
          exact .inl ⟨v, rfl, .inl ⟨hprint, .inr (by simp [renderPlain]; omega)⟩⟩
        · rw [TraceN.nil_of_faults hf ht']
          exact resArmsBytes_nil _ _
      · obtain ⟨k2, c2, fl2, hrun2, hmem2, -⟩ := hnoroom hneed
        rcases TraceN.through hrun2 ht' with rfl | ⟨-, ht2⟩
        · exact resArmsBytes_nil _ _
        have hrep := cb_report_path_at ce .heap rfl (by rw [hmem2, hmem]; exact hfile) ht2
        exact .inl ⟨v, rfl, .inr ⟨hv ▸ canonical_ge hcan, hrep⟩⟩
  · rw [TraceN.nil_of_faults hf ht]
    exact resArmsBytes_nil _ _

end

end IxCC.X86.Exe.CellsBytes
