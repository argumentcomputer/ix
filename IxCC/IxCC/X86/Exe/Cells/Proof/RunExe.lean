import IxCC.X86.Exe.Cells.Proof.RunSpec
import IxCC.X86.Exe.Plain.Proof.Report

/-! # `--exe`'s exit-bound paths, in any shell holding its blocks

For a shell `P` with `ExeAt P s` (the cells shell: `cellsExeAt`), every trace from:
- block 17 (`exit`) is a prefix of the exit (`exe_exit_path`);
- block 18 (`write`, with blocks 19–22 and 47) is a prefix of a `WriteSeq` (`exe_write_loop`, the
  return address on the stack at any `sp`);
- a message block is the message's report (`exe_report_path`);
- block 33 (`fail`, with blocks 34–36) is the report of the status's message (`exe_fail_path`);
- block 0 (`prctl`, `seccomp`) is a refusal, a prefix of `started`, or `started` followed by a
  trace from block 2 (`exe_confine_run`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (WriteSeq writeSeq_nil ReportsMsg PlainRefused failMessage
  plain_message_end_le plain_messageAt_fst plain_dataBytes_message)
open SB CB

/-- Rewrites block `b` of an `ExeAt` shell to `--exe`'s block and then to `l`'s literal. -/
local macro "eb " h:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [ExeAt.block $h $b (by decide) (by decide) (by decide) (by decide) (by decide), $l:term]; try rfl))

section
variable {P : ShellAt} {s : Spec}

/-! ## Message bytes -/

theorem exe_message_slice (hE : ExeAt P s) (m : Message) {mem : Memory} (hfile : FileIn P mem) :
    slice mem (UInt64.ofNat (messageAt s.arity s.data m).1) (messageAt s.arity s.data m).2 =
      (m.text s.arity).toUTF8.toList := by
  have hend := plain_message_end_le s.arity s.data m
  have hP := plain_messageAt_fst s.arity s.data m
  have hlen : (messageAt s.arity s.data m).2 = (m.text s.arity).utf8ByteSize := rfl
  have hlo := hE.dataLo
  apply List.ext_getElem
  · rw [slice_length, text_length, hlen]
  · intro i h1 _
    have hi : i < (m.text s.arity).utf8ByteSize := by rw [slice_length, hlen] at h1; exact h1
    have hlt : (messageAt s.arity s.data m).1 - s.data + i < (X86.Exe.dataBytes s.arity s.data).size := by
      omega
    have hidx := hE.data _ hlt
    rw [plain_dataBytes_message _ _ m hi] at hidx
    have hin : s.data - fileBase + ((messageAt s.arity s.data m).1 - s.data + i) < P.image.size := by
      have h := hidx
      rw [byteArray_getElem?] at h
      exact (Array.getElem?_eq_some_iff.mp h).1
    simp only [slice, List.getElem_map, List.getElem_range]
    rw [← UInt64.ofNat_add,
      show (messageAt s.arity s.data m).1 + i =
        fileBase + (s.data - fileBase + ((messageAt s.arity s.data m).1 - s.data + i)) by omega]
    rw [hfile _ hin, getElem!_of_getElem? hidx]

theorem exe_message_length_lt (hE : ExeAt P s) (m : Message) :
    (messageAt s.arity s.data m).2 < 2 ^ 64 := by
  have hend := plain_message_end_le s.arity s.data m
  have hP := plain_messageAt_fst s.arity s.data m
  have hfit := P.fit
  by_cases h0 : (messageAt s.arity s.data m).2 = 0
  · rw [h0]; decide
  · have hlt : (messageAt s.arity s.data m).1 - s.data + ((messageAt s.arity s.data m).2 - 1) <
        (X86.Exe.dataBytes s.arity s.data).size := by omega
    have hidx := hE.data _ hlt
    have hsome : ((X86.Exe.dataBytes s.arity s.data)[(messageAt s.arity s.data m).1 - s.data +
        ((messageAt s.arity s.data m).2 - 1)]?).isSome = true := by
      rw [byteArray_getElem?]
      exact Option.isSome_iff_exists.mpr ⟨_, Array.getElem?_eq_getElem (by
        have : (X86.Exe.dataBytes s.arity s.data).size = (X86.Exe.dataBytes s.arity s.data).data.size := rfl
        omega)⟩
    rw [← hidx, byteArray_getElem?] at hsome
    have hin := (Array.getElem?_eq_some_iff.mp (Option.get_mem hsome)).1
    have : P.image.size = P.image.data.size := rfl
    omega

/-! ## `exit` (block 17) -/

theorem exe_exit_path (hE : ExeAt P s) {st : ByteEval.State} (hrip : st.rip = P.addr 17 0)
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n st σ) :
    σ <+: [.exit (st.core.readReg .rdi)] := by
  obtain ⟨c, r, f⟩ := st
  change r = _ at hrip
  subst hrip
  have e1 := ShellAt.step_movI (P := P) (b := 17) (j := 0) hE.lt (r := .rax) (v := 60)
    (by eb hE 17 Plain.PB.block_exit) c f
  rcases TraceN.through (run_one e1) ht with rfl | ⟨-, ht'⟩
  · exact List.nil_prefix
  · obtain ⟨hd, hb, -⟩ := ShellAt.syscall_at (P := P) (b := 17) (j := 1) hE.lt
      (by eb hE 17 Plain.PB.block_exit) (s := ⟨c.setReg .rax (UInt64.ofNat 60), P.addr 17 1, f⟩) rfl
    exact TraceN.exit (s := ⟨c.setReg .rax (UInt64.ofNat 60), P.addr 17 1, f⟩) hd hb rfl ht'

/-! ## The `write` loop (blocks 18–22, 47) -/

private theorem exe_writeErr_path (hE : ExeAt P s) {c : Core} {f : ByteEval.Flags}
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨c, P.addr 22 0, f⟩ σ) :
    σ <+: [.exit (UInt64.ofNat writeFailed)] := by
  have e1 := ShellAt.step_movI (P := P) (b := 22) (j := 0) hE.lt (r := .rdi) (v := writeFailed)
    (by eb hE 22 Plain.PB.block_writeErr) c f
  have e2 := ShellAt.step_jump (P := P) (b := 22) hE.lt (t := UInt32.ofNat 17)
    (by eb hE 22 Plain.PB.block_writeErr)
    (s := ⟨c.setReg .rdi (UInt64.ofNat writeFailed), P.addr 22 1, f⟩)
    (by eb hE 22 Plain.PB.block_writeErr)
  rcases TraceN.through (run_comp (run_one e1) (run_one e2)) ht with rfl | ⟨-, ht'⟩
  · exact List.nil_prefix
  · exact exe_exit_path hE (st := ⟨c.setReg .rdi (UInt64.ofNat writeFailed), P.addr 17 0, f⟩) rfl ht'

/-- **The `write` loop**: from block 18 with `fd` in `rdi`, `rest` at `[rsi, rsi + rdx)` and the
return address `retAddr` at `rsp = sp`, given that the caller exits with `status` after the
return, every trace is a prefix of a `WriteSeq fd status rest`. -/
theorem exe_write_loop (hE : ExeAt P s) : ∀ (n : Nat) {fd : Word} {status : Nat} {sp retAddr : Word}
    {rest : List UInt8} {st : ByteEval.State} {σ : List Sys},
    st.rip = P.addr 18 0 →
    st.core.readReg .rdi = fd →
    (st.core.readReg .rdx).toNat = rest.length →
    slice st.core.memory (st.core.readReg .rsi) rest.length = rest →
    st.core.readReg .rsp = sp →
    st.core.memory.read64 sp = retAddr →
    (∀ (c' : Core) (fl' : ByteEval.Flags) (n' : Nat) (σ' : List Sys),
      n' ≤ n →
      c'.memory = st.core.memory →
      c'.readReg .rsp = sp + 8 →
      c'.readReg .r15 = st.core.readReg .r15 →
      TraceN P.image n' ⟨c', retAddr, fl'⟩ σ' →
      σ' <+: [.exit (UInt64.ofNat status)]) →
    TraceN P.image n st σ →
    ∃ ok full, WriteSeq fd status rest ok full ∧ σ <+: full := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fd status sp retAddr rest st σ hrip hdi hdx hbytes hrsp hret hcont ht
    by_cases hemp : rest = []
    · subst hemp
      have hdx0 : st.core.readReg .rdx = 0 := UInt64.toNat_inj.mp hdx
      have h0 : Condition.holds .eq .w64 (st.core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
        rw [hdx0]; decide
      obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := P) (b := 18) (j := 0) hE.lt (by eb hE 18 Plain.PB.block_write)
        (by eb hE 18 Plain.PB.block_write) st.core st.flags h0
      have e1' : ByteEval.run P.image fetchBase 2 st = .ok ⟨st.core, P.addr 21 0, f1⟩ := by
        rw [show st = ⟨st.core, P.addr 18 0, st.flags⟩ from by rw [← hrip]]; exact e1
      rcases TraceN.through e1' ht with rfl | ⟨hn1, ht1⟩
      · exact ⟨true, _, .done, List.nil_prefix⟩
      have eret := ShellAt.step_ret (P := P) (b := 21) hE.lt (by eb hE 21 Plain.PB.block_writeRet)
        (s := ⟨st.core, P.addr 21 0, f1⟩) (by eb hE 21 Plain.PB.block_writeRet)
      cases hr64 : st.core.memory.read64? (st.core.readReg .rsp) with
      | error f =>
        rw [hr64] at eret
        have := TraceN.nil_of_step_fault eret ht1
        subst this
        exact ⟨true, _, .done, List.nil_prefix⟩
      | ok target =>
        rw [hr64] at eret
        have htgt : target = retAddr := by
          rw [read64?_value hr64, hrsp, hret]
        subst htgt
        rcases TraceN.through (run_one eret) ht1 with rfl | ⟨hn2, ht2⟩
        · exact ⟨true, _, .done, List.nil_prefix⟩
        have hdone := hcont (st.core.setReg .rsp (st.core.readReg .rsp + 8)) f1 (n - 2 - 1) σ
          (by omega) rfl (by show st.core.readReg .rsp + 8 = _; rw [hrsp]) rfl ht2
        exact ⟨true, _, .done, hdone⟩
    · have hdxNe : st.core.readReg .rdx ≠ 0 := by
        intro h0
        have : rest.length = 0 := by rw [← hdx, h0]; rfl
        exact hemp (List.eq_nil_of_length_eq_zero this)
      have hcond : Condition.holds .eq .w64 (st.core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by
        have hz : signExtend32 (UInt32.ofNat 0) = 0 := by decide
        rw [hz, holds_eq]
        simpa using hdxNe
      obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := P) (b := 18) (j := 0) hE.lt (by eb hE 18 Plain.PB.block_write)
        (by eb hE 18 Plain.PB.block_write) st.core st.flags hcond
      have e1' : ByteEval.run P.image fetchBase 3 st = .ok ⟨st.core, P.addr 19 0, f1⟩ := by
        rw [show st = ⟨st.core, P.addr 18 0, st.flags⟩ from by rw [← hrip]]; exact e1
      rcases TraceN.through e1' ht with rfl | ⟨hn1, ht1⟩
      · exact writeSeq_nil fd status rest
      have e2 := ShellAt.step_movI (P := P) (b := 19) (j := 0) hE.lt (r := .rax) (v := 1)
        (by eb hE 19 Plain.PB.block_writeSys) st.core f1
      let k1 := st.core.setReg .rax (UInt64.ofNat 1)
      rcases TraceN.through (run_one e2) ht1 with rfl | ⟨hn2, ht2⟩
      · exact writeSeq_nil fd status rest
      obtain ⟨hd, hb, hnext⟩ := ShellAt.syscall_at (P := P) (b := 19) (j := 1) hE.lt
        (by eb hE 19 Plain.PB.block_writeSys) (s := ⟨k1, P.addr 19 1, f1⟩) rfl
      rcases TraceN.write (s := ⟨k1, P.addr 19 1, f1⟩) hd hb rfl ht2 with
        rfl | ⟨r, rcx, r11, fl2, σ2, rfl, hrcount, hn3, ht3⟩
      · exact writeSeq_nil fd status rest
      have hdi1 : k1.readReg .rdi = fd := hdi
      have hsi1 : k1.readReg .rsi = st.core.readReg .rsi := rfl
      have hdx1 : k1.readReg .rdx = st.core.readReg .rdx := rfl
      have hmem1 : k1.memory = st.core.memory := rfl
      have hslice1 : slice k1.memory (k1.readReg .rsi) (k1.readReg .rdx).toNat = rest := by
        rw [hmem1, hsi1, hdx1, hdx, hbytes]
      rw [hdi1, hslice1]
      let s3 := returned ⟨k1, P.addr 19 1, f1⟩ r rcx r11 fl2
      have hs3rip : s3.rip = P.addr 19 2 := hnext
      have hs3ax : s3.core.readReg .rax = r := rfl
      have hs3dx : s3.core.readReg .rdx = st.core.readReg .rdx := rfl
      have hs3di : s3.core.readReg .rdi = fd := hdi
      have hs3sp : s3.core.readReg .rsp = sp := hrsp
      have hs3r15 : s3.core.readReg .r15 = st.core.readReg .r15 := rfl
      have hs3mem : s3.core.memory = st.core.memory := rfl
      by_cases hbad : r.toNat = 0 ∨ 2 ^ 63 ≤ r.toNat
      · have hle : Condition.holds .signedLe .w64 (s3.core.readReg .rax) (signExtend32 (UInt32.ofNat 0)) = true := by
          rw [hs3ax, signedLe_zero]; exact decide_eq_true hbad
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := P) (b := 19) (j := 2) hE.lt (by eb hE 19 Plain.PB.block_writeSys)
          (by eb hE 19 Plain.PB.block_writeSys) s3.core s3.flags hle
        have e3' : ByteEval.run P.image fetchBase 2 s3 = .ok ⟨s3.core, P.addr 22 0, f3⟩ := by
          rw [show s3 = ⟨s3.core, P.addr 19 2, s3.flags⟩ from by rw [← hs3rip]]; exact e3
        rcases TraceN.through e3' ht3 with rfl | ⟨-, ht4⟩
        · exact ⟨false, _, .refused hemp (by rcases hbad with h | h; exact .inl h; exact .inr (.inl h)),
            ⟨[_], rfl⟩⟩
        have hex := exe_writeErr_path hE ht4
        exact ⟨false, _, .refused hemp (by rcases hbad with h | h; exact .inl h; exact .inr (.inl h)),
          List.cons_prefix_cons.mpr ⟨rfl, hex⟩⟩
      · have hpos : 0 < r.toNat := by omega
        have hlt63 : r.toNat < 2 ^ 63 := by omega
        have hle_false : Condition.holds .signedLe .w64 (s3.core.readReg .rax) (signExtend32 (UInt32.ofNat 0)) = false := by
          rw [hs3ax, signedLe_zero]; exact decide_eq_false hbad
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := P) (b := 19) (j := 2) hE.lt (by eb hE 19 Plain.PB.block_writeSys)
          (by eb hE 19 Plain.PB.block_writeSys) s3.core s3.flags hle_false
        have e3' : ByteEval.run P.image fetchBase 3 s3 = .ok ⟨s3.core, P.addr 20 0, f3⟩ := by
          rw [show s3 = ⟨s3.core, P.addr 19 2, s3.flags⟩ from by rw [← hs3rip]]; exact e3
        have hle_r : r.toNat ≤ rest.length := by
          have := hrcount hlt63; rw [hdx1, hdx] at this; exact this
        rcases TraceN.through e3' ht3 with rfl | ⟨hn4, ht4⟩
        · obtain ⟨ok, full', hw', hp'⟩ := writeSeq_nil fd status (rest.drop r.toNat)
          exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
        have hgt_false : Condition.holds .unsignedGt .w64 (s3.core.readReg .rax) (s3.core.readReg .rdx) = false := by
          rw [hs3ax, hs3dx, holds_unsignedGt, hdx]
          exact decide_eq_false (by omega)
        obtain ⟨f4, e4⟩ := ShellAt.run_cmpR (P := P) (b := 20) (j := 0) hE.lt (by eb hE 20 Plain.PB.block_writeAdv)
          (by eb hE 20 Plain.PB.block_writeAdv) s3.core f3 hgt_false
        rcases TraceN.through e4 ht4 with rfl | ⟨hn5, ht5⟩
        · obtain ⟨ok, full', hw', hp'⟩ := writeSeq_nil fd status (rest.drop r.toNat)
          exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
        obtain ⟨f5, e5⟩ := ShellAt.step_alu (P := P) (b := 47) (j := 0) hE.lt
          (by eb hE 47 Plain.PB.block_writeStep) s3.core f4
        let k5 := s3.core.writeReg .w64 .rsi (AluOp.add.eval (s3.core.readReg .rsi) (s3.core.readReg .rax))
        obtain ⟨f6, e6⟩ := ShellAt.step_alu (P := P) (b := 47) (j := 1) hE.lt
          (by eb hE 47 Plain.PB.block_writeStep) k5 f5
        let k6 := k5.writeReg .w64 .rdx (AluOp.sub.eval (k5.readReg .rdx) (k5.readReg .rax))
        have e7 := ShellAt.step_jump (P := P) (b := 47) hE.lt (t := UInt32.ofNat 18)
          (by eb hE 47 Plain.PB.block_writeStep) (s := ⟨k6, P.addr 47 2, f6⟩) (by eb hE 47 Plain.PB.block_writeStep)
        rcases TraceN.through (run_comp (run_one e5) (run_comp (run_one e6) (run_one e7))) ht5 with
          rfl | ⟨hn6, ht6⟩
        · obtain ⟨ok, full', hw', hp'⟩ := writeSeq_nil fd status (rest.drop r.toNat)
          exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
        have hk6_si : k6.readReg .rsi = st.core.readReg .rsi + UInt64.ofNat r.toNat := by
          simp only [k6, k5, Core.writeReg, Core.readReg, Core.setReg, Registers.set,
            AluOp.eval, UInt64.ofNat_toNat]
          rfl
        have hk6_dx : (k6.readReg .rdx).toNat = (rest.drop r.toNat).length := by
          have hsub : k6.readReg .rdx = st.core.readReg .rdx - r := by
            simp only [k6, k5, Core.writeReg, Core.readReg, Core.setReg, Registers.set, AluOp.eval]
            rfl
          rw [hsub, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hdx]; exact hle_r), hdx,
            List.length_drop]
        have hk6_mem : k6.memory = st.core.memory := hs3mem
        have hk6_slice : slice k6.memory (k6.readReg .rsi) (rest.drop r.toNat).length = rest.drop r.toNat := by
          rw [hk6_mem, hk6_si, List.length_drop]
          exact slice_drop hbytes r.toNat
        have hk6_di : k6.readReg .rdi = fd := hs3di
        have hk6_sp : k6.readReg .rsp = sp := hs3sp
        have hk6_r15 : k6.readReg .r15 = st.core.readReg .r15 := hs3r15
        have hlt_n : n - 3 - 1 - 1 - 3 - 3 - 3 < n := by omega
        obtain ⟨ok, full', hw', hp'⟩ := ih (n - 3 - 1 - 1 - 3 - 3 - 3) hlt_n
          (st := ⟨k6, P.addr 18 0, f6⟩) rfl hk6_di hk6_dx hk6_slice hk6_sp
          (by rw [hk6_mem]; exact hret)
          (fun c' fl' n' σ' hn' hm' hsp' hr15' ht' =>
            hcont c' fl' n' σ' (by omega) (by rw [hm', hk6_mem]) hsp' (by rw [hr15', hk6_r15]) ht')
          ht6
        exact ⟨ok, _, .step hemp hpos hle_r hw', List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩

/-! ## Reports (`B.message m` → `B.report`) -/

/-- From a message block with the file in memory, every trace is the message's report. -/
theorem exe_report_path (hE : ExeAt P s) (m : Message) {core : Core} {fl : ByteEval.Flags}
    (hfile : FileIn P core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr (X86.Exe.B.message m) 0, fl⟩ σ) :
    ReportsMsg s.arity m σ := by
  let a := (messageAt s.arity s.data m).1
  let len := (messageAt s.arity s.data m).2
  have hbm : X86.Exe.B.message m < 48 := Plain.PB.message_lt m
  have h38 : 38 ≤ X86.Exe.B.message m := by unfold X86.Exe.B.message; omega
  have hblk : blockAt P.prog (X86.Exe.B.message m) = blockAt (X86.Exe.shell s) (X86.Exe.B.message m) :=
    hE.block _ hbm (by omega) (by omega) (by omega) (by omega)
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have e1 := ShellAt.step_movI (P := P) (hE.lt hbm) (j := 0) (r := .rsi) (v := a)
    (by rw [hblk, Plain.PB.block_message]; rfl) core fl
  let k1 := core.setReg .rsi (UInt64.ofNat a)
  have e2 := ShellAt.step_movI (P := P) (hE.lt hbm) (j := 1) (r := .rdx) (v := len)
    (by rw [hblk, Plain.PB.block_message]; rfl) k1 fl
  let k2 := k1.setReg .rdx (UInt64.ofNat len)
  have e3 := ShellAt.step_movI (P := P) (hE.lt hbm) (j := 2) (r := .r15) (v := m.status)
    (by rw [hblk, Plain.PB.block_message]; rfl) k2 fl
  let k3 := k2.setReg .r15 (UInt64.ofNat m.status)
  have e4 := ShellAt.step_jump (P := P) (hE.lt hbm) (t := UInt32.ofNat 37) (by rw [hblk, Plain.PB.block_message])
    (s := ⟨k3, P.addr (X86.Exe.B.message m) 3, fl⟩) (by rw [hblk, Plain.PB.block_message]; rfl)
  have e5 := ShellAt.step_movI (P := P) (b := 37) (j := 0) hE.lt (r := .rsp) (v := s.layout.shellTop)
    (by eb hE 37 Plain.PB.block_report) k3 fl
  let k4 := k3.setReg .rsp (UInt64.ofNat s.layout.shellTop)
  have e6 := ShellAt.step_movI (P := P) (b := 37) (j := 1) hE.lt (r := .rdi) (v := 2)
    (by eb hE 37 Plain.PB.block_report) k4 fl
  let k5 := k4.setReg .rdi (UInt64.ofNat 2)
  have hrun := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
    (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6)))))
  rcases TraceN.through hrun ht with rfl | ⟨hn1, ht1⟩
  · exact writeSeq_nil 2 m.status ((m.text s.arity).toUTF8.toList)
  have ecall := ShellAt.step_call (P := P) (b := 37) (j := 2) hE.lt (t := UInt32.ofNat 18)
    (by eb hE 37 Plain.PB.block_report) (s := ⟨k5, P.addr 37 2, fl⟩) rfl
  cases hw : k5.memory.write64? (k5.readReg .rsp - 8) (P.addr 37 3) with
  | error f =>
    rw [hw] at ecall
    have := TraceN.nil_of_step_fault ecall ht1
    subst this
    exact writeSeq_nil 2 m.status ((m.text s.arity).toUTF8.toList)
  | ok mem' =>
    rw [hw] at ecall
    rcases TraceN.through (run_one ecall) ht1 with rfl | ⟨hn2, ht2⟩
    · exact writeSeq_nil 2 m.status ((m.text s.arity).toUTF8.toList)
    have hmemEq : mem' = core.memory.write .w64 (UInt64.ofNat s.layout.shellTop - 8) (P.addr 37 3) :=
      write?_ok hw
    have hfile' : FileIn P mem' := by
      intro i hi
      rw [hmemEq]
      have hbel := hE.below
      rw [write_bytes_apart]
      · exact hfile i hi
      · intro j hj heq
        simp [Width.bytes] at hj
        have h1 : (UInt64.ofNat (fileBase + i)).toNat = fileBase + i := toNat_small (by omega)
        have h2 : (UInt64.ofNat s.layout.shellTop - 8 + UInt64.ofNat j).toNat =
            s.layout.shellTop - 8 + j := by
          have hsub : (UInt64.ofNat s.layout.shellTop - 8).toNat = s.layout.shellTop - 8 := by
            rw [UInt64.toNat_sub_of_le]
            · rw [toNat_small (by omega), show (8 : Word).toNat = 8 from rfl]
            · rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (8 : Word).toNat = 8 from rfl]; omega
          rw [toNat_add_small _ j (by omega), hsub]
        have h3 := congrArg UInt64.toNat heq
        rw [h1, h2] at h3
        omega
    have hdx_len : (UInt64.ofNat len).toNat = ((m.text s.arity).toUTF8.toList).length := by
      rw [toNat_small (exe_message_length_lt hE m), text_length]; rfl
    have hslice := exe_message_slice hE m hfile'
    have hretW : mem'.read64 (UInt64.ofNat s.layout.shellTop - 8) = P.addr 37 3 := by
      rw [hmemEq]; exact write_read64_same _ _ _
    exact exe_write_loop hE (n - 6 - 1) (fd := 2) (status := m.status)
      (sp := UInt64.ofNat s.layout.shellTop - 8) (retAddr := P.addr 37 3)
      (rest := (m.text s.arity).toUTF8.toList)
      (st := ⟨{ k5.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with memory := mem' }, P.addr 18 0, fl⟩)
      rfl rfl hdx_len (by rw [text_length]; exact hslice) rfl hretW
      (fun c' fl' n' σ' _ _ _ hr15' ht' => by
        have ea := ShellAt.step_movR (P := P) (b := 37) (j := 3) hE.lt (d := .rdi) (s := .r15)
          (by eb hE 37 Plain.PB.block_report) c' fl'
        have eb' := ShellAt.step_jump (P := P) (b := 37) hE.lt (t := UInt32.ofNat 17)
          (by eb hE 37 Plain.PB.block_report) (s := ⟨c'.setReg .rdi (c'.readReg .r15), P.addr 37 4, fl'⟩)
          (by eb hE 37 Plain.PB.block_report)
        rcases TraceN.through (run_comp (run_one ea) (run_one eb')) ht' with rfl | ⟨-, ht''⟩
        · exact List.nil_prefix
        · have hr15'' : c'.readReg .r15 = UInt64.ofNat m.status := hr15'
          have hx := exe_exit_path hE (st := ⟨c'.setReg .rdi (c'.readReg .r15), P.addr 17 0, fl'⟩) rfl ht''
          rw [show (c'.setReg .rdi (c'.readReg .r15)).readReg .rdi = UInt64.ofNat m.status from hr15''] at hx
          exact hx)
      ht2

/-! ## The status dispatch (blocks 33–36) -/

/-- From block 33, every trace is the report of `rax`'s status's message. -/
theorem exe_fail_path (hE : ExeAt P s) {core : Core} {fl : ByteEval.Flags}
    (hfile : FileIn P core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 33 0, fl⟩ σ) :
    ReportsMsg s.arity (failMessage (core.readReg .rax)) σ := by
  let v := core.readReg .rax
  by_cases h1 : v = 1
  · have hm : failMessage v = .heap := by rw [h1]; rfl
    rw [hm]
    have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 1)) = true := by
      rw [h1]; decide
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := P) (b := 33) (j := 0) hE.lt (by eb hE 33 Plain.PB.block_fail)
      (by eb hE 33 Plain.PB.block_fail) core fl hc
    rcases TraceN.through e1 ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 Message.heap.status ((Message.heap.text s.arity).toUTF8.toList)
    exact exe_report_path hE .heap hfile ht1
  · have hc1 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 1)) = false := by
      rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide, holds_eq]
      simpa using h1
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := P) (b := 33) (j := 0) hE.lt (by eb hE 33 Plain.PB.block_fail)
      (by eb hE 33 Plain.PB.block_fail) core fl hc1
    rcases TraceN.through e1 ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    by_cases h2 : v = 2
    · have hm : failMessage v = .stack := by rw [h2]; rfl
      rw [hm]
      have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 2)) = true := by
        rw [h2]; decide
      obtain ⟨f2, e2⟩ := ShellAt.run_cmpI (P := P) (b := 34) (j := 0) hE.lt (by eb hE 34 Plain.PB.block_fail2)
        (by eb hE 34 Plain.PB.block_fail2) core f1 hc
      rcases TraceN.through e2 ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 2 _ _
      exact exe_report_path hE .stack hfile ht2
    · have hc2 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 2)) = false := by
        rw [show signExtend32 (UInt32.ofNat 2) = 2 by decide, holds_eq]
        simpa using h2
      obtain ⟨f2, e2⟩ := ShellAt.run_cmpI (P := P) (b := 34) (j := 0) hE.lt (by eb hE 34 Plain.PB.block_fail2)
        (by eb hE 34 Plain.PB.block_fail2) core f1 hc2
      rcases TraceN.through e2 ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 2 _ _
      by_cases h3 : v = 3
      · have hm : failMessage v = .natOverflow := by rw [h3]; rfl
        rw [hm]
        have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 3)) = true := by
          rw [h3]; decide
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := P) (b := 35) (j := 0) hE.lt (by eb hE 35 Plain.PB.block_fail3)
          (by eb hE 35 Plain.PB.block_fail3) core f2 hc
        rcases TraceN.through e3 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 2 _ _
        exact exe_report_path hE .natOverflow hfile ht3
      · have hc3 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 3)) = false := by
          rw [show signExtend32 (UInt32.ofNat 3) = 3 by decide, holds_eq]
          simpa using h3
        obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := P) (b := 35) (j := 0) hE.lt (by eb hE 35 Plain.PB.block_fail3)
          (by eb hE 35 Plain.PB.block_fail3) core f2 hc3
        rcases TraceN.through e3 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 2 _ _
        by_cases h4 : v = 4
        · have hm : failMessage v = .trap := by rw [h4]; rfl
          rw [hm]
          have hc : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 4)) = true := by
            rw [h4]; decide
          obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := P) (b := 36) (j := 0) hE.lt (by eb hE 36 Plain.PB.block_fail4)
            (by eb hE 36 Plain.PB.block_fail4) core f3 hc
          rcases TraceN.through e4 ht3 with rfl | ⟨-, ht4⟩
          · exact writeSeq_nil 2 _ _
          exact exe_report_path hE .trap hfile ht4
        · have hm : failMessage v = .abi := by simp [failMessage, h1, h2, h3, h4]
          rw [hm]
          have hc4 : Condition.holds .eq .w64 v (signExtend32 (UInt32.ofNat 4)) = false := by
            rw [show signExtend32 (UInt32.ofNat 4) = 4 by decide, holds_eq]
            simpa using h4
          obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := P) (b := 36) (j := 0) hE.lt (by eb hE 36 Plain.PB.block_fail4)
            (by eb hE 36 Plain.PB.block_fail4) core f3 hc4
          rcases TraceN.through e4 ht3 with rfl | ⟨-, ht4⟩
          · exact writeSeq_nil 2 _ _
          exact exe_report_path hE .abi hfile ht4

/-! ## Confinement (blocks 0 and 1) -/

/-- From block 0 with the file in memory: a refusal of `prctl` or `seccomp` (reported), a prefix
of `started`, or `started` followed by a trace from block 2 with the memory and `rsp` unchanged. -/
theorem exe_confine_run (hE : ExeAt P s) (core : Core) (fl : ByteEval.Flags)
    (hfile : FileIn P core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 0 0, fl⟩ σ) :
    PlainRefused s.arity s.data σ ∨
    σ <+: started s.data ∨
    ∃ core' fl' n' σ', σ = started s.data ++ σ' ∧
      TraceN P.image n' ⟨core', P.addr 2 0, fl'⟩ σ' ∧
      core'.memory = core.memory ∧ core'.readReg .rsp = core.readReg .rsp := by
  have e1 := ShellAt.step_movI (P := P) (b := 0) (j := 0) hE.lt (r := .rax) (v := 157) (by eb hE 0 Plain.PB.block_start) core fl
  let k1 := core.setReg .rax 157
  have e2 := ShellAt.step_movI (P := P) (b := 0) (j := 1) hE.lt (r := .rdi) (v := 38) (by eb hE 0 Plain.PB.block_start) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := ShellAt.step_movI (P := P) (b := 0) (j := 2) hE.lt (r := .rsi) (v := 1) (by eb hE 0 Plain.PB.block_start) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := ShellAt.step_movI (P := P) (b := 0) (j := 3) hE.lt (r := .rdx) (v := 0) (by eb hE 0 Plain.PB.block_start) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := ShellAt.step_movI (P := P) (b := 0) (j := 4) hE.lt (r := .r10) (v := 0) (by eb hE 0 Plain.PB.block_start) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := ShellAt.step_movI (P := P) (b := 0) (j := 5) hE.lt (r := .r8) (v := 0) (by eb hE 0 Plain.PB.block_start) k5 fl
  let k6 := k5.setReg .r8 0
  have hrun0 := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
    (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6)))))
  obtain ⟨hd0, hb0, hnext0⟩ := ShellAt.syscall_at (P := P) (b := 0) (j := 6) hE.lt
    (by eb hE 0 Plain.PB.block_start) (s := ⟨k6, P.addr 0 6, fl⟩) rfl
  rcases TraceN.through hrun0 ht with rfl | ⟨-, ht1⟩
  · exact .inr (.inl List.nil_prefix)
  rcases TraceN.prctl (s := ⟨k6, P.addr 0 6, fl⟩) hd0 hb0 rfl rfl ht1 with
    rfl | ⟨r, rcx, r11, fl1, σ1, rfl, -, ht2⟩
  · exact .inr (.inl List.nil_prefix)
  let s2 := returned ⟨k6, P.addr 0 6, fl⟩ r rcx r11 fl1
  by_cases hr : r = 0
  · subst hr
    obtain ⟨f3, e7⟩ := ShellAt.run_ifNz (P := P) (b := 0) (j := 7) hE.lt (by eb hE 0 Plain.PB.block_start)
      (by eb hE 0 Plain.PB.block_start) s2.core s2.flags (taken := false) rfl
    have e7' : ByteEval.run P.image fetchBase 3 s2 = .ok ⟨s2.core, P.addr 1 0, f3⟩ := by
      have hs2 : s2 = ⟨s2.core, P.addr 0 7, s2.flags⟩ := by unfold s2 returned; dsimp only; rw [hnext0]
      rw [hs2]; exact e7
    rcases TraceN.through e7' ht2 with rfl | ⟨-, ht3⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    have g1 := ShellAt.step_movI (P := P) (b := 1) (j := 0) hE.lt (r := .rax) (v := 317) (by eb hE 1 Plain.PB.block_seccomp) s2.core f3
    let m1 := s2.core.setReg .rax 317
    have g2 := ShellAt.step_movI (P := P) (b := 1) (j := 1) hE.lt (r := .rdi) (v := 1) (by eb hE 1 Plain.PB.block_seccomp) m1 f3
    let m2 := m1.setReg .rdi 1
    have g3 := ShellAt.step_movI (P := P) (b := 1) (j := 2) hE.lt (r := .rsi) (v := 0) (by eb hE 1 Plain.PB.block_seccomp) m2 f3
    let m3 := m2.setReg .rsi 0
    have g4 := ShellAt.step_movI (P := P) (b := 1) (j := 3) hE.lt (r := .rdx) (v := fprogAddr s.data)
      (by eb hE 1 Plain.PB.block_seccomp) m3 f3
    let m4 := m3.setReg .rdx (UInt64.ofNat (fprogAddr s.data))
    have hrun1 := run_comp (run_one g1) (run_comp (run_one g2) (run_comp (run_one g3) (run_one g4)))
    obtain ⟨hd1, hb1, hnext1⟩ := ShellAt.syscall_at (P := P) (b := 1) (j := 4) hE.lt
      (by eb hE 1 Plain.PB.block_seccomp) (s := ⟨m4, P.addr 1 4, f3⟩) rfl
    rcases TraceN.through hrun1 ht3 with rfl | ⟨-, ht4⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    rcases TraceN.seccomp (s := ⟨m4, P.addr 1 4, f3⟩) hd1 hb1 rfl rfl rfl ht4 with
      rfl | ⟨r2, rcx2, r112, fl2, σ2, rfl, -, ht5⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    let s3 := returned ⟨m4, P.addr 1 4, f3⟩ r2 rcx2 r112 fl2
    by_cases hr2 : r2 = 0
    · subst hr2
      obtain ⟨f4, e8⟩ := ShellAt.run_ifNz (P := P) (b := 1) (j := 5) hE.lt (by eb hE 1 Plain.PB.block_seccomp)
        (by eb hE 1 Plain.PB.block_seccomp) s3.core s3.flags (taken := false) rfl
      have e8' : ByteEval.run P.image fetchBase 3 s3 = .ok ⟨s3.core, P.addr 2 0, f4⟩ := by
        have hs3 : s3 = ⟨s3.core, P.addr 1 5, s3.flags⟩ := by unfold s3 returned; dsimp only; rw [hnext1]
        rw [hs3]; exact e8
      rcases TraceN.through e8' ht5 with rfl | ⟨-, ht6⟩
      · exact .inr (.inl (List.prefix_refl _))
      exact .inr (.inr ⟨s3.core, f4, _, σ2, rfl, ht6, rfl, rfl⟩)
    · have hne2 : (s3.core.readReg .rax != 0) = true := by
        change (r2 != 0) = true; simpa using hr2
      obtain ⟨f4, e8⟩ := ShellAt.run_ifNz (P := P) (b := 1) (j := 5) hE.lt (by eb hE 1 Plain.PB.block_seccomp)
        (by eb hE 1 Plain.PB.block_seccomp) s3.core s3.flags hne2
      have e8' : ByteEval.run P.image fetchBase 2 s3 = .ok ⟨s3.core, P.addr 46 0, f4⟩ := by
        have hs3 : s3 = ⟨s3.core, P.addr 1 5, s3.flags⟩ := by unfold s3 returned; dsimp only; rw [hnext1]
        rw [hs3]; exact e8
      rcases TraceN.through e8' ht5 with rfl | ⟨-, ht6⟩
      · exact .inl (.inr ⟨r2, [], hr2, writeSeq_nil 2 _ _, List.prefix_refl _⟩)
      have hrep := exe_report_path hE .confine (core := s3.core) (fl := f4) hfile ht6
      exact .inl (.inr ⟨r2, σ2, hr2, hrep, List.prefix_refl _⟩)
  · have hne1 : (s2.core.readReg .rax != 0) = true := by
      change (r != 0) = true; simpa using hr
    obtain ⟨f3, e7⟩ := ShellAt.run_ifNz (P := P) (b := 0) (j := 7) hE.lt (by eb hE 0 Plain.PB.block_start)
      (by eb hE 0 Plain.PB.block_start) s2.core s2.flags hne1
    have e7' : ByteEval.run P.image fetchBase 2 s2 = .ok ⟨s2.core, P.addr 46 0, f3⟩ := by
      have hs2 : s2 = ⟨s2.core, P.addr 0 7, s2.flags⟩ := by unfold s2 returned; dsimp only; rw [hnext0]
      rw [hs2]; exact e7
    rcases TraceN.through e7' ht2 with rfl | ⟨-, ht3⟩
    · exact .inl (.inl ⟨r, [], hr, writeSeq_nil 2 _ _, List.prefix_refl _⟩)
    have hrep := exe_report_path hE .confine (core := s2.core) (fl := f3) hfile ht3
    exact .inl (.inl ⟨r, σ1, hr, hrep, List.prefix_refl _⟩)

end

end IxCC.X86.Exe.Cells
