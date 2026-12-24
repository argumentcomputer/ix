import IxCC.Exe.Cells.SafeGoes
import IxCC.X86.Exe.Plain.Proof.Report

/-! # Safe Simulation of Shared `--exe` Blocks (`IxCC.Exe.Cells.SafeShared`)

Polymorphic over any checked shell `(P : ShellAt)` holding `--exe`'s blocks (`hE : ExeAt P s`)
with `64 ≤ P.origin` and `fileBase + 64 ≤ s.data`:
- `exe_safe_exit` (block 17),
- `exe_safe_write_loop` (blocks 18–22, 47),
- `exe_safe_report` (blocks 37–44),
- `exe_safe_fail` (blocks 33–36),
- `exe_safe_confine` (blocks 0–1). -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Plain (plain_messageAt_fst plain_message_end_le)
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open SB CB

local macro "eb " h:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [ExeAt.block $h $b (by decide) (by decide) (by decide) (by decide)
      (by decide), $l:term]; try rfl))

section Shared
variable {P : ShellAt} {s : Spec} (hE : ExeAt P s) (h64 : 64 ≤ P.origin)

include hE h64 in
theorem exe_safe_exit {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, P.addr 17 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 17 0, fl⟩ s_img t_img σ := by
  have e0 := safe_movI h64 (segs := s.layout.segments) (b := 17) (j := 0) (hE.lt (by decide))
    (r := .rax) (v := 60) (by eb hE 17 Plain.PB.block_exit) core fl
  have hres : SafeRunResult P.image img s.layout.segments
      ⟨core, P.addr 17 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag e0 heq hr fun s_img1 heq1 _ _ hr1 => by
      have hsys : SafeSysStep P.image
          ⟨(core.setReg .rax 60).withPerms noHeaderR (inSegsW s.layout.segments),
            P.addr 17 1, fl⟩ :=
        safe_sys h64 (b := 17) (j := 1) (hE.lt (by decide)) (by eb hE 17 Plain.PB.block_exit) rfl
          (.inr (.inr (.inr rfl))) (fun h => by change (60 : Word) = 1 at h; cases h)
      exact .inl (safeRun_at_exit hag hsys rfl heq1 hr1)
  exact hres.elim id False.elim

include hE h64 in
theorem exe_safe_write_loop {img : ByteArray} (hag : ExecAgree P.image img) :
    ∀ (k : Nat) {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
      {retAddr : Word},
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 →
      core.memory.read64 (UInt64.ofNat s.layout.shellTop - 8) = retAddr →
      (∀ i < (core.readReg .rdx).toNat, ¬ HeaderAddr (core.readReg .rsi + UInt64.ofNat i)) →
      HeaderEquiv ⟨core, P.addr 18 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      (∀ {k' : Nat} {c' : Core} {fl' : ByteEval.Flags} {si' : ByteEval.State} {σ' : List Sys},
        c'.readReg .rsp = UInt64.ofNat s.layout.shellTop →
        c'.readReg .r15 = core.readReg .r15 →
        c'.memory.bytes = core.memory.bytes →
        HeaderEquiv ⟨c', retAddr, fl'⟩ si' →
        Cert.RunN img k' si' σ' t_img →
        SafeRunResult P.image img s.layout.segments ⟨c', retAddr, fl'⟩ si' t_img σ') →
      SafeRunResult P.image img s.layout.segments ⟨core, P.addr 18 0, fl⟩ s_img t_img σ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro core fl s_img t_img σ retAddr hrsp hret hbuf heq hr hcont
    by_cases hdx0 : core.readReg .rdx = 0
    · have hc18 : Condition.holds .eq .w64 (core.readReg .rdx)
          (signExtend32 (UInt32.ofNat 0)) = true := by rw [hdx0]; decide
      obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 18) (j := 0)
        (hE.lt (by decide)) (by eb hE 18 Plain.PB.block_write)
        (by eb hE 18 Plain.PB.block_write) core fl hc18
      have e2 := safe_ret h64 (segs := s.layout.segments) (b := 21) (j := 0) (hE.lt (by decide))
        (by eb hE 21 Plain.PB.block_writeRet) (by eb hE 21 Plain.PB.block_writeRet) core f1
        (fun j hj => by rw [hrsp]; exact exe_shellTop_sub8_notHeader hE hj)
      have hsp8 : core.readReg .rsp + 8 = UInt64.ofNat s.layout.shellTop := by
        rw [hrsp]; exact UInt64.sub_add_cancel _ _
      have hret' : core.memory.read64 (core.readReg .rsp) = retAddr := by rw [hrsp]; exact hret
      rw [hsp8, hret'] at e2
      have hres : SafeRunResult P.image img s.layout.segments
          ⟨core, P.addr 18 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img' heq' _ _ hr' =>
          .inl (hcont rfl rfl rfl heq' hr')
      exact hres.elim id False.elim
    · have hc18 : Condition.holds .eq .w64 (core.readReg .rdx)
          (signExtend32 (UInt32.ofNat 0)) = false := by
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_eq]
        simpa using hdx0
      obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 18) (j := 0)
        (hE.lt (by decide)) (by eb hE 18 Plain.PB.block_write)
        (by eb hE 18 Plain.PB.block_write) core fl hc18
      have e2 := safe_movI h64 (segs := s.layout.segments) (b := 19) (j := 0) (hE.lt (by decide))
        (r := .rax) (v := 1) (by eb hE 19 Plain.PB.block_writeSys) core f1
      let c1 := core.setReg .rax 1
      have hres : SafeRunResult P.image img s.layout.segments
          ⟨core, P.addr 18 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img1 heq1 _ hle1 hr1 => by
          have hsys : SafeSysStep P.image
              ⟨c1.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 19 1, f1⟩ :=
            safe_sys h64 (b := 19) (j := 1) (hE.lt (by decide))
              (by eb hE 19 Plain.PB.block_writeSys) rfl (.inr (.inr (.inl rfl))) (fun _ => hbuf)
          exact safeRun_through_sys hag hsys heq1 hr1
            fun k' ev σ' u_core u_img hk' hσ' hsc heqU hbytesU hrU => by
            obtain ⟨-, -, hnext19⟩ := ShellAt.syscall_at (hE.lt (b := 19) (by decide))
              (by eb hE 19 Plain.PB.block_writeSys)
              (s := ⟨c1.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 19 1, f1⟩) rfl
            cases hsc with
            | unknown hu =>
              exact absurd hu (hsys.not_unspecified (ExecAgree.refl _)
                ((HeaderEquiv.refl _).withPerms_right _ _))
            | sys _ _ hsy =>
              cases hsy with
              | prctl h _ => change (1 : Word) = 157 at h; cases h
              | seccomp h _ _ => change (1 : Word) = 317 at h; cases h
              | read h _ _ => change (1 : Word) = 0 at h; cases h
              | other hnd => exact absurd hsys.2.2.2.1 hnd
              | @write r rcx r11 flW _ _ =>
                let uC := (returned ⟨c1.withPerms noHeaderR (inSegsW s.layout.segments),
                  P.addr 19 1, f1⟩ r rcx r11 flW).core
                have huEq : returned ((⟨c1.withPerms noHeaderR (inSegsW s.layout.segments),
                    P.addr 19 1, f1⟩ : ByteEval.State).withPerms
                    noHeaderR (inSegsW s.layout.segments)) r rcx r11 flW =
                    ⟨uC, P.addr 19 2, flW⟩ := by
                  show ByteEval.State.mk uC (P.addr 19 1 + 2) flW = ⟨uC, P.addr 19 2, flW⟩
                  rw [show P.addr 19 1 + 2 = P.addr 19 2 from hnext19]
                rw [huEq] at heqU ⊢
                have haxU : uC.readReg .rax = r := rfl
                have hdxU : uC.readReg .rdx = core.readReg .rdx := rfl
                have hrspU : uC.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 := hrsp
                have hretU : uC.memory.read64 (UInt64.ofNat s.layout.shellTop - 8) = retAddr := by
                  change (core.memory.withPerms noHeaderR (inSegsW s.layout.segments)).read64 _ = _
                  unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret
                cases hle0 : Condition.holds .signedLe .w64 (uC.readReg .rax)
                    (signExtend32 (UInt32.ofNat 0)) with
                | true =>
                  obtain ⟨f2, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 19) (j := 2)
                    (hE.lt (by decide)) (by eb hE 19 Plain.PB.block_writeSys)
                    (by eb hE 19 Plain.PB.block_writeSys) uC flW hle0
                  have e4 := safe_movI h64 (segs := s.layout.segments) (b := 22) (j := 0)
                    (hE.lt (by decide)) (r := .rdi) (v := writeFailed)
                    (by eb hE 22 Plain.PB.block_writeErr) uC f2
                  have e5 := safe_jump h64 (segs := s.layout.segments) (b := 22) (j := 1)
                    (hE.lt (by decide)) (by eb hE 22 Plain.PB.block_writeErr)
                    (by eb hE 22 Plain.PB.block_writeErr)
                    (uC.setReg .rdi (UInt64.ofNat writeFailed)) f2
                  exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ e5)) heqU hrU
                    fun s2 heq2 _ _ hr2 => .inl (exe_safe_exit hE h64 hag heq2 hr2)
                | false =>
                  obtain ⟨f2, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 19) (j := 2)
                    (hE.lt (by decide)) (by eb hE 19 Plain.PB.block_writeSys)
                    (by eb hE 19 Plain.PB.block_writeSys) uC flW hle0
                  cases hgt : Condition.holds .unsignedGt .w64 (uC.readReg .rax)
                      (uC.readReg .rdx) with
                  | true =>
                    obtain ⟨f3, e4⟩ := safe_cmpR h64 (segs := s.layout.segments) (b := 20) (j := 0)
                      (hE.lt (by decide)) (by eb hE 20 Plain.PB.block_writeAdv)
                      (by eb hE 20 Plain.PB.block_writeAdv) uC f2 hgt
                    have e5 := safe_movI h64 (segs := s.layout.segments) (b := 22) (j := 0)
                      (hE.lt (by decide)) (r := .rdi) (v := writeFailed)
                      (by eb hE 22 Plain.PB.block_writeErr) uC f3
                    have e6 := safe_jump h64 (segs := s.layout.segments) (b := 22) (j := 1)
                      (hE.lt (by decide)) (by eb hE 22 Plain.PB.block_writeErr)
                      (by eb hE 22 Plain.PB.block_writeErr)
                      (uC.setReg .rdi (UInt64.ofNat writeFailed)) f3
                    exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))) heqU hrU
                      fun s2 heq2 _ _ hr2 => .inl (exe_safe_exit hE h64 hag heq2 hr2)
                  | false =>
                    obtain ⟨f3, e4⟩ := safe_cmpR h64 (segs := s.layout.segments) (b := 20) (j := 0)
                      (hE.lt (by decide)) (by eb hE 20 Plain.PB.block_writeAdv)
                      (by eb hE 20 Plain.PB.block_writeAdv) uC f2 hgt
                    obtain ⟨f4, e5⟩ := safe_alu h64 (segs := s.layout.segments) (b := 47) (j := 0)
                      (hE.lt (by decide)) (by eb hE 47 Plain.PB.block_writeStep) uC f3
                    let uC1 := uC.writeReg .w64 .rsi
                      (AluOp.add.eval (uC.readReg .rsi) (uC.readReg .rax))
                    obtain ⟨f5, e6⟩ := safe_alu h64 (segs := s.layout.segments) (b := 47) (j := 1)
                      (hE.lt (by decide)) (by eb hE 47 Plain.PB.block_writeStep) uC1 f4
                    let uC2 := uC1.writeReg .w64 .rdx
                      (AluOp.sub.eval (uC1.readReg .rdx) (uC1.readReg .rax))
                    have e7 := safe_jump h64 (segs := s.layout.segments) (b := 47) (j := 2)
                      (hE.lt (by decide)) (by eb hE 47 Plain.PB.block_writeStep)
                      (by eb hE 47 Plain.PB.block_writeStep) uC2 f5
                    have hleRdx : r.toNat ≤ (core.readReg .rdx).toNat := by
                      rw [holds_unsignedGt, haxU, hdxU, decide_eq_false_iff_not] at hgt; omega
                    have hbuf2 : ∀ i < (uC2.readReg .rdx).toNat,
                        ¬ HeaderAddr (uC2.readReg .rsi + UInt64.ofNat i) := by
                      intro i hi
                      have hdx2 : (uC2.readReg .rdx).toNat =
                          (core.readReg .rdx).toNat - r.toNat := by
                        show (core.readReg .rdx - r).toNat = _
                        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hleRdx)
                      have hsi2 : uC2.readReg .rsi = core.readReg .rsi + r := rfl
                      rw [hsi2, UInt64.add_assoc,
                        show r + UInt64.ofNat i = UInt64.ofNat (r.toNat + i) by
                          rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
                      exact hbuf (r.toNat + i) (by omega)
                    exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ e7)))) heqU hrU
                      fun sNext heqN _ hleN hrN =>
                        .inl (ih (k' - (3 + (3 + (1 + (1 + 1))))) (by omega)
                          (core := uC2.withPerms noHeaderR (inSegsW s.layout.segments)) (fl := f5)
                          hrspU
                          (by
                            change (uC2.memory.withPerms noHeaderR
                              (inSegsW s.layout.segments)).read64 _ = _
                            unfold Memory.read64 Memory.read
                            rw [ByteAgree.readLittle_withPerms]; exact hretU)
                          hbuf2 heqN hrN
                          (fun hsp' hr15' hmem' heqR hrR => hcont hsp' hr15' hmem' heqR hrR))
      exact hres.elim id False.elim

include hE h64 in
theorem exe_safe_report (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    (m : Message) {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, P.addr (X86.Exe.B.message m) 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments
      ⟨core, P.addr (X86.Exe.B.message m) 0, fl⟩ s_img t_img σ := by
  have hb48 := Plain.PB.message_lt m
  have hb : X86.Exe.B.message m < P.prog.blocks.size := hE.lt hb48
  have hblk : blockAt P.prog (X86.Exe.B.message m) =
      blockAt (X86.Exe.shell s) (X86.Exe.B.message m) :=
    hE.block (X86.Exe.B.message m) hb48
      (by cases m <;> decide) (by cases m <;> decide)
      (by cases m <;> decide) (by cases m <;> decide)
  rw [Plain.PB.block_message s m] at hblk
  let p := messageAt s.arity s.data m
  have e0 := safe_movI h64 (segs := s.layout.segments) hb (j := 0) (r := .rsi) (v := p.1)
    (by rw [hblk]; rfl) core fl
  let c0 := core.setReg .rsi (UInt64.ofNat p.1)
  have e1 := safe_movI h64 (segs := s.layout.segments) hb (j := 1) (r := .rdx) (v := p.2)
    (by rw [hblk]; rfl) c0 fl
  let c1 := c0.setReg .rdx (UInt64.ofNat p.2)
  have e2 := safe_movI h64 (segs := s.layout.segments) hb (j := 2) (r := .r15) (v := m.status)
    (by rw [hblk]; rfl) c1 fl
  let c2 := c1.setReg .r15 (UInt64.ofNat m.status)
  have e3 := safe_jump h64 (segs := s.layout.segments) hb (j := 3)
    (by rw [hblk]; rfl) (by rw [hblk]) c2 fl
  have e4 := safe_movI h64 (segs := s.layout.segments) (b := 37) (j := 0) (hE.lt (by decide))
    (r := .rsp) (v := s.layout.shellTop) (by eb hE 37 Plain.PB.block_report) c2 fl
  let c3 := c2.setReg .rsp (UInt64.ofNat s.layout.shellTop)
  have e5 := safe_movI h64 (segs := s.layout.segments) (b := 37) (j := 1) (hE.lt (by decide))
    (r := .rdi) (v := 2) (by eb hE 37 Plain.PB.block_report) c3 fl
  let c4 := c3.setReg .rdi 2
  have e6 := safe_call h64 (segs := s.layout.segments) (b := 37) (j := 2) (hE.lt (by decide))
    (t := 18) (by eb hE 37 Plain.PB.block_report) c4 fl
    (fun j hj => exe_shellTop_sub8_inStack hE hj)
  let c5 : Core := { c4.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with
    memory := c4.memory.write .w64 (UInt64.ofNat s.layout.shellTop - 8) (P.addr 37 3) }
  have hbuf : ∀ i < (c5.readReg .rdx).toNat, ¬ HeaderAddr (c5.readReg .rsi + UInt64.ofNat i) := by
    intro i hi
    have hfst := plain_messageAt_fst s.arity s.data m
    have hend := plain_message_end_le s.arity s.data m
    have hp1Eq : p.1 = (messageAt s.arity s.data m).1 := rfl
    have hp2Eq : p.2 = (messageAt s.arity s.data m).2 := rfl
    have hp2Lt : p.2 < 2 ^ 64 := by omega
    have hi' : i < p.2 := by
      change i < (UInt64.ofNat p.2).toNat at hi
      rw [toNat_small hp2Lt] at hi; exact hi
    have hto : (c5.readReg .rsi + UInt64.ofNat i).toNat = p.1 + i := by
      change (UInt64.ofNat p.1 + UInt64.ofNat i).toNat = _
      rw [← UInt64.ofNat_add, toNat_small (by omega)]
    intro hh; have := hh.2; omega
  have hres : SafeRunResult P.image img s.layout.segments
      ⟨core, P.addr (X86.Exe.B.message m) 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6)))))) heq hr
      fun s1 heq1 _ _ hr1 =>
        .inl (exe_safe_write_loop hE h64 hag _
          (core := c5.withPerms noHeaderR (inSegsW s.layout.segments)) (fl := fl)
          (retAddr := P.addr 37 3) rfl
          (by
            change (c5.memory.withPerms noHeaderR (inSegsW s.layout.segments)).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]
            exact write_read64_same _ _ _)
          hbuf heq1 hr1
          (fun {_ c' fl' si' σ'} _ _ _ heqR hrR => by
            have e7 := safe_movR h64 (segs := s.layout.segments) (b := 37) (j := 3)
              (hE.lt (by decide)) (d := .rdi) (s := .r15)
              (by eb hE 37 Plain.PB.block_report) c' fl'
            have e8 := safe_jump h64 (segs := s.layout.segments) (b := 37) (j := 4)
              (hE.lt (by decide)) (by eb hE 37 Plain.PB.block_report)
              (by eb hE 37 Plain.PB.block_report) (c'.setReg .rdi (c'.readReg .r15)) fl'
            have hres2 : SafeRunResult P.image img s.layout.segments
                ⟨c', P.addr 37 3, fl'⟩ si' t_img σ' ∨ False :=
              safeRun_through_bytes hag (e7 ⟫ e8) heqR hrR fun s2 heq2 _ _ hr2 =>
                .inl (exe_safe_exit hE h64 hag heq2 hr2)
            exact hres2.elim id False.elim))
  exact hres.elim id False.elim

include hE h64 in
theorem exe_safe_fail (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, P.addr 33 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 33 0, fl⟩ s_img t_img σ := by
  have hres : SafeRunResult P.image img s.layout.segments
      ⟨core, P.addr 33 0, fl⟩ s_img t_img σ ∨ False := by
    cases h1 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 1)) with
    | true =>
      obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 33) (j := 0)
        (hE.lt (by decide)) (by eb hE 33 Plain.PB.block_fail)
        (by eb hE 33 Plain.PB.block_fail) core fl h1
      exact safeRun_through_bytes hag e1 heq hr fun s1 heq1 _ _ hr1 =>
        .inl (exe_safe_report hE h64 hdata64 hdataFit .heap hag heq1 hr1)
    | false =>
      obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 33) (j := 0)
        (hE.lt (by decide)) (by eb hE 33 Plain.PB.block_fail)
        (by eb hE 33 Plain.PB.block_fail) core fl h1
      cases h2 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 2)) with
      | true =>
        obtain ⟨f2, e2⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 34) (j := 0)
          (hE.lt (by decide)) (by eb hE 34 Plain.PB.block_fail2)
          (by eb hE 34 Plain.PB.block_fail2) core f1 h2
        exact safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s1 heq1 _ _ hr1 =>
          .inl (exe_safe_report hE h64 hdata64 hdataFit .stack hag heq1 hr1)
      | false =>
        obtain ⟨f2, e2⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 34) (j := 0)
          (hE.lt (by decide)) (by eb hE 34 Plain.PB.block_fail2)
          (by eb hE 34 Plain.PB.block_fail2) core f1 h2
        cases h3 : Condition.holds .eq .w64 (core.readReg .rax)
            (signExtend32 (UInt32.ofNat 3)) with
        | true =>
          obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 35) (j := 0)
            (hE.lt (by decide)) (by eb hE 35 Plain.PB.block_fail3)
            (by eb hE 35 Plain.PB.block_fail3) core f2 h3
          exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
            .inl (exe_safe_report hE h64 hdata64 hdataFit .natOverflow hag heq1 hr1)
        | false =>
          obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 35) (j := 0)
            (hE.lt (by decide)) (by eb hE 35 Plain.PB.block_fail3)
            (by eb hE 35 Plain.PB.block_fail3) core f2 h3
          cases h4 : Condition.holds .eq .w64 (core.readReg .rax)
              (signExtend32 (UInt32.ofNat 4)) with
          | true =>
            obtain ⟨f4, e4⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 36) (j := 0)
              (hE.lt (by decide)) (by eb hE 36 Plain.PB.block_fail4)
              (by eb hE 36 Plain.PB.block_fail4) core f3 h4
            exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ e4))) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (exe_safe_report hE h64 hdata64 hdataFit .trap hag heq1 hr1)
          | false =>
            obtain ⟨f4, e4⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 36) (j := 0)
              (hE.lt (by decide)) (by eb hE 36 Plain.PB.block_fail4)
              (by eb hE 36 Plain.PB.block_fail4) core f3 h4
            exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ e4))) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (exe_safe_report hE h64 hdata64 hdataFit .abi hag heq1 hr1)
  exact hres.elim id False.elim

include hE h64 in
theorem exe_safe_confine (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, P.addr 0 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) {Q : Prop}
    (hcont : ∀ k' core2 fl2 s2 σ2,
      σ = started s.data ++ σ2 →
      core2.memory.bytes = core.memory.bytes →
      core2.readReg .rsp = core.readReg .rsp →
      HeaderEquiv ⟨core2, P.addr 2 0, fl2⟩ s2 →
      (∀ a, OutsideSegments s.layout.segments a →
        s2.core.memory.bytes a = s_img.core.memory.bytes a) →
      Cert.RunN img k' s2 σ2 t_img →
      SafeRunResult P.image img s.layout.segments ⟨core2, P.addr 2 0, fl2⟩ s2 t_img σ2 ∨ Q) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 0 0, fl⟩ s_img t_img σ ∨ Q := by
  have e1 := safe_movI h64 (segs := s.layout.segments) (b := 0) (j := 0) (hE.lt (by decide))
    (r := .rax) (v := 157) (by eb hE 0 Plain.PB.block_start) core fl
  let k1 := core.setReg .rax 157
  have e2 := safe_movI h64 (segs := s.layout.segments) (b := 0) (j := 1) (hE.lt (by decide))
    (r := .rdi) (v := 38) (by eb hE 0 Plain.PB.block_start) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := safe_movI h64 (segs := s.layout.segments) (b := 0) (j := 2) (hE.lt (by decide))
    (r := .rsi) (v := 1) (by eb hE 0 Plain.PB.block_start) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := safe_movI h64 (segs := s.layout.segments) (b := 0) (j := 3) (hE.lt (by decide))
    (r := .rdx) (v := 0) (by eb hE 0 Plain.PB.block_start) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := safe_movI h64 (segs := s.layout.segments) (b := 0) (j := 4) (hE.lt (by decide))
    (r := .r10) (v := 0) (by eb hE 0 Plain.PB.block_start) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := safe_movI h64 (segs := s.layout.segments) (b := 0) (j := 5) (hE.lt (by decide))
    (r := .r8) (v := 0) (by eb hE 0 Plain.PB.block_start) k5 fl
  let k6 := k5.setReg .r8 0
  have hsys0 := safe_sys h64 (b := 0) (j := 6) (hE.lt (by decide))
    (by eb hE 0 Plain.PB.block_start)
    (s := ⟨k6.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 0 6, fl⟩) rfl
    (Or.inl ⟨rfl, rfl⟩) (fun h => by change (157 : Word) = 1 at h; cases h)
  have hnext0 := (ShellAt.syscall_at (hE.lt (b := 0) (by decide))
    (by eb hE 0 Plain.PB.block_start)
    (s := ⟨k6.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 0 6, fl⟩) rfl).2.2
  refine safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))))) heq hr
    fun s1 heq1 hk1 _ hr1 =>
    safeRun_through_sys hag hsys0 heq1 hr1
      fun k1' ev1 σ1 u1 u1_img _ hσ1 hsc1 heqU1 hbytesU1 hrU1 => ?_
  cases hsc1 with
  | unknown hu =>
    exact absurd hu (hsys0.not_unspecified (ExecAgree.refl P.image)
      ((HeaderEquiv.refl _).withPerms_right _ _))
  | sys _ _ hsy1 =>
    cases hsy1 with
    | seccomp h _ _ => change (157 : Word) = 317 at h; cases h
    | write h _ => change (157 : Word) = 1 at h; cases h
    | read h _ _ => change (157 : Word) = 0 at h; cases h
    | other hnd => exact absurd hsys0.2.2.2.1 hnd
    | @prctl r1 rcx1 r11_1 fl1 _ _ =>
      let cU1 := (returned ⟨k6.withPerms noHeaderR (inSegsW s.layout.segments),
        P.addr 0 6, fl⟩ r1 rcx1 r11_1 fl1).core
      have hu1Eq : returned ((⟨k6.withPerms noHeaderR (inSegsW s.layout.segments),
          P.addr 0 6, fl⟩ : ByteEval.State).withPerms
          noHeaderR (inSegsW s.layout.segments)) r1 rcx1 r11_1 fl1 = ⟨cU1, P.addr 0 7, fl1⟩ := by
        show ByteEval.State.mk cU1 (P.addr 0 6 + 2) fl1 = ⟨cU1, P.addr 0 7, fl1⟩
        rw [show P.addr 0 6 + 2 = P.addr 0 7 from hnext0]
      rw [hu1Eq] at heqU1 ⊢
      by_cases hr1z : r1 = 0
      · subst hr1z
        obtain ⟨f3, e7⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 0) (j := 7)
          (hE.lt (by decide)) (by eb hE 0 Plain.PB.block_start)
          (by eb hE 0 Plain.PB.block_start) cU1 fl1 (taken := false) rfl
        have g1 := safe_movI h64 (segs := s.layout.segments) (b := 1) (j := 0) (hE.lt (by decide))
          (r := .rax) (v := 317) (by eb hE 1 Plain.PB.block_seccomp) cU1 f3
        let m1 := cU1.setReg .rax 317
        have g2 := safe_movI h64 (segs := s.layout.segments) (b := 1) (j := 1) (hE.lt (by decide))
          (r := .rdi) (v := 1) (by eb hE 1 Plain.PB.block_seccomp) m1 f3
        let m2 := m1.setReg .rdi 1
        have g3 := safe_movI h64 (segs := s.layout.segments) (b := 1) (j := 2) (hE.lt (by decide))
          (r := .rsi) (v := 0) (by eb hE 1 Plain.PB.block_seccomp) m2 f3
        let m3 := m2.setReg .rsi 0
        have g4 := safe_movI h64 (segs := s.layout.segments) (b := 1) (j := 3) (hE.lt (by decide))
          (r := .rdx) (v := fprogAddr s.data) (by eb hE 1 Plain.PB.block_seccomp) m3 f3
        let m4 := m3.setReg .rdx (UInt64.ofNat (fprogAddr s.data))
        have hsys1 := safe_sys h64 (b := 1) (j := 4) (hE.lt (by decide))
          (by eb hE 1 Plain.PB.block_seccomp)
          (s := ⟨m4.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 1 4, f3⟩) rfl
          (Or.inr (.inl ⟨rfl, rfl, rfl⟩)) (fun h => by change (317 : Word) = 1 at h; cases h)
        have hnext1 := (ShellAt.syscall_at (hE.lt (b := 1) (by decide))
          (by eb hE 1 Plain.PB.block_seccomp)
          (s := ⟨m4.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 1 4, f3⟩) rfl).2.2
        refine safeRun_through_bytes hag (e7 ⟫ (g1 ⟫ (g2 ⟫ (g3 ⟫ g4)))) heqU1 hrU1
          fun s2 heq2 hk2 _ hr2 =>
          safeRun_through_sys hag hsys1 heq2 hr2
            fun k2' ev2 σ2 u2 u2_img _ hσ2 hsc2 heqU2 hbytesU2 hrU2 => ?_
        cases hsc2 with
        | unknown hu =>
          exact absurd hu (hsys1.not_unspecified (ExecAgree.refl P.image)
            ((HeaderEquiv.refl _).withPerms_right _ _))
        | sys _ _ hsy2 =>
          cases hsy2 with
          | prctl h _ => change (317 : Word) = 157 at h; cases h
          | write h _ => change (317 : Word) = 1 at h; cases h
          | read h _ _ => change (317 : Word) = 0 at h; cases h
          | other hnd => exact absurd hsys1.2.2.2.1 hnd
          | @seccomp r2 rcx2 r11_2 fl2 _ _ _ =>
            let cU2 := (returned ⟨m4.withPerms noHeaderR (inSegsW s.layout.segments),
              P.addr 1 4, f3⟩ r2 rcx2 r11_2 fl2).core
            have hu2Eq : returned ((⟨m4.withPerms noHeaderR (inSegsW s.layout.segments),
                P.addr 1 4, f3⟩ : ByteEval.State).withPerms
                noHeaderR (inSegsW s.layout.segments)) r2 rcx2 r11_2 fl2 =
                ⟨cU2, P.addr 1 5, fl2⟩ := by
              show ByteEval.State.mk cU2 (P.addr 1 4 + 2) fl2 = ⟨cU2, P.addr 1 5, fl2⟩
              rw [show P.addr 1 4 + 2 = P.addr 1 5 from hnext1]
            rw [hu2Eq] at heqU2 ⊢
            by_cases hr2z : r2 = 0
            · subst hr2z
              obtain ⟨f4, e8⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 1) (j := 5)
                (hE.lt (by decide)) (by eb hE 1 Plain.PB.block_seccomp)
                (by eb hE 1 Plain.PB.block_seccomp) cU2 fl2 (taken := false) rfl
              refine safeRun_through_bytes hag e8 heqU2 hrU2 fun s3 heq3 hk3 _ hr3 => ?_
              have hσEq : σ = started s.data ++ σ2 := by rw [hσ1, hσ2]; rfl
              have hkeptAll : ∀ a, OutsideSegments s.layout.segments a →
                  s3.core.memory.bytes a = s_img.core.memory.bytes a :=
                fun a ha => (hk3 a ha).trans ((congrFun hbytesU2 a).trans
                  ((hk2 a ha).trans ((congrFun hbytesU1 a).trans (hk1 a ha))))
              exact hcont _ (cU2.withPerms noHeaderR (inSegsW s.layout.segments))
                f4 s3 σ2 hσEq rfl rfl heq3 hkeptAll hr3
            · have hne2 : (cU2.readReg .rax != 0) = true := by
                change (r2 != 0) = true; simpa using hr2z
              obtain ⟨f4, e8⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 1) (j := 5)
                (hE.lt (by decide)) (by eb hE 1 Plain.PB.block_seccomp)
                (by eb hE 1 Plain.PB.block_seccomp) cU2 fl2 (taken := true) hne2
              exact safeRun_through_bytes hag e8 heqU2 hrU2 fun s3 heq3 _ _ hr3 =>
                .inl (exe_safe_report hE h64 hdata64 hdataFit .confine hag heq3 hr3)
      · have hne1 : (cU1.readReg .rax != 0) = true := by
          change (r1 != 0) = true; simpa using hr1z
        obtain ⟨f3, e7⟩ := safe_ifNz h64 (segs := s.layout.segments) (b := 0) (j := 7)
          (hE.lt (by decide)) (by eb hE 0 Plain.PB.block_start)
          (by eb hE 0 Plain.PB.block_start) cU1 fl1 (taken := true) hne1
        exact safeRun_through_bytes hag e7 heqU1 hrU1 fun s2 heq2 _ _ hr2 =>
          .inl (exe_safe_report hE h64 hdata64 hdataFit .confine hag heq2 hr2)

end Shared

end IxCC.Exe.Cells
