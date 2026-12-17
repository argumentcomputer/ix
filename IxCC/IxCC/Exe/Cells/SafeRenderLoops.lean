import IxCC.Exe.Cells.SafeRenderDiv

/-! # Safe Simulation of Big-Cell Digit & Outer Rendering Loops (`IxCC.Exe.Cells.SafeRenderLoops`)

Polymorphic over `(P : ShellAt)` holding `--exe`'s blocks (`hE : ExeAt P s`) and `renderBlocks`
(`hR : RenderAt P B.render0 cellsTargets s.layout.regionStart (regionEnd s.layout)`):
safe-run invariants for the padded-digit (`padDigit`), last-digit (`lastDigit`), and outer
chunk-extraction (`divOuter`) loops of `renderBlocks`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open SB CB

section GenericRenderLoops
variable {P : ShellAt} {s : Spec} (hE : ExeAt P s) (h64 : 64 ≤ P.origin)
variable (hR : RenderAt P B.render0 cellsTargets s.layout.regionStart (regionEnd s.layout))

include hE h64 hR in
private theorem render_safe_pad_digit (bufEnd need : Nat)
    (hRB : s.layout.regionStart + need ≤ bufEnd) (hBE : bufEnd ≤ regionEnd s.layout) :
    ∀ (cnt : Nat) {pos : Nat} {core : Core} {fl : ByteEval.Flags},
      1 ≤ cnt →
      bufEnd - need + cnt ≤ pos → pos ≤ bufEnd →
      core.readReg .r11 = UInt64.ofNat cnt →
      core.readReg .rcx = UInt64.ofNat 10 →
      core.readReg .rsi = UInt64.ofNat pos →
      ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image s.layout.segments m
          ⟨core, P.addr (B.render0 + RB.padDigit) 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW s.layout.segments),
            P.addr (B.render0 + RB.divOuter) 0, fl'⟩ ∧
        c'.readReg .rsi = UInt64.ofNat (pos - cnt) ∧
        c'.readReg .r8 = core.readReg .r8 ∧
        c'.readReg .r9 = core.readReg .r9 ∧
        c'.readReg .r10 = core.readReg .r10 ∧
        c'.readReg .rbx = core.readReg .rbx ∧
        c'.readReg .rsp = core.readReg .rsp ∧
        (∀ y : Word, y.toNat < bufEnd - need ∨ bufEnd ≤ y.toNat →
          c'.memory.bytes y = core.memory.bytes y) := by
  have hL := hE.numbers
  have hEend : regionEnd s.layout ≤ 2 ^ 47 := by unfold regionEnd; omega
  have hbP := rb_lt' hR (i := RB.padDigit) (by decide)
  have kP := (hR.2 RB.padDigit (by decide)).trans (render_padDigit _ _ _ _)
  intro cnt
  induction cnt with
  | zero => intro _ _ _ h1; omega
  | succ cnt ih =>
    intro pos core fl _ hlo hhi h11 hcx hsi
    have hcnt64 : cnt + 1 < 2 ^ 64 := by omega
    have hpos64 : pos < 2 ^ 64 := by omega
    have e0 := safe_movI h64 (segs := s.layout.segments) hbP (j := 0) (by rw [kP]; rfl) core fl
    obtain ⟨c0, hc0⟩ : ∃ x : Core, x = core.setReg .rdx (UInt64.ofNat 0) := ⟨_, rfl⟩
    rw [← hc0] at e0
    have h0reg : ∀ r, r ≠ .rdx → c0.readReg r = core.readReg r := by
      intro r hr; rw [hc0]; cases r <;> first | exact absurd rfl hr | rfl
    have h0mem : c0.memory = core.memory := by rw [hc0]; rfl
    have hdx0 : c0.readReg .rdx = 0 := by rw [hc0]; rfl
    have hcx0 : c0.readReg .rcx = UInt64.ofNat 10 := (h0reg .rcx (by decide)).trans hcx
    obtain ⟨f1, e1⟩ := safe_div64 h64 (segs := s.layout.segments) hbP (j := 1) (by rw [kP]; rfl)
      c0 fl hdx0 (by rw [hcx0]; decide)
    obtain ⟨c1, hc1⟩ : ∃ x : Core, x = (c0.setReg .rax
      (UInt64.ofNat ((c0.readReg .rax).toNat / (c0.readReg .rcx).toNat))).setReg
      .rdx (UInt64.ofNat ((c0.readReg .rax).toNat % (c0.readReg .rcx).toNat)) := ⟨_, rfl⟩
    rw [← hc1] at e1
    have h1reg : ∀ r, r ≠ .rax → r ≠ .rdx → c1.readReg r = c0.readReg r := by
      intro r h1 h2; rw [hc1]; cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    have h1mem : c1.memory = core.memory := by rw [hc1]; exact h0mem
    obtain ⟨f2, e2⟩ := safe_alu h64 (segs := s.layout.segments) hbP (j := 2) (by rw [kP]; rfl) c1 f1
    obtain ⟨c2, hc2⟩ : ∃ x : Core, x = c1.writeReg .w64 .rdx
      (AluOp.add.eval (c1.readReg .rdx) (signExtend32 (UInt32.ofNat 48))) := ⟨_, rfl⟩
    dsimp only [AluSource.eval] at e2; rw [← hc2] at e2
    have h2reg : ∀ r, r ≠ .rdx → c2.readReg r = c1.readReg r := by
      intro r hr; rw [hc2]; cases r <;> first | exact absurd rfl hr | rfl
    have h2mem : c2.memory = core.memory := by rw [hc2]; exact h1mem
    obtain ⟨f3, e3⟩ := safe_alu h64 (segs := s.layout.segments) hbP (j := 3) (by rw [kP]; rfl) c2 f2
    obtain ⟨c3, hc3⟩ : ∃ x : Core, x = c2.writeReg .w64 .rsi
      (AluOp.sub.eval (c2.readReg .rsi) (signExtend32 (UInt32.ofNat 1))) := ⟨_, rfl⟩
    dsimp only [AluSource.eval] at e3; rw [← hc3] at e3
    have h3reg : ∀ r, r ≠ .rsi → c3.readReg r = c2.readReg r := by
      intro r hr; rw [hc3]; cases r <;> first | exact absurd rfl hr | rfl
    have h3mem : c3.memory = core.memory := by rw [hc3]; exact h2mem
    have hsi3 : c3.readReg .rsi = UInt64.ofNat (pos - 1) := by
      rw [hc3]
      show c2.readReg .rsi - signExtend32 (UInt32.ofNat 1) = UInt64.ofNat (pos - 1)
      rw [h2reg .rsi (by decide), h1reg .rsi (by decide) (by decide), h0reg .rsi (by decide), hsi,
        c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _
          (by rw [UInt64.le_iff_toNat_le, toNat_small hpos64, toNat_small (by decide)]; omega),
        toNat_small hpos64, toNat_small (by decide), toNat_small (by omega)]
    have hev3 : (SB.at_ .rsi).eval c3 = UInt64.ofNat (pos - 1) := by
      rw [c_eval_at c3 .rsi (by decide), hsi3, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    have e4 := safe_store8 h64 (segs := s.layout.segments) hbP (j := 4) (by rw [kP]; rfl) c3 f3
      (by
        rw [hev3]
        exact c_region_inRegion (by rw [toNat_small (by omega)]; omega)
          (by rw [toNat_small (by omega)]; omega))
    obtain ⟨c4, hc4⟩ : ∃ x : Core, x =
      { c3 with memory := c3.memory.write .w8 ((SB.at_ .rsi).eval c3) (c3.readReg .rdx) } :=
      ⟨_, rfl⟩
    rw [← hc4] at e4
    have h4reg : ∀ r, c4.readReg r = c3.readReg r := by intro r; rw [hc4]; rfl
    obtain ⟨f5, e5⟩ := safe_alu h64 (segs := s.layout.segments) hbP (j := 5) (by rw [kP]; rfl) c4 f3
    obtain ⟨c5, hc5⟩ : ∃ x : Core, x = c4.writeReg .w64 .r11
      (AluOp.sub.eval (c4.readReg .r11) (signExtend32 (UInt32.ofNat 1))) := ⟨_, rfl⟩
    dsimp only [AluSource.eval] at e5; rw [← hc5] at e5
    have h5reg : ∀ r, r ≠ .r11 → c5.readReg r = c4.readReg r := by
      intro r hr; rw [hc5]; cases r <;> first | exact absurd rfl hr | rfl
    have h5keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r ≠ .r11 →
        c5.readReg r = core.readReg r := fun r h1 h2 h3 h4 =>
      (h5reg r h4).trans ((h4reg r).trans ((h3reg r h3).trans
        ((h2reg r h2).trans ((h1reg r h1 h2).trans (h0reg r h2)))))
    have hsi5 : c5.readReg .rsi = UInt64.ofNat (pos - 1) :=
      (h5reg .rsi (by decide)).trans ((h4reg .rsi).trans hsi3)
    have h11_5 : c5.readReg .r11 = UInt64.ofNat cnt := by
      rw [hc5]
      show c4.readReg .r11 - signExtend32 (UInt32.ofNat 1) = UInt64.ofNat cnt
      rw [h4reg .r11, h3reg .r11 (by decide), h2reg .r11 (by decide),
        h1reg .r11 (by decide) (by decide), h0reg .r11 (by decide), h11,
        c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _
          (by rw [UInt64.le_iff_toNat_le, toNat_small hcnt64, toNat_small (by decide)]; omega),
        toNat_small hcnt64, toNat_small (by decide), toNat_small (by omega)]
      omega
    have hmem5 : ∀ y : Word, y.toNat < bufEnd - need ∨ bufEnd ≤ y.toNat →
        c5.memory.bytes y = core.memory.bytes y := by
      intro y hy
      rw [hc5]; change c4.memory.bytes y = _; rw [hc4]
      change (c3.memory.write .w8 ((SB.at_ .rsi).eval c3) _).bytes y = _
      rw [h3mem, hev3, write_bytes_apart]
      intro o ho heq
      have ho0 : o = 0 := by simp [Width.bytes] at ho; omega
      subst ho0
      have h1 := congrArg UInt64.toNat heq
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, toNat_small (by omega)] at h1
      omega
    have hpre := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))
    cases cnt with
    | zero =>
      obtain ⟨f6, e6⟩ := safe_ifNz h64 (segs := s.layout.segments) hbP (j := 6)
        (by rw [kP]; rfl) (by rw [kP]) c5 f5 (taken := false) (by rw [h11_5]; rfl)
      exact ⟨_, c5, f6, hpre ⟫ e6, hsi5,
        h5keep .r8 (by decide) (by decide) (by decide) (by decide),
        h5keep .r9 (by decide) (by decide) (by decide) (by decide),
        h5keep .r10 (by decide) (by decide) (by decide) (by decide),
        h5keep .rbx (by decide) (by decide) (by decide) (by decide),
        h5keep .rsp (by decide) (by decide) (by decide) (by decide), hmem5⟩
    | succ cnt' =>
      have hne : (c5.readReg .r11 != 0) = true := by
        rw [h11_5]; simp only [bne_iff_ne, ne_eq]
        intro h0; have := congrArg UInt64.toNat h0
        rw [toNat_small (by omega), show (0 : Word).toNat = 0 from rfl] at this; omega
      obtain ⟨f6, e6⟩ := safe_ifNz h64 (segs := s.layout.segments) hbP (j := 6)
        (by rw [kP]; rfl) (by rw [kP]) c5 f5 (taken := true) hne
      obtain ⟨m', c', fl', hrest, hsi', hr8', hr9', hr10', hbx', hsp', hfr'⟩ :=
        ih (pos := pos - 1) (core := c5) (fl := f6) (by omega) (by omega) (by omega) h11_5
          ((h5keep .rcx (by decide) (by decide) (by decide) (by decide)).trans hcx) hsi5
      refine ⟨_, c', fl', (hpre ⟫ e6) ⟫ hrest, ?_,
        hr8'.trans (h5keep .r8 (by decide) (by decide) (by decide) (by decide)),
        hr9'.trans (h5keep .r9 (by decide) (by decide) (by decide) (by decide)),
        hr10'.trans (h5keep .r10 (by decide) (by decide) (by decide) (by decide)),
        hbx'.trans (h5keep .rbx (by decide) (by decide) (by decide) (by decide)),
        hsp'.trans (h5keep .rsp (by decide) (by decide) (by decide) (by decide)),
        fun y hy => (hfr' y hy).trans (hmem5 y hy)⟩
      rw [hsi']; congr 1; omega

include hE h64 hR in
private theorem render_safe_last_digit (bufEnd need : Nat)
    (hRB : s.layout.regionStart + need ≤ bufEnd) (hBE : bufEnd ≤ regionEnd s.layout) :
    ∀ (d : Nat) {pos : Nat} {core : Core} {fl : ByteEval.Flags},
      bufEnd - need + 1 ≤ pos → pos ≤ bufEnd →
      d = pos - (bufEnd - need) →
      (core.readReg .rax).toNat < 10 ^ d →
      core.readReg .rcx = UInt64.ofNat 10 →
      core.readReg .rsi = UInt64.ofNat pos →
      ∃ (m : Nat) (pos' : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image s.layout.segments m
          ⟨core, P.addr (B.render0 + RB.lastDigit) 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW s.layout.segments),
            P.addr (B.render0 + RB.output) 0, fl'⟩ ∧
        bufEnd - need ≤ pos' ∧ pos' ≤ bufEnd ∧
        c'.readReg .rsi = UInt64.ofNat pos' ∧
        c'.readReg .rbx = core.readReg .rbx ∧
        c'.readReg .rsp = core.readReg .rsp := by
  have hL := hE.numbers
  have hEend : regionEnd s.layout ≤ 2 ^ 47 := by unfold regionEnd; omega
  have hbL := rb_lt' hR (i := RB.lastDigit) (by decide)
  have kL := (hR.2 RB.lastDigit (by decide)).trans (render_lastDigit _ _ _ _)
  intro d
  induction d with
  | zero => intro _ _ _ h1 _ hd; omega
  | succ d ih =>
    intro pos core fl hlo hhi hd haxLt hcx hsi
    have hpos64 : pos < 2 ^ 64 := by omega
    have e0 := safe_movI h64 (segs := s.layout.segments) hbL (j := 0) (by rw [kL]; rfl) core fl
    obtain ⟨c0, hc0⟩ : ∃ x : Core, x = core.setReg .rdx (UInt64.ofNat 0) := ⟨_, rfl⟩
    rw [← hc0] at e0
    have h0reg : ∀ r, r ≠ .rdx → c0.readReg r = core.readReg r := by
      intro r hr; rw [hc0]; cases r <;> first | exact absurd rfl hr | rfl
    have hdx0 : c0.readReg .rdx = 0 := by rw [hc0]; rfl
    have hcx0 : c0.readReg .rcx = UInt64.ofNat 10 := (h0reg .rcx (by decide)).trans hcx
    obtain ⟨f1, e1⟩ := safe_div64 h64 (segs := s.layout.segments) hbL (j := 1) (by rw [kL]; rfl)
      c0 fl hdx0 (by rw [hcx0]; decide)
    obtain ⟨c1, hc1⟩ : ∃ x : Core, x = (c0.setReg .rax
      (UInt64.ofNat ((c0.readReg .rax).toNat / (c0.readReg .rcx).toNat))).setReg
      .rdx (UInt64.ofNat ((c0.readReg .rax).toNat % (c0.readReg .rcx).toNat)) := ⟨_, rfl⟩
    rw [← hc1] at e1
    have h1reg : ∀ r, r ≠ .rax → r ≠ .rdx → c1.readReg r = c0.readReg r := by
      intro r h1 h2; rw [hc1]; cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    obtain ⟨f2, e2⟩ := safe_alu h64 (segs := s.layout.segments) hbL (j := 2) (by rw [kL]; rfl) c1 f1
    obtain ⟨c2, hc2⟩ : ∃ x : Core, x = c1.writeReg .w64 .rdx
      (AluOp.add.eval (c1.readReg .rdx) (signExtend32 (UInt32.ofNat 48))) := ⟨_, rfl⟩
    dsimp only [AluSource.eval] at e2; rw [← hc2] at e2
    have h2reg : ∀ r, r ≠ .rdx → c2.readReg r = c1.readReg r := by
      intro r hr; rw [hc2]; cases r <;> first | exact absurd rfl hr | rfl
    obtain ⟨f3, e3⟩ := safe_alu h64 (segs := s.layout.segments) hbL (j := 3) (by rw [kL]; rfl) c2 f2
    obtain ⟨c3, hc3⟩ : ∃ x : Core, x = c2.writeReg .w64 .rsi
      (AluOp.sub.eval (c2.readReg .rsi) (signExtend32 (UInt32.ofNat 1))) := ⟨_, rfl⟩
    dsimp only [AluSource.eval] at e3; rw [← hc3] at e3
    have h3reg : ∀ r, r ≠ .rsi → c3.readReg r = c2.readReg r := by
      intro r hr; rw [hc3]; cases r <;> first | exact absurd rfl hr | rfl
    have hsi3 : c3.readReg .rsi = UInt64.ofNat (pos - 1) := by
      rw [hc3]
      show c2.readReg .rsi - signExtend32 (UInt32.ofNat 1) = UInt64.ofNat (pos - 1)
      rw [h2reg .rsi (by decide), h1reg .rsi (by decide) (by decide), h0reg .rsi (by decide), hsi,
        c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _
          (by rw [UInt64.le_iff_toNat_le, toNat_small hpos64, toNat_small (by decide)]; omega),
        toNat_small hpos64, toNat_small (by decide), toNat_small (by omega)]
    have hev3 : (SB.at_ .rsi).eval c3 = UInt64.ofNat (pos - 1) := by
      rw [c_eval_at c3 .rsi (by decide), hsi3, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    have e4 := safe_store8 h64 (segs := s.layout.segments) hbL (j := 4) (by rw [kL]; rfl) c3 f3
      (by
        rw [hev3]
        exact c_region_inRegion (by rw [toNat_small (by omega)]; omega)
          (by rw [toNat_small (by omega)]; omega))
    obtain ⟨c4, hc4⟩ : ∃ x : Core, x =
      { c3 with memory := c3.memory.write .w8 ((SB.at_ .rsi).eval c3) (c3.readReg .rdx) } :=
      ⟨_, rfl⟩
    rw [← hc4] at e4
    have h4reg : ∀ r, c4.readReg r = c3.readReg r := by intro r; rw [hc4]; rfl
    have h4keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → c4.readReg r = core.readReg r :=
      fun r h1 h2 h3 =>
        (h4reg r).trans ((h3reg r h3).trans ((h2reg r h2).trans
          ((h1reg r h1 h2).trans (h0reg r h2))))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat (pos - 1) := (h4reg .rsi).trans hsi3
    have hpre := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ e4)))
    have hqVal : (c4.readReg .rax).toNat = (core.readReg .rax).toNat / 10 := by
      rw [h4reg .rax, h3reg .rax (by decide), h2reg .rax (by decide), hc1]
      show (UInt64.ofNat ((c0.readReg .rax).toNat / (c0.readReg .rcx).toNat)).toNat = _
      have hcx10 : (c0.readReg .rcx).toNat = 10 := by rw [hcx0]; rfl
      rw [h0reg .rax (by decide), hcx10]
      exact toNat_small (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (core.readReg .rax).toBitVec.isLt)
    by_cases hq0 : c4.readReg .rax = 0
    · obtain ⟨f5, e5⟩ := safe_ifNz h64 (segs := s.layout.segments) hbL (j := 5)
        (by rw [kL]; rfl) (by rw [kL]) c4 f3 (taken := false) (by rw [hq0]; rfl)
      exact ⟨_, pos - 1, c4, f5, hpre ⟫ e5, by omega, by omega, hsi4,
        h4keep .rbx (by decide) (by decide) (by decide),
        h4keep .rsp (by decide) (by decide) (by decide)⟩
    · obtain ⟨f5, e5⟩ := safe_ifNz h64 (segs := s.layout.segments) hbL (j := 5)
        (by rw [kL]; rfl) (by rw [kL]) c4 f3 (taken := true) (by simpa using hq0)
      have hqLt : (c4.readReg .rax).toNat < 10 ^ d := by
        rw [hqVal]; rw [Nat.pow_succ] at haxLt
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact haxLt)
      have hqPos : 1 ≤ (c4.readReg .rax).toNat := by
        apply Nat.le_of_not_lt; intro h0
        exact hq0 (UInt64.toNat_inj.mp (by rw [show (0 : Word).toNat = 0 from rfl]; omega))
      have hdPos : 1 ≤ d := by
        cases d with
        | zero => simp at hqLt; omega
        | succ _ => omega
      obtain ⟨m', pos', c', fl', hrest, h1', h2', hsi', hbx', hsp'⟩ :=
        ih (pos := pos - 1) (core := c4) (fl := f5) (by omega) (by omega) (by omega) hqLt
          ((h4keep .rcx (by decide) (by decide) (by decide)).trans hcx) hsi4
      exact ⟨_, pos', c', fl', (hpre ⟫ e5) ⟫ hrest, h1', h2', hsi',
        hbx'.trans (h4keep .rbx (by decide) (by decide) (by decide)),
        hsp'.trans (h4keep .rsp (by decide) (by decide) (by decide))⟩

include hE h64 hR in
theorem render_safe_div_outer (w : Word) (k0 bufEnd need : Nat)
    (hlo : s.layout.regionStart + 16 ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * k0 ≤ regionEnd s.layout)
    (hRB : s.layout.regionStart + need ≤ bufEnd) (hBE : bufEnd ≤ regionEnd s.layout)
    (hdisj : bufEnd ≤ w.toNat + 24 ∨ w.toNat + 24 + 8 * k0 + need ≤ bufEnd) :
    ∀ (V : Nat) {r pos : Nat} {core : Core} {fl : ByteEval.Flags},
      V = limbsNat core.memory w r →
      1 ≤ V →
      1 ≤ r → r ≤ k0 →
      bufEnd - need + 1 ≤ pos → pos ≤ bufEnd →
      V < 10 ^ (pos - (bufEnd - need)) →
      core.readReg .r8 = w →
      core.readReg .r9 = UInt64.ofNat r →
      core.readReg .r10 = UInt64.ofNat chunkBase →
      core.readReg .rbx = UInt64.ofNat bufEnd →
      core.readReg .rsi = UInt64.ofNat pos →
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop →
      ∃ (m : Nat) (pos' : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image s.layout.segments m
          ⟨core, P.addr (B.render0 + RB.divOuter) 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW s.layout.segments),
            P.addr (B.render0 + RB.output) 0, fl'⟩ ∧
        bufEnd - need ≤ pos' ∧ pos' ≤ bufEnd ∧
        c'.readReg .rsi = UInt64.ofNat pos' ∧
        c'.readReg .rbx = UInt64.ofNat bufEnd ∧
        c'.readReg .rsp = UInt64.ofNat s.layout.shellTop := by
  have hL := hE.numbers
  have hEend : regionEnd s.layout ≤ 2 ^ 47 := by unfold regionEnd; omega
  have hbO := rb_lt' hR (i := RB.divOuter) (by decide)
  have hbPI := rb_lt' hR (i := RB.padInit) (by decide)
  have hbLI := rb_lt' hR (i := RB.lastInit) (by decide)
  have kO := (hR.2 RB.divOuter (by decide)).trans (render_divOuter _ _ _ _)
  have kPI := (hR.2 RB.padInit (by decide)).trans (render_padInit _ _ _ _)
  have kLI := (hR.2 RB.lastInit (by decide)).trans (render_lastInit _ _ _ _)
  intro V
  induction V using Nat.strongRecOn with
  | ind V ih =>
    intro r pos core fl hV hVpos hr1 hrk hposLo hposHi hVlt hr8 hr9 hr10 hbx hsi hsp
    have e0 := safe_movI h64 (segs := s.layout.segments) hbO (j := 0) (by rw [kO]; rfl) core fl
    let c0 := core.setReg .rdx 0
    have e1 := safe_movR h64 (segs := s.layout.segments) hbO (j := 1) (by rw [kO]; rfl) c0 fl
    let c1 := c0.setReg .rcx (c0.readReg .r9)
    have e2 := safe_jump h64 (segs := s.layout.segments) hbO (j := 2) (by rw [kO]; rfl)
      (by rw [kO]) c1 fl
    have hpreO := e0 ⟫ (e1 ⟫ e2)
    have hVinit : limbsHi c1.memory w r (r - r) * chunkBase +
        (c1.readReg .rdx).toNat * 2 ^ (64 * r) + limbsNat c1.memory w r = V := by
      rw [Nat.sub_self, show limbsHi c1.memory w r 0 = 0 from rfl, Nat.zero_mul,
        show (c1.readReg .rdx).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
      exact hV.symm
    obtain ⟨m1, c2, fl2, hdiv, hr8_2, hr9_2, hr10_2, hbx_2, hsi_2, hsp_2, hrdx_2, hV2, _⟩ :=
      render_safe_div_inner hE h64 hR w r V hlo (by omega) r (core := c1) (fl := fl)
        (Nat.le_refl _) hr8 hr9 hr9 hr10
        (by show (0 : Word).toNat < chunkBase; unfold chunkBase; decide) hVinit
    rcases render_safe_strip hE h64 hR w k0 hlo hhi r (core := c2) (fl := fl2) hrk hr8_2 hr9_2 with
      ⟨m2, c3, fl3, hstrip, h0, _, hdx3, hbx3, hsi3, hsp3⟩ |
      ⟨m2, r', c3, fl3, hstrip, hr1', hrle', hpos', heq', hm3, hr8_3, hr9_3, hr10_3, hdx3,
        hbx3, hsi3, hsp3⟩
    · rw [h0, Nat.zero_mul, Nat.zero_add] at hV2
      have g0 := safe_movR h64 (segs := s.layout.segments) hbLI (j := 0) (by rw [kLI]; rfl) c3 fl3
      let c4 := c3.setReg .rax (c3.readReg .rdx)
      have g1 := safe_movI h64 (segs := s.layout.segments) hbLI (j := 1) (by rw [kLI]; rfl) c4 fl3
      let c5 := c4.setReg .rcx 10
      have g2 := safe_jump h64 (segs := s.layout.segments) hbLI (j := 2) (by rw [kLI]; rfl)
        (by rw [kLI]) c5 fl3
      obtain ⟨m3, pos', c6, fl6, hlast, h1', h2', hsi', hbx', hsp'⟩ :=
        render_safe_last_digit hE h64 hR bufEnd need hRB hBE (pos - (bufEnd - need)) (pos := pos)
          (core := c5) (fl := fl3) hposLo hposHi rfl
          (by show (c3.readReg .rdx).toNat < _; rw [hdx3, hV2]; exact hVlt)
          rfl (hsi3.trans (hsi_2.trans hsi))
      exact ⟨_, pos', c6, fl6, (((hpreO ⟫ hdiv) ⟫ hstrip) ⟫ (g0 ⟫ (g1 ⟫ g2))) ⟫ hlast,
        h1', h2', hsi', hbx'.trans (hbx3.trans (hbx_2.trans hbx)),
        hsp'.trans (hsp3.trans (hsp_2.trans hsp))⟩
    · let V' := limbsNat c2.memory w r'
      have hV'mul : V' * 10 ^ 19 + (c2.readReg .rdx).toNat = V := by
        show limbsNat c2.memory w r' * chunkBase + (c2.readReg .rdx).toNat = V
        rw [heq']; exact hV2
      have hleV : V' * 10 ^ 19 ≤ V := by rw [← hV'mul]; exact Nat.le_add_right _ _
      have hV'ltV : V' < V := by
        have h10 : 2 ≤ 10 ^ 19 := by decide
        have h2 : V' * 2 ≤ V' * 10 ^ 19 := Nat.mul_le_mul_left V' h10
        have h4 : V' < V' * 2 := by omega
        exact Nat.lt_of_lt_of_le h4 (Nat.le_trans h2 hleV)
      have hpos19 : bufEnd - need + 20 ≤ pos := by
        apply Nat.le_of_not_lt; intro hlt
        have hle : pos - (bufEnd - need) ≤ 19 := by omega
        have hpow : 10 ^ (pos - (bufEnd - need)) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hle
        have h1 : 10 ^ 19 ≤ V' * 10 ^ 19 := Nat.le_mul_of_pos_left _ hpos'
        exact Nat.not_lt_of_ge (Nat.le_trans hpow (Nat.le_trans h1 hleV)) hVlt
      have hV'lt : V' < 10 ^ (pos - 19 - (bufEnd - need)) := by
        have hpow : 10 ^ (pos - (bufEnd - need)) =
            10 ^ (pos - 19 - (bufEnd - need)) * 10 ^ 19 := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow] at hVlt
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hleV hVlt)
      have g0 := safe_movR h64 (segs := s.layout.segments) hbPI (j := 0) (by rw [kPI]; rfl) c3 fl3
      let c4 := c3.setReg .rax (c3.readReg .rdx)
      have g1 := safe_movI h64 (segs := s.layout.segments) hbPI (j := 1) (by rw [kPI]; rfl) c4 fl3
      let c5 := c4.setReg .r11 19
      have g2 := safe_movI h64 (segs := s.layout.segments) hbPI (j := 2) (by rw [kPI]; rfl) c5 fl3
      let c6 := c5.setReg .rcx 10
      have g3 := safe_jump h64 (segs := s.layout.segments) hbPI (j := 3) (by rw [kPI]; rfl)
        (by rw [kPI]) c6 fl3
      obtain ⟨m3, c7, fl7, hpad, hsi7, hr8_7, hr9_7, hr10_7, hbx_7, hsp_7, hfr7⟩ :=
        render_safe_pad_digit hE h64 hR bufEnd need hRB hBE 19 (pos := pos) (core := c6) (fl := fl3)
          (by decide) (by omega) hposHi rfl rfl (hsi3.trans (hsi_2.trans hsi))
      have hlimbs7 : limbsNat c7.memory w r' = V' := by
        refine limbsNat_congr (by omega) (fun y h1 h2 => ?_)
        rw [hfr7 y (by
          rcases hdisj with h | h
          · exact .inr (by omega)
          · exact .inl (by omega))]
        exact congrFun hm3 y
      obtain ⟨m4, pos', c8, fl8, hrec, h1', h2', hsi', hbx', hsp'⟩ :=
        ih V' hV'ltV (r := r') (pos := pos - 19) (core := c7) (fl := fl7)
          hlimbs7.symm hpos' hr1' (by omega) (by omega) (by omega) hV'lt
          (hr8_7.trans hr8_3) (hr9_7.trans hr9_3) (hr10_7.trans (hr10_3.trans hr10_2))
          (hbx_7.trans (hbx3.trans (hbx_2.trans hbx))) hsi7
          (hsp_7.trans (hsp3.trans (hsp_2.trans hsp)))
      exact ⟨_, pos', c8, fl8,
        ((((hpreO ⟫ hdiv) ⟫ hstrip) ⟫ (g0 ⟫ (g1 ⟫ (g2 ⟫ g3)))) ⟫ hpad) ⟫ hrec,
        h1', h2', hsi', hbx', hsp'⟩

end GenericRenderLoops

end IxCC.Exe.Cells
