import IxCC.X86.Exe.Cells.Proof.RenderDigits

/-! # Rendering a cell result: one division pass

`pass_run`: from the render block `divOuter`, the limbs of the cell at `r8` are divided in place
by `10^19` (`div_loop`, one `Plain.divLimbs` pass, top limb first), the zero top limbs of the
quotient are dropped (`strip_loop`), and the blocks reach `lastInit` when no limb is left and
`padInit` otherwise, with the remainder in `rdx`. Only the limbs' bytes change. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (divLimbs divLimbs_length divLimbs_spec)
open IxCC.Rt (limbsToNatList)
open SB CB ShellAt

theorem chunkBase_pos : 0 < chunkBase := Nat.pow_pos (by decide)

theorem chunkBase_lt : chunkBase < 2 ^ 64 := by
  unfold chunkBase
  decide

/-! ## Limb lists -/

theorem getD_take {l : List Word} {n j : Nat} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Zero limbs from `j` on add nothing to the value. -/
theorem limbs_take : ∀ (l : List Word) (j : Nat), (∀ i, j ≤ i → i < l.length → l.getD i 0 = 0) →
    limbsToNatList l = limbsToNatList (l.take j)
  | [], _, _ => by simp
  | a :: l, 0, h => by
    have ha : a = 0 := h 0 (Nat.le_refl 0) (by simp)
    have hl := limbs_take l 0 (fun i _ hi => h (i + 1) (by omega) (by simp; omega))
    simp only [List.take_zero, limbsToNatList] at hl ⊢
    rw [hl, ha]
    rfl
  | a :: l, j + 1, h => by
    have hl := limbs_take l j (fun i hi hil => h (i + 1) (by omega) (by simp; omega))
    simp only [List.take_succ_cons, limbsToNatList]
    rw [hl]

theorem top_take {l : List Word} {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ l.length) (h : l.getD (j - 1) 0 ≠ 0) :
    TopNonzero (l.take j) := by
  intro x hx
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hj, List.getElem?_take] at hx
  simp only [show j - 1 < j by omega, ↓reduceIte] at hx
  rw [List.getD_eq_getElem?_getD, hx] at h
  exact h

/-- Limb `j` during a pass that has divided the limbs from `i` on: the limbs below `i` as they
were, those from `i` on the quotient of the top limbs. -/
def divMix (qs : List Word) (i j : Nat) : Word :=
  if j < i then qs.getD j 0 else (divLimbs chunkBase 0 (qs.drop i)).1.getD (j - i) 0

/-! ## Limb addresses -/

theorem eval_limb (c : Core) {w : Word} {i : Nat} (hr8 : c.readReg .r8 = w)
    (hcx : c.readReg .rcx = UInt64.ofNat i) (hfit : w.toNat + 24 + 8 * i < 2 ^ 64) :
    (CB.atIdx .r8 24 .rcx .eight).eval c = limbAddr w i := by
  show c.readReg .r8 + c.readReg .rcx * 8 + signExtend32 (UInt32.ofNat 24) = _
  rw [sx_small (by decide), hr8, hcx]
  apply UInt64.toNat_inj.mp
  rw [limbAddr_toNat hfit, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
    toNat_small (show 24 < 2 ^ 64 by decide), toNat_small (show i < 2 ^ 64 by omega),
    show (8 : Word).toNat = 8 from rfl]
  rw [Nat.mod_eq_of_lt (show i * 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem eval_top (c : Core) {w : Word} {j : Nat} (hj : 1 ≤ j) (hr8 : c.readReg .r8 = w)
    (hr9 : c.readReg .r9 = UInt64.ofNat j) (hfit : w.toNat + 24 + 8 * j < 2 ^ 64) :
    (CB.atIdx .r8 16 .r9 .eight).eval c = limbAddr w (j - 1) := by
  show c.readReg .r8 + c.readReg .r9 * 8 + signExtend32 (UInt32.ofNat 16) = _
  rw [sx_small (by decide), hr8, hr9]
  apply UInt64.toNat_inj.mp
  rw [limbAddr_toNat (by omega), UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
    toNat_small (show 16 < 2 ^ 64 by decide), toNat_small (show j < 2 ^ 64 by omega),
    show (8 : Word).toNat = 8 from rfl]
  rw [Nat.mod_eq_of_lt (show j * 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

section Pass

variable {P : ShellAt} {base : Nat} {t : RenderTargets} {R E : Nat}
  (hP : RenderAt P base t R E) (h32 : base + RB.count ≤ 2 ^ 32)
include hP h32

/-- `divInner`/`divStep`: the limbs below `rcx` divided by `10^19`, top limb first, carrying the
remainder in `rdx`. -/
theorem div_loop (qs : List Word) {w : Word} (hfit : w.toNat + 24 + 8 * qs.length < 2 ^ 64) :
    ∀ (i : Nat) (c : Core), i ≤ qs.length → c.readReg .rcx = UInt64.ofNat i →
      c.readReg .rdx = UInt64.ofNat (divLimbs chunkBase 0 (qs.drop i)).2 → c.readReg .r8 = w →
      c.readReg .r10 = UInt64.ofNat chunkBase → WordsAt c.memory w qs.length (divMix qs i) →
      ∃ c', Goes P c (P.addr (base + RB.divInner) 0) c' (P.addr (base + RB.strip) 0) ∧
        WordsAt c'.memory w qs.length (fun j => (divLimbs chunkBase 0 qs).1.getD j 0) ∧
        c'.readReg .rdx = UInt64.ofNat (divLimbs chunkBase 0 qs).2 ∧
        (∀ y : Word, y.toNat < w.toNat + 24 ∨ w.toNat + 24 + 8 * qs.length ≤ y.toNat →
          c'.memory.bytes y = c.memory.bytes y) ∧
        c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable ∧
        ∀ r, r ∉ [GPR.rax, .rcx, .rdx] → c'.readReg r = c.readReg r
  | 0, c, _, hcx, hdx, _, _, hW => by
    have hb := rb_lt hP (i := RB.divInner) (by decide)
    have k := (hP.2 RB.divInner (by decide)).trans (render_divInner base t R E)
    have g := goes_cmpI hb (j := 0) (by rw [k]; try rfl) (by rw [k]; try rfl) c (taken := true)
      (by rw [holds_eq, sx_small (v := 0) (by decide), hcx]; decide)
      (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
    simp only [↓reduceIte] at g
    refine ⟨c, g, fun j hj => ?_, by simpa using hdx, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩
    rw [hW j hj]
    simp [divMix]
  | i + 1, c, hi, hcx, hdx, hr8, hr10, hW => by
    have hbI := rb_lt hP (i := RB.divInner) (by decide)
    have kI := (hP.2 RB.divInner (by decide)).trans (render_divInner base t R E)
    have hbS := rb_lt hP (i := RB.divStep) (by decide)
    have kS := (hP.2 RB.divStep (by decide)).trans (render_divStep base t R E)
    have g0 := goes_cmpI hbI (j := 0) (by rw [kI]; try rfl) (by rw [kI]; try rfl) c (taken := false)
      (by rw [holds_eq, sx_small (v := 0) (by decide), hcx, beq_ofNat _ (by decide), toNat_small (by omega)]
          simp)
      (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
    simp only [Bool.false_eq_true, ↓reduceIte] at g0
    have hlt : i < qs.length := by omega
    have hgd : qs.getD i 0 = qs[i] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hdrop : qs.drop i = qs.getD i 0 :: qs.drop (i + 1) := by
      rw [hgd]
      exact List.drop_eq_getElem_cons hlt
    have hrem := (divLimbs_spec (r := 0) chunkBase_pos chunkBase_pos (qs.drop (i + 1))).1
    have hcb := chunkBase_lt
    have hx := (qs.getD i 0).toNat_lt
    have hdiv : divLimbs chunkBase 0 (qs.drop i) =
        (UInt64.ofNat (((divLimbs chunkBase 0 (qs.drop (i + 1))).2 * 2 ^ 64 + (qs.getD i 0).toNat) / chunkBase) ::
          (divLimbs chunkBase 0 (qs.drop (i + 1))).1,
         ((divLimbs chunkBase 0 (qs.drop (i + 1))).2 * 2 ^ 64 + (qs.getD i 0).toNat) % chunkBase) := by
      rw [hdrop]
      rfl
    have hs1 : UInt64.ofNat (i + 1) - UInt64.ofNat 1 = UInt64.ofNat i := ofNat_sub (by omega) (by omega)
    have hfi : w.toNat + 24 + 8 * i < 2 ^ 64 := by omega
    obtain ⟨c4, g4, h4cx, h4dx, h4r8, h4r10, h4mem, h4k⟩ : ∃ c4,
        Goes P c (P.addr (base + RB.divStep) 0) c4 (P.addr (base + RB.divInner) 0) ∧
        c4.readReg .rcx = UInt64.ofNat i ∧
        c4.readReg .rdx = UInt64.ofNat (divLimbs chunkBase 0 (qs.drop i)).2 ∧
        c4.readReg .r8 = w ∧ c4.readReg .r10 = UInt64.ofNat chunkBase ∧
        c4.memory = c.memory.write .w64 (limbAddr w i) (UInt64.ofNat (((divLimbs chunkBase 0 (qs.drop (i + 1))).2 * 2 ^ 64 + (qs.getD i 0).toNat) / chunkBase)) ∧
        ∀ r, r ∉ [GPR.rax, .rcx, .rdx] → c4.readReg r = c.readReg r := by
      have hc1 : (c.setReg .rcx (AluOp.sub.eval (c.readReg .rcx) (AluSource.eval (.imm (UInt32.ofNat 1)) c))).readReg
          .rcx = UInt64.ofNat i := by
        simp only [rd_set, ↓reduceIte, AluOp.eval, AluSource.eval, hcx, sx1, hs1]
      have hc1r8 : (c.setReg .rcx (AluOp.sub.eval (c.readReg .rcx) (AluSource.eval (.imm (UInt32.ofNat 1)) c))).readReg
          .r8 = w := by
        simp only [rd_set, reduceCtorEq, ↓reduceIte, hr8]
      refine ⟨_, (goes_alu hbS (j := 0) (op := .sub) (r := .rcx) (src := .imm (UInt32.ofNat 1))
          (by rw [kS]; try rfl) c).trans
        ((goes_load64F hbS (j := 1) (r := .rax) (a := CB.atIdx .r8 24 .rcx .eight) (v := qs.getD i 0)
          (by rw [kS]; try rfl) _ (by
            rw [eval_limb _ hc1r8 hc1 hfi, mem_set, hW i hlt]
            simp [divMix])).trans
        ((goes_div128 hbS (j := 2) (r := .r10) (by rw [kS]; try rfl) _ (by
            simp only [rd_set, reduceCtorEq, ↓reduceIte, hdx, hr10, toNat_small hcb]
            rw [toNat_small (by omega)]
            exact hrem)).trans
        ((goes_store64F hbS (j := 3) (a := CB.atIdx .r8 24 .rcx .eight) (r := .rax)
          (by rw [kS]; try rfl) _).trans
        (goes_jmp hbS (by rw [kS]; try rfl) (rb_tgt h32 (by decide)) (by rw [kS]; try rfl) _)))),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [rd_mem, rd_set, reduceCtorEq, ↓reduceIte] using hc1
      · rw [hdiv]
        simp only [rd_mem, rd_set, reduceCtorEq, ↓reduceIte, hdx, hr10, toNat_small hcb,
          toNat_small (show (divLimbs chunkBase 0 (List.drop (i + 1) qs)).2 < 2 ^ 64 by omega)]
      · simp only [rd_mem, rd_set, reduceCtorEq, ↓reduceIte, hr8]
      · simp only [rd_mem, rd_set, reduceCtorEq, ↓reduceIte, hr10]
      · show Memory.write _ _ _ _ = _
        have hev := eval_limb (c := (((c.setReg .rcx (AluOp.sub.eval (c.readReg .rcx)
            (AluSource.eval (.imm (UInt32.ofNat 1)) c))).setReg .rax (qs.getD i 0)).setReg .rax
            (UInt64.ofNat (((divLimbs chunkBase 0 (qs.drop (i + 1))).2 * 2 ^ 64 + (qs.getD i 0).toNat) /
              chunkBase))).setReg .rdx
            (UInt64.ofNat (((divLimbs chunkBase 0 (qs.drop (i + 1))).2 * 2 ^ 64 + (qs.getD i 0).toNat) %
              chunkBase))) (w := w) (i := i)
          (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hr8])
          (by simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hcx, sx1, hs1]) hfi
        simp only [rd_set, mem_set, reduceCtorEq, ↓reduceIte, hdx, hr10, toNat_small hcb,
          toNat_small (show (divLimbs chunkBase 0 (List.drop (i + 1) qs)).2 < 2 ^ 64 by omega)
          ] at hev ⊢
        rw [hev]
      · intro r hr
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        obtain ⟨h1, h2, h3⟩ := hr
        simp [rd_set, rd_mem, h1, h2, h3]
    have hW4 : WordsAt c4.memory w qs.length (divMix qs i) := by
      rw [h4mem]
      intro j hj
      have hw := WordsAt.write hW hlt (UInt64.ofNat (((divLimbs chunkBase 0 (qs.drop (i + 1))).2 * 2 ^ 64 + (qs.getD i 0).toNat) / chunkBase)) hfit j hj
      rw [hw]
      simp only [divMix]
      by_cases hji : j = i
      · subst hji
        rw [hdiv]
        simp
      · simp only [hji, ↓reduceIte]
        by_cases hj' : j < i
        · simp [hj', show j < i + 1 by omega]
        · rw [hdiv]
          simp only [hj', show ¬ j < i + 1 by omega, ↓reduceIte]
          rw [show j - i = (j - (i + 1)) + 1 by omega]
          rfl
    obtain ⟨c', g', hW', hdx', hfr', hr', hw', hk'⟩ := div_loop qs hfit i c4 (by omega) h4cx h4dx h4r8 h4r10 hW4
    refine ⟨c', g0.trans (g4.trans g'), hW', hdx', fun y hy => ?_, by rw [hr', h4mem]; exact (write_perms _ _ _ _).1,
      by rw [hw', h4mem]; exact (write_perms _ _ _ _).2, fun r hr => (hk' r hr).trans (h4k r hr)⟩
    rw [hfr' y hy, h4mem]
    exact write_bytes_out _ _ _ _ _ (by rw [limbAddr_toNat hfi]; show _ + 8 < _; omega)
      (by rw [limbAddr_toNat hfi]; show _ ∨ _ + 8 ≤ _; omega)

/-- `strip`/`strip1`/`strip2`: zero top limbs dropped; `lastInit` when none is left, `padInit`
with a nonzero top limb otherwise. -/
theorem strip_loop (qs : List Word) {w : Word} (hfit : w.toNat + 24 + 8 * qs.length < 2 ^ 64) :
    ∀ (j : Nat) (c : Core), j ≤ qs.length → c.readReg .r9 = UInt64.ofNat j → c.readReg .r8 = w →
      WordsAt c.memory w qs.length (fun i => qs.getD i 0) →
      (∀ i, j ≤ i → i < qs.length → qs.getD i 0 = 0) →
      ∃ c' j', j' ≤ j ∧
        Goes P c (P.addr (base + RB.strip) 0) c'
          (P.addr (if j' = 0 then base + RB.lastInit else base + RB.padInit) 0) ∧
        c'.memory = c.memory ∧ c'.readReg .r9 = UInt64.ofNat j' ∧
        (∀ i, j' ≤ i → i < qs.length → qs.getD i 0 = 0) ∧ (j' ≠ 0 → qs.getD (j' - 1) 0 ≠ 0) ∧
        ∀ r, r ∉ [GPR.rax, .r9] → c'.readReg r = c.readReg r
  | 0, c, _, h9, _, _, hz => by
    have hb := rb_lt hP (i := RB.strip) (by decide)
    have k := (hP.2 RB.strip (by decide)).trans (render_strip base t R E)
    have g := goes_cmpI hb (j := 0) (by rw [k]; try rfl) (by rw [k]; try rfl) c (taken := true)
      (by rw [holds_eq, sx_small (v := 0) (by decide), h9]; decide)
      (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
    simp only [↓reduceIte] at g
    exact ⟨c, 0, Nat.le_refl 0, by simpa using g, rfl, h9, hz, fun h => absurd rfl h, fun _ _ => rfl⟩
  | j + 1, c, hj, h9, h8, hW, hz => by
    have hb := rb_lt hP (i := RB.strip) (by decide)
    have k := (hP.2 RB.strip (by decide)).trans (render_strip base t R E)
    have hb1 := rb_lt hP (i := RB.strip1) (by decide)
    have k1 := (hP.2 RB.strip1 (by decide)).trans (render_strip1 base t R E)
    have hb2 := rb_lt hP (i := RB.strip2) (by decide)
    have k2 := (hP.2 RB.strip2 (by decide)).trans (render_strip2 base t R E)
    have g0 := goes_cmpI hb (j := 0) (by rw [k]; try rfl) (by rw [k]; try rfl) c (taken := false)
      (by rw [holds_eq, sx_small (v := 0) (by decide), h9, beq_ofNat _ (by decide), toNat_small (by omega)]
          simp)
      (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
    simp only [Bool.false_eq_true, ↓reduceIte] at g0
    have g1 := goes_load64F hb1 (j := 0) (r := .rax) (a := CB.atIdx .r8 16 .r9 .eight) (v := qs.getD j 0)
      (by rw [k1]; try rfl) c
      (by rw [eval_top c (by omega) h8 h9 (by omega), Nat.add_sub_cancel, hW j (by omega)])
    have g2 := goes_ifNz' hb1 (j := 1) (by rw [k1]; try rfl) (by rw [k1]; try rfl) (c.setReg .rax (qs.getD j 0))
      (qs.getD j 0 ≠ 0) (by
        simp only [rd_set, ↓reduceIte]
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq])
      (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
    by_cases hq : qs.getD j 0 ≠ 0
    · simp only [hq, ne_eq, not_false_eq_true, ↓reduceIte] at g2
      refine ⟨c.setReg .rax (qs.getD j 0), j + 1, Nat.le_refl _, ?_, rfl, ?_, hz, fun _ => hq, ?_⟩
      · simp only [Nat.add_one_ne_zero, ↓reduceIte]
        exact g0.trans (g1.trans g2)
      · simp only [rd_set, reduceCtorEq, ↓reduceIte, h9]
      · intro r hr
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        simp [rd_set, hr.1]
    · simp only [hq, ↓reduceIte] at g2
      have hs1 : UInt64.ofNat (j + 1) - UInt64.ofNat 1 = UInt64.ofNat j := ofNat_sub (by omega) (by omega)
      obtain ⟨c3, g3, h93, h83, hm3, hk3⟩ : ∃ c3,
          Goes P (c.setReg .rax (qs.getD j 0)) (P.addr (base + RB.strip2) 0) c3 (P.addr (base + RB.strip) 0) ∧
          c3.readReg .r9 = UInt64.ofNat j ∧ c3.readReg .r8 = w ∧ c3.memory = c.memory ∧
          ∀ r, r ∉ [GPR.rax, .r9] → c3.readReg r = c.readReg r := by
        refine ⟨_, (goes_alu hb2 (j := 0) (op := .sub) (r := .r9) (src := .imm (UInt32.ofNat 1))
            (by rw [k2]; try rfl) (c.setReg .rax (qs.getD j 0))).trans
          (goes_jmp hb2 (by rw [k2]; try rfl) (rb_tgt h32 (by decide)) (by rw [k2]; try rfl) _), ?_, ?_, rfl, ?_⟩
        · simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, h9, sx1, hs1]
        · simp only [rd_set, reduceCtorEq, ↓reduceIte, h8]
        · intro r hr
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
          simp [rd_set, hr.1, hr.2]
      obtain ⟨c', j', hj', g', hm', h9', hz', hnz', hk'⟩ := strip_loop qs hfit j c3 (by omega) h93 h83
        (by rw [hm3]; exact hW)
        (fun i hi hil => by
          rcases Nat.lt_or_ge i (j + 1) with h | h
          · rw [show i = j by omega]; simpa using hq
          · exact hz i h hil)
      refine ⟨c', j', by omega, g0.trans (g1.trans (g2.trans (g3.trans g'))), hm'.trans hm3, h9', hz', hnz', ?_⟩
      intro r hr
      rw [hk' r hr, hk3 r hr]

/-- **One pass.** From `divOuter` with the canonical-length limbs `qs` of the cell at `r8`: the
quotient by `10^19` with its zero top limbs dropped, the remainder in `rdx`; `lastInit` when the
quotient is zero, `padInit` with `r9` its limb count otherwise. -/
theorem pass_run (c : Core) {w : Word} {qs : List Word} (hr8 : c.readReg .r8 = w)
    (hr10 : c.readReg .r10 = UInt64.ofNat chunkBase) (hr9 : c.readReg .r9 = UInt64.ofNat qs.length)
    (hfit : w.toNat + 24 + 8 * qs.length < 2 ^ 64)
    (hW : WordsAt c.memory w qs.length (fun j => qs.getD j 0)) :
    ∃ c' j', j' ≤ qs.length ∧
      Goes P c (P.addr (base + RB.divOuter) 0) c'
        (P.addr (if j' = 0 then base + RB.lastInit else base + RB.padInit) 0) ∧
      WordsAt c'.memory w j' (fun j => ((divLimbs chunkBase 0 qs).1.take j').getD j 0) ∧
      ((divLimbs chunkBase 0 qs).1.take j').length = j' ∧
      limbsToNatList ((divLimbs chunkBase 0 qs).1.take j') * chunkBase + (c'.readReg .rdx).toNat =
        limbsToNatList qs ∧
      (c'.readReg .rdx).toNat < chunkBase ∧
      (j' ≠ 0 → TopNonzero ((divLimbs chunkBase 0 qs).1.take j')) ∧
      c'.readReg .r8 = w ∧ c'.readReg .r10 = UInt64.ofNat chunkBase ∧ c'.readReg .r9 = UInt64.ofNat j' ∧
      (∀ y : Word, y.toNat < w.toNat + 24 ∨ w.toNat + 24 + 8 * qs.length ≤ y.toNat →
        c'.memory.bytes y = c.memory.bytes y) ∧
      c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable ∧
      ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .r9] → c'.readReg r = c.readReg r := by
  have hb := rb_lt hP (i := RB.divOuter) (by decide)
  have k := (hP.2 RB.divOuter (by decide)).trans (render_divOuter base t R E)
  have hcb := chunkBase_lt
  have g0 := (goes_movI hb (j := 0) (r := .rdx) (v := 0) (by rw [k]; try rfl) c).trans
    ((goes_movR hb (j := 1) (d := .rcx) (s := .r9) (by rw [k]; try rfl) _).trans
    (goes_jmp hb (by rw [k]; try rfl) (rb_tgt h32 (by decide)) (by rw [k]; try rfl) _))
  obtain ⟨c1, g1, hW1, hdx1, hfr1, hr1, hw1, hk1⟩ := div_loop hP h32 qs hfit qs.length
    ((c.setReg .rdx (UInt64.ofNat 0)).setReg .rcx ((c.setReg .rdx (UInt64.ofNat 0)).readReg .r9)) (Nat.le_refl _)
    (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hr9])
    (by simp only [rd_set, reduceCtorEq, ↓reduceIte, List.drop_length]; rfl)
    (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hr8])
    (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hr10])
    (fun j hj => by rw [mem_set, mem_set, hW j hj]; simp [divMix, hj])
  have hk1' : ∀ r, r ∉ [GPR.rax, .rcx, .rdx] → c1.readReg r = c.readReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    rw [hk1 r (by simp [hr.1, hr.2.1, hr.2.2])]
    simp [rd_set, hr.2.1, hr.2.2]
  have hlen := divLimbs_length chunkBase 0 qs
  obtain ⟨c2, j', hj', g2, hm2, h92, hz2, hnz2, hk2⟩ := strip_loop hP h32 (divLimbs chunkBase 0 qs).1
    (by rw [hlen]; exact hfit) qs.length c1 (by omega)
    (by rw [hk1' .r9 (by simp), hr9]) (by rw [hk1' .r8 (by simp), hr8]) (by rw [hlen]; exact hW1)
    (fun i hi hil => by omega)
  have hspec := (divLimbs_spec (r := 0) chunkBase_pos chunkBase_pos qs)
  have hdx2 : c2.readReg .rdx = UInt64.ofNat (divLimbs chunkBase 0 qs).2 := by rw [hk2 .rdx (by simp), hdx1]
  have hdxn : (c2.readReg .rdx).toNat = (divLimbs chunkBase 0 qs).2 := by
    rw [hdx2, toNat_small (by omega)]
  refine ⟨c2, j', by omega, g0.trans (g1.trans g2), ?_, by simp [hlen]; omega, ?_, by rw [hdxn]; exact hspec.1,
    fun h => top_take (by omega) (by omega) (hnz2 h), by rw [hk2 .r8 (by simp), hk1' .r8 (by simp), hr8],
    by rw [hk2 .r10 (by simp), hk1' .r10 (by simp), hr10], h92, fun y hy => by rw [hm2, hfr1 y hy]; rfl,
    by rw [hm2, hr1]; rfl, by rw [hm2, hw1]; rfl, ?_⟩
  · rw [hm2]
    exact WordsAt.mono hW1 (by omega) fun j hj => getD_take hj
  · rw [hdxn, ← limbs_take _ j' hz2]
    simpa [Nat.zero_mul, Nat.zero_add] using hspec.2
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    rw [hk2 r (by simp [hr.1, hr.2.2.2]), hk1' r (by simp [hr.1, hr.2.1, hr.2.2.1])]

end Pass

end IxCC.X86.Exe.Cells
