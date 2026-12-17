import IxCC.X86.Exe.Cells.Proof.RenderDiv

/-! # Rendering a cell result in decimal

`renderBig_run`: from the render block `room`, with `r8` a cell whose canonical limbs lie inside
the region, the render blocks either take a buffer of `20·size + 64` bytes above or below the cell
and write the numeral of the cell's value and a newline into it, reaching `output` with `rsi` the
line's first byte and `rbx` its end, or, with room on neither side, reach the report of heap
exhaustion. The limbs are divided by `10^19` in place; every write stays inside the region. A
store the memory does not allow faults instead.

`outer_loop` runs the passes (`pass_run`) and their digits (`pad_loop`, `last_loop`) by strong
induction on the value still to print. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (natDecimal digitsPad divLimbs)
open IxCC.Rt (limbsToNatList)
open SB CB ShellAt

/-! ## Runs that do not fault -/

/-- From machine `c` at `a`, whatever the flags, the shell runs to machine `c'` at `a'`. -/
def GoesOk (P : ShellAt) (c : Core) (a : Word) (c' : Core) (a' : Word) : Prop :=
  ∀ fl : ByteEval.Flags, ∃ n fl', ByteEval.run P.image fetchBase n ⟨c, a, fl⟩ = .ok ⟨c', a', fl'⟩

namespace GoesOk

variable {P : ShellAt}

theorem trans {c c₁ c₂ : Core} {a a₁ a₂ : Word} (h₁ : GoesOk P c a c₁ a₁) (h₂ : GoesOk P c₁ a₁ c₂ a₂) :
    GoesOk P c a c₂ a₂ := fun fl =>
  let ⟨n₁, f₁, e₁⟩ := h₁ fl
  let ⟨n₂, f₂, e₂⟩ := h₂ f₁
  ⟨n₁ + n₂, f₂, run_comp e₁ e₂⟩

theorem goes {c c' : Core} {a a' : Word} (h : GoesOk P c a c' a') : Goes P c a c' a' := fun fl => .inl (h fl)

end GoesOk

namespace ShellAt

variable {P : ShellAt}

theorem ok_movI {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mI r v)) (c : Core) :
    GoesOk P c (P.addr b j) (c.setReg r (UInt64.ofNat v)) (P.addr b (j + 1)) := fun fl =>
  ⟨1, fl, run_one (step_movI hb hi c fl)⟩

theorem ok_movR {b j : Nat} (hb : b < P.prog.blocks.size) {d s : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mR d s)) (c : Core) :
    GoesOk P c (P.addr b j) (c.setReg d (c.readReg s)) (P.addr b (j + 1)) := fun fl =>
  ⟨1, fl, run_one (step_movR hb hi c fl)⟩

theorem ok_lea {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.lea r a))) (c : Core) :
    GoesOk P c (P.addr b j) (c.setReg r (a.eval c)) (P.addr b (j + 1)) := fun fl =>
  ⟨1, fl, run_one (step_lea hb hi c fl)⟩

theorem ok_alu {b j : Nat} (hb : b < P.prog.blocks.size) {op : AluOp} {r : GPR} {src : AluSource}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.alu op .w64 r src))) (c : Core) :
    GoesOk P c (P.addr b j) (c.setReg r (op.eval (c.readReg r) (src.eval c))) (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := step_alu hb hi c fl
  ⟨1, fl', run_one e⟩

theorem ok_jmp {b : Nat} (hb : b < P.prog.blocks.size) {t : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.jmp t) (ht : t < 2 ^ 32) {j : Nat}
    (hsz : (blockAt P.prog b).instructions.size = j) (c : Core) :
    GoesOk P c (P.addr b j) c (P.addr t 0) := fun fl =>
  ⟨1, fl, run_one (step_jmp (s := ⟨c, P.addr b j, fl⟩) hb hterm ht (by rw [hsz]))⟩

theorem ok_cmpR' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r s : GPR} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s cd t f) (c : Core) (p : Prop) [Decidable p]
    (htk : cd.holds .w64 (c.readReg r) (c.readReg s) = decide p)
    (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    GoesOk P c (P.addr b j) c (P.addr (if p then t else f) 0) := by
  have h : GoesOk P c (P.addr b j) c (P.addr (if decide p = true then t else f) 0) := fun fl =>
    let ⟨fl', e⟩ := run_cmpR hb hsz hterm c fl htk ht hf
    ⟨_, fl', e⟩
  simpa only [decide_eq_true_eq] using h

end ShellAt

/-! ## Facts -/

theorem rd_set_ne (c : Core) {r r' : GPR} (v : Word) (h : r' ≠ r) : (c.setReg r v).readReg r' = c.readReg r' := by
  simp only [rd_set, h, ↓reduceIte]

theorem ne_of_not_mem {r s : GPR} {L : List GPR} (hr : r ∉ L) (hs : s ∈ L) : r ≠ s := fun h => hr (h ▸ hs)

theorem not_mem_of {L L' : List GPR} (hs : ∀ r ∈ L', r ∈ L) {r : GPR} (hr : r ∉ L) : r ∉ L' :=
  fun h => hr (hs r h)

theorem slice_length (m : Memory) (a : Word) (n : Nat) : (slice m a n).length = n := by
  simp [slice]

/-- Canonical limbs: at least one, the top one nonzero. -/
theorem canonical_top : ∀ {ls : List Word}, Rt.isCanonicalLimbsList ls = true → 1 ≤ ls.length ∧ TopNonzero ls
  | [], h => by simp [Rt.isCanonicalLimbsList] at h
  | [x], h => by
    refine ⟨by simp, fun y hy => ?_⟩
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy
    intro h0
    subst h0
    have h' : decide (Rt.natLimit ≤ (0 : Word).toNat) = true := h
    exact absurd h' (by decide)
  | a :: b :: rest, h => by
    refine ⟨by simp, fun y hy => ?_⟩
    have e : (b :: rest).getLast? = some y := by simpa using hy
    have h' : (match (b :: rest).getLast? with
        | some top => top != 0
        | none => false) = true := h
    rw [e] at h'
    simpa using h'

theorem eval_x5 (c : Core) :
    (CB.atIdx .r9 0 .r9 .four).eval c = c.readReg .r9 + c.readReg .r9 * 4 + signExtend32 (UInt32.ofNat 0) := rfl

theorem eval_end (c : Core) :
    (CB.atIdx .r8 24 .r9 .eight).eval c = c.readReg .r8 + c.readReg .r9 * 8 + signExtend32 (UInt32.ofNat 24) := rfl

/-- The registers the render loops move. -/
abbrev rLoop : List GPR := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11]

/-! ## The passes -/

section Outer

variable {P : ShellAt} {base : Nat} {t : RenderTargets} {R E : Nat}
  (hP : RenderAt P base t R E) (h32 : base + RB.count ≤ 2 ^ 32)
include hP h32

/-- **The passes.** At `divOuter` with the limbs `qs` of value `Q` and the line's tail
`[p, B)` such that `natDecimal Q` followed by it is the line of `V`: the blocks write the rest of
the line and reach `output`. The buffer `[B - need, B)` lies inside the region and apart from the
limbs. -/
theorem outer_loop {w : Word} {k B need V : Nat} {m0 : Memory} {c0 : Core}
    (hE : E < 2 ^ 63) (hBE : B ≤ E) (hRB : R + need ≤ B) (hV : (natDecimal V).length + 1 ≤ need)
    (hRw : R ≤ w.toNat) (hwE : w.toNat + 24 + 8 * k ≤ E)
    (hdisj : B ≤ w.toNat + 24 ∨ w.toNat + 24 + 8 * k + need ≤ B) :
    ∀ (Q : Nat) (c : Core) (qs : List Word) (p : Nat), limbsToNatList qs = Q → 1 ≤ qs.length →
      qs.length ≤ k → TopNonzero qs → c.readReg .r8 = w → c.readReg .r10 = UInt64.ofNat chunkBase →
      c.readReg .r9 = UInt64.ofNat qs.length → c.readReg .rbx = UInt64.ofNat B →
      c.readReg .rsi = UInt64.ofNat p → WordsAt c.memory w qs.length (fun j => qs.getD j 0) → p ≤ B →
      natDecimal Q ++ slice c.memory (UInt64.ofNat p) (B - p) = natDecimal V ++ [10] →
      (∀ y : Word, y.toNat < R ∨ E ≤ y.toNat → c.memory.bytes y = m0.bytes y) →
      c.memory.readable = m0.readable → c.memory.writable = m0.writable →
      (∀ r, r ∉ rLoop → c.readReg r = c0.readReg r) →
      ∃ c' p', Goes P c (P.addr (base + RB.divOuter) 0) c' (P.addr (base + RB.output) 0) ∧
        c'.readReg .rbx = UInt64.ofNat B ∧ c'.readReg .rsi = UInt64.ofNat p' ∧
        p' + (natDecimal V).length + 1 = B ∧
        slice c'.memory (UInt64.ofNat p') ((natDecimal V).length + 1) = natDecimal V ++ [10] ∧
        (∀ y : Word, y.toNat < R ∨ E ≤ y.toNat → c'.memory.bytes y = m0.bytes y) ∧
        c'.memory.readable = m0.readable ∧ c'.memory.writable = m0.writable ∧
        ∀ r, r ∉ rLoop → c'.readReg r = c0.readReg r := by
  intro Q
  induction Q using Nat.strongRecOn with
  | _ Q ih =>
  intro c qs p hQ hl1 hlk htop h8 h10 h9 hbx hsi hW hpB hsl hfr hrd hwr hkr
  have hlen := congrArg List.length hsl
  rw [List.length_append, List.length_append, slice_length] at hlen
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hlen
  have hfit : w.toNat + 24 + 8 * qs.length < 2 ^ 64 := by omega
  have hcb := chunkBase_lt
  obtain ⟨c1, j', hj', g1, hW1, hl1', hval, hrem, htop', h81, h101, h91, hfr1, hrd1, hwr1, hk1⟩ :=
    pass_run hP h32 c h8 h10 h9 hfit hW
  generalize hqs' : (divLimbs chunkBase 0 qs).1.take j' = qs' at hW1 hl1' hval htop'
  have hdx1 : c1.readReg .rdx = UInt64.ofNat (c1.readReg .rdx).toNat := (UInt64.ofNat_toNat).symm
  generalize hr : (c1.readReg .rdx).toNat = rem at hval hrem hdx1
  rw [hQ] at hval
  have hbx1 : c1.readReg .rbx = UInt64.ofNat B := by rw [hk1 .rbx (by simp), hbx]
  have hsi1 : c1.readReg .rsi = UInt64.ofNat p := by rw [hk1 .rsi (by simp), hsi]
  have hslice1 : slice c1.memory (UInt64.ofNat p) (B - p) = slice c.memory (UInt64.ofNat p) (B - p) :=
    slice_keep (by omega) fun y h1 h2 => hfr1 y (by omega)
  have hfr1' : ∀ y : Word, y.toNat < R ∨ E ≤ y.toNat → c1.memory.bytes y = m0.bytes y :=
    fun y hy => by rw [hfr1 y (by omega), hfr y hy]
  have hkr1 : ∀ r, r ∉ rLoop → c1.readReg r = c0.readReg r := fun r hr =>
    (hk1 r (not_mem_of (by decide) hr)).trans (hkr r hr)
  by_cases hj0 : j' = 0
  · subst hj0
    simp only [↓reduceIte] at g1
    have hq0 : qs' = [] := by rw [← hqs']; simp
    subst hq0
    simp only [limbsToNatList, Nat.zero_mul, Nat.zero_add] at hval
    subst hval
    have hb := rb_lt hP (i := RB.lastInit) (by decide)
    have k := (hP.2 RB.lastInit (by decide)).trans (render_lastInit base t R E)
    have g2 := (goes_movR hb (j := 0) (d := .rax) (s := .rdx) (by rw [k]; try rfl) c1).trans
      ((goes_movI hb (j := 1) (r := .rcx) (v := 10) (by rw [k]; try rfl) _).trans
      (goes_jmp hb (by rw [k]; try rfl) (rb_tgt h32 (by decide)) (by rw [k]; try rfl) _))
    obtain ⟨c3, g3, hs3, hsl3, hfr3, hrd3, hwr3, hk3⟩ := last_loop hP h32 rem
      ((c1.setReg .rax (c1.readReg .rdx)).setReg .rcx (UInt64.ofNat 10)) p (by omega)
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hdx1])
      (by simp only [rd_set, ↓reduceIte])
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hsi1]) (by omega) (by omega)
    refine ⟨c3, p - (natDecimal rem).length, g1.trans (g2.trans g3), ?_, hs3, by omega, ?_, ?_,
      by rw [hrd3, mem_set, mem_set, hrd1, hrd], by rw [hwr3, mem_set, mem_set, hwr1, hwr], ?_⟩
    · rw [hk3 .rbx (by simp)]
      simp only [rd_set, reduceCtorEq, ↓reduceIte, hbx1]
    · rw [show (natDecimal V).length + 1 = (natDecimal rem).length + (B - p) by omega,
        slice_join _ (by omega) (by omega) _ (by omega), hsl3,
        slice_keep (m := ((c1.setReg .rax (c1.readReg .rdx)).setReg .rcx (UInt64.ofNat 10)).memory)
          (by omega) (fun y h1 h2 => hfr3 y (.inr h1)), mem_set, mem_set, hslice1, hsl]
    · intro y hy
      rw [hfr3 y (by omega), mem_set, mem_set, hfr1' y hy]
    · intro r hr
      have h1 : r ≠ GPR.rax := ne_of_not_mem hr (by decide)
      have h2 : r ≠ GPR.rcx := ne_of_not_mem hr (by decide)
      rw [hk3 r (not_mem_of (by decide) hr), rd_set_ne _ _ h2, rd_set_ne _ _ h1, hkr1 r hr]
  · simp only [hj0, ↓reduceIte] at g1
    have hne : qs' ≠ [] := fun h => by
      rw [h] at hl1'
      simp at hl1'
      omega
    have hQ1 : 1 ≤ limbsToNatList qs' :=
      Nat.le_trans (Nat.one_le_two_pow) (ge_of_topNonzero hne (htop' hj0))
    have hQdiv : Q / chunkBase = limbsToNatList qs' := by
      rw [← hval, Nat.add_comm, Nat.add_mul_div_right _ _ chunkBase_pos, Nat.div_eq_of_lt hrem, Nat.zero_add]
    have hQmod : Q % chunkBase = rem := by
      rw [← hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
    have hge : chunkBase ≤ Q := by
      have := Nat.mul_le_mul_right chunkBase hQ1
      omega
    have hnd : natDecimal Q = natDecimal (limbsToNatList qs') ++ digitsPad 19 rem := by
      rw [← hQdiv, ← hQmod]
      exact Plain.natDecimal_chunk hge
    have hndl : (natDecimal Q).length = (natDecimal (limbsToNatList qs')).length + 19 := by
      rw [hnd, List.length_append, Plain.digitsPad_length]
    have hlt : limbsToNatList qs' < Q := by
      have h2 : limbsToNatList qs' * 2 ≤ limbsToNatList qs' * chunkBase :=
        Nat.mul_le_mul_left _ (by unfold chunkBase; decide)
      omega
    have hb := rb_lt hP (i := RB.padInit) (by decide)
    have k := (hP.2 RB.padInit (by decide)).trans (render_padInit base t R E)
    have g2 := (goes_movR hb (j := 0) (d := .rax) (s := .rdx) (by rw [k]; try rfl) c1).trans
      ((goes_movI hb (j := 1) (r := .r11) (v := 19) (by rw [k]; try rfl) _).trans
      ((goes_movI hb (j := 2) (r := .rcx) (v := 10) (by rw [k]; try rfl) _).trans
      (goes_jmp hb (by rw [k]; try rfl) (rb_tgt h32 (by decide)) (by rw [k]; try rfl) _)))
    obtain ⟨c3, g3, hs3, hsl3, hfr3, hrd3, hwr3, hk3⟩ := pad_loop hP h32 19
      (((c1.setReg .rax (c1.readReg .rdx)).setReg .r11 (UInt64.ofNat 19)).setReg .rcx (UInt64.ofNat 10))
      rem p (by decide) (by decide)
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte])
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hdx1])
      (by omega) (by simp only [rd_set, ↓reduceIte])
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hsi1])
      (by omega) (by omega)
    have hc2 : ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rsi, .r11] →
        c3.readReg r = c1.readReg r := fun r hr => by
      rw [hk3 r (not_mem_of (by decide) hr)]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      obtain ⟨h1, h2, _, _, h5⟩ := hr
      simp only [rd_set, h1, h2, h5, ↓reduceIte]
    have hm3 : ∀ y : Word, y.toNat < p - 19 ∨ p ≤ y.toNat → c3.memory.bytes y = c1.memory.bytes y :=
      fun y hy => by rw [hfr3 y hy]; rfl
    obtain ⟨c', p', g', hbx', hsi', hp', hsl', hfr', hrd', hwr', hk'⟩ :=
      ih (limbsToNatList qs') hlt c3 qs' (p - 19) rfl (by omega) (by omega) (htop' hj0)
        (by rw [hc2 .r8 (by decide), h81]) (by rw [hc2 .r10 (by decide), h101])
        (by rw [hc2 .r9 (by decide), h91, hl1']) (by rw [hc2 .rbx (by decide), hbx1]) hs3
        (by
          rw [hl1']
          exact WordsAt.keep hW1 (by omega) fun y h1 h2 => hm3 y (by omega))
        (by omega)
        (by
          rw [show B - (p - 19) = 19 + (B - p) by omega, slice_join _ (by omega) (by omega) _ (by omega),
            hsl3, slice_keep (m := c1.memory) (by omega) (fun y h1 h2 => hm3 y (.inr h1)), hslice1,
            ← List.append_assoc, ← hnd, hsl])
        (fun y hy => by rw [hm3 y (by omega), hfr1' y hy])
        (by rw [hrd3]; exact hrd1.trans hrd) (by rw [hwr3]; exact hwr1.trans hwr)
        (fun r hr => by rw [hc2 r (not_mem_of (by decide) hr), hkr1 r hr])
    exact ⟨c', p', g1.trans (g2.trans (g3.trans g')), hbx', hsi', hp', hsl', hfr', hrd', hwr', hk'⟩

end Outer

/-! ## The render blocks from `room` -/

/-- **Rendering a cell result.** From `room`, with `r8` the cell at `w` and `r9` its size, its
limbs those `readWordsList` reads over the part of the region Lir uses, canonical: if a buffer of
`20·size + 64` bytes fits above the cell or below it inside the region, the blocks write the
numeral of the value and a newline at `[rsi, rbx)` inside the region and reach `output`, changing
no byte outside the region and no permission, or fault on a store; otherwise they reach the report
of heap exhaustion without touching memory. -/
theorem renderBig_run {P : ShellAt} {base : Nat} {t : RenderTargets} {D : Driver}
    (hP : RenderAt P base t D.region.toNat (D.region.toNat + D.size.toNat))
    (h32 : base + RB.count ≤ 2 ^ 32) (hth : t.heap < 2 ^ 32)
    (hE : D.region.toNat + D.size.toNat < 2 ^ 62)
    {core : Core} {fl : ByteEval.Flags}
    {w : Word} {ls : List Word} (hr8 : core.readReg .r8 = w) (hr9 : (core.readReg .r9).toNat = ls.length)
    (hls : Rt.readWordsList (D.lirView core.memory) w 0 ls.length = some ls)
    (hcan : Rt.isCanonicalLimbsList ls = true)
    (hlo : D.region.toNat + 16 ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * ls.length ≤ D.region.toNat + D.size.toNat) :
    let v := Rt.limbsToNatList ls
    let need := 20 * ls.length + 64
    let c := w.toNat + 24 + 8 * ls.length
    ((need ≤ D.region.toNat + D.size.toNat - c ∨ need ≤ w.toNat - D.region.toNat) →
      (∃ n core' fl',
        ByteEval.run P.image fetchBase n ⟨core, P.addr (base + RB.room) 0, fl⟩ =
          .ok ⟨core', P.addr (base + RB.output) 0, fl'⟩ ∧
        D.region.toNat ≤ (core'.readReg .rsi).toNat ∧
        (core'.readReg .rbx).toNat = (core'.readReg .rsi).toNat + (Plain.natDecimal v).length + 1 ∧
        (core'.readReg .rbx).toNat ≤ D.region.toNat + D.size.toNat ∧
        slice core'.memory (core'.readReg .rsi) ((Plain.natDecimal v).length + 1) =
          Plain.natDecimal v ++ [10] ∧
        core'.memory.readable = core.memory.readable ∧ core'.memory.writable = core.memory.writable ∧
        (∀ a, D.inRegion a = false → core'.memory.bytes a = core.memory.bytes a) ∧
        ∀ r, r ∉ [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] → core'.readReg r = core.readReg r) ∨
      ∃ m, FaultsWithin P.image ⟨core, P.addr (base + RB.room) 0, fl⟩ m) ∧
    (¬ (need ≤ D.region.toNat + D.size.toNat - c ∨ need ≤ w.toNat - D.region.toNat) →
      ∃ n core' fl',
        ByteEval.run P.image fetchBase n ⟨core, P.addr (base + RB.room) 0, fl⟩ =
          .ok ⟨core', P.addr t.heap 0, fl'⟩ ∧ core'.memory = core.memory ∧
        ∀ r, r ∉ [.rax, .rcx, .rdx] → core'.readReg r = core.readReg r) := by
  intro v need cEnd
  have hneed : need = 20 * ls.length + 64 := rfl
  have hc : cEnd = w.toNat + 24 + 8 * ls.length := rfl
  generalize hR : D.region.toNat = R at hP hE hlo hhi
  generalize hEd : R + D.size.toNat = E at hP hE hhi
  generalize hk : ls.length = k at hr9 hls hhi hneed hc
  have hcb := chunkBase_lt
  have hr9' : core.readReg .r9 = UInt64.ofNat k := by rw [← hr9, UInt64.ofNat_toNat]
  obtain ⟨hl1, htop⟩ := canonical_top hcan
  have hW0 : WordsAt core.memory w k (fun j => ls.getD j 0) := by
    obtain ⟨_, hw⟩ := wordsAt_of_read D core.memory w k 0 ls hls
    intro j hj
    simpa using hw j hj
  have hw64 : w.toNat < 2 ^ 63 := by omega
  -- the block `room`
  have hbR := rb_lt hP (i := RB.room) (by decide)
  have kR := (hP.2 RB.room (by decide)).trans (render_room base t R E)
  have sx0 : signExtend32 (UInt32.ofNat 0) = UInt64.ofNat 0 := by decide
  have sx24 : signExtend32 (UInt32.ofNat 24) = UInt64.ofNat 24 := by decide
  have sx64 : signExtend32 (UInt32.ofNat 64) = UInt64.ofNat 64 := by decide
  have hw' : w = UInt64.ofNat w.toNat := UInt64.ofNat_toNat.symm
  obtain ⟨c1, g1, hm1, hcx1, hax1, h81, h91, hk1⟩ : ∃ c1,
      GoesOk P core (P.addr (base + RB.room) 0) c1 (P.addr (base + RB.room) 7) ∧ c1.memory = core.memory ∧
      c1.readReg .rcx = UInt64.ofNat need ∧ c1.readReg .rax = UInt64.ofNat (E - cEnd) ∧
      c1.readReg .r8 = w ∧ c1.readReg .r9 = UInt64.ofNat k ∧
      ∀ r, r ∉ [GPR.rax, .rcx, .rdx] → c1.readReg r = core.readReg r := by
    refine ⟨_, (ok_lea hbR (j := 0) (r := .rcx) (a := CB.atIdx .r9 0 .r9 .four) (by rw [kR]; try rfl) core).trans
      ((ok_alu hbR (j := 1) (op := .add) (r := .rcx) (src := .reg .rcx) (by rw [kR]; try rfl) _).trans
      ((ok_alu hbR (j := 2) (op := .add) (r := .rcx) (src := .reg .rcx) (by rw [kR]; try rfl) _).trans
      ((ok_alu hbR (j := 3) (op := .add) (r := .rcx) (src := .imm (UInt32.ofNat 64)) (by rw [kR]; try rfl) _).trans
      ((ok_lea hbR (j := 4) (r := .rdx) (a := CB.atIdx .r8 24 .r9 .eight) (by rw [kR]; try rfl) _).trans
      ((ok_movI hbR (j := 5) (r := .rax) (v := E) (by rw [kR]; try rfl) _).trans
      (ok_alu hbR (j := 6) (op := .sub) (r := .rax) (src := .reg .rdx) (by rw [kR]; try rfl) _)))))),
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, eval_x5, hr9', sx0, sx64]
      rw [show (4 : Word) = UInt64.ofNat 4 from rfl]
      simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]
      congr 1
      omega
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, eval_end, hr9', hr8, sx24]
      rw [show (8 : Word) = UInt64.ofNat 8 from rfl, hw']
      simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]
      rw [ofNat_sub (a := E) (b := w.toNat + k * 8 + 24) (by omega) (by omega)]
      congr 1
      omega
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, hr8]
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, hr9']
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      simp [rd_set, h1, h2, h3]
  have g1c := ok_cmpR' hbR (j := 7) (by rw [kR]; try rfl) (by rw [kR]; try rfl) c1 (need ≤ E - cEnd)
    (by rw [holds_unsignedGe, hcx1, hax1, toNat_small (show need < 2 ^ 64 by omega), toNat_small (show E - cEnd < 2 ^ 64 by omega)])
    (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
  -- the block `below0`
  have hb0 := rb_lt hP (i := RB.below0) (by decide)
  have k0 := (hP.2 RB.below0 (by decide)).trans (render_below0 base t R E)
  obtain ⟨c2, g2, hm2, hcx2, h82, h92, hk2⟩ : ∃ c2,
      GoesOk P c1 (P.addr (base + RB.below0) 0) c2
        (P.addr (if need ≤ w.toNat - R then base + RB.below else t.heap) 0) ∧ c2.memory = c1.memory ∧
      c2.readReg .rcx = UInt64.ofNat need ∧ c2.readReg .r8 = w ∧ c2.readReg .r9 = UInt64.ofNat k ∧
      ∀ r, r ∉ [GPR.rax, .rdx] → c2.readReg r = c1.readReg r := by
    have hsub : w - UInt64.ofNat R = UInt64.ofNat (w.toNat - R) := by
      have h := ofNat_sub (a := w.toNat) (b := R) (by omega) (by omega)
      rw [UInt64.ofNat_toNat] at h
      exact h
    refine ⟨_, (ok_movR hb0 (j := 0) (d := .rax) (s := .r8) (by rw [k0]; try rfl) c1).trans
      ((ok_movI hb0 (j := 1) (r := .rdx) (v := R) (by rw [k0]; try rfl) _).trans
      ((ok_alu hb0 (j := 2) (op := .sub) (r := .rax) (src := .reg .rdx) (by rw [k0]; try rfl) _).trans
      (ok_cmpR' hb0 (j := 3) (by rw [k0]; try rfl) (by rw [k0]; try rfl) _ (need ≤ w.toNat - R) ?_
        (rb_tgt h32 (by decide)) hth))), rfl, ?_, ?_, ?_, ?_⟩
    · rw [holds_unsignedGe]
      simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, h81, hcx1, hsub]
      rw [toNat_small (show need < 2 ^ 64 by omega), toNat_small (show w.toNat - R < 2 ^ 64 by omega)]
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, hcx1]
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, h81]
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, h91]
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      simp [rd_set, hr.1, hr.2]
  refine ⟨fun hroom => ?_, fun hno => ?_⟩
  rotate_left
  · -- no room on either side
    simp only [not_or, Nat.not_le] at hno
    have g1c' := g1c
    simp only [show ¬ need ≤ E - cEnd by omega, ↓reduceIte] at g1c'
    have g2' := g2
    simp only [show ¬ need ≤ w.toNat - R by omega, ↓reduceIte] at g2'
    have gh := g1.trans (g1c'.trans g2')
    obtain ⟨n, fl', e⟩ := gh fl
    refine ⟨n, c2, fl', e, hm2.trans hm1, fun r hr => ?_⟩
    rw [hk2 r (not_mem_of (by decide) hr), hk1 r hr]
  -- a buffer `[B - need, B)` above or below the cell
  obtain ⟨B, cB, gB, hbxB, hmB, h8B, h9B, hkB, hBE, hRB, hdisj⟩ : ∃ (B : Nat) (cB : Core),
      GoesOk P core (P.addr (base + RB.room) 0) cB (P.addr (base + RB.start) 0) ∧
      cB.readReg .rbx = UInt64.ofNat B ∧ cB.memory = core.memory ∧ cB.readReg .r8 = w ∧
      cB.readReg .r9 = UInt64.ofNat k ∧
      (∀ r, r ∉ [GPR.rax, .rbx, .rcx, .rdx] → cB.readReg r = core.readReg r) ∧
      B ≤ E ∧ R + need ≤ B ∧ (B ≤ w.toNat + 24 ∨ w.toNat + 24 + 8 * k + need ≤ B) := by
    by_cases ha : need ≤ E - cEnd
    · have hbA := rb_lt hP (i := RB.above) (by decide)
      have kA := (hP.2 RB.above (by decide)).trans (render_above base t R E)
      have g := (g1.trans g1c)
      simp only [ha, ↓reduceIte] at g
      refine ⟨E, _, g.trans ((ok_movI hbA (j := 0) (r := .rbx) (v := E) (by rw [kA]; try rfl) c1).trans
        (ok_jmp hbA (by rw [kA]; try rfl) (rb_tgt h32 (by decide)) (by rw [kA]; try rfl) _)),
        by simp [rd_set], hm1, by simp only [rd_set, reduceCtorEq, ↓reduceIte, h81],
        by simp only [rd_set, reduceCtorEq, ↓reduceIte, h91], fun r hr => ?_, Nat.le_refl _, by omega,
        .inr (by omega)⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      rw [rd_set_ne _ _ hr.2.1, hk1 r (by simp [hr.1, hr.2.2.1, hr.2.2.2])]
    · have hb' : need ≤ w.toNat - R := by omega
      have hbB := rb_lt hP (i := RB.below) (by decide)
      have kB := (hP.2 RB.below (by decide)).trans (render_below base t R E)
      have g := (g1.trans g1c)
      simp only [ha, ↓reduceIte] at g
      have g' := g2
      simp only [hb', ↓reduceIte] at g'
      refine ⟨w.toNat, _, g.trans (g'.trans ((ok_movR hbB (j := 0) (d := .rbx) (s := .r8) (by rw [kB]; try rfl) c2).trans
        (ok_jmp hbB (by rw [kB]; try rfl) (rb_tgt h32 (by decide)) (by rw [kB]; try rfl) _))),
        by simp only [rd_set, ↓reduceIte, h82]; exact hw', hm2.trans hm1,
        by simp only [rd_set, reduceCtorEq, ↓reduceIte, h82],
        by simp only [rd_set, reduceCtorEq, ↓reduceIte, h92], fun r hr => ?_, by omega, by omega,
        .inl (by omega)⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      rw [rd_set_ne _ _ hr.2.1, hk2 r (by simp [hr.1, hr.2.2.2]), hk1 r (by simp [hr.1, hr.2.2.1, hr.2.2.2])]
  -- the block `start`: the newline at `B - 1`
  have hbS := rb_lt hP (i := RB.start) (by decide)
  have kS := (hP.2 RB.start (by decide)).trans (render_start base t R E)
  have hs1 : UInt64.ofNat B - UInt64.ofNat 1 = UInt64.ofNat (B - 1) := ofNat_sub (by omega) (by omega)
  obtain ⟨c3, g3, hm3, h83, h93, hbx3, hsi3, h103, hk3⟩ : ∃ c3,
      Goes P cB (P.addr (base + RB.start) 0) c3 (P.addr (base + RB.divOuter) 0) ∧
      c3.memory = cB.memory.write .w8 (UInt64.ofNat (B - 1)) (UInt64.ofNat 10) ∧
      c3.readReg .r8 = w ∧ c3.readReg .r9 = UInt64.ofNat k ∧ c3.readReg .rbx = UInt64.ofNat B ∧
      c3.readReg .rsi = UInt64.ofNat (B - 1) ∧ c3.readReg .r10 = UInt64.ofNat chunkBase ∧
      ∀ r, r ∉ [GPR.rax, .rsi, .r10] → c3.readReg r = cB.readReg r := by
    refine ⟨_, (GoesOk.goes ((ok_movR hbS (j := 0) (d := .rsi) (s := .rbx) (by rw [kS]; try rfl) cB).trans
      ((ok_alu hbS (j := 1) (op := .sub) (r := .rsi) (src := .imm (UInt32.ofNat 1)) (by rw [kS]; try rfl) _).trans
      (ok_movI hbS (j := 2) (r := .rax) (v := 10) (by rw [kS]; try rfl) _)))).trans
      ((goes_store8F hbS (j := 3) (a := at_ .rsi) (r := .rax) (by rw [kS]; try rfl) _).trans
      (GoesOk.goes ((ok_movI hbS (j := 4) (r := .r10) (v := chunkBase) (by rw [kS]; try rfl) _).trans
      (ok_jmp hbS (by rw [kS]; try rfl) (rb_tgt h32 (by decide)) (by rw [kS]; try rfl) _)))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Memory.write _ _ _ _ = _
      rw [eval_at0]
      simp only [rd_set, mem_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hbxB, sx1, hs1]
    · simp only [rd_set, rd_mem, reduceCtorEq, ↓reduceIte, h8B]
    · simp only [rd_set, rd_mem, reduceCtorEq, ↓reduceIte, h9B]
    · simp only [rd_set, rd_mem, reduceCtorEq, ↓reduceIte, hbxB]
    · simp only [rd_set, rd_mem, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hbxB, sx1, hs1]
    · simp only [rd_set, ↓reduceIte]
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      simp [rd_set, rd_mem, h1, h2, h3]
  obtain ⟨hbyte, hframe, hrd3, hwr3⟩ := write8_facts cB.memory (v := 10) (p := B) (by omega) (by omega) (by decide)
  rw [← hm3] at hbyte hframe hrd3 hwr3
  have hVlt : v < 2 ^ (64 * k) := by
    have := limbsToNatList_lt ls
    rw [hk] at this
    exact this
  have hVlen : (natDecimal v).length + 1 ≤ need := by
    have := Plain.natDecimal_length_limbs hVlt (by omega)
    omega
  obtain ⟨c', p', g', hbx', hsi', hp', hsl', hfr', hrd', hwr', hk'⟩ :=
    outer_loop hP h32 (w := w) (k := k) (B := B) (need := need) (V := v) (m0 := core.memory) (c0 := core)
      (by omega) hBE hRB hVlen (by omega) hhi hdisj v c3 ls (B - 1) rfl (by omega) (by omega) htop h83
      h103 (by rw [h93, hk]) hbx3 hsi3
      (by
        rw [hk]
        refine WordsAt.keep (m := core.memory) hW0 (by omega) fun y h1 h2 => ?_
        rw [hframe y (by omega), hmB])
      (by omega)
      (by
        rw [show B - (B - 1) = 1 by omega, hm3, write8_slice_one _ _ (by decide)]
        rfl)
      (fun y hy => by rw [hframe y (by omega), hmB])
      (by rw [hrd3, hmB]) (by rw [hwr3, hmB])
      (fun r hr => by
        rw [hk3 r (not_mem_of (by decide) hr), hkB r (not_mem_of (by decide) hr)])
  have hall := (gB.goes.trans g3).trans g'
  rcases hall fl with ⟨n, fl', e⟩ | hf
  · refine .inl ⟨n, c', fl', e, ?_, ?_, ?_, ?_, hrd', hwr', ?_, hk'⟩
    · rw [hsi', toNat_small (by omega)]
      omega
    · rw [hbx', hsi', toNat_small (by omega), toNat_small (by omega)]
      omega
    · rw [hbx', toNat_small (by omega)]
      exact hBE
    · rw [hsi']
      exact hsl'
    · intro a ha
      apply hfr'
      simp only [Driver.inRegion, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at ha
      omega
  · exact .inr hf

end IxCC.X86.Exe.Cells
