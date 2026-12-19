import IxCC.X86.Exe.Cells.Proof.ReadNat

/-! # Rendering a cell result: memory facts and the digit loops

Facts about byte and word writes, slices and the limbs of a cell, and the two loops that write
decimal digits right to left below `rsi`: `pad_loop` (exactly `j` digits of a remainder,
`Plain.digitsPad`) and `last_loop` (the numeral of the last remainder, `Plain.natDecimal`).
Every store may fault: the loops are stated over `Goes`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (natDecimal digitsPad divLimbs)
open IxCC.Rt (limbsToNatList)
open SB CB ShellAt

/-! ## Words and memory -/

theorem ofNat_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small ha, toNat_small (by omega)]; exact hb),
    toNat_small ha, toNat_small (by omega), toNat_small (by omega)]

theorem writeLittle_perms' (m : Memory) (a v : Word) :
    ∀ n, (m.writeLittle a v n).readable = m.readable ∧ (m.writeLittle a v n).writable = m.writable
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => writeLittle_perms' m a v n

theorem write_perms (m : Memory) (wd : Width) (a v : Word) :
    (m.write wd a v).readable = m.readable ∧ (m.write wd a v).writable = m.writable :=
  writeLittle_perms' m a v _

theorem write_bytes_out (m : Memory) (wd : Width) (a v y : Word) (ha : a.toNat + wd.bytes < 2 ^ 64)
    (hy : y.toNat < a.toNat ∨ a.toNat + wd.bytes ≤ y.toNat) : (m.write wd a v).bytes y = m.bytes y :=
  write_bytes_apart (fun j hj he => by
    have := congrArg UInt64.toNat he
    rw [toNat_add_small _ _ (by omega)] at this
    omega)

theorem write8_byte (m : Memory) (a v : Word) : (m.write .w8 a v).bytes a = UInt8.ofNat v.toNat := by
  have h := Memory.writeLittle_bytes m a v (count := 1) (offset := 0) (by decide) (by decide)
  rw [add_zero'] at h
  rw [← byte_of]
  exact h


/-! ## Slices -/

theorem slice_snoc (m : Memory) (a : Word) (n : Nat) :
    slice m a (n + 1) = slice m a n ++ [m.bytes (a + UInt64.ofNat n)] := by
  simp only [slice, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem slice_congr' {m m' : Memory} {a : Word} {n : Nat}
    (h : ∀ i < n, m'.bytes (a + UInt64.ofNat i) = m.bytes (a + UInt64.ofNat i)) : slice m' a n = slice m a n := by
  simp only [slice]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

/-- A slice `[p, p + n)` is kept by changes to bytes outside it. -/
theorem slice_keep {m m' : Memory} {p n : Nat} (hp : p + n < 2 ^ 64)
    (h : ∀ y : Word, p ≤ y.toNat → y.toNat < p + n → m'.bytes y = m.bytes y) :
    slice m' (UInt64.ofNat p) n = slice m (UInt64.ofNat p) n :=
  slice_congr' fun i hi => h _ (by rw [← UInt64.ofNat_add, toNat_small (by omega)]; omega)
    (by rw [← UInt64.ofNat_add, toNat_small (by omega)]; omega)

/-- A slice `[p - n, p)` followed by a slice `[p, p + k)` is the slice `[p - n, p + k)`. -/
theorem slice_join (m : Memory) {p n : Nat} (hn : n ≤ p) (hp : p < 2 ^ 64) :
    ∀ k, p + k < 2 ^ 64 →
      slice m (UInt64.ofNat (p - n)) (n + k) = slice m (UInt64.ofNat (p - n)) n ++ slice m (UInt64.ofNat p) k
  | 0, _ => by simp [slice]
  | k + 1, hk => by
    rw [← Nat.add_assoc, slice_snoc, slice_join m hn hp k (by omega), slice_snoc, List.append_assoc]
    have e : UInt64.ofNat (p - n) + UInt64.ofNat (n + k) = UInt64.ofNat p + UInt64.ofNat k := by
      rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, show p - n + (n + k) = p + k by omega]
    rw [e]

/-! ## Limb words -/

/-- The address of limb `j` of the cell at `w`. -/
def limbAddr (w : Word) (j : Nat) : Word := w + UInt64.ofNat (24 + 8 * j)

theorem limbAddr_toNat {w : Word} {j : Nat} (h : w.toNat + 24 + 8 * j < 2 ^ 64) :
    (limbAddr w j).toNat = w.toNat + 24 + 8 * j := by
  unfold limbAddr
  rw [toNat_add_small _ _ (by omega)]
  omega

/-- The first `n` limbs of the cell at `w` in `m` are `f`. -/
def WordsAt (m : Memory) (w : Word) (n : Nat) (f : Nat → Word) : Prop :=
  ∀ j < n, m.read64 (limbAddr w j) = f j

/-- Writing limb `i` sets it and keeps the others. -/
theorem WordsAt.write {m : Memory} {w : Word} {n : Nat} {f : Nat → Word} (h : WordsAt m w n f) {i : Nat} (hi : i < n)
    (v : Word) (hfit : w.toNat + 24 + 8 * n < 2 ^ 64) :
    WordsAt (m.write .w64 (limbAddr w i) v) w n (fun j => if j = i then v else f j) := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    exact write_read64_same m _ v
  · simp only [hji, ↓reduceIte]
    rw [write_read64_apart, h j hj]
    intro a ha b hb he
    have e := congrArg UInt64.toNat he
    rw [toNat_add_small _ _ (by rw [limbAddr_toNat (by omega)]; omega),
      toNat_add_small _ _ (by rw [limbAddr_toNat (by omega)]; have : b < 8 := hb; omega),
      limbAddr_toNat (by omega), limbAddr_toNat (by omega)] at e
    have : b < 8 := hb
    omega

/-- Limbs are kept by changes to bytes outside them. -/
theorem WordsAt.keep {m m' : Memory} {w : Word} {n : Nat} {f : Nat → Word} (h : WordsAt m w n f)
    (hfit : w.toNat + 24 + 8 * n < 2 ^ 64)
    (hb : ∀ y : Word, w.toNat + 24 ≤ y.toNat → y.toNat < w.toNat + 24 + 8 * n → m'.bytes y = m.bytes y) :
    WordsAt m' w n f := by
  intro j hj
  rw [← h j hj]
  apply read64_congr (apart := fun y => w.toNat + 24 ≤ y.toNat ∧ y.toNat < w.toNat + 24 + 8 * n)
    (fun y hy => hb y hy.1 hy.2)
  intro b hb'
  rw [toNat_add_small _ _ (by rw [limbAddr_toNat (by omega)]; omega), limbAddr_toNat (by omega)]
  omega

theorem WordsAt.mono {m : Memory} {w : Word} {n n' : Nat} {f g : Nat → Word} (h : WordsAt m w n f)
    (hn : n' ≤ n) (hfg : ∀ j < n', g j = f j) : WordsAt m w n' g := fun j hj => by
  rw [hfg j hj]
  exact h j (by omega)

/-- `readWordsList`'s limbs, over Lir's view, are the memory's words. -/
theorem wordsAt_of_read (D : Driver) (m : Memory) (w : Word) :
    ∀ n off ls, Rt.readWordsList (D.lirView m) w off n = some ls →
      ls.length = n ∧ ∀ j < n, m.read64 (limbAddr w (off + j)) = ls.getD j 0
  | 0, _, ls, h => by
    simp only [Rt.readWordsList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun j hj => absurd hj (by omega)⟩
  | n + 1, off, ls, h => by
    unfold Rt.readWordsList at h
    cases hr : (D.lirView m).read64? (w + UInt64.ofNat (24 + 8 * off)) with
    | error e => rw [hr] at h; cases h
    | ok x =>
      rw [hr] at h
      cases hrest : Rt.readWordsList (D.lirView m) w (off + 1) n with
      | none => rw [hrest] at h; cases h
      | some ls' =>
        rw [hrest] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hw⟩ := wordsAt_of_read D m w n (off + 1) ls' hrest
        refine ⟨by simp [hl], fun j hj => ?_⟩
        cases j with
        | zero =>
          have hx := read64?_value hr
          simp only [List.getD_cons_zero, Nat.add_zero]
          rw [hx]
          rfl
        | succ j =>
          simp only [List.getD_cons_succ]
          rw [← hw j (by omega)]
          congr 2
          omega

@[simp] theorem rd_mem (c : Core) (m : Memory) (r : GPR) : ({ c with memory := m } : Core).readReg r = c.readReg r := rfl

theorem sx1 : signExtend32 (UInt32.ofNat 1) = UInt64.ofNat 1 := by decide
theorem sx48 : signExtend32 (UInt32.ofNat 48) = UInt64.ofNat 48 := by decide

/-! ## The digit loops -/

theorem write8_slice_one (m : Memory) (p : Nat) {v : Nat} (hv : v < 2 ^ 64) :
    slice (m.write .w8 (UInt64.ofNat (p - 1)) (UInt64.ofNat v)) (UInt64.ofNat (p - 1)) 1 = [UInt8.ofNat v] := by
  rw [slice_snoc]
  simp only [slice, List.range_zero, List.map_nil, List.nil_append, add_zero', write8_byte, toNat_small hv]

/-- A byte written at `p - 1`: the byte there, the others kept, the permissions kept. -/
theorem write8_facts (m : Memory) {p v : Nat} (hp1 : 1 ≤ p) (hp : p < 2 ^ 64) (hv : v < 2 ^ 64) :
    (m.write .w8 (UInt64.ofNat (p - 1)) (UInt64.ofNat v)).bytes (UInt64.ofNat (p - 1)) = UInt8.ofNat v ∧
    (∀ y : Word, y.toNat ≠ p - 1 →
      (m.write .w8 (UInt64.ofNat (p - 1)) (UInt64.ofNat v)).bytes y = m.bytes y) ∧
    (m.write .w8 (UInt64.ofNat (p - 1)) (UInt64.ofNat v)).readable = m.readable ∧
    (m.write .w8 (UInt64.ofNat (p - 1)) (UInt64.ofNat v)).writable = m.writable := by
  refine ⟨by rw [write8_byte, toNat_small hv], fun y hy => ?_, (write_perms _ _ _ _).1,
    (write_perms _ _ _ _).2⟩
  exact write_bytes_out _ _ _ _ _ (by rw [toNat_small (by omega)]; show p - 1 + 1 < _; omega)
    (by rw [toNat_small (by omega)]; show _ ∨ p - 1 + 1 ≤ _; omega)

section Digits

variable {P : ShellAt} {base : Nat} {t : RenderTargets} {R E : Nat}
  (hP : RenderAt P base t R E) (h32 : base + RB.count ≤ 2 ^ 32)
include hP h32

omit h32 in
/-- One digit: `rax / 10` in `rax`, the digit `rax % 10` written below `rsi`. -/
theorem digit_step {blk : Nat} (hblk : blk < RB.count) {is : Array Shell.Instr} {term : Terminator}
    (hk : renderBlock base t R E blk = ⟨is, term⟩)
    (his : ∀ j, j < 5 → is[j]? = (#[mI .rdx 0, divM .rcx, addI .rdx 48, subI .rsi 1, st8 (at_ .rsi) .rdx] :
      Array Shell.Instr)[j]?)
    (c : Core) {x p : Nat} (hax : c.readReg .rax = UInt64.ofNat x) (hx : x < 2 ^ 64)
    (hcx : c.readReg .rcx = UInt64.ofNat 10) (hsi : c.readReg .rsi = UInt64.ofNat p)
    (hp1 : 1 ≤ p) (hp : p < 2 ^ 64) :
    ∃ c', Goes P c (P.addr (base + blk) 0) c' (P.addr (base + blk) 5) ∧
      c'.memory = c.memory.write .w8 (UInt64.ofNat (p - 1)) (UInt64.ofNat (x % 10 + 48)) ∧
      c'.readReg .rax = UInt64.ofNat (x / 10) ∧ c'.readReg .rsi = UInt64.ofNat (p - 1) ∧
      ∀ r, r ∉ [GPR.rax, .rdx, .rsi] → c'.readReg r = c.readReg r := by
  have hb := rb_lt hP hblk
  have k := (hP.2 blk hblk).trans hk
  have hi : ∀ j, j < 5 → (blockAt P.prog (base + blk)).instructions[j]? =
      (#[mI .rdx 0, divM .rcx, addI .rdx 48, subI .rsi 1, st8 (at_ .rsi) .rdx] : Array Shell.Instr)[j]? := by
    intro j hj
    rw [k]
    exact his j hj
  have t10 : (UInt64.ofNat 10).toNat = 10 := rfl
  have t0 : (UInt64.ofNat 0).toNat = 0 := rfl
  have hs1 : UInt64.ofNat p - UInt64.ofNat 1 = UInt64.ofNat (p - 1) := ofNat_sub (by omega) hp
  refine ⟨_, (goes_movI hb (j := 0) (r := .rdx) (v := 0) (hi 0 (by decide)) c).trans
    ((goes_div128 hb (j := 1) (r := .rcx) (hi 1 (by decide)) _ (by
        simp only [rd_set, reduceCtorEq, ↓reduceIte, hcx, t10, t0]
        decide)).trans
    ((goes_alu hb (j := 2) (op := .add) (r := .rdx) (src := .imm (UInt32.ofNat 48)) (hi 2 (by decide)) _).trans
    ((goes_alu hb (j := 3) (op := .sub) (r := .rsi) (src := .imm (UInt32.ofNat 1)) (hi 3 (by decide)) _).trans
    (goes_store8F hb (j := 4) (a := at_ .rsi) (r := .rdx) (hi 4 (by decide)) _)))), ?_, ?_, ?_, ?_⟩
  · show Memory.write _ _ _ _ = _
    rw [eval_at0]
    simp only [rd_set, mem_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hsi, hax, hcx, t10,
      t0, sx1, sx48, hs1, toNat_small hx, Nat.zero_mul, Nat.zero_add, ← UInt64.ofNat_add]
  · simp only [rd_set, rd_mem, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hax, hcx, t10, t0,
      toNat_small hx, Nat.zero_mul, Nat.zero_add]
  · simp only [rd_set, rd_mem, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hsi, sx1, hs1]
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    simp [rd_set, h1, h2, h3]

/-- `padDigit`: `j` digits of `x` (`digitsPad`), written right to left below `rsi`. -/
theorem pad_loop : ∀ (j : Nat) (c : Core) (x p : Nat), 1 ≤ j → j < 2 ^ 32 →
    c.readReg .r11 = UInt64.ofNat j → c.readReg .rax = UInt64.ofNat x → x < 2 ^ 64 →
    c.readReg .rcx = UInt64.ofNat 10 → c.readReg .rsi = UInt64.ofNat p → j ≤ p → p < 2 ^ 64 →
    ∃ c', Goes P c (P.addr (base + RB.padDigit) 0) c' (P.addr (base + RB.divOuter) 0) ∧
      c'.readReg .rsi = UInt64.ofNat (p - j) ∧
      slice c'.memory (UInt64.ofNat (p - j)) j = digitsPad j x ∧
      (∀ y : Word, y.toNat < p - j ∨ p ≤ y.toNat → c'.memory.bytes y = c.memory.bytes y) ∧
      c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable ∧
      ∀ r, r ∉ [GPR.rax, .rdx, .rsi, .r11] → c'.readReg r = c.readReg r
  | 0, _, _, _, h, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | j + 1, c, x, p, _, hj, h11, hax, hx, hcx, hsi, hp, hp64 => by
    have hb := rb_lt hP (i := RB.padDigit) (by decide)
    have k := (hP.2 RB.padDigit (by decide)).trans (render_padDigit base t R E)
    obtain ⟨c1, g1, hm1, ha1, hs1, hk1⟩ := digit_step hP (blk := RB.padDigit) (by decide)
      (render_padDigit base t R E)
      (fun i hi => by rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega) c hax hx hcx hsi
      (by omega) hp64
    have h11' : c1.readReg .r11 = UInt64.ofNat (j + 1) := by rw [hk1 .r11 (by simp), h11]
    have hsub : UInt64.ofNat (j + 1) - UInt64.ofNat 1 = UInt64.ofNat j := by
      rw [ofNat_sub (by omega) (by omega)]
      rfl
    have g2 := goes_alu hb (j := 5) (op := .sub) (r := .r11) (src := .imm (UInt32.ofNat 1)) (by rw [k]; try rfl) c1
    have g3 := goes_ifNz' hb (j := 6) (by rw [k]; try rfl) (by rw [k]; try rfl)
      (c1.setReg .r11 (AluOp.sub.eval (c1.readReg .r11) (AluSource.eval (.imm (UInt32.ofNat 1)) c1))) (j ≠ 0)
      (by simp only [rd_set, ↓reduceIte, AluOp.eval, AluSource.eval, h11', sx1, hsub, bne_zero,
        toNat_small (show j < 2 ^ 64 by omega)])
      (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
    have g13 := g1.trans (g2.trans g3)
    obtain ⟨hbyte, hframe1, hr1, hw1⟩ := write8_facts c.memory (v := x % 10 + 48) (by omega) hp64 (by omega)
    rw [← hm1] at hbyte hframe1 hr1 hw1
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at g13
      refine ⟨_, g13, ?_, ?_, ?_, hr1, hw1, ?_⟩
      · simp only [rd_set, reduceCtorEq, ↓reduceIte, hs1]
      · show slice c1.memory _ 1 = digitsPad 0 (x / 10) ++ [UInt8.ofNat (x % 10 + 48)]
        rw [hm1, write8_slice_one _ _ (by omega)]
        rfl
      · intro y hy
        exact hframe1 y (by omega)
      · intro r hr
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        obtain ⟨h1, h2, h3, h4⟩ := hr
        simp only [rd_set, h4, ↓reduceIte]
        exact hk1 r (by simp [h1, h2, h3])
    simp only [ne_eq, hj0, not_false_eq_true, ↓reduceIte] at g13
    obtain ⟨c', g', hs', hsl', hfr', hr', hw', hk'⟩ := pad_loop j
      (c1.setReg .r11 (AluOp.sub.eval (c1.readReg .r11) (AluSource.eval (.imm (UInt32.ofNat 1)) c1)))
      (x / 10) (p - 1) (by omega) (by omega)
      (by simp only [rd_set, ↓reduceIte, AluOp.eval, AluSource.eval, h11', sx1, hsub])
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte, ha1]) (by omega)
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte]; rw [hk1 .rcx (by simp), hcx])
      (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hs1]) (by omega) (by omega)
    refine ⟨c', g13.trans g', by rw [hs']; congr 1; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show p - (j + 1) = p - 1 - j by omega, slice_snoc, hsl',
        show UInt64.ofNat (p - 1 - j) + UInt64.ofNat j = UInt64.ofNat (p - 1) by
          rw [← UInt64.ofNat_add]; congr 1; omega,
        hfr' _ (.inr (by rw [toNat_small (by omega)]; omega)), mem_set, hbyte]
      rfl
    · intro y hy
      rw [hfr' y (by omega), mem_set, hframe1 y (by omega)]
    · rw [hr', mem_set, hr1]
    · rw [hw', mem_set, hw1]
    · intro r hr
      have hr0 := hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr0
      obtain ⟨h1, h2, h3, h4⟩ := hr0
      rw [hk' r hr]
      simp only [rd_set, h4, ↓reduceIte]
      exact hk1 r (by simp [h1, h2, h3])

/-- `lastDigit`: the numeral of `x` (`natDecimal`), written right to left below `rsi`. -/
theorem last_loop (x : Nat) : ∀ (c : Core) (p : Nat), x < 2 ^ 64 →
    c.readReg .rax = UInt64.ofNat x → c.readReg .rcx = UInt64.ofNat 10 → c.readReg .rsi = UInt64.ofNat p →
    (natDecimal x).length ≤ p → p < 2 ^ 64 →
    ∃ c', Goes P c (P.addr (base + RB.lastDigit) 0) c' (P.addr (base + RB.output) 0) ∧
      c'.readReg .rsi = UInt64.ofNat (p - (natDecimal x).length) ∧
      slice c'.memory (UInt64.ofNat (p - (natDecimal x).length)) (natDecimal x).length = natDecimal x ∧
      (∀ y : Word, y.toNat < p - (natDecimal x).length ∨ p ≤ y.toNat → c'.memory.bytes y = c.memory.bytes y) ∧
      c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable ∧
      ∀ r, r ∉ [GPR.rax, .rdx, .rsi] → c'.readReg r = c.readReg r := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
  intro c p hx hax hcx hsi hlen hp64
  have hl1 : 1 ≤ (natDecimal x).length := by
    by_cases hq : x / 10 = 0
    · rw [Plain.natDecimal_lt_ten (by omega)]
      simp
    · rw [Plain.natDecimal_eq_step x hq]
      simp
  have hb := rb_lt hP (i := RB.lastDigit) (by decide)
  have k := (hP.2 RB.lastDigit (by decide)).trans (render_lastDigit base t R E)
  obtain ⟨c1, g1, hm1, ha1, hs1, hk1⟩ := digit_step hP (blk := RB.lastDigit) (by decide)
    (render_lastDigit base t R E)
    (fun i hi => by rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega) c hax hx hcx hsi
    (by omega) hp64
  have g2 := goes_ifNz' hb (j := 5) (by rw [k]; try rfl) (by rw [k]; try rfl) c1 (x / 10 ≠ 0)
    (by rw [ha1, bne_zero, toNat_small (by omega)]) (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
  have g12 := g1.trans g2
  obtain ⟨hbyte, hframe1, hr1, hw1⟩ := write8_facts c.memory (v := x % 10 + 48) (by omega) hp64 (by omega)
  rw [← hm1] at hbyte hframe1 hr1 hw1
  by_cases hq : x / 10 = 0
  · have hx10 : x < 10 := by omega
    have hnd := Plain.natDecimal_lt_ten hx10
    simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte] at g12
    rw [hnd]
    refine ⟨c1, g12, by rw [hs1]; rfl, ?_, ?_, hr1, hw1, fun r hr => hk1 r hr⟩
    · show slice c1.memory (UInt64.ofNat (p - 1)) 1 = _
      rw [hm1, write8_slice_one _ _ (by omega), Nat.mod_eq_of_lt hx10]
    · intro y hy
      exact hframe1 y (by simp only [List.length_cons, List.length_nil] at hy; omega)
  have hnd := Plain.natDecimal_eq_step x hq
  simp only [ne_eq, hq, not_false_eq_true, ↓reduceIte] at g12
  have hlen' : (natDecimal x).length = (natDecimal (x / 10)).length + 1 := by rw [hnd]; simp
  obtain ⟨c', g', hs', hsl', hfr', hr', hw', hk'⟩ := ih (x / 10) (by omega) c1 (p - 1) (by omega) ha1
    (by rw [hk1 .rcx (by simp), hcx]) hs1 (by omega) (by omega)
  refine ⟨c', g12.trans g', by rw [hs', hlen']; congr 1; omega, ?_, ?_, by rw [hr', hr1],
    by rw [hw', hw1], fun r hr => (hk' r hr).trans (hk1 r hr)⟩
  · rw [hlen', show p - ((natDecimal (x / 10)).length + 1) = p - 1 - (natDecimal (x / 10)).length by omega,
      slice_snoc, hsl',
      show UInt64.ofNat (p - 1 - (natDecimal (x / 10)).length) + UInt64.ofNat (natDecimal (x / 10)).length =
        UInt64.ofNat (p - 1) by rw [← UInt64.ofNat_add]; congr 1; omega,
      hfr' _ (.inr (by rw [toNat_small (by omega)]; omega)), hbyte, hnd]
  · intro y hy
    rw [hfr' y (by omega), hframe1 y (by omega)]

end Digits

end IxCC.X86.Exe.Cells
