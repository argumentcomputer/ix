import IxCC.X86.Exe.Cells.Proof.Blocks
import IxCC.X86.Exe.Machine.Proof.Report

/-! # Reading a cell result: the render blocks' checks

`readNat_run`: from the first render block with an even word in `rdx`, the blocks `big0` to
`big9` reach `room` exactly when `Rt.readbackNatWord` reads the word over the part of the region
Lir uses, and the report of a word that is not a value otherwise. The proof is generic over any
checked shell holding the render blocks (`RenderAt`).

The run relation `Goes` (any flags in, some flags out) and its per-instruction lemmas are shared
with `Render.lean`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open SB CB

/-! ## Runs that ignore the incoming flags -/

/-- From machine `c` at `a`, whatever the flags, the shell runs to machine `c'` at `a'`, or
faults on the way. -/
def Goes (P : ShellAt) (c : Core) (a : Word) (c' : Core) (a' : Word) : Prop :=
  ∀ fl : ByteEval.Flags, (∃ n fl', ByteEval.run P.image fetchBase n ⟨c, a, fl⟩ = .ok ⟨c', a', fl'⟩) ∨
    ∃ m, FaultsWithin P.image ⟨c, a, fl⟩ m

namespace Goes

variable {P : ShellAt}

theorem refl (c : Core) (a : Word) : Goes P c a c a := fun fl => .inl ⟨0, fl, rfl⟩

theorem trans {c c₁ c₂ : Core} {a a₁ a₂ : Word} (h₁ : Goes P c a c₁ a₁) (h₂ : Goes P c₁ a₁ c₂ a₂) :
    Goes P c a c₂ a₂ := fun fl => by
  rcases h₁ fl with ⟨n₁, f₁, e₁⟩ | hf
  · rcases h₂ f₁ with ⟨n₂, f₂, e₂⟩ | ⟨m, k, hk, s', f, hr, hs⟩
    · exact .inl ⟨n₁ + n₂, f₂, run_comp e₁ e₂⟩
    · exact .inr ⟨n₁ + m, n₁ + k, by omega, s', f, run_comp e₁ hr, hs⟩
  · exact .inr hf

end Goes

theorem rd_set (c : Core) (r r' : GPR) (v : Word) :
    (c.setReg r v).readReg r' = if r' = r then v else c.readReg r' := by
  simp [Core.setReg, Core.readReg, Registers.set]

@[simp] theorem mem_set (c : Core) (r : GPR) (v : Word) : (c.setReg r v).memory = c.memory := rfl

@[simp] theorem writeReg64 (c : Core) (r : GPR) (v : Word) : c.writeReg .w64 r v = c.setReg r v := rfl

namespace ShellAt

variable {P : ShellAt}

theorem goes_movI {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mI r v)) (c : Core) :
    Goes P c (P.addr b j) (c.setReg r (UInt64.ofNat v)) (P.addr b (j + 1)) := fun fl =>
  .inl ⟨1, fl, run_one (step_movI hb hi c fl)⟩

theorem goes_movR {b j : Nat} (hb : b < P.prog.blocks.size) {d s : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mR d s)) (c : Core) :
    Goes P c (P.addr b j) (c.setReg d (c.readReg s)) (P.addr b (j + 1)) := fun fl =>
  .inl ⟨1, fl, run_one (step_movR hb hi c fl)⟩

theorem goes_lea {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.lea r a))) (c : Core) :
    Goes P c (P.addr b j) (c.setReg r (a.eval c)) (P.addr b (j + 1)) := fun fl =>
  .inl ⟨1, fl, run_one (step_lea hb hi c fl)⟩

theorem goes_alu {b j : Nat} (hb : b < P.prog.blocks.size) {op : AluOp} {r : GPR} {src : AluSource}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.alu op .w64 r src))) (c : Core) :
    Goes P c (P.addr b j) (c.setReg r (op.eval (c.readReg r) (src.eval c))) (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := step_alu hb hi c fl
  .inl ⟨1, fl', run_one e⟩

theorem goes_shr {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat} (hv : v < 64)
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.shrI r v)) (c : Core) :
    Goes P c (P.addr b j) (c.setReg r (c.readReg r >>> UInt64.ofNat v)) (P.addr b (j + 1)) := fun fl => by
  obtain ⟨fl', e⟩ := step_shr hb hi c fl
  refine .inl ⟨1, fl', ?_⟩
  rw [run_one e]
  have : (⟨(ShiftOp.shr.apply .w64 (c.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩ : Word) =
      c.readReg r >>> UInt64.ofNat v := by
    apply UInt64.toNat_inj.mp
    rw [shr_toNat _ _ hv, UInt64.toNat_shiftRight, toNat_small (by omega), Nat.mod_eq_of_lt hv,
      Nat.shiftRight_eq_div_pow]
  rw [this]

theorem goes_load64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld r a)) (c : Core)
    {v : Word} (hv : c.memory.read64? (a.eval c) = .ok v) :
    Goes P c (P.addr b j) (c.setReg r v) (P.addr b (j + 1)) := fun fl =>
  .inl ⟨1, fl, run_one (step_load64_ok hb hi c fl hv)⟩

/-- A load: the word read, or a fault. -/
theorem goes_load64F {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld r a)) (c : Core)
    {v : Word} (hv : c.memory.read64 (a.eval c) = v) :
    Goes P c (P.addr b j) (c.setReg r v) (P.addr b (j + 1)) := fun fl => by
  rcases step_load64 hb hi c fl with ⟨v', hv', h⟩ | ⟨f, h⟩
  · rw [read64?_value hv', hv] at h
    exact .inl ⟨1, fl, run_one h⟩
  · exact .inr ⟨1, 0, by decide, _, f, rfl, h⟩

/-- A word store: the memory written, or a fault. -/
theorem goes_store64F {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st a r)) (c : Core) :
    Goes P c (P.addr b j) { c with memory := c.memory.write .w64 (a.eval c) (c.readReg r) }
      (P.addr b (j + 1)) := fun fl => by
  rcases step_store64 hb hi c fl with ⟨m, hm, h⟩ | ⟨f, h⟩
  · rw [write?_ok hm] at h
    exact .inl ⟨1, fl, run_one h⟩
  · exact .inr ⟨1, 0, by decide, _, f, rfl, h⟩

/-- A byte store: the memory written, or a fault. -/
theorem goes_store8F {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st8 a r)) (c : Core) :
    Goes P c (P.addr b j) { c with memory := c.memory.write .w8 (a.eval c) (c.readReg r) }
      (P.addr b (j + 1)) := fun fl => by
  rcases step_store8 hb hi c fl with ⟨m, hm, h⟩ | ⟨f, h⟩
  · rw [write?_ok hm] at h
    exact .inl ⟨1, fl, run_one h⟩
  · exact .inr ⟨1, 0, by decide, _, f, rfl, h⟩

theorem goes_store64 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st a r)) (c : Core)
    {m : Memory} (hm : c.memory.write64? (a.eval c) (c.readReg r) = .ok m) :
    Goes P c (P.addr b j) { c with memory := m } (P.addr b (j + 1)) := fun fl =>
  .inl ⟨1, fl, run_one (step_store64_ok hb hi c fl hm)⟩

theorem goes_store8 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st8 a r)) (c : Core)
    {m : Memory} (hm : c.memory.write? .w8 (a.eval c) (c.readReg r) = .ok m) :
    Goes P c (P.addr b j) { c with memory := m } (P.addr b (j + 1)) := fun fl =>
  .inl ⟨1, fl, run_one (step_store8_ok hb hi c fl hm)⟩

theorem goes_div128 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    (c : Core) (hhi : (c.readReg .rdx).toNat < (c.readReg r).toNat) :
    Goes P c (P.addr b j)
      ((c.setReg .rax (UInt64.ofNat (((c.readReg .rdx).toNat * 2 ^ 64 + (c.readReg .rax).toNat) /
          (c.readReg r).toNat))).setReg .rdx
        (UInt64.ofNat (((c.readReg .rdx).toNat * 2 ^ 64 + (c.readReg .rax).toNat) % (c.readReg r).toNat)))
      (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := step_div128 hb hi c fl hhi
  .inl ⟨1, fl', run_one e⟩

theorem goes_jmp {b : Nat} (hb : b < P.prog.blocks.size) {t : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.jmp t) (ht : t < 2 ^ 32) {j : Nat}
    (hsz : (blockAt P.prog b).instructions.size = j) (c : Core) :
    Goes P c (P.addr b j) c (P.addr t 0) := fun fl =>
  .inl ⟨1, fl, run_one (step_jmp (s := ⟨c, P.addr b j, fl⟩) hb hterm ht (by rw [hsz]))⟩

theorem goes_cmpI {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r : GPR} {v : Nat} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpI r v cd t f) (c : Core) {taken : Bool}
    (htk : cd.holds .w64 (c.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    Goes P c (P.addr b j) c (P.addr (if taken then t else f) 0) := fun fl =>
  let ⟨fl', e⟩ := run_cmpI hb hsz hterm c fl htk ht hf
  .inl ⟨_, fl', e⟩

theorem goes_cmpR {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r s : GPR} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s cd t f) (c : Core) {taken : Bool}
    (htk : cd.holds .w64 (c.readReg r) (c.readReg s) = taken)
    (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    Goes P c (P.addr b j) c (P.addr (if taken then t else f) 0) := fun fl =>
  let ⟨fl', e⟩ := run_cmpR hb hsz hterm c fl htk ht hf
  .inl ⟨_, fl', e⟩

theorem goes_ifNz {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.ifNz r t f) (c : Core) {taken : Bool}
    (htk : (c.readReg r != 0) = taken) (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    Goes P c (P.addr b j) c (P.addr (if taken then t else f) 0) := fun fl =>
  let ⟨fl', e⟩ := run_ifNz hb hsz hterm c fl htk ht hf
  .inl ⟨_, fl', e⟩

end ShellAt

/-! ## Conditions -/

theorem truncate64 (x : Word) : Width.w64.truncate x = x := by
  apply UInt64.toNat_inj.mp
  show (x &&& 0xffffffffffffffff).toNat = x.toNat
  rw [UInt64.toNat_and, show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

theorem holds_signedGe0 (x : Word) :
    Condition.holds .signedGe .w64 x (signExtend32 (UInt32.ofNat 0)) = decide (x.toNat < 2 ^ 63) := by
  have h0 : signExtend32 (UInt32.ofNat 0) = 0 := by decide
  simp only [Condition.holds, Width.signedValue, truncate64, h0]
  have hb : Width.w64.bits = 64 := rfl
  rw [hb]
  have hx := x.toNat_lt
  have h64 : (Int.ofNat (2 ^ 64)) = 18446744073709551616 := rfl
  by_cases h : x.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte, decide_true]
    simp
  · simp only [h, ↓reduceIte, decide_false, h64]
    simp only [show (0 : Word).toNat = 0 from rfl, decide_eq_false_iff_not]
    have : x.toNat < 2 ^ 64 := hx
    simp only [Int.ofNat_eq_natCast]
    omega

theorem sx_small {v : Nat} (h : v < 2 ^ 31) : signExtend32 (UInt32.ofNat v) = UInt64.ofNat v := by
  unfold signExtend32
  have h32 : (UInt32.ofNat v).toNat = v := UInt32.toNat_ofNat_of_lt' (by show v < 4294967296; omega)
  have hlt : UInt32.ofNat v < 0x80000000 := by
    rw [UInt32.lt_iff_toNat_lt, h32]; exact h
  simp only [hlt, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, h32, toNat_small (by omega)]

/-! ## Reads over the part of the region Lir uses -/

theorem rangeAllowed_iff (p : Word → Bool) (a : Word) :
    ∀ n, Memory.rangeAllowed p a n = true ↔ ∀ o < n, p (a + UInt64.ofNat o) = true
  | 0 => by simp [Memory.rangeAllowed]
  | n + 1 => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true, rangeAllowed_iff p a n]
    constructor
    · rintro ⟨h, h'⟩ o ho
      rcases Nat.lt_succ_iff_lt_or_eq.mp ho with ho | rfl
      · exact h o ho
      · exact h'
    · intro h
      exact ⟨fun o ho => h o (by omega), h n (by omega)⟩

theorem inLir_iff (D : Driver) (a : Word) :
    D.inLir a = true ↔ D.region.toNat + 16 ≤ a.toNat ∧ a.toNat < D.region.toNat + D.size.toNat := by
  simp [Driver.inLir]

section Lir
variable {D : Driver} (m : Memory)

/-- A word inside the part of the region Lir uses reads the same in Lir's view and, if that part
is readable, in the memory. -/
theorem lir_read_ok {a : Word} (hlo : D.region.toNat + 16 ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ D.region.toNat + D.size.toNat) (hE : D.region.toNat + D.size.toNat < 2 ^ 63) :
    (D.lirView m).read64? a = .ok (m.read64 a) := by
  have hr : Memory.rangeAllowed (D.lirView m).readable a Width.w64.bytes = true := by
    apply (rangeAllowed_iff _ _ _).mpr
    intro o ho
    have ho8 : o < 8 := ho
    show D.inLir _ = true
    rw [inLir_iff, toNat_add_small _ _ (by omega)]
    omega
  unfold Memory.read64? Memory.read?
  simp only [hr, ↓reduceIte]
  rfl

theorem mem_read_ok {a : Word} (hlo : D.region.toNat + 16 ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ D.region.toNat + D.size.toNat) (hE : D.region.toNat + D.size.toNat < 2 ^ 63)
    (hrd : ∀ x : Word, D.inLir x = true → m.readable x = true) :
    m.read64? a = .ok (m.read64 a) := by
  have hr : Memory.rangeAllowed m.readable a Width.w64.bytes = true := by
    apply (rangeAllowed_iff _ _ _).mpr
    intro o ho
    have ho8 : o < 8 := ho
    apply hrd
    rw [inLir_iff, toNat_add_small _ _ (by omega)]
    omega
  unfold Memory.read64? Memory.read?
  simp only [hr, ↓reduceIte]
  rfl

/-- A word not wholly inside the part of the region Lir uses does not read in Lir's view. -/
theorem lir_read_err {a : Word}
    (h : a.toNat < D.region.toNat + 16 ∨ D.region.toNat + D.size.toNat < a.toNat + 8)
    (hE : D.region.toNat + D.size.toNat < 2 ^ 63) :
    (D.lirView m).read64? a = .error { access := .read, address := a, bytes := 8 } := by
  have hx := a.toNat_lt
  have hn : Memory.rangeAllowed (D.lirView m).readable a Width.w64.bytes = false := by
    rw [← Bool.not_eq_true]
    intro hr
    have hr := (rangeAllowed_iff _ _ _).mp hr
    rcases h with h | h
    · have := hr 0 (by decide)
      change D.inLir _ = true at this
      rw [inLir_iff, toNat_add_small _ 0 (by omega)] at this
      omega
    · by_cases ha : D.region.toNat + D.size.toNat ≤ a.toNat
      · have := hr 0 (by decide)
        change D.inLir _ = true at this
        rw [inLir_iff, toNat_add_small _ 0 (by omega)] at this
        omega
      · have := hr (D.region.toNat + D.size.toNat - a.toNat) (by show _ < 8; omega)
        change D.inLir _ = true at this
        rw [inLir_iff, toNat_add_small _ _ (by omega)] at this
        omega
  unfold Memory.read64? Memory.read?
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The limbs of a cell inside the part of the region Lir uses. -/
theorem lir_readWords_ok {w : Word} (hlo : D.region.toNat + 16 ≤ w.toNat)
    (hE : D.region.toNat + D.size.toNat < 2 ^ 63) :
    ∀ n off, w.toNat + 24 + 8 * (off + n) ≤ D.region.toNat + D.size.toNat →
      Rt.readWordsList (D.lirView m) w off n =
        some ((List.range n).map fun i => m.read64 (w + UInt64.ofNat (24 + 8 * (off + i))))
  | 0, _, _ => rfl
  | n + 1, off, h => by
    unfold Rt.readWordsList
    rw [lir_read_ok m (by rw [toNat_add_small _ _ (by omega)]; omega)
      (by rw [toNat_add_small _ _ (by omega)]; omega) hE,
      lir_readWords_ok hlo hE n (off + 1) (by omega), List.range_succ_eq_map]
    have hf : (fun i => m.read64 (w + UInt64.ofNat (24 + 8 * (off + 1 + i)))) =
        fun i => m.read64 (w + UInt64.ofNat (24 + 8 * (off + (i + 1)))) := by
      funext i
      rw [Nat.add_right_comm off 1 i, Nat.add_assoc]
    rw [hf]
    simp only [Option.map_some, List.map_cons, List.map_map, Function.comp_def, Nat.succ_eq_add_one,
      Nat.add_zero]

/-- Limbs past the end of the part of the region Lir uses do not read. -/
theorem lir_readWords_err {w : Word} (hlo : D.region.toNat + 16 ≤ w.toNat)
    (hE : D.region.toNat + D.size.toNat < 2 ^ 63) :
    ∀ n off, w.toNat + 24 + 8 * off ≤ D.region.toNat + D.size.toNat →
      D.region.toNat + D.size.toNat < w.toNat + 24 + 8 * (off + n) →
      Rt.readWordsList (D.lirView m) w off n = none
  | 0, _, h1, h2 => by omega
  | n + 1, off, h1, h2 => by
    unfold Rt.readWordsList
    by_cases hin : w.toNat + 24 + 8 * off + 8 ≤ D.region.toNat + D.size.toNat
    · rw [lir_read_ok m (by rw [toNat_add_small _ _ (by omega)]; omega)
        (by rw [toNat_add_small _ _ (by omega)]; omega) hE,
        lir_readWords_err hlo hE n (off + 1) (by omega) (by omega)]
      rfl
    · rw [lir_read_err m (.inr (by rw [toNat_add_small _ _ (by omega)]; omega)) hE]

end Lir

/-! ## Canonical limbs -/

theorem canonical_long {ls : List Word} (h : 2 ≤ ls.length) :
    Rt.isCanonicalLimbsList ls = (ls[ls.length - 1]'(by omega) != 0) := by
  match ls, h with
  | a :: b :: rest, _ =>
    simp only [Rt.isCanonicalLimbsList]
    rw [List.getLast?_eq_getElem?]
    simp

theorem even_bit {w : Word} (h : w.toNat % 2 = 0) : (w &&& 1 == 1) = false := by
  have : (w &&& 1).toNat = 0 := by
    rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using h
  simp only [beq_eq_false_iff_ne]
  intro he
  rw [he] at this
  exact absurd this (by decide)


/-! ## Branches on a decided proposition -/

namespace ShellAt

variable {P : ShellAt}

theorem goes_cmpI' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r : GPR} {v : Nat} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpI r v cd t f) (c : Core) (p : Prop) [Decidable p]
    (htk : cd.holds .w64 (c.readReg r) (signExtend32 (UInt32.ofNat v)) = decide p)
    (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    Goes P c (P.addr b j) c (P.addr (if p then t else f) 0) := by
  have h := goes_cmpI hb hsz hterm c htk ht hf
  simpa only [decide_eq_true_eq] using h

theorem goes_cmpR' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r s : GPR} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s cd t f) (c : Core) (p : Prop) [Decidable p]
    (htk : cd.holds .w64 (c.readReg r) (c.readReg s) = decide p)
    (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    Goes P c (P.addr b j) c (P.addr (if p then t else f) 0) := by
  have h := goes_cmpR hb hsz hterm c htk ht hf
  simpa only [decide_eq_true_eq] using h

theorem goes_ifNz' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j) {r : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.ifNz r t f) (c : Core) (p : Prop) [Decidable p]
    (htk : (c.readReg r != 0) = decide p) (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    Goes P c (P.addr b j) c (P.addr (if p then t else f) 0) := by
  have h := goes_ifNz hb hsz hterm c htk ht hf
  simpa only [decide_eq_true_eq] using h

end ShellAt

open ShellAt

theorem eval_atd (c : Core) (r : GPR) {d : Nat} (hd : d < 2 ^ 31) :
    (SB.at_ r d).eval c = c.readReg r + UInt64.ofNat d :=
  eval_at c r (sx_small hd)

theorem eval_at0 (c : Core) (r : GPR) : (SB.at_ r).eval c = c.readReg r := by
  rw [eval_atd c r (d := 0) (by decide)]
  exact UInt64.add_zero _

theorem beq_ofNat (x : Word) {k : Nat} (hk : k < 2 ^ 64) : (x == UInt64.ofNat k) = decide (x.toNat = k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e
    rw [e, toNat_small hk]
  · intro e
    apply UInt64.toNat_inj.mp
    rw [e, toNat_small hk]

theorem bne_zero (x : Word) : (x != 0) = decide (x.toNat ≠ 0) := by
  have h : (x == 0) = decide (x.toNat = 0) := beq_ofNat x (k := 0) (by decide)
  rw [bne, h]
  simp

theorem bne_ofNat (x : Word) {k : Nat} (hk : k < 2 ^ 64) : (x != UInt64.ofNat k) = decide (x.toNat ≠ k) := by
  rw [bne, beq_ofNat x hk]
  simp

/-- The machine moved only in `rax`, `rcx`, `r8`, `r9`, its memory kept. -/
def Kept (c c' : Core) : Prop :=
  c'.memory = c.memory ∧ ∀ r, r ∉ [GPR.rax, .rcx, .r8, .r9] → c'.readReg r = c.readReg r

theorem Kept.refl (c : Core) : Kept c c := ⟨rfl, fun _ _ => rfl⟩

theorem Kept.trans {c c₁ c₂ : Core} (h₁ : Kept c c₁) (h₂ : Kept c₁ c₂) : Kept c c₂ :=
  ⟨h₂.1.trans h₁.1, fun r hr => (h₂.2 r hr).trans (h₁.2 r hr)⟩

/-- `Kept` for a chain of register writes to `rax`, `rcx`, `r8`, `r9`. -/
local macro "kept_tac" : tactic => `(tactic| (
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4⟩ := hr
  simp [rd_set, h1, h2, h3, h4]))

/-! ## The checks, block by block -/

section Checks

variable {P : ShellAt} {base : Nat} {t : RenderTargets} {R E : Nat}
  (hP : RenderAt P base t R E) (h32 : base + RB.count ≤ 2 ^ 32) (htn : t.notValue < 2 ^ 32)
  (hE : E < 2 ^ 63)

theorem rb_lt (hP : RenderAt P base t R E) {i : Nat} (hi : i < RB.count) : base + i < P.prog.blocks.size := by
  have := hP.1
  omega

theorem rb_tgt (h32 : base + RB.count ≤ 2 ^ 32) {i : Nat} (hi : i < RB.count) : base + i < 2 ^ 32 := by
  omega

include hP h32 htn

include hE in
theorem rn_big0 (hRE : R ≤ E) (c : Core) :
    ∃ c', Goes P c (P.addr base 0) c'
        (P.addr (if (c.readReg .rdx).toNat < R + 16 then t.notValue else base + RB.big1) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .rdx := by
  have hb := rb_lt hP (i := RB.big0) (by decide)
  have k := (hP.2 RB.big0 (by decide)).trans (render_big0 base t R E)
  refine ⟨_, (goes_movR hb (j := 0) (d := .r8) (s := .rdx) (by rw [k]; try rfl) c).trans
    ((goes_movI hb (j := 1) (r := .rax) (v := R + 16) (by rw [k]; try rfl) _).trans
    (goes_cmpR' hb (j := 2) (by rw [k]; try rfl) (by rw [k]; try rfl) _ ((c.readReg .rdx).toNat < R + 16) ?_ htn
      (rb_tgt h32 (by decide)))), ?_, ?_⟩
  · rw [holds_unsignedLt]
    simp only [rd_set]
    simp [Nat.mod_eq_of_lt (show R + 16 < 18446744073709551616 by omega)]
  · kept_tac
  · simp [rd_set]

include hE in
theorem rn_big1 (c : Core) :
    ∃ c', Goes P c (P.addr (base + RB.big1) 0) c'
        (P.addr (if E - 24 < (c.readReg .r8).toNat then t.notValue else base + RB.big2) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 := by
  have hb := rb_lt hP (i := RB.big1) (by decide)
  have k := (hP.2 RB.big1 (by decide)).trans (render_big1 base t R E)
  refine ⟨_, (goes_movI hb (j := 0) (r := .rax) (v := E - 24) (by rw [k]; try rfl) c).trans
    (goes_cmpR' hb (j := 1) (by rw [k]; try rfl) (by rw [k]; try rfl) _ (E - 24 < (c.readReg .r8).toNat) ?_ htn
      (rb_tgt h32 (by decide))), ?_, ?_⟩
  · rw [holds_unsignedGt]
    simp only [rd_set]
    simp [Nat.mod_eq_of_lt (show E - 24 < 18446744073709551616 by omega)]
  · kept_tac
  · simp [rd_set]

theorem rn_big2 (c : Core) {h : Word} (hh : c.memory.read64 (c.readReg .r8) = h) :
    ∃ c', Goes P c (P.addr (base + RB.big2) 0) c'
        (P.addr (if (h &&& UInt64.ofNat 255).toNat ≠ 0 then t.notValue else base + RB.big3) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 ∧ c'.readReg .rax = h := by
  have hb := rb_lt hP (i := RB.big2) (by decide)
  have k := (hP.2 RB.big2 (by decide)).trans (render_big2 base t R E)
  refine ⟨_, (goes_load64F hb (j := 0) (r := .rax) (a := SB.at_ .r8) (v := h) (by rw [k]; try rfl) c
      (by rw [eval_at0]; exact hh)).trans
    ((goes_movR hb (j := 1) (d := .rcx) (s := .rax) (by rw [k]; try rfl) _).trans
    ((goes_alu hb (j := 2) (op := .and) (r := .rcx) (src := .imm (UInt32.ofNat 0xFF)) (by rw [k]; try rfl) _).trans
    (goes_cmpI' hb (j := 3) (by rw [k]; try rfl) (by rw [k]; try rfl) _ ((h &&& UInt64.ofNat 255).toNat ≠ 0) ?_ htn
      (rb_tgt h32 (by decide))))), ?_, ?_, ?_⟩
  · rw [holds_ne, sx_small (v := 0) (by decide)]
    simp only [rd_set, AluOp.eval, AluSource.eval, sx_small (v := 0xFF) (by decide)]
    simp only [↓reduceIte, bne_ofNat _ (k := 0) (by decide)]
  · kept_tac
  · simp [rd_set]
  · simp [rd_set]

theorem rn_big3 (c : Core) :
    ∃ c', Goes P c (P.addr (base + RB.big3) 0) c'
        (P.addr (if ((c.readReg .rax >>> UInt64.ofNat 16) &&& UInt64.ofNat 0xFFFF).toNat ≠ 0x7F03 then t.notValue
          else base + RB.big4) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 := by
  have hb := rb_lt hP (i := RB.big3) (by decide)
  have k := (hP.2 RB.big3 (by decide)).trans (render_big3 base t R E)
  refine ⟨_, (goes_movR hb (j := 0) (d := .rcx) (s := .rax) (by rw [k]; try rfl) c).trans
    ((goes_shr hb (j := 1) (r := .rcx) (v := 16) (by decide) (by rw [k]; try rfl) _).trans
    ((goes_alu hb (j := 2) (op := .and) (r := .rcx) (src := .imm (UInt32.ofNat 0xFFFF)) (by rw [k]; try rfl) _).trans
    (goes_cmpI' hb (j := 3) (by rw [k]; try rfl) (by rw [k]; try rfl) _
      (((c.readReg .rax >>> UInt64.ofNat 16) &&& UInt64.ofNat 0xFFFF).toNat ≠ 0x7F03) ?_ htn
      (rb_tgt h32 (by decide))))), ?_, ?_⟩
  · rw [holds_ne, sx_small (v := X86.ELFRodata.tagLimbArray) (by decide)]
    simp only [rd_set, AluOp.eval, AluSource.eval, sx_small (v := 0xFFFF) (by decide)]
    simp only [↓reduceIte, bne_ofNat _ (k := X86.ELFRodata.tagLimbArray) (by decide)]
    rfl
  · kept_tac
  · simp [rd_set]

theorem rn_big4 (c : Core) {sz cap : Word}
    (hs : c.memory.read64 (c.readReg .r8 + UInt64.ofNat 8) = sz)
    (hc : c.memory.read64 (c.readReg .r8 + UInt64.ofNat 16) = cap) :
    ∃ c', Goes P c (P.addr (base + RB.big4) 0) c'
        (P.addr (if cap.toNat < sz.toNat then t.notValue else base + RB.big5) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 ∧ c'.readReg .r9 = sz := by
  have hb := rb_lt hP (i := RB.big4) (by decide)
  have k := (hP.2 RB.big4 (by decide)).trans (render_big4 base t R E)
  refine ⟨_, (goes_load64F hb (j := 0) (r := .r9) (a := SB.at_ .r8 8) (v := sz) (by rw [k]; try rfl) c
      (by rw [eval_atd _ _ (by decide)]; exact hs)).trans
    ((goes_load64F hb (j := 1) (r := .rax) (a := SB.at_ .r8 16) (v := cap) (by rw [k]; try rfl) _
      (by rw [eval_atd _ _ (by decide)]; simpa [rd_set] using hc)).trans
    (goes_cmpR' hb (j := 2) (by rw [k]; try rfl) (by rw [k]; try rfl) _ (cap.toNat < sz.toNat) ?_ htn
      (rb_tgt h32 (by decide)))), ?_, ?_, ?_⟩
  · rw [holds_unsignedGt]
    simp [rd_set]
  · kept_tac
  · simp [rd_set]
  · simp [rd_set]

include hE in
theorem rn_big5 (c : Core) (hw : (c.readReg .r8).toNat ≤ E - 24) :
    ∃ c', Goes P c (P.addr (base + RB.big5) 0) c'
        (P.addr (if (E - 24 - (c.readReg .r8).toNat) / 8 < (c.readReg .r9).toNat then t.notValue
          else base + RB.big6) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 ∧ c'.readReg .r9 = c.readReg .r9 := by
  have hb := rb_lt hP (i := RB.big5) (by decide)
  have k := (hP.2 RB.big5 (by decide)).trans (render_big5 base t R E)
  refine ⟨_, (goes_movI hb (j := 0) (r := .rax) (v := E - 24) (by rw [k]; try rfl) c).trans
    ((goes_alu hb (j := 1) (op := .sub) (r := .rax) (src := .reg .r8) (by rw [k]; try rfl) _).trans
    ((goes_shr hb (j := 2) (r := .rax) (v := 3) (by decide) (by rw [k]; try rfl) _).trans
    (goes_cmpR' hb (j := 3) (by rw [k]; try rfl) (by rw [k]; try rfl) _
      ((E - 24 - (c.readReg .r8).toNat) / 8 < (c.readReg .r9).toNat) ?_ htn
      (rb_tgt h32 (by decide))))), ?_, ?_, ?_⟩
  · rw [holds_unsignedGt]
    simp only [rd_set, AluOp.eval, AluSource.eval, reduceCtorEq, ↓reduceIte]
    have hE24 : (UInt64.ofNat (E - 24)).toNat = E - 24 := toNat_small (by omega)
    have hsub : (UInt64.ofNat (E - 24) - c.readReg .r8).toNat = E - 24 - (c.readReg .r8).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hE24]; exact hw), hE24]
    rw [UInt64.toNat_shiftRight, hsub, toNat_small (show 3 < 2 ^ 64 by decide), Nat.shiftRight_eq_div_pow]
  · kept_tac
  · simp [rd_set]
  · simp [rd_set]

theorem rn_big6 (c : Core) :
    Goes P c (P.addr (base + RB.big6) 0) c
      (P.addr (if (c.readReg .r9).toNat = 0 then t.notValue else base + RB.big7) 0) := by
  have hb := rb_lt hP (i := RB.big6) (by decide)
  have k := (hP.2 RB.big6 (by decide)).trans (render_big6 base t R E)
  refine goes_cmpI' hb (j := 0) (by rw [k]; try rfl) (by rw [k]; try rfl) _ ((c.readReg .r9).toNat = 0) ?_ htn
    (rb_tgt h32 (by decide))
  rw [holds_eq, sx_small (v := 0) (by decide), beq_ofNat _ (by decide)]

omit htn in
theorem rn_big7 (c : Core) :
    Goes P c (P.addr (base + RB.big7) 0) c
      (P.addr (if (c.readReg .r9).toNat = 1 then base + RB.big8 else base + RB.big9) 0) := by
  have hb := rb_lt hP (i := RB.big7) (by decide)
  have k := (hP.2 RB.big7 (by decide)).trans (render_big7 base t R E)
  refine goes_cmpI' hb (j := 0) (by rw [k]; try rfl) (by rw [k]; try rfl) _ ((c.readReg .r9).toNat = 1) ?_
    (rb_tgt h32 (by decide)) (rb_tgt h32 (by decide))
  rw [holds_eq, sx_small (v := 1) (by decide), beq_ofNat _ (by decide)]

theorem rn_big8 (c : Core) {l : Word} (hl : c.memory.read64 (c.readReg .r8 + UInt64.ofNat 24) = l) :
    ∃ c', Goes P c (P.addr (base + RB.big8) 0) c'
        (P.addr (if l.toNat < 2 ^ 63 then t.notValue else base + RB.room) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 ∧ c'.readReg .r9 = c.readReg .r9 := by
  have hb := rb_lt hP (i := RB.big8) (by decide)
  have k := (hP.2 RB.big8 (by decide)).trans (render_big8 base t R E)
  refine ⟨_, (goes_load64F hb (j := 0) (r := .rax) (a := SB.at_ .r8 24) (v := l) (by rw [k]; try rfl) c
      (by rw [eval_atd _ _ (by decide)]; exact hl)).trans
    (goes_cmpI' hb (j := 1) (by rw [k]; try rfl) (by rw [k]; try rfl) _ (l.toNat < 2 ^ 63) ?_ htn
      (rb_tgt h32 (by decide))), ?_, ?_, ?_⟩
  · rw [holds_signedGe0]
    simp [rd_set]
  · kept_tac
  · simp [rd_set]
  · simp [rd_set]

theorem rn_big9 (c : Core) {l : Word}
    (hfit : (c.readReg .r8).toNat + 16 + 8 * (c.readReg .r9).toNat < 2 ^ 64)
    (hl : c.memory.read64 (UInt64.ofNat ((c.readReg .r8).toNat + 16 + 8 * (c.readReg .r9).toNat)) = l) :
    ∃ c', Goes P c (P.addr (base + RB.big9) 0) c'
        (P.addr (if l.toNat ≠ 0 then base + RB.room else t.notValue) 0) ∧
      Kept c c' ∧ c'.readReg .r8 = c.readReg .r8 ∧ c'.readReg .r9 = c.readReg .r9 := by
  have hb := rb_lt hP (i := RB.big9) (by decide)
  have k := (hP.2 RB.big9 (by decide)).trans (render_big9 base t R E)
  have ha : (CB.atIdx .r8 16 .r9 .eight).eval c =
      UInt64.ofNat ((c.readReg .r8).toNat + 16 + 8 * (c.readReg .r9).toNat) := by
    show c.readReg .r8 + c.readReg .r9 * 8 + signExtend32 (UInt32.ofNat 16) = _
    rw [sx_small (by decide)]
    apply UInt64.toNat_inj.mp
    rw [toNat_small hfit, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
      toNat_small (show 16 < 2 ^ 64 by decide), show (8 : Word).toNat = 8 from rfl]
    have h1 : (c.readReg .r9).toNat * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨_, (goes_load64F hb (j := 0) (r := .rax) (a := CB.atIdx .r8 16 .r9 .eight) (v := l) (by rw [k]; try rfl) c
      (by rw [ha]; exact hl)).trans
    (goes_ifNz' hb (j := 1) (by rw [k]; try rfl) (by rw [k]; try rfl) _ (l.toNat ≠ 0) ?_
      (rb_tgt h32 (by decide)) htn), ?_, ?_, ?_⟩
  · simp only [rd_set, ↓reduceIte]
    rw [bne_zero]
  · kept_tac
  · simp [rd_set]
  · simp [rd_set]

end Checks

/-! ## The checks against the readback -/

theorem readback_cell (m : Memory) {D : Driver} {w : Word} (heven : w.toNat % 2 = 0)
    (hlo : D.region.toNat + 16 ≤ w.toNat) (hhi : w.toNat + 24 ≤ D.region.toNat + D.size.toNat)
    (hE : D.region.toNat + D.size.toNat < 2 ^ 63) :
    Rt.readbackNatWord (D.lirView m) w =
      if ((m.read64 w &&& 0xFF).toNat == 0 && ((m.read64 w >>> 16) &&& 0xFFFF).toNat == Rt.natCellTag &&
          decide ((m.read64 (w + 8)).toNat ≤ (m.read64 (w + 16)).toNat)) = true then
        match Rt.readWordsList (D.lirView m) w 0 (m.read64 (w + 8)).toNat with
        | some limbs => if Rt.isCanonicalLimbsList limbs then some (Rt.limbsToNatList limbs) else none
        | none => none
      else none := by
  have h8 : (w + 8).toNat = w.toNat + 8 := toNat_add_small w 8 (by omega)
  have h16 : (w + 16).toNat = w.toNat + 16 := toNat_add_small w 16 (by omega)
  unfold Rt.readbackNatWord
  rw [even_bit heven, lir_read_ok m (a := w) hlo (by omega) hE,
    lir_read_ok m (a := w + 8) (by rw [h8]; omega) (by rw [h8]; omega) hE,
    lir_read_ok m (a := w + 16) (by rw [h16]; omega) (by rw [h16]; omega) hE]
  rfl

/-- **The render blocks' checks.** From the first render block with an even word in `rdx`, the
shell reaches `room` exactly when `Rt.readbackNatWord` reads the word as a cell over the part of
the region Lir uses, with `r8` the cell, `r9` its size, the limbs those `readWordsList` reads,
canonical, of the read value, and the cell inside that part; otherwise it reaches the report of a
word that is not a value. Only `rax`, `rcx`, `r8`, `r9` change, and no memory. A load the memory
does not allow faults instead. -/
theorem readNat_run {P : ShellAt} {base : Nat} {t : RenderTargets} {D : Driver}
    (hP : RenderAt P base t D.region.toNat (D.region.toNat + D.size.toNat))
    (h32 : base + RB.count ≤ 2 ^ 32) (htn : t.notValue < 2 ^ 32)
    (hE : D.region.toNat + D.size.toNat < 2 ^ 63)
    {core : Core} {fl : ByteEval.Flags}
    (heven : (core.readReg .rdx).toNat % 2 = 0) :
    (match Rt.readbackNatWord (D.lirView core.memory) (core.readReg .rdx) with
    | none => ∃ n core' fl',
        ByteEval.run P.image fetchBase n ⟨core, P.addr base 0, fl⟩ = .ok ⟨core', P.addr t.notValue 0, fl'⟩ ∧
        core'.memory = core.memory ∧ ∀ r, r ∉ [.rax, .rcx, .r8, .r9] → core'.readReg r = core.readReg r
    | some v => ∃ (ls : List Word) (n : Nat) (core' : Core) (fl' : ByteEval.Flags),
        ByteEval.run P.image fetchBase n ⟨core, P.addr base 0, fl⟩ =
          .ok ⟨core', P.addr (base + RB.room) 0, fl'⟩ ∧
        core'.memory = core.memory ∧ core'.readReg .r8 = core.readReg .rdx ∧
        (core'.readReg .r9).toNat = ls.length ∧
        Rt.readWordsList (D.lirView core.memory) (core.readReg .rdx) 0 ls.length = some ls ∧
        Rt.isCanonicalLimbsList ls = true ∧ Rt.limbsToNatList ls = v ∧
        D.region.toNat + 16 ≤ (core.readReg .rdx).toNat ∧
        (core.readReg .rdx).toNat + 24 + 8 * ls.length ≤ D.region.toNat + D.size.toNat ∧
        ∀ r, r ∉ [.rax, .rcx, .r8, .r9] → core'.readReg r = core.readReg r) ∨
    ∃ m, FaultsWithin P.image ⟨core, P.addr base 0, fl⟩ m := by
  have hRE : D.region.toNat ≤ D.region.toNat + D.size.toNat := Nat.le_add_right _ _
  have finNone : ∀ c', Goes P core (P.addr base 0) c' (P.addr t.notValue 0) → Kept core c' →
      (∃ n core' fl', ByteEval.run P.image fetchBase n ⟨core, P.addr base 0, fl⟩ =
        .ok ⟨core', P.addr t.notValue 0, fl'⟩ ∧
        core'.memory = core.memory ∧ ∀ r, r ∉ [GPR.rax, .rcx, .r8, .r9] → core'.readReg r = core.readReg r) ∨
      ∃ m, FaultsWithin P.image ⟨core, P.addr base 0, fl⟩ m := by
    intro c' g k
    rcases g fl with ⟨n, fl', e⟩ | hf
    · exact .inl ⟨n, c', fl', e, k.1, k.2⟩
    · exact .inr hf
  obtain ⟨c0, g0, k0, r80⟩ := rn_big0 hP h32 htn hE hRE core
  generalize hw : core.readReg .rdx = w at heven r80 g0 ⊢
  by_cases hlo : w.toNat < D.region.toNat + 16
  · simp only [hlo, ↓reduceIte] at g0
    have hrb : Rt.readbackNatWord (D.lirView core.memory) w = none := by
      unfold Rt.readbackNatWord
      rw [even_bit heven, lir_read_err core.memory (.inl hlo) hE]
      rfl
    rw [hrb]
    exact finNone c0 g0 k0
  simp only [hlo, ↓reduceIte] at g0
  obtain ⟨c1, g1, k1, r81⟩ := rn_big1 hP h32 htn hE c0
  rw [r80] at g1 r81
  have k01 := k0.trans k1
  by_cases hhi : D.region.toNat + D.size.toNat - 24 < w.toNat
  · simp only [hhi, ↓reduceIte] at g1
    have hrb : Rt.readbackNatWord (D.lirView core.memory) w = none := by
      unfold Rt.readbackNatWord
      rw [even_bit heven]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h8 : D.region.toNat + D.size.toNat < w.toNat + 8
      · rw [lir_read_err core.memory (a := w) (.inr h8) hE]
      have h8' : (w + 8).toNat = w.toNat + 8 := toNat_add_small w 8 (by omega)
      rw [lir_read_ok core.memory (a := w) (by omega) (by omega) hE]
      by_cases h16 : D.region.toNat + D.size.toNat < w.toNat + 16
      · rw [lir_read_err core.memory (a := w + 8) (.inr (by rw [h8']; omega)) hE]
      have h16' : (w + 16).toNat = w.toNat + 16 := toNat_add_small w 16 (by omega)
      rw [lir_read_ok core.memory (a := w + 8) (by rw [h8']; omega) (by rw [h8']; omega) hE,
        lir_read_err core.memory (a := w + 16) (.inr (by rw [h16']; omega)) hE]
    rw [hrb]
    exact finNone c1 (g0.trans g1) k01
  simp only [hhi, ↓reduceIte] at g1
  have hwlo : D.region.toNat + 16 ≤ w.toNat := by omega
  have hwhi : w.toNat + 24 ≤ D.region.toNat + D.size.toNat := by omega
  have h8' : (w + 8).toNat = w.toNat + 8 := toNat_add_small w 8 (by omega)
  have h16' : (w + 16).toNat = w.toNat + 16 := toNat_add_small w 16 (by omega)
  have hrc := readback_cell core.memory heven hwlo hwhi hE
  -- big2: the header
  obtain ⟨c2, g2, k2, r82, rax2⟩ := rn_big2 hP h32 htn c1 (h := core.memory.read64 w)
    (by rw [k01.1, r81])
  rw [r81] at r82
  have k02 := k01.trans k2
  by_cases hs : (core.memory.read64 w &&& UInt64.ofNat 255).toNat ≠ 0
  · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte] at g2
    have hs' : (core.memory.read64 w &&& 0xFF).toNat ≠ 0 := hs
    rw [hrc]
    simp only [beq_eq_false_iff_ne.mpr hs', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact finNone c2 ((g0.trans g1).trans g2) k02
  simp only [hs, ↓reduceIte] at g2
  have hs' : (core.memory.read64 w &&& 0xFF).toNat = 0 := Decidable.not_not.mp hs
  -- big3: the tag
  obtain ⟨c3, g3, k3, r83⟩ := rn_big3 hP h32 htn c2
  rw [rax2] at g3
  rw [r82] at r83
  have k03 := k02.trans k3
  by_cases ht : ((core.memory.read64 w >>> UInt64.ofNat 16) &&& UInt64.ofNat 0xFFFF).toNat ≠ 0x7F03
  · simp only [ht, ne_eq, not_false_eq_true, ↓reduceIte] at g3
    have ht' : ((core.memory.read64 w >>> 16) &&& 0xFFFF).toNat ≠ Rt.natCellTag := ht
    rw [hrc]
    simp only [beq_iff_eq.mpr hs', beq_eq_false_iff_ne.mpr ht', Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact finNone c3 (((g0.trans g1).trans g2).trans g3) k03
  simp only [ht, ↓reduceIte] at g3
  have ht' : ((core.memory.read64 w >>> 16) &&& 0xFFFF).toNat = Rt.natCellTag := Decidable.not_not.mp ht
  -- big4: size and capacity
  have hr8 : core.memory.read64 (w + UInt64.ofNat 8) = core.memory.read64 (w + 8) := rfl
  have hr16 : core.memory.read64 (w + UInt64.ofNat 16) = core.memory.read64 (w + 16) := rfl
  obtain ⟨c4, g4, k4, r84, r94⟩ := rn_big4 hP h32 htn c3 (sz := core.memory.read64 (w + 8))
    (cap := core.memory.read64 (w + 16)) (by rw [k03.1, r83]; exact hr8) (by rw [k03.1, r83]; exact hr16)
  rw [r83] at r84
  have k04 := k03.trans k4
  have g04 := (((g0.trans g1).trans g2).trans g3).trans g4
  by_cases hc : (core.memory.read64 (w + 16)).toNat < (core.memory.read64 (w + 8)).toNat
  · simp only [hc, ↓reduceIte] at g04
    rw [hrc]
    simp only [beq_iff_eq.mpr hs', beq_iff_eq.mpr ht', decide_eq_false (Nat.not_le.mpr hc), Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]
    exact finNone c4 g04 k04
  simp only [hc, ↓reduceIte] at g04
  have hc' : (core.memory.read64 (w + 8)).toNat ≤ (core.memory.read64 (w + 16)).toNat := by omega
  rw [hrc]
  simp only [beq_iff_eq.mpr hs', beq_iff_eq.mpr ht', decide_eq_true hc', Bool.true_and, ↓reduceIte]
  -- big5: the limbs inside the region
  obtain ⟨c5, g5, k5, r85, r95⟩ := rn_big5 hP h32 htn hE c4 (by rw [r84]; omega)
  rw [r84, r94] at g5
  rw [r84] at r85
  rw [r94] at r95
  have k05 := k04.trans k5
  have g05 := g04.trans g5
  generalize hsz : (core.memory.read64 (w + 8)).toNat = sz at g05 r95 hc'
  by_cases hl : (D.region.toNat + D.size.toNat - 24 - w.toNat) / 8 < sz
  · simp only [hl, ↓reduceIte] at g05
    rw [lir_readWords_err core.memory hwlo hE sz 0 (by omega) (by omega)]
    exact finNone c5 g05 k05
  simp only [hl, ↓reduceIte] at g05
  have hin : w.toNat + 24 + 8 * (0 + sz) ≤ D.region.toNat + D.size.toNat := by omega
  rw [lir_readWords_ok core.memory hwlo hE sz 0 hin]
  dsimp only
  -- big6: at least one limb
  have g6 := rn_big6 hP h32 htn c5
  rw [r95, hsz] at g6
  have g06 := g05.trans g6
  by_cases h0 : sz = 0
  · subst h0
    simp only [↓reduceIte] at g06
    exact finNone c5 g06 k05
  simp only [h0, ↓reduceIte] at g06
  have g7 := rn_big7 hP h32 c5
  rw [r95, hsz] at g7
  have g07 := g06.trans g7
  have hr9 : (c5.readReg .r9).toNat = sz := by rw [r95]; exact hsz
  by_cases h1 : sz = 1
  · subst h1
    simp only [↓reduceIte] at g07
    -- big8: one limb, at least 2^63
    have hr24 : core.memory.read64 (w + UInt64.ofNat 24) =
        core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0))) := rfl
    obtain ⟨c8, g8, k8, r88, r98⟩ := rn_big8 hP h32 htn c5
      (l := core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))) (by rw [k05.1, r85]; try exact hr24)
    have g08 := g07.trans g8
    have k08 := k05.trans k8
    by_cases hb8 : (core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))).toNat < 2 ^ 63
    · simp only [hb8, ↓reduceIte] at g08
      have hcan : Rt.isCanonicalLimbsList [core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))] = false := by
        show decide (Rt.natLimit ≤ _) = false
        rw [decide_eq_false_iff_not]
        unfold Rt.natLimit
        omega
      have hl1 : (List.range 1).map (fun i => core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + i)))) =
          [core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))] := rfl
      rw [hl1, hcan]
      exact finNone c8 g08 k08
    simp only [hb8, ↓reduceIte] at g08
    have hcan : Rt.isCanonicalLimbsList [core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))] = true := by
      show decide (Rt.natLimit ≤ _) = true
      rw [decide_eq_true_eq]
      unfold Rt.natLimit
      omega
    have hl1 : (List.range 1).map (fun i => core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + i)))) =
        [core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))] := rfl
    rw [hl1, hcan]
    rcases g08 fl with ⟨n, fl', e⟩ | hf
    rotate_left
    · exact .inr hf
    refine .inl ?_
    exact ⟨[core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + 0)))], n, c8, fl', e, k08.1, by rw [r88, r85], by rw [r98, hr9]; rfl,
      lir_readWords_ok core.memory hwlo hE 1 0 hin, hcan, rfl, hwlo, by simp only [List.length_singleton]; omega,
      k08.2⟩
  simp only [h1, ↓reduceIte] at g07
  -- big9: the top limb nonzero
  have hsz2 : 2 ≤ sz := by omega
  have htopA : UInt64.ofNat (w.toNat + 16 + 8 * sz) = w + UInt64.ofNat (24 + 8 * (0 + (sz - 1))) := by
    apply UInt64.toNat_inj.mp
    rw [toNat_small (by omega), toNat_add_small _ _ (by omega)]
    omega
  have hrTop : core.memory.read64 (UInt64.ofNat (w.toNat + 16 + 8 * sz)) =
      core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + (sz - 1)))) := by
    rw [htopA]
  obtain ⟨c9, g9, k9, r89, r99⟩ := rn_big9 hP h32 htn c5
    (l := core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + (sz - 1)))))
    (by rw [r85, hr9]; omega) (by rw [k05.1, r85, hr9]; try exact hrTop)
  have g09 := g07.trans g9
  have k09 := k05.trans k9
  have hlen : ((List.range sz).map fun i => core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + i)))).length = sz := by
    simp
  have hcanE : Rt.isCanonicalLimbsList ((List.range sz).map fun i => core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + i)))) =
      (core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + (sz - 1)))) != 0) := by
    rw [canonical_long (by rw [hlen]; exact hsz2)]
    simp only [List.getElem_map, List.getElem_range, hlen]
  by_cases hb9 : (core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + (sz - 1))))).toNat ≠ 0
  · simp only [hb9, ne_eq, not_false_eq_true, ↓reduceIte] at g09
    have hcan : Rt.isCanonicalLimbsList ((List.range sz).map fun i =>
        core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + i)))) = true := by
      rw [hcanE, bne_zero]
      simpa using hb9
    rw [hcan]
    rcases g09 fl with ⟨n, fl', e⟩ | hf
    rotate_left
    · exact .inr hf
    refine .inl ?_
    exact ⟨_, n, c9, fl', e, k09.1, by rw [r89, r85], by rw [r99, hr9, hlen],
      by rw [hlen]; exact lir_readWords_ok core.memory hwlo hE sz 0 hin, hcan, rfl, hwlo,
      by rw [hlen]; omega, k09.2⟩
  simp only [hb9, ↓reduceIte] at g09
  have hcan : Rt.isCanonicalLimbsList ((List.range sz).map fun i =>
      core.memory.read64 (w + UInt64.ofNat (24 + 8 * (0 + i)))) = false := by
    rw [hcanE, bne_zero]
    simpa using hb9
  rw [hcan]
  exact finNone c9 g09 k09

end IxCC.X86.Exe.Cells
