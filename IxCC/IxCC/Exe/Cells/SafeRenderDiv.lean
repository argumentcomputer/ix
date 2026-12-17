import IxCC.Exe.Cells.SafeShared

/-! # Safe Simulation of Big-Cell Division & Strip Loops (`IxCC.Exe.Cells.SafeRenderDiv`)

Polymorphic over `(P : ShellAt)` holding `renderBlocks` at any base block and writable heap span
`[R, E)` (`hR : RenderAt P base t R E`, `hReg : RenderRegion segs R E`):
limb value helpers (`limbsNat`, `limbsHi`) and safe-run invariants for the in-place division
(`divInner`/`divStep`) and zero-limb stripping (`strip`/`strip1`/`strip2`) loops. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open SB CB

section GenericRenderDiv

/-! ## Limb Value Helpers -/

def limbsNat (m : Memory) (w : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => limbsNat m w k + (m.read64 (w + UInt64.ofNat (24 + 8 * k))).toNat * 2 ^ (64 * k)

theorem limbsNat_lt (m : Memory) (w : Word) : ∀ k, limbsNat m w k < 2 ^ (64 * k)
  | 0 => by simp [limbsNat]
  | k + 1 => by
    unfold limbsNat
    have ih := limbsNat_lt m w k
    have hlt := (m.read64 (w + UInt64.ofNat (24 + 8 * k))).toBitVec.isLt
    have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add]
    rw [hpow]
    have hle : (m.read64 (w + UInt64.ofNat (24 + 8 * k))).toNat + 1 ≤ 2 ^ 64 := hlt
    calc limbsNat m w k + (m.read64 (w + UInt64.ofNat (24 + 8 * k))).toNat * 2 ^ (64 * k)
        < 2 ^ (64 * k) + (m.read64 (w + UInt64.ofNat (24 + 8 * k))).toNat * 2 ^ (64 * k) :=
          Nat.add_lt_add_right ih _
      _ = ((m.read64 (w + UInt64.ofNat (24 + 8 * k))).toNat + 1) * 2 ^ (64 * k) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ 64 * 2 ^ (64 * k) := Nat.mul_le_mul_right _ hle

theorem pow2_64_le_pow10_20 : ∀ k, 2 ^ (64 * k) ≤ 10 ^ (20 * k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := pow2_64_le_pow10_20 k
    have h1 : 2 ^ 64 ≤ 10 ^ 20 := by decide
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    exact Nat.mul_le_mul ih h1

theorem limbsNat_pos_of_top {m : Memory} {w : Word} {k : Nat} (hk : 1 ≤ k)
    (htop : (m.read64 (w + UInt64.ofNat (24 + 8 * (k - 1)))).toNat ≠ 0) :
    1 ≤ limbsNat m w k := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold limbsNat
    have h1 : 1 ≤ (m.read64 (w + UInt64.ofNat (24 + 8 * k'))).toNat := Nat.pos_of_ne_zero htop
    have h2 : 1 ≤ 2 ^ (64 * k') := Nat.one_le_two_pow
    have h3 : 1 ≤ (m.read64 (w + UInt64.ofNat (24 + 8 * k'))).toNat * 2 ^ (64 * k') :=
      Nat.mul_pos h1 h2
    omega

theorem limbsNat_congr {m₁ m₂ : Memory} {w : Word} {k : Nat}
    (hw : w.toNat + 24 + 8 * k < 2 ^ 64)
    (h : ∀ y : Word, w.toNat + 24 ≤ y.toNat → y.toNat < w.toNat + 24 + 8 * k →
      m₁.bytes y = m₂.bytes y) :
    limbsNat m₁ w k = limbsNat m₂ w k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    unfold limbsNat
    rw [ih (by omega) (fun y h1 h2 => h y h1 (by omega))]
    congr 2
    apply congrArg UInt64.toNat
    unfold Memory.read64 Memory.read
    apply Memory.readLittle_congr
    intro j hj
    change j < 8 at hj
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact h _ (by rw [toNat_add_small _ _ (by omega)]; omega)
      (by rw [toNat_add_small _ _ (by omega)]; omega)

def limbsHi (m : Memory) (w : Word) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    limbsHi m w j n + (m.read64 (w + UInt64.ofNat (24 + 8 * (j + n)))).toNat * 2 ^ (64 * (j + n))

theorem limbsHi_zero_eq (m : Memory) (w : Word) : ∀ k, limbsHi m w 0 k = limbsNat m w k
  | 0 => rfl
  | k + 1 => by
    unfold limbsHi limbsNat
    rw [limbsHi_zero_eq m w k, Nat.zero_add]

theorem limbsHi_cons_eq (m : Memory) (w : Word) (j : Nat) :
    ∀ n, limbsHi m w j (n + 1) =
      (m.read64 (w + UInt64.ofNat (24 + 8 * j))).toNat * 2 ^ (64 * j) + limbsHi m w (j + 1) n
  | 0 => by simp [limbsHi]
  | n + 1 => by
    unfold limbsHi
    rw [limbsHi_cons_eq m w j n, show j + 1 + n = j + (n + 1) by omega, Nat.add_assoc]

theorem limbsHi_congr {m₁ m₂ : Memory} {w : Word} {j n : Nat}
    (hw : w.toNat + 24 + 8 * (j + n) < 2 ^ 64)
    (h : ∀ y : Word, w.toNat + 24 + 8 * j ≤ y.toNat → y.toNat < w.toNat + 24 + 8 * (j + n) →
      m₁.bytes y = m₂.bytes y) :
    limbsHi m₁ w j n = limbsHi m₂ w j n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold limbsHi
    rw [ih (by omega) (fun y h1 h2 => h y h1 (by omega))]
    congr 2
    apply congrArg UInt64.toNat
    unfold Memory.read64 Memory.read
    apply Memory.readLittle_congr
    intro o ho
    change o < 8 at ho
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact h _ (by rw [toNat_add_small _ _ (by omega)]; omega)
      (by rw [toNat_add_small _ _ (by omega)]; omega)

theorem eval_idx8 (c : Core) (b : GPR) (d : Nat) (idx : IndexReg) (hd : d < 2 ^ 31) :
    (CB.atIdx b d idx .eight).eval c =
      c.readReg b + c.readReg idx.gpr * UInt64.ofNat 8 + UInt64.ofNat d := by
  show c.readReg b + c.readReg idx.gpr * UInt64.ofNat 8 + signExtend32 (UInt32.ofNat d) = _
  rw [c_signExtend32_ofNat hd]

theorem addr_limb_eq (w : Word) (off idx : Nat)
    (hfit : w.toNat + off + 8 * idx < 2 ^ 64) :
    w + UInt64.ofNat idx * UInt64.ofNat 8 + UInt64.ofNat off =
      w + UInt64.ofNat (off + 8 * idx) := by
  apply UInt64.toNat_inj.mp
  rw [← UInt64.ofNat_mul, UInt64.add_assoc, ← UInt64.ofNat_add,
    toNat_add_small _ _ (by omega), toNat_add_small _ _ (by omega)]
  omega

/-! ## Parameterized Render Region & Bounds -/

/-- Writable heap span `[R, E)` embedded inside `segs` and disjoint from the ELF header. -/
structure RenderRegion (segs : List (Nat × Nat)) (R E : Nat) : Prop where
  dataLe : dataBase ≤ R
  leEnd : R ≤ E
  endLe : E ≤ 2 ^ 47
  inSeg : ∀ {a : Word}, R ≤ a.toNat → a.toNat < E → ¬ OutsideSegments segs a

theorem RenderRegion.notHeader {segs : List (Nat × Nat)} {R E : Nat}
    (h : RenderRegion segs R E) {a : Word} (ha : R ≤ a.toNat) : ¬ HeaderAddr a :=
  c_notHeader_of_ge_dataBase (Nat.le_trans h.dataLe ha)

theorem RenderRegion.ofExeAt {P : ShellAt} {s : Spec} (hE : ExeAt P s) :
    RenderRegion s.layout.segments s.layout.regionStart (regionEnd s.layout) := by
  have hL := hE.numbers
  exact ⟨by omega, by unfold regionEnd; omega, by unfold regionEnd; omega,
    fun h1 h2 => c_region_inRegion h1 h2⟩

/-- 32-bit block-index bounds for `renderBlocks base t`. -/
structure RenderBounds (base : Nat) (t : RenderTargets) : Prop where
  baseLt : base < 2 ^ 31
  writeLt : t.write < 2 ^ 32
  exitLt : t.exit < 2 ^ 32
  notValueLt : t.notValue < 2 ^ 32
  heapLt : t.heap < 2 ^ 32

syntax "rb32" : tactic
macro_rules
  | `(tactic| rb32) =>
    `(tactic| (first
      | decide
      | (dsimp only [RB.big0, RB.big1, RB.big2, RB.big3, RB.big4, RB.big5, RB.big6, RB.big7,
          RB.big8, RB.big9, RB.room, RB.above, RB.below0, RB.below, RB.start, RB.divOuter,
          RB.divInner, RB.divStep, RB.strip, RB.strip1, RB.strip2, RB.padInit, RB.padDigit,
          RB.lastInit, RB.lastDigit, RB.output, RB.count] at *; omega)))

theorem rs_ifNz {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}
    {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : (core.readReg r != 0) = taken)
    (ht : t < 2 ^ 32 := by rb32) (hf : f < 2 ^ 32 := by rb32) :
    ∃ fl', SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ :=
  safe_ifNz h64 (segs := segs) hb hsz hterm core fl htk ht hf

theorem rs_cmpI {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}
    {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 2 ^ 32 := by rb32) (hf : f < 2 ^ 32 := by rb32) :
    ∃ fl', SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ :=
  safe_cmpI h64 (segs := segs) hb hsz hterm core fl htk ht hf

theorem rs_cmpR {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}
    {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 2 ^ 32 := by rb32) (hf : f < 2 ^ 32 := by rb32) :
    ∃ fl', SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ :=
  safe_cmpR h64 (segs := segs) hb hsz hterm core fl htk ht hf

theorem rs_jump {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}
    {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {t : Nat} (hterm : (blockAt P.prog b).terminator = SB.jmp t)
    (core : Core) (fl : ByteEval.Flags) (ht : t < 2 ^ 32 := by rb32) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr t 0, fl⟩ :=
  safe_jump h64 (segs := segs) hb hsz hterm core fl ht

theorem rs_call {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}
    {b j : Nat} (hb : b < P.prog.blocks.size) {t : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments segs (core.readReg .rsp - 8 + UInt64.ofNat k))
    (ht : t < 2 ^ 32 := by rb32) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨({ core.setReg .rsp (core.readReg .rsp - 8) with
          memory := core.memory.write .w64 (core.readReg .rsp - 8) (P.addr b (j + 1)) }).withPerms
        noHeaderR (inSegsW segs), P.addr t 0, fl⟩ :=
  safe_call h64 (segs := segs) hb hi core fl hseg ht

/-! ## Safe Simulation of `divInner`/`divStep` and `strip` -/

section BigRenderDiv
variable {P : ShellAt} {base : Nat} {t : RenderTargets} {segs : List (Nat × Nat)} {R E : Nat}
variable (h64 : 64 ≤ P.origin) (hbase : base < 2 ^ 31) (hReg : RenderRegion segs R E)
variable (hR : RenderAt P base t R E)

include hR in
theorem rb_lt' {i : Nat} (hi : i < RB.count) : base + i < P.prog.blocks.size := by
  have := hR.1; omega

include h64 hbase hReg hR in
theorem render_safe_div_inner (w : Word) (k : Nat) (V : Nat)
    (hlo : R + 16 ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * k ≤ E) :
    ∀ (j : Nat) {core : Core} {fl : ByteEval.Flags},
      j ≤ k →
      core.readReg .r8 = w →
      core.readReg .r9 = UInt64.ofNat k →
      core.readReg .rcx = UInt64.ofNat j →
      core.readReg .r10 = UInt64.ofNat chunkBase →
      (core.readReg .rdx).toNat < chunkBase →
      limbsHi core.memory w j (k - j) * chunkBase +
        (core.readReg .rdx).toNat * 2 ^ (64 * j) + limbsNat core.memory w j = V →
      ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image segs m
          ⟨core, P.addr (base + RB.divInner) 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW segs),
            P.addr (base + RB.strip) 0, fl'⟩ ∧
        c'.readReg .r8 = w ∧
        c'.readReg .r9 = UInt64.ofNat k ∧
        c'.readReg .r10 = UInt64.ofNat chunkBase ∧
        c'.readReg .rbx = core.readReg .rbx ∧
        c'.readReg .rsi = core.readReg .rsi ∧
        c'.readReg .rsp = core.readReg .rsp ∧
        (c'.readReg .rdx).toNat < chunkBase ∧
        limbsNat c'.memory w k * chunkBase + (c'.readReg .rdx).toNat = V ∧
        (∀ y : Word, y.toNat < w.toNat + 24 ∨ w.toNat + 24 + 8 * k ≤ y.toNat →
          c'.memory.bytes y = core.memory.bytes y) := by
  have hRle := hReg.leEnd
  have hEend : E ≤ 2 ^ 47 := hReg.endLe
  have hcb : chunkBase = 10 ^ 19 := rfl
  have hcb64 : chunkBase < 2 ^ 64 := by rw [hcb]; decide
  have hbI := rb_lt' hR (i := RB.divInner) (by decide)
  have hbS := rb_lt' hR (i := RB.divStep) (by decide)
  have kI := (hR.2 RB.divInner (by decide)).trans (render_divInner _ _ _ _)
  have kS := (hR.2 RB.divStep (by decide)).trans (render_divStep _ _ _ _)
  intro j
  induction j with
  | zero =>
    intro core fl _ hr8 hr9 hrcx hr10 hrdx hV
    have hcmp : Condition.holds .eq .w64 (core.readReg .rcx)
        (signExtend32 (UInt32.ofNat 0)) = true := by rw [hrcx]; decide
    obtain ⟨f1, e1⟩ := rs_cmpI h64 (segs := segs) hbI (j := 0)
      (by rw [kI]; rfl) (by rw [kI]) core fl hcmp
    rw [Nat.sub_zero, limbsHi_zero_eq, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      show limbsNat core.memory w 0 = 0 from rfl, Nat.add_zero] at hV
    exact ⟨_, core, f1, e1, hr8, hr9, hr10, rfl, rfl, rfl, hrdx, hV, fun _ _ => rfl⟩
  | succ j ih =>
    intro core fl hjk hr8 hr9 hrcx hr10 hrdx hV
    have hj64 : j + 1 < 2 ^ 64 := by omega
    have hcmp : Condition.holds .eq .w64 (core.readReg .rcx)
        (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [hrcx, show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_eq]
      simp only [beq_eq_false_iff_ne]
      intro h0
      have := congrArg UInt64.toNat h0
      rw [toNat_small hj64, show (0 : Word).toNat = 0 from rfl] at this; omega
    obtain ⟨f1, e1⟩ := rs_cmpI h64 (segs := segs) hbI (j := 0)
      (by rw [kI]; rfl) (by rw [kI]) core fl hcmp
    obtain ⟨f2, e2⟩ := safe_alu h64 (segs := segs) hbS (j := 0)
      (by rw [kS]; rfl) core f1
    obtain ⟨c1, hc1⟩ : ∃ x : Core, x = core.writeReg .w64 .rcx
      (AluOp.sub.eval (core.readReg .rcx) (signExtend32 (UInt32.ofNat 1))) := ⟨_, rfl⟩
    dsimp only [AluSource.eval] at e2; rw [← hc1] at e2
    have hcx1 : c1.readReg .rcx = UInt64.ofNat j := by
      rw [hc1]
      show core.readReg .rcx - signExtend32 (UInt32.ofNat 1) = UInt64.ofNat j
      rw [hrcx, c_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _
          (by rw [UInt64.le_iff_toNat_le, toNat_small hj64, toNat_small (by decide)]; omega),
        toNat_small hj64, toNat_small (by decide), toNat_small (by omega)]
      omega
    have h1reg : ∀ r, r ≠ .rcx → c1.readReg r = core.readReg r := by
      intro r hr; rw [hc1]; cases r <;> first | exact absurd rfl hr | rfl
    have h1mem : c1.memory = core.memory := by rw [hc1]; rfl
    have hev1 : (CB.atIdx .r8 24 .rcx .eight).eval c1 = w + UInt64.ofNat (24 + 8 * j) := by
      rw [eval_idx8 c1 .r8 24 .rcx (by decide)]; dsimp only [IndexReg.gpr]
      rw [h1reg .r8 (by decide), hr8, hcx1, addr_limb_eq w 24 j (by omega)]
    have hlimbBound : ∀ o < 8,
        R ≤ (w + UInt64.ofNat (24 + 8 * j) + UInt64.ofNat o).toNat ∧
        (w + UInt64.ofNat (24 + 8 * j) + UInt64.ofNat o).toNat < E := by
      intro o ho
      rw [UInt64.add_assoc, ← UInt64.ofNat_add, toNat_add_small _ _ (by omega)]
      omega
    have e3 := safe_load64 h64 (segs := segs) hbS (j := 1) (by rw [kS]; rfl) c1 f2
      (fun o ho => by rw [hev1]; exact hReg.notHeader (hlimbBound o ho).1)
    let L := core.memory.read64 (w + UInt64.ofNat (24 + 8 * j))
    obtain ⟨c2, hc2⟩ : ∃ x : Core,
        x = c1.setReg .rax (c1.memory.read64 ((CB.atIdx .r8 24 .rcx .eight).eval c1)) := ⟨_, rfl⟩
    rw [← hc2] at e3
    have h2reg : ∀ r, r ≠ .rax → c2.readReg r = c1.readReg r := by
      intro r hr; rw [hc2]; cases r <;> first | exact absurd rfl hr | rfl
    have h2mem : c2.memory = core.memory := by rw [hc2]; exact h1mem
    have hax2 : c2.readReg .rax = L := by
      rw [hc2]; show c1.memory.read64 ((CB.atIdx .r8 24 .rcx .eight).eval c1) = L
      rw [h1mem, hev1]
    have hr10_2 : (c2.readReg .r10).toNat = chunkBase := by
      rw [h2reg .r10 (by decide), h1reg .r10 (by decide), hr10, toNat_small hcb64]
    have hdx2 : c2.readReg .rdx = core.readReg .rdx :=
      (h2reg .rdx (by decide)).trans (h1reg .rdx (by decide))
    have hrdx_2 : (c2.readReg .rdx).toNat < (c2.readReg .r10).toNat := by
      rw [hr10_2, hdx2]; exact hrdx
    obtain ⟨f4, e4⟩ := safe_div128 h64 (segs := segs) hbS (j := 2)
      (by rw [kS]; rfl) c2 f2 hrdx_2
    let D := (c2.readReg .rdx).toNat * 2 ^ 64 + (c2.readReg .rax).toNat
    obtain ⟨c3, hc3⟩ : ∃ x : Core,
        x = (c2.setReg .rax (UInt64.ofNat (D / (c2.readReg .r10).toNat))).setReg
          .rdx (UInt64.ofNat (D % (c2.readReg .r10).toNat)) := ⟨_, rfl⟩
    rw [← hc3] at e4
    have h3reg : ∀ r, r ≠ .rax → r ≠ .rdx → c3.readReg r = c2.readReg r := by
      intro r h1 h2; rw [hc3]; cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    have h3mem : c3.memory = core.memory := by rw [hc3]; exact h2mem
    have hev3 : (CB.atIdx .r8 24 .rcx .eight).eval c3 = w + UInt64.ofNat (24 + 8 * j) := by
      rw [eval_idx8 c3 .r8 24 .rcx (by decide)]; dsimp only [IndexReg.gpr]
      rw [h3reg .r8 (by decide) (by decide), h2reg .r8 (by decide), h1reg .r8 (by decide), hr8,
        h3reg .rcx (by decide) (by decide), h2reg .rcx (by decide), hcx1,
        addr_limb_eq w 24 j (by omega)]
    have e5 := safe_store64 h64 (segs := segs) hbS (j := 3) (by rw [kS]; rfl) c3 f4
      (fun o ho => by rw [hev3]; exact hReg.inSeg (hlimbBound o ho).1 (hlimbBound o ho).2)
    obtain ⟨c4, hc4⟩ : ∃ x : Core,
        x = { c3 with memory :=
          c3.memory.write .w64 ((CB.atIdx .r8 24 .rcx .eight).eval c3) (c3.readReg .rax) } :=
      ⟨_, rfl⟩
    rw [← hc4] at e5
    have h4reg : ∀ r, c4.readReg r = c3.readReg r := by intro r; rw [hc4]; rfl
    have e6 := rs_jump h64 (segs := segs) hbS (j := 4)
      (by rw [kS]; rfl) (by rw [kS]) c4 f4
    have hDlt : D / chunkBase < 2 ^ 64 := by
      have hLlt : (c2.readReg .rax).toNat < 2 ^ 64 := (c2.readReg .rax).toBitVec.isLt
      have hrl : (c2.readReg .rdx).toNat + 1 ≤ chunkBase := by rw [hdx2]; exact hrdx
      have hmul : (c2.readReg .rdx).toNat * 2 ^ 64 + (c2.readReg .rax).toNat <
          chunkBase * 2 ^ 64 := by
        calc (c2.readReg .rdx).toNat * 2 ^ 64 + (c2.readReg .rax).toNat
            < (c2.readReg .rdx).toNat * 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left hLlt _
          _ = ((c2.readReg .rdx).toNat + 1) * 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ chunkBase * 2 ^ 64 := Nat.mul_le_mul_right _ hrl
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmul)
    have hmem4 : ∀ y : Word, y.toNat < w.toNat + 24 + 8 * j ∨ w.toNat + 24 + 8 * (j + 1) ≤ y.toNat →
        c4.memory.bytes y = core.memory.bytes y := by
      intro y hy
      rw [hc4]
      change (c3.memory.write .w64 ((CB.atIdx .r8 24 .rcx .eight).eval c3) _).bytes y = _
      rw [h3mem, hev3, write_bytes_apart]
      intro o ho heq
      have h1 := congrArg UInt64.toNat heq
      rw [UInt64.add_assoc, ← UInt64.ofNat_add,
        toNat_add_small _ _ (by simp [Width.bytes] at ho; omega)] at h1
      simp [Width.bytes] at ho; omega
    have hread4 : (c4.memory.read64 (w + UInt64.ofNat (24 + 8 * j))).toNat = D / chunkBase := by
      rw [hc4]
      change ((c3.memory.write .w64 ((CB.atIdx .r8 24 .rcx .eight).eval c3)
        (c3.readReg .rax)).read64 (w + UInt64.ofNat (24 + 8 * j))).toNat = _
      rw [hev3, write_read64_same, hc3]
      show (UInt64.ofNat (D / (c2.readReg .r10).toNat)).toNat = D / chunkBase
      rw [hr10_2, toNat_small hDlt]
    have hrdx4 : (c4.readReg .rdx).toNat = D % chunkBase := by
      rw [h4reg .rdx, hc3]
      show (UInt64.ofNat (D % (c2.readReg .r10).toNat)).toNat = D % chunkBase
      rw [hr10_2, toNat_small (Nat.lt_trans (Nat.mod_lt D (by rw [hcb]; decide)) hcb64)]
    have hhi4 : limbsHi c4.memory w (j + 1) (k - (j + 1)) =
        limbsHi core.memory w (j + 1) (k - (j + 1)) :=
      limbsHi_congr (by omega) (fun y h1 _ => hmem4 y (.inr h1))
    have hlo4 : limbsNat c4.memory w j = limbsNat core.memory w j :=
      limbsNat_congr (by omega) (fun y _ h2 => hmem4 y (.inl h2))
    have hV4 : limbsHi c4.memory w j (k - j) * chunkBase +
        (c4.readReg .rdx).toNat * 2 ^ (64 * j) + limbsNat c4.memory w j = V := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, limbsHi_cons_eq, hread4, hhi4, hrdx4, hlo4]
      have hdiv : D / chunkBase * chunkBase + D % chunkBase = D := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod D chunkBase
      have hDdef : D = (core.readReg .rdx).toNat * 2 ^ 64 + L.toNat := by
        show (c2.readReg .rdx).toNat * 2 ^ 64 + (c2.readReg .rax).toNat = _
        rw [hdx2, hax2]
      have hpow : 2 ^ (64 * (j + 1)) = 2 ^ 64 * 2 ^ (64 * j) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add]
      have hV' := hV
      unfold limbsNat at hV'
      rw [hpow] at hV'
      calc (D / chunkBase * 2 ^ (64 * j) + limbsHi core.memory w (j + 1) (k - (j + 1))) *
              chunkBase + D % chunkBase * 2 ^ (64 * j) + limbsNat core.memory w j
          = limbsHi core.memory w (j + 1) (k - (j + 1)) * chunkBase +
              (D / chunkBase * chunkBase + D % chunkBase) * 2 ^ (64 * j) +
              limbsNat core.memory w j := by
            rw [Nat.add_mul, Nat.mul_right_comm (D / chunkBase) (2 ^ (64 * j)) chunkBase,
              Nat.add_mul (D / chunkBase * chunkBase) (D % chunkBase) (2 ^ (64 * j))]
            omega
        _ = limbsHi core.memory w (j + 1) (k - (j + 1)) * chunkBase +
              ((core.readReg .rdx).toNat * 2 ^ 64 + L.toNat) * 2 ^ (64 * j) +
              limbsNat core.memory w j := by rw [hdiv, hDdef]
        _ = V := by
            have hLeq : L = core.memory.read64 (w + UInt64.ofNat (24 + 8 * j)) := rfl
            rw [Nat.add_mul, Nat.mul_assoc, hLeq]; omega
    have hr4_keep : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → c4.readReg r = core.readReg r :=
      fun r h1 h2 h3 =>
        (h4reg r).trans ((h3reg r h1 h3).trans ((h2reg r h1).trans (h1reg r h2)))
    obtain ⟨m', c', fl', hrest, hr8', hr9', hr10', hbx', hsi', hsp', hrdx', hV', hfr'⟩ :=
      ih (core := c4) (fl := f4) (by omega)
        ((hr4_keep .r8 (by decide) (by decide) (by decide)).trans hr8)
        ((hr4_keep .r9 (by decide) (by decide) (by decide)).trans hr9)
        ((h4reg .rcx).trans ((h3reg .rcx (by decide) (by decide)).trans
          ((h2reg .rcx (by decide)).trans hcx1)))
        ((hr4_keep .r10 (by decide) (by decide) (by decide)).trans hr10)
        (by rw [hrdx4]; exact Nat.mod_lt D (by rw [hcb]; decide)) hV4
    exact ⟨_, c', fl', (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))))) ⟫ hrest,
      hr8', hr9', hr10',
      hbx'.trans (hr4_keep .rbx (by decide) (by decide) (by decide)),
      hsi'.trans (hr4_keep .rsi (by decide) (by decide) (by decide)),
      hsp'.trans (hr4_keep .rsp (by decide) (by decide) (by decide)),
      hrdx', hV', fun y hy =>
        (hfr' y hy).trans (hmem4 y (by
          rcases hy with h | h
          · exact .inl (by omega)
          · exact .inr (by omega)))⟩

include h64 hbase hReg hR in
theorem render_safe_strip (w : Word) (k0 : Nat)
    (hlo : R + 16 ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * k0 ≤ E) :
    ∀ (r : Nat) {core : Core} {fl : ByteEval.Flags},
      r ≤ k0 →
      core.readReg .r8 = w →
      core.readReg .r9 = UInt64.ofNat r →
      (∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image segs m
          ⟨core, P.addr (base + RB.strip) 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW segs),
            P.addr (base + RB.lastInit) 0, fl'⟩ ∧
        limbsNat core.memory w r = 0 ∧
        c'.memory.bytes = core.memory.bytes ∧
        c'.readReg .rdx = core.readReg .rdx ∧
        c'.readReg .rbx = core.readReg .rbx ∧
        c'.readReg .rsi = core.readReg .rsi ∧
        c'.readReg .rsp = core.readReg .rsp) ∨
      (∃ (m r' : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image segs m
          ⟨core, P.addr (base + RB.strip) 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW segs),
            P.addr (base + RB.padInit) 0, fl'⟩ ∧
        1 ≤ r' ∧ r' ≤ r ∧
        1 ≤ limbsNat core.memory w r' ∧
        limbsNat core.memory w r' = limbsNat core.memory w r ∧
        c'.memory.bytes = core.memory.bytes ∧
        c'.readReg .r8 = w ∧
        c'.readReg .r9 = UInt64.ofNat r' ∧
        c'.readReg .r10 = core.readReg .r10 ∧
        c'.readReg .rdx = core.readReg .rdx ∧
        c'.readReg .rbx = core.readReg .rbx ∧
        c'.readReg .rsi = core.readReg .rsi ∧
        c'.readReg .rsp = core.readReg .rsp) := by
  have hRle := hReg.leEnd
  have hEend : E ≤ 2 ^ 47 := hReg.endLe
  have hb0 := rb_lt' hR (i := RB.strip) (by decide)
  have hb1 := rb_lt' hR (i := RB.strip1) (by decide)
  have hb2 := rb_lt' hR (i := RB.strip2) (by decide)
  have k0b := (hR.2 RB.strip (by decide)).trans (render_strip _ _ _ _)
  have k1b := (hR.2 RB.strip1 (by decide)).trans (render_strip1 _ _ _ _)
  have k2b := (hR.2 RB.strip2 (by decide)).trans (render_strip2 _ _ _ _)
  intro r
  induction r with
  | zero =>
    intro core fl _ hr8 hr9
    have hc : Condition.holds .eq .w64 (core.readReg .r9)
        (signExtend32 (UInt32.ofNat 0)) = true := by rw [hr9]; decide
    obtain ⟨f1, e1⟩ := rs_cmpI h64 (segs := segs) hb0 (j := 0)
      (by rw [k0b]; rfl) (by rw [k0b]) core fl hc
    exact .inl ⟨_, core, f1, e1, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ r ih =>
    intro core fl hrk hr8 hr9
    have hr64 : r + 1 < 2 ^ 64 := by omega
    have hc : Condition.holds .eq .w64 (core.readReg .r9)
        (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [hr9, show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_eq]
      simp only [beq_eq_false_iff_ne]
      intro h0
      have := congrArg UInt64.toNat h0
      rw [toNat_small hr64, show (0 : Word).toNat = 0 from rfl] at this; omega
    obtain ⟨f1, e1⟩ := rs_cmpI h64 (segs := segs) hb0 (j := 0)
      (by rw [k0b]; rfl) (by rw [k0b]) core fl hc
    have hev : (CB.atIdx .r8 16 .r9 .eight).eval core = w + UInt64.ofNat (24 + 8 * r) := by
      rw [eval_idx8 core .r8 16 .r9 (by decide)]; dsimp only [IndexReg.gpr]
      rw [hr8, hr9, addr_limb_eq w 16 (r + 1) (by omega)]
      congr 1; congr 1; omega
    have e2 := safe_load64 h64 (segs := segs) hb1 (j := 0) (by rw [k1b]; rfl) core f1
      (fun o ho => by
        rw [hev, UInt64.add_assoc, ← UInt64.ofNat_add]
        exact hReg.notHeader (by rw [toNat_add_small _ _ (by omega)]; omega))
    obtain ⟨c1, hc1⟩ : ∃ x : Core,
        x = core.setReg .rax (core.memory.read64 ((CB.atIdx .r8 16 .r9 .eight).eval core)) :=
      ⟨_, rfl⟩
    rw [← hc1] at e2
    have h1reg : ∀ reg, reg ≠ .rax → c1.readReg reg = core.readReg reg := by
      intro reg hr; rw [hc1]; cases reg <;> first | exact absurd rfl hr | rfl
    have h1mem : c1.memory = core.memory := by rw [hc1]; rfl
    have hax1 : c1.readReg .rax = core.memory.read64 (w + UInt64.ofNat (24 + 8 * r)) := by
      rw [hc1]; show core.memory.read64 ((CB.atIdx .r8 16 .r9 .eight).eval core) = _; rw [hev]
    by_cases hz : c1.readReg .rax = 0
    · obtain ⟨f3, e3⟩ := rs_ifNz h64 (segs := segs) hb1 (j := 1)
        (by rw [k1b]; rfl) (by rw [k1b]) c1 f1 (taken := false) (by rw [hz]; rfl)
      obtain ⟨f4, e4⟩ := safe_alu h64 (segs := segs) hb2 (j := 0)
        (by rw [k2b]; rfl) c1 f3
      obtain ⟨c2, hc2⟩ : ∃ x : Core, x = c1.writeReg .w64 .r9
        (AluOp.sub.eval (c1.readReg .r9) (signExtend32 (UInt32.ofNat 1))) := ⟨_, rfl⟩
      dsimp only [AluSource.eval] at e4; rw [← hc2] at e4
      have h2reg : ∀ reg, reg ≠ .r9 → c2.readReg reg = c1.readReg reg := by
        intro reg hr; rw [hc2]; cases reg <;> first | exact absurd rfl hr | rfl
      have h2mem : c2.memory = core.memory := by rw [hc2]; exact h1mem
      have hr9_2 : c2.readReg .r9 = UInt64.ofNat r := by
        rw [hc2]
        show c1.readReg .r9 - signExtend32 (UInt32.ofNat 1) = UInt64.ofNat r
        rw [h1reg .r9 (by decide), hr9, c_signExtend32_ofNat (by decide)]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _
            (by rw [UInt64.le_iff_toNat_le, toNat_small hr64, toNat_small (by decide)]; omega),
          toNat_small hr64, toNat_small (by decide), toNat_small (by omega)]
        omega
      have e5 := rs_jump h64 (segs := segs) hb2 (j := 1)
        (by rw [k2b]; rfl) (by rw [k2b]) c2 f4
      have hln : limbsNat core.memory w (r + 1) = limbsNat core.memory w r := by
        show limbsNat core.memory w r +
            (core.memory.read64 (w + UInt64.ofNat (24 + 8 * r))).toNat * 2 ^ (64 * r) =
          limbsNat core.memory w r
        rw [← hax1, hz, show (0 : Word).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
      have h2keep : ∀ reg, reg ≠ .rax → reg ≠ .r9 → c2.readReg reg = core.readReg reg :=
        fun reg h1 h2 => (h2reg reg h2).trans (h1reg reg h1)
      rcases ih (core := c2) (fl := f4) (by omega)
          ((h2keep .r8 (by decide) (by decide)).trans hr8) hr9_2 with
        ⟨m', c', fl', hrest, h0, hm', hdx', hbx', hsi', hsp'⟩ |
        ⟨m', r', c', fl', hrest, h1', hle', hpos', heq', hm', hr8', hr9', hr10', hdx',
          hbx', hsi', hsp'⟩
      · exact .inl ⟨_, c', fl', (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5)))) ⟫ hrest,
          by rw [hln, ← h2mem]; exact h0, hm'.trans (congrArg Memory.bytes h2mem),
          hdx'.trans (h2keep .rdx (by decide) (by decide)),
          hbx'.trans (h2keep .rbx (by decide) (by decide)),
          hsi'.trans (h2keep .rsi (by decide) (by decide)),
          hsp'.trans (h2keep .rsp (by decide) (by decide))⟩
      · exact .inr ⟨_, r', c', fl', (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5)))) ⟫ hrest,
          h1', by omega, by rw [← h2mem]; exact hpos',
          by rw [hln, ← h2mem]; exact heq', hm'.trans (congrArg Memory.bytes h2mem),
          hr8', hr9',
          hr10'.trans (h2keep .r10 (by decide) (by decide)),
          hdx'.trans (h2keep .rdx (by decide) (by decide)),
          hbx'.trans (h2keep .rbx (by decide) (by decide)),
          hsi'.trans (h2keep .rsi (by decide) (by decide)),
          hsp'.trans (h2keep .rsp (by decide) (by decide))⟩
    · obtain ⟨f3, e3⟩ := rs_ifNz h64 (segs := segs) hb1 (j := 1)
        (by rw [k1b]; rfl) (by rw [k1b]) c1 f1 (taken := true) (by simpa using hz)
      have hpos : 1 ≤ limbsNat core.memory w (r + 1) :=
        limbsNat_pos_of_top (by omega) (by
          rw [Nat.add_sub_cancel, ← hax1]
          intro h0; exact hz (UInt64.toNat_inj.mp h0))
      exact .inr ⟨_, r + 1, c1, f3, e1 ⟫ (e2 ⟫ e3), by omega, Nat.le_refl _, hpos, rfl,
        congrArg Memory.bytes h1mem,
        (h1reg .r8 (by decide)).trans hr8,
        (h1reg .r9 (by decide)).trans hr9,
        h1reg .r10 (by decide), h1reg .rdx (by decide), h1reg .rbx (by decide),
        h1reg .rsi (by decide), h1reg .rsp (by decide)⟩

end BigRenderDiv
end GenericRenderDiv

end IxCC.Exe.Cells
