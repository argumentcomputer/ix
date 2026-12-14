import IxCC.Cfg.Rc.Proof.Array.CellsCoerce
import IxCC.BigNat.Proof.Basic

/-! # Comparisons of naturals in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A comparison `natBeq`/`natBle`/`natBlt` lowered to a machine compare (`Rt.Lower.compareOf`) on
the raw words of its operands decides as the model does when both naturals are below `2^64`.
What a word `NatRep` relates to a natural gives for such a compare: an immediate's shifted word
is the natural, a cell of one limb holds the natural as its limb, and a cell of two or more limbs
holds a natural from `2^64` on (cells are canonical: `BigNat.WF`), against which a comparison
with a raw word is a constant of the operation and of the side the cell is on. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-- A natural's cell has a limb. -/
theorem NatCellView.length_pos {mem : Memory} {w : Word} {limbs : List Word} {n : Nat}
    (h : NatCellView mem w limbs n) : 0 < limbs.length := by
  cases limbs with
  | nil =>
    have hv := h.val
    have hge := h.ge
    simp [BigNat.toNat] at hv
    unfold Own.natCellMin at hge
    omega
  | cons _ _ => simp

/-- A natural's cell of two or more limbs holds a natural from `2^64` on. -/
theorem NatCellView.big {mem : Memory} {w : Word} {limbs : List Word} {n : Nat}
    (h : NatCellView mem w limbs n) (hl : 2 ≤ limbs.length) : 2 ^ 64 ≤ n := by
  have htop := BigNat.toNat_ge_top limbs.toArray h.wf (by simp; omega)
  rw [h.val, List.size_toArray] at htop
  have hpow : 2 ^ 64 ≤ (2 ^ 64) ^ (limbs.length - 1) := by
    calc 2 ^ 64 = (2 ^ 64) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (2 ^ 64) ^ (limbs.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- A natural's cell holds a natural below `2^64` exactly when it has one limb. -/
theorem NatCellView.lt_iff {mem : Memory} {w : Word} {limbs : List Word} {n : Nat}
    (h : NatCellView mem w limbs n) : n < 2 ^ 64 ↔ limbs.length = 1 := by
  constructor
  · intro hn
    obtain ⟨l, rfl, -⟩ := h.one_limb hn
    rfl
  · intro hl
    match limbs, hl, h with
    | [_], _, h => exact h.lt_of_one

/-- The word of a natural below `2^63` shifted right once is the natural. -/
theorem NatRep.imm_word {mem : Memory} {n : Nat} {w : Word} (h : NatRep mem n w)
    (hn : n < 2 ^ 63) : (w >>> 1).toNat = n := by
  rcases h with ⟨_, rfl⟩ | ⟨hge, _⟩
  · exact untag_toNat (natWord_of_lt hn)
  · omega

/-- The word of a natural from `2^63` on is the address of a cell of the natural: below `2^64` a
cell of one limb holding it, from `2^64` on a cell of two or more limbs. -/
theorem NatRep.cell {mem : Memory} {n : Nat} {w : Word} (h : NatRep mem n w)
    (hn : 2 ^ 63 ≤ n) :
    (n < 2 ^ 64 → ∃ l, NatCellView mem w [l] n ∧ l.toNat = n) ∧
    (2 ^ 64 ≤ n → ∃ limbs, NatCellView mem w limbs n ∧ 2 ≤ limbs.length) := by
  rcases h with ⟨hlt, _⟩ | ⟨_, limbs, hv⟩
  · omega
  · refine ⟨fun hlt => ?_, fun hge => ⟨limbs, hv, ?_⟩⟩
    · obtain ⟨l, rfl, hl⟩ := hv.one_limb hlt
      exact ⟨l, hv, hl⟩
    · have hpos := hv.length_pos
      rcases Nat.lt_or_ge limbs.length 2 with h2 | h2
      · have := hv.lt_iff.mpr (by omega)
        omega
      · exact h2

/-- **The machine compare of a comparison** (`Rt.Lower.compareOf op = some c`) on two words
decides as the model does on their naturals. -/
theorem compareOf_sem {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c)
    (a b : Word) : op.sem [a.toNat, b.toNat] = some (.bool (c.holds .w64 a b)) := by
  cases op <;> simp only [Rt.Lower.compareOf, reduceCtorEq, Option.some.injEq] at hc <;> subst hc
  · by_cases h : a = b
    · subst h
      simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds,
        X86.Encode.truncate64]
    · have h' : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
      simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds,
        X86.Encode.truncate64]
      rw [beq_false_of_ne h', beq_false_of_ne h]
  · simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.Cond.holds,
      X86.Encode.truncate64, UInt64.le_iff_toNat_le]
  · simp [Lam.Prim.sem, Lir.Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt]

/-- **A comparison on naturals below `2^64`** read raw (`UInt64.ofNat`): the machine compare
decides as the model does. -/
theorem compareOf_sem_ofNat {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c)
    {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    op.sem [m, n] = some (.bool (c.holds .w64 (UInt64.ofNat m) (UInt64.ofNat n))) := by
  have h := compareOf_sem hc (UInt64.ofNat m) (UInt64.ofNat n)
  rwa [toNat_ofNat_lt hm, toNat_ofNat_lt hn] at h

/-- **The raw select of a comparison** (`.select c .w64 la lb (.imm t) (.imm e)`, the code a
comparison read raw assigns) on operands evaluating to the raw words of naturals below `2^64`
yields `t` when the model's comparison holds and `e` otherwise. -/
theorem compare_select_eval {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c)
    {ρ : Lir.Env} {mem : Memory} {ctx : Word} {la lb : Lir.Arg} {m n : Nat} {t e : Word}
    (ha : la.eval ρ = some (UInt64.ofNat m)) (hb : lb.eval ρ = some (UInt64.ofNat n))
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    ∃ r, op.sem [m, n] = some (.bool r) ∧
      (Lir.Rhs.select c .w64 la lb (.imm t) (.imm e)).eval ρ mem ctx =
        some (if r then t else e) := by
  refine ⟨_, compareOf_sem_ofNat hc hm hn, ?_⟩
  rw [Lir.Rhs.eval, ha, hb]
  rfl

/-- **A comparison with a natural from `2^64` on, on the right** against one below `2^64`: false
for `natBeq`, true for `natBle` and `natBlt`. -/
theorem compare_big_right {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c)
    {m n : Nat} (hm : m < 2 ^ 64) (hn : 2 ^ 64 ≤ n) :
    op.sem [m, n] = some (.bool (op != .natBeq)) := by
  have hlt : m < n := by omega
  have hle : m ≤ n := by omega
  have hne : m ≠ n := by omega
  cases op <;> simp only [Rt.Lower.compareOf, reduceCtorEq] at hc <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, hlt, hle, hne]

/-- **A comparison with a natural from `2^64` on, on the left** against one below `2^64`: false
for `natBeq`, `natBle` and `natBlt`. -/
theorem compare_big_left {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c)
    {m n : Nat} (hm : m < 2 ^ 64) (hn : 2 ^ 64 ≤ n) :
    op.sem [n, m] = some (.bool false) := by
  have hlt : ¬ n < m := by omega
  have hle : ¬ n ≤ m := by omega
  have hne : n ≠ m := by omega
  cases op <;> simp only [Rt.Lower.compareOf, reduceCtorEq] at hc <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, hlt, hle, hne]

end IxCC.Cfg.Rc.Proof.Array.Cells
