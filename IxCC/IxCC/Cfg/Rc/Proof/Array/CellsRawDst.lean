import IxCC.Cfg.Rc.Proof.Array.CellsCoerceLow

/-! # A `Nat` primitive with a raw destination (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.instrRaw` lowers a `Nat` primitive whose destination `x` the layout keeps raw at
width `w` (and that is not lowered on raw words directly) as the tagged primitive into a fresh
register `t`, then `x := untagW w t failHere`. The layout bounds the natural of a raw register
below `2^w`, so the untagging reaches its join: below width 64 the result is an immediate, at
width 64 an immediate or a cell of one limb. This file splits the run at the primitive and
executes the untagging tail. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- The tail of a `Nat` primitive with a raw destination `x` of width `w`: the tagged result in
`t` untagged into `x`. -/
def rawDstTail (w : Src.Width) (x t : VReg) : M Unit := do
  assign x (.arg (← Rt.NatCells.untagW w t Rt.NatCells.failHere))

/-- The raw-destination code of `instrRaw` is a fresh register `t = st.fresh`, the tagged
primitive into `t`, then `rawDstTail`. -/
theorem rawDst_split {f : Fir.FunId} {T : Tables} {Sl : Rt.NatCells.NatSlow} {x : VReg}
    {w : Src.Width} {op : Lam.Prim} {las : List Lir.Arg} {ks : List Bool} {st st' : St}
    (hrun : (do
        let t ← freshReg
        Rt.NatCells.primCells f T Sl Rt.NatCells.failHere t op las ks
        assign x (.arg (← Rt.NatCells.untagW w t Rt.NatCells.failHere))).run st = .ok ((), st')) :
    ∃ s₂, (Rt.NatCells.primCells f T Sl Rt.NatCells.failHere st.fresh op las ks).run
        { st with fresh := st.fresh + 1 } = .ok ((), s₂) ∧
      (rawDstTail w x st.fresh).run s₂ = .ok ((), st') := by
  obtain ⟨t, s₁, h1, h2⟩ := run_bind hrun
  simp only [freshReg, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨u, s₂, h3, h4⟩ := run_bind h2
  exact ⟨s₂, h3, h4⟩

theorem mono_untagW (w : Src.Width) (t : VReg) :
    Mono (Rt.NatCells.untagW w t Rt.NatCells.failHere) := by
  by_cases hw : w = .w64
  · subst hw; exact mono_untagW_w64_fail t
  · have : (w != .w64) = true := by simpa using hw
    simp only [Rt.NatCells.untagW, this, ↓reduceIte, bin, temp, assign]
    exact Mono.bind' Mono.freshReg' fun _ => Mono.bind' (Mono.emit' _) fun _ => Mono.pure' _

/-- **The raw-destination tail** (`rawDstTail w x t`): on the word of a natural `n` in `t`, with
`n` below the width's bound (the layout's promise for the raw register `x`), the run reaches its
end with `x` holding the raw word of `n`, with no clock step, the memory unchanged and every
register below `st.fresh` other than `x` kept. -/
theorem rawDst_tail_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {w : Src.Width} {x t : VReg} {st st' : St}
    (hrun : (rawDstTail w x t).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (htf : t < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) (hn : n < w.size) :
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (UInt64.ofNat n) ∧ ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? := by
  unfold rawDstTail at hrun
  obtain ⟨ra, s₁, h1, h2⟩ := run_bind hrun
  rw [assign_run] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  have hC1 : Ext C s₁ := (grows_acc (st := s₁) [.assign x (.arg ra)] s₁.fresh
    (Nat.le_refl _)).ext hC
  obtain ⟨-, -, ho1⟩ := mono_untagW w t h1 hl ho
  have hu : ∃ ρ1 u,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + s₁.cur) s₁.acc.length ρ1 rest) ∧
      (∀ y, y < st.fresh → ρ1[y]? = ρl[y]?) ∧ ra.eval ρ1 = some u ∧ u.toNat = n := by
    by_cases hw : w = .w64
    · subst hw
      obtain ⟨ρ1, u, hs, hk, he, hun, -⟩ :=
        (untagW_w64_star (ctx := ctx) (rest := rest) hF hH h1 hC1 hl htf ht hrep).1
          (by simpa [Src.Width.size, Src.Width.bits] using hn)
      exact ⟨ρ1, u, hs, hk, he, hun⟩
    · obtain ⟨ρ1, u, hs, hk, he, hun, -⟩ :=
        untagW_narrow_star (ctx := ctx) (rest := rest) hF hH hw h1 hC1 ho ht hrep hn
      exact ⟨ρ1, u, hs, hk, he, hun⟩
  obtain ⟨ρ1, u, hs1, hk1, he1, hun⟩ := hu
  have hx : Lir.execList ρ1 mem ctx [.assign x (.arg ra)] = some (ρ1.insert x u, mem) := by
    simp [lir_eval, he1]
  have hs2 := straight_star (rest := rest) (ss := [.assign x (.arg ra)]) (f' := s₁.fresh)
    hF hH hC ho1 (by simp [Lir.Stmt.isCall]) hx
  refine ⟨ρ1.insert x u, hs1.trans (by simpa using hs2), ?_, fun y hy hyx => ?_⟩
  · rw [Lir.env_insert_self, ← hun, UInt64.ofNat_toNat]
  · rw [Lir.env_insert_ne _ _ (Ne.symm hyx), hk1 y hy]

end IxCC.Cfg.Rc.Proof.Array.Cells
