import IxCC.Cfg.Rc.Proof.Array.CellsPrimTagged

/-! # `primCells` with library entries grows the chunk (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A run of `Rt.NatCells.primCells` on a `Nat` primitive whose entry, `inc` and `unique` exist keeps
every finished block, leaves the join open and keeps the labels' bounds: `Grows`, `Labels` and
`Open` from its start to its end. A caller that knows the chunk `C` contains the blocks of the
state after the primitive (`Ext C`) so knows it of the state before it.

* `guarded_entry_grows`: `guarded` with an entry, for any fast leaf that is `Mono` and `Fwd`;
* `primCells_pow_grows`: `natPow`, which calls its entry directly;
* `primCells_grows`: every primitive whose semantics is defined on the operands' arity. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- **`guarded` with an entry grows the chunk** when its fast leaf is `Mono` and `Fwd`. -/
theorem guarded_entry_grows {Sl : Rt.NatCells.NatSlow} {bad : M Nat} {op : Lam.Prim}
    {as ts : List Lir.Arg} {x : VReg} {fast : Option Nat → VReg → M Unit} {st st' : St}
    (hrun : (Rt.NatCells.guarded Sl bad op as ts x fast).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st)
    {g inc uq : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hfast : ∀ slow r, Mono (fast (some slow) r) ∧ Fwd (fast (some slow) r)) :
    Grows st st' ∧ Labels st' ∧ Open st' := by
  simp only [Rt.NatCells.guarded, hg] at hrun
  obtain ⟨jn, s1, h1, h2⟩ := run_bind hrun
  rw [newLabel_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨sl, s2, h3, h4⟩ := run_bind h2
  rw [slowBlock_run Sl op as _ hg hi hu] at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨u5, s3, h5, h6⟩ := run_bind h4
  obtain ⟨r, s4, h7, h8⟩ := run_bind h6
  rw [freshReg_run] at h7
  simp only [Except.ok.injEq, Prod.mk.injEq] at h7
  obtain ⟨rfl, rfl⟩ := h7
  obtain ⟨u9, s5, h9, h10⟩ := run_bind h8
  obtain ⟨u11, s6, h11, h12⟩ := run_bind h10
  rw [close_run] at h11
  simp only [Except.ok.injEq, Prod.mk.injEq] at h11
  obtain ⟨-, rfl⟩ := h11
  rw [openAt_run] at h12
  simp only [Except.ok.injEq, Prod.mk.injEq] at h12
  obtain ⟨-, rfl⟩ := h12
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  let s2 := slowSt { st with next := st.next + 1 } inc g uq as st.next
  have hs2get : ∀ j, j ≠ st.next + 1 → s2.done.get? j = st.done.get? j := fun j hj => by
    simp only [s2, slowSt, NatMap.get?_insert, ite_eq_right hj]
  have hl2 : Labels s2 := by
    refine ⟨show st.cur < st.next + 2 by omega, fun {j} {b} hj => ?_⟩
    show j < st.next + 2
    by_cases hj1 : j = st.next + 1
    · omega
    · rw [hs2get j hj1] at hj; have := hdone hj; omega
  have ho2 : Open s2 := by
    show s2.done.get? st.cur = none
    rw [hs2get _ (by omega)]
    exact ho
  have hle2 : st.fresh ≤ s2.fresh := by
    show st.fresh ≤ st.fresh + (regOperands as).length + 2
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hg2 : Grows st s2 := {
    next := show st.next ≤ st.next + 1 + 1 by omega
    fresh := hle2
    done := fun {j} {b} hj => by
      rw [hs2get j (by have := hdone hj; omega)]
      exact hj
    cur := fun _ => .inl ⟨rfl, ho2, rfl, List.prefix_refl _⟩ }
  obtain ⟨hg3, hl3, ho3⟩ := (tagTest_mono_fwd ts (st.next + 1)).1 h5 hl2 ho2
  obtain ⟨-, hn3, -, hc3, hd3⟩ := (tagTest_mono_fwd ts (st.next + 1)).2 h5 hl2
  obtain ⟨hg4, hl4, ho4⟩ := Mono.freshReg' (rfl : freshReg.run s3 = _) hl3 ho3
  obtain ⟨hmono, hfwd⟩ := hfast (st.next + 1) s3.fresh
  obtain ⟨hg5, hl5, ho5⟩ := hmono h9 hl4 ho4
  obtain ⟨-, hn5, -, hc5, hd5⟩ := hfwd h9 hl4
  have hn3' : st.next + 2 ≤ s3.next := hn3
  have hn5' : s3.next ≤ s5.next := hn5
  have hc3' : s3.cur = st.cur ∨ st.next + 2 ≤ s3.cur := hc3
  have hc5' : s5.cur = s3.cur ∨ s3.next ≤ s5.cur := hc5
  have hg6 : Grows s5 (closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩)) := grows_close ho5 _
  have hgF : Grows (closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩))
      { closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩) with
        cur := st.next, params := [x], acc := [] } := {
    next := Nat.le_refl _
    fresh := Nat.le_refl _
    done := fun h => h
    cur := fun hop => by
      exfalso
      have : (closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩)).done.get? s5.cur = none := hop
      simp only [closeSt, NatMap.get?_insert, ↓reduceIte] at this
      cases this }
  have hs3n : s3.done.get? st.next = none := by
    rw [hd3 st.next (by show st.next < st.next + 2; omega) (by show st.next ≠ st.cur; omega),
      hs2get _ (by omega)]
    cases h : st.done.get? st.next with
    | none => rfl
    | some b => have := hdone h; omega
  have hcur5 : s5.cur ≠ st.next := by
    rcases hc5' with h | h
    · rw [h]; rcases hc3' with h' | h' <;> omega
    · omega
  have hs5n : s5.done.get? st.next = none := by
    rw [hd5 st.next (by show st.next < s3.next; omega) (by
      show st.next ≠ s3.cur; rcases hc3' with h' | h' <;> omega)]
    exact hs3n
  refine ⟨hg2.trans (hg3.trans (hg4.trans (hg5.trans (hg6.trans hgF)))), ⟨?_, ?_⟩, ?_⟩
  · show st.next < s5.next
    omega
  · intro j b hj
    show j < s5.next
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i h
      rw [h]
      exact hl5.cur
    · exact hl5.done hj
  · show (closeSt s5 _).done.get? st.next = none
    simp only [closeSt, NatMap.get?_insert, ite_eq_right (Ne.symm hcur5)]
    exact hs5n

/-- **`natPow` with an entry grows the chunk.** -/
theorem primCells_pow_grows {f : Fir.FunId} {T : Tables} {Sl : Rt.NatCells.NatSlow}
    {bad : M Nat} {x : VReg} {as : List Lir.Arg} {known : List Bool} {g inc uq : Nat}
    (hg : Sl.entry .natPow = some g) (hi : Sl.inc = some inc) (hu : Sl.unique = some uq)
    {st st' : St}
    (hrun : (Rt.NatCells.primCells f T Sl bad x .natPow as known).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ Open st' := by
  rw [primCells_pow_run hg hi hu st] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  let s2 := slowSt { st with next := st.next + 1 } inc g uq as st.next
  have hs2get : ∀ j, j ≠ st.next + 1 → s2.done.get? j = st.done.get? j := fun j hj => by
    simp only [s2, slowSt, NatMap.get?_insert, ite_eq_right hj]
  have ho2 : Open s2 := by
    show s2.done.get? st.cur = none
    rw [hs2get _ (by omega)]
    exact ho
  have hg2 : Grows st s2 := {
    next := show st.next ≤ st.next + 1 + 1 by omega
    fresh := show st.fresh ≤ st.fresh + (regOperands as).length + 2 from
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    done := fun {j} {b} hj => by
      rw [hs2get j (by have := hdone hj; omega)]
      exact hj
    cur := fun _ => .inl ⟨rfl, ho2, rfl, List.prefix_refl _⟩ }
  have hg6 : Grows s2 (closeSt s2 (.jump (loc (st.next + 1)))) := grows_close ho2 _
  have hgF : Grows (closeSt s2 (.jump (loc (st.next + 1)))) (powSt st inc g uq as x) := {
    next := Nat.le_refl _
    fresh := Nat.le_refl _
    done := fun h => h
    cur := fun hop => by
      exfalso
      have : (closeSt s2 (.jump (loc (st.next + 1)))).done.get? s2.cur = none := hop
      simp only [closeSt, NatMap.get?_insert, ↓reduceIte] at this
      cases this }
  refine ⟨hg2.trans (hg6.trans hgF), ⟨?_, ?_⟩, ?_⟩
  · show st.next < st.next + 1 + 1
    omega
  · intro j b hj
    show j < st.next + 1 + 1
    simp only [powSt, closeSt, slowSt, NatMap.get?_insert] at hj
    split at hj
    · rename_i h
      rw [h]
      omega
    · split at hj
      · rename_i h
        rw [h]
        omega
      · have := hdone hj
        omega
  · show (powSt st inc g uq as x).done.get? st.next = none
    simp only [powSt, closeSt, slowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    cases h : st.done.get? st.next with
    | none => rfl
    | some b => have := hdone h; omega

/-- **A `Nat` primitive with an entry grows the chunk**, on operands of the arity its semantics
is defined on (a comparison needs the tables' `Bool` words). -/
theorem primCells_grows {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hgcd : lp.funcs[T.natGcd]? = some Procs.natGcd)
    {Sl : Rt.NatCells.NatSlow} {bad : M Nat} {x : VReg} {op : Lam.Prim} {las : List Lir.Arg}
    {known : List Bool} {st st' : St}
    (hrun : (Rt.NatCells.primCells f T Sl bad x op las known).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) (hw : op.isWord = false)
    {g inc uq : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    {Rr : Lir.Arg → Nat → Prop} {ns : List Nat} {res : Src.PrimResult}
    (hlen : ListRel Rr las ns) (hsem : op.sem ns = some res)
    (hbools : op ∈ decLeafPrims → ∃ t e, T.bools = some (t, e)) :
    Grows st st' ∧ Labels st' ∧ Open st' := by
  by_cases hpow : op = .natPow
  · subst hpow
    exact primCells_pow_grows hg hi hu hrun hl ho
  by_cases hpred : op = .natPred
  · subst hpred
    obtain ⟨m, rfl⟩ := sem_pred hsem
    obtain ⟨a, rfl⟩ := listRel_one hlen
    obtain ⟨fast, heq, hfast⟩ := primCells_pred (lp := lp) (ctx := ctx) (fn := fn) (off := off)
      (C := C) hF hH T Sl bad x a known
    rw [heq] at hrun
    exact guarded_entry_grows hrun hl ho hg hi hu fun s r => ⟨(hfast s r).1, (hfast s r).2.1⟩
  obtain ⟨na, nb, rfl⟩ := sem_binary hw hpred hsem
  obtain ⟨a, b, rfl⟩ := listRel_two hlen
  by_cases hd : op ∈ decLeafPrims
  · obtain ⟨t, e, hte⟩ := hbools hd
    obtain ⟨fast, pre, heq, hfast, -⟩ := primCells_dec (lp := lp) (ctx := ctx) (fn := fn)
      (off := off) (C := C) hF hH hte Sl bad x hd a b known
    rw [heq] at hrun
    exact guarded_entry_grows hrun hl ho hg hi hu fun s r => ⟨(hfast s r).1, (hfast s r).2.1⟩
  · have hop : op ∈ valueLeafPrims := by
      cases op <;> simp_all [valueLeafPrims, decLeafPrims, Lam.Prim.isWord]
    obtain ⟨fast, heq, hfast⟩ := primCells_value (lp := lp) (ctx := ctx) (fn := fn)
      (off := off) (C := C) hF hH hgcd Sl bad x hop a b known
    rw [heq] at hrun
    exact guarded_entry_grows hrun hl ho hg hi hu fun s r => ⟨(hfast s r).1, (hfast s r).2.1⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
