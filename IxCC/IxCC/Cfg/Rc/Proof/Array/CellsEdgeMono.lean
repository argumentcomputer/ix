import IxCC.Cfg.Rc.Proof.Array.CellsCompareRaw

/-! # The edges of the cell lowering only add blocks above the open one (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.edgeRaw` lowers an edge either directly (at most a cold failure block at a new label)
or through a trampoline: a new block, opened at a new label, in which the arguments are coerced
(`withCoercedArgs`) and which ends in the jump to the target; the caller's open block is then
restored. `edgeMono_cells` shows that this is `EdgeMono`: the lowering state grows, the open block
is kept as it is, and new blocks are placed only at labels allocated by the edge.

The invariant is `Fwd`: a run keeps the labels' bounds, never moves the open block below the
labels it started with, and changes no block below its starting `next` other than the open one.
It is closed under `bind`, and every action the coercions use has it. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- A run of `act` keeps the labels' bounds, grows `next` and `fresh`, leaves the open block where
it was or opens one at a label it allocated, and changes no block below its starting `next` other
than the open one. -/
def Fwd {α : Type} (act : M α) : Prop :=
  ∀ ⦃st : St⦄ ⦃a : α⦄ ⦃st' : St⦄, act.run st = .ok (a, st') → Labels st →
    Labels st' ∧ st.next ≤ st'.next ∧ st.fresh ≤ st'.fresh ∧
      (st'.cur = st.cur ∨ st.next ≤ st'.cur) ∧
      ∀ j, j < st.next → j ≠ st.cur → st'.done.get? j = st.done.get? j

namespace Fwd

theorem pure' {α : Type} (a : α) : Fwd (pure a : M α) := by
  intro st b st' h hl
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨hl, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ _ _ => rfl⟩

theorem bind' {α β : Type} {a : M α} {g : α → M β} (ha : Fwd a) (hg : ∀ x, Fwd (g x)) :
    Fwd (a >>= g) := by
  intro st b st' h hl
  obtain ⟨x, s1, h1, h2⟩ := run_bind h
  obtain ⟨hl1, hn1, hf1, hc1, hd1⟩ := ha h1 hl
  obtain ⟨hl2, hn2, hf2, hc2, hd2⟩ := hg x h2 hl1
  refine ⟨hl2, Nat.le_trans hn1 hn2, Nat.le_trans hf1 hf2, ?_, ?_⟩
  · rcases hc2 with h2 | h2
    · rcases hc1 with h1 | h1
      · exact .inl (h2.trans h1)
      · exact .inr (h2 ▸ h1)
    · exact .inr (Nat.le_trans hn1 h2)
  · intro j hj hjc
    have hjc1 : j ≠ s1.cur := by
      rcases hc1 with h1 | h1
      · rw [h1]; exact hjc
      · omega
    rw [hd2 j (Nat.lt_of_lt_of_le hj hn1) hjc1, hd1 j hj hjc]

theorem emit' (s : Lir.Stmt) : Fwd (emit s) := by
  intro st a st' h hl
  rw [emit_run] at h
  cases h
  exact ⟨⟨hl.cur, hl.done⟩, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ _ _ => rfl⟩

theorem freshReg' : Fwd freshReg := by
  intro st a st' h hl
  have : freshReg.run st = .ok (st.fresh, { st with fresh := st.fresh + 1 }) := rfl
  rw [this] at h
  cases h
  exact ⟨⟨hl.cur, hl.done⟩, Nat.le_refl _, Nat.le_succ _, .inl rfl, fun _ _ _ => rfl⟩

theorem newLabel' : Fwd newLabel := by
  intro st a st' h hl
  rw [newLabel_run] at h
  cases h
  refine ⟨⟨Nat.lt_succ_of_lt hl.cur, fun hj => Nat.lt_succ_of_lt (hl.done hj)⟩, Nat.le_succ _,
    Nat.le_refl _, .inl rfl, fun _ _ _ => rfl⟩

theorem close' (t : PTerm) : Fwd (close t) := by
  intro st a st' h hl
  rw [close_run] at h
  cases h
  refine ⟨⟨hl.cur, ?_⟩, Nat.le_refl _, Nat.le_refl _, .inl rfl, ?_⟩
  · intro j b hj
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i e; subst e; exact hl.cur
    · exact hl.done hj
  · intro j _ hjc
    simp only [NatMap.get?_insert, ite_eq_right hjc]

theorem coldBlock' (t : PTerm) : Fwd (coldBlock t) := by
  intro st a st' h hl
  rw [coldBlock_run] at h
  cases h
  refine ⟨⟨Nat.lt_succ_of_lt hl.cur, ?_⟩, Nat.le_succ _, Nat.le_refl _, .inl rfl, ?_⟩
  · intro j b hj
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i e; subst e; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hl.done hj)
  · intro j hj _
    simp only [NatMap.get?_insert, ite_eq_right (Nat.ne_of_lt hj)]

theorem check' (r : Sem.Resource) (mk : PEdge → PEdge → PTerm) : Fwd (IxCC.Rt.Lower.check r mk) := by
  intro st a st' h hl
  rw [check_run] at h
  cases h
  have hcur := hl.cur
  refine ⟨⟨by simp only [checkSt]; omega, ?_⟩, by simp only [checkSt]; omega, Nat.le_refl _,
    .inr (by simp only [checkSt]; omega), ?_⟩
  · intro j b hj
    simp only [checkSt, NatMap.get?_insert] at hj ⊢
    split at hj
    · omega
    split at hj
    · omega
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · intro j hj hjc
    simp only [checkSt, NatMap.get?_insert]
    rw [ite_eq_right hjc, ite_eq_right (by omega)]

theorem throw' {α : Type} (e : Error) : Fwd (throw e : M α) := by
  intro st a st' h
  exact absurd (by rw [h]; rfl) (throw_not_ok e st)

theorem lift' {α : Type} (x : Except Error α) : Fwd (StateT.lift x : M α) := by
  intro st a st' h hl
  cases x with
  | error e => simp [StateT.lift, StateT.run, bind, Except.bind] at h
  | ok v =>
    simp only [StateT.lift, StateT.run, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hl, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ _ _ => rfl⟩

theorem forM' {α : Type} {g : α → M PUnit} (h : ∀ x, Fwd (g x)) :
    ∀ (l : List α), Fwd (l.forM g)
  | [] => pure' _
  | x :: xs => by
    show Fwd (g x >>= fun _ => xs.forM g)
    exact bind' (h x) fun _ => forM' h xs

end Fwd

/-- Prove `Fwd` of a lowering action built from `Fwd` pieces. -/
macro "fwd" : tactic =>
  `(tactic| repeat (first
    | with_reducible exact Fwd.pure' _
    | with_reducible exact Fwd.emit' _
    | with_reducible exact Fwd.freshReg'
    | with_reducible exact Fwd.newLabel'
    | with_reducible exact Fwd.close' _
    | with_reducible exact Fwd.coldBlock' _
    | with_reducible exact Fwd.check' _ _
    | with_reducible exact Fwd.throw' _
    | with_reducible exact Fwd.lift' _
    | exact Fwd.lift' _
    | with_reducible apply Fwd.bind'
    | with_reducible intro _
    | split
    | unfold assign
    | unfold temp
    | unfold bin))

/-- `untagW .w64 t failHere` has `Fwd`. -/
theorem fwd_untagW_w64_fail (t : VReg) :
    Fwd (Rt.NatCells.untagW .w64 t Rt.NatCells.failHere) := by
  intro st r st' h hl
  have h' : (Rt.NatCells.untagW .w64 t (coldBlock (.fail .natOverflow))).run st = .ok (r, st') := h
  rw [untagW_w64_run] at h'
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  obtain ⟨-, rfl⟩ := h'
  have hcur := hl.cur
  refine ⟨⟨by simp only [untagSt]; omega, ?_⟩, by simp only [untagSt]; omega,
    Nat.le_add_right _ 4, .inr (by simp only [untagSt]; omega), ?_⟩
  · intro j b hj
    simp only [untagSt, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · intro j hj hjc
    simp only [untagSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right hjc, ite_eq_right (by omega)]

theorem fwd_untagW (w : Src.Width) (t : VReg) :
    Fwd (Rt.NatCells.untagW w t Rt.NatCells.failHere) := by
  by_cases hw : w = .w64
  · subst hw; exact fwd_untagW_w64_fail t
  · have : (w != .w64) = true := by simpa using hw
    simp only [Rt.NatCells.untagW, this, ↓reduceIte]
    fwd

theorem fwd_toRaw_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Fwd (Rt.NatCells.toRaw f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRaw]
    split
    · exact Fwd.bind' (fwd_untagW_w64_fail y) fun _ => Fwd.pure' _
    · simp only [LowerRaw.toRaw]
      fwd
  | lit l =>
    cases l with
    | nat n => simp only [Rt.NatCells.toRaw, LowerRaw.toRaw]; fwd
    | str s => simp only [Rt.NatCells.toRaw, LowerRaw.toRaw]; fwd
  | erased => simp only [Rt.NatCells.toRaw, LowerRaw.toRaw]; fwd

theorem fwd_checked64 (x : VReg) (r : Lir.Arg) : Fwd (checked64 x r) := by
  unfold checked64
  fwd

theorem fwd_toTagged_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Fwd (Rt.NatCells.toTagged f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toTagged, LowerRaw.toTagged]
    split
    · fwd
    · exact Fwd.bind' Fwd.freshReg' fun t =>
        Fwd.bind' (fwd_checked64 t (.v y)) fun _ => Fwd.pure' _
    · fwd
  | lit l =>
    cases l with
    | nat n =>
      simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells]
      split
      · fwd
      · exact Fwd.bind' Fwd.freshReg' fun c =>
          Fwd.bind' (Fwd.forM' (fun s => Fwd.emit' s) _) fun _ => Fwd.pure' _
      · fwd
    | str s => simp only [Rt.NatCells.toTagged, LowerRaw.toTagged]; fwd
  | erased => simp only [Rt.NatCells.toTagged, LowerRaw.toTagged]; fwd

theorem fwd_coerceArgs (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg), Fwd (Rt.NatCells.coerceArgs f R ws as)
  | _, [] => Fwd.pure' _
  | ws, a :: as => by
    simp only [Rt.NatCells.coerceArgs]
    refine Fwd.bind' ?_ fun o => ?_
    · simp only [Rt.NatCells.coerceAt]
      split
      · exact fwd_toRaw_cells f R a
      · exact fwd_toTagged_cells f R a
    cases o with
    | none => exact Fwd.pure' _
    | some la =>
      refine Fwd.bind' (fwd_coerceArgs f R ws.tail as) fun o' => ?_
      cases o' with
      | none => exact Fwd.pure' _
      | some las => exact Fwd.pure' _

theorem fwd_withCoercedArgs (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (ws : List (Option Src.Width)) (as : List Fir.Arg) {k : List Lir.Arg → M Unit}
    (hk : ∀ las, Fwd (k las)) : Fwd (Rt.NatCells.withCoercedArgs f R ws as k) := by
  unfold Rt.NatCells.withCoercedArgs
  refine Fwd.bind' (fwd_coerceArgs f R ws as) fun o => ?_
  cases o with
  | none => exact Fwd.bind' (Fwd.close' _) fun _ => Fwd.pure' _
  | some las => exact Fwd.bind' (hk las) fun _ => Fwd.pure' _

/-- `edgeRaw` keeps the open block as it is (its label, parameters and statements), grows the
labels and registers, and changes no block below the `next` it started from. -/
theorem edgeRaw_keeps {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} {e : Cfg.Edge}
    {s s' : St} {r : PEdge} (h : (Rt.NatCells.edgeRaw f R src e).run s = .ok (r, s'))
    (hl : Labels s) :
    Labels s' ∧ s.next ≤ s'.next ∧ s.fresh ≤ s'.fresh ∧ s'.cur = s.cur ∧ s'.acc = s.acc ∧
      s'.params = s.params ∧ ∀ j, j < s.next → s'.done.get? j = s.done.get? j := by
  simp only [Rt.NatCells.edgeRaw] at h
  split at h
  case isFalse =>
    obtain ⟨u, s1, h1, -⟩ := run_bind h
    exact absurd (by rw [h1]; rfl) (throw_not_ok _ s)
  split at h
  · simp only [LowerRaw.edgeDirect] at h
    split at h
    case isFalse => contradiction
    obtain ⟨o, s1, h1, h2⟩ := run_bind h
    obtain ⟨-, hn1, hf1, hc1, hd1⟩ := Fwd.lift' _ h1 hl
    have hs1 : s1 = s := by
      revert h1
      generalize Lower.operandsAt _ _ _ = x
      intro h1
      cases x with
      | error e => simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, bind,
          Except.bind] at h1
      | ok v =>
        simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, bind,
          Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        exact h1.2.symm
    subst hs1
    cases o with
    | some as =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact ⟨hl, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, fun _ _ => rfl⟩
    | none =>
      obtain ⟨l, s2, h3, h4⟩ := run_bind h2
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h4
      obtain ⟨-, rfl⟩ := h4
      obtain ⟨hl2, hn2, hf2, -, hd2⟩ := Fwd.coldBlock' _ h3 hl
      rw [coldBlock_run] at h3
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨-, rfl⟩ := h3
      refine ⟨hl2, hn2, hf2, rfl, rfl, rfl, fun j hj => ?_⟩
      simp only [NatMap.get?_insert, ite_eq_right (Nat.ne_of_lt hj)]
  · obtain ⟨sv, s1, h1, h2⟩ := run_bind h
    have hg : (get : M St).run s = .ok (s, s) := rfl
    rw [hg] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨tr, s2, h3, h4⟩ := run_bind h2
    rw [newLabel_run] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨u, s3, h5, h6⟩ := run_bind h4
    rw [openAt_run] at h5
    simp only [Except.ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨-, rfl⟩ := h5
    obtain ⟨okb, s4, h7, h8⟩ := run_bind h6
    obtain ⟨u', s5, h9, h10⟩ := run_bind h8
    have hm : (modify (fun st : St => { st with cur := s.cur, params := s.params, acc := s.acc }) :
        M Unit).run s4 = .ok ((), { s4 with cur := s.cur, params := s.params, acc := s.acc }) := rfl
    rw [hm] at h9
    simp only [Except.ok.injEq, Prod.mk.injEq] at h9
    obtain ⟨-, rfl⟩ := h9
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h10
    obtain ⟨-, rfl⟩ := h10
    have hl3 : Labels { s with next := s.next + 1, cur := s.next, params := [], acc := [] } :=
      ⟨Nat.lt_succ_self _, fun hj => Nat.lt_succ_of_lt (hl.done hj)⟩
    obtain ⟨hl4, hn4, hf4, -, hd4⟩ := fwd_withCoercedArgs f R _ _
      (fun las => Fwd.close' _) h7 hl3
    have hcur := hl.cur
    have hn4' : s.next + 1 ≤ s4.next := hn4
    refine ⟨⟨Nat.lt_of_lt_of_le hcur (Nat.le_of_succ_le hn4'), hl4.done⟩,
      Nat.le_of_succ_le hn4', hf4, rfl, rfl, rfl, fun j hj => ?_⟩
    exact hd4 j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)

/-- **The cells edges are `EdgeMono`.** The lowering of an optional edge by
`Rt.NatCells.edgeRaw` grows the state, keeps the open block (label, parameters, statements) and
the labels' bounds, and places blocks only at labels from the starting `next` on. -/
theorem edgeMono_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (src : Nat) :
    EdgeMono f R src := by
  intro o s s' r h hl
  cases o with
  | none =>
    simp only [Option.mapM_none, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨Grows.refl _, hl, rfl, rfl, rfl, id, fun hj => .inl hj⟩
  | some e =>
    rw [Option.mapM_some, map_eq_pure_bind] at h
    obtain ⟨pe, s1, h1, h2⟩ := run_bind h
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    obtain ⟨hl1, hn1, hf1, hc1, ha1, hp1, hd1⟩ := edgeRaw_keeps h1 hl
    have hopen : Open s → Open s1 := by
      intro ho
      show s1.done.get? s1.cur = none
      rw [hc1, hd1 _ hl.cur]
      exact ho
    refine ⟨⟨hn1, hf1, fun hj => ?_, fun ho => .inl ⟨hc1, hopen ho, hp1, by rw [ha1]; exact List.prefix_refl _⟩⟩,
      hl1, hc1, ha1, hp1, hopen, fun {j} {b} hj => ?_⟩
    · rw [hd1 _ (hl.done hj)]; exact hj
    · by_cases hjn : j < s.next
      · rw [hd1 j hjn] at hj; exact .inl hj
      · exact .inr (Nat.le_of_not_lt hjn)

end IxCC.Cfg.Rc.Proof.Array.Cells
