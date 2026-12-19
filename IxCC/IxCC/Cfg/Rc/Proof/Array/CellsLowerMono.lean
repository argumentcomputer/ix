import IxCC.Cfg.Rc.Proof.Array.CellsGuarded
import IxCC.Cfg.Rc.Proof.Array.RawLower

/-! # The cell lowering only grows its chunk (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The structure of `Rt.NatCells`' lowering of a block, as `RawLower` states it for `Rt.LowerRaw`:
an instruction that continues its block keeps it open and grows the chunk (`mono_instrCells`);
one that stops closed an open state with `fail natOverflow` (`instrCells_false`); a terminator
and the rest of a block grow the chunk (`mono_termCells`, `restCells_grows`,
`mono_blockCodeCells`).

The cell lowering places blocks at labels it allocated earlier: the join of a guarded primitive
(`guarded`, `primCells` of `natPow`) and of a wide comparison (`compareWide`) is allocated before
the slow block and the fast path are lowered, and opened after them. That the join is still free
then needs more than `Mono`: `Step` adds that the open block stays or moves to a new label and
that no block below the starting `next` other than the open one changes (`Fwd`), and `MF` is the
action form, closed under `bind`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW (mono_toRaw mono_toTagged mono_deliverRaw
  mono_wordRawW mono_divModRawW)

/-! ## Steps that keep the earlier blocks -/

/-- A run from an open block: the chunk grows, a block is open at the end, the open block stays or
moves to a label at or above the starting `next`, and no block below the starting `next` other
than the open one changes. -/
structure Step (st st' : St) : Prop where
  grows : Grows st st'
  labels : Labels st'
  isOpen : Open st'
  cur : st'.cur = st.cur ∨ st.next ≤ st'.cur
  keep : ∀ j, j < st.next → j ≠ st.cur → st'.done.get? j = st.done.get? j

theorem Step.refl {st : St} (hl : Labels st) (ho : Open st) : Step st st :=
  ⟨Grows.refl _, hl, ho, .inl rfl, fun _ _ _ => rfl⟩

theorem Step.trans {s1 s2 s3 : St} (h1 : Step s1 s2) (h2 : Step s2 s3) : Step s1 s3 where
  grows := h1.grows.trans h2.grows
  labels := h2.labels
  isOpen := h2.isOpen
  cur := by
    rcases h2.cur with e | e
    · rcases h1.cur with e' | e'
      · exact .inl (e.trans e')
      · rw [e]; exact .inr e'
    · exact .inr (Nat.le_trans h1.grows.next e)
  keep := fun j hj hjc => by
    have hjc1 : j ≠ s2.cur := by
      rcases h1.cur with e | e
      · rw [e]; exact hjc
      · omega
    rw [h2.keep j (Nat.lt_of_lt_of_le hj h1.grows.next) hjc1, h1.keep j hj hjc]

/-- Every run of `act` from an open block is a `Step`. -/
def MF {α : Type} (act : M α) : Prop :=
  ∀ ⦃st : St⦄ ⦃a : α⦄ ⦃st' : St⦄, act.run st = .ok (a, st') → Labels st → Open st → Step st st'

namespace MF

theorem of {α : Type} {act : M α} (hm : Mono act) (hf : Fwd act) : MF act := by
  intro st a st' h hl ho
  obtain ⟨hg, hl', ho'⟩ := hm h hl ho
  obtain ⟨-, -, -, hc, hk⟩ := hf h hl
  exact ⟨hg, hl', ho', hc, hk⟩

theorem mono {α : Type} {act : M α} (h : MF act) : Mono act := fun _ _ _ hr hl ho =>
  have s := h hr hl ho
  ⟨s.grows, s.labels, s.isOpen⟩

theorem bind' {α β : Type} {a : M α} {g : α → M β} (ha : MF a) (hg : ∀ x, MF (g x)) :
    MF (a >>= g) := by
  intro st b st' h hl ho
  obtain ⟨x, s1, h1, h2⟩ := run_bind h
  have s := ha h1 hl ho
  exact s.trans (hg x h2 s.labels s.isOpen)

theorem pure' {α : Type} (a : α) : MF (pure a : M α) := of (Mono.pure' a) (Fwd.pure' a)

theorem emit' (s : Lir.Stmt) : MF (emit s) := of (Mono.emit' s) (Fwd.emit' s)

theorem freshReg' : MF freshReg := of Mono.freshReg' Fwd.freshReg'

theorem check' (r : Sem.Resource) (mk : PEdge → PEdge → PTerm) : MF (Lower.check r mk) :=
  of (Mono.check' r mk) (Fwd.check' r mk)

theorem throw' {α : Type} (e : Error) : MF (throw e : M α) := of (Mono.throw' e) (Fwd.throw' e)

theorem lift' {α : Type} (x : Except Error α) : MF (StateT.lift x : M α) :=
  of (Mono.lift' x) (Fwd.lift' x)

theorem newLabel' : MF newLabel := by
  intro st a st' h hl ho
  rw [newLabel_run] at h
  cases h
  exact ⟨⟨Nat.le_succ _, Nat.le_refl _, id, fun ho' => .inl ⟨rfl, ho', rfl, List.prefix_refl _⟩⟩,
    ⟨Nat.lt_succ_of_lt hl.cur, fun hj => Nat.lt_succ_of_lt (hl.done hj)⟩, ho, .inl rfl,
    fun _ _ _ => rfl⟩

end MF

/-- Placing a block at the next label (and allocating it) is a step. -/
theorem step_putNext {st : St} (hl : Labels st) (ho : Open st) (b : PBlock) (f' : Nat)
    (hf : st.fresh ≤ f') :
    Step st { st with done := st.done.insert st.next b, next := st.next + 1, fresh := f' } := by
  have hcur := hl.cur
  have hopen : Open { st with done := st.done.insert st.next b, next := st.next + 1, fresh := f' } := by
    show (st.done.insert st.next b).get? st.cur = none
    rw [NatMap.get?_insert_ne _ _ (Nat.ne_of_lt hcur)]
    exact ho
  refine ⟨⟨Nat.le_succ _, hf, fun {j bj} hj => ?_, fun _ => .inl ⟨rfl, hopen, rfl, List.prefix_refl _⟩⟩,
    ⟨Nat.lt_succ_of_lt hcur, fun {j bj} hj => ?_⟩, hopen, .inl rfl, fun j hj _ => ?_⟩
  · show (st.done.insert st.next b).get? j = some bj
    rw [NatMap.get?_insert_ne _ _ (Nat.ne_of_lt (hl.done hj))]
    exact hj
  · show j < st.next + 1
    have hj' : (st.done.insert st.next b).get? j = some bj := hj
    rw [NatMap.get?_insert] at hj'
    split at hj'
    · omega
    · exact Nat.lt_succ_of_lt (hl.done hj')
  · show (st.done.insert st.next b).get? j = st.done.get? j
    exact NatMap.get?_insert_ne _ _ (Nat.ne_of_lt hj)

theorem MF.coldBlock' (t : PTerm) : MF (coldBlock t) := by
  intro st a st' h hl ho
  rw [coldBlock_run] at h
  cases h
  exact step_putNext hl ho _ _ (Nat.le_refl _)

/-- Emitting statements (and taking registers) is a step. -/
theorem step_acc {st : St} (hl : Labels st) (ho : Open st) (ss : List Lir.Stmt) (f' : Nat)
    (hf : st.fresh ≤ f') : Step st { st with acc := ss ++ st.acc, fresh := f' } :=
  ⟨grows_acc ss f' hf, labels_acc ss f' hl, open_acc ss f' ho, .inl rfl, fun _ _ _ => rfl⟩

/-- **The join of a run that allocated it first.** From `st`, a label `st.next` allocated, then a
step from there, then the open block closed with `t` and the join opened at `st.next`: a step from
`st`. The join is still free since no step below its starting `next` places a block. -/
theorem step_join {st s : St} (hl : Labels st) (ho : Open st)
    (h : Step { st with next := st.next + 1 } s) (t : PTerm) (ps : List VReg) :
    Step st { closeSt s t with cur := st.next, params := ps, acc := [] } := by
  have hcur := hl.cur
  have hsn : st.next + 1 ≤ s.next := h.grows.next
  have hscur : s.cur ≠ st.next := by
    rcases h.cur with e | e
    · rw [e]; exact Nat.ne_of_lt hcur
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) e)
  have hget : ∀ j, j ≠ s.cur →
      ({ closeSt s t with cur := st.next, params := ps, acc := [] } : St).done.get? j =
        s.done.get? j :=
    fun j hj => NatMap.get?_insert_ne _ _ hj
  have hsopen : s.done.get? s.cur = none := h.isOpen
  have hnone : s.done.get? st.next = none := by
    have := h.keep st.next (Nat.lt_succ_self _) (Nat.ne_of_gt hcur)
    rw [this]
    cases hq : st.done.get? st.next with
    | none => rfl
    | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _)
  refine ⟨⟨Nat.le_of_succ_le hsn, h.grows.fresh, fun {j b} hj => ?_, fun _ => .inr ?_⟩,
    ⟨Nat.lt_of_succ_le hsn, fun {j b} hj => ?_⟩, ?_, .inr (Nat.le_refl _), fun j hj hjc => ?_⟩
  · have hj' : s.done.get? j = some b := h.grows.done hj
    rw [hget j (fun e => by rw [e, hsopen] at hj'; cases hj')]
    exact hj'
  · rcases h.grows.cur ho with ⟨hc, -, hp, hpre⟩ | ⟨b, hb, hp, hpre⟩
    · have hc' : s.cur = st.cur := hc
      refine ⟨{ params := s.params, body := s.acc.reverse, term := t }, ?_, hp, hpre⟩
      show (s.done.insert s.cur _).get? st.cur = _
      rw [hc', NatMap.get?_insert_self]
    · have hb' : s.done.get? st.cur = some b := hb
      refine ⟨b, ?_, hp, hpre⟩
      rw [hget st.cur (fun e => by rw [e, hsopen] at hb'; cases hb')]
      exact hb'
  · have hj' : (s.done.insert s.cur
        { params := s.params, body := s.acc.reverse, term := t }).get? j = some b := hj
    rw [NatMap.get?_insert] at hj'
    split at hj'
    · rename_i e; rw [e]; exact h.labels.cur
    · exact h.labels.done hj'
  · show ({ closeSt s t with cur := st.next, params := ps, acc := [] } : St).done.get? st.next = none
    rw [hget st.next (Ne.symm hscur)]
    exact hnone
  · have hjs : j ≠ s.cur := by
      rcases h.cur with e | e
      · rw [e]; exact hjc
      · have : st.next + 1 ≤ s.cur := e
        omega
    rw [hget j hjs]
    exact h.keep j (Nat.lt_succ_of_lt hj) hjc

/-- The run of `close t; openAt l ps`. -/
theorem closeOpen_run {t : PTerm} {l : Nat} {ps : List VReg} {s s' : St} {u : Unit}
    (h : (do close t; openAt l ps : M Unit).run s = .ok (u, s')) :
    s' = { closeSt s t with cur := l, params := ps, acc := [] } := by
  obtain ⟨_, s1, h1, h2⟩ := run_bind h
  rw [close_run] at h1
  cases h1
  rw [openAt_run] at h2
  cases h2
  rfl

/-! ## The shared expansions are steps -/

namespace MF

theorem divModVar' (x : Nat) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (a b : Lir.Arg) :
    MF (divModVar x o zero a b) := by
  intro st u st' h hl ho
  obtain ⟨hg, hl', ho'⟩ := Mono.divModVar' x o zero a b h hl ho
  have hcur := hl.cur
  cases a <;> cases b <;>
    (simp only [divModVar, newLabel, close, openAt, untag, bin, temp, freshReg, assign, emit, put,
       retag, StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
       MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
       Except.ok.injEq, Prod.mk.injEq] at h
     obtain ⟨-, rfl⟩ := h
     refine ⟨hg, hl', ho', .inr (by dsimp only; omega), fun j hj hjc => ?_⟩
     dsimp only
     repeat rw [NatMap.get?_insert_ne _ _ (by omega)])

theorem clz64Code' (x : Nat) (u : Lir.Arg) (tagged : Bool) : MF (clz64Code x u tagged) := by
  intro st v st' h hl ho
  obtain ⟨hg, hl', ho'⟩ := Mono.clz64Code' x u tagged h hl ho
  have hcur := hl.cur
  cases tagged <;>
    (simp only [clz64Code, newLabel, close, openAt, put, freshReg, retag, StateT.run, bind,
       StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
       MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq,
       Bool.false_eq_true, ↓reduceIte] at h
     obtain ⟨-, rfl⟩ := h
     refine ⟨hg, hl', ho', .inr (by dsimp only; omega), fun j hj hjc => ?_⟩
     dsimp only
     repeat rw [NatMap.get?_insert_ne _ _ (by omega)])

theorem untag' (a : Lir.Arg) : MF (untag a) := by
  cases a with
  | imm w => exact pure' _
  | v y =>
    simp only [untag]
    unfold bin temp assign
    exact bind' freshReg' fun _ => bind' (emit' _) fun _ => pure' _

theorem bin' (o : Lir.BinOp) (a b : Lir.Arg) : MF (bin o a b) := by
  unfold bin temp assign
  exact bind' freshReg' fun _ => bind' (emit' _) fun _ => pure' _

end MF

/-- Prove `MF` of a lowering action built from `MF` pieces. -/
macro "cells_mf" : tactic =>
  `(tactic| repeat (first
    | with_reducible exact MF.divModVar' _ _ _ _ _
    | with_reducible exact MF.clz64Code' _ _ _
    | with_reducible exact MF.untag' _
    | with_reducible exact MF.pure' _
    | with_reducible exact MF.emit' _
    | with_reducible exact MF.freshReg'
    | with_reducible exact MF.check' _ _
    | with_reducible exact MF.throw' _
    | with_reducible exact MF.lift' _
    | with_reducible apply MF.bind'
    | with_reducible intro _
    | split
    | unfold assign
    | unfold temp
    | unfold bin))

namespace MF

theorem divMod' (x : Nat) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (a b : Lir.Arg) :
    MF (divMod x o zero a b) := by
  unfold divMod
  cells_mf

theorem word' (f : Fir.FunId) (x : Nat) (w : Src.Width) (op : Src.WordOp) (las : List Lir.Arg) :
    MF (Lower.word f x w op las) := by
  unfold Lower.word word64 wordNarrow wordCount checked64
  repeat (first
    | with_reducible exact MF.divMod' _ _ _ _ _
    | with_reducible exact MF.clz64Code' _ _ _
    | with_reducible exact MF.untag' _
    | with_reducible exact MF.pure' _
    | with_reducible exact MF.emit' _
    | with_reducible exact MF.freshReg'
    | with_reducible exact MF.check' _ _
    | with_reducible exact MF.throw' _
    | with_reducible apply MF.bind'
    | with_reducible intro _
    | split
    | unfold assign
    | unfold temp
    | unfold bin)

theorem primitive' (f : Fir.FunId) (T : Tables) (x : Nat) (op : Lam.Prim) (las : List Lir.Arg) :
    MF (primitive f T x op las) := by
  unfold primitive
  dsimp only
  split
  all_goals first
    | with_reducible exact MF.divMod' _ _ _ _ _
    | with_reducible exact MF.word' _ _ _ _ _
    | cells_mf

theorem proj' (f : Fir.FunId) (T : Tables) (x y : Nat) (c : Key.CtorKey) (i : Nat) :
    MF (Lower.proj f T x y c i) := by
  intro st u st' h hl ho
  rcases proj_run h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact step_acc hl ho _ _ (Nat.le_refl _)
  · exact step_acc hl ho _ _ (Nat.le_refl _)

end MF

/-! ## Overflow edges sent to the slow block -/

/-- A map of the done blocks that changes at most the block at `l`, and keeps which labels hold a
block. -/
def RedirectOk (g : NatMap PBlock → Nat → NatMap PBlock) : Prop :=
  (∀ d l j, j ≠ l → (g d l).get? j = d.get? j) ∧ ∀ d l j, ((g d l).get? j).isSome = (d.get? j).isSome

theorem foldl_redirect {g : NatMap PBlock → Nat → NatMap PBlock} (hg : RedirectOk g) :
    ∀ (L : List Nat) (d : NatMap PBlock),
      (∀ j, j ∉ L → (L.foldl g d).get? j = d.get? j) ∧
      ∀ j, ((L.foldl g d).get? j).isSome = (d.get? j).isSome
  | [], d => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | l :: L, d => by
    obtain ⟨h1, h2⟩ := foldl_redirect hg L (g d l)
    refine ⟨fun j hj => ?_, fun j => ?_⟩
    · simp only [List.foldl_cons]
      rw [h1 j (fun hm => hj (List.mem_cons_of_mem _ hm))]
      exact hg.1 d l j (fun e => hj (e ▸ List.mem_cons_self))
    · simp only [List.foldl_cons]
      rw [h2 j]
      exact hg.2 d l j

theorem overflowTo_inv {slow : Nat} {m : M Unit} {s s2 : St} {u : Unit}
    (h : (Rt.NatCells.overflowTo slow m).run s = .ok (u, s2)) :
    ∃ s1 g, m.run s = .ok ((), s1) ∧ RedirectOk g ∧
      s2 = { s1 with done := (List.range' s.next (s1.next - s.next)).foldl g s1.done } := by
  unfold Rt.NatCells.overflowTo at h
  obtain ⟨x, s0, hget, h1⟩ := run_bind h
  have hg : (get : M St).run s = .ok (s, s) := rfl
  rw [hg] at hget
  cases hget
  obtain ⟨u1, s1, hm, h2⟩ := run_bind h1
  simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    MonadState.modifyGet, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  refine ⟨s1, _, hm, ?_, rfl⟩
  refine ⟨fun d l j hj => ?_, fun d l j => ?_⟩
  · dsimp only
    split
    · split
      · exact NatMap.get?_insert_ne _ _ hj
      · rfl
    · rfl
  · dsimp only
    split
    · rename_i b hb
      split
      · rw [NatMap.get?_insert]
        split
        · rename_i e; subst e; rw [hb]; rfl
        · rfl
      · rfl
    · rfl

theorem MF.overflowTo' {slow : Nat} {m : M Unit} (hm : MF m) :
    MF (Rt.NatCells.overflowTo slow m) := by
  intro st u st' h hl ho
  obtain ⟨s1, g, h1, hg, rfl⟩ := overflowTo_inv h
  have s := hm h1 hl ho
  obtain ⟨hout, hsome⟩ := foldl_redirect hg (List.range' st.next (s1.next - st.next)) s1.done
  have hlow : ∀ j, j < st.next →
      ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? j = s1.done.get? j :=
    fun j hj => hout j (fun hm' => by have := List.mem_range'_1.1 hm'; omega)
  have hnone : ∀ j, s1.done.get? j = none →
      ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? j = none := by
    intro j hj
    have := hsome j
    rw [hj] at this
    cases hq : ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? j with
    | none => rfl
    | some b => rw [hq] at this; cases this
  have hopen := hnone _ s.isOpen
  refine ⟨⟨s.grows.next, s.grows.fresh, fun {j b} hj => ?_, fun ho' => ?_⟩,
    ⟨s.labels.cur, fun {j b} hj => ?_⟩, hopen, s.cur, fun j hj hjc => ?_⟩
  · show ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? j = some b
    rw [hlow j (hl.done hj)]
    exact s.grows.done hj
  · rcases s.grows.cur ho' with ⟨hc, _, hp, hpre⟩ | ⟨b, hb, hp, hpre⟩
    · exact .inl ⟨hc, hopen, hp, hpre⟩
    · refine .inr ⟨b, ?_, hp, hpre⟩
      show ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? st.cur = some b
      rw [hlow st.cur hl.cur]
      exact hb
  · have hj' : ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? j = some b := hj
    have := hsome j
    rw [hj'] at this
    cases hq : s1.done.get? j with
    | none => rw [hq] at this; cases this
    | some b' => exact s.labels.done hq
  · show ((List.range' st.next (s1.next - st.next)).foldl g s1.done).get? j = st.done.get? j
    rw [hlow j hj]
    exact s.keep j hj hjc

/-! ## Slow blocks, guarded primitives, projections -/

theorem MF.slowBlock' (S : Rt.NatCells.NatSlow) (op : Lam.Prim) (as : List Lir.Arg) (join : Nat) :
    MF (Rt.NatCells.slowBlock S op as join) := by
  intro st l st' h hl ho
  cases hg : S.entry op with
  | none =>
    cases hi : S.inc <;> cases hu : S.unique <;>
      (simp only [Rt.NatCells.slowBlock, hg, hi, hu] at h; exact MF.coldBlock' _ h hl ho)
  | some g =>
    cases hi : S.inc with
    | none =>
      cases hu : S.unique <;>
        (simp only [Rt.NatCells.slowBlock, hg, hi, hu] at h; exact MF.coldBlock' _ h hl ho)
    | some inc =>
      cases hu : S.unique with
      | none => simp only [Rt.NatCells.slowBlock, hg, hi, hu] at h; exact MF.coldBlock' _ h hl ho
      | some uq =>
        rw [slowBlock_run S op as join hg hi hu] at h
        cases h
        refine step_putNext hl ho _ _ ?_
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem MF.tagTest' (ts : List Lir.Arg) (slow : Nat) : MF (Rt.NatCells.tagTest ts slow) :=
  MF.of (tagTest_mono_fwd ts slow).1 (tagTest_mono_fwd ts slow).2

/-- **`guarded` is a step** when its failure edge and its fast path are: with an entry, its join is
allocated first and opened last (`step_join`). -/
theorem MF.guarded' (S : Rt.NatCells.NatSlow) {bad : M Nat} (hbad : MF bad) (op : Lam.Prim)
    (as ts : List Lir.Arg) (x : VReg) {fast : Option Nat → VReg → M Unit}
    (hnone : MF (fast none x)) (hsome : ∀ slow r, MF (fast (some slow) r)) :
    MF (Rt.NatCells.guarded S bad op as ts x fast) := by
  unfold Rt.NatCells.guarded
  split
  · dsimp only
    split
    · exact MF.bind' hbad fun b => MF.bind' (MF.tagTest' ts b) fun _ => hnone
    · exact hnone
  · intro st u st' h hl ho
    obtain ⟨join, s1, h1, h2⟩ := run_bind h
    rw [newLabel_run] at h1
    cases h1
    have hl1 : Labels { st with next := st.next + 1 } :=
      ⟨Nat.lt_succ_of_lt hl.cur, fun hj => Nat.lt_succ_of_lt (hl.done hj)⟩
    have ho1 : Open { st with next := st.next + 1 } := ho
    obtain ⟨slow, s2, h3, h4⟩ := run_bind h2
    have st2 := MF.slowBlock' S op as st.next h3 hl1 ho1
    obtain ⟨_, s3, h5, h6⟩ := run_bind h4
    have st3 := MF.tagTest' ts slow h5 st2.labels st2.isOpen
    obtain ⟨r, s4, h7, h8⟩ := run_bind h6
    have st4 := MF.freshReg' h7 st3.labels st3.isOpen
    obtain ⟨_, s5, h9, h10⟩ := run_bind h8
    have st5 := hsome slow r h9 st4.labels st4.isOpen
    rw [closeOpen_run h10]
    exact step_join hl ho (((st2.trans st3).trans st4).trans st5) _ _

theorem MF.failHere' : MF Rt.NatCells.failHere := MF.coldBlock' _

theorem MF.projCells' (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x y : VReg) (c : Key.CtorKey)
    (i : Nat) : MF (Rt.NatCells.projCells f R x y c i) := by
  unfold Rt.NatCells.projCells
  split
  · exact MF.guarded' _ MF.failHere' _ _ _ _ (MF.proj' _ _ _ _ _ _)
      fun _ _ => MF.proj' _ _ _ _ _ _
  · exact MF.proj' _ _ _ _ _ _

/-- The fast path of `natAdd` with a slow edge: the carry branch to `slow`, then a new block. -/
theorem MF.addCarry' (a' b' : Lir.Arg) (r slow : Nat) :
    MF (do
      let ok ← newLabel
      close (.brOvf .addC r a' b' (loc ok) (loc slow))
      openAt ok : M Unit) := by
  intro st u st' h hl ho
  obtain ⟨ok, s1, h1, h2⟩ := run_bind h
  rw [newLabel_run] at h1
  cases h1
  rw [closeOpen_run h2]
  exact step_join hl ho (Step.refl ⟨Nat.lt_succ_of_lt hl.cur, fun hj => Nat.lt_succ_of_lt (hl.done hj)⟩ ho) _ _

theorem MF.primCells' (f : Fir.FunId) (T : Tables) (S : Rt.NatCells.NatSlow) {bad : M Nat}
    (hbad : MF bad) (x : VReg) (op : Lam.Prim) (as : List Lir.Arg) (known : List Bool) :
    MF (Rt.NatCells.primCells f T S bad x op as known) := by
  unfold Rt.NatCells.primCells
  split
  · exact MF.primitive' _ _ _ _ _
  split
  · intro st u st' h hl ho
    obtain ⟨join, s1, h1, h2⟩ := run_bind h
    rw [newLabel_run] at h1
    cases h1
    have hl1 : Labels { st with next := st.next + 1 } :=
      ⟨Nat.lt_succ_of_lt hl.cur, fun hj => Nat.lt_succ_of_lt (hl.done hj)⟩
    obtain ⟨slow, s2, h3, h4⟩ := run_bind h2
    have st2 := MF.slowBlock' S op as st.next h3 hl1 ho
    rw [closeOpen_run h4]
    exact step_join hl ho st2 _ _
  · refine MF.guarded' _ hbad _ _ _ _ ?_ fun slow r => ?_
    · dsimp only
      split
      · contradiction
      · contradiction
      · exact MF.primitive' _ _ _ _ _
    · dsimp only
      split
      · split
        · exact MF.bind' (MF.pure' _) fun p => MF.addCarry' p.1 p.2 r _
        · exact MF.bind' (MF.pure' _) fun p => MF.addCarry' p.1 p.2 r _
        · exact MF.bind' (MF.bin' _ _ _) fun _ => MF.bind' (MF.pure' _) fun p =>
            MF.addCarry' p.1 p.2 r _
      · exact MF.overflowTo' (MF.primitive' _ _ _ _ _)
      · contradiction

/-! ## The cell coercions -/

/-- `Rt.NatCells.untagW` with its failing edge to a new `fail natOverflow` block grows the chunk
and leaves a block open. -/
theorem mono_untagWCells (w : Src.Width) (t : VReg) :
    Mono (Rt.NatCells.untagW w t Rt.NatCells.failHere) := by
  by_cases hw : w = .w64
  · subst hw; exact mono_untagW_w64_fail t
  · have : (w != .w64) = true := by simpa using hw
    simp only [Rt.NatCells.untagW, this, ↓reduceIte, bin, temp, assign]
    exact Mono.bind' Mono.freshReg' fun _ => Mono.bind' (Mono.emit' _) fun _ => Mono.pure' _

/-- A step closing the open block with `t`, from `st` to a state open at a label from `st.next`
on, and changing no other block below `st.next`. -/
theorem step_of {st st' : St} (hl : Labels st) (ho : Open st) (t : PTerm)
    (hnext : st.next ≤ st'.next) (hfresh : st.fresh ≤ st'.fresh)
    (hcl : st'.done.get? st.cur =
      some { params := st.params, body := st.acc.reverse, term := t })
    (hkeep : ∀ j, j < st.next → j ≠ st.cur → st'.done.get? j = st.done.get? j)
    (hlab : ∀ {j : Nat} {b : PBlock}, st'.done.get? j = some b → j < st'.next)
    (hcur : st'.cur < st'.next) (hopen : Open st') (hnew : st.next ≤ st'.cur) : Step st st' := by
  obtain ⟨hg, hl', ho'⟩ := grows_closeOpen hl ho t hnext hfresh hcl hkeep hlab hcur hopen
  exact ⟨hg, hl', ho', .inr hnew, hkeep⟩

/-- `untagW .w64 t (pure big)` (a wide comparison operand, its cell of two or more limbs going to
`big`) is a step. -/
theorem MF.untagWTo' (t : VReg) (big : Nat) : MF (Rt.NatCells.untagW .w64 t (pure big)) := by
  intro st r st' h hl ho
  rw [untagW_w64_to_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hcur := hl.cur
  refine step_of hl ho (.br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Nat.le_add_right _ 4
  · exact Nat.le_add_right _ 4
  · simp only [untagToSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [↓reduceIte]
  · intro j hj hjc
    simp only [untagToSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right hjc]
  · intro j b hj
    simp only [untagToSt, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · show st.next + 3 < st.next + 4; omega
  · simp only [Open, untagToSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    cases hq : st.done.get? (st.next + 3) with
    | none => rfl
    | some b => have := hl.done hq; omega
  · show st.next ≤ st.next + 3; omega

theorem MF.toRaw' (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    MF (Rt.NatCells.toRaw f R a) :=
  MF.of (mono_toRaw_cells f R a) (fwd_toRaw_cells f R a)

theorem MF.toRawOr' (f : Fir.FunId) (R : Rt.NatCells.CellTables) (big : Nat) (a : Fir.Arg) :
    MF (Rt.NatCells.toRawOr f R big a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRawOr]
    split
    · exact MF.bind' (MF.untagWTo' y big) fun _ => MF.pure' _
    · exact MF.toRaw' f R _
  | lit l => simp only [Rt.NatCells.toRawOr]; exact MF.toRaw' f R _
  | erased => simp only [Rt.NatCells.toRawOr]; exact MF.toRaw' f R _

/-- The run of `untagLow t`: the tag test, the immediate and cell blocks, the join open. -/
def untagLowSt (st : St) (t : VReg) : St :=
  { done := ((st.done.insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next) }).insert st.next
        { body := [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))]
          term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 1)]⟩ }).insert (st.next + 1)
        { body := [.assign (st.fresh + 2) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
          term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 2)]⟩
          cold := true }
    cur := st.next + 2, params := [st.fresh], acc := [], next := st.next + 3,
    fresh := st.fresh + 3 }

theorem untagLow_run_eq (st : St) (t : VReg) :
    (Rt.NatCells.untagLow t).run st = .ok (.v st.fresh, untagLowSt st t) := by
  simp only [Rt.NatCells.untagLow]
  iterate 10 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

theorem MF.untagLow' (t : VReg) : MF (Rt.NatCells.untagLow t) := by
  intro st r st' h hl ho
  rw [untagLow_run_eq] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hcur := hl.cur
  refine step_of hl ho (.br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Nat.le_add_right _ 3
  · exact Nat.le_add_right _ 3
  · simp only [untagLowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [↓reduceIte]
  · intro j hj hjc
    simp only [untagLowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjc]
  · intro j b hj
    simp only [untagLowSt, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · show st.next + 2 < st.next + 3; omega
  · simp only [Open, untagLowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (st.next + 2) with
    | none => rfl
    | some b => have := hl.done hq; omega
  · show st.next ≤ st.next + 2; omega

theorem mono_toRawLowCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Mono (Rt.NatCells.toRawLow f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRawLow]
    split
    · exact Mono.bind' (MF.untagLow' y).mono fun _ => Mono.pure' _
    · exact mono_toRaw f R.toRawTables (.var y)
  | lit l =>
    cases l with
    | nat n => exact Mono.pure' _
    | str s =>
      simp only [Rt.NatCells.toRawLow]
      exact mono_toRaw f R.toRawTables _
  | erased => exact mono_toRaw f R.toRawTables .erased

theorem mono_toRawLowArgsCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ as : List Fir.Arg, Mono (Rt.NatCells.toRawLowArgs f R as)
  | [] => Mono.pure' _
  | a :: as => by
    simp only [Rt.NatCells.toRawLowArgs]
    refine Mono.bind' (mono_toRawLowCells f R a) fun o => ?_
    cases o with
    | none => exact Mono.pure' _
    | some la =>
      refine Mono.bind' (mono_toRawLowArgsCells f R as) fun o' => ?_
      cases o' with
      | none => exact Mono.pure' _
      | some las => exact Mono.pure' _

/-- The run of `checked64Cells (some alloc) x r`: the range test, the cold leaf-cell block and the
retag block, both jumping to the join, which is open with parameter `x`. -/
def checked64CellsSt (st : St) (alloc : Nat) (x : VReg) (r : Lir.Arg) : St :=
  { done := ((st.done.insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .ugt r (.imm 0x7fffffffffffffff) (loc (st.next + 1)) (loc st.next) }).insert
        (st.next + 1)
        { body := Rt.NatCells.leafCountedStmts alloc st.fresh [r]
          term := .jump ⟨.loc (st.next + 2), [.v st.fresh]⟩, cold := true }).insert st.next
        { params := [], body := [.assign (st.fresh + 1) (retag r)]
          term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 1)]⟩ }
    cur := st.next + 2, params := [x], acc := [], next := st.next + 3, fresh := st.fresh + 2 }

theorem checked64Cells_run_eq (st : St) (alloc : Nat) (x : VReg) (r : Lir.Arg) :
    (Rt.NatCells.checked64Cells (some alloc) x r).run st =
      .ok ((), checked64CellsSt st alloc x r) := by
  simp only [Rt.NatCells.checked64Cells]
  iterate 9 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

theorem MF.checked64Cells' (alloc? : Option Nat) (x : VReg) (r : Lir.Arg) :
    MF (Rt.NatCells.checked64Cells alloc? x r) := by
  cases alloc? with
  | none =>
    simp only [Rt.NatCells.checked64Cells]
    unfold checked64
    cells_mf
  | some alloc =>
    intro st u st' h hl ho
    rw [checked64Cells_run_eq] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hcur := hl.cur
    refine step_of hl ho
      (.br .ugt r (.imm 0x7fffffffffffffff) (loc (st.next + 1)) (loc st.next))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Nat.le_add_right _ 3
    · exact Nat.le_add_right _ 2
    · simp only [checked64CellsSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [↓reduceIte]
    · intro j hj hjc
      simp only [checked64CellsSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjc]
    · intro j b hj
      simp only [checked64CellsSt, NatMap.get?_insert] at hj ⊢
      repeat (split at hj; · omega)
      exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
    · show st.next + 2 < st.next + 3; omega
    · simp only [Open, checked64CellsSt, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      cases hq : st.done.get? (st.next + 2) with
      | none => rfl
      | some b => have := hl.done hq; omega
    · show st.next ≤ st.next + 2; omega

theorem mono_deliverCellsCells (alloc? : Option Nat) (x : VReg) (want : Option Src.Width)
    (srcW : Src.Width) (r : Lir.Arg) : Mono (Rt.NatCells.deliverCells alloc? x want srcW r) := by
  unfold Rt.NatCells.deliverCells
  split
  · exact (MF.checked64Cells' alloc? x r).mono
  · exact mono_deliverRaw x want srcW r

theorem mono_toTaggedCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Mono (Rt.NatCells.toTagged f R a) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells]
      split
      · exact Mono.pure' _
      · exact Mono.throw' _
    | str s => simp only [Rt.NatCells.toTagged]; exact mono_toTagged f R.toRawTables _
  | var y => simp only [Rt.NatCells.toTagged]; exact mono_toTagged f R.toRawTables _
  | erased => simp only [Rt.NatCells.toTagged]; exact mono_toTagged f R.toRawTables _

theorem mono_coerceArgsCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg),
      Mono (Rt.NatCells.coerceArgs f R ws as)
  | _, [] => Mono.pure' _
  | ws, a :: as => by
    simp only [Rt.NatCells.coerceArgs]
    refine Mono.bind' ?_ fun o => ?_
    · simp only [Rt.NatCells.coerceAt]
      split
      · exact mono_toRaw_cells f R a
      · exact mono_toTaggedCells f R a
    cases o with
    | none => exact Mono.pure' _
    | some la =>
      refine Mono.bind' (mono_coerceArgsCells f R ws.tail as) fun o' => ?_
      cases o' with
      | none => exact Mono.pure' _
      | some las => exact Mono.pure' _

theorem withCoercedArgs_runCells {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St} {b : Bool}
    (h : (Rt.NatCells.withCoercedArgs f R ws as k).run st = .ok (b, st')) :
    (∃ las st₁, (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, st₁) ∧
      b = true ∧ (k las).run st₁ = .ok ((), st')) ∨
    (∃ st₁, (Rt.NatCells.coerceArgs f R ws as).run st = .ok (none, st₁) ∧
      b = false ∧ st' = closeSt st₁ (.fail .natOverflow)) := by
  unfold Rt.NatCells.withCoercedArgs at h
  obtain ⟨o, st₁, hco, hrest⟩ := run_bind h
  cases o with
  | none =>
    obtain ⟨⟨⟩, st₂, hcl, hpure⟩ := run_bind hrest
    rw [close_run] at hcl
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcl
    subst hcl
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
    exact .inr ⟨st₁, hco, hpure.1.symm, hpure.2.symm⟩
  | some las =>
    obtain ⟨⟨⟩, st₂, hk, hpure⟩ := run_bind hrest
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    exact .inl ⟨las, st₁, hco, rfl, hk⟩

/-! ## Instructions -/

/-- What a run of an instruction's lowering does: it either continues its block (`true`), keeping
it open and growing the chunk, or stops (`false`) by closing an open state it grew into with
`fail natOverflow`. -/
def BM (act : M Bool) : Prop :=
  ∀ ⦃st : St⦄ ⦃b : Bool⦄ ⦃st' : St⦄, act.run st = .ok (b, st') → Labels st → Open st →
    (b = true → Grows st st' ∧ Labels st' ∧ Open st') ∧
    (b = false → ∃ s, Grows st s ∧ Labels s ∧ Open s ∧ st' = closeSt s (.fail .natOverflow))

theorem Mono.run {α : Type} {act : M α} {st st' : St} {a : α} (h : act.run st = .ok (a, st'))
    (hl : Labels st) (ho : Open st) (hm : Mono act) : Grows st st' ∧ Labels st' ∧ Open st' :=
  hm h hl ho

theorem throw_run_false {α : Type} {e : Error} {s s' : St} {a : α}
    (h : (throw e : M α).run s = .ok (a, s')) : False :=
  throw_not_ok e s (by rw [h]; rfl)

theorem bm_throw (e : Error) : BM (throw e) := fun _ _ _ h => (throw_run_false h).elim

theorem mono_coerceAtSatCells (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (want : Option Src.Width) (sat : Bool) (a : Fir.Arg) :
    Mono (Rt.NatCells.coerceAtSat f R want sat a) := by
  simp only [Rt.NatCells.coerceAtSat]
  split
  · exact mono_toRawSat_cells f R a
  · simp only [Rt.NatCells.coerceAt]
    split
    · exact mono_toRaw_cells f R a
    · exact mono_toTaggedCells f R a

theorem mono_coerceArgsSatCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ (ws : List (Option Src.Width)) (sats : List Bool) (as : List Fir.Arg),
      Mono (Rt.NatCells.coerceArgsSat f R ws sats as)
  | _, _, [] => Mono.pure' _
  | ws, sats, a :: as => by
    simp only [Rt.NatCells.coerceArgsSat]
    refine Mono.bind' (mono_coerceAtSatCells f R (ws.headD none) (sats.headD false) a) fun o => ?_
    cases o with
    | none => exact Mono.pure' _
    | some _ =>
      refine Mono.bind' (mono_coerceArgsSatCells f R ws.tail sats.tail as) fun o' => ?_
      cases o' with
      | none => exact Mono.pure' _
      | some _ => exact Mono.pure' _

theorem withCoercedArgsSat_runCells {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {sats : List Bool} {as : List Fir.Arg}
    {k : List Lir.Arg → M Unit} {st st' : St} {b : Bool}
    (h : (Rt.NatCells.withCoercedArgsSat f R ws sats as k).run st = .ok (b, st')) :
    (∃ las st₁, (Rt.NatCells.coerceArgsSat f R ws sats as).run st = .ok (some las, st₁) ∧
      b = true ∧ (k las).run st₁ = .ok ((), st')) ∨
    (∃ st₁, (Rt.NatCells.coerceArgsSat f R ws sats as).run st = .ok (none, st₁) ∧
      b = false ∧ st' = closeSt st₁ (.fail .natOverflow)) := by
  unfold Rt.NatCells.withCoercedArgsSat at h
  obtain ⟨o, st₁, hco, hrest⟩ := run_bind h
  cases o with
  | none =>
    obtain ⟨⟨⟩, st₂, hcl, hpure⟩ := run_bind hrest
    rw [close_run] at hcl
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcl
    subst hcl
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hpure
    exact .inr ⟨st₁, hco, hpure.1.symm, hpure.2.symm⟩
  | some las =>
    obtain ⟨⟨⟩, st₂, hk, hpure⟩ := run_bind hrest
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    exact .inl ⟨las, st₁, hco, rfl, hk⟩

theorem bm_withCoercedArgsSat (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (ws : List (Option Src.Width)) (sats : List Bool) (as : List Fir.Arg)
    {k : List Lir.Arg → M Unit} (hk : ∀ las, Mono (k las)) :
    BM (Rt.NatCells.withCoercedArgsSat f R ws sats as k) := by
  intro st b st' h hl ho
  rcases withCoercedArgsSat_runCells h with ⟨las, st₁, hco, rfl, hrun⟩ | ⟨st₁, hco, rfl, rfl⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgsSatCells f R ws sats as hco hl ho
    obtain ⟨hg2, hl2, ho2⟩ := hk las hrun hl1 ho1
    exact ⟨fun _ => ⟨hg1.trans hg2, hl2, ho2⟩, fun h => by cases h⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgsSatCells f R ws sats as hco hl ho
    exact ⟨(fun h => by cases h), fun _ => ⟨st₁, hg1, hl1, ho1, rfl⟩⟩

theorem bm_withCoercedArgs (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (ws : List (Option Src.Width)) (as : List Fir.Arg) {k : List Lir.Arg → M Unit}
    (hk : ∀ las, Mono (k las)) : BM (Rt.NatCells.withCoercedArgs f R ws as k) := by
  rw [← withCoercedArgsSat_nil f R ws as k]
  exact bm_withCoercedArgsSat f R ws [] as hk

theorem bm_then {m : M Unit} (hm : Mono m) : BM (do m; pure true) := by
  intro st b st' h hl ho
  obtain ⟨_, s1, h1, h2⟩ := run_bind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨fun _ => hm h1 hl ho, fun h => by cases h⟩

theorem closeOpen_bind {β : Type} (t : PTerm) (l : Nat) (ps : List VReg) (k : M β) (s : St) :
    (do close t; openAt l ps; k).run s =
      k.run { closeSt s t with cur := l, params := ps, acc := [] } := rfl

/-- **A comparison with a wide operand** (`compareWide`): its join is allocated before the
operands are read and opened after them. -/
theorem bm_compareWide (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg) (c : Lir.Cond)
    (a b : Fir.Arg) (left : Bool) : BM (Rt.NatCells.compareWide f R x c a b left) := by
  intro st ok st' h hl ho
  unfold Rt.NatCells.compareWide at h
  split at h
  · dsimp only at h
    by_cases hlit : Rt.NatCells.isLit (if left then a else b) = true
    · rw [ite_eq_left hlit] at h
      obtain ⟨_, s1, h1, h2⟩ := run_bind h
      obtain ⟨hg1, hl1, ho1⟩ := Mono.run h1 hl ho (by unfold assign; exact Mono.emit' _)
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨fun _ => ⟨hg1, hl1, ho1⟩, fun h => by cases h⟩
    · rw [ite_eq_right hlit] at h
      obtain ⟨join, s1, h1, h2⟩ := run_bind h
      have st1 := MF.newLabel' h1 hl ho
      rw [newLabel_run] at h1
      cases h1
      obtain ⟨big, s2, h3, h4⟩ := run_bind h2
      have st2 := MF.coldBlock' _ h3 st1.labels st1.isOpen
      obtain ⟨la?, s3, h5, h6⟩ := run_bind h4
      have st3 := MF.toRawOr' f R big a h5 st2.labels st2.isOpen
      obtain ⟨lb?, s4, h7, h8⟩ := run_bind h6
      have st4 := MF.toRawOr' f R big b h7 st3.labels st3.isOpen
      have st24 := (st2.trans st3).trans st4
      split at h8
      · obtain ⟨r, s5, h9, h10⟩ := run_bind h8
        have st5 := MF.freshReg' h9 st4.labels st4.isOpen
        obtain ⟨_, s6, h11, h12⟩ := run_bind h10
        have st6 := (show MF (assign r _) by unfold assign; exact MF.emit' _) h11 st5.labels
          st5.isOpen
        rw [closeOpen_bind] at h12
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h12
        obtain ⟨rfl, rfl⟩ := h12
        have := step_join hl ho ((st24.trans st5).trans st6) (.jump ⟨.loc st.next, [.v r]⟩) [x]
        exact ⟨fun _ => ⟨this.grows, this.labels, this.isOpen⟩, fun h => by cases h⟩
      · obtain ⟨_, s5, h9, h10⟩ := run_bind h8
        rw [close_run] at h9
        cases h9
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h10
        obtain ⟨rfl, rfl⟩ := h10
        have s14 := st1.trans st24
        exact ⟨(fun h => by cases h), fun _ => ⟨s4, s14.grows, s14.labels, s14.isOpen, rfl⟩⟩
  · exact (throw_run_false h).elim

private theorem mono_temp' (r : Lir.Rhs) : Mono (Lower.temp r) := by
  unfold Lower.temp assign
  exact Mono.bind' Mono.freshReg' fun _ => Mono.bind' (Mono.emit' _) fun _ => Mono.pure' _

/-- `LowerRaw.natRaw64` (a primitive on raw words) grows the chunk and leaves a block open. -/
theorem mono_natRaw64Cells (f : Fir.FunId) (x : Nat) (checked : Bool) (op : Lam.Prim)
    (las : List Lir.Arg) : Mono (LowerRaw.natRaw64 f x checked op las) := by
  cases op with
  | natAdd =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      split
      · exact Mono.check' _ _
      · unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natMul =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      split
      · split
        · exact Mono.bind' (Mono.check' _ _) fun _ => by unfold assign; exact Mono.emit' _
        · exact Mono.check' _ _
      · unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natLand | natLor | natXor =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]; unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natSub =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      exact Mono.bind' (mono_temp' _) fun _ => by unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natDiv =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · cases b with
      | imm k =>
        dsimp only [LowerRaw.natRaw64]
        split <;> (unfold assign; exact Mono.emit' _)
      | v y =>
        dsimp only [LowerRaw.natRaw64]
        exact mono_divModRawW .w64 x .udiv false a (.v y)
    · cases b <;> exact Mono.throw' _
  | natMod =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · cases b with
      | imm k =>
        dsimp only [LowerRaw.natRaw64]
        split <;> (unfold assign; exact Mono.emit' _)
      | v y =>
        dsimp only [LowerRaw.natRaw64]
        exact mono_divModRawW .w64 x .urem true a (.v y)
    · cases b <;> exact Mono.throw' _
  | natPred =>
    rcases las with _ | ⟨a, _ | ⟨_, _⟩⟩
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      exact Mono.bind' (mono_temp' _) fun _ => by unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natShr =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · cases b with
      | imm k =>
        dsimp only [LowerRaw.natRaw64]
        split <;> (unfold assign; exact Mono.emit' _)
      | v y =>
        dsimp only [LowerRaw.natRaw64]
        exact Mono.bind' (mono_temp' _) fun _ => by unfold assign; exact Mono.emit' _
    · cases b <;> exact Mono.throw' _
  | _ => exact Mono.throw' _

/-- Prove `Mono` of an instruction's continuation in the cell lowering. -/
macro "cells_mono" : tactic =>
  `(tactic| repeat (first
    | with_reducible exact (MF.primCells' _ _ _ MF.failHere' _ _ _ _).mono
    | with_reducible exact (MF.projCells' _ _ _ _ _ _).mono
    | with_reducible exact mono_untagWCells _ _
    | with_reducible exact mono_toRawLowArgsCells _ _ _
    | with_reducible exact mono_coerceArgsCells _ _ _ _
    | with_reducible exact mono_natRaw64Cells _ _ _ _ _
    | with_reducible exact mono_deliverCellsCells _ _ _ _ _
    | with_reducible exact mono_deliverRaw _ _ _ _
    | with_reducible exact mono_wordRawW _ _ _ _ _
    | with_reducible exact alloc_mono _ _ _ _ _
    | with_reducible exact Mono.pure' _
    | with_reducible exact Mono.emit' _
    | with_reducible exact Mono.freshReg'
    | with_reducible exact Mono.check' _ _
    | with_reducible exact Mono.throw' _
    | with_reducible exact Mono.lift' _
    | with_reducible apply Mono.bind'
    | with_reducible intro _
    | split
    | unfold assign
    | unfold temp
    | unfold bin))

theorem bm_bind {α : Type} {m : M α} {g : α → M Bool} (hm : Mono m) (hg : ∀ x, BM (g x)) :
    BM (m >>= g) := by
  intro st b st' h hl ho
  obtain ⟨x, s1, h1, h2⟩ := run_bind h
  obtain ⟨hg1, hl1, ho1⟩ := hm h1 hl ho
  obtain ⟨ht, hf⟩ := hg x h2 hl1 ho1
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨hg2, hl2, ho2⟩ := ht hb
    exact ⟨hg1.trans hg2, hl2, ho2⟩
  · obtain ⟨s, hgs, hls, hos, rfl⟩ := hf hb
    exact ⟨s, hg1.trans hgs, hls, hos, rfl⟩

theorem bm_pure_true : BM (pure true) := by
  intro st b st' h hl ho
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fun _ => ⟨Grows.refl _, hl, ho⟩, fun h => by cases h⟩

theorem bm_close_false : BM (do close (.fail .natOverflow); pure false) := by
  intro st b st' h hl ho
  obtain ⟨_, s1, h1, h2⟩ := run_bind h
  rw [close_run] at h1
  cases h1
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨(fun h => by cases h), fun _ => ⟨st, Grows.refl _, hl, ho, rfl⟩⟩

/-- Prove `BM` of an instruction's lowering in the cell lowering. -/
macro "cells_bm" : tactic =>
  `(tactic| repeat (first
    | with_reducible exact bm_compareWide _ _ _ _ _ _ _
    | with_reducible exact bm_throw _
    | with_reducible exact bm_pure_true
    | with_reducible exact bm_close_false
    | with_reducible exact bm_withCoercedArgs _ _ _ _ (by intro _; cells_mono)
    | with_reducible refine bm_bind (by cells_mono) fun _ => ?_
    | split))

theorem bm_instrWord (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg) (w : Src.Width)
    (op : Src.WordOp) (as : List Fir.Arg) :
    BM (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim (.word w op) as)))) := by
  dsimp only [Rt.NatCells.instrRaw]
  split
  all_goals
    refine bm_bind (by first
      | exact mono_toRawLowArgsCells f R as
      | exact mono_coerceArgsCells f R _ as) fun o => ?_
    rcases o with _ | las
    · exact bm_close_false
    · dsimp only
      split
      · exact bm_bind (mono_wordRawW _ _ _ _ _) fun _ => bm_pure_true
      · refine bm_bind Mono.freshReg' fun r => bm_bind (mono_wordRawW _ _ _ _ _) fun _ => ?_
        split
        · exact bm_bind (mono_deliverCellsCells _ _ _ _ _) fun _ => bm_pure_true
        · exact bm_bind (mono_deliverRaw _ _ _ _) fun _ => bm_pure_true

theorem bm_instrCompare (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg) (op : Lam.Prim)
    (c : Lir.Cond) (a b : Fir.Arg) (hw : ∀ w o, op = .word w o → False)
    (hc : compareOf op = some c) :
    BM (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b])))) := by
  rw [Rt.NatCells.instrRaw.eq_3 f R x op c a b hw hc]
  split
  · split
    · exact bm_compareWide _ _ _ _ _ _ _
    · refine bm_withCoercedArgs _ _ _ _ fun las => ?_
      split
      · split
        · unfold assign; exact Mono.emit' _
        · exact Mono.throw' _
      · exact Mono.pure' _
  · exact bm_withCoercedArgs _ _ _ _ fun las => (MF.primCells' _ _ _ MF.failHere' _ _ _ _).mono

theorem bm_foldCells (alloc? : Option Nat) (x : VReg) (m : Nat) :
    BM (Rt.NatCells.foldCells alloc? x m) := by
  unfold Rt.NatCells.foldCells
  split
  · exact bm_bind (by unfold assign; exact Mono.emit' _) fun _ => bm_pure_true
  · exact bm_bind (Mono.forM' (fun s => Mono.emit' s) _) fun _ => bm_pure_true
  · exact bm_close_false

theorem bm_foldRaw (w : Src.Width) (x : VReg) (m : Nat) : BM (Rt.NatCells.foldRaw w x m) := by
  unfold Rt.NatCells.foldRaw
  split
  · exact bm_bind (by unfold assign; exact Mono.emit' _) fun _ => bm_pure_true
  · exact bm_close_false

theorem bm_instrPrim (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg) (op : Lam.Prim)
    (as : List Fir.Arg) (hw : ∀ w o, op = .word w o → False)
    (hc : ∀ c a b, compareOf op = some c → as = [a, b] → False) :
    BM (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))) := by
  rw [Rt.NatCells.instrRaw.eq_4 f R x op as hw hc]
  split
  · exact bm_withCoercedArgs _ _ _ _ fun las => mono_natRaw64Cells _ _ _ _ _
  · split
    · exact bm_foldRaw _ _ _
    · exact bm_foldCells _ _ _
    · exact bm_withCoercedArgs _ _ _ _ fun las => Mono.bind' Mono.freshReg' fun t =>
        Mono.bind' (MF.primCells' _ _ _ MF.failHere' _ _ _ _).mono fun _ =>
          Mono.bind' (mono_untagWCells _ _) fun _ => by unfold assign; exact Mono.emit' _
    · exact bm_withCoercedArgs _ _ _ _ fun las => (MF.primCells' _ _ _ MF.failHere' _ _ _ _).mono

theorem bm_instrProj (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x y : VReg) (c : Key.CtorKey)
    (i : Nat) : BM (Rt.NatCells.instrRaw f R (.bind x (.proj y c i))) := by
  dsimp only [Rt.NatCells.instrRaw]
  have hasg : ∀ (r : VReg) (rhs : Lir.Rhs), Mono (assign r rhs) := fun _ _ => by
    unfold assign; exact Mono.emit' _
  split
  · split
    · split
      · exact bm_bind (hasg _ _) fun _ => bm_pure_true
      · exact bm_bind Mono.freshReg' fun _ => bm_bind (hasg _ _) fun _ =>
          bm_bind (mono_deliverCellsCells _ _ _ _ _) fun _ => bm_pure_true
    · exact bm_bind (Mono.throw' _) fun _ => bm_pure_true
  · split
    · exact bm_bind Mono.freshReg' fun _ => bm_bind (MF.projCells' _ _ _ _ _ _).mono fun _ =>
        bm_bind (mono_untagWCells _ _) fun _ => bm_bind (hasg _ _) fun _ => bm_pure_true
    · exact bm_bind (MF.projCells' _ _ _ _ _ _).mono fun _ => bm_pure_true

/-- **Every instruction's cell lowering continues its block (growing the chunk) or stops by
closing an open state with `fail natOverflow`.** -/
theorem bm_instrCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ i : Cfg.Instr, BM (Rt.NatCells.instrRaw f R i)
  | .bind x (.fir (.arg a)) => by
    dsimp only [Rt.NatCells.instrRaw]
    cells_bm
  | .bind x (.fir (.prim op as)) => by
    by_cases hw : ∃ w o, op = .word w o
    · obtain ⟨w, o, rfl⟩ := hw
      exact bm_instrWord f R x w o as
    · have hw' : ∀ w o, op = .word w o → False := fun w o e => hw ⟨w, o, e⟩
      by_cases hc : ∃ c a b, compareOf op = some c ∧ as = [a, b]
      · obtain ⟨c, a, b, hc, rfl⟩ := hc
        exact bm_instrCompare f R x op c a b hw' hc
      · exact bm_instrPrim f R x op as hw' fun c a b h1 h2 => hc ⟨c, a, b, h1, h2⟩
  | .bind x (.fir (.call g as)) => by
    dsimp only [Rt.NatCells.instrRaw]
    split
    · intro st b st' h hl ho
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨Grows.refl st, hl, ho⟩, fun hf => by cases hf⟩
    · refine bm_withCoercedArgsSat _ _ _ _ _ fun _ => ?_
      split
      · exact Mono.emit' _
      · exact Mono.emit' _
      · exact Mono.bind' Mono.freshReg' fun t =>
          Mono.bind' (Mono.emit' _) fun _ =>
            Mono.bind' (mono_untagWCells _ t) fun _ => by unfold assign; exact Mono.emit' _
      · exact Mono.bind' Mono.freshReg' fun t =>
          Mono.bind' (Mono.emit' _) fun _ => mono_deliverRaw x none _ (.v t)
  | .bind _ (.fir (.ctor ..)) => bm_throw _
  | .bind _ (.fir (.proj ..)) => bm_throw _
  | .bind x (.alloc c as _) => by
    dsimp only [Rt.NatCells.instrRaw]
    cells_bm
  | .bind x (.proj y c i) => bm_instrProj f R x y c i

/-- **An instruction under the cell lowering that continues its block keeps it open and grows the
chunk.** -/
theorem mono_instrCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {i : Cfg.Instr} {st st' : St}
    (h : (Rt.NatCells.instrRaw f R i).run st = .ok (true, st')) (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ Open st' :=
  (bm_instrCells f R i h hl ho).1 rfl

/-- When `Rt.NatCells.instrRaw` returns `false`, it grew into an open state `s` and closed `s` with
`.fail .natOverflow`. -/
theorem instrCells_false {f : Fir.FunId} {R : Rt.NatCells.CellTables} {i : Cfg.Instr} {st st' : St}
    (h : (Rt.NatCells.instrRaw f R i).run st = .ok (false, st')) (hl : Labels st) (ho : Open st) :
    ∃ s, Grows st s ∧ Labels s ∧ Open s ∧ st' = closeSt s (.fail .natOverflow) :=
  (bm_instrCells f R i h hl ho).2 rfl

theorem instrsCells_cons_run {f : Fir.FunId} {R : Rt.NatCells.CellTables} {i : Cfg.Instr}
    {is : List Cfg.Instr} {st st' : St} {b : Bool}
    (h : (Rt.NatCells.instrsRaw f R (i :: is)).run st = .ok (b, st')) :
    ∃ b₁ st₁, (Rt.NatCells.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ (Rt.NatCells.instrsRaw f R is).run st₁ = .ok (b, st')) ∨
       (b₁ = false ∧ b = false ∧ st' = st₁)) := by
  simp only [Rt.NatCells.instrsRaw] at h
  obtain ⟨b₁, st₁, h₁, h₂⟩ := run_bind h
  refine ⟨b₁, st₁, h₁, ?_⟩
  cases b₁ with
  | true => exact .inl ⟨rfl, h₂⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h₂
    exact .inr ⟨rfl, h₂.1.symm, h₂.2.symm⟩

/-- **A list of instructions under the cell lowering grows the chunk**; if it returns `true`, the
block stays open; if `false`, it closed some intermediate open state with `.fail .natOverflow`. -/
theorem mono_instrsCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} :
    ∀ {is : List Cfg.Instr} {st st' : St} {b : Bool},
      (Rt.NatCells.instrsRaw f R is).run st = .ok (b, st') → Labels st → Open st →
      Grows st st' ∧ (b = true → Labels st' ∧ Open st') ∧
      (b = false → ∃ s, Grows st s ∧ Labels s ∧ Open s ∧ st' = closeSt s (.fail .natOverflow))
  | [], st, st', b, h, hl, ho => by
    simp only [Rt.NatCells.instrsRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, fun _ => ⟨hl, ho⟩, fun h => by cases h⟩
  | i :: is, st, st', b, h, hl, ho => by
    obtain ⟨b₁, st₁, h₁, ⟨rfl, h₂⟩ | ⟨rfl, rfl, rfl⟩⟩ := instrsCells_cons_run h
    · obtain ⟨hg₁, hl₁, ho₁⟩ := mono_instrCells h₁ hl ho
      obtain ⟨hg₂, hb₂, hf₂⟩ := mono_instrsCells h₂ hl₁ ho₁
      refine ⟨hg₁.trans hg₂, hb₂, fun hb => ?_⟩
      obtain ⟨s, hgs, hls, hos, rfl⟩ := hf₂ hb
      exact ⟨s, hg₁.trans hgs, hls, hos, rfl⟩
    · obtain ⟨s, hgs, hls, hos, rfl⟩ := instrCells_false h₁ hl ho
      exact ⟨hgs.trans (grows_close hos _), (fun h => by cases h), fun _ => ⟨s, hgs, hls, hos, rfl⟩⟩


/-! ## Chains, switches, terminators -/

/-- A cell edge's lowering grows the chunk, keeps the open block, and adds only labels from
`s.next` on. -/
theorem edgeCells_facts {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} {e : Cfg.Edge}
    {s s' : St} {pe : PEdge} (h : (Rt.NatCells.edgeRaw f R src e).run s = .ok (pe, s'))
    (hl : Labels s) :
    Grows s s' ∧ Labels s' ∧ s'.cur = s.cur ∧ (Open s → Open s') ∧
      ∀ j b, s'.done.get? j = some b → s.done.get? j = some b ∨ s.next ≤ j := by
  have hm : ((some e).mapM (Rt.NatCells.edgeRaw f R src)).run s = .ok (some pe, s') := by
    rw [Option.mapM_some, map_eq_pure_bind]
    exact run_bind_of h rfl
  obtain ⟨hg, hl', hc, -, -, ho, hk⟩ := edgeMono_cells f R src (some e) s s' (some pe) hm hl
  exact ⟨hg, hl', hc, ho, fun _ _ hj => hk hj⟩

/-- **A `chainRaw` of the cell lowering finishes its open block, grows the chunk, and only closes
`st.cur` or fresh labels `≥ st.next`.** -/
theorem mono_chainCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} {x : Lir.Arg} :
    ∀ {tests : List (Lir.Arg × Cfg.Edge)} {els : Cfg.Edge} {st st' : St},
      (Rt.NatCells.chainRaw f R src x tests els).run st = .ok ((), st') → Labels st → Open st →
      Grows st st' ∧ Labels st' ∧ ¬ Open st' ∧ NewKeys st st'
  | [], els, st, st', h, hl, ho => by
    simp only [Rt.NatCells.chainRaw] at h
    obtain ⟨pe, st₁, h1, h2⟩ := run_bind h
    rw [close_run] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h2
    subst h2
    obtain ⟨hg1, hl1, hc1, ho1, hk1⟩ := edgeCells_facts h1 hl
    refine ⟨hg1.trans (grows_close (ho1 ho) _), labels_close hl1 _, not_open_close _ _,
      fun {j b} hj => ?_⟩
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; subst heq; exact .inr (.inl hc1)
    · rcases hk1 j b hj with h0 | hge
      · exact .inl h0
      · exact .inr (.inr hge)
  | [(w, e)], els, st, st', h, hl, ho => by
    simp only [Rt.NatCells.chainRaw] at h
    obtain ⟨pe, st₁, h1, hrest⟩ := run_bind h
    obtain ⟨pels, st₂, h2, h3⟩ := run_bind hrest
    rw [close_run] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h3
    subst h3
    obtain ⟨hg1, hl1, hc1, ho1, hk1⟩ := edgeCells_facts h1 hl
    obtain ⟨hg2, hl2, hc2, ho2, hk2⟩ := edgeCells_facts h2 hl1
    refine ⟨(hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) _), labels_close hl2 _,
      not_open_close _ _, fun {j b} hj => ?_⟩
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; subst heq; exact .inr (.inl (hc2.trans hc1))
    · rcases hk2 j b hj with h1' | hge
      · rcases hk1 j b h1' with h0 | hge'
        · exact .inl h0
        · exact .inr (.inr hge')
      · exact .inr (.inr (Nat.le_trans hg1.next hge))
  | (w, e) :: (w₂, e₂) :: rest, els, st, st', h, hl, ho => by
    simp only [Rt.NatCells.chainRaw] at h
    obtain ⟨pe, st₁, h1, hrest1⟩ := run_bind h
    obtain ⟨hg1, hl1, hc1, ho1, hk1⟩ := edgeCells_facts h1 hl
    let st₂ : St := { closeSt { st₁ with next := st₁.next + 1 } (.br .eq x w pe (loc st₁.next)) with
      cur := st₁.next, params := [], acc := [] }
    have hstep : (do
        let l ← newLabel
        close (.br .eq x w pe (loc l))
        openAt l
        Rt.NatCells.chainRaw f R src x ((w₂, e₂) :: rest) els : M Unit).run st₁ =
        (Rt.NatCells.chainRaw f R src x ((w₂, e₂) :: rest) els).run st₂ := rfl
    rw [hstep] at hrest1
    have hg12 : Grows st₁ st₂ := {
      next := Nat.le_succ _
      fresh := Nat.le_refl _
      done := fun {j b} hj => by
        simp only [st₂, closeSt, NatMap.get?_insert]
        rw [ite_eq_right (by intro eq; subst eq; rw [ho1 ho] at hj; cases hj)]
        exact hj
      cur := fun _ => .inr
        ⟨{ params := st₁.params, body := st₁.acc.reverse, term := .br .eq x w pe (loc st₁.next) },
         by simp [st₂, closeSt, NatMap.get?_insert], rfl, List.prefix_refl _⟩
    }
    have hl₂ : Labels st₂ := {
      cur := Nat.lt_succ_self st₁.next
      done := fun {j b} hj => by
        simp only [st₂, closeSt, NatMap.get?_insert] at hj
        dsimp only [st₂, closeSt]
        split at hj
        · have := hl1.cur; omega
        · exact Nat.lt_succ_of_lt (hl1.done hj)
    }
    have ho₂ : Open st₂ := by
      simp only [Open, st₂, closeSt, NatMap.get?_insert]
      rw [ite_eq_right (by have := hl1.cur; omega)]
      cases hq : st₁.done.get? st₁.next with
      | none => rfl
      | some b => exact absurd (hl1.done hq) (Nat.lt_irrefl _)
    obtain ⟨hg3, hl3, hno3, hk3⟩ := mono_chainCells hrest1 hl₂ ho₂
    refine ⟨(hg1.trans hg12).trans hg3, hl3, hno3, fun {j b} hj => ?_⟩
    rcases hk3 hj with h2 | h2 | h2
    · simp only [st₂, closeSt, NatMap.get?_insert] at h2
      split at h2
      · rename_i heq; subst heq; exact .inr (.inl hc1)
      · rcases hk1 j b h2 with h0 | hge
        · exact .inl h0
        · exact .inr (.inr hge)
    · exact .inr (.inr (by simp [st₂] at h2; have := hg1.next; omega))
    · exact .inr (.inr (by simp [st₂, closeSt] at h2; have := hg1.next; omega))

/-- **`chainOrRaw` of the cell lowering finishes its open block, grows the chunk, and keeps
`NewKeys`.** -/
theorem mono_chainOrCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} {x : Lir.Arg}
    {tests : List (Lir.Arg × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (h : (Rt.NatCells.chainOrRaw f R src x tests d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ ¬ Open st' ∧ NewKeys st st' := by
  cases d with
  | some e => exact mono_chainCells h hl ho
  | none =>
    simp only [Rt.NatCells.chainOrRaw] at h
    cases hu : unsnoc tests with
    | some p =>
      rw [hu] at h
      exact mono_chainCells h hl ho
    | none =>
      rw [hu, close_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      refine ⟨grows_close ho _, labels_close hl _, not_open_close _ _, fun {j b} hj => ?_⟩
      simp only [NatMap.get?_insert] at hj
      split at hj
      · rename_i heq; exact .inr (.inl heq)
      · exact .inl hj

theorem mapM_switchKindCells {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {st st' : St} {es : List (KeyKind × Cfg.Edge)},
      (alts.mapM (LowerRaw.switchKindRaw f R src)).run st = .ok (es, st') → st' = st
  | [], st, st', _, h => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact h.2.symm
  | ke :: alts, st, st', _, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨kp, st₁, h1, h2⟩ := run_bind h
    unfold LowerRaw.switchKindRaw at h1
    cases hk : keyKind R.base ke.1 with
    | none =>
      simp [hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
        StateT.run] at h1
    | some k =>
      simp only [hk, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨rest, st₂, h3, h4⟩ := run_bind h2
      have hst2 := mapM_switchKindCells h3
      subst hst2
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
      exact h4.2.symm

theorem mapM_edgeCells_nat {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} :
    ∀ {es : List (KeyKind × Cfg.Edge)} {st st' : St} {es' : List (KeyKind × PEdge)},
      (es.mapM fun p =>
          (do pure (p.1, ← Rt.NatCells.edgeRaw f R src p.2) : M (KeyKind × PEdge))).run st =
        .ok (es', st') →
      Labels st → Grows st st' ∧ Labels st' ∧ (Open st → Open st')
  | [], st, st', _, h, hl => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨Grows.refl _, hl, id⟩
  | (k, e) :: es, st, st', _, h, hl => by
    simp only [List.mapM_cons] at h
    obtain ⟨p1, st₁, h1, h2⟩ := run_bind h
    obtain ⟨pe, st₁', he, hp1⟩ := run_bind h1
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp1
    obtain ⟨-, rfl⟩ := hp1
    obtain ⟨hg1, hl1, -, ho1, -⟩ := edgeCells_facts he hl
    obtain ⟨rest, st₂, h3, h4⟩ := run_bind h2
    obtain ⟨hg2, hl2, ho2⟩ := mapM_edgeCells_nat h3 hl1
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    exact ⟨hg1.trans hg2, hl2, ho2 ∘ ho1⟩

theorem opt_edgeCells_facts {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {d : Option Cfg.Edge} {st st' : St} {dd : Option PEdge}
    (h : (d.mapM (Rt.NatCells.edgeRaw f R src)).run st = .ok (dd, st')) (hl : Labels st) :
    Grows st st' ∧ Labels st' ∧ (Open st → Open st') := by
  obtain ⟨hg, hl', -, -, -, ho, -⟩ := edgeMono_cells f R src d st st' dd h hl
  exact ⟨hg, hl', ho⟩

/-- **`switchRaw` of the cell lowering grows the chunk.** -/
theorem mono_switchCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src x : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (h : (Rt.NatCells.switchRaw f R src x alts d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  unfold Rt.NatCells.switchRaw at h
  obtain ⟨es, st₀, h0, h1⟩ := run_bind h
  have hst0 : st₀ = st := mapM_switchKindCells h0
  rw [hst0] at h1
  dsimp only at h1
  split at h1
  · split at h1
    · obtain ⟨es', st₁, he1, h2⟩ := run_bind h1
      obtain ⟨hg1, hl1, ho1⟩ := mapM_edgeCells_nat he1 hl
      obtain ⟨dd, st₂, hd2, h3⟩ := run_bind h2
      obtain ⟨hg2, _, ho2⟩ := opt_edgeCells_facts hd2 hl1
      split at h3
      · obtain ⟨t, rfl⟩ := natSwitchRaw_grows h3
        exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) t)
      · obtain ⟨t, rfl⟩ := natSwitch_grows h3
        exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) t)
    · obtain ⟨_, _, hthrow, _⟩ := run_bind h1
      exact absurd (by rw [hthrow]; rfl) (throw_not_ok _ _)
  · have hmixed : ∀ (cells imms : List (Lir.Arg × Cfg.Edge)) (dd' : Option Cfg.Edge),
        (do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          Rt.NatCells.chainOrRaw f R src (← loadTag x) cells dd'
          openAt i
          Rt.NatCells.chainOrRaw f R src (.v x) imms dd' : M Unit).run st = .ok ((), st') →
        Grows st st' := by
      intro cells imms dd' hm
      have key : (do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          Rt.NatCells.chainOrRaw f R src (← loadTag x) cells dd'
          openAt i
          Rt.NatCells.chainOrRaw f R src (.v x) imms dd' : M Unit).run st =
          (do
            Rt.NatCells.chainOrRaw f R src (.v st.fresh) cells dd'
            openAt (st.next + 1)
            Rt.NatCells.chainOrRaw f R src (.v x) imms dd' : M Unit).run (mixSt st x) := rfl
      rw [key] at hm
      obtain ⟨_, s₄, hm1, hm2⟩ := run_bind hm
      obtain ⟨_, s₅, hm3, hm4⟩ := run_bind hm2
      rw [openAt_run] at hm3
      cases hm3
      have hl₃ := labels_mixSt hl x
      have ho₃ := open_mixSt hl x
      obtain ⟨hg₄, hl₄, hno₄, hk₄⟩ := mono_chainOrCells hm1 hl₃ ho₃
      have hl₅ : Labels (wordSt st x s₄) := {
        cur := by have := hg₄.next; simp [wordSt, mixSt, closeSt] at this ⊢; omega
        done := hl₄.done
      }
      have ho₅ : Open (wordSt st x s₄) := by
        simp only [Open, wordSt]
        cases hj : s₄.done.get? (st.next + 1) with
        | none => rfl
        | some b =>
          rcases hk₄ hj with hj' | hj' | hj'
          · simp only [mixSt, closeSt, NatMap.get?_insert] at hj'
            split at hj'
            · have := hl.cur; omega
            · have := hl.done hj'; omega
          · simp [mixSt] at hj'
          · simp [mixSt, closeSt] at hj'
      have hg₅ : Grows s₄ (wordSt st x s₄) := {
        next := Nat.le_refl _
        fresh := Nat.le_refl _
        done := id
        cur := fun h => absurd h hno₄
      }
      obtain ⟨hg₆, -, -, -⟩ := mono_chainOrCells hm4 hl₅ ho₅
      exact (((grows_mixSt hl ho x).trans hg₄).trans hg₅).trans hg₆
    have hcells : ∀ (cells : List (Lir.Arg × Cfg.Edge)),
        (do Rt.NatCells.chainOrRaw f R src (← loadTag x) cells none : M Unit).run st =
          .ok ((), st') →
        Grows st st' := by
      intro cells hc
      have key : (do Rt.NatCells.chainOrRaw f R src (← loadTag x) cells none : M Unit).run st =
          (Rt.NatCells.chainOrRaw f R src (.v st.fresh) cells none).run (loadSt st x) := rfl
      rw [key] at hc
      exact (grows_acc _ _ (Nat.le_succ _)).trans
        (mono_chainOrCells hc (labels_acc _ _ hl) (open_acc _ _ ho)).1
    split at h1
    · exact (mono_chainOrCells h1 hl ho).1
    · exact hcells _ h1
    · exact hmixed _ _ _ h1

/-- **`fusedSwitchRaw` of the cell lowering grows the chunk.** -/
theorem mono_fusedSwitchCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {c : Lir.Cond} {la lb : Lir.Arg} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {st st' : St}
    (h : (Rt.NatCells.fusedSwitchRaw f R src c la lb alts d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  unfold Rt.NatCells.fusedSwitchRaw at h
  obtain ⟨te, st₁, h1, h2⟩ := run_bind h
  obtain ⟨fe, st₂, h3, h4⟩ := run_bind h2
  obtain ⟨hg1, hl1, ho1⟩ := opt_edgeCells_facts h1 hl
  obtain ⟨hg2, _, ho2⟩ := opt_edgeCells_facts h3 hl1
  obtain ⟨t, rfl, -⟩ := fusedClose_run h4
  exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) t)

/-- Inserting a block at a reserved label (below `s.next`, not the open block, still free) grows
the chunk and keeps it open. -/
theorem grows_putSt {s : St} {l : Nat} (b : PBlock) (hn : s.done.get? l = none)
    (hlc : l ≠ s.cur) (hll : l < s.next) (hl : Labels s) (ho : Open s) :
    Grows s (putSt s l b) ∧ Labels (putSt s l b) ∧ Open (putSt s l b) := by
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, fun {j b'} hj => ?_, fun _ => .inl ⟨rfl, ?_, rfl,
    List.prefix_refl _⟩⟩, ⟨hl.cur, fun {j b'} hj => ?_⟩, ?_⟩
  · simp only [putSt, NatMap.get?_insert]
    rw [ite_eq_right (by rintro rfl; rw [hn] at hj; cases hj)]
    exact hj
  · simp only [Open, putSt, NatMap.get?_insert]
    rw [ite_eq_right (Ne.symm hlc)]
    exact ho
  · simp only [putSt, NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; show j < s.next; omega
    · exact hl.done hj
  · simp only [Open, putSt, NatMap.get?_insert]
    rw [ite_eq_right (Ne.symm hlc)]
    exact ho

/-- **`fusedWideRaw` grows the chunk.** -/
theorem mono_fusedWideCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {c : Lir.Cond} {a a' : Fir.Arg} {left : Bool} {alts : List (Key.CtorKey × Cfg.Edge)}
    {d : Option Cfg.Edge} {st st' : St}
    (h : (Rt.NatCells.fusedWideRaw f R src c a a' left alts d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  cases hlit : Rt.NatCells.isLit (if left then a else a') with
  | true =>
    obtain ⟨te, fe, s3, s4, h1, h2, rfl⟩ := fusedWideRaw_run_lit hlit h
    obtain ⟨hg1, hl1, ho1⟩ := opt_edgeCells_facts h1 hl
    obtain ⟨hg2, _, ho2⟩ := opt_edgeCells_facts h2 hl1
    exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) _)
  | false =>
    unfold Rt.NatCells.fusedWideRaw at h
    simp only [hlit, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨big, s1, h1, h2⟩ := run_bind h
    have st1 := MF.newLabel' h1 hl ho
    rw [newLabel_run] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨la?, s2, h3, h4⟩ := run_bind h2
    have st2 := MF.toRawOr' f R st.next a h3 st1.labels st1.isOpen
    obtain ⟨la'?, s3, h5, h6⟩ := run_bind h4
    have st3 := MF.toRawOr' f R st.next a' h5 st2.labels st2.isOpen
    have st13 := st1.trans (st2.trans st3)
    have hfree : s3.done.get? st.next = none := by
      have hlt : st.next < ({ st with next := st.next + 1 } : St).next := Nat.lt_succ_self _
      rw [(st2.trans st3).keep st.next hlt (by show st.next ≠ st.cur; have := hl.cur; omega)]
      show st.done.get? st.next = none
      cases hq : st.done.get? st.next with
      | none => rfl
      | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _)
    have hnext3 : st.next + 1 ≤ s3.next := (st2.trans st3).grows.next
    have hcur3 : s3.cur ≠ st.next := by
      rcases (st2.trans st3).cur with hc | hc
      · rw [hc]; show st.cur ≠ st.next; have := hl.cur; omega
      · have : st.next + 1 ≤ s3.cur := hc
        omega
    split at h6
    · obtain ⟨te, s4, h7, h8⟩ := run_bind h6
      obtain ⟨fe, s5, h9, h10⟩ := run_bind h8
      obtain ⟨hg4, hl4, hc4, -, -, ho4, hk4⟩ :=
        edgeMono_cells f R src _ s3 s4 te h7 st3.labels
      obtain ⟨hg5, hl5, hc5, -, -, ho5, hk5⟩ := edgeMono_cells f R src _ s4 s5 fe h9 hl4
      obtain ⟨_, s6, h11, h12⟩ := run_bind h10
      have hput : s6 = putSt s5 st.next
          { term := Rt.NatCells.decidedTerm (Rt.NatCells.wideDecision c left) te fe,
            cold := true } := by
        cases h11; rfl
      subst hput
      have hfree5 : s5.done.get? st.next = none := by
        cases hq : s5.done.get? st.next with
        | none => rfl
        | some b =>
          rcases hk5 hq with hq' | hq'
          · rcases hk4 hq' with hq'' | hq''
            · rw [hfree] at hq''; cases hq''
            · omega
          · have := hg4.next; omega
      obtain ⟨hg6, -, ho6⟩ := grows_putSt
        { term := Rt.NatCells.decidedTerm (Rt.NatCells.wideDecision c left) te fe, cold := true }
        hfree5
        (by rw [hc5, hc4]; exact Ne.symm hcur3) (by have := hg4.next; have := hg5.next; omega)
        hl5 (ho5 (ho4 st3.isOpen))
      obtain ⟨t, rfl, -⟩ := fusedClose_run h12
      exact (((st13.grows.trans hg4).trans hg5).trans hg6).trans (grows_close ho6 t)
    · obtain ⟨_, s6, h11, h12⟩ := run_bind h6
      have hput : s6 = putSt s3 st.next { term := .fail .natOverflow, cold := true } := by
        cases h11; rfl
      subst hput
      obtain ⟨hg6, -, ho6⟩ := grows_putSt { term := .fail .natOverflow, cold := true } hfree (Ne.symm hcur3) (by omega) st3.labels
        st3.isOpen
      rw [close_run] at h12
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h12
      subst h12
      exact (st13.grows.trans hg6).trans (grows_close ho6 _)

/-- A unit action that grows the chunk from any open state. -/
def GA (k : M Unit) : Prop :=
  ∀ ⦃st st' : St⦄, k.run st = .ok ((), st') → Labels st → Open st → Grows st st'

theorem ga_bind {α : Type} {m : M α} {k : α → M Unit} (hm : Mono m) (hk : ∀ x, GA (k x)) :
    GA (m >>= k) := by
  intro st st' h hl ho
  obtain ⟨x, s1, h1, h2⟩ := run_bind h
  obtain ⟨hg1, hl1, ho1⟩ := hm h1 hl ho
  exact hg1.trans (hk x h2 hl1 ho1)

theorem ga_close (t : PTerm) : GA (close t) := by
  intro st st' h _ ho
  rw [close_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  exact grows_close ho _

theorem ga_pure : GA (Pure.pure ()) := by
  intro st st' h _ _
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact Grows.refl _

theorem ga_wca (f : Fir.FunId) (R : Rt.NatCells.CellTables) (ws : List (Option Src.Width))
    (as : List Fir.Arg) {k : List Lir.Arg → M Unit} (hk : ∀ las, GA (k las)) :
    GA (do let _ ← Rt.NatCells.withCoercedArgs f R ws as k; Pure.pure ()) := by
  intro st st' h hl ho
  obtain ⟨b, s1, h1, h2⟩ := run_bind h
  simp only [StateT.run, Pure.pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  rcases withCoercedArgs_runCells h1 with ⟨las, s2, hco, -, hrun⟩ | ⟨s2, hco, -, rfl⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgsCells f R ws as hco hl ho
    exact hg1.trans (hk las hrun hl1 ho1)
  · obtain ⟨hg1, _, ho1⟩ := mono_coerceArgsCells f R ws as hco hl ho
    exact hg1.trans (grows_close ho1 _)

theorem ga_termCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (src : Nat) :
    ∀ t : Cfg.Term, GA (Rt.NatCells.termRaw f R src t)
  | .jump e => by
    simp only [Rt.NatCells.termRaw]
    split
    · exact ga_wca f R _ _ fun las => ga_close _
    · exact ga_bind (Mono.throw' _) fun _ => ga_wca f R _ _ fun las => ga_close _
  | .switch x alts d => fun _ _ h hl ho => mono_switchCells h hl ho
  | .ret a => by
    simp only [Rt.NatCells.termRaw]
    refine ga_wca f R _ _ fun las => ?_
    split
    · exact ga_close _
    · exact ga_pure
  | .tcall g as => by
    simp only [Rt.NatCells.termRaw]
    refine ga_wca f R _ _ fun las => ?_
    split
    · exact ga_close _
    · exact ga_close _
    · exact ga_bind Mono.freshReg' fun t => ga_bind (Mono.emit' _) fun _ =>
        ga_bind (mono_untagWCells _ t) fun _ => ga_close _
    · exact ga_bind Mono.freshReg' fun t => ga_bind (Mono.emit' _) fun _ =>
        ga_bind Mono.freshReg' fun r => ga_bind (mono_deliverRaw _ _ _ _) fun _ => ga_close _
  | .trap => ga_close _

/-- **`termRaw` of the cell lowering grows the chunk.** -/
theorem mono_termCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} {t : Cfg.Term}
    {st st' : St} (h : (Rt.NatCells.termRaw f R src t).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' :=
  ga_termCells f R src t h hl ho

/-- **`fusedEndRaw` of the cell lowering grows the chunk.** -/
theorem mono_fusedEndCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {b : Cfg.Block} {c : Lir.Cond} {a a' : Fir.Arg} {st st' : St}
    (h : (Rt.NatCells.fusedEndRaw f R src b c a a').run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  have hsw : ∀ la la' alts d, GA (Rt.NatCells.fusedSwitchRaw f R src c la la' alts d) :=
    fun _ _ _ _ _ _ h hl ho => mono_fusedSwitchCells h hl ho
  have hterm : ∀ t, GA (Rt.NatCells.termRaw f R src t) := ga_termCells f R src
  refine (show GA (Rt.NatCells.fusedEndRaw f R src b c a a') from ?_) h hl ho
  unfold Rt.NatCells.fusedEndRaw
  try dsimp only
  split
  · exact fun _ _ h hl ho => mono_fusedWideCells h hl ho
  · refine ga_wca f R _ _ fun las => ?_
    split
    · repeat (first
        | exact ga_pure
        | exact hsw _ _ _ _
        | exact hterm _
        | refine ga_bind (MF.failHere').mono fun _ => ?_
        | refine ga_bind (MF.tagTest' _ _).mono fun _ => ?_
        | split
        | dsimp only)
    · exact ga_pure

/-! ## Blocks -/

/-- The rest of a block's cell lowering, from its remaining instructions `is` on. -/
def restActCells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (uses : NatMap Nat) (src : Nat)
    (b : Cfg.Block) (is : List Cfg.Instr) : M Unit :=
  match fusable R.base uses b with
  | some (_, c, a, a') =>
    if Rt.NatCells.fusedTested f R c a a' && (R.slow.entry (Rt.NatCells.compareOp c)).isSome then
      do if ← Rt.NatCells.instrsRaw f R is then Rt.NatCells.termRaw f R src b.term
    else do if ← Rt.NatCells.instrsRaw f R is.dropLast then Rt.NatCells.fusedEndRaw f R src b c a a'
  | none => do
    if ← Rt.NatCells.instrsRaw f R is then Rt.NatCells.termRaw f R src b.term

theorem restCells_body (f : Fir.FunId) (R : Rt.NatCells.CellTables) (uses : NatMap Nat)
    (src : Nat) (b : Cfg.Block) :
    restActCells f R uses src b b.body = Rt.NatCells.blockCodeRaw f R uses src b := by
  unfold restActCells Rt.NatCells.blockCodeRaw
  cases h : fusable R.base uses b with
  | none => rfl
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    obtain ⟨_, _, _, _, hbody, _⟩ := fusable_some h
    simp only [hbody, List.dropLast_concat]

theorem instrsCells_then {f : Fir.FunId} {R : Rt.NatCells.CellTables} {i : Cfg.Instr}
    {is : List Cfg.Instr} {k : M Unit} {st stF : St}
    (h : (do if ← Rt.NatCells.instrsRaw f R (i :: is) then k : M Unit).run st = .ok ((), stF)) :
    ∃ b₁ st₁, (Rt.NatCells.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧
          (do if ← Rt.NatCells.instrsRaw f R is then k : M Unit).run st₁ = .ok ((), stF)) ∨
       (b₁ = false ∧ stF = st₁)) := by
  obtain ⟨bb, st₂, h₁, h₂⟩ := run_bind h
  obtain ⟨b₁, st₁, h₃, h₄⟩ := instrsCells_cons_run h₁
  rcases h₄ with ⟨hb₁, h₄⟩ | ⟨hb₁, hbb, hst⟩
  · exact ⟨b₁, st₁, h₃, .inl ⟨hb₁, run_bind_of h₄ h₂⟩⟩
  · subst hbb; subst hst
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h₂
    exact ⟨b₁, st₂, h₃, .inr ⟨hb₁, h₂.2.symm⟩⟩

/-- An instruction under the cell lowering, then the rest of the block. -/
theorem restCells_cons {f : Fir.FunId} {R : Rt.NatCells.CellTables} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {i : Cfg.Instr} {is : List Cfg.Instr} {st stF : St}
    (h : (restActCells f R uses src b (i :: is)).run st = .ok ((), stF))
    (hfused : (fusable R.base uses b).isSome = true → is ≠ []) :
    ∃ b₁ st₁, (Rt.NatCells.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ (restActCells f R uses src b is).run st₁ = .ok ((), stF)) ∨
       (b₁ = false ∧ stF = st₁)) := by
  unfold restActCells at h ⊢
  cases hf : fusable R.base uses b with
  | none => simp only [hf] at h ⊢; exact instrsCells_then h
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    simp only [hf] at h ⊢
    by_cases ht : (Rt.NatCells.fusedTested f R c a a' &&
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true
    · rw [ite_eq_left ht] at h ⊢
      exact instrsCells_then h
    · rw [ite_eq_right ht] at h ⊢
      have hne := hfused (by simp [hf])
      rw [List.dropLast_cons_of_ne_nil hne] at h
      exact instrsCells_then h

theorem then_grows {is : List Cfg.Instr} {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {k : M Unit} (hk : GA k) : GA (do if ← Rt.NatCells.instrsRaw f R is then k) := by
  intro st stF h hl ho
  obtain ⟨bb, st₁, h₁, h₂⟩ := run_bind h
  obtain ⟨hg, hb, _⟩ := mono_instrsCells h₁ hl ho
  cases bb with
  | true =>
    obtain ⟨hl₁, ho₁⟩ := hb rfl
    simp only [↓reduceIte] at h₂
    exact hg.trans (hk h₂ hl₁ ho₁)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h₂
    exact h₂.2 ▸ hg

/-- **Whatever remains of a block's cell lowering grows the chunk.** -/
theorem restCells_grows {f : Fir.FunId} {R : Rt.NatCells.CellTables} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {is : List Cfg.Instr} {st stF : St}
    (h : (restActCells f R uses src b is).run st = .ok ((), stF))
    (hl : Labels st) (ho : Open st) : Grows st stF := by
  have hterm : GA (Rt.NatCells.termRaw f R src b.term) := ga_termCells f R src b.term
  unfold restActCells at h
  split at h
  · split at h
    · exact then_grows hterm h hl ho
    · exact then_grows (fun _ _ h hl ho => mono_fusedEndCells h hl ho) h hl ho
  · exact then_grows hterm h hl ho

/-- **`blockCodeRaw` of the cell lowering grows the chunk.** -/
theorem mono_blockCodeCells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {st stF : St}
    (h : (Rt.NatCells.blockCodeRaw f R uses src b).run st = .ok ((), stF))
    (hl : Labels st) (ho : Open st) : Grows st stF := by
  rw [← restCells_body] at h
  exact restCells_grows h hl ho

end IxCC.Cfg.Rc.Proof.Array.Cells
