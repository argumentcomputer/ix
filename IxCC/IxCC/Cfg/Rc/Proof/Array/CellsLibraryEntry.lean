import IxCC.Cfg.Rc.Proof.Array.CellsProgramOkOf
import IxCC.Cfg.Rc.Proof.Array.CellsDescent
import IxCC.Cfg.Rc.Proof.Array.CellsEntryAbi
import IxCC.Cfg.Rc.Proof.Array.CellsStageLibrary
import IxCC.Cfg.Rc.Proof.Array.CellsResultLib
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsCtlRet

/-! # Library-entry contracts from library simulation (`CellsLibraryEntry`)

Discharges `EntryOk`, `EntryDecOk`, and `EntriesCover` on `cellsStage` from:
* `CellsAdmission` (giving `slowTerminates` via `Fir.Descent.check_sound`);
* `NatLibEqns` (each slow entry is exported and matches `Fir.primResult` on termination);
* `LibEntrySim` (simulation of entering a slow entry on `cellsStage`).

A library function allocates and frees temporary limb arrays, leaving dead cells above `H0.size`
and possibly a fresh canonical `Nat` leaf cell at some index `l_ret` not equal to `H0.size`.
The heap-compaction and re-indexing lemmas (`ready_trim`, `ready_reindex_natLeaf`) trim the dead
suffix and re-index a fresh leaf cell to `H0.size` while preserving `UnifiedAllocatorReady`,
`SlowHeap`, `SlowStep`, and `EntryHeap`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word)
open IxCC.X86 (Memory)
open IxCC.Own (RVal Heap Body Cell OMode)
open IxCC.Own.Rc (Balance refsIn dynCount setCell edgeCount fieldRefs total HeapOk BodyOk)

/-! ## LIR stack-frame independence -/

private theorem takeEdge_append_stack (f : Lir.Func) (mem : Memory) (ctx : Word)
    (fr : Lir.Frame) (inner callers : List Lir.Frame) (ρ : Lir.Env) (e : Lir.Edge)
    {s' : Lir.State} {c : Bool}
    (h : Lir.takeEdge f { mem, ctx, stack := fr :: inner } fr inner ρ e = .next s' c) :
    Lir.takeEdge f { mem, ctx, stack := fr :: (inner ++ callers) } fr (inner ++ callers) ρ e =
      .next { s' with stack := s'.stack ++ callers } c := by
  unfold Lir.takeEdge at h ⊢
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

private theorem step_next_append_stack {lp : Lir.Program} {mem : Memory} {ctx : Word}
    {fr : Lir.Frame} {inner : List Lir.Frame} {s' : Lir.State} {c : Bool}
    (h : Lir.step lp { mem, ctx, stack := fr :: inner } = .next s' c)
    (callers : List Lir.Frame) :
    Lir.step lp { mem, ctx, stack := fr :: (inner ++ callers) } =
      .next { s' with stack := s'.stack ++ callers } c := by
  unfold Lir.step at h ⊢
  dsimp only at h ⊢
  cases hf : lp.funcs[fr.fn]? with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h ⊢
    cases hb : f.blocks[fr.label]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
      by_cases hp : fr.pos < b.body.size
      · rw [dite_eq_left hp] at h ⊢
        cases hst : b.body[fr.pos] with
        | call rs g as =>
          simp only [hst] at h ⊢
          cases he : Lir.evalArgs fr.env as >>= Lir.enter lp g with
          | none => simp [he] at h
          | some callee => simp only [he] at h ⊢; cases h; rfl
        | assign x r =>
          simp only [hst] at h ⊢
          cases hx : (Lir.Stmt.assign x r).exec fr.env mem ctx with
          | none => simp [hx] at h
          | some p => simp only [hx] at h ⊢; cases h; rfl
        | limb r1 r2 op =>
          simp only [hst] at h ⊢
          cases hx : (Lir.Stmt.limb r1 r2 op).exec fr.env mem ctx with
          | none => simp [hx] at h
          | some p => simp only [hx] at h ⊢; cases h; rfl
        | store w m a =>
          simp only [hst] at h ⊢
          cases hx : (Lir.Stmt.store w m a).exec fr.env mem ctx with
          | none => simp [hx] at h
          | some p => simp only [hx] at h ⊢; cases h; rfl
      · rw [dite_eq_right hp] at h ⊢
        cases ht : b.term with
        | jump e =>
          simp only [ht] at h ⊢
          exact takeEdge_append_stack f mem ctx fr inner callers fr.env e h
        | br cond w a b' t e =>
          simp only [ht] at h ⊢
          cases ha : a.eval fr.env with
          | none => simp [ha] at h
          | some va =>
            cases hb' : b'.eval fr.env with
            | none => simp [ha, hb'] at h
            | some vb =>
              simp only [ha, hb'] at h ⊢
              exact takeEdge_append_stack f mem ctx fr inner callers fr.env _ h
        | brOvf o x a b' ok ovf =>
          simp only [ht] at h ⊢
          cases ha : a.eval fr.env with
          | none => simp [ha] at h
          | some va =>
            cases hb' : b'.eval fr.env with
            | none => simp [ha, hb'] at h
            | some vb =>
              simp only [ha, hb'] at h ⊢
              exact takeEdge_append_stack f mem ctx fr inner callers _ _ h
        | ret as =>
          simp only [ht] at h ⊢
          cases he : Lir.evalArgs fr.env as with
          | none => simp [he] at h
          | some vals =>
            simp only [he] at h ⊢
            cases inner with
            | nil => cases h
            | cons caller rest' =>
              dsimp only at h ⊢
              cases hbp : Lir.bindParams caller.env caller.dsts vals with
              | none => simp [hbp] at h
              | some ρ =>
                simp only [hbp] at h ⊢
                cases h
                simp only [List.cons_append, hbp]
        | tail g as =>
          simp only [ht] at h ⊢
          cases he : Lir.evalArgs fr.env as >>= Lir.enter lp g with
          | none => simp [he] at h
          | some callee => simp only [he] at h ⊢; cases h; rfl
        | fail r => simp [ht] at h
        | trap => simp [ht] at h

private theorem step_fail_append_stack {lp : Lir.Program} {mem : Memory} {ctx : Word}
    {fr : Lir.Frame} {inner : List Lir.Frame} {r : Sem.Resource}
    (h : Lir.step lp { mem, ctx, stack := fr :: inner } = .fail r)
    (callers : List Lir.Frame) :
    Lir.step lp { mem, ctx, stack := fr :: (inner ++ callers) } = .fail r := by
  unfold Lir.step at h ⊢
  dsimp only at h ⊢
  cases hf : lp.funcs[fr.fn]? with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h ⊢
    cases hb : f.blocks[fr.label]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
      by_cases hp : fr.pos < b.body.size
      · rw [dite_eq_left hp] at h ⊢
        cases hst : b.body[fr.pos] <;> simp only [hst] at h <;> (split at h <;> cases h)
      · rw [dite_eq_right hp] at h ⊢
        cases ht : b.term with
        | fail r' => simp only [ht] at h ⊢; exact h
        | jump e =>
          simp only [ht] at h
          exact absurd h (takeEdge_ne_fail _ _ _ _ _ _ _)
        | br cond w a b' t e =>
          simp only [ht] at h
          cases ha : a.eval fr.env with
          | none => simp [ha] at h
          | some va =>
            cases hb' : b'.eval fr.env with
            | none => simp [ha, hb'] at h
            | some vb =>
              simp only [ha, hb'] at h
              exact absurd h (takeEdge_ne_fail _ _ _ _ _ _ _)
        | brOvf o x a b' ok ovf =>
          simp only [ht] at h
          cases ha : a.eval fr.env with
          | none => simp [ha] at h
          | some va =>
            cases hb' : b'.eval fr.env with
            | none => simp [ha, hb'] at h
            | some vb =>
              simp only [ha, hb'] at h
              exact absurd h (takeEdge_ne_fail _ _ _ _ _ _ _)
        | ret as =>
          simp only [ht] at h
          cases he : Lir.evalArgs fr.env as with
          | none => simp [he] at h
          | some vals =>
            simp only [he] at h
            cases inner with
            | nil => cases h
            | cons caller rest' =>
              dsimp only at h
              cases hbp : Lir.bindParams caller.env caller.dsts vals <;> simp [hbp] at h
        | tail g as =>
          simp only [ht] at h
          cases he : Lir.evalArgs fr.env as >>= Lir.enter lp g <;> simp [he] at h
        | trap => simp [ht] at h

theorem star_append_stack {lp : Lir.Program} {s t : Lir.State} {c : Nat}
    (hs : Sem.Star (Lir.semStep lp) s c t) (callers : List Lir.Frame) :
    Sem.Star (Lir.semStep lp) { s with stack := s.stack ++ callers } c
      { t with stack := t.stack ++ callers } := by
  induction hs with
  | refl => exact .refl _
  | @free s s' t c hstep _ ih =>
    rcases s with ⟨mem, ctx, stack⟩
    cases stack with
    | nil =>
      have hst := Lir.semStep_next.mp hstep
      simp [Lir.step] at hst
    | cons fr inner =>
      have hst := step_next_append_stack (Lir.semStep_next.mp hstep) callers
      exact .free (Lir.semStep_next.mpr hst) ih
  | @charge s s' t c hstep _ ih =>
    rcases s with ⟨mem, ctx, stack⟩
    cases stack with
    | nil =>
      have hst := Lir.semStep_next.mp hstep
      simp [Lir.step] at hst
    | cons fr inner =>
      have hst := step_next_append_stack (Lir.semStep_next.mp hstep) callers
      exact .charge (Lir.semStep_next.mpr hst) ih

theorem returns1_of_retAt_nil {lp : Lir.Program} {g : Nat} {env : Lir.Env} {mem mem' : Memory}
    {ctx rw : Word} {c : Nat} {fr : Lir.Frame}
    (hstar : Sem.Star (Lir.semStep lp)
      { mem, ctx, stack := [{ fn := g, label := 0, pos := 0, env }] } c
      { mem := mem', ctx, stack := [fr] })
    (hret : RetAt lp fr rw) :
    Returns1 lp g env mem ctx c rw mem' := by
  intro caller callers dst hdsts
  have h1 := star_append_stack hstar (caller :: callers)
  have h2 := Lir.star_of_step (retAt_return_cells (mem := mem') (ctx := ctx)
    (rest := callers) hret hdsts)
  simpa using h1.trans h2

theorem reaches_heap_of_failsHeap_nil {lp : Lir.Program} {g : Nat} {env : Lir.Env}
    {mem : Memory} {ctx : Word}
    (hf : FailsHeap lp { mem, ctx, stack := [{ fn := g, label := 0, pos := 0, env }] }) :
    ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.State.mk mem ctx ({ fn := g, label := 0, pos := 0, env } :: rest))
      (clock + c) (.resource .heap) := by
  obtain ⟨c, s', hstar, hfail⟩ := hf
  intro rest
  refine ⟨c, fun clock => ?_⟩
  have h1 := star_append_stack hstar rest
  rcases s' with ⟨mem', ctx', stack'⟩
  cases stack' with
  | nil =>
    have hst := Lir.semStep_fail.mp hfail
    simp [Lir.step] at hst
  | cons fr inner =>
    have hst := step_fail_append_stack (Lir.semStep_fail.mp hfail) rest
    have hfail' : Lir.semStep lp { mem := mem', ctx := ctx', stack := fr :: (inner ++ rest) } =
        .fail .heap := Lir.semStep_fail.mpr hst
    exact Sem.Reaches.of_final (by simpa using h1) (by rw [hfail']; exact .fail)
      (Nat.le_add_left c clock)

/-! ## `Fir`, `Lam.Prim`, and `Own` helpers -/

theorem natArgs_lits : ∀ ns : List Nat, Fir.natArgs (Fir.Descent.lits ns) = some ns
  | [] => rfl
  | n :: ns => by
    simp only [Fir.Descent.lits, List.map_cons, Fir.natArgs]
    have ih := natArgs_lits ns
    unfold Fir.Descent.lits at ih
    rw [ih]
    rfl

theorem arity_of_natPrim_sem {op : Lam.Prim} (hop : op ∈ Rt.NatCells.natPrims)
    {ns : List Nat} {r : Src.PrimResult} (h : op.sem ns = some r) :
    ns.length = op.arity := by
  have hmem : op = .natAdd ∨ op = .natSub ∨ op = .natMul ∨ op = .natDiv ∨ op = .natMod ∨
      op = .natPow ∨ op = .natGcd ∨ op = .natBeq ∨ op = .natBle ∨ op = .natLand ∨
      op = .natLor ∨ op = .natXor ∨ op = .natShl ∨ op = .natShr ∨ op = .natPred ∨
      op = .natBlt := by
    simpa [Rt.NatCells.natPrims] using hop
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lam.Prim.arity] at h ⊢

theorem natIn_of_incList {H0 H1 : Heap true} {vs : List RVal}
    (hinc : Own.Plain.incList H0 vs = some H1) (hHok : HeapOk H0) {v : RVal} :
    v.natIn H1 = v.natIn H0 := by
  cases v with
  | loc l =>
    have hcell := (incList_cell_exact hinc hHok).2 l
    simp only [RVal.natIn, hcell]
    cases hc : H0.cell? l with
    | none => rfl
    | some c =>
      cases c with
      | dead => rfl
      | live rc m b => cases m <;> rfl
  | lit l => cases l <;> rfl
  | ctor0 _ | erased => rfl

theorem natArgsIn_of_incList {H0 H1 : Heap true} {us : List RVal}
    (hinc : Own.Plain.incList H0 us = some H1) (hHok : HeapOk H0) :
    ∀ {vs : List RVal}, Own.Plain.natArgsIn H1 vs = Own.Plain.natArgsIn H0 vs
  | [] => rfl
  | v :: vs => by
    simp [Own.Plain.natArgsIn, natIn_of_incList hinc hHok, natArgsIn_of_incList hinc hHok]

theorem evalPrim_ctor0_primResult {F : Fir.Program} {T : Own.Tables}
    (hctors : T.ctors = F.ctors) (hknown : T.known = F.known)
    {H0 : Heap true} {op : Lam.Prim} {vs : List RVal} {c : Fir.CtorInfo}
    (heval : Own.Plain.evalPrim T H0 op vs = .ok (.ctor0 c, H0)) :
    ∃ ns b, Own.Plain.natArgsIn H0 vs = some ns ∧ op.sem ns = some (.bool b) ∧
      c.fieldless = true ∧ Fir.primResult F op (Fir.Descent.lits ns) = .ok (.ctor c []) := by
  cases hns : Own.Plain.natArgsIn H0 vs with
  | none => simp [Own.Plain.evalPrim, hns] at heval
  | some ns =>
    cases hsem : op.sem ns with
    | none => simp [Own.Plain.evalPrim, hns, hsem] at heval
    | some r =>
      cases r with
      | nat n =>
        simp only [Own.Plain.evalPrim, hns, hsem] at heval
        split at heval
        · cases heval
        · unfold Own.Plain.placeNat at heval
          split at heval <;> cases heval
      | bool b =>
        simp only [Own.Plain.evalPrim, hns, hsem] at heval
        generalize hk : (if b then T.known.boolTrue else T.known.boolFalse) = ok at heval
        cases ok with
        | none => cases heval
        | some key =>
          cases hc0 : Own.ctor0Of T key with
          | none => simp [hc0, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at heval
          | some u =>
            simp only [hc0, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind,
              Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, -⟩ := heval
            unfold Own.ctor0Of at hc0
            cases hof : Fir.CtorInfo.ofKey T.ctors key with
            | none => simp [hof] at hc0
            | some info =>
              simp only [hof] at hc0
              cases hfl : info.fieldless with
              | false => simp [hfl] at hc0
              | true =>
                simp only [hfl, ↓reduceIte, Option.some.injEq, RVal.ctor0.injEq] at hc0
                subst hc0
                refine ⟨ns, b, rfl, hsem, hfl, ?_⟩
                simp only [Fir.primResult, natArgs_lits, hsem, Fir.boolVal, ← hknown, hk,
                  Fir.Program.ctorInfo?, ← hctors, hof, Option.map_some, Sem.Result.ofOption]

theorem den_ctor0_eq {H : Heap true} (hHok : HeapOk H) {c : Fir.CtorInfo}
    (hfl : c.fieldless = true) {v : RVal} (hden : Own.Proof.Den H v (.ctor c [])) :
    v = .ctor0 c := by
  cases v with
  | ctor0 c' =>
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
      Fir.Val.ctor.injEq] at hden
    exact congrArg RVal.ctor0 hden.1
  | lit l =>
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | erased =>
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | loc l =>
    obtain ⟨rc, m, b, hc, ⟨n, -, hlit⟩ | ⟨-, ws, hctor, -⟩⟩ := Own.Proof.den_locN hden
    · cases hlit
    · cases hctor
      have har := (hHok l rc m b hc).2.2.2.1
      simp only [Fir.CtorInfo.fieldless, beq_iff_eq] at hfl
      omega

theorem den_nat_cases {H : Heap true} (hHok : HeapOk H) {v : RVal} {n : Nat}
    (hden : Own.Proof.Den H v (.lit (.nat n))) :
    v = .lit (.nat n) ∨
      ∃ l rc, v = .loc l ∧ H.cell? l = some (.live rc .dyn (Own.natBody n)) ∧ 2 ^ 63 ≤ n := by
  cases v with
  | lit l =>
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
      Fir.Val.lit.injEq] at hden
    exact .inl (congrArg RVal.lit hden)
  | ctor0 c =>
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | erased =>
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | loc l =>
    obtain ⟨rc, m, b, hc, ⟨n', hnc, hlit⟩ | ⟨-, ws, hctor, -⟩⟩ := Own.Proof.den_locN hden
    · cases hlit
      have hm : m = .dyn := (hHok l rc m b hc).1
      subst hm
      obtain ⟨hb, hge⟩ := Own.natCell?_eq_some (m := .dyn) hnc
      subst hb
      exact .inr ⟨l, rc, rfl, hc, hge⟩
    · cases hctor

/-! ## Heap balance, reachability, compaction, and re-indexing -/

private theorem total_eq_sum_range (f : Cell → Nat) (xs : List Cell) :
    total f xs = ((List.range xs.length).map fun i => (xs[i]?).elim 0 f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, List.getElem?_cons_zero, Option.elim_some, List.getElem?_cons_succ,
      List.sum_cons, ih]

private theorem edgeCount_eq_sum (H : Heap true) (k : Nat) :
    edgeCount H k = ((List.range H.size).map fun i => (H.cell? i).elim 0 (fieldRefs k)).sum := by
  simpa [edgeCount, Heap.size, Heap.cell?] using total_eq_sum_range (fieldRefs k) H.cells.toList

private theorem sum_range_congr {n m : Nat} (hnm : n ≤ m) {f g : Nat → Nat}
    (heq : ∀ i, i < n → f i = g i) (hzero : ∀ i, n ≤ i → i < m → g i = 0) :
    ((List.range n).map f).sum = ((List.range m).map g).sum := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ m ih =>
    by_cases hle : n ≤ m
    · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, hzero m hle (Nat.lt_succ_self m), Nat.add_zero]
      exact ih hle (fun i hi hlt => hzero i hi (Nat.lt_succ_of_lt hlt))
    · have hnm' : n = m + 1 := by omega
      subst hnm'
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, heq m (Nat.lt_succ_self m)]
      have hsub := sum_range_congr (n := m) (m := m) (Nat.le_refl m)
        (fun i hi => heq i (Nat.lt_succ_of_lt hi)) (fun i hi hlt => by omega)
      rw [hsub]

private theorem edgeCount_eq_of_fieldRefs {H1 H2 : Heap true} (hsz : H1.size ≤ H2.size) (k : Nat)
    (heq : ∀ i, i < H1.size → (H1.cell? i).elim 0 (fieldRefs k) = (H2.cell? i).elim 0 (fieldRefs k))
    (hzero : ∀ i, H1.size ≤ i → i < H2.size → (H2.cell? i).elim 0 (fieldRefs k) = 0) :
    edgeCount H1 k = edgeCount H2 k := by
  rw [edgeCount_eq_sum, edgeCount_eq_sum]
  exact sum_range_congr hsz heq hzero

private theorem refsIn_pos_mem {k : Nat} : ∀ {xs : List RVal}, 0 < refsIn k xs → RVal.loc k ∈ xs
  | [], h => by simp [refsIn] at h
  | v :: xs, h => by
    simp only [refsIn] at h
    by_cases hv : v = .loc k
    · subst hv; exact List.mem_cons_self
    · simp only [hv, ↓reduceIte, Nat.zero_add] at h
      exact List.mem_cons_of_mem _ (refsIn_pos_mem h)

private theorem edgeCount_pos_exists {H : Heap true} {k : Nat} (h : 0 < edgeCount H k) :
    ∃ p rc m b, H.cell? p = some (.live rc m b) ∧ RVal.loc k ∈ b.fields := by
  rw [edgeCount_eq_sum] at h
  have hex : ∃ i ∈ List.range H.size, 0 < (H.cell? i).elim 0 (fieldRefs k) := by
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ x ∈ (List.range H.size).map (fun i => (H.cell? i).elim 0 (fieldRefs k)),
        x = 0 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hle : ¬ (0 < (H.cell? i).elim 0 (fieldRefs k)) := fun hp => hno ⟨i, hi, hp⟩
      omega
    have hsum_zero : ∀ L : List Nat, (∀ x ∈ L, x = 0) → L.sum = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hL
        simp [hL a List.mem_cons_self, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    have hsum := hsum_zero _ hall
    omega
  obtain ⟨p, -, hp⟩ := hex
  cases hc : H.cell? p with
  | none => simp [hc] at hp
  | some cell =>
    cases cell with
    | dead => simp [hc, fieldRefs] at hp
    | live rc m b =>
      simp only [hc, Option.elim_some, fieldRefs] at hp
      exact ⟨p, rc, m, b, hc, refsIn_pos_mem hp⟩

theorem balance_of_incList {H0 H1 : Heap true} {vs : List RVal} {ext : Nat → Nat}
    (hHok : HeapOk H0) (hinc : Own.Plain.incList H0 vs = some H1)
    (hbal1 : Balance H1 (fun k => ext k + refsIn k vs) []) :
    Balance H0 ext [] := by
  obtain ⟨hsz, hcell⟩ := incList_cell_exact hinc hHok
  have hedge : ∀ k, edgeCount H0 k = edgeCount H1 k := fun k =>
    edgeCount_eq_of_fieldRefs (Nat.le_of_eq hsz.symm) k (fun i _ => by
      rw [hcell i]
      cases H0.cell? i with
      | none => rfl
      | some c => cases c with
        | dead => rfl
        | live rc m b => cases m <;> rfl) (fun i h1 h2 => by omega)
  intro k
  have hb := hbal1 k
  simp only [refsIn, Nat.add_zero] at hb ⊢
  rw [← hedge k] at hb
  have hc := hcell k
  cases h0 : H0.cell? k with
  | none =>
    rw [h0] at hc
    simp only [dynCount, h0, hc] at hb ⊢
    omega
  | some c =>
    cases c with
    | dead =>
      rw [h0] at hc
      simp only [dynCount, h0, hc] at hb ⊢
      omega
    | live rc m b =>
      cases m with
      | static =>
        rw [h0] at hc
        simp only [dynCount, h0, hc] at hb ⊢
        omega
      | dyn =>
        rw [h0] at hc
        simp only [dynCount, h0, hc] at hb ⊢
        omega

theorem reachable_of_live {H : Heap true} {ext : Nat → Nat}
    (hHok : HeapOk H) (hbal : Balance H ext []) :
    ∀ l rc m b, H.cell? l = some (.live rc m b) → Own.Plain.ReachableFrom H ext (.loc l) := by
  intro l
  have main : ∀ d l, H.size - l = d →
      ∀ rc m b, H.cell? l = some (.live rc m b) → Own.Plain.ReachableFrom H ext (.loc l) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro l hd rc m b hc
      have hl := Own.Proof.cell?_some hc
      have hdyn := (hHok l rc m b hc).1
      have hpos := (hHok l rc m b hc).2.1
      subst hdyn
      have hb := hbal l
      simp only [dynCount, hc, refsIn, Nat.add_zero] at hb
      by_cases he : 0 < ext l
      · exact .root he
      · have hedge : 0 < edgeCount H l := by omega
        obtain ⟨p, rcp, mp, bp, hcp, hmem⟩ := edgeCount_pos_exists hedge
        have hp_lt := Own.Proof.cell?_some hcp
        have hlp : l < p := (hHok p rcp mp bp hcp).2.2.2.2 l hmem
        exact .field (ih (H.size - p) (by omega) p rfl rcp mp bp hcp) hcp hmem
  exact main (H.size - l) l rfl

theorem live_preserved_from_H0 {H0 H1 H' : Heap true} {vs : List RVal} {ext : Nat → Nat}
    (hHok : HeapOk H0) (hinc : Own.Plain.incList H0 vs = some H1)
    (hbal1 : Balance H1 (fun k => ext k + refsIn k vs) [])
    (hreach : Own.Plain.ReachablePreserved H1 H' ext) :
    ∀ l rc0 m b, H0.cell? l = some (.live rc0 m b) →
      ∃ rc', H'.cell? l = some (.live rc' m b) := by
  have hbal0 := balance_of_incList hHok hinc hbal1
  have hsz := (incList_cell_exact hinc hHok).1
  have hrp01 : Own.Plain.ReachablePreserved H0 H1 ext :=
    ⟨Nat.le_of_eq hsz.symm, fun l r m b _ hc => incList_live_fwd hHok hinc hc⟩
  intro l rc0 m b hc0
  have hr0 := reachable_of_live hHok hbal0 l rc0 m b hc0
  have hr1 := Own.Plain.ReachableFrom.transport hrp01 hr0
  obtain ⟨r1, hc1⟩ := incList_live_fwd hHok hinc hc0
  exact hreach.2 l r1 m b hr1 hc1

theorem only_H0_or_leaf_live {H0 H' : Heap true} {ext : Nat → Nat} {rv : RVal}
    (hHok0 : HeapOk H0) (hHok' : HeapOk H')
    (hbal0 : Balance H0 ext []) (hbal' : Balance H' (fun k => ext k + refsIn k [rv]) [])
    (hpres : ∀ l rc0 m b, H0.cell? l = some (.live rc0 m b) →
      ∃ rc', H'.cell? l = some (.live rc' m b))
    (hleaf : ∀ l, rv = .loc l → ∀ rc m b, H'.cell? l = some (.live rc m b) →
      ∀ k, RVal.loc k ∉ b.fields) :
    ∀ l rc m b, H'.cell? l = some (.live rc m b) → rv ≠ .loc l →
      ∃ rc0, H0.cell? l = some (.live rc0 .dyn b) := by
  have main : ∀ d l, H'.size - l = d →
      ∀ rc m b, H'.cell? l = some (.live rc m b) → rv ≠ .loc l →
        ∃ rc0, H0.cell? l = some (.live rc0 .dyn b) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro l hd rc m b hc' hne
      have hl' := Own.Proof.cell?_some hc'
      have hm' := (hHok' l rc m b hc').1
      have hpos' := (hHok' l rc m b hc').2.1
      subst hm'
      have from_H0_dyn : 0 < dynCount H0 l → ∃ rc0, H0.cell? l = some (.live rc0 .dyn b) := by
        intro hpos0
        cases hc0 : H0.cell? l with
        | none => simp [dynCount, hc0] at hpos0
        | some cell =>
          cases cell with
          | dead => simp [dynCount, hc0] at hpos0
          | live rc0 m0 b0 =>
            have hm0 := (hHok0 l rc0 m0 b0 hc0).1
            subst hm0
            obtain ⟨rc1, hc1⟩ := hpres l rc0 .dyn b0 hc0
            rw [hc'] at hc1
            cases hc1
            exact ⟨rc0, rfl⟩
      have hb' := hbal' l
      simp only [dynCount, hc', refsIn, hne, ↓reduceIte, Nat.add_zero] at hb'
      by_cases he : 0 < ext l
      · have hb0 := hbal0 l
        simp only [refsIn, Nat.add_zero] at hb0
        exact from_H0_dyn (by omega)
      · have hedge' : 0 < edgeCount H' l := by omega
        obtain ⟨p, rcp, mp, bp, hcp', hmem⟩ := edgeCount_pos_exists hedge'
        have hp_lt' := Own.Proof.cell?_some hcp'
        have hlp : l < p := (hHok' p rcp mp bp hcp').2.2.2.2 l hmem
        have hneP : rv ≠ .loc p := fun hEq => hleaf p hEq rcp mp bp hcp' l hmem
        obtain ⟨rc0p, hcp0⟩ := ih (H'.size - p) (by omega) p rfl rcp mp bp hcp' hneP
        have hposRef : 0 < refsIn l bp.fields := Own.Rc.refsIn_pos hmem
        have hleEdge : refsIn l bp.fields ≤ edgeCount H0 l := Own.Rc.refsIn_fields_le hcp0 l
        have hb0 := hbal0 l
        simp only [refsIn, Nat.add_zero] at hb0
        exact from_H0_dyn (by omega)
  intro l rc m b hc' hne
  exact main (H'.size - l) l rfl rc m b hc' hne

/-- Trimming dead cells above `H_target.size` preserves `UnifiedAllocatorReady`. -/
theorem ready_trim {H' H_target : Heap true} {addresses : AddressMap} {mem : Memory}
    {ext' : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H' addresses mem ext' ctx base bump limit slots lists)
    (hsz : H_target.size ≤ H'.size)
    (hagree : ∀ l, l < H_target.size → H'.cell? l = H_target.cell? l)
    (hdead : ∀ l rc m b, H'.cell? l = some (.live rc m b) → l < H_target.size) :
    UnifiedAllocatorReady H_target addresses mem ext' ctx base bump limit slots lists := by
  have hcell_live : ∀ l rc m b, H_target.cell? l = some (.live rc m b) ↔
      H'.cell? l = some (.live rc m b) := by
    intro l rc m b
    constructor
    · intro h
      have hl := Own.Proof.cell?_some h
      rw [hagree l hl]; exact h
    · intro h
      have hl := hdead l rc m b h
      rw [← hagree l hl]; exact h
  have hdyn : ∀ l, dynCount H_target l = dynCount H' l := by
    intro l
    by_cases hl : l < H_target.size
    · simp [dynCount, hagree l hl]
    · have hnone : H_target.cell? l = none := by
        simp only [Heap.cell?, Heap.size] at hl ⊢
        exact Array.getElem?_eq_none (Nat.le_of_not_lt hl)
      have hnd : dynCount H' l = 0 := by
        unfold dynCount
        cases hc : H'.cell? l with
        | none => rfl
        | some c => cases c with
          | dead => rfl
          | live rc m b => exact absurd (hdead l rc m b hc) hl
      rw [hnd]
      simp [dynCount, hnone]
  have hedge : ∀ k, edgeCount H_target k = edgeCount H' k := fun k =>
    edgeCount_eq_of_fieldRefs hsz k (fun i hi => by rw [hagree i hi]) (fun i hge _ => by
      cases hc : H'.cell? i with
      | none => rfl
      | some c => cases c with
        | dead => rfl
        | live rc m b => exact absurd (hdead i rc m b hc) (Nat.not_lt.mpr hge))
  have hid := hready.idle
  refine {
    idle := {
      balance := fun l => by
        have hb := hid.balance l
        rw [hdyn l, hedge l]
        exact hb
      fields_live := fun l rc b ch hc hm => by
        obtain ⟨rc', b', hc'⟩ := hid.fields_live l rc b ch ((hcell_live l rc .dyn b).mp hc) hm
        exact ⟨rc', b', (hcell_live ch rc' .dyn b').mpr hc'⟩
      bounds := hid.bounds
      slot_valid := hid.slot_valid
      slot_disjoint := hid.slot_disjoint
      slot_accounted := hid.slot_accounted
      slot_live := fun s hs l hk => by
        obtain ⟨rc, b, hc, ha, hlc⟩ := hid.slot_live s hs l hk
        exact ⟨rc, b, (hcell_live l rc .dyn b).mpr hc, ha, hlc⟩
      placed := fun l rc m b hc => hid.placed l rc m b ((hcell_live l rc m b).mp hc)
      slot_pending := fun s hs l suf pred hk => by
        obtain ⟨earlier, frame, tail, hnil, _⟩ := (hid.pending_exact s hs l suf pred).mp hk
        cases earlier <;> simp at hnil
      cursors := hid.cursors
      cursor_distinct := hid.cursor_distinct
      cursors_placed := hid.cursors_placed
      pending_exact := hid.pending_exact
      free_exact := hid.free_exact
      free_distinct := hid.free_distinct
      free_placed := hid.free_placed
      free_chains := hid.free_chains
      free_heads := hid.free_heads
      head_writable := hid.head_writable
      context_lower := hid.context_lower
      context_fit := hid.context_fit
      context_before := hid.context_before }
    bump_aligned := hready.bump_aligned
    bump_word := hready.bump_word
    limit_word := hready.limit_word
    bump_writable := hready.bump_writable
    arena_access := hready.arena_access }

/-- Re-indexing a single live slot from `l_ret` to `l_new`. -/
def reindexSlot (l_ret l_new : Nat) (s : Slot) : Slot :=
  match s.kind with
  | .live l => if l = l_ret then { s with kind := .live l_new } else s
  | _ => s

private theorem reindexSlot_addr_cls (l_ret l_new : Nat) (s : Slot) :
    (reindexSlot l_ret l_new s).address = s.address ∧
    (reindexSlot l_ret l_new s).cls = s.cls := by
  unfold reindexSlot
  cases s.kind with
  | live l => by_cases h : l = l_ret <;> simp [h]
  | pending _ _ _ => exact ⟨rfl, rfl⟩
  | free => exact ⟨rfl, rfl⟩
  | reserved => exact ⟨rfl, rfl⟩

private theorem reindexSlot_free_iff (l_ret l_new : Nat) (s : Slot) :
    (reindexSlot l_ret l_new s).kind = .free ↔ s.kind = .free := by
  unfold reindexSlot
  cases hk : s.kind with
  | live l => by_cases h : l = l_ret <;> simp [h, hk]
  | pending _ _ _ => simp [hk]
  | free => simp [hk]
  | reserved => simp [hk]

/-- Re-indexing a fresh canonical `Nat` leaf cell from `l_ret` to `H0.size` preserves
`UnifiedAllocatorReady`. -/
theorem ready_reindex_natLeaf {H0 H' : Heap true} {addresses' : AddressMap} {mem' : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots' : List Slot} {lists' : Nat → List Word}
    {l_ret n : Nat}
    (hready : UnifiedAllocatorReady H' addresses' mem'
      (fun k => ext k + refsIn k [.loc l_ret]) ctx base bump limit slots' lists')
    (hHok0 : HeapOk H0) (hbal0 : Balance H0 ext [])
    (hnot0 : ∀ rc m b, H0.cell? l_ret ≠ some (.live rc m b))
    (hlret : H'.cell? l_ret = some (.live 1 .dyn (Own.natBody n)))
    (hagree : ∀ l rc m b, l ≠ l_ret →
      (H'.cell? l = some (.live rc m b) ↔ H0.cell? l = some (.live rc m b))) :
    let H_new := (H0.alloc .rc (Own.natBody n)).2
    let addresses_new : AddressMap := fun l =>
      if l = H0.size then addresses' l_ret else addresses' l
    let slots_new : List Slot := slots'.map (reindexSlot l_ret H0.size)
    UnifiedAllocatorReady H_new addresses_new mem'
      (fun k => ext k + refsIn k [.loc H0.size]) ctx base bump limit slots_new lists' := by
  intro H_new addresses_new slots_new
  have hid := hready.idle
  have hsz_new : H_new.cells.size = H0.size + 1 := Own.Proof.alloc_size .rc H0 (Own.natBody n)
  have hcell_lt : ∀ l, l < H0.size → H_new.cell? l = H0.cell? l :=
    fun l hl => (Own.Proof.Ext.alloc .rc H0 (Own.natBody n)).2 l hl
  have hcell_at : H_new.cell? H0.size = some (.live 1 .dyn (Own.natBody n)) :=
    Own.Proof.alloc_cell .rc H0 (Own.natBody n)
  have hcell_gt : ∀ l, H0.size < l → H_new.cell? l = none := fun l hl => by
    simp only [Heap.cell?]
    exact Array.getElem?_eq_none (by omega)
  have hpend_false : ∀ s ∈ slots', ∀ l suf pred, s.kind ≠ .pending l suf pred := by
    intro s hs l suf pred hk
    obtain ⟨earlier, _, _, hnil, _⟩ := (hid.pending_exact s hs l suf pred).mp hk
    cases earlier <;> simp at hnil
  have hbal_new : Balance H_new (fun k => ext k + refsIn k [.loc H0.size]) [] := by
    have hb0 : Balance H0 ext (Own.natBody n).fields := fun k => by
      simpa [Own.natBody, refsIn] using hbal0 k
    have hb1 := Own.Rc.balance_alloc hb0
    intro k
    have h : dynCount H_new k = ext k + refsIn k [.loc H0.size] + edgeCount H_new k := hb1 k
    simp only [refsIn] at h ⊢
    omega
  refine {
    idle := {
      balance := by simpa [unifiedCursorTokens] using hbal_new
      fields_live := fun l rc b ch hc hm => by
        by_cases hlt : l < H0.size
        · rw [hcell_lt l hlt] at hc
          have hch_lt : ch < l := (hHok0 l rc .dyn b hc).2.2.2.2 ch hm
          have hne : l ≠ l_ret := fun hEq => hnot0 rc .dyn b (hEq ▸ hc)
          have hc' := (hagree l rc .dyn b hne).mpr hc
          obtain ⟨rc', b', hch'⟩ := hid.fields_live l rc b ch hc' hm
          have hneCh : ch ≠ l_ret := fun hEq => by
            have hpos := Own.Rc.refsIn_pos hm
            have hle := Own.Rc.refsIn_fields_le hc ch
            have hb := hbal0 ch
            simp only [refsIn, Nat.add_zero] at hb
            have hdynPos : 0 < dynCount H0 ch := by omega
            cases hc0 : H0.cell? ch with
            | none => simp [dynCount, hc0] at hdynPos
            | some cell => cases cell with
              | dead => simp [dynCount, hc0] at hdynPos
              | live rcc mc bc => exact hnot0 rcc mc bc (hEq ▸ hc0)
          have hch0 := (hagree ch rc' .dyn b' hneCh).mp hch'
          exact ⟨rc', b', by rw [hcell_lt ch (by omega)]; exact hch0⟩
        · by_cases heq : l = H0.size
          · subst heq
            rw [hcell_at] at hc; cases hc
            simp [Own.natBody] at hm
          · rw [hcell_gt l (by omega)] at hc; cases hc
      bounds := hid.bounds
      slot_valid := fun s hs => by
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
        rw [(reindexSlot_addr_cls l_ret H0.size s0).1, (reindexSlot_addr_cls l_ret H0.size s0).2]
        exact hid.slot_valid s0 hs0
      slot_disjoint := fun i j si sj hi hj hij => by
        simp only [slots_new, List.getElem?_map, Option.map_eq_some_iff] at hi hj
        obtain ⟨si0, hsi0, rfl⟩ := hi
        obtain ⟨sj0, hsj0, rfl⟩ := hj
        rw [(reindexSlot_addr_cls l_ret H0.size si0).1, (reindexSlot_addr_cls l_ret H0.size si0).2,
          (reindexSlot_addr_cls l_ret H0.size sj0).1, (reindexSlot_addr_cls l_ret H0.size sj0).2]
        exact hid.slot_disjoint i j si0 sj0 hsi0 hsj0 hij
      slot_accounted := fun k h1 h2 => by
        obtain ⟨s0, hs0, ha1, ha2⟩ := hid.slot_accounted k h1 h2
        refine ⟨reindexSlot l_ret H0.size s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩, ?_, ?_⟩
        · rw [(reindexSlot_addr_cls l_ret H0.size s0).1]; exact ha1
        · rw [(reindexSlot_addr_cls l_ret H0.size s0).1,
            (reindexSlot_addr_cls l_ret H0.size s0).2]; exact ha2
      slot_live := fun s hs l hk => by
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
        unfold reindexSlot at hk ⊢
        cases hk0 : s0.kind with
        | free => simp [hk0] at hk
        | reserved => simp [hk0] at hk
        | pending _ _ _ => simp [hk0] at hk
        | live l0 =>
          simp only [hk0] at hk ⊢
          by_cases hlr : l0 = l_ret
          · subst l0
            simp only [↓reduceIte, SlotKind.live.injEq] at hk ⊢
            subst hk
            obtain ⟨rc', b', hc', ha', hlc'⟩ := hid.slot_live s0 hs0 l_ret hk0
            rw [hlret] at hc'; cases hc'
            refine ⟨1, Own.natBody n, hcell_at, by simp [addresses_new, ha'], ?_⟩
            exact hlc'.map_congr (fun v hv => by
              simp only [Own.natBody, List.mem_singleton] at hv
              subst hv; rfl)
          · simp only [hlr, ↓reduceIte, hk0, SlotKind.live.injEq] at hk ⊢
            subst hk
            obtain ⟨rc', b', hc', ha', hlc'⟩ := hid.slot_live s0 hs0 l0 hk0
            have hc0 := (hagree l0 rc' .dyn b' hlr).mp hc'
            have hlt : l0 < H0.size := Own.Proof.cell?_some hc0
            refine ⟨rc', b', by rw [hcell_lt l0 hlt]; exact hc0,
              by simp [addresses_new, Nat.ne_of_lt hlt, ha'], ?_⟩
            exact hlc'.map_congr (fun v hv => by
              cases v with
              | loc c =>
                have hcl : c < l0 := (hHok0 l0 rc' .dyn b' hc0).2.2.2.2 c hv
                simp [valueWord, addresses_new, Nat.ne_of_lt (Nat.lt_trans hcl hlt)]
              | lit lit => cases lit <;> rfl
              | ctor0 _ | erased => rfl)
      placed := fun l rc m b hc => by
        by_cases hlt : l < H0.size
        · rw [hcell_lt l hlt] at hc
          have hne : l ≠ l_ret := fun hEq => hnot0 rc m b (hEq ▸ hc)
          have hc' := (hagree l rc m b hne).mpr hc
          obtain ⟨rfl, s0, hs0, hsk⟩ := hid.placed l rc m b hc'
          refine ⟨rfl, s0, List.mem_map.mpr ⟨s0, hs0, ?_⟩, hsk⟩
          simp [reindexSlot, hsk, hne]
        · by_cases heq : l = H0.size
          · subst heq
            rw [hcell_at] at hc; cases hc
            obtain ⟨-, s0, hs0, hsk⟩ := hid.placed l_ret 1 .dyn (Own.natBody n) hlret
            exact ⟨rfl, { s0 with kind := .live H0.size },
              List.mem_map.mpr ⟨s0, hs0, by simp [reindexSlot, hsk]⟩, rfl⟩
          · rw [hcell_gt l (by omega)] at hc; cases hc
      slot_pending := fun s hs l suf pred hk => by
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
        unfold reindexSlot at hk
        cases hk0 : s0.kind with
        | live l0 => simp only [hk0] at hk; split at hk <;> simp [hk0] at hk
        | free => simp [hk0] at hk
        | reserved => simp [hk0] at hk
        | pending l1 suf1 pred1 => exact absurd hk0 (hpend_false s0 hs0 l1 suf1 pred1)
      cursors := hid.cursors
      cursor_distinct := hid.cursor_distinct
      cursors_placed := fun earlier _ _ hnil => by cases earlier <;> simp at hnil
      pending_exact := fun s hs l suf pred => by
        constructor
        · intro hk
          obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
          unfold reindexSlot at hk
          cases hk0 : s0.kind with
          | live l0 => simp only [hk0] at hk; split at hk <;> simp [hk0] at hk
          | free => simp [hk0] at hk
          | reserved => simp [hk0] at hk
          | pending l1 suf1 pred1 => exact absurd hk0 (hpend_false s0 hs0 l1 suf1 pred1)
        · rintro ⟨earlier, _, _, hnil, _⟩; cases earlier <;> simp at hnil
      free_exact := fun s hs => by
        obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
        rw [reindexSlot_free_iff l_ret H0.size s0, (reindexSlot_addr_cls l_ret H0.size s0).1,
          (reindexSlot_addr_cls l_ret H0.size s0).2]
        exact hid.free_exact s0 hs0
      free_distinct := hid.free_distinct
      free_placed := fun cls addr ha => by
        obtain ⟨s0, hs0, haddr, hcls, hfk⟩ := hid.free_placed cls addr ha
        exact ⟨s0, List.mem_map.mpr ⟨s0, hs0, by simp [reindexSlot, hfk]⟩, haddr, hcls, hfk⟩
      free_chains := hid.free_chains
      free_heads := hid.free_heads
      head_writable := hid.head_writable
      context_lower := hid.context_lower
      context_fit := hid.context_fit
      context_before := hid.context_before }
    bump_aligned := hready.bump_aligned
    bump_word := hready.bump_word
    limit_word := hready.limit_word
    bump_writable := hready.bump_writable
    arena_access := hready.arena_access }

/-- Trimming an immediate-returning `CellsReturned` directly back to `H0` as a `SlowStep`. -/
private theorem slowStep_trim_imm {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H0 H1 : Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    {vs : List RVal} {logical : Fir.Val} {ctors : List Lam.CtorInfo}
    {retUniq : Bool} {priv : Nat → Prop} {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (hHok0 : HeapOk H0) (hinc : Own.Plain.incList H0 vs = some H1)
    (hslow1 : SlowHeap (ArrBodyCtorOk (arrTablesOf P pairs)) H1 addresses mem
      (fun k => ext k + refsIn k vs) ctx base bump limit regionBytes slots lists)
    (after : CellsReturned P pairs lp H1 addresses mem ext ctx base limit regionBytes logical
      ctors retUniq priv retW retWord retShape strictCtor0 retDun)
    (himm : ∀ l, after.value ≠ .loc l) :
    SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H1 addresses mem H0 after.addresses after.memory
      ext ctx base after.bump limit regionBytes after.slots after.lists := by
  have hHok' := after.state.arr.ordered
  have hbal0 := balance_of_incList hHok0 hinc hslow1.balance
  have hbal' : Balance after.heap (fun l => ext l + refsIn l [after.value]) [] :=
    (Own.Rc.balance_hold (active := []) (held := [after.value])).mp after.balance
  have hrefs0 : ∀ l, refsIn l [after.value] = 0 := fun l => by simp [refsIn, himm l]
  have hbal_ext : Balance after.heap ext [] := fun l => by
    simpa [hrefs0 l] using hbal' l
  have hpres := live_preserved_from_H0 hHok0 hinc hslow1.balance after.reachable
  have hsz1 : H1.size = H0.size := (incList_cell_exact hinc hHok0).1
  have hsz0' : H0.size ≤ after.heap.size := hsz1 ▸ after.history.growth
  have honly := only_H0_or_leaf_live hHok0 hHok' hbal0 hbal' hpres
    (fun l h => absurd h (himm l))
  have hdead : ∀ l rc m b, after.heap.cell? l = some (.live rc m b) → l < H0.size :=
    fun l rc m b hc => Own.Proof.cell?_some (honly l rc m b hc (himm l)).choose_spec
  have hedge : ∀ l, edgeCount H0 l = edgeCount after.heap l := fun l =>
    edgeCount_eq_of_fieldRefs hsz0' l (fun i _ => by
      cases hc0 : H0.cell? i with
      | none =>
        cases hc1 : after.heap.cell? i with
        | none => rfl
        | some c => cases c with
          | dead => rfl
          | live rc m b =>
            obtain ⟨rc0, h0⟩ := honly i rc m b hc1 (himm i)
            rw [hc0] at h0; cases h0
      | some c => cases c with
        | dead =>
          cases hc1 : after.heap.cell? i with
          | none => rfl
          | some c' => cases c' with
            | dead => rfl
            | live rc m b =>
              obtain ⟨rc0, h0⟩ := honly i rc m b hc1 (himm i)
              rw [hc0] at h0; cases h0
        | live rc0 m0 b0 =>
          obtain ⟨rc1, hc1⟩ := hpres i rc0 m0 b0 hc0
          simp [hc1, fieldRefs]) (fun i hge _ => by
      cases hc1 : after.heap.cell? i with
      | none => rfl
      | some c => cases c with
        | dead => rfl
        | live rc m b => exact absurd (hdead i rc m b hc1) (Nat.not_lt.mpr hge))
  have hagree : ∀ l, l < H0.size → after.heap.cell? l = H0.cell? l := fun l hl => by
    cases hc0 : H0.cell? l with
    | none =>
      have hlt : l < H0.cells.size := hl
      rw [Heap.cell?, Array.getElem?_eq_getElem hlt] at hc0; cases hc0
    | some c => cases c with
      | dead =>
        cases hc1 : after.heap.cell? l with
        | none =>
          have hlt' : l < after.heap.cells.size := Nat.lt_of_lt_of_le hl hsz0'
          rw [Heap.cell?, Array.getElem?_eq_getElem hlt'] at hc1; cases hc1
        | some c' => cases c' with
          | dead => rfl
          | live rc m b =>
            obtain ⟨rc0, h0⟩ := honly l rc m b hc1 (himm l)
            rw [hc0] at h0; cases h0
      | live rc0 m0 b0 =>
        have hm0 := (hHok0 l rc0 m0 b0 hc0).1; subst hm0
        obtain ⟨rc1, hc1⟩ := hpres l rc0 .dyn b0 hc0
        have hb0 := hbal0 l
        have hb1 := hbal_ext l
        simp only [dynCount, hc0, hc1, refsIn, Nat.add_zero, hedge l] at hb0 hb1
        have hrc : rc1 = rc0 := by omega
        rw [hc1, hrc]
  have hready0 := ready_trim after.state.arr.ready hsz0' hagree hdead
  have hready0' : UnifiedAllocatorReady H0 after.addresses after.memory ext ctx base
      after.bump limit after.slots after.lists := by
    refine hready0.congr_external (funext fun l => ?_)
    simp [Own.Rc.holdRoots, hrefs0 l]
  exact {
    inv := {
      ready := hready0'
      ordered := hHok0
      balance := balance_of_ready hready0'
      bodies := fun l rc m b hc => by
        have hl := Own.Proof.cell?_some hc
        exact after.state.arr.compatible l rc m b (by rw [hagree l hl]; exact hc)
      extent := after.state.arr.extent
      packed := fun l w rc m b hc harr hk => by
        have hl := Own.Proof.cell?_some hc
        exact after.state.packed l w rc m b (by rw [hagree l hl]; exact hc) harr hk }
    addrs := fun l rc m b hc => after.history.retained l (Own.Proof.cell?_some hc)
    retained := after.history.retained
    kinds := fun l rc m b k hl hc hk =>
      after.arrKinds l rc m b k hl (by rw [hagree l (by omega)]; exact hc) hk }

/-! ## Semantic equations and library simulation interface -/

/-- **Semantic equations of the slow-path library entries in `F`**: every slow entry `g` of a
`Nat` primitive `op` is exported by `F`, and whenever `Fir.primResult F op (lits ns) = .ok v`,
every terminating `Fir.run` of `g` on `lits ns` returns `.ok v`. -/
structure NatLibEqns (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : Prop where
  exported : ∀ op ∈ Rt.NatCells.natPrims, ∀ g, slow.entry op = some g → g ∈ F.exports
  eq : ∀ op ∈ Rt.NatCells.natPrims, ∀ g, slow.entry op = some g →
    ∀ ns v, Fir.primResult F op (Fir.Descent.lits ns) = .ok v →
      ∀ k, Fir.run F k g (Fir.Descent.lits ns) ≠ .timeout →
        Fir.run F k g (Fir.Descent.lits ns) = .ok v

/-- **Simulation contract for entering a slow-path library entry on `cellsStage`**: entering a
library entry `g` (`slow.entry op = some g`, exported by `F`) with argument values `vs` holding
naturals `ns` from a `SlowHeap` state on `H1` produces `CellsResultAt` on `cellsStage` matching
`Fir.run F (clock + 1) g (lits ns)` at every clock. -/
def LibEntrySim (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (rs : List (Fir.FunId × String)) (entry : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  ∀ {op : Lam.Prim}, op ∈ Rt.NatCells.natPrims →
  ∀ {g : Nat}, slow.entry op = some g → g ∈ F.exports →
  ∀ {sourceG : Fir.Fun}, F.fun? g = some sourceG →
  ∀ (H1 : Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
    (ctx base bump limit : Word) (regionBytes : Nat) (slots : List Slot)
    (lists : Nat → List Word) (vs : List RVal) (ws : List Word) (ns : List Nat),
    ListRel (CellWord addresses) vs ws →
    Own.Plain.natArgsIn H1 vs = some ns →
    ns.length = sourceG.params.length →
    SlowHeap (ArrBodyCtorOk (arrTablesOf P pairs)) H1 addresses mem
      (fun k => ext k + refsIn k vs) ctx base bump limit regionBytes slots lists →
    let lp := cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll
    ∃ gF env, lp.funcs[g]? = some gF ∧ Lir.bindParams {} gF.params ws = some env ∧
      ∀ clock, CellsResultAt P pairs lp H1 addresses mem ext ctx base limit regionBytes clock
        { mem, ctx, stack := [{ fn := g, label := 0, pos := 0, env }] } []
        (Fir.run F (clock + 1) g (Fir.Descent.lits ns))
        F.ctors (uniqs.getD g ([], false)).2 (fun _ => False) none false
        ((cellsL F P).cert, ((cellsL F P).cert.fn g).ret)
        (!Own.Plain.mapHasEnsureUnique bodies)
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD g ([], false)).2

private theorem fun_arity_of_run_ok {F : Fir.Program} {k g : Nat} {args : List Fir.Val}
    {v : Fir.Val} (h : Fir.run F k g args = .ok v) :
    ∃ fd, F.fun? g = some fd ∧ args.length = fd.params.length := by
  rw [Fir.run_eq] at h
  unfold Fir.evalCall at h
  cases hfd : F.fun? g with
  | none => simp [hfd] at h
  | some fd =>
    simp only [hfd] at h
    by_cases hl : args.length = fd.params.length
    · exact ⟨fd, rfl, hl⟩
    · simp [hl] at h

private theorem run_pos_of_ok {F : Fir.Program} {k g : Nat} {args : List Fir.Val}
    {v : Fir.Val} (h : Fir.run F k g args = .ok v) : ∃ k', k = k' + 1 := by
  cases k with
  | zero =>
    obtain ⟨fd, hfd, hlen⟩ := fun_arity_of_run_ok h
    rw [Fir.run_eq, Fir.evalCall_of F 0 hfd, Fir.callFun] at h
    simp [hlen, Sem.later] at h
  | succ k' => exact ⟨k', rfl⟩

/-! ## `EntryOk` and `EntryDecOk` from `LibEntrySim` -/

/-- **Every non-decision slow-path library entry satisfies `EntryOk` on `cellsStage`** from
`CellsAdmission`, `NatLibEqns`, and `LibEntrySim`. -/
theorem entryOk_of_librarySim {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {rs : List (Fir.FunId × String)} {entry : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (heq : NatLibEqns F slow)
    (hsim : LibEntrySim F bodies P borrows uniqs ll slow main pairs functions rs entry)
    {op : Lam.Prim} (hop : op ∈ Rt.NatCells.natPrims) {g : Nat} (hg : slow.entry op = some g) :
    EntryOk (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll) g op
      (ArrBodyCtorOk (arrTablesOf P pairs)) := by
  intro H0 H1 addresses mem ext ctx base bump limit regionBytes slots lists vs ws ns n
    hws hns hsem hHok0 hinc hslow1
  have harity := arity_of_natPrim_sem hop hsem
  obtain ⟨k, hne⟩ := adm.slowTerminates op hop g hg ns harity
  have hprim : Fir.primResult F op (Fir.Descent.lits ns) = .ok (.lit (.nat n)) := by
    simp [Fir.primResult, natArgs_lits, hsem]
  have hrun : Fir.run F k g (Fir.Descent.lits ns) = .ok (.lit (.nat n)) :=
    heq.eq op hop g hg ns (.lit (.nat n)) hprim k hne
  obtain ⟨sourceG, hfd, hargLen⟩ := fun_arity_of_run_ok hrun
  have hnsLen : ns.length = sourceG.params.length := by simpa [Fir.Descent.lits] using hargLen
  have hns1 : Own.Plain.natArgsIn H1 vs = some ns := by
    rw [natArgsIn_of_incList hinc hHok0]; exact hns
  obtain ⟨gF, env, hgF, hbind, hres⟩ :=
    hsim adm hop hg (heq.exported op hop g hg) hfd H1 addresses mem ext ctx base bump limit
      regionBytes slots lists vs ws ns hws hns1 hnsLen hslow1
  refine ⟨gF, env, hgF, hbind, ?_⟩
  obtain ⟨k', rfl⟩ := run_pos_of_ok hrun
  have hk := hres k'
  rw [hrun] at hk
  rcases hk with ⟨after, cost, hstar⟩ | hfail
  · refine .inl ?_
    have hret1 := returns1_of_retAt_nil hstar after.terminator
    have hHok' := after.state.arr.ordered
    rcases den_nat_cases hHok' after.den with hlit | ⟨l_ret, rc_ret, hloc, hc_ret, hge⟩
    · -- Immediate result: `after.value = .lit (.nat n)`
      have hrep0 := after.represented
      rw [hlit] at hrep0
      have hrep : CellWord after.addresses (.lit (.nat n)) after.word := hrep0
      have hlt : n < 2 ^ 63 := natWord_lt hrep
      have hrw : after.word = UInt64.ofNat (2 * n + 1) := by
        have h' : natWord n = some after.word := hrep
        rw [natWord_of_lt hlt, Option.some.injEq] at h'
        exact h'.symm
      have hst := slowStep_trim_imm hHok0 hinc hslow1 after (fun l h => by rw [hlit] at h; cases h)
      have hextEq : ext = (fun l => ext l + refsIn l [.lit (.nat n)]) :=
        funext fun l => by simp [refsIn]
      exact ⟨after.word, after.memory, H0, after.addresses, .lit (.nat n), after.bump, after.slots,
        after.lists, cost, hret1, hextEq ▸ hst, .inl ⟨hlt, rfl, hrw, rfl⟩⟩
    · -- Cell result: `after.value = .loc l_ret`
      have hrep0 := after.represented
      rw [hloc] at hrep0
      have hrep : after.addresses l_ret = some after.word := hrep0
      have hbal0 := balance_of_incList hHok0 hinc hslow1.balance
      have hbal' : Balance after.heap (fun l => ext l + refsIn l [after.value]) [] :=
        (Own.Rc.balance_hold (active := []) (held := [after.value])).mp after.balance
      have hpres := live_preserved_from_H0 hHok0 hinc hslow1.balance after.reachable
      have hsz1 : H1.size = H0.size := (incList_cell_exact hinc hHok0).1
      have hsz0' : H0.size ≤ after.heap.size := hsz1 ▸ after.history.growth
      have hleaf : ∀ l, after.value = .loc l → ∀ rc m b,
          after.heap.cell? l = some (.live rc m b) → ∀ k, RVal.loc k ∉ b.fields := by
        intro l hEq rc m b hc k hm
        rw [hloc] at hEq; cases hEq
        rw [hc_ret] at hc; cases hc
        simp [Own.natBody] at hm
      have honly := only_H0_or_leaf_live hHok0 hHok' hbal0 hbal' hpres hleaf
      have hedge : ∀ l, edgeCount H0 l = edgeCount after.heap l := fun l =>
        edgeCount_eq_of_fieldRefs hsz0' l (fun i _ => by
          by_cases hil : i = l_ret
          · subst i
            rw [hc_ret]
            cases hc0 : H0.cell? l_ret with
            | none => simp [fieldRefs, Own.natBody, refsIn]
            | some c => cases c with
              | dead => simp [fieldRefs, Own.natBody, refsIn]
              | live rc0 m0 b0 =>
                obtain ⟨rc1, hc1⟩ := hpres l_ret rc0 m0 b0 hc0
                rw [hc_ret] at hc1; cases hc1
                simp [fieldRefs]
          · cases hc0 : H0.cell? i with
            | none =>
              cases hc1 : after.heap.cell? i with
              | none => rfl
              | some c => cases c with
                | dead => rfl
                | live rc m b =>
                  obtain ⟨rc0, h0⟩ :=
                    honly i rc m b hc1 (by rw [hloc]; intro h; cases h; exact hil rfl)
                  rw [hc0] at h0; cases h0
            | some c => cases c with
              | dead =>
                cases hc1 : after.heap.cell? i with
                | none => rfl
                | some c' => cases c' with
                  | dead => rfl
                  | live rc m b =>
                    obtain ⟨rc0, h0⟩ :=
                      honly i rc m b hc1 (by rw [hloc]; intro h; cases h; exact hil rfl)
                    rw [hc0] at h0; cases h0
              | live rc0 m0 b0 =>
                obtain ⟨rc1, hc1⟩ := hpres i rc0 m0 b0 hc0
                simp [hc1, fieldRefs]) (fun i hge _ => by
          by_cases hil : i = l_ret
          · subst hil; simp [hc_ret, fieldRefs, Own.natBody, refsIn]
          · cases hc1 : after.heap.cell? i with
            | none => rfl
            | some c => cases c with
              | dead => rfl
              | live rc m b =>
                obtain ⟨rc0, h0⟩ :=
                  honly i rc m b hc1 (by rw [hloc]; intro h; cases h; exact hil rfl)
                exact absurd (Own.Proof.cell?_some h0) (Nat.not_lt.mpr hge))
      by_cases hlive0 : ∃ rc0 m0 b0, H0.cell? l_ret = some (.live rc0 m0 b0)
      · -- Existing live cell of `H0` returned (`EntryHeap` arm 3)
        obtain ⟨rc0, m0, b0, hc0⟩ := hlive0
        have hm0 := (hHok0 l_ret rc0 m0 b0 hc0).1; subst hm0
        obtain ⟨rc1, hc1⟩ := hpres l_ret rc0 .dyn b0 hc0
        rw [hc_ret] at hc1; cases hc1
        have hlret_lt : l_ret < H0.size := Own.Proof.cell?_some hc0
        let H_tgt := setCell H0 l_ret (.live (rc0 + 1) .dyn (Own.natBody n))
        have hsz_tgt : H_tgt.size = H0.size := Own.Rc.setCell_size H0 l_ret _
        have hdead : ∀ l rc m b, after.heap.cell? l = some (.live rc m b) → l < H_tgt.size := by
          intro l rc m b hc
          rw [hsz_tgt]
          by_cases hil : l = l_ret
          · subst hil; exact hlret_lt
          · obtain ⟨r0, h0⟩ := honly l rc m b hc (by rw [hloc]; intro h; cases h; exact hil rfl)
            exact Own.Proof.cell?_some h0
        have hagree : ∀ l, l < H_tgt.size → after.heap.cell? l = H_tgt.cell? l := by
          intro l hl
          rw [hsz_tgt] at hl
          simp only [H_tgt, Own.Rc.setCell_cell H0 l_ret _ hlret_lt l]
          by_cases hil : l_ret = l
          · subst hil
            simp only [↓reduceIte, hc_ret, Option.some.injEq, Cell.live.injEq, and_true]
            have hb0 := hbal0 l_ret
            have hb1 := hbal' l_ret
            simp only [dynCount, hc0, hc_ret, hloc, refsIn, ↓reduceIte, Nat.add_zero,
              hedge l_ret] at hb0 hb1
            omega
          · simp only [hil, ↓reduceIte]
            cases hc0l : H0.cell? l with
            | none =>
              have hlt : l < H0.cells.size := hl
              rw [Heap.cell?, Array.getElem?_eq_getElem hlt] at hc0l; cases hc0l
            | some c => cases c with
              | dead =>
                cases hc1l : after.heap.cell? l with
                | none =>
                  have hlt' : l < after.heap.cells.size := Nat.lt_of_lt_of_le hl hsz0'
                  rw [Heap.cell?, Array.getElem?_eq_getElem hlt'] at hc1l; cases hc1l
                | some c' => cases c' with
                  | dead => rfl
                  | live rc m b =>
                    obtain ⟨r0, h0⟩ := honly l rc m b hc1l
                      (by rw [hloc]; intro h; cases h; exact hil rfl)
                    rw [hc0l] at h0; cases h0
              | live r0 m0 b0 =>
                have hm' := (hHok0 l r0 m0 b0 hc0l).1; subst hm'
                obtain ⟨r1, hc1l⟩ := hpres l r0 .dyn b0 hc0l
                have hb0 := hbal0 l
                have hb1 := hbal' l
                have hnel : RVal.loc l_ret ≠ RVal.loc l := fun h => hil (RVal.loc.inj h)
                simp only [dynCount, hc0l, hc1l, hloc, refsIn, hnel, ↓reduceIte,
                  Nat.add_zero, hedge l] at hb0 hb1
                have hr : r1 = r0 := by omega
                rw [hc1l, hr]
        have hready_t := ready_trim after.state.arr.ready (hsz_tgt ▸ hsz0') hagree hdead
        have hready_t' : UnifiedAllocatorReady H_tgt after.addresses after.memory
            (fun l => ext l + refsIn l [.loc l_ret]) ctx base after.bump limit after.slots
            after.lists := by
          refine hready_t.congr_external (funext fun l => ?_)
          simp [Own.Rc.holdRoots, hloc]
        refine ⟨after.word, after.memory, H_tgt, after.addresses, .loc l_ret, after.bump,
          after.slots, after.lists, cost, hret1, ?_, .inr (.inr ⟨l_ret, rc0, hc0, rfl, hrep, rfl⟩)⟩
        exact {
          inv := {
            ready := hready_t'
            ordered := Own.Rc.heapOk_set_count hHok0 hc0 (by omega)
            balance := balance_of_ready hready_t'
            bodies := fun l rc m b hc => by
              have hl := Own.Proof.cell?_some hc
              exact after.state.arr.compatible l rc m b (by rw [hagree l hl]; exact hc)
            extent := after.state.arr.extent
            packed := fun l w rc m b hc harr hk => by
              have hl := Own.Proof.cell?_some hc
              exact after.state.packed l w rc m b (by rw [hagree l hl]; exact hc) harr hk }
          addrs := fun l rc m b hc => after.history.retained l (Own.Proof.cell?_some hc)
          retained := after.history.retained
          kinds := fun l rc m b k hl hc hk =>
            after.arrKinds l rc m b k hl (by rw [hagree l (by omega)]; exact hc) hk }
      · -- Fresh canonical leaf cell: re-index `l_ret ↦ H0.size` (`EntryHeap` arm 2)
        have hnot0 : ∀ rc m b, H0.cell? l_ret ≠ some (.live rc m b) :=
          fun rc m b h => hlive0 ⟨rc, m, b, h⟩
        have hdyn0_lret : dynCount H0 l_ret = 0 := by
          unfold dynCount
          cases hc0 : H0.cell? l_ret with
          | none => rfl
          | some c => cases c with
            | dead => rfl
            | live rc m b => exact absurd hc0 (hnot0 rc m b)
        have hrc1 : rc_ret = 1 := by
          have hb0 := hbal0 l_ret
          have hb1 := hbal' l_ret
          rw [← hedge l_ret] at hb1
          simp only [dynCount, hc_ret, hloc, refsIn, ↓reduceIte, Nat.add_zero] at hb1
          simp only [hdyn0_lret, refsIn, Nat.add_zero] at hb0
          omega
        subst hrc1
        have hagree_ne : ∀ l rc m b, l ≠ l_ret →
            (after.heap.cell? l = some (.live rc m b) ↔ H0.cell? l = some (.live rc m b)) := by
          intro l rc m b hne
          have hnel : RVal.loc l_ret ≠ RVal.loc l := fun h => hne (RVal.loc.inj h).symm
          constructor
          · intro hc1
            obtain ⟨r0, hc0⟩ := honly l rc m b hc1 (by rw [hloc]; exact hnel)
            have hm' := (hHok' l rc m b hc1).1; subst hm'
            have hb0 := hbal0 l
            have hb1 := hbal' l
            simp only [dynCount, hc0, hc1, hloc, refsIn, hnel, ↓reduceIte, Nat.add_zero,
              hedge l] at hb0 hb1
            have hr : rc = r0 := by omega
            rw [hr, hc0]
          · intro hc0
            have hm0 := (hHok0 l rc m b hc0).1; subst hm0
            obtain ⟨r1, hc1⟩ := hpres l rc .dyn b hc0
            have hb0 := hbal0 l
            have hb1 := hbal' l
            simp only [dynCount, hc0, hc1, hloc, refsIn, hnel, ↓reduceIte, Nat.add_zero,
              hedge l] at hb0 hb1
            have hr : r1 = rc := by omega
            rw [hc1, hr]
        have hready_r : UnifiedAllocatorReady after.heap after.addresses after.memory
            (fun l => ext l + refsIn l [.loc l_ret]) ctx base after.bump limit after.slots
            after.lists := by
          refine after.state.arr.ready.congr_external (funext fun l => ?_)
          simp [Own.Rc.holdRoots, hloc]
        let H_new := (H0.alloc .rc (Own.natBody n)).2
        let addresses_new : AddressMap := fun l =>
          if l = H0.size then after.addresses l_ret else after.addresses l
        let slots_new : List Slot := after.slots.map (reindexSlot l_ret H0.size)
        have hready_new : UnifiedAllocatorReady H_new addresses_new after.memory
            (fun l => ext l + refsIn l [.loc H0.size]) ctx base after.bump limit slots_new
            after.lists :=
          ready_reindex_natLeaf hready_r hHok0 hbal0 hnot0 hc_ret hagree_ne
        have hBodyOk : BodyOk H0.size (Own.natBody n) := by
          refine ⟨by simp [Own.natBody, Own.natInfo, Fir.CtorInfo.arity],
            by simp [Own.natBody, Own.natInfo, Fir.CtorInfo.arity], fun k hk => by
              simp [Own.natBody] at hk⟩
        have hHok_new : HeapOk H_new := Own.Rc.heapOk_alloc hHok0 hBodyOk
        have hcell_lt : ∀ l, l < H0.size → H_new.cell? l = H0.cell? l :=
          fun l hl => (Own.Proof.Ext.alloc .rc H0 (Own.natBody n)).2 l hl
        have hcell_at : H_new.cell? H0.size = some (.live 1 .dyn (Own.natBody n)) :=
          Own.Proof.alloc_cell .rc H0 (Own.natBody n)
        have hsz_new : H_new.size = H0.size + 1 := Own.Proof.alloc_size .rc H0 (Own.natBody n)
        refine ⟨after.word, after.memory, H_new, addresses_new, .loc H0.size, after.bump,
          slots_new, after.lists, cost, hret1, ?_,
          .inr (.inl ⟨hge, rfl, by simp [addresses_new, hrep], rfl⟩)⟩
        exact {
          inv := {
            ready := hready_new
            ordered := hHok_new
            balance := balance_of_ready hready_new
            bodies := fun l rc m b hc => by
              have hl := Own.Proof.cell?_some hc
              by_cases hlt : l < H0.size
              · rw [hcell_lt l hlt] at hc
                have hne : l ≠ l_ret := fun hEq => hnot0 rc m b (hEq ▸ hc)
                exact after.state.arr.compatible l rc m b ((hagree_ne l rc m b hne).mpr hc)
              · have hEq : l = H0.size := by omega
                subst hEq
                rw [hcell_at] at hc; cases hc
                exact after.state.arr.compatible l_ret 1 .dyn (Own.natBody n) hc_ret
            extent := after.state.arr.extent
            packed := fun l w rc m b hc harr hk => by
              have hl := Own.Proof.cell?_some hc
              by_cases hlt : l < H0.size
              · rw [hcell_lt l hlt] at hc
                have hne : l ≠ l_ret := fun hEq => hnot0 rc m b (hEq ▸ hc)
                have hk' : LiveArrKind after.addresses after.memory l (.packed w) := by
                  obtain ⟨a, ha, ht⟩ := hk
                  simp only [addresses_new, Nat.ne_of_lt hlt, ↓reduceIte] at ha
                  exact ⟨a, ha, ht⟩
                exact after.state.packed l w rc m b ((hagree_ne l rc m b hne).mpr hc) harr hk'
              · have hEq : l = H0.size := by omega
                subst hEq
                rw [hcell_at] at hc; cases hc
                simp [Own.natBody, Own.natInfo, Fir.arrInfo] at harr }
          addrs := fun l rc m b hc => by
            have hl := Own.Proof.cell?_some hc
            simp only [addresses_new, show l ≠ H0.size by omega, ↓reduceIte]
            exact after.history.retained l hl
          retained := fun l hl => by
            simp only [addresses_new, show l ≠ H0.size by omega, ↓reduceIte]
            exact after.history.retained l hl
          kinds := fun l rc m b k hl hc hk => by
            have hlt : l < H0.size := by omega
            rw [hcell_lt l hlt] at hc
            have hne : l ≠ l_ret := fun hEq => hnot0 rc m b (hEq ▸ hc)
            obtain ⟨a, ha, ht⟩ := after.arrKinds l rc m b k hl ((hagree_ne l rc m b hne).mpr hc) hk
            exact ⟨a, by simp [addresses_new, Nat.ne_of_lt hlt, ha], ht⟩ }
  · exact .inr (reaches_heap_of_failsHeap_nil hfail)

/-- **Every decision slow-path library entry satisfies `EntryDecOk` on `cellsStage`** from
`CellsAdmission`, `NatLibEqns`, and `LibEntrySim`. -/
theorem entryDecOk_of_librarySim {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {rs : List (Fir.FunId × String)} {entry : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (heq : NatLibEqns F slow)
    (hsim : LibEntrySim F bodies P borrows uniqs ll slow main pairs functions rs entry)
    {op : Lam.Prim} (hop : op ∈ Rt.NatCells.natPrims) {g : Nat} (hg : slow.entry op = some g) :
    EntryDecOk (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll) g op
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)) := by
  intro H0 H1 addresses mem ext ctx base bump limit regionBytes slots lists vs ws r
    hws heval hctor hHok0 hinc hslow1
  obtain ⟨c, rfl⟩ := hctor
  have htables := generate_tables (checkScopedProgramN_generate adm.scopedProgram)
  have hctors : (ownTables (cellsTablesOf F P pairs slow).base).ctors = F.ctors :=
    congrArg Own.Tables.ctors htables
  have hknown : (ownTables (cellsTablesOf F P pairs slow).base).known = F.known :=
    congrArg Own.Tables.known htables
  obtain ⟨ns, b, hns, hsem, hfl, hprim⟩ :=
    evalPrim_ctor0_primResult hctors hknown heval
  have harity := arity_of_natPrim_sem hop hsem
  obtain ⟨k, hne⟩ := adm.slowTerminates op hop g hg ns harity
  have hrun : Fir.run F k g (Fir.Descent.lits ns) = .ok (.ctor c []) :=
    heq.eq op hop g hg ns (.ctor c []) hprim k hne
  obtain ⟨sourceG, hfd, hargLen⟩ := fun_arity_of_run_ok hrun
  have hnsLen : ns.length = sourceG.params.length := by simpa [Fir.Descent.lits] using hargLen
  have hns1 : Own.Plain.natArgsIn H1 vs = some ns := by
    rw [natArgsIn_of_incList hinc hHok0]; exact hns
  obtain ⟨gF, env, hgF, hbind, hres⟩ :=
    hsim adm hop hg (heq.exported op hop g hg) hfd H1 addresses mem ext ctx base bump limit
      regionBytes slots lists vs ws ns hws hns1 hnsLen hslow1
  refine ⟨gF, env, hgF, hbind, ?_⟩
  obtain ⟨k', rfl⟩ := run_pos_of_ok hrun
  have hk := hres k'
  rw [hrun] at hk
  rcases hk with ⟨after, cost, hstar⟩ | hfail
  · refine .inl ?_
    have hret1 := returns1_of_retAt_nil hstar after.terminator
    have hHok' := after.state.arr.ordered
    have hval : after.value = .ctor0 c := den_ctor0_eq hHok' hfl after.den
    have hrep0 := after.represented
    rw [hval] at hrep0
    have hvw : valueWord after.addresses (.ctor0 c) = some after.word := hrep0
    have hst := slowStep_trim_imm hHok0 hinc hslow1 after (fun l h => by rw [hval] at h; cases h)
    exact ⟨after.word, after.memory, after.addresses, after.bump, after.slots, after.lists, cost,
      hret1, hst, hvw⟩
  · exact .inr (reaches_heap_of_failsHeap_nil hfail)

/-- **The full `EntriesCover` bundle of an admitted cells compile**, given the library's semantic
equations (`NatLibEqns`) and library-entry simulation (`LibEntrySim`). -/
theorem cellsEntriesCover_of_librarySim {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {rs : List (Fir.FunId × String)} {entry : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (heq : NatLibEqns F slow)
    (hsim : LibEntrySim F bodies P borrows uniqs ll slow main pairs functions rs entry) :
    EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll)
      (ownTables (cellsTablesOf F P pairs slow).base)
      (ArrBodyCtorOk (arrTablesOf P pairs)) :=
  cellsEntriesCover fun _ hop _ hg =>
    ⟨fun _ => entryDecOk_of_librarySim adm heq hsim hop hg,
     fun _ => entryOk_of_librarySim adm heq hsim hop hg⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
