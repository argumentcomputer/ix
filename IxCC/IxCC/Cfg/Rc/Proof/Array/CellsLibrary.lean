import IxCC.Rt.NatCells.LowerRaw
import IxCC.Rt.Proof.Chunk
import IxCC.Lir.Proof.Steps
import IxCC.Lir.Proof.Run

/-! # The library's lowering in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.function` lowers a function of the `Nat` library (`R.slow.library f`) under
`libraryTables R`, whose slow entries, increment and `unique` wrapper are all absent, and then
rewrites every `natOverflow` stop of the function's own blocks to `.heap` (`libraryStops`).

* No slow edge: under `libraryTables R` the slow block is a cold `fail natOverflow`
  (`slowBlock_library`), a guarded primitive is its fast path behind the tag test
  (`guarded_library`), and `natPow` never takes its always-call shape (`primCells_pow_library`).
  So a premise on the entries of `libraryTables R` holds vacuously (`libraryTables_entries`).
* The function's own stops: `libraryStops` maps each block by `libStopBlock`
  (`libraryStops_eq_map`), keeps the chunk relation `Holds` with the chunk's blocks mapped by
  `PBlock.libStop` (`holds_libraryStops`, `ext_libStop`), and a block whose chunk term is
  `fail natOverflow` stops the run with `.heap` (`libStop_reaches_heap`). No block of the
  rewritten function stops with `natOverflow` (`libraryStops_noOverflow`).

Stops inside a callee are out of reach of `libraryStops`; the library gate refuses the primitives
whose runtime procedures have one (`NatCells.libraryPrimRefusal`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Lower
open IxCC.Lir (Word VReg)
open IxCC.Src (NatMap)

/-! ## The tables of a library function -/

/-- The tables `Rt.NatCells.function` lowers a library function with: no slow entry, no
increment, no `unique` wrapper. -/
def libraryTables (R : Rt.NatCells.CellTables) : Rt.NatCells.CellTables :=
  { R with slow := { library := R.slow.library } }

theorem libraryTables_slow (R : Rt.NatCells.CellTables) (op : Lam.Prim) :
    (libraryTables R).slow.entry op = none ∧ (libraryTables R).slow.inc = none ∧
      (libraryTables R).slow.unique = none :=
  ⟨rfl, rfl, rfl⟩

/-- No call inside a library function is elided as a user RC marker (`libraryTables` clears
`slow.inc`, `slow.dec`, and `slow.freeLeaf`). -/
theorem isElidedRcCall_libraryTables (R : Rt.NatCells.CellTables) (f g : Fir.FunId)
    (as : List Fir.Arg) :
    Rt.NatCells.isElidedRcCall (libraryTables R) f g as = false := by
  unfold Rt.NatCells.isElidedRcCall libraryTables
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a <;> rfl

/-- Any premise on the entries of the library's tables holds: there are none. -/
theorem libraryTables_entries (R : Rt.NatCells.CellTables) {Q : Nat → Lam.Prim → Prop} :
    ∀ op g, (libraryTables R).slow.entry op = some g → Q g op :=
  fun _ _ h => by cases h

/-- The slow block of a library function is a cold `fail natOverflow`: no call of an entry. -/
theorem slowBlock_library (R : Rt.NatCells.CellTables) (op : Lam.Prim) (as : List Lir.Arg)
    (join : Nat) :
    Rt.NatCells.slowBlock (libraryTables R).slow op as join = coldBlock (.fail .natOverflow) :=
  rfl

/-- A guarded primitive of a library function: the tag test to `bad`, then the fast path into
the destination, with no slow edge. -/
theorem guarded_library (R : Rt.NatCells.CellTables) (bad : M Nat) (op : Lam.Prim)
    (as ts : List Lir.Arg) (x : VReg) (fast : Option Nat → VReg → M Unit) :
    Rt.NatCells.guarded (libraryTables R).slow bad op as ts x fast = (do
      if !ts.isEmpty then
        let bad ← bad
        Rt.NatCells.tagTest ts bad
      fast none x) :=
  rfl

/-- `natPow` in a library function is not lowered to its always-call shape. -/
theorem primCells_pow_library (R : Rt.NatCells.CellTables) (op : Lam.Prim) :
    (op == .natPow && ((libraryTables R).slow.entry op).isSome) = false := by
  simp [libraryTables]

/-! ## The lowered function -/

/-- **A library function's lowering**: `functionRaw'` under `libraryTables R`, its stops made
`.heap`, pruned and split. -/
theorem function_library {R : Rt.NatCells.CellTables} {f : Fir.FunId} {fd : Cfg.Fun}
    {conv : Lir.Conv} {F : Lir.Func} (h : Rt.NatCells.function R f fd conv = .ok F)
    (hl : R.slow.library f = true) :
    ∃ params raw, Rt.NatCells.functionRaw' (libraryTables R) f fd = .ok (params, raw) ∧
      reachClosed (Rt.NatCells.libraryStops raw)
        (reachable (Rt.NatCells.libraryStops raw)) = true ∧
      F = Lir.Func.splitCriticalEdges
        { name := s!"f{f}", params, results := 1
          blocks := (pruneWith (reachable (Rt.NatCells.libraryStops raw))
            (Rt.NatCells.libraryStops raw)).toArray, conv } := by
  unfold Rt.NatCells.function at h
  simp only [hl, ↓reduceIte] at h
  cases hr : Rt.NatCells.functionRaw' (libraryTables R) f fd with
  | error e =>
    simp only [libraryTables] at hr
    simp [hr, bind, Except.bind] at h
  | ok p =>
    obtain ⟨params, raw⟩ := p
    simp only [libraryTables] at hr
    simp only [hr, bind, Except.bind] at h
    by_cases hc : reachClosed (Rt.NatCells.libraryStops raw)
        (reachable (Rt.NatCells.libraryStops raw)) = true
    · simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨params, raw, rfl, hc, h.symm⟩
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- **A function of the program's own**: `functionRaw'` under `R`, pruned and split. -/
theorem function_user {R : Rt.NatCells.CellTables} {f : Fir.FunId} {fd : Cfg.Fun}
    {conv : Lir.Conv} {F : Lir.Func} (h : Rt.NatCells.function R f fd conv = .ok F)
    (hl : R.slow.library f = false) :
    ∃ params raw, Rt.NatCells.functionRaw' R f fd = .ok (params, raw) ∧
      reachClosed raw (reachable raw) = true ∧
      F = Lir.Func.splitCriticalEdges
        { name := s!"f{f}", params, results := 1
          blocks := (pruneWith (reachable raw) raw).toArray, conv } := by
  unfold Rt.NatCells.function at h
  simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
  cases hr : Rt.NatCells.functionRaw' R f fd with
  | error e => simp [hr, bind, Except.bind] at h
  | ok p =>
    obtain ⟨params, raw⟩ := p
    simp only [hr, bind, Except.bind] at h
    by_cases hc : reachClosed raw (reachable raw) = true
    · simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨params, raw, rfl, hc, h.symm⟩
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- `Rt.NatCells.functions` lowers the `i`-th function of `fs` to the `i`-th function of its
result, each internal. -/
theorem functions_spec {R : Rt.NatCells.CellTables} {P : Cfg.Program} :
    ∀ {fs : List Nat} {funcs : List Lir.Func}, Rt.NatCells.functions R P fs = .ok funcs →
      funcs.length = fs.length ∧ ∀ {i f : Nat}, fs[i]? = some f →
        ∃ fd F, P.fun? f = some fd ∧ Rt.NatCells.function R f fd .internal = .ok F ∧
          funcs[i]? = some F
  | [], funcs, h => by
    simp only [Rt.NatCells.functions, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun h => by simp at h⟩
  | f :: fs, funcs, h => by
    simp only [Rt.NatCells.functions, bind, Except.bind] at h
    cases hfd : P.fun? f with
    | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hfd] at h
      cases hF : Rt.NatCells.function R f fd .internal with
      | error e => simp [hF] at h
      | ok F =>
        simp only [hF] at h
        cases hr : Rt.NatCells.functions R P fs with
        | error e => simp [hr] at h
        | ok rest =>
          simp only [hr, pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hlen, hget⟩ := functions_spec hr
          refine ⟨by simp [hlen], fun {i g} hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact ⟨fd, F, hfd, hF, rfl⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi ⊢
            exact hget hi

/-! ## The library's stops -/

/-- `libraryStops` on one block: a `natOverflow` stop becomes `.heap`. -/
def libStopBlock (b : Lir.Block) : Lir.Block :=
  match b.term with
  | .fail .natOverflow => { b with term := .fail .heap }
  | _ => b

/-- `libStopBlock` on a block under construction. -/
def PBlock.libStop (b : PBlock) : PBlock :=
  match b.term with
  | .fail .natOverflow => { b with term := .fail .heap }
  | _ => b

theorem libraryStops_eq_map (bs : List Lir.Block) :
    Rt.NatCells.libraryStops bs = bs.map libStopBlock :=
  rfl

theorem libStopBlock_term_ne (b : Lir.Block) : (libStopBlock b).term ≠ .fail .natOverflow := by
  unfold libStopBlock
  split
  · simp
  · next h => exact h

/-- **No block of a library function stops with `natOverflow`.** -/
theorem libraryStops_noOverflow {bs : List Lir.Block} {b : Lir.Block}
    (h : b ∈ Rt.NatCells.libraryStops bs) : b.term ≠ .fail .natOverflow := by
  rw [libraryStops_eq_map, List.mem_map] at h
  obtain ⟨b', -, rfl⟩ := h
  exact libStopBlock_term_ne b'

theorem resolveTerm_fail_inv {f : Fir.FunId} {off : Nat} {starts : NatMap Nat} {t : PTerm}
    {r : Sem.Resource} (h : resolveTerm f off starts t = .ok (.fail r)) : t = .fail r := by
  cases t with
  | fail r' =>
    simp only [resolveTerm, pure, Except.pure, Except.ok.injEq, Lir.Term.fail.injEq] at h
    rw [h]
  | ret a => simp [resolveTerm, pure, Except.pure] at h
  | tail g as => simp [resolveTerm, pure, Except.pure] at h
  | trap => simp [resolveTerm, pure, Except.pure] at h
  | jump e =>
    simp only [resolveTerm, bind, Except.bind, pure, Except.pure] at h
    split at h <;> cases h
  | br c a b t e =>
    simp only [resolveTerm, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h <;> cases h
  | brOvf o x a b ok ovf =>
    simp only [resolveTerm, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h <;> cases h

theorem resolveBlock_libStop {f : Fir.FunId} {off : Nat} {starts : NatMap Nat} {b : PBlock}
    {lb : Lir.Block} (h : resolveBlock f off starts b = .ok lb) :
    resolveBlock f off starts (PBlock.libStop b) = .ok (libStopBlock lb) := by
  obtain ⟨hp, hb, ht⟩ := resolveBlock_ok h
  by_cases hf : b.term = .fail .natOverflow
  · rw [hf] at ht
    simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at ht
    have hlb : libStopBlock lb = { lb with term := .fail .heap } := by
      unfold libStopBlock; rw [← ht]
    have hpb : PBlock.libStop b = { b with term := .fail .heap } := by
      unfold PBlock.libStop; rw [hf]
    rw [hlb, hpb]
    unfold resolveBlock at h
    rw [hf] at h
    simp only [resolveTerm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  · have hpb : PBlock.libStop b = b := by
      unfold PBlock.libStop
      split
      · next h' => exact absurd h' hf
      · rfl
    have hlb : libStopBlock lb = lb := by
      unfold libStopBlock
      split
      · next h' => exact absurd (resolveTerm_fail_inv (h' ▸ ht)) hf
      · rfl
    rw [hpb, hlb]
    exact h

theorem libraryStops_getElem? (bs : List Lir.Block) (i : Nat) :
    (Rt.NatCells.libraryStops bs)[i]? = bs[i]?.map libStopBlock := by
  rw [libraryStops_eq_map, List.getElem?_map]

/-- **The chunk relation of a library function**: where the unrewritten function holds the chunk
`C`, the rewritten one holds `C` with its blocks' `natOverflow` stops made `.heap`. -/
theorem holds_libraryStops {f : Fir.FunId} {G : Lir.Func} {raw : List Lir.Block} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hH : Holds f { G with blocks := raw.toArray } off starts C) :
    Holds f { G with blocks := (Rt.NatCells.libraryStops raw).toArray } off starts
      (C.map PBlock.libStop) := by
  intro j b hj
  rw [List.getElem?_map] at hj
  cases hc : C[j]? with
  | none => rw [hc] at hj; cases hj
  | some b0 =>
    rw [hc] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    subst hj
    obtain ⟨lb, hres, hlb⟩ := hH hc
    refine ⟨libStopBlock lb, resolveBlock_libStop hres, ?_⟩
    simp only [List.getElem?_toArray] at hlb ⊢
    rw [libraryStops_getElem?, hlb]
    rfl

/-- What `Ext C st` says of the chunk with its stops made `.heap`: each finished block of `st`
is there up to `libStop`, and the open block is there with its parameters and body. -/
theorem ext_libStop {C : List PBlock} {st : St} (hC : Ext C st) :
    (∀ {j : Nat} {b : PBlock}, st.done.get? j = some b →
      (C.map PBlock.libStop)[j]? = some (PBlock.libStop b)) ∧
    (Open st → ∃ b, (C.map PBlock.libStop)[st.cur]? = some b ∧ b.params = st.params ∧
      st.acc.reverse <+: b.body) := by
  refine ⟨fun hj => by rw [List.getElem?_map, hC.done hj]; rfl, fun ho => ?_⟩
  obtain ⟨b, hb, hp, hpre⟩ := hC.cur ho
  refine ⟨PBlock.libStop b, by rw [List.getElem?_map, hb]; rfl, ?_, ?_⟩ <;>
    · unfold PBlock.libStop
      split <;> assumption

/-- `Ext` itself for a state none of whose finished blocks stops with `natOverflow`. -/
theorem ext_libStop_of {C : List PBlock} {st : St} (hC : Ext C st)
    (hno : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → b.term ≠ .fail .natOverflow) :
    Ext (C.map PBlock.libStop) st where
  done hj := by
    rw [(ext_libStop hC).1 hj]
    unfold PBlock.libStop
    split
    · next h => exact absurd h (hno hj)
    · rfl
  cur := (ext_libStop hC).2

/-- **A library function's `natOverflow` stop is `.heap`**: at the end of the body of a block
whose chunk term is `fail natOverflow`, the rewritten function stops with `.heap`. -/
theorem libStop_reaches_heap {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F)
    (hH : Holds f F off starts (C.map PBlock.libStop)) {l : Nat} {b : PBlock}
    (hb : C[l]? = some b) (ht : b.term = .fail .natOverflow) (mem : X86.Memory) (ctx : Word)
    (ρ : Lir.Env) (rest : List Lir.Frame) :
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + l) b.body.length ρ rest) (clock + c) (.resource .heap) := by
  have hm : (C.map PBlock.libStop)[l]? = some { b with term := .fail .heap } := by
    rw [List.getElem?_map, hb]
    simp only [Option.map_some, Option.some.injEq]
    unfold PBlock.libStop
    rw [ht]
  obtain ⟨lb, hres, hlb⟩ := hH hm
  obtain ⟨-, hbody, hterm⟩ := resolveBlock_ok hres
  simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at hterm
  have hpos : b.body.length = lb.body.size := by
    rw [← Array.length_toList, hbody]
  refine ⟨0, fun clock => .final ?_⟩
  rw [Lir.semStep_fail.mpr (Lir.fail_at hF hlb hpos hterm.symm)]
  exact .fail

end IxCC.Cfg.Rc.Proof.Array.Cells
