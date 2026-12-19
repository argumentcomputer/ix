import IxCC.Cfg.Rc.Proof.Array.RawControl
import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.CellsCoerceTagged

/-! # Switches of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.termRaw` lowers `.switch x alts d` by `Rt.NatCells.switchRaw`: a chain of tests
(`chainRaw`, `chainOrRaw`) on the tagged word of `x`, its loaded tag, or for a raw `Nat` register
its raw word (`natSwitchRaw`). A switch edge carries no argument, so every edge is direct and the
tagged lowering is `Lower.switch` (`switchCells_nil_eq`).

`CellsCursor.switch_step` simulates the switch when the block's comparison is not fused: either
the block is not `fusable`, or its comparison needs a tag test and has a library entry, in which
case `blockCodeRaw` lowers the comparison as an instruction and the switch reads its register.
That register is fused for `Rt.Proof.Fused`, so `CellsEnvRel` does not relate it; `TestedWord`
states its word past the comparison. The fused lowering is `CellsCtlFused`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

private theorem run_bind_eq {α β : Type} {m : M α} {k : α → M β} {st st₁ : St} {a : α}
    (h : m.run st = .ok (a, st₁)) : (m >>= k).run st = (k a).run st₁ := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h ⊢
  rw [h]

/-! ## The register of a comparison lowered as an instruction -/

/-- **Past a comparison that the cell lowering tests and lowers as an instruction** (its block is
`fusable`, `fusedTested`, and the comparison has a library entry), the switch's register holds
the cell word of its value, and that value is constructor-compatible with the tables
(`ArrValueCtorOk`). -/
def TestedWord (R : Rt.NatCells.CellTables) (fd : Cfg.Fun) (block : Cfg.Block)
    (addresses : AddressMap) (source : Cfg.Frame) (target : Lir.Env) : Prop :=
  ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') →
    Rt.NatCells.fusedTested source.fn R c a a' = true →
    (R.slow.entry (Rt.NatCells.compareOp c)).isSome = true → source.rest = [] →
    ∀ x alts d, block.term = .switch x alts d →
    ∀ v, source.env.get? x = some v →
      ∃ w, CellWord addresses v w ∧ target[x]? = some w ∧ ArrValueCtorOk R.base v

/-- Before the end of the block, `TestedWord` says nothing. -/
theorem TestedWord.of_rest {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {addresses : AddressMap} {source : Cfg.Frame} {target : Lir.Env}
    (h : source.rest ≠ []) : TestedWord R fd block addresses source target :=
  fun _ _ _ _ _ _ _ hr => absurd hr h

/-- **`TestedWord` from the last instruction**: the block's last instruction binds `y` by a
primitive, `y` holds the cell word `w` of its value `v`, and `v` is constructor-compatible. -/
theorem TestedWord.of_last {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {addresses : AddressMap} {source : Cfg.Frame} {target : Lir.Env}
    {y : Nat} {v : Own.RVal} {w : Word}
    (last : ∃ pre op as, block.body = pre ++ [.bind y (.fir (.prim op as))])
    (value : source.env.get? y = some v) (word : CellWord addresses v w)
    (register : target[y]? = some w) (compatible : ArrValueCtorOk R.base v) :
    TestedWord R fd block addresses source target := by
  intro init c a a' hf _ _ _ x alts d hterm v' hv'
  obtain ⟨x', op', alts', d', hbody, _, hterm', _⟩ := fusable_some hf
  rw [hterm] at hterm'
  simp only [Cfg.Term.switch.injEq] at hterm'
  obtain ⟨rfl, -, -⟩ := hterm'
  obtain ⟨pre, op, as, hlast⟩ := last
  have hl := congrArg List.getLast? (hbody.symm.trans hlast)
  simp only [List.getLast?_concat, Option.some.injEq, Cfg.Instr.bind.injEq] at hl
  obtain ⟨rfl, -⟩ := hl
  rw [value] at hv'
  cases hv'
  exact ⟨w, word, register, compatible⟩

/-! ## Switch lowerings over argument-free edges -/

theorem edgeCells_nil_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} {e : Cfg.Edge}
    (hnil : e.args = []) (hback : e.back = decide (e.target ≤ src)) (st : St) :
    (Rt.NatCells.edgeRaw f R src e).run st = .ok (⟨.blk e.target, []⟩, st) ∧
    (Lower.edge f R.base src e).run st = .ok (⟨.blk e.target, []⟩, st) := by
  have hbeq : (e.back == decide (e.target ≤ src)) = true := by simp [hback]
  constructor
  · simp [Rt.NatCells.edgeRaw, LowerRaw.edgeDirect, LowerRaw.edgeNeedsCoerce, Rt.NatCells.bigLitTagged, Lower.operandsAt,
      hnil, hbeq, StateT.run, pure, StateT.pure, Except.pure, bind, StateT.bind, Except.bind,
      MonadLift.monadLift, liftM, monadLift, StateT.lift]
  · simp [Lower.edge, Lower.operandsAt, hnil, hbeq, StateT.run, pure, StateT.pure, Except.pure,
      bind, StateT.bind, Except.bind, MonadLift.monadLift, liftM, monadLift, StateT.lift]

theorem chainCells_nil_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} (x : Lir.Arg) :
    ∀ (tests : List (Lir.Arg × Cfg.Edge)) (els : Cfg.Edge) (st : St),
      (∀ p ∈ tests, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)) →
      els.args = [] → els.back = decide (els.target ≤ src) →
      (Rt.NatCells.chainRaw f R src x tests els).run st =
        (Lower.chain x (tests.map fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)))
          ⟨.blk els.target, []⟩).run st
  | [], els, st, _, hels, hback => by
    simp only [Rt.NatCells.chainRaw, List.map_nil, Lower.chain]
    rw [run_bind_eq (edgeCells_nil_eq hels hback st).1]
  | [(w, e)], els, st, ht, hels, hback => by
    obtain ⟨he, heb⟩ := ht (w, e) (by simp)
    simp only [Rt.NatCells.chainRaw, List.map_cons, List.map_nil, Lower.chain]
    rw [run_bind_eq (edgeCells_nil_eq he heb st).1, run_bind_eq (edgeCells_nil_eq hels hback st).1]
  | (w, e) :: p :: rest, els, st, ht, hels, hback => by
    obtain ⟨he, heb⟩ := ht (w, e) (by simp)
    simp only [Rt.NatCells.chainRaw, List.map_cons, Lower.chain]
    rw [run_bind_eq (edgeCells_nil_eq he heb st).1]
    simp only [newLabel, close, openAt, StateT.run, bind, StateT.bind, pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
      Except.bind, Except.pure]
    exact chainCells_nil_eq x (p :: rest) els _
      (fun q hq => ht q (List.mem_cons_of_mem _ hq)) hels hback

theorem ctl_unsnoc_map {α β : Type} (g : α → β) :
    ∀ (xs : List α), unsnoc (xs.map g) = (unsnoc xs).map fun (init, last) => (init.map g, g last)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, unsnoc]
    rw [show unsnoc (g b :: rest.map g) = unsnoc ((b :: rest).map g) from rfl, ctl_unsnoc_map g (b :: rest)]
    cases unsnoc (b :: rest) <;> rfl

theorem chainOrCells_nil_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} (x : Lir.Arg)
    (tests : List (Lir.Arg × Cfg.Edge)) (d : Option Cfg.Edge) (st : St)
    (ht : ∀ p ∈ tests, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) :
    (Rt.NatCells.chainOrRaw f R src x tests d).run st =
      (Lower.chainOr x (tests.map fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)))
        (d.map fun e => (⟨.blk e.target, []⟩ : PEdge))).run st := by
  cases d with
  | some els =>
    obtain ⟨hels, hback⟩ := hd els rfl
    exact chainCells_nil_eq x tests els st ht hels hback
  | none =>
    simp only [Rt.NatCells.chainOrRaw, Option.map_none, Lower.chainOr, ctl_unsnoc_map]
    cases hu : unsnoc tests with
    | none => rfl
    | some p =>
      obtain ⟨init, w, last⟩ := p
      have hsub : ∀ q ∈ init, q ∈ tests := by
        intro q hq
        have hEq := unsnoc_eq hu
        rw [hEq]; exact List.mem_append_left _ hq
      have hlast : (w, last) ∈ tests := by
        have hEq := unsnoc_eq hu
        rw [hEq]; simp
      obtain ⟨hln, hlb⟩ := ht (w, last) hlast
      exact chainCells_nil_eq x init last st (fun q hq => ht q (hsub q hq)) hln hlb

theorem ctl_mapM_switchAlt_nil_eq {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ (alts : List (Key.CtorKey × Cfg.Edge)) (st : St)
      (_ : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src)),
      (alts.mapM (Lower.switchAlt f R.base src)).run st =
        match (alts.mapM (LowerRaw.switchKindRaw f R src)).run st with
        | .error err => .error err
        | .ok (es, st') => .ok (es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge)), st')
  | [], st, _ => rfl
  | (k, e) :: alts, st, halts => by
    obtain ⟨hnil, hback⟩ := halts (k, e) (by simp)
    simp only [List.mapM_cons]
    cases hk : keyKind R.base k with
    | none =>
      simp [Lower.switchAlt, LowerRaw.switchKindRaw, hk, StateT.run, bind, StateT.bind,
        Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]
    | some kind =>
      have hedge := (edgeRaw_nil_eq (f := f) (R := R) (src := src) hnil hback st).2
      have h1 : (Lower.switchAlt f R.base src (k, e)).run st = .ok ((kind, ⟨.blk e.target, []⟩), st) := by
        simp only [Lower.switchAlt, hk]
        rw [run_bind_eq hedge]; rfl
      have h2 : (LowerRaw.switchKindRaw f R src (k, e)).run st = .ok ((kind, e), st) := by
        simp [LowerRaw.switchKindRaw, hk, StateT.run, pure, StateT.pure, Except.pure]
      rw [run_bind_eq h1, run_bind_eq h2]
      have ih := ctl_mapM_switchAlt_nil_eq (f := f) (R := R) (src := src) alts st
        (fun q hq => halts q (List.mem_cons_of_mem _ hq))
      cases hrest : (alts.mapM (LowerRaw.switchKindRaw f R src)).run st with
      | error err =>
        rw [hrest] at ih
        simp only [StateT.run, bind, StateT.bind, Except.bind] at ih hrest ⊢
        rw [ih, hrest]
      | ok p =>
        rw [hrest] at ih
        rw [run_bind_eq ih, run_bind_eq hrest]
        rfl

theorem mapM_edgeCells_nat_nil_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat} :
    ∀ (es : List (KeyKind × Cfg.Edge)) (st : St)
      (_ : ∀ p ∈ es, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)),
      (es.mapM fun p => (do pure (p.1, ← Rt.NatCells.edgeRaw f R src p.2) : M (KeyKind × PEdge))).run st =
        .ok (es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge)), st)
  | [], st, _ => rfl
  | (k, e) :: es, st, hes => by
    obtain ⟨hnil, hback⟩ := hes (k, e) (by simp)
    simp only [List.mapM_cons]
    have h1 : (do pure (k, ← Rt.NatCells.edgeRaw f R src e) : M (KeyKind × PEdge)).run st =
        .ok ((k, ⟨.blk e.target, []⟩), st) := by
      rw [run_bind_eq (edgeCells_nil_eq (f := f) (R := R) (src := src) hnil hback st).1]; rfl
    rw [run_bind_eq h1, run_bind_eq (mapM_edgeCells_nat_nil_eq es st (fun q hq => hes q (List.mem_cons_of_mem _ hq)))]
    rfl

theorem ctl_switchKindRaw_mem {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {es : List (KeyKind × Cfg.Edge)} {st st' : St},
      (alts.mapM (LowerRaw.switchKindRaw f R src)).run st = .ok (es, st') →
      st' = st ∧ ∀ p ∈ es, ∃ k, (k, p.2) ∈ alts
  | [], es, st, st', h => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | (k, e) :: alts, es, st, st', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨p, st₁, h1, h2⟩ := run_bind h
    unfold LowerRaw.switchKindRaw at h1
    cases hk : keyKind R.base k with
    | none => simp [hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.run] at h1
    | some kind =>
      simp only [hk, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rest, st₂, h3, h4⟩ := run_bind h2
      obtain ⟨rfl, hmem⟩ := ctl_switchKindRaw_mem h3
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine ⟨rfl, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨k, by simp⟩
      · obtain ⟨k', hk'⟩ := hmem q hq
        exact ⟨k', List.mem_cons_of_mem _ hk'⟩

/-- **A tagged switch over argument-free edges is `Lower.switch`**: every edge is direct, so
`Rt.NatCells.switchRaw` runs as `Lower.switch` from any state. -/
theorem switchCells_nil_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src x : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st : St}
    (hxTagged : R.varWidth f x = none)
    (halts : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ src))
    (hd : ∀ e, d = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) :
    (Rt.NatCells.switchRaw f R src x alts d).run st =
      (Lower.switch f R.base src x alts d).run st := by
  unfold Rt.NatCells.switchRaw Lower.switch
  cases hsk : (alts.mapM (LowerRaw.switchKindRaw f R.toRawTables src)).run st with
  | error err =>
    have hL := ctl_mapM_switchAlt_nil_eq (f := f) (R := R.toRawTables) (src := src) alts st halts
    rw [hsk] at hL
    simp only [StateT.run, bind, StateT.bind, Except.bind] at hsk hL ⊢
    rw [hsk, hL]
  | ok p =>
    obtain ⟨es, st₁⟩ := p
    obtain ⟨hst1, hmemEs⟩ := ctl_switchKindRaw_mem hsk
    subst st₁
    have hesOk : ∀ q ∈ es, q.2.args = [] ∧ q.2.back = decide (q.2.target ≤ src) := by
      intro q hq
      obtain ⟨k, hk⟩ := hmemEs q hq
      exact halts (k, q.2) hk
    have hL : (alts.mapM (Lower.switchAlt f R.base src)).run st =
        .ok (es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge)), st) := by
      rw [ctl_mapM_switchAlt_nil_eq alts st halts, hsk]
    have hdR : (d.mapM (Rt.NatCells.edgeRaw f R src)).run st =
        .ok (d.map fun e => (⟨.blk e.target, []⟩ : PEdge), st) := by
      cases d with
      | none => rfl
      | some e =>
        obtain ⟨hnil, hback⟩ := hd e rfl
        have h1 := (edgeCells_nil_eq (f := f) (R := R) (src := src) hnil hback st).1
        simp only [StateT.run] at h1
        simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure, h1]
    have hdL : (d.mapM (Lower.edge f R.base src)).run st =
        .ok (d.map fun e => (⟨.blk e.target, []⟩ : PEdge), st) := by
      cases d with
      | none => rfl
      | some e =>
        obtain ⟨hnil, hback⟩ := hd e rfl
        have h1 := (edgeCells_nil_eq (f := f) (R := R) (src := src) hnil hback st).2
        simp only [StateT.run] at h1
        simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure, h1]
    rw [run_bind_eq hsk, run_bind_eq hL, run_bind_eq hdL]
    have hfilt : ((es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))).filter (·.1.isNat)).length =
        (es.filter (·.1.isNat)).length := by
      rw [List.filter_map, List.length_map]; rfl
    have hisEmpty : ((es.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))).filter (·.1.isNat)).isEmpty =
        (es.filter (·.1.isNat)).isEmpty := by
      rw [List.filter_map, List.isEmpty_map]; rfl
    dsimp only
    rw [hisEmpty]
    cases hnat : (es.filter (·.1.isNat)).isEmpty with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, hfilt, List.length_map]
      split
      · rw [run_bind_eq (mapM_edgeCells_nat_nil_eq es st hesOk), run_bind_eq hdR]
        simp [hxTagged]
      · rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcellsEq : ∀ (l : List (KeyKind × Cfg.Edge)),
          cellTests (l.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))) =
          (l.filterMap fun (k, e) => match k with | .cell t => some (Lir.Arg.imm (UInt64.ofNat t), e) | _ => none).map
            fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)) := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          obtain ⟨k, e⟩ := hd
          cases k <;> simp only [cellTests, cellTest, List.map_cons, List.filterMap_cons] at ih ⊢
          all_goals try exact ih
          rw [ih]
      have himmsEq : ∀ (l : List (KeyKind × Cfg.Edge)),
          immTests (l.map fun (k, e) => (k, (⟨.blk e.target, []⟩ : PEdge))) =
          (l.filterMap fun (k, e) => match k with | .imm w => some (Lir.Arg.imm w, e) | _ => none).map
            fun (w, e) => (w, (⟨.blk e.target, []⟩ : PEdge)) := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          obtain ⟨k, e⟩ := hd
          cases k <;> simp only [immTests, immTest, List.map_cons, List.filterMap_cons] at ih ⊢
          all_goals try exact ih
          rw [ih]
      let cells := es.filterMap fun (k, e) => match k with | .cell t => some (Lir.Arg.imm (UInt64.ofNat t), e) | _ => none
      let imms := es.filterMap fun (k, e) => match k with | .imm w => some (Lir.Arg.imm w, e) | _ => none
      have hcellsOk : ∀ p ∈ cells, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src) := by
        intro p hp
        obtain ⟨q, hq, hfm⟩ := List.mem_filterMap.mp hp
        cases hq1 : q.1 with
        | cell t => simp only [hq1, Option.some.injEq] at hfm; subst hfm; exact hesOk q hq
        | zero | succ | imm _ => simp [hq1] at hfm
      have himmsOk : ∀ p ∈ imms, p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src) := by
        intro p hp
        obtain ⟨q, hq, hfm⟩ := List.mem_filterMap.mp hp
        cases hq1 : q.1 with
        | imm w => simp only [hq1, Option.some.injEq] at hfm; subst hfm; exact hesOk q hq
        | zero | succ | cell _ => simp [hq1] at hfm
      have hmixEq : ∀ (cs' ims' : List (Lir.Arg × Cfg.Edge)) (d' : Option Cfg.Edge),
          (∀ p ∈ cs', p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)) →
          (∀ p ∈ ims', p.2.args = [] ∧ p.2.back = decide (p.2.target ≤ src)) →
          (∀ e, d' = some e → e.args = [] ∧ e.back = decide (e.target ≤ src)) →
          (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            Rt.NatCells.chainOrRaw f R src (← loadTag x) cs' d'
            openAt i
            Rt.NatCells.chainOrRaw f R src (.v x) ims' d' : M Unit).run st =
          (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            Lower.chainOr (← loadTag x)
              (cs'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge))
            openAt i
            Lower.chainOr (.v x)
              (ims'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) : M Unit).run st := by
        intro cs' ims' d' hcs' hims' hd'
        have keyR : (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            Rt.NatCells.chainOrRaw f R src (← loadTag x) cs' d'
            openAt i
            Rt.NatCells.chainOrRaw f R src (.v x) ims' d' : M Unit).run st =
            (do
              Rt.NatCells.chainOrRaw f R src (.v st.fresh) cs' d'
              openAt (st.next + 1)
              Rt.NatCells.chainOrRaw f R src (.v x) ims' d' : M Unit).run (mixSt st x) := rfl
        have keyL : (do
            let p ← newLabel
            let i ← newLabel
            close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
            openAt p
            Lower.chainOr (← loadTag x)
              (cs'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge))
            openAt i
            Lower.chainOr (.v x)
              (ims'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
              (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) : M Unit).run st =
            (do
              Lower.chainOr (.v st.fresh)
                (cs'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
                (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge))
              openAt (st.next + 1)
              Lower.chainOr (.v x)
                (ims'.map fun (w, e') => (w, (⟨.blk e'.target, []⟩ : PEdge)))
                (d'.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) : M Unit).run (mixSt st x) := rfl
        rw [keyR, keyL]
        have heq1 := chainOrCells_nil_eq (f := f) (R := R) (src := src) (.v st.fresh)
          cs' d' (mixSt st x) hcs' hd'
        simp only [StateT.run, bind, StateT.bind, Except.bind] at heq1 ⊢
        rw [heq1]
        cases Lower.chainOr (.v st.fresh) _ _ (mixSt st x) with
        | error _ => rfl
        | ok q =>
          simp only [openAt, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            MonadState.modifyGet]
          exact chainOrCells_nil_eq (f := f) (R := R) (src := src) (.v x) ims' d' _ hims' hd'
      unfold Lower.tagSwitch
      rw [hcellsEq es, himmsEq es]
      change (match cells, imms, d with
        | [], imms, dd => Rt.NatCells.chainOrRaw f R src (.v x) imms dd
        | cells, [], none => do Rt.NatCells.chainOrRaw f R src (← loadTag x) cells none
        | cells, imms, dd => do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          Rt.NatCells.chainOrRaw f R src (← loadTag x) cells dd
          openAt i
          Rt.NatCells.chainOrRaw f R src (.v x) imms dd).run st =
        (match cells.map fun (p : Lir.Arg × Cfg.Edge) => (p.1, (⟨.blk p.2.target, []⟩ : PEdge)),
               imms.map fun (p : Lir.Arg × Cfg.Edge) => (p.1, (⟨.blk p.2.target, []⟩ : PEdge)),
               d.map fun (e : Cfg.Edge) => (⟨.blk e.target, []⟩ : PEdge) with
        | [], imms, dd => Lower.chainOr (.v x) imms dd
        | cells, [], none => do Lower.chainOr (← loadTag x) cells none
        | cells, imms, dd => do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          Lower.chainOr (← loadTag x) cells dd
          openAt i
          Lower.chainOr (.v x) imms dd).run st
      cases hcs : cells with
      | nil =>
        simp only [List.map_nil]
        exact chainOrCells_nil_eq (.v x) imms d st himmsOk hd
      | cons c cs =>
        cases his : imms with
        | nil =>
          cases d with
          | none =>
            simp only [List.map_cons, List.map_nil, Option.map_none]
            have hload : (loadTag x).run st = .ok (.v st.fresh, loadSt st x) := rfl
            rw [run_bind_eq hload, run_bind_eq hload]
            exact chainOrCells_nil_eq (.v st.fresh) (c :: cs) none (loadSt st x)
              (hcs ▸ hcellsOk) (fun _ h => by cases h)
          | some e =>
            exact hmixEq (c :: cs) [] (some e) (hcs ▸ hcellsOk) (by simp) hd
        | cons im ims =>
          exact hmixEq (c :: cs) (im :: ims) d (hcs ▸ hcellsOk) (his ▸ himmsOk) hd

private theorem ctl_useCounts_ge_two {fd : Cfg.Fun} {i j : Nat} {bi bj : Cfg.Block} {x : Nat}
    (hi : fd.blocks[i]? = some bi) (hj : fd.blocks[j]? = some bj) (hne : i ≠ j)
    (h1 : x ∈ blockUses bi) (h2 : x ∈ blockUses bj) :
    2 ≤ (useCounts fd).getD x 0 := by
  rw [useCounts_getD, List.count_flatMap]
  have hsum := two_le_sum_map (fun b => (blockUses b).count x) hne hi hj
  have hc1 : 1 ≤ (blockUses bi).count x := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (blockUses bj).count x := List.count_pos_iff.mpr h2
  change _ ≤ (fd.blocks.map fun b => (blockUses b).count x).sum
  omega

private def natPickCtl (wx : Word) (z s dd : Option PEdge) : Option PEdge :=
  if wx = 0 then pick3 z dd s else pick3 s dd z

private theorem natSwitchCtl_reaches {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {mem : X86.Memory} {ctx : Word} {rest : List Lir.Frame} {x : Nat}
    {es : List (KeyKind × PEdge)} {dd : Option PEdge} {st st' stF : St}
    (h : (Lower.natSwitchRaw x es dd).run st = .ok ((), st'))
    (hg : Grows st' stF) (hC : Ext C stF) {ρl : Lir.Env} {wx : Word}
    (hx : ρl[x]? = some wx) {pe : PEdge}
    (hpick : natPickCtl wx (zeroEdge es) (succEdge es) dd = some pe) :
    ∃ le, resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl := by
  have hxv : (Lir.Arg.v x).eval ρl = some wx := hx
  have h0 : (Lir.Arg.imm 0).eval ρl = some 0 := rfl
  cases hz : zeroEdge es <;> cases hs : succEdge es <;> cases dd <;>
    simp only [Lower.natSwitchRaw, hz, hs] at h <;> rw [close_run] at h <;>
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h <;> subst h <;>
    simp only [natPickCtl, pick3, hz, hs] at hpick
  all_goals first
    | (obtain ⟨lt, le, hlt, hle, hr⟩ := closed_br hF hH hg hC (mem := mem) (ctx := ctx) (rest := rest) hxv h0
       by_cases hw : wx = 0
       · simp only [hw, ↓reduceIte, Option.some.injEq] at hpick
         subst hpick
         exact ⟨lt, hlt, by simpa [hw, Lir.holds_eq] using hr⟩
       · simp only [hw, ↓reduceIte, Option.some.injEq] at hpick
         subst hpick
         exact ⟨le, hle, by simpa [hw, Lir.holds_eq] using hr⟩)
    | (split at hpick <;> simp only [Option.some.injEq] at hpick <;> subst hpick <;>
        exact closed_jump hF hH hg hC ρl)
    | (split at hpick <;> simp at hpick)

private theorem ctl_mapM_switchKindRaw_nat {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat}
    (hdisj : R.base.known.natZero ≠ R.base.known.natSucc) :
    ∀ (alts : List (Key.CtorKey × Cfg.Edge)) (st : St),
      (∀ ke ∈ alts, R.base.known.natZero = some ke.1 ∨ R.base.known.natSucc = some ke.1) →
      (alts.mapM (LowerRaw.switchKindRaw f R src)).run st =
        .ok (alts.map fun (k, e) =>
          (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, e), st)
  | [], _, _ => rfl
  | (k, e) :: rest, st, hall => by
    simp only [List.mapM_cons]
    have hk : keyKind R.base k =
        some (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ) := by
      unfold keyKind
      rcases hall (k, e) (by simp) with hnz | hns
      · simp [hnz]
      · have hne : (R.base.known.natZero == some k) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          exact hdisj (he.trans hns.symm)
        simp [hne, hns]
    have h1 : (LowerRaw.switchKindRaw f R src (k, e)).run st =
        .ok ((if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, e), st) := by
      simp [LowerRaw.switchKindRaw, hk, StateT.run, pure, StateT.pure, Except.pure]
    rw [run_bind_eq h1,
      run_bind_eq (ctl_mapM_switchKindRaw_nat hdisj rest st fun q hq => hall q (List.mem_cons_of_mem _ hq))]
    rfl

private theorem natPickCtl_of_selectEdge {K : Lam.Known}
    (hdisj : K.natZero ≠ K.natSucc) {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hall : ∀ ke ∈ alts, K.natZero = some ke.1 ∨ K.natSucc = some ke.1)
    {n : Nat} (hlt64 : n < 2 ^ 64) {key : Key.CtorKey} {e : Cfg.Edge}
    (hkey : (n = 0 ∧ K.natZero = some key) ∨ (n ≠ 0 ∧ K.natSucc = some key))
    (hsel : Cfg.selectEdge key alts d = some e) :
    natPickCtl (UInt64.ofNat n)
      (zeroEdge (alts.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))))
      (succEdge (alts.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))))
      (d.map fun e' => (⟨.blk e'.target, []⟩ : PEdge)) = some ⟨.blk e.target, []⟩ := by
  have hzeroAux : ∀ (l : List (Key.CtorKey × Cfg.Edge)),
      (∀ ke ∈ l, K.natZero = some ke.1 ∨ K.natSucc = some ke.1) →
      K.natZero = some key →
      match zeroEdge (l.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))) with
      | some pe => Cfg.selectEdge key l d = some e → pe = ⟨.blk e.target, []⟩
      | none => Cfg.selectEdge key l d = d := by
    intro l
    induction l with
    | nil => intro _ _; simp [zeroEdge, Cfg.selectEdge]
    | cons hd tl ih =>
      intro hl hnz
      obtain ⟨k, e'⟩ := hd
      have htl := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hnz
      rcases hl (k, e') (by simp) with hkz | hks
      · have hkeq : k = key := Option.some.inj (hkz.symm.trans hnz)
        subst hkeq
        have hkzB : (K.natZero == some k) = true := by simp [hkz]
        simp only [List.map_cons, hkzB, ↓reduceIte, zeroEdge, List.find?_cons,
          isZero, Option.map_some, Cfg.selectEdge, Option.some.injEq]
        intro he; subst he; rfl
      · have hneZ : (K.natZero == some k) = false := by
          rw [beq_eq_false_iff_ne]; intro he; exact hdisj (he.trans hks.symm)
        have hneK : k ≠ key := fun he => hdisj (hnz.trans (he ▸ hks.symm))
        simp only [List.map_cons, hneZ, Bool.false_eq_true, ↓reduceIte, zeroEdge, List.find?_cons,
          isZero, Cfg.selectEdge, hneK]
        exact htl
  have hsuccAux : ∀ (l : List (Key.CtorKey × Cfg.Edge)),
      (∀ ke ∈ l, K.natZero = some ke.1 ∨ K.natSucc = some ke.1) →
      K.natSucc = some key →
      match succEdge (l.map fun (k, e') => (if K.natZero == some k then KeyKind.zero else KeyKind.succ, (⟨.blk e'.target, []⟩ : PEdge))) with
      | some pe => Cfg.selectEdge key l d = some e → pe = ⟨.blk e.target, []⟩
      | none => Cfg.selectEdge key l d = d := by
    intro l
    induction l with
    | nil => intro _ _; simp [succEdge, Cfg.selectEdge]
    | cons hd tl ih =>
      intro hl hns
      obtain ⟨k, e'⟩ := hd
      have htl := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hns
      rcases hl (k, e') (by simp) with hkz | hks
      · have hkzB : (K.natZero == some k) = true := by simp [hkz]
        have hneK : k ≠ key := fun he => hdisj (hkz.trans (he ▸ hns.symm))
        simp only [List.map_cons, hkzB, ↓reduceIte, succEdge, List.find?_cons,
          isSucc, Cfg.selectEdge, hneK]
        exact htl
      · have hkeq : k = key := Option.some.inj (hks.symm.trans hns)
        subst hkeq
        have hneZ : (K.natZero == some k) = false := by
          rw [beq_eq_false_iff_ne]; intro he; exact hdisj (he.trans hks.symm)
        simp only [List.map_cons, hneZ, Bool.false_eq_true, ↓reduceIte, succEdge, List.find?_cons,
          isSucc, Option.map_some, Cfg.selectEdge, Option.some.injEq]
        intro he; subst he; rfl
  rcases hkey with ⟨rfl, hnz⟩ | ⟨hne0, hns⟩
  · have haux := hzeroAux alts hall hnz
    simp only [natPickCtl, show UInt64.ofNat 0 = 0 from rfl, ↓reduceIte, pick3]
    cases hz : zeroEdge _ with
    | some pe => rw [hz] at haux; exact congrArg some (haux hsel)
    | none => rw [hz] at haux; rw [haux] at hsel; simp [hsel]
  · have hneW : UInt64.ofNat n ≠ 0 := by
      intro h0
      have hto := congrArg UInt64.toNat h0
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at hto
      exact hne0 hto
    have haux := hsuccAux alts hall hns
    simp only [natPickCtl, hneW, ↓reduceIte, pick3]
    cases hs : succEdge _ with
    | some pe => rw [hs] at haux; exact congrArg some (haux hsel)
    | none => rw [hs] at haux; rw [haux] at hsel; simp [hsel]

/-! ## The switch step -/

/-- A switch edge without arguments into a block without parameters: from the reached edge to
the head of the target block, the cursor there and the register relation kept. -/
private theorem complete_nil_switch_cells
    {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program} {C : List PBlock}
    {fd : Cfg.Fun} {function : Lir.Func} {starts : NatMap Nat}
    {source : Cfg.Frame} {off : Nat} {e : Cfg.Edge} {targetBlock : Cfg.Block}
    {pe : PEdge} {le : Lir.Edge} {mem : X86.Memory} {ctx : Word} {callers : List Lir.Frame}
    {ρl ρl' : Lir.Env} {s : Lir.State} {W : WordDefs.WordDefs} {addresses : AddressMap}
    {bound : Nat}
    (lookup : P.fun? source.fn = some fd) (targetLookup : lp.funcs[source.fn]? = some function)
    (layout : LoweredCells R source.fn fd function starts)
    (start : ∃ eoff, starts.get? source.blk = some eoff ∧ eoff ≤ off)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (hargs : e.args = []) (htpNil : targetBlock.params = [])
    (hok : EdgeOk C source.fn R.base e pe) (hback : e.back = decide (e.target ≤ source.blk))
    (hres : resolveEdge source.fn off starts pe = .ok le)
    (hreach : ReachesEdge lp source.fn function mem ctx callers off s le ρl')
    (hkeep : ∀ y < bound, ρl'[y]? = ρl[y]?)
    (env : CellsEnvRel R W fd addresses bound source ρl) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) s cost (Lir.atState mem ctx source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv := by
  have hnoLoop : ¬ LoopGuardAt fd function targetBlock starts := by
    intro ⟨_, _, _, _, _, _, _, gp, _, _, _, _, _, hgpLen, hgpPfx, _, _, _⟩
    rw [htpNil] at hgpLen
    simp only [List.length_nil] at hgpLen
    omega
  obtain ⟨_, _, _, _, ⟨ot, hot, _, _⟩, _, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
  rcases layout.head targetBlockLookup hot with ⟨tb, htb, htp⟩ | hloop
  · have htbParams : tb.params = [] := by
      rw [htp]; unfold headParams; simp [htpNil]
    have hpe : pe = ⟨.blk e.target, []⟩ := by
      rcases hok with ⟨las, hop, hpe⟩ | ⟨l, hop, _, _⟩
      · rw [hargs] at hop
        simp only [Lower.operandsAt, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hop
        subst hop; exact hpe
      · rw [hargs] at hop
        simp [Lower.operandsAt, pure, Except.pure] at hop
    subst hpe
    simp only [resolveEdge, resolveTgt, hot, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hres
    subst hres
    obtain ⟨c0, L, pos, hlow, hstar, hstep⟩ := hreach
    have h1 := hstep [] tb ρl' rfl htb (by simp [htbParams, Lir.bindParams])
    have env' : CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env } ρl' :=
      ⟨env.words.agree hkeep, env.raws.agree fun hl _ => hkeep _ (env.words.dom hl), env.imm,
        env.wl⟩
    refine ⟨c0 + (decide (ot ≤ L)).toNat, ρl', ot, ?_, hstar.trans (Lir.star_of_step h1),
      CellsCursor.head lookup targetLookup layout targetBlockLookup hot (fun _ => hnoLoop)
        source.env ρl', env'⟩
    cases hb : e.back with
    | false => simp
    | true =>
      rw [hb] at hback
      have hle : e.target ≤ source.blk := of_decide_eq_true hback.symm
      obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
      have hotLe : ot ≤ eoff := layout.mono hot hsrcStart hle
      simp only [Bool.toNat_true]
      rw [decide_eq_true (by omega)]; simp
  · exact absurd hloop.2.2.1 hnoLoop

private theorem selectEdge_mem {key : Key.CtorKey} {d : Option Cfg.Edge} {e : Cfg.Edge} :
    ∀ {l : List (Key.CtorKey × Cfg.Edge)}, Cfg.selectEdge key l d = some e →
      (∃ k, (k, e) ∈ l) ∨ d = some e
  | [], h => .inr h
  | (k, e') :: tl, h => by
    simp only [Cfg.selectEdge] at h
    split at h
    · cases h; exact .inl ⟨k, by simp⟩
    · rcases selectEdge_mem h with ⟨k', hk'⟩ | hde
      · exact .inl ⟨k', List.mem_cons_of_mem _ hk'⟩
      · exact .inr hde

/-- **The switch step of the cell lowering, comparison not fused.** The block's comparison, if
the block is `fusable`, is tested and has a library entry, so the lowering of the terminator is
`switchRaw`. A tagged scrutinee is dispatched by `Lower.switch` (`dispatch`, given the
scrutinee's cell word); a raw `Nat` scrutinee by `natSwitchRaw` on its raw word. The step never
stops. -/
theorem CellsCursor.switch_step {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = [])
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hterm : block.term = .switch x alts d)
    (hxOk : R.varWidth source.fn x = none ∨
      (R.base.known.natZero ≠ R.base.known.natSucc ∧ alts ≠ [] ∧
        ∀ ke ∈ alts, R.base.known.natZero = some ke.1 ∨ R.base.known.natSucc = some ke.1))
    (haltsNil : ∀ ke ∈ alts, ke.2.args = []) (hdNil : ∀ e, d = some e → e.args = [])
    (unfused : ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') →
      (Rt.NatCells.fusedTested source.fn R c a a' &&
        (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true)
    {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (tested : TestedWord R fd block addresses source target.env)
    (supply : bound ≤ supOf fd)
    {H : Own.Heap true} {v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    {e : Cfg.Edge}
    (hval : source.env.get? x = some v)
    (hctor : v.asCtor R.base.known H = some (key, fields))
    (hsel : Cfg.selectEdge key alts d = some e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (htpNil : targetBlock.params = [])
    (running : target.dsts = []) (mem : X86.Memory) (context : Word) (callers : List Lir.Frame)
    (dispatch : ∀ {function starts off chunk state final},
      lp.funcs[source.fn]? = some function →
      Holds source.fn function off starts chunk →
      (Lower.switch source.fn R.base source.blk x alts d).run state = .ok ((), final) →
      Labels state → Open state → Ext chunk final → bound ≤ state.fresh →
      (∃ w, CellWord addresses v w ∧ target.env[x]? = some w) →
      R.varWidth source.fn x = none →
      ∃ pe le ρl', EdgeOk chunk source.fn R.base e pe ∧
        e.back = decide (e.target ≤ source.blk) ∧
        resolveEdge source.fn off starts pe = .ok le ∧
        ReachesEdge lp source.fn function mem context callers (off + state.cur)
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
            callers)
          le ρl' ∧
        ∀ y < bound, ρl'[y]? = target.env[y]?) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened,
    fresh, _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  have haltsOk : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ source.blk) :=
    fun ke hke => ⟨haltsNil ke hke,
      layout.edges blockLookup (by rw [hterm]; simp [Cfg.Term.edges]; left; exact ⟨ke.1, hke⟩)⟩
  have hdOk : ∀ e', d = some e' → e'.args = [] ∧ e'.back = decide (e'.target ≤ source.blk) :=
    fun e' he' => ⟨hdNil e' he',
      layout.edges blockLookup (by rw [hterm, he']; simp [Cfg.Term.edges])⟩
  have heOk : e.args = [] ∧ e.back = decide (e.target ≤ source.blk) := by
    rcases selectEdge_mem hsel with ⟨k, hk⟩ | hde
    · exact haltsOk (k, e) hk
    · exact hdOk e hde
  have heNil : e.args = [] := heOk.1
  -- The lowering of the terminator is `switchRaw`, and a tagged scrutinee holds its cell word.
  have hcode : (Rt.NatCells.switchRaw source.fn R source.blk x alts d).run state =
        .ok ((), final) ∧
      (R.varWidth source.fn x = none →
        ∃ w, CellWord addresses v w ∧ target.env[x]? = some w) := by
    unfold restActCells at lowering
    cases hf : fusable R.base (useCounts fd) block with
    | none =>
      simp only [hf, Rt.NatCells.instrsRaw, StateT.run, bind, StateT.bind, pure, StateT.pure,
        Except.bind, Except.pure, ↓reduceIte] at lowering
      rw [hterm] at lowering
      simp only [Rt.NatCells.termRaw] at lowering
      refine ⟨lowering, fun hwx => ?_⟩
      have hnotFused : ¬ Fused R.base fd x := by
        intro hfx
        obtain ⟨blk', b', pre', c', a', b'', alts', d', hbl', hfus', htm'⟩ := hfx
        have huniq : blk' = source.blk := by
          obtain ⟨y', op', alts'', d'', hbody', _, htm'', hcnt, _⟩ := fusable_some hfus'
          have hyx : y' = x := by rw [htm'] at htm''; cases htm''; rfl
          subst y'
          by_cases hne : blk' = source.blk
          · exact hne
          · exfalso
            have huse1 : x ∈ blockUses b' := by
              simp only [blockUses, List.mem_append, htm']; right; simp [Cfg.Check.termVars]
            have huse2 : x ∈ blockUses block := by
              simp only [blockUses, List.mem_append, hterm]; right; simp [Cfg.Check.termVars]
            have hge2 : 2 ≤ (useCounts fd).getD x 0 :=
              ctl_useCounts_ge_two hbl' blockLookup hne huse1 huse2
            omega
        subst huniq; rw [blockLookup] at hbl'; cases hbl'; rw [hf] at hfus'; cases hfus'
      have hnotOmit : ¬ OmitW (R.varWidth source.fn) (Fused R.base fd) x := by
        rintro (h1 | h2)
        · exact hnotFused h1
        · rw [hwx] at h2; cases h2
      exact env.words.word hval hnotOmit
    | some p =>
      obtain ⟨init, c, a, a'⟩ := p
      have hgate := unfused init c a a' hf
      simp only [hf, hgate, ↓reduceIte, Rt.NatCells.instrsRaw, StateT.run, bind, StateT.bind,
        pure, StateT.pure, Except.bind, Except.pure] at lowering
      rw [hterm] at lowering
      simp only [Rt.NatCells.termRaw] at lowering
      rw [Bool.and_eq_true] at hgate
      obtain ⟨w, hw, hr, -⟩ := tested init c a a' hf hgate.1 hgate.2 empty x alts d hterm v hval
      exact ⟨lowering, fun _ => ⟨w, hw, hr⟩⟩
  obtain ⟨lowering, hxWord⟩ := hcode
  cases hwx : R.varWidth source.fn x with
  | none =>
    rw [switchCells_nil_eq hwx haltsOk hdOk] at lowering
    obtain ⟨pe, le, ρl', hok, hback, hres, hreach, hkeep⟩ :=
      dispatch targetLookup held lowering labeled opened extension hsup (hxWord hwx) hwx
    have hreach0 : ReachesEdge lp source.fn function mem context callers off
        (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
        le ρl' := by
      obtain ⟨c0, L, posL, hL, hst, hstep⟩ := hreach
      exact ⟨c0, L, posL, by omega, hst, hstep⟩
    exact complete_nil_switch_cells lookup targetLookup layout start targetBlockLookup
      heNil htpNil hok hback hres hreach0 hkeep env
  | some wx =>
    rcases hxOk with hnone | ⟨hdisj, hneNil, hnatAlts⟩
    · rw [hwx] at hnone; cases hnone
    · obtain ⟨u, hρx, hrawX⟩ := env.raws.word hval hwx
      obtain ⟨n, rfl, hltWx, rfl⟩ := hrawX.lit
      have hlt64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hltWx (by cases wx <;> decide)
      have hkeyNat : (n = 0 ∧ R.base.known.natZero = some key) ∨
          (n ≠ 0 ∧ R.base.known.natSucc = some key) := by
        cases n with
        | zero =>
          cases hnz : R.base.known.natZero <;> simp [Own.RVal.asCtor, hnz] at hctor
          exact .inl ⟨rfl, by rw [hctor.1]⟩
        | succ m =>
          cases hns : R.base.known.natSucc <;> simp [Own.RVal.asCtor, hns] at hctor
          exact .inr ⟨Nat.succ_ne_zero m, by rw [hctor.1]⟩
      unfold Rt.NatCells.switchRaw at lowering
      have hsk := ctl_mapM_switchKindRaw_nat (f := source.fn) (R := R.toRawTables)
        (src := source.blk) hdisj alts state hnatAlts
      rw [run_bind_eq hsk] at lowering
      let es := alts.map fun (k, e') =>
        (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ, e')
      have hfiltEq : es.filter (·.1.isNat) = es := by
        apply List.filter_eq_self.mpr
        intro q hq
        obtain ⟨⟨k, e'⟩, _, rfl⟩ := List.mem_map.1 hq
        dsimp only
        split <;> rfl
      have hnotEmpty : (!es.isEmpty) = true := by
        cases alts with
        | nil => exact absurd rfl hneNil
        | cons _ _ => rfl
      have hesOk : ∀ q ∈ es, q.2.args = [] ∧ q.2.back = decide (q.2.target ≤ source.blk) := by
        intro q hq
        obtain ⟨⟨k, e'⟩, hke, rfl⟩ := List.mem_map.1 hq
        exact haltsOk (k, e') hke
      have hdR : (d.mapM (Rt.NatCells.edgeRaw source.fn R source.blk)).run state =
          .ok (d.map fun e' => (⟨.blk e'.target, []⟩ : PEdge), state) := by
        cases d with
        | none => rfl
        | some e' =>
          obtain ⟨hnil, hback⟩ := hdOk e' rfl
          have h1 := (edgeCells_nil_eq (f := source.fn) (R := R) (src := source.blk) hnil hback
            state).1
          simp only [StateT.run] at h1
          simp [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
            Except.pure, h1]
      dsimp only at lowering
      have hlowNat : (do
          let es' ← es.mapM fun (p : KeyKind × Cfg.Edge) => do
            pure (p.1, ← Rt.NatCells.edgeRaw source.fn R source.blk p.2)
          let dd ← d.mapM (Rt.NatCells.edgeRaw source.fn R source.blk)
          if (R.varWidth source.fn x).isSome then Lower.natSwitchRaw x es' dd
          else Lower.natSwitch x es' dd).run state = .ok ((), final) := by
        simpa only [es, hfiltEq, hnotEmpty, beq_self_eq_true, ↓reduceIte] using lowering
      rw [run_bind_eq (mapM_edgeCells_nat_nil_eq es state hesOk), run_bind_eq hdR] at hlowNat
      simp only [hwx, Option.isSome_some, ↓reduceIte] at hlowNat
      have hesMap : (es.map fun p => (p.1, (⟨.blk p.2.target, []⟩ : PEdge))) =
          alts.map fun (k, e') =>
            (if R.base.known.natZero == some k then KeyKind.zero else KeyKind.succ,
              (⟨.blk e'.target, []⟩ : PEdge)) := by
        simp [es, List.map_map]
      rw [hesMap] at hlowNat
      have hpick := natPickCtl_of_selectEdge hdisj hnatAlts hlt64 hkeyNat hsel
      obtain ⟨le, hres, hreach⟩ :=
        natSwitchCtl_reaches targetLookup held hlowNat (Grows.refl _) extension hρx hpick
      have hokE : EdgeOk chunk source.fn R.base e ⟨.blk e.target, []⟩ :=
        .inl ⟨[], by simp [Lower.operandsAt, heNil, pure, Except.pure], rfl⟩
      have hreach0 : ReachesEdge lp source.fn function mem context callers off
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
            callers)
          le target.env := by
        obtain ⟨c0, L, posL, hL, hst, hstep⟩ := hreach
        exact ⟨c0, L, posL, by omega, hst, hstep⟩
      exact complete_nil_switch_cells lookup targetLookup layout start targetBlockLookup
        heNil htpNil hokE heOk.2 hres hreach0 (fun _ _ => rfl) env

end IxCC.Cfg.Rc.Proof.Array.Cells
