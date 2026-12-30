import IxCC.Cfg.Rc.Proof.Array.CellsCallArgs
import IxCC.Cfg.Rc.Proof.Array.CellsResultMap
import IxCC.Cfg.Rc.Proof.Array.CellsCallOwned
import IxCC.Cfg.Rc.Proof.Array.CellsEntryResult

/-! # The call step of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_call_result`: `x := f args; k` has its `CellsResultAt` (`CallResultSpec`), given the entry of
user functions (`EntryActivationSpec`) and the per-function facts of the compile
(`CellsFunFacts`). It follows `arr_call_result`:

* the owned side takes the call's operands as in the default route;
* `CellsCursor.step_call` runs the operands' coercion (or stops with heap exhaustion) up to the call
  statement; `cells_call_argsFit` gives its `ArgsFit`;
* the callee is entered by `EntryActivationSpec` over the heap state after the coercion, and runs
  by the induction hypothesis at the smaller clock;
* on return, `step_call`'s continuation binds the result (`retFit_of` gives its `RetFit`), and
  `cells_call_continue` builds the caller's activation for `k` and composes the runs
  (`CellsResultAt.prefix`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Small facts -/

private theorem mapM_cons_ok {α β ε : Type} {g : α → Except ε β} {a : α} {l : List α} {r : List β}
    (h : (a :: l).mapM g = .ok r) : ∃ b r', g a = .ok b ∧ l.mapM g = .ok r' ∧ r = b :: r' := by
  rw [List.mapM_cons] at h
  cases hb : g a with
  | error e => rw [hb] at h; cases h
  | ok b =>
    cases hl : l.mapM g with
    | error e => rw [hb, hl] at h; cases h
    | ok r' =>
      rw [hb, hl] at h
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨b, r', rfl, rfl, h.symm⟩

private theorem cells_rhsOk_call_inv {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {g : Fir.FunId} {args : List Fir.Arg} {τ : Shape.Shape}
    (h : Fir.Shape.RhsOk F cert fs (.call g args) τ) :
    Fir.Shape.ArgsOk fs args (cert.fn g).params ∧
    (∀ w, Fir.Shape.ValOk cert Fir.Shape.arrEnc (cert.fn g).ret w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc τ w) ∧
    ShapeLeRep (cert.fn g).ret τ := by
  generalize hr : Fir.Rhs.call g args = r at h
  induction h with
  | call hargs => cases hr; exact ⟨hargs, fun _ hv => hv, ShapeLeRep.refl _⟩
  | weaken _ hle ih =>
    obtain ⟨hargs, hv, hrp⟩ := ih hr
    exact ⟨hargs, fun w hw => Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert _ _ w hle (hv w hw),
      ShapeLeRep.trans hrp (ShapeLeRep.of_le hle)⟩
  | _ => cases hr

private theorem cells_evalArgs_mem_arg {ρo : Own.Env} :
    ∀ {args : List Fir.Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → (∃ a, a ∈ args ∧ Own.evalArg ρo a = some v)
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := cells_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

/-- The values of operands over an environment bounded by `n` are bounded by `n`. -/
theorem ownEvalArgs_bounded {n : Nat} {ρ : Own.Env} (hb : Own.Plain.EnvBounded n ρ)
    {as : List Fir.Arg} {vs : List RVal} (hvs : Own.evalArgs ρ as = some vs) :
    ∀ v ∈ vs, Own.Plain.Bounded n v := by
  intro v hv
  obtain ⟨a, -, ha⟩ := cells_evalArgs_mem_arg hvs v hv
  cases a with
  | var y => exact hb y v ha
  | lit l =>
    simp only [Own.evalArg, Option.some.injEq] at ha
    subst ha; trivial
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at ha
    subst ha; trivial

/-- A block whose last instruction is a call is not `fusable`. -/
theorem not_fusable_call {T : Rt.Lower.Tables} {uses : Src.NatMap Nat} {b : Cfg.Block}
    {pre : List Cfg.Instr} {x g : Nat} {as : List Fir.Arg}
    (hbody : pre ++ [Cfg.Instr.bind x (.fir (.call g as))] = b.body) :
    fusable T uses b = none := by
  cases hf : fusable T uses b with
  | none => rfl
  | some q =>
    obtain ⟨init, c, a, a'⟩ := q
    obtain ⟨y, op, _, _, impossible, _⟩ := fused_last hf hbody
    simp only [Cfg.Instr.bind.injEq] at impossible
    cases impossible.2

/-- A user call is consumed unchanged in the cells mode. -/
theorem cellsConsume_user_call {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x g : Nat}
    {args : List Fir.Arg} (uniqSets : ArrayUniq.ProgramUniqSets) (hg : g < P.base.size) :
    ArrayNative.consume P l L f (.bind x (.fir (.call g args))) uniqSets true true =
      .ok (.bind x (.fir (.call g args))) := by
  have h1 : g ≠ P.base.size := by omega
  have h2 : g ≠ P.base.size + 1 := by omega
  have h3 : g ≠ P.base.size + 2 := by omega
  have h4 : g ≠ P.base.size + 3 := by omega
  have h5 : g ≠ P.base.size + 4 := by omega
  have hres : reserved P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [reserved, h1, h2]
  have hru : isReuseOp P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [isReuseOp, h3, h4]
  have heu : isEnsureUniqOp P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [isEnsureUniqOp, h5]
  simp [ArrayNative.consume, hres, hru, heu, pure, Except.pure]

theorem forall2_den_mem {H : Own.Heap true} :
    ∀ {vs : List Own.RVal} {ws : List Fir.Val}, Sem.Forall2 (Own.Proof.Den H) vs ws →
      ∀ v ∈ vs, ∃ w, Own.Proof.Den H v w
  | _, _, .nil, _, hv => by cases hv
  | _, _, .cons h t, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨_, h⟩
    · exact forall2_den_mem t v hv'

/-- **The cursor at a user call**: the consumed rest of the block, the cursor at the call, and the
block the call is in. -/
theorem cells_consumed_call {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets} {function : Cfg.Fun}
    (cursor : CellsConsumedCursor F P pairs slow lp source target uniqSets)
    (lookup : (consumed P pairs).fun? source.fn = some function)
    {x g : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g args)) :: tail) (hg : g < P.base.size) :
    ∃ rest block pre,
      tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
        uniqSets true true) = .ok rest ∧
      CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
        { source with rest := .bind x (.fir (.call g args)) :: rest } target ∧
      function.blocks[source.blk]? = some block ∧
      pre ++ (.bind x (.fir (.call g args)) :: rest) = block.body := by
  obtain ⟨all, hall, cur⟩ := cursor
  rw [head] at hall
  obtain ⟨b, rest, hb, hrest, rfl⟩ := mapM_cons_ok hall
  rw [cellsConsume_user_call uniqSets hg] at hb
  cases hb
  refine ⟨rest, ?_⟩
  have cur' := cur
  obtain ⟨fd, block, _, _, _, _, _, _, hfd, hblock, _, _, _, _, _, _, _, _, _, ⟨pre, body⟩, _⟩ :=
    cur'
  rw [lookup] at hfd
  cases hfd
  exact ⟨block, pre, hrest, cur, hblock, body⟩


/-- A `CellsReturned`'s result shape clause, at the pair's components. -/
theorem retShape_valOk {c : Fir.Shape.ShapeCert} {σ : Shape.Shape} {v : Fir.Val}
    (h : Fir.Shape.ValOk (c, σ).1 Fir.Shape.arrEnc (c, σ).2 v) :
    Fir.Shape.ValOk c Fir.Shape.arrEnc σ v := h

/-- A `CellsReturned`'s result representation clause, at the pair's components. -/
theorem retShape_valRepOk {α : Type} {c : Fir.Shape.ShapeCert} {σ : Shape.Shape}
    {M : RawW.RepModel α} {v : α} (h : RawW.ValRepOk (c, σ).1 M (c, σ).2 v) :
    RawW.ValRepOk c M σ v := h


/-- A block that is not `fusable` at the end of the source block has no fused compare. -/
theorem fusedDoneCells_of_unfused {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {block : Cfg.Block} {H : Own.Heap true} {source : Cfg.Frame}
    (h : source.rest = [] → fusable R.base (useCounts fd) block = none) :
    FusedDoneCells R fd block H source := by
  intro init c a a' hf hr
  rw [h hr] at hf
  cases hf

/-- A block that is not `fusable` at the end of the source block tests no compared word. -/
theorem testedWord_of_unfused {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {addresses : AddressMap} {source : Cfg.Frame} {target : Lir.Env}
    (h : source.rest = [] → fusable R.base (useCounts fd) block = none) :
    TestedWord R fd block addresses source target := by
  intro init c a a' hf _ _ hr
  rw [h hr] at hf
  cases hf

/-- The source evaluation of a call whose operands evaluate to `logical`, of the arity of the
callee `callee`. -/
theorem cells_call_eval {F : Fir.Program} {clock : Nat} {ρ : Fir.Env} {J : List Fir.JEntry}
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code} {callee : Fir.Fun}
    {logical : List Fir.Val} (lookup : F.fun? f = some callee)
    (sourceArgs : Fir.evalArgs ρ args = some logical)
    (arity : logical.length = callee.params.length) :
    Fir.eval F clock ρ J (Own.Plain.eraseCode (.bind x (.call f args) k)) =
      (Sem.later clock fun c =>
        Fir.eval F c (Fir.bindAll .leaf (callee.params.map Prod.fst) logical) []
          callee.body).bind
        fun v => Fir.eval F clock (ρ.insert x v) J (Own.Plain.eraseCode k) := by
  simp only [Own.Plain.eraseCode]
  rw [Fir.eval_bindCall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock lookup logical]
  unfold Fir.callFun
  rw [ite_eq_left arity]

/-- **The shape facts of a call** `x := f args; k` at a layout `L`: the shapes of `k`, the
callee's result flowing into `x` (certified and represented), and the operands' shapes and
representations at the callee's parameters. -/
theorem cells_call_shape {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {memory : X86.Memory} {fn : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (shape : CellsShapeState F L H addresses memory fn Γ sourceEnv ownedEnv sourceJoins
      ownedJoins (.bind x (.call f args) k))
    (hbox : Fir.ShapeInfer.allBoxedTableOk L.cert (Fir.ShapeInfer.allBoxedTable L.cert) = true)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (ownArgs : Own.evalArgs ownedEnv args = some fields)
    (havArgs : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) :
    ∃ fs : Fir.Shape.FunShapes, FsRefines fs (L.cert.fn fn) ∧
      Fir.Shape.CodeOk F L.cert fs (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs sourceEnv ∧
      (∀ w, Fir.Shape.ValOk L.cert Fir.Shape.arrEnc (L.cert.fn f).ret w →
        Fir.Shape.ValOk L.cert Fir.Shape.arrEnc (fs.var x) w) ∧
      (∀ {H' : Own.Heap true} {a' : AddressMap} {m' : X86.Memory} {v : Own.RVal},
        RawW.ValRepOk L.cert (arrRepModel H' a' m') (L.cert.fn f).ret v →
        RawW.ValRepOk L.cert (arrRepModel H' a' m') ((L.cert.fn fn).var x) v) ∧
      Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc (L.cert.fn f).params logical ∧
      Sem.Forall2 (RawW.ValRepOk L.cert (arrRepModel H addresses memory)) (L.cert.fn f).params
        fields := by
  obtain ⟨fs, href, hco0, henvFs⟩ := shape.codeOk
  have hco : Fir.Shape.CodeOk F L.cert fs (.bind x (.call f args) (Own.Plain.eraseCode k)) := by
    rcases hco0 with h | ⟨_, _, _, _, _, h, _⟩
    · exact h
    · simp [Own.Plain.eraseCode] at h
  cases hco with | bind hrhsOk hkOk =>
  obtain ⟨hargsOk, hretValFn, hretLeRep⟩ := cells_rhsOk_call_inv hrhsOk
  have hflows := shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  exact ⟨fs, href, hkOk, henvFs, hretValFn,
    fun h => flowOkRep_sound_rep hbox
      (ShapeLeRep.trans hretLeRep (ShapeLeRep.of_le (href.var_le x))) hflows.1.2 h,
    cellsShape_args_valOk henvFs hargsOk sourceArgs,
    cellsShape_args_valRepOk hbox shape href hargsOk hflows.1.1 ownArgs havArgs⟩

/-- The all-boxed table of the cells layout's certificate is consistent. -/
theorem cells_boxTable {F : Fir.Program} {P : Program}
    (hparts : ArrLayoutOkParts F (cellsArrL F)) :
    Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
  (congrArg (fun c : Fir.Shape.ShapeCert =>
    Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true)
    (cellsL_cert F P)).mpr hparts.allBoxedOk

section CallSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}

/-- **The operands of a call fit the callee's parameter positions** (`ArgsFit`). -/
theorem cells_call_fits
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow) {fn f x : Nat} {args : List Fir.Arg}
    {function : Cfg.Fun} (lookup : (consumed P pairs).fun? fn = some function)
    (srcRange : fn < P.base.size) {calleeSource : Fir.Fun}
    (calleeLookup : F.fun? f = some calleeSource) {calleeFd : Cfg.Fun}
    (calleeFdLookup : (consumed P pairs).fun? f = some calleeFd)
    (calleeArity : calleeSource.params.length = args.length) {cblock : Cfg.Block}
    (hbMem : cblock ∈ function.blocks)
    (hiMem : Cfg.Instr.bind x (.fir (.call f args)) ∈ cblock.body)
    {frame : Cfg.Frame} (wl : NatCells.WordLits.FrameWL (cellsW F P) frame) (hfn : frame.fn = fn)
    {sourceEnv : Fir.Env}
    (envOk : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn fn)
      sourceEnv)
    {fields : List Own.RVal} {logical : List Fir.Val} {H : Own.Heap true}
    (frameArgs : Own.evalArgs frame.env args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (tagged : NatCells.TaggedArgsOk (cellsW F P) fn
      ((cellsTablesOf F P pairs slow).paramWidths f 0) args) :
    ArgsFit (cellsTablesOf F P pairs slow) fn ((cellsTablesOf F P pairs slow).paramWidths f 0)
      args fields := by
  subst hfn
  have hcert := cellsL_cert F P
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  obtain ⟨hpsCallee, _⟩ := hparts.checked.funs f calleeSource calleeLookup
  have hpsEq := paramsOk_eq hpsCallee
  have funOk := facts.funOk frame.fn function srcRange lookup
  have hv : Fir.Shape.ValsOk (cellsArrL F).cert Fir.Shape.arrEnc
      ((cellsArrL F).cert.fn f).params logical :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.Shape.ValsOk c Fir.Shape.arrEnc (c.fn f).params logical) hcert).mp hvalsOk
  rw [hpsEq] at hv
  exact cells_call_argsFit (cert := (cellsArrL F).cert)
    (σf := ((cellsArrL F).cert.fn frame.fn).var) (σg := ((cellsArrL F).cert.fn f).var)
    (facts.paramWidths f calleeSource calleeLookup)
    (by rw [List.length_map]; exact calleeArity.symm) frameArgs den
    (fun i p w hp hw => valsOk_get hv (by rw [List.getElem?_map, hp]; rfl) hw)
    (fun p sw h => facts.keepsVar f p sw h)
    (fun i p v hp hv hm => by
      rw [← consumed_params adm calleeLookup calleeFdLookup] at hp
      exact cells_paramWord (funOk.call cblock hbMem x f args hiMem) calleeFdLookup frameArgs
        wl i p v hp hv hm)
    (fun y h => facts.keepsVar frame.fn y .w64
      ((cellsTablesOf_varWidth F P pairs slow frame.fn y).symm.trans h))
    (fun i y w ha hw => (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.Shape.ValOk c Fir.Shape.arrEnc ((c.fn frame.fn).var y) w) hcert).mp
        (envOk y w (firEvalArgs_get sourceArgs ha hw)))
    tagged

/-- **The fit of a call's result** in its destination (`RetFit`): from the callee's certified
result shape, the destination's shape (through `fs`), the destination's word facts and the
boxing gate, at the widths `wx`, `wg` of the destination and the callee's result. -/
theorem cells_call_retFit (facts : CellsFunFacts F bodies P pairs slow) {fn x f : Nat}
    {fs : Fir.Shape.FunShapes} (href : FsRefines fs ((cellsL F P).cert.fn fn))
    (hretValFn : ∀ w, Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).ret w → Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (fs.var x) w)
    (hbox2 : (cellsTablesOf F P pairs slow).varWidth fn x = none → (cellsW F P).ret f = false)
    {wx wg : Option Src.Width} (hwx : (cellsTablesOf F P pairs slow).varWidth fn x = wx)
    (hwg : (cellsTablesOf F P pairs slow).retWidth f = wg) (range : f < P.base.size)
    {H : Own.Heap true} {res : Own.RVal} {value : Fir.Val} (den : Own.Proof.Den H res value)
    (vg : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f).ret value)
    (hwordRet : (cellsW F P).mem fn x = true → NatCells.WordLits.IsWord res) :
    RetFit wx wg res := by
  have hcert := cellsL_cert F P
  have vx : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn fn).var x) value :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ value (href.var_le x)
      (hretValFn value vg)
  have vx' : Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc
      (((cellsArrL F).cert.fn fn).var x) value :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.Shape.ValOk c Fir.Shape.arrEnc ((c.fn fn).var x) value) hcert).mp vx
  have vg' : Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc
      ((cellsArrL F).cert.fn f).ret value :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.Shape.ValOk c Fir.Shape.arrEnc (c.fn f).ret value) hcert).mp vg
  have hvx := cellsTablesOf_varWidth F P pairs slow fn x
  have hrw := facts.retWidth f range
  exact retFit_of den (σx := ((cellsArrL F).cert.fn fn).var x)
    (σg := ((cellsArrL F).cert.fn f).ret)
    (fun sw h => facts.keepsVar fn x sw (hvx.symm.trans (hwx.trans h))) vx' hwordRet
    (fun sw h => facts.keepsRet f sw (hrw.symm.trans (hwg.trans h))) vg'
    (fun h => hbox2 (hwx.trans h))

/-! ## After the callee's return -/

/-- **The caller after a binding**: from the right-hand side's result bound to `x` (the owned
state `state` over a context `Γ'`, the heap state, the run `trace` to the frame `after` of `k`, its
cursor and register relation), the code `.bind x rhs k` has its `CellsResultAt` by that of `k`. -/
theorem cells_call_continue
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame} {x : Nat}
    {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x rhs k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    {sourceTail : List Cfg.Instr}
    (resume : ∀ v, At F P { source with rest := sourceTail, env := source.env.insert x v }
      (ownedEnv.insert x v) ownedJoins k rslots)
    (bodyScope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    {fs : Fir.Shape.FunShapes} (href : FsRefines fs ((cellsL F P).cert.fn source.fn))
    (hkOk : Fir.Shape.CodeOk F (cellsL F P).cert fs (Own.Plain.eraseCode k))
    (henvFs : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs sourceEnv)
    {Γ' : Ctx} {owned₁ : List Own.RVal} {value : Fir.Val} {heap' : Own.Heap true}
    {addresses' : AddressMap} {mem' : X86.Memory} {bump' : Lir.Word}
    {slots' : List Slot} {lists' : Nat → List Lir.Word} {v' : Own.RVal} {after : Lir.Frame}
    {cost : Nat}
    (state : Own.Plain.OwnedState (Own.Plain.signatures F) heap' external (live ++ [x]) Γ'
      (sourceEnv.insert x value) (ownedEnv.insert x v') (v' :: owned₁) lex Δ sourceJoins
      ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (typed : checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) true
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns = .ok ())
    (uok : ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x rhs uniqs F.ctors))
    (projNotIn : ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x rhs uniqs F.ctors))
    (slotsNonArr : SlotsNonArr heap' Γ' rslots)
    (havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true)
    (heapState : CellsHeapState P pairs heap' addresses' mem' external ((v' :: owned₁) ++ slotVals)
      context base bump' limit regionBytes slots' lists')
    (bounded' : Own.Plain.Bounded heap'.size v')
    (compatible' : ArrValueCtorOk (arrTablesOf P pairs) v')
    (hvalOkXFs : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var x) value)
    (hvalOkX : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) value)
    (hdenX : Own.Proof.Den heap' v' value)
    (hrepOkX : RawW.ValRepOk (cellsL F P).cert (arrRepModel heap' addresses' mem')
      (((cellsL F P).cert.fn source.fn).var x) v')
    (reach : Own.Plain.ReachablePreserved H heap' external)
    (hpriv : Own.Plain.PrivPreserved H heap' priv)
    (history : HeapHistory H.size addresses heap'.size addresses')
    (liveBack : LiveBack H heap')
    (kinds : ArrKindsPreserved H heap' addresses addresses' memory mem')
    (trace : Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers }
      cost { mem := mem', ctx := context, stack := after :: callers })
    (running : after.dsts = [])
    (cursor' : CellsConsumedCursor F P pairs slow lp
      { source with rest := sourceTail, env := source.env.insert x v' } after
      (arrUniqSetsOf F bodies borrows uniqs true))
    (env' : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
      (funcFirst bodies source.fn sourceFunction)
      { source with rest := sourceTail, env := source.env.insert x v' } after.env)
    (fused' : ∀ block, function.blocks[source.blk]? = some block →
      FusedDoneCells (cellsTablesOf F P pairs slow) function block heap'
        { source with rest := sourceTail, env := source.env.insert x v' })
    (tested' : ∀ block, function.blocks[source.blk]? = some block →
      TestedWord (cellsTablesOf F P pairs slow) function block addresses'
        { source with rest := sourceTail, env := source.env.insert x v' } after.env) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have frame' : CellsFrameState F P pairs slow lp addresses' heap'
      (funcFirst bodies source.fn sourceFunction) function
      { source with rest := sourceTail, env := source.env.insert x v' } after
      (arrUniqSetsOf F bodies borrows uniqs true) :=
    { lookup := before.frame.lookup
      cursor := cursor'
      env := env'
      below63 := before.frame.below63.insert (cells_below63_immVal hdenX hvalOkX)
      bounded := (before.frame.bounded.mono history.growth).insert x bounded'
      compatible := before.frame.compatible.bind x compatible'
      fused := fused'
      tested := tested' }
  have shape' := CellsShapeState.bind_update (Γ' := Γ') before.shape heap.arr.ready
    heap.arr.ordered kinds liveBack hbnd
    ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkXFs⟩ hvalOkX hrepOkX havailSub
    (fun z v hne hz hv => by
      obtain ⟨v₀, w₀, hv₀, _, hden₀⟩ := state.den z hz
      simp only [Src.NatMap.get?_insert, hne, ↓reduceIte] at hv₀
      have : v₀ = v := Option.some.inj (hv₀.symm.trans hv)
      subst this
      exact ⟨w₀, hden₀⟩)
  have activation : CellsActivation F P pairs slow lp heap' addresses' mem' external
      (live ++ [x]) Γ' Δ (sourceEnv.insert x value) (ownedEnv.insert x v') (v' :: owned₁) lex
      sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
      { source with rest := sourceTail, env := source.env.insert x v' } after borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      (ArrayUniq.stepUniqBind uniqVars x rhs uniqs F.ctors)
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns :=
    { owned := state
      typed := typed
      layout := resume v'
      frame := frame'
      shape := shape'
      scope := bodyScope
      running := running
      noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
      joinsNoToList := before.joinsNoToList
      uok := uok
      uniqSetsOk := before.uniqSetsOk.2
      joinsUniqOk := before.joinsUniqOk
      uniqDecsOk := before.uniqDecsOk.bind
      joinsDecsOk := before.joinsDecsOk
      projNotIn := projNotIn
      slotsNonArr := slotsNonArr
      user := before.user }
  exact CellsResultAt.prefix trace reach hpriv history liveBack kinds (Nat.le_add_right _ _)
    (next heap' addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
      (ArrayUniq.stepUniqBind uniqVars x rhs uniqs F.ctors) (live ++ [x]) Γ' Δ
      (sourceEnv.insert x value) (ownedEnv.insert x v') (v' :: owned₁) lex ownedJoins
      sourceFunction function { source with rest := sourceTail, env := source.env.insert x v' }
      after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
      activation heapState)

private theorem cellsTablesOf_wrapSizeId_ne_lt {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f : Nat}
    (hf : f < P.base.size) :
    (cellsTablesOf F P pairs slow).wrapSizeId ≠ some f := by
  intro h
  simp only [cellsTablesOf_eq, NatCells.cellTables, ArrayNative.arrOpWrapperId,
    ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf, Option.some.injEq] at h
  omega

/-- **After the callee's return**: the callee's `CellsReturned` over the heap after the operands'
coercion, the run from the caller's frame to the callee's `ret`, and `step_call`'s continuation
(`hcont`) give the `CellsResultAt` of `x := f args; k` from the bound result on. The callee's
result shape `(cert, σ)`, result width `retW` and word flag `retWord` are those of `returned`;
`hcont` reads the result at the width `slotW = retW`, the destination at `varX`, its word flag at
`wordX`. -/
theorem cells_call_returned
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame} {x f : Nat}
    {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.call f args) k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    {sourceTail : List Cfg.Instr}
    (resume : ∀ v, At F P { source with rest := sourceTail, env := source.env.insert x v }
      (ownedEnv.insert x v) ownedJoins k rslots)
    (bodyScope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    {fs : Fir.Shape.FunShapes} (href : FsRefines fs ((cellsL F P).cert.fn source.fn))
    (hkOk : Fir.Shape.CodeOk F (cellsL F P).cert fs (Own.Plain.eraseCode k))
    (henvFs : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs sourceEnv)
    {cert : Fir.Shape.ShapeCert} {σ : Shape.Shape} {retW slotW varX : Option Src.Width}
    {retWord wordX : Bool}
    (hretValFn : ∀ w, Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w →
      Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var x) w)
    (hretRep : ∀ {H' : Own.Heap true} {a' : AddressMap} {m' : X86.Memory} {v : Own.RVal},
      RawW.ValRepOk cert (arrRepModel H' a' m') σ v →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' a' m')
        (((cellsL F P).cert.fn source.fn).var x) v)
    (fit : ∀ {H' : Own.Heap true} {res : Own.RVal} {w : Fir.Val}, Own.Proof.Den H' res w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w → (wordX = true → NatCells.WordLits.IsWord res) →
      RetFit varX slotW res)
    {owned₁ : List Own.RVal} {priv' : Nat → Prop} (privSub : ∀ l, priv l → priv' l)
    (afterOwned : ∀ {heap' : Own.Heap true} {v' : Own.RVal} {value : Fir.Val},
      Own.Plain.ReachablePreserved H heap' (holdRoots external (owned₁ ++ slotVals)) →
      Own.Plain.PrivPreserved H heap' priv' →
      Own.Proof.Den heap' v' value →
      Balance heap' (holdRoots external (owned₁ ++ slotVals)) [v'] →
      ((uniqs.getD f ([], false)).2 = true → Own.Plain.UniqVal F.ctors heap'
        (holdRoots external (owned₁ ++ slotVals)) [v'] v' (!Own.Plain.mapHasEnsureUnique bodies)) →
      (((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2 = true →
        Own.Plain.DeepUniqVal F.ctors heap' (holdRoots external (owned₁ ++ slotVals)) [v'] v'
          (!Own.Plain.mapHasEnsureUnique bodies)) →
      (∀ l, priv' l → v' ≠ .loc l) →
      LiveBack H heap' →
      ∃ Γ' : Ctx,
        Own.Plain.OwnedState (Own.Plain.signatures F) heap' external (live ++ [x]) Γ'
          (sourceEnv.insert x value) (ownedEnv.insert x v') (v' :: owned₁) lex Δ sourceJoins
          ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
          (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns
          retDun jDuns ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs
          (!Own.Plain.mapHasEnsureUnique bodies) true
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok () ∧
        ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) ∧
        ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) ∧
        SlotsNonArr heap' Γ' rslots ∧
        (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true))
    {mem₁ : X86.Memory}
    (kinds₁ : ArrKindsPreserved H H addresses addresses memory mem₁)
    {lbl pos dst : Nat} {ρl₁ : Lir.Env} {rest' : List Cfg.Instr}
    (hrest' : sourceTail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P)
      source.fn instr (arrUniqSetsOf F bodies borrows uniqs true) true true) = .ok rest')
    (hnofuse : sourceTail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none)
    (hkeep1 : ∀ y, y < funcFirst bodies source.fn sourceFunction → ρl₁[y]? = target.env[y]?)
    {source₀ : Cfg.Frame}
    (hsource₀ : source₀ = { source with rest := .bind x (.fir (.call f args)) :: rest' })
    (hcont : ∀ {addresses' : AddressMap} {mem' : X86.Memory} {callers' : List Lir.Frame}
        {res : Own.RVal} {retWd : Lir.Word},
      CellSlot addresses' slotW res retWd →
      RetFit varX slotW res →
      CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
        (funcFirst bodies source.fn sourceFunction) source₀ ρl₁ →
      (wordX = true → NatCells.WordLits.IsWord res) →
      ((cellsTablesOf F P pairs slow).wrapSizeId = some f → ImmVal res) →
      ∃ after : Lir.Frame, after.dsts = [] ∧
        Sem.Star (Lir.semStep lp)
          (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retWd) callers') 0
          (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
        CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
          { source₀ with rest := rest', env := source₀.env.insert x res } after ∧
        CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
          (funcFirst bodies source.fn sourceFunction)
          { source₀ with rest := rest', env := source₀.env.insert x res } after.env)
    (hretWord : wordX = true → retWord = true)
    (hnotSize : (cellsTablesOf F P pairs slow).wrapSizeId ≠ some f)
    {value : Fir.Val}
    (returned : CellsReturned P pairs lp H addresses mem₁
      (holdRoots external (owned₁ ++ slotVals)) context base limit regionBytes value F.ctors
      (uniqs.getD f ([], false)).2 priv' retW retWord (cert, σ)
      (!Own.Plain.mapHasEnsureUnique bodies)
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2)
    (hW : slotW = retW)
    {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp)
      { mem := memory, ctx := context, stack := target :: callers } cost
      { mem := returned.memory, ctx := context, stack := returned.frame ::
        { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers }) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  subst hW hsource₀
  have retVal : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ value := retShape_valOk returned.retValOk
  have retRep : RawW.ValRepOk cert
      (arrRepModel returned.heap returned.addresses returned.memory) σ returned.value :=
    retShape_valRepOk returned.retRepOk
  have hvalOkXFs := hretValFn value retVal
  have hvalOkX : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) value :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ value
      (href.var_le x) hvalOkXFs
  have hrepOkX := hretRep retRep
  have returnStep : Lir.step lp
      { mem := returned.memory, ctx := context, stack := returned.frame ::
        { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers } =
      .next (Lir.atState returned.memory context target.fn lbl (pos + 1)
        (ρl₁.insert dst returned.word) callers) false := by
    obtain ⟨_, _, _, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := returned.terminator
    have hevalArgsR : Lir.evalArgs returned.frame.env [opR] = some [returned.word] := by
      simp [Lir.evalArgs, hevalR]
    have hbindR : Lir.bindParams ρl₁ [dst] [returned.word] =
        some (ρl₁.insert dst returned.word) := by
      simp [Lir.bindParams]
    exact Lir.step_ret_caller hfnR hblkR hposR htermR hevalArgsR hbindR
  have hwordRet : wordX = true → NatCells.WordLits.IsWord returned.value :=
    fun hx => returned.wordRet (hretWord hx)
  have hfit := fit returned.den retVal hwordRet
  have hrel : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function
      returned.addresses (funcFirst bodies source.fn sourceFunction)
      { source with rest := .bind x (.fir (.call f args)) :: rest' } ρl₁ :=
    ((before.frame.env.withRest _).of_keep hkeep1).mono
      (fun y l hy => returned.history.retained l (before.frame.bounded y _ hy))
  obtain ⟨finalTarget, hfinalRun, tracePost, nextCursor, nextEnv⟩ :=
    hcont (callers' := callers) returned.represented hfit hrel hwordRet
      (fun h => absurd h hnotSize)
  rw [← arr_state_eq hfinalRun] at tracePost
  have allTrace := trace.trans ((Lir.star_of_step returnStep).trans tracePost)
  obtain ⟨Γ', state, typed', uok', projNotIn', slotsNonArr', havailSub⟩ :=
    afterOwned returned.reachable returned.privPreserved returned.den returned.balance
      returned.uniqRet returned.dunRet returned.retNoPriv returned.liveBack
  have rootEq : holdRoots (holdRoots external (owned₁ ++ slotVals)) [returned.value] =
      holdRoots external ((returned.value :: owned₁) ++ slotVals) := by
    funext location
    simp only [holdRoots, List.cons_append, refsIn_append, refsIn]
    omega
  have heapState : CellsHeapState P pairs returned.heap returned.addresses
      returned.memory external ((returned.value :: owned₁) ++ slotVals) context base
      returned.bump limit regionBytes returned.slots returned.lists :=
    ⟨⟨by rw [← rootEq]; exact returned.state.arr.ready, returned.state.arr.ordered,
      returned.state.arr.compatible, returned.state.arr.extent⟩,
      returned.state.packed⟩
  exact cells_call_continue next sourceLookup before heap resume bodyScope href hkOk
    henvFs state typed' uok' projNotIn' slotsNonArr' havailSub heapState
    returned.bounded returned.compatible hvalOkXFs hvalOkX returned.den hrepOkX
    returned.reachable.of_holdRoots (returned.privPreserved.mono privSub)
    returned.history returned.liveBack
    (arrKindsPreserved_trans kinds₁ returned.arrKinds (LiveBack.refl H) returned.liveBack)
    allTrace hfinalRun
    ⟨rest', hrest', nextCursor⟩ (nextEnv.withRest sourceTail)
    (fun block hb => fusedDoneCells_of_unfused (hnofuse · block hb))
    (fun block hb => testedWord_of_unfused (hnofuse · block hb))

/-! ## The callee's run -/

/-- **The callee's run at the smaller clock**: from the entered callee's activation over the heap
after the operands' coercion and the run to its entry, the induction hypothesis at the clocks
below `clock` gives the `CellsResultAt` of the call's source evaluation: a timeout, a stop of
the callee, or its return continued by `cells_call_returned`. -/
theorem cells_call_clock
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame} {x f : Nat}
    {args : List Fir.Arg} {k : Own.Plain.Code}
    (facts : CellsFunFacts F bodies P pairs slow)
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.call f args) k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    {sourceTail : List Cfg.Instr}
    (resume : ∀ v, At F P { source with rest := sourceTail, env := source.env.insert x v }
      (ownedEnv.insert x v) ownedJoins k rslots)
    (bodyScope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    {fs : Fir.Shape.FunShapes} (href : FsRefines fs ((cellsL F P).cert.fn source.fn))
    (hkOk : Fir.Shape.CodeOk F (cellsL F P).cert fs (Own.Plain.eraseCode k))
    (henvFs : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs sourceEnv)
    (hretValFn : ∀ w, Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).ret w → Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (fs.var x) w)
    (hretRep : ∀ {H' : Own.Heap true} {a' : AddressMap} {m' : X86.Memory} {v : Own.RVal},
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' a' m') ((cellsL F P).cert.fn f).ret v →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' a' m')
        (((cellsL F P).cert.fn source.fn).var x) v)
    (range : f < P.base.size)
    {owned₁ : List Own.RVal} {priv' : Nat → Prop} (privSub : ∀ l, priv l → priv' l)
    (afterOwned : ∀ {heap' : Own.Heap true} {v' : Own.RVal} {value : Fir.Val},
      Own.Plain.ReachablePreserved H heap' (holdRoots external (owned₁ ++ slotVals)) →
      Own.Plain.PrivPreserved H heap' priv' →
      Own.Proof.Den heap' v' value →
      Balance heap' (holdRoots external (owned₁ ++ slotVals)) [v'] →
      ((uniqs.getD f ([], false)).2 = true → Own.Plain.UniqVal F.ctors heap'
        (holdRoots external (owned₁ ++ slotVals)) [v'] v' (!Own.Plain.mapHasEnsureUnique bodies)) →
      (((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2 = true →
        Own.Plain.DeepUniqVal F.ctors heap' (holdRoots external (owned₁ ++ slotVals)) [v'] v'
          (!Own.Plain.mapHasEnsureUnique bodies)) →
      (∀ l, priv' l → v' ≠ .loc l) →
      LiveBack H heap' →
      ∃ Γ' : Ctx,
        Own.Plain.OwnedState (Own.Plain.signatures F) heap' external (live ++ [x]) Γ'
          (sourceEnv.insert x value) (ownedEnv.insert x v') (v' :: owned₁) lex Δ sourceJoins
          ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
          (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns
          retDun jDuns ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs
          (!Own.Plain.mapHasEnsureUnique bodies) true
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok () ∧
        ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) ∧
        ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) ∧
        SlotsNonArr heap' Γ' rslots ∧
        (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true))
    {mem₁ : X86.Memory}
    (kinds₁ : ArrKindsPreserved H H addresses addresses memory mem₁)
    {lbl pos dst : Nat} {ρl₁ : Lir.Env} {rest' : List Cfg.Instr}
    (hrest' : sourceTail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P)
      source.fn instr (arrUniqSetsOf F bodies borrows uniqs true) true true) = .ok rest')
    (hnofuse : sourceTail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none)
    (hkeep1 : ∀ y, y < funcFirst bodies source.fn sourceFunction → ρl₁[y]? = target.env[y]?)
    {source₀ : Cfg.Frame}
    (hsource₀ : source₀ = { source with rest := .bind x (.fir (.call f args)) :: rest' })
    {varX slotW : Option Src.Width}
    (hvarX : (cellsTablesOf F P pairs slow).varWidth source₀.fn x = varX)
    (hslotW : (cellsTablesOf F P pairs slow).retWidth f = slotW)
    (hcont : ∀ {addresses' : AddressMap} {mem' : X86.Memory} {callers' : List Lir.Frame}
        {res : Own.RVal} {retWd : Lir.Word},
      CellSlot addresses' slotW res retWd →
      RetFit varX slotW res →
      CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
        (funcFirst bodies source.fn sourceFunction) source₀ ρl₁ →
      ((cellsW F P).mem source₀.fn x = true → NatCells.WordLits.IsWord res) →
      ((cellsTablesOf F P pairs slow).wrapSizeId = some f → ImmVal res) →
      ∃ after : Lir.Frame, after.dsts = [] ∧
        Sem.Star (Lir.semStep lp)
          (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retWd) callers') 0
          (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
        CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
          { source₀ with rest := rest', env := source₀.env.insert x res } after ∧
        CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
          (funcFirst bodies source.fn sourceFunction)
          { source₀ with rest := rest', env := source₀.env.insert x res } after.env)
    (hretWord : (cellsW F P).mem source₀.fn x = true → (cellsW F P).ret f = true)
    (hbox2 : (cellsTablesOf F P pairs slow).varWidth source₀.fn x = none →
      (cellsW F P).ret f = false)
    (hrefCall : FsRefines fs ((cellsL F P).cert.fn source₀.fn))
    (smaller : ∀ c, c < clock → CellsPhysicalAtClock F P pairs slow lp c borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {calleeSource : Fir.Fun} (calleeLookup : F.fun? f = some calleeSource)
    {logical : List Fir.Val} {fields : List Own.RVal} {body : Own.Plain.Code}
    (erased : Own.Plain.eraseCode body = calleeSource.body)
    {consumedFd : Cfg.Fun} {calleeFrame : Cfg.Frame}
    {calleeTarget : Lir.Frame} {bump₁ : Lir.Word} {slots₁ : List Slot}
    {lists₁ : Nat → List Lir.Word}
    (activation : CellsActivation F P pairs slow lp H addresses mem₁
      (holdRoots external (owned₁ ++ slotVals)) (calleeSource.params.map Prod.fst)
      (Ctx.entryWith (calleeSource.params.map Prod.fst) (borrows.getD f [])
        (uniqs.getD f ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1) .leaf
      (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
      (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields) [] [] []
      body (funcFirst bodies f calleeSource) consumedFd calleeFrame calleeTarget
      borrows uniqs (uniqs.getD f ([], false)).2 priv' .leaf []
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
      (arrUniqSetsOf F bodies borrows uniqs true)
      (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) (borrows.getD f [])
        (uniqs.getD f ([], false)).1)
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf))
    (hfn : calleeFrame.fn = f)
    (calleeHeap : CellsHeapState P pairs H addresses mem₁
      (holdRoots external (owned₁ ++ slotVals))
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) context base bump₁ limit
      regionBytes slots₁ lists₁)
    {c₀ : Nat}
    (trace : Sem.Star (Lir.semStep lp)
      { mem := memory, ctx := context, stack := target :: callers } (c₀ + 1)
      { mem := mem₁, ctx := context, stack := calleeTarget ::
        { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
          callers }) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      ((Sem.later clock fun c =>
        Fir.eval F c (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) []
          calleeSource.body).bind
        fun v => Fir.eval F clock (sourceEnv.insert x v) sourceJoins (Own.Plain.eraseCode k))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  subst hfn
  cases clock with
  | zero =>
    refine cellsResultAt_of_eq (r' := .timeout) rfl ?_
    exact .inl (Sem.Reaches.timeout_of_star trace (by simp only [Nat.zero_div]; omega))
  | succ c =>
    have execution := smaller c (Nat.lt_succ_self _) [] body H addresses
      (holdRoots external (owned₁ ++ slotVals)) _ priv' .leaf [] _ _ _ _ _ _ .leaf _ _ _ [] []
      calleeSource consumedFd calleeFrame calleeTarget mem₁ context base bump₁ limit regionBytes
      slots₁ lists₁
      ({ fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers)
      calleeLookup activation calleeHeap
    rw [erased] at execution
    cases result : Fir.eval F c (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) []
        calleeSource.body with
    | ok value =>
      rw [result] at execution
      refine cellsResultAt_of_eq
        (r' := Fir.eval F (c + 1) (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
        ((later_succ_bind result).trans (Sem.Result.bind_ok _ _)) ?_
      rcases execution with ⟨returned, calleeCost, calleeTrace⟩ | failed
      · exact cells_call_returned next sourceLookup before heap resume bodyScope href hkOk henvFs
          hretValFn hretRep
          (fun den vg hw =>
            cells_call_retFit facts hrefCall hretValFn hbox2 hvarX hslotW range den vg hw)
          privSub afterOwned kinds₁ hrest' hnofuse hkeep1 hsource₀ hcont hretWord (cellsTablesOf_wrapSizeId_ne_lt range) returned
          (hslotW.symm.trans (facts.retWidth _ range)) (trace.trans calleeTrace)
      · exact CellsResultAt.of_failsHeap (FailsHeap.prefix trace failed)
    | timeout =>
      rw [result] at execution
      refine cellsResultAt_of_eq (later_succ_bind result) ?_
      exact CellsTimeoutOrHeap.star trace fun _ => execution.down (by
        have := PtrEq.div_scale_succ_le c
          (PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
          (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
        omega)
    | resource resource =>
      rw [result] at execution
      refine cellsResultAt_of_eq (later_succ_bind result) ?_
      exact FailsHeap.prefix trace execution
    | trap =>
      rw [result] at execution
      refine cellsResultAt_of_eq (later_succ_bind result) ?_
      rcases execution with ⟨cost, terminal, calleeTrace, trapped⟩ | failed
      · exact .inl ⟨_, terminal, trace.trans calleeTrace, trapped⟩
      · exact .inr (FailsHeap.prefix trace failed)
    | stuck =>
      refine cellsResultAt_of_eq (later_succ_bind result) ?_
      trivial

/-- **The fast-path return of a `PtrEq`-guarded call**: mirrors `cells_call_clock` with opaque
`varX` and `slotW` so `cells_call_retFit` never forces `whnf` on `cellsTablesOf`. -/
theorem cells_call_fast
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame} {x f : Nat}
    {args : List Fir.Arg} {k : Own.Plain.Code}
    (facts : CellsFunFacts F bodies P pairs slow)
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.call f args) k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    {sourceTail : List Cfg.Instr}
    (resume : ∀ v, At F P { source with rest := sourceTail, env := source.env.insert x v }
      (ownedEnv.insert x v) ownedJoins k rslots)
    (bodyScope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    {fs : Fir.Shape.FunShapes} (href : FsRefines fs ((cellsL F P).cert.fn source.fn))
    (hkOk : Fir.Shape.CodeOk F (cellsL F P).cert fs (Own.Plain.eraseCode k))
    (henvFs : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs sourceEnv)
    (hretValFn : ∀ w, Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).ret w → Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (fs.var x) w)
    (hretRep : ∀ {H' : Own.Heap true} {a' : AddressMap} {m' : X86.Memory} {v : Own.RVal},
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' a' m') ((cellsL F P).cert.fn f).ret v →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' a' m')
        (((cellsL F P).cert.fn source.fn).var x) v)
    (range : f < P.base.size)
    {owned₁ : List Own.RVal} {priv' : Nat → Prop} (privSub : ∀ l, priv l → priv' l)
    (afterOwned : ∀ {heap' : Own.Heap true} {v' : Own.RVal} {value : Fir.Val},
      Own.Plain.ReachablePreserved H heap' (holdRoots external (owned₁ ++ slotVals)) →
      Own.Plain.PrivPreserved H heap' priv' →
      Own.Proof.Den heap' v' value →
      Balance heap' (holdRoots external (owned₁ ++ slotVals)) [v'] →
      ((uniqs.getD f ([], false)).2 = true → Own.Plain.UniqVal F.ctors heap'
        (holdRoots external (owned₁ ++ slotVals)) [v'] v' (!Own.Plain.mapHasEnsureUnique bodies)) →
      (((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2 = true →
        Own.Plain.DeepUniqVal F.ctors heap' (holdRoots external (owned₁ ++ slotVals)) [v'] v'
          (!Own.Plain.mapHasEnsureUnique bodies)) →
      (∀ l, priv' l → v' ≠ .loc l) →
      LiveBack H heap' →
      ∃ Γ' : Ctx,
        Own.Plain.OwnedState (Own.Plain.signatures F) heap' external (live ++ [x]) Γ'
          (sourceEnv.insert x value) (ownedEnv.insert x v') (v' :: owned₁) lex Δ sourceJoins
          ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
          (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns
          retDun jDuns ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs
          (!Own.Plain.mapHasEnsureUnique bodies) true
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok () ∧
        ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) ∧
        ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) ∧
        SlotsNonArr heap' Γ' rslots ∧
        (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true))
    {mem₁ : X86.Memory}
    (kinds₁ : ArrKindsPreserved H H addresses addresses memory mem₁)
    {lbl pos dst : Nat} {ρl₁ : Lir.Env} {rest' : List Cfg.Instr}
    (hrest' : sourceTail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P)
      source.fn instr (arrUniqSetsOf F bodies borrows uniqs true) true true) = .ok rest')
    (hnofuse : sourceTail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none)
    (hkeep1 : ∀ y, y < funcFirst bodies source.fn sourceFunction → ρl₁[y]? = target.env[y]?)
    {source₀ : Cfg.Frame}
    (hsource₀ : source₀ = { source with rest := .bind x (.fir (.call f args)) :: rest' })
    {varX slotW : Option Src.Width}
    (hvarX : (cellsTablesOf F P pairs slow).varWidth source₀.fn x = varX)
    (hslotW : (cellsTablesOf F P pairs slow).retWidth f = slotW)
    (hcont : ∀ {addresses' : AddressMap} {mem' : X86.Memory} {callers' : List Lir.Frame}
        {res : Own.RVal} {retWd : Lir.Word},
      CellSlot addresses' slotW res retWd →
      RetFit varX slotW res →
      CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
        (funcFirst bodies source.fn sourceFunction) source₀ ρl₁ →
      ((cellsW F P).mem source₀.fn x = true → NatCells.WordLits.IsWord res) →
      ((cellsTablesOf F P pairs slow).wrapSizeId = some f → ImmVal res) →
      ∃ after : Lir.Frame, after.dsts = [] ∧
        Sem.Star (Lir.semStep lp)
          (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retWd) callers') 0
          (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
        CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
          { source₀ with rest := rest', env := source₀.env.insert x res } after ∧
        CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses'
          (funcFirst bodies source.fn sourceFunction)
          { source₀ with rest := rest', env := source₀.env.insert x res } after.env)
    (hretWord : (cellsW F P).mem source₀.fn x = true → (cellsW F P).ret f = true)
    (hbox2 : (cellsTablesOf F P pairs slow).varWidth source₀.fn x = none →
      (cellsW F P).ret f = false)
    (hrefCall : FsRefines fs ((cellsL F P).cert.fn source₀.fn))
    {value : Fir.Val}
    (returned : CellsReturned P pairs lp H addresses mem₁
      (holdRoots external (owned₁ ++ slotVals)) context base limit regionBytes value F.ctors
      (uniqs.getD f ([], false)).2 priv' ((cellsL F P).retWidth f) ((cellsW F P).ret f)
      ((cellsL F P).cert, ((cellsL F P).cert.fn f).ret)
      (!Own.Plain.mapHasEnsureUnique bodies)
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2)
    {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp)
      { mem := memory, ctx := context, stack := target :: callers } cost
      { mem := returned.memory, ctx := context, stack := returned.frame ::
        { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
          callers }) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun :=
  cells_call_returned next sourceLookup before heap resume bodyScope href hkOk henvFs
    hretValFn hretRep
    (fun den vg hw =>
      cells_call_retFit facts hrefCall hretValFn hbox2 hvarX hslotW range den vg hw)
    privSub afterOwned kinds₁ hrest' hnofuse hkeep1 hsource₀ hcont hretWord (cellsTablesOf_wrapSizeId_ne_lt range) returned
    (hslotW.symm.trans (facts.retWidth _ range)) trace

/-! ## The call step -/

/-- **`.bind x (.call f args) k` on the cells route** (`CallResultSpec`), from the entry of user
functions (`EntryActivationSpec`) and the per-function facts of the compile (`CellsFunFacts`). -/
theorem cells_call_result
    (entry : EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp)
    (facts : CellsFunFacts F bodies P pairs slow)
    (hptr : CellsPtrEqOk F P pairs borrows slow lp) :
    CallResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro adm prog smaller sourceJoins x f args k next H addresses external retUniq priv rslots
    slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins
    sourceFunction function source target memory context base bump limit regionBytes slots lists
    callers sourceLookup before heap
  have scopeParts : x ∉ live ∧
      ((Own.Plain.signatures F).lookup f = some args.length ∧
        args.all (Own.Plain.argIn live) = true) ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true, and_assoc]
      using before.scope
  obtain ⟨fresh, ⟨signature, _⟩, bodyScope⟩ := scopeParts
  obtain ⟨calleeSource, sourceRange, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup signature
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate adm.scopedProgram)
  have range : f < P.base.size := by rw [programSize]; exact sourceRange
  obtain ⟨_, _, _, _, _, _, _, _, _, srcRange0, _, _, sub, _⟩ := before.layout
  have srcRange : source.fn < P.base.size := by rw [programSize]; exact srcRange0
  obtain ⟨fields, logical, owned₁, priv', ownArgs, sourceArgs, den, havArgs, refsAll, balance,
    hbrw, huniq, hdunCall, privClosed, privSub, hprivArgs, afterOwned⟩ :=
    cells_call_owned before.owned before.typed fresh before.uok before.projNotIn
      before.slotsNonArr
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub sub ownArgs
  obtain ⟨sourceTail, callHead, resume⟩ := before.layout.bind_continuation
  have head : source.rest = .bind x (.fir (.call f args)) :: sourceTail := callHead
  have ordinary : reserved P.base.size (.bind x (Own.immRhs (.call f args))) = false := by
    simp [Own.immRhs, reserved, show f ≠ P.base.size by omega,
      show f ≠ P.base.size + 1 by omega]
  have nonReuse : isReuseOp P.base.size (.bind x (Own.immRhs (.call f args))) = false := by
    simp [Own.immRhs, isReuseOp, show f ≠ P.base.size + 2 by omega,
      show f ≠ P.base.size + 3 by omega]
  have destination := checked_bind_realN adm.scopedProgram before.layout sourceLookup
    ordinary nonReuse
  have arity := source_call_arity signature calleeLookup sourceArgs
  refine cellsResultAt_of_eq (cells_call_eval calleeLookup sourceArgs arity) ?_
  obtain ⟨fs, href, hkOk, henvFs, hretValFn, hretRep, hvalsOk, hrepsOk⟩ :=
    cells_call_shape before.shape (cells_boxTable (arrLayoutOk_parts adm.arrLayoutOk))
      sourceArgs ownArgs havArgs
  obtain ⟨rest', cblock, pre, hrest', ccursor, cblockLookup, cbody⟩ :=
    cells_consumed_call before.frame.cursor before.frame.lookup head range
  have hbMem : cblock ∈ function.blocks := List.mem_of_getElem? cblockLookup
  have hiMem : Cfg.Instr.bind x (.fir (.call f args)) ∈ cblock.body := by
    rw [← cbody]; simp
  have funOk := facts.funOk source.fn function srcRange before.frame.lookup
  obtain ⟨huserF, hlibF⟩ := callee_user (consumedFromFir_of_admission adm)
    adm.libraryOk.1.sharing adm.libraryOk.2.2 before.user before.frame.lookup sourceLookup hbMem
    hiMem sourceRange
  obtain ⟨hlibT, -⟩ := callee_tables (P := P) (pairs := pairs) hlibF
  obtain ⟨calleeFd, -, -, calleeFdLookup, -, -⟩ := prog.user f range hlibT
  have hboxCall := facts.boxOk source.fn function sourceFunction srcRange before.frame.lookup
    sourceLookup cblock hbMem _ hiMem
  have fits := cells_call_fits adm facts before.frame.lookup srcRange calleeLookup calleeFdLookup
    calleeArity hbMem hiMem before.frame.env.wl rfl before.shape.envOk frameArgs sourceArgs den
    hvalsOk hboxCall.1
  have coerce : CoerceCallSpec lp (ArrBodyCtorOk (arrTablesOf P pairs))
      (cellsTablesOf F P pairs slow) :=
    coerceCallSpec_of
  have hsame := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  have hnoElide : Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) source.fn f args =
      false :=
    isElidedRcCall_cellsTablesOf_of_lt range
  rcases CellsCursor.step_call
      (source := { source with rest := .bind x (.fir (.call f args)) :: rest' }) coerce
      before.frame.lookup ccursor
      (before.frame.env.withRest _)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      (facts.defs source.fn function srcRange before.frame.lookup)
      (facts.immT source.fn function before.frame.lookup) rfl hnoElide destination frameArgs fits
      (heap.slowHeap before.owned.counts) callers with called | failure
  · obtain ⟨mem₁, bump₁, slots₁, lists₁, c₀, lbl, pos, dst, las, argumentWords, ρl₁,
      nativeFunction, output, hpos, traceCo, hstep, functionLookup, outputLookup, statement,
      evaluated, represented, hkeep1, hcont⟩ := called
    have liveArgs := fused_call_live (tables := (cellsTablesOf F P pairs slow).base)
      cblockLookup hiMem
    have compatible := before.frame.compatible.args liveArgs frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    have hrepsOk₁ : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem₁))
        ((cellsL F P).cert.fn f).params fields :=
      valRepOks_preserve heap.arr.ready heap.arr.ordered hstep.kinds (LiveBack.refl H) hrepsOk
        (fun v hv => ⟨forall2_den_mem den v hv,
          ownEvalArgs_bounded (fun z u hz => before.frame.bounded z u (sub z u hz)) ownArgs v hv⟩)
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location
      simp only [holdRoots, refsIn_append, List.append_nil]
      omega
    have calleeHeap : CellsHeapState P pairs H addresses mem₁
        (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) context base bump₁ limit
        regionBytes slots₁ lists₁ :=
      (CellsHeapState.of_slowHeap (by rw [← nested]; exact hstep.inv)).1
    have hnofuse : sourceTail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro hempty block hb
      rw [cblockLookup] at hb
      cases hb
      subst hempty
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
      subst hrest'
      exact not_fusable_call cbody
    by_cases hfast : ∃ e w, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e ∧
        argumentWords[e.prefixLen]? = some w ∧ argumentWords[e.prefixLen + 1]? = some w
    · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
      obtain ⟨callee, trueInfo, entered, houtcome, returned, _, traceFast⟩ :=
        cells_ptrEq_fastPath_result (clock := clock) adm prog hptr calleeLookup huserF he den
          privClosed hprivArgs represented compatible hvalsOk fieldsArity calleeHeap hwa hwb
          ({ fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers)
      have calledStep : Lir.step lp (Lir.atState mem₁ context target.fn lbl pos ρl₁ callers) =
          .next { mem := mem₁, ctx := context, stack := callee ::
            { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
              callers } true := by
        simpa [Lir.atState] using Lir.step_call (p := lp)
          (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ })
          (mem := mem₁) (ctx := context) (rest := callers)
          functionLookup outputLookup hpos statement evaluated entered
      have trace0 : Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } (c₀ + 1)
          { mem := mem₁, ctx := context, stack := callee ::
            { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
              callers } := by
        rw [hsame]
        exact traceCo.trans (Lir.star_of_step calledStep)
      have hevalCallEq : Fir.evalCall F clock f logical =
          Sem.later clock fun c =>
            Fir.eval F c (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) []
              calleeSource.body := by
        rw [Fir.evalCall_of F clock calleeLookup logical]
        unfold Fir.callFun
        rw [ite_eq_left arity]
      rcases houtcome with hok | ⟨hto, hlt⟩ | hst
      · refine cellsResultAt_of_eq
          (r' := Fir.eval F clock (sourceEnv.insert x (.ctor trueInfo [])) sourceJoins
            (Own.Plain.eraseCode k))
          (by rw [← hevalCallEq, hok, Sem.Result.bind_ok]) ?_
        exact cells_call_fast facts next sourceLookup before heap resume bodyScope href hkOk henvFs
          hretValFn hretRep range privSub afterOwned hstep.kinds hrest' hnofuse hkeep1
          rfl rfl rfl hcont (fun hx => call_wordRet funOk hbMem hiMem range hx) hboxCall.2 href
          returned (trace0.trans traceFast)
      · refine cellsResultAt_of_eq (r' := .timeout)
          (by rw [← hevalCallEq, hto]; rfl) ?_
        exact .inl (Sem.Reaches.timeout_of_star trace0 (by
          rw [PtrEq.div_scale_eq_zero hlt]; omega))
      · refine cellsResultAt_of_eq (r' := .stuck)
          (by rw [← hevalCallEq, hst]; rfl) trivial
    · have hguardSlow : ∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e →
          argumentWords[e.prefixLen]? ≠ argumentWords[e.prefixLen + 1]? := by
        intro e he hEq
        obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
        obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
          PtrEq.buildEntry?_spec hbuild
        have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
        have hfdSame : fd' = calleeSource :=
          Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans calleeLookup)
        subst fd'
        have hltA : e.prefixLen < argumentWords.length := by
          have := represented.length_eq
          omega
        exact hfast ⟨e, argumentWords[e.prefixLen]'hltA, he,
          List.getElem?_eq_getElem hltA, hEq.symm.trans (List.getElem?_eq_getElem hltA)⟩
      obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
        entered, traceEntry, _, activation⟩ :=
        entry adm prog calleeLookup huserF den balance hbrw huniq hdunCall privClosed hprivArgs
          represented
          (fun p v hpv hm => by
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpv
            obtain ⟨hpi, hvi⟩ := List.getElem?_zip_eq_some.mp hi
            rw [← consumed_params adm calleeLookup calleeFdLookup] at hpi
            exact cells_paramWord (funOk.call cblock hbMem x f args hiMem) calleeFdLookup
              frameArgs before.frame.env.wl i p v hpi hvi hm)
          compatible hvalsOk hrepsOk₁ fieldsArity hguardSlow
          (({ source with rest := sourceTail }, x) :: []) context
          ({ fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers)
      have calledStep : Lir.step lp (Lir.atState mem₁ context target.fn lbl pos ρl₁ callers) =
          .next { mem := mem₁, ctx := context, stack := callee ::
            { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
              callers } true := by
        simpa [Lir.atState] using Lir.step_call (p := lp)
          (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ })
          (mem := mem₁) (ctx := context) (rest := callers)
          functionLookup outputLookup hpos statement evaluated entered
      have trace0 : Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } (c₀ + 1)
          { mem := mem₁, ctx := context, stack := callee ::
            { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
              callers } := by
        rw [hsame]
        exact traceCo.trans (Lir.star_of_step calledStep)
      have trace := trace0.trans traceEntry
      simp only [Nat.add_zero] at trace
      exact cells_call_clock facts next sourceLookup before heap resume bodyScope href hkOk henvFs
        hretValFn hretRep range privSub afterOwned hstep.kinds hrest' hnofuse hkeep1
        rfl rfl rfl hcont (fun hx => call_wordRet funOk hbMem hiMem range hx) hboxCall.2 href smaller
        calleeLookup erased activation rfl calleeHeap trace
  · exact CellsResultAt.of_failsHeap (by rw [hsame]; exact failure)

end CallSteps

end IxCC.Cfg.Rc.Proof.Array.Cells
