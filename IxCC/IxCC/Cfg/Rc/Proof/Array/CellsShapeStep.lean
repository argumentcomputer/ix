import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.ControlSteps

/-! # The shape state of the cell lowering across a call (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`CellsShapeState` is `ArrShapeState` at an explicit layout `L`. These are the facts a call reads
of it and the update a call makes to it, at any layout:

* the representation of call operands at the callee's parameter shapes
  (`cellsShape_args_valRepOk`) and their certified shapes (`cellsShape_args_valOk`);
* representations carried across a run that keeps every live cell and array kind
  (`valRepOks_preserve`);
* the state after binding the call's result (`CellsShapeState.bind_update`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own.Plain (Ctx)

theorem argOk_le {fs : Fir.Shape.FunShapes} {a : Fir.Arg} {σ : Shape.Shape}
    (h : Fir.Shape.ArgOk fs a σ) : (Fir.Shape.argShape fs a).le σ = true := by
  cases h with
  | var h | nat h | erased h => exact h
  | str => rfl

theorem paramsOk_eq {fs : Fir.Shape.FunShapes} {ps : List Fir.Var}
    {σs : List Shape.Shape} (h : Fir.Shape.ParamsOk fs ps σs) : σs = ps.map fs.var := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [ih]

section
variable {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true} {addresses : AddressMap}
  {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
  {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code}

/-- An operand's representation at its own shape. -/
theorem cellsShape_arg_valRepOk
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      code)
    {a : Fir.Arg} {v : Own.RVal} (hev : Own.evalArg ownedEnv a = some v)
    (havail : ∀ y, a = .var y → Γ.avail y = true) :
    RawW.ValRepOk L.cert (arrRepModel H addresses mem) (Fir.Shape.argShape (L.cert.fn f) a) v := by
  cases a with
  | var y => exact hshape.envRepOk y v (havail y rfl) hev
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .natLt (.atom rfl rfl)
    | str s =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .any (.atom rfl rfl)
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
    exact .irr (.atom rfl rfl)

/-- **The operands' representations at the shapes they are passed at.** -/
theorem cellsShape_args_valRepOk
    (hbox : Fir.ShapeInfer.allBoxedTableOk L.cert (Fir.ShapeInfer.allBoxedTable L.cert) = true)
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      code)
    {fs : Fir.Shape.FunShapes} (href : FsRefines fs (L.cert.fn f)) :
    ∀ {args : List Fir.Arg} {σs : List Shape.Shape} {vs : List Own.RVal},
      Fir.Shape.ArgsOk fs args σs →
      Fir.ShapeInfer.argsFlowData (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) args σs =
        true →
      Own.evalArgs ownedEnv args = some vs →
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) →
      Sem.Forall2 (RawW.ValRepOk L.cert (arrRepModel H addresses mem)) σs vs
  | [], [], _, .nil, _, hvs, _ => by
    simp only [Own.evalArgs, Option.some.injEq] at hvs; subst hvs; exact .nil
  | a :: as, σ :: σs, vs, .cons ha has, hfl, hvs, hav => by
    simp only [Fir.ShapeInfer.argsFlowData, Bool.and_eq_true] at hfl
    cases hv0 : Own.evalArg ownedEnv a with
    | none => simp [Own.evalArgs, hv0] at hvs
    | some v0 =>
      cases hvs' : Own.evalArgs ownedEnv as with
      | none => simp [Own.evalArgs, hv0, hvs'] at hvs
      | some vs' =>
        simp only [Own.evalArgs, hv0, hvs', Option.some.injEq] at hvs
        subst hvs
        have hr0 := cellsShape_arg_valRepOk hshape hv0
          (fun y hy => hav y (hy ▸ List.mem_cons_self))
        have hrep0 := href.flowOkRep_sound_rep hbox (ShapeLeRep.of_le (argOk_le ha)) hfl.1 hr0
        exact .cons hrep0 (cellsShape_args_valRepOk hbox hshape href has hfl.2 hvs'
          (fun y hy => hav y (List.mem_cons_of_mem _ hy)))

end

/-- **The operands' certified shapes** at the shapes they are passed at. -/
theorem cellsShape_args_valOk {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes}
    {sourceEnv : Fir.Env} (henv : Fir.Shape.EnvOk cert Fir.Shape.arrEnc fs sourceEnv) :
    ∀ {args : List Fir.Arg} {σs : List Shape.Shape} {ws : List Fir.Val},
      Fir.Shape.ArgsOk fs args σs →
      Fir.evalArgs sourceEnv args = some ws →
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs ws
  | [], [], _, .nil, hws => by
    simp only [Fir.evalArgs, Option.some.injEq] at hws; subst hws; exact .nil
  | a :: as, σ :: σs, ws, .cons ha has, hws => by
    cases hw0 : Fir.Arg.eval sourceEnv a with
    | none => simp [Fir.evalArgs, hw0] at hws
    | some w0 =>
      cases hws' : Fir.evalArgs sourceEnv as with
      | none => simp [Fir.evalArgs, hw0, hws'] at hws
      | some ws' =>
        simp only [Fir.evalArgs, hw0, hws', Option.some.injEq] at hws
        subst hws
        exact .cons (Fir.Proof.Shape.argSound henv ha hw0) (cellsShape_args_valOk henv has hws')

/-- **Representations across a run** that keeps every live cell of `H` (`LiveBack`) and its array
kind, for values bounded by `H`. -/
theorem valRepOks_preserve {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap true}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H') :
    ∀ {σs : List Shape.Shape} {vs : List Own.RVal},
      Sem.Forall2 (RawW.ValRepOk cert (arrRepModel H addresses mem)) σs vs →
      (∀ v ∈ vs, (∃ w, Own.Proof.Den H' v w) ∧ Own.Plain.Bounded H.size v) →
      Sem.Forall2 (RawW.ValRepOk cert (arrRepModel H' addresses' mem')) σs vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hv =>
    .cons (ValRepOk_preserve hready hHok hak hlb.2 h (hv _ List.mem_cons_self).1
        (hv _ List.mem_cons_self).2)
      (valRepOks_preserve hready hHok hak hlb t fun v hm => hv v (List.mem_cons_of_mem _ hm))

/-- **Binding a register**: the shape state of `.bind x rhs k` gives that of `k` with `x` bound,
after a run that keeps the live cells and their array kinds. -/
theorem CellsShapeState.bind_update {F : Fir.Program} {L : Raw.ArrLayout} {H H' : Own.Heap true}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f : Nat} {Γ Γ' : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code} {logical : Fir.Val} {value : Own.RVal}
    (before : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x rhs k))
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H')
    (hbnd : Own.Plain.EnvBounded H.size ownedEnv)
    (hnextCode : ∃ fs : Fir.Shape.FunShapes,
      FsRefines fs (L.cert.fn f) ∧
      CellsCodeOk F L fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs (sourceEnv.insert x logical))
    (hvalOk : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) logical)
    (hrepOk : RawW.ValRepOk L.cert (arrRepModel H' addresses' mem') ((L.cert.fn f).var x) value)
    (havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true)
    (hden' : ∀ z v, z ≠ x → Γ'.avail z = true → ownedEnv.get? z = some v →
      ∃ w, Own.Proof.Den H' v w) :
    CellsShapeState F L H' addresses' mem' f Γ' (sourceEnv.insert x logical)
      (ownedEnv.insert x value) sourceJoins ownedJoins k := by
  have hflows := before.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.arrCode
  have harrCk : Raw.arrCodeConsistent F L.cert (L.cert.fn f) (Own.Plain.eraseCode k) = true := by
    cases rhs with
    | prim op args =>
      cases op with
      | arr a =>
        simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
        exact harrC.2
      | _ => simpa [Own.Plain.eraseCode, Raw.arrCodeConsistent] using harrC
    | arg _ | ctor _ _ | proj _ _ _ | call _ _ =>
      simpa [Own.Plain.eraseCode, Raw.arrCodeConsistent] using harrC
  have hnswK : ∀ z, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode k) .leaf).contains z =
      true → L.varWidth f z = none := fun z hz =>
    before.noSwitchRaw z (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode k) _ z hz)
  exact {
    codeOk := hnextCode
    codeFlows := hflows.2
    arrCode := harrCk
    noSwitchRaw := hnswK
    envOk := Fir.Proof.Shape.envOk_insert before.envOk hvalOk
    envRepOk := fun z v ha hz => by
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; cases hz; exact hrepOk
      · rename_i hne
        exact ValRepOk_preserve hready hHok hak hlb.2
          (before.envRepOk z v (havailSub z hne ha) hz) (hden' z v hne ha hz) (hbnd z v hz)
    immEnvRepOk := fun z v hz himm => by
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; cases hz; exact hrepOk
      · exact ValRepOk_imm_irrel himm (before.immEnvRepOk z v hz himm)
    joinsOk := before.joinsOk
    joinsImmRepOk := fun je hje z v hz himm =>
      ValRepOk_imm_irrel himm (before.joinsImmRepOk je hje z v hz himm) }

end IxCC.Cfg.Rc.Proof.Array.Cells
