import IxCC.Cfg.Rc.Proof.Array.CellsLibraryPrim
import IxCC.Cfg.Rc.Proof.Array.CellsAllocResult
import IxCC.Cfg.Rc.Proof.Array.CellsProjResult
import IxCC.Cfg.Rc.Proof.Array.CellsWordResult
import IxCC.Cfg.Rc.Proof.Array.CellsArrPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsCallResult

/-! # Binding rows of the library simulation (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The seven binding rows of the `LibPhysicalCode` induction over `LibActivation`:
* `lib_arg_result` (`x := a; k`);
* `lib_alloc_result` (`x := ctor args; k`, fieldless and boxed);
* `lib_proj_result` (`x := proj y c i; k`, via `CellsCursor.step_proj_lib`);
* `lib_word_result` (`x := word w op args; k`, via `cells_word_step`);
* `lib_prim_result` (`x := op args; k` for `Nat` primitives, via `CellsCursor.step_prim_lib`);
* `lib_arrPrim_result` (`x := arr op args; k`, via `cells_arrPrim_step` / `step_trap`);
* `lib_call_result` (`x := f args; k`, closed in `libSet` via `adm.libraryOk.2.1`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## `LibStopped` trap transfer and `LibActivation` helpers -/

/-- A trap step of `lp'` is a trap step of `lp` under `LibStopped`. -/
theorem semStep_trap_libStopped {lp' lp : Lir.Program} {lib : Nat → Bool}
    (h : LibStopped lp' lp lib) {s : Lir.State} (ht : Lir.semStep lp' s = .trap) :
    Lir.semStep lp s = .trap := by
  have hstep : Lir.step lp' s = .trap := by
    unfold Lir.semStep at ht
    cases hs : Lir.step lp' s <;> simp [hs, Lir.Step.toSem] at ht ⊢
  unfold Lir.semStep
  rw [step_libStopped h, hstep]
  split <;> rfl

/-- `lib_bind_continue` when the prefix trace is already a run of `lp`. -/
theorem lib_bind_continue_lp {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {slow : Rt.NatCells.NatSlow} {pairs : List (Nat × Cfg.Fun)}
    {lp' lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame}
    {x : Nat} {r : Fir.Rhs} {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x r k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {sourceTail : List Cfg.Instr}
    (resume : ∀ v, At F P { source with rest := sourceTail, env := source.env.insert x v }
      (ownedEnv.insert x v) ownedJoins k rslots)
    (bodyScope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    {value : Fir.Val}
    (hnextCode : ∃ fs : Fir.Shape.FunShapes,
      FsRefines fs ((cellsL F P).cert.fn source.fn) ∧
      CellsCodeOk F (cellsL F P) fs (sourceEnv.insert x value) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs (sourceEnv.insert x value))
    {Γ' : Ctx} {owned' : List Own.RVal} {heap' : Own.Heap true}
    {addresses' : AddressMap} {mem' : X86.Memory} {bump' : Lir.Word}
    {slots' : List Slot} {lists' : Nat → List Lir.Word} {v' : Own.RVal} {after : Lir.Frame}
    {cost : Nat}
    (state : Own.Plain.OwnedState (Own.Plain.signatures F) heap' external (live ++ [x]) Γ'
      (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex Δ sourceJoins
      ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (typed : checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) true
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok ())
    (uok : ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors))
    (projNotIn : ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors))
    (slotsNonArr : SlotsNonArr heap' Γ' rslots)
    (havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true)
    (heapReady : UnifiedAllocatorReady H addresses memory (Own.Rc.holdRoots external
      (roots ++ slotVals)) context base bump limit slots lists)
    (heapOk : Own.Rc.HeapOk H)
    (heapState : CellsHeapState P pairs heap' addresses' mem' external (owned' ++ slotVals)
      context base bump' limit regionBytes slots' lists')
    (bounded' : Own.Plain.Bounded heap'.size v')
    (compatible' : ¬ Rt.Proof.Fused (libTablesOf F P pairs slow).base function x →
      ArrValueCtorOk (arrTablesOf P pairs) v')
    (hvalOkX : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) value)
    (hrepOkX : RawW.ValRepOk (cellsL F P).cert (arrRepModel heap' addresses' mem')
      (((cellsL F P).cert.fn source.fn).var x) v')
    (reach : Own.Plain.ReachablePreserved H heap' external)
    (hpriv : Own.Plain.PrivPreserved H heap' priv)
    (history : HeapHistory H.size addresses heap'.size addresses')
    (liveBack : LiveBack H heap')
    (kinds : ArrKindsPreserved H heap' addresses addresses' memory mem')
    (trace : Sem.Star (Lir.semStep lp)
      { mem := memory, ctx := context, stack := target :: callers }
      cost { mem := mem', ctx := context, stack := after :: callers })
    (running : after.dsts = [])
    (cursor' : LibConsumedCursor F P pairs slow lp'
      { source with rest := sourceTail, env := source.env.insert x v' } after
      (arrUniqSetsOf F bodies borrows uniqs true))
    (env' : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses'
      (funcFirst bodies source.fn sourceFunction)
      { source with rest := sourceTail, env := source.env.insert x v' } after.env)
    (fused' : ∀ block, function.blocks[source.blk]? = some block →
      FusedDoneCells (libTablesOf F P pairs slow) function block heap'
        { source with rest := sourceTail, env := source.env.insert x v' })
    (tested' : ∀ block, function.blocks[source.blk]? = some block →
      TestedWord (libTablesOf F P pairs slow) function block addresses'
        { source with rest := sourceTail, env := source.env.insert x v' } after.env) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have hprimK : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode k) := by
    cases before.primOk with | bind _ hk => exact hk
  have frame' : LibFrameState F P pairs slow lp' addresses' heap'
      (funcFirst bodies source.fn sourceFunction) function
      { source with rest := sourceTail, env := source.env.insert x v' } after
      (arrUniqSetsOf F bodies borrows uniqs true) :=
    { lookup := before.frame.lookup
      cursor := cursor'
      env := env'
      bounded := (before.frame.bounded.mono history.growth).insert x bounded'
      compatible := arrFusedCtorOk_bind_live before.frame.compatible x compatible'
      fused := fused'
      tested := tested' }
  have shape' := CellsShapeState.bind_update (Γ' := Γ') before.shape heapReady heapOk kinds
    liveBack hbnd hnextCode hvalOkX hrepOkX havailSub
    (fun z v hne hz hv => by
      obtain ⟨v₀, w₀, hv₀, _, hden₀⟩ := state.den z hz
      simp only [Src.NatMap.get?_insert, hne, ↓reduceIte] at hv₀
      have : v₀ = v := Option.some.inj (hv₀.symm.trans hv)
      subst this
      exact ⟨w₀, hden₀⟩)
  have activation : LibActivation F P pairs slow lp' heap' addresses' mem' external
      (live ++ [x]) Γ' Δ (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex
      sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
      { source with rest := sourceTail, env := source.env.insert x v' } after borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors)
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
      inLib := before.inLib
      primOk := hprimK
      joinsPrimOk := before.joinsPrimOk }
  exact CellsResultAt.prefix trace reach hpriv history liveBack kinds (Nat.le_add_right _ _)
    (next heap' addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
      (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors) (live ++ [x]) Γ' Δ
      (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex ownedJoins
      sourceFunction function { source with rest := sourceTail, env := source.env.insert x v' }
      after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
      activation heapState)

theorem LibActivation.canDup_avail {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp' : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {k : Own.Plain.Code}
    {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {sets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {noEnsure : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins k bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs sets uniqVars noEnsure duns retDun jDuns)
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses memory (Own.Rc.holdRoots external
      (roots ++ slotVals)) context base bump limit slots lists)
    {y : Fir.Var} (hy : Γ.avail y = true) {u : Own.RVal} (hu : source.env.get? y = some u) :
    Own.Rc.CanDup H u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  obtain ⟨v, _, hv, -, hden⟩ := before.owned.den y hy
  have : u = v := Option.some.inj (hu.symm.trans (sub y v hv))
  subst this
  exact canDup_of_den_cells ready hden

theorem LibActivation.operand_opd {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp' : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    {as : List Fir.Arg} (havail : ∀ y, .var y ∈ as → Γ.avail y = true) :
    ∀ y u, .var y ∈ as → source.env.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
          (((cellsL F P).cert.fn source.fn).var y) wy := by
  intro y u hy hu
  obtain ⟨v, w, hv, hw, hd⟩ := before.owned.den y (havail y hy)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsub, -⟩ := before.layout
  rw [hsub y v hv] at hu
  cases hu
  exact ⟨w, hd, before.shape.envOk y w hw⟩

/-- The owned model's step at a non-array primitive in a library activation. -/
theorem lib_prim_model {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' : Lir.Program}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {sets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {noEnsure : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg}
    {k : Own.Plain.Code}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.prim op args) k) bound function source
      target borrows uniqs retUniq priv rslots slotVals jUniqs sets uniqVars noEnsure duns retDun
      jDuns)
    (fresh : x ∉ live) (notArr : op.isArr = false) {logical : Fir.Val}
    (evaluation : Fir.evalRhs F sourceEnv (.prim op args) = .ok logical) :
    ∃ Γ' v H' owned',
      checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs noEnsure true duns retDun
        jDuns = .ok () ∧
      Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ' ∧
      Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
        (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex Δ sourceJoins ownedJoins
        borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs noEnsure duns retDun
        jDuns ∧
      Own.Plain.ReachablePreserved H H' external ∧ Own.Plain.PrivPreserved H H' priv ∧
      Own.Plain.SameRefs owned' (v :: roots) ∧
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) ∧
      Own.Plain.evalRhs (ownTables (libTablesOf F P pairs slow).base) source.env H
        (.prim op args) = .ok (v, H') ∧
      Own.Proof.Den H' v logical ∧
      ∃ vs ws, Own.evalArgs source.env args = some vs ∧ Sem.Forall2 (Own.Proof.Den H) vs ws := by
  obtain ⟨Γ', hb, typed⟩ := Own.Plain.checkCode_bindStep_of_none before.typed
    (Own.Plain.succProj_of_not_proj (fun _ _ _ h => by cases h))
  have hc : Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ' := by
    rw [← Own.Plain.primSig_of_not_arr F.ctors notArr]
    exact hb
  have pins := Own.Plain.checkBoolPins_sound
    (checkScopedProgramN_ownedParts adm.scopedProgram).2.1
  obtain ⟨v, H', owned', hev, st', reach, hpriv, refs, -⟩ :=
    Own.Plain.scalar_prim_step_refs pins before.owned fresh notArr hc evaluation
  obtain ⟨Γ₁, hneed, -, -, -⟩ := Own.Plain.primStep_ok hc
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := Own.Plain.needArgs_sem before.owned.den havail
  have hden := cells_hden pins notArr hvs hws hds hev evaluation
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hvs' := Cfg.Proof.evalArgs_sub sub hvs
  refine ⟨Γ', v, H', owned', typed, hc, st', reach, hpriv, refs, havail, ?_, hden, vs, ws, hvs',
    hds⟩
  rw [Own.Plain.evalRhs_prim_true _ _ _ notArr] at hev ⊢
  rw [hvs] at hev
  rw [hvs', show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
    cellsTablesOf_base, arrTablesOf_ownTables,
    generate_tables (checkScopedProgramN_generate adm.scopedProgram)]
  exact hev

/-- The owned model's step at a projection in a library activation. -/
theorem lib_proj_model {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' : Lir.Program}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {sets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {noEnsure : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {x y : Fir.Var} {c : Key.CtorKey} {i : Nat}
    {k : Own.Plain.Code}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.proj y c i) k) bound function source
      target borrows uniqs retUniq priv rslots slotVals jUniqs sets uniqVars noEnsure duns retDun
      jDuns)
    (fresh : x ∉ live) {logical : Fir.Val}
    (evaluation : Fir.evalRhs F sourceEnv (.proj y c i) = .ok logical) :
    ∃ Γ' v H' owned',
      checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs noEnsure true duns retDun
        jDuns = .ok () ∧
      Own.Plain.bindStepN Γ x (.proj y c i) borrows uniqs F.ctors true duns F.known.natSucc =
        .ok Γ' ∧
      Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
        (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex Δ sourceJoins ownedJoins
        borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs noEnsure duns retDun
        jDuns ∧
      Own.Plain.ReachablePreserved H H' external ∧ Own.Plain.PrivPreserved H H' priv ∧
      ((F.known.natSucc = some c ∧ i = 0 ∧ Own.Plain.SameRefs owned' (v :: roots)) ∨
        (¬ (F.known.natSucc = some c ∧ i = 0) ∧ H' = H ∧ owned' = roots)) ∧
      Own.Plain.evalRhs (ownTables (libTablesOf F P pairs slow).base) source.env H
        (.proj y c i) = .ok (v, H') ∧
      Own.Proof.Den H' v logical := by
  obtain ⟨Γ', hb, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  obtain ⟨hy, hx, -⟩ := bindStepN_proj_avail hb
  have pins := Own.Plain.checkBoolPins_sound
    (checkScopedProgramN_ownedParts adm.scopedProgram).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  obtain ⟨u, -, hu, -, -⟩ := before.owned.den y hy
  have hsrc : source.env.get? y = ownedEnv.get? y := (sub y u hu).trans hu.symm
  have hcells : ∀ {v : Own.RVal} {H' : Own.Heap true},
      Own.Plain.evalRhs { ctors := F.ctors, known := F.known } ownedEnv H (.proj y c i) =
        .ok (v, H') →
      Own.Plain.evalRhs (ownTables (libTablesOf F P pairs slow).base) source.env H
        (.proj y c i) = .ok (v, H') := by
    intro v H' hev
    rw [evalRhs_proj_env hsrc,
      show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
      cellsTablesOf_base, arrTablesOf_ownTables,
      generate_tables (checkScopedProgramN_generate adm.scopedProgram)]
    exact hev
  have hden : ∀ {v : Own.RVal} {H' : Own.Heap true} {owned' : List Own.RVal},
      Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
        (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex Δ sourceJoins ownedJoins
        borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs noEnsure duns retDun
        jDuns → Own.Proof.Den H' v logical := by
    intro v H' owned' st
    obtain ⟨v', w', hv', hw', hd⟩ := st.den x hx
    rw [Src.NatMap.get?_insert_self] at hv' hw'
    cases hv'; cases hw'
    exact hd
  by_cases hs : F.known.natSucc = some c ∧ i = 0
  · obtain ⟨hs1, rfl⟩ := hs
    have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c 0) = some y := by
      simp [Own.Plain.succProj, hs1]
    have hc : Own.Plain.primStep Γ Own.Plain.succSig x [.var y] = .ok Γ' := by
      have h := hb; unfold Own.Plain.bindStepN at h; rw [hsp] at h; exact h
    obtain ⟨v, H', owned', hev, st', reach, hpriv, refs⟩ :=
      Own.Plain.succ_proj_step_refs pins before.owned fresh hs1 hc evaluation
    exact ⟨Γ', v, H', owned', typed, hb, st', reach, hpriv, .inl ⟨hs1, rfl, refs⟩, hcells hev,
      hden st'⟩
  · have hne : (F.known.natSucc == some c && i == 0) = false := by
      cases h : (F.known.natSucc == some c && i == 0)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hs
    have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c i) = none := by
      simp only [Own.Plain.succProj, hne, Bool.false_eq_true, ↓reduceIte]
    have hc : Own.Plain.bindStep Γ x (.proj y c i) borrows uniqs F.ctors true = .ok Γ' := by
      have h := hb
      rw [Own.Plain.bindStepN_of_none hsp,
        Own.Plain.bindStep_duns_of_not_call (fun _ _ h => by cases h)] at h
      exact h
    obtain ⟨v, H', owned', hev, st', reach, hpriv, hsame⟩ :=
      Own.Plain.rhs_step_nonprimN_refs pins before.owned fresh (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h; exact .inr hne) hc evaluation
    obtain ⟨rfl, rfl⟩ := hsame y c i rfl
    exact ⟨Γ', v, _, _, typed, hb, st', reach, hpriv, .inr ⟨hs, rfl, rfl⟩, hcells hev, hden st'⟩

theorem lib_consumed_call {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp' : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets} {function : Cfg.Fun}
    (cursor : LibConsumedCursor F P pairs slow lp' source target uniqSets)
    (lookup : (consumed P pairs).fun? source.fn = some function)
    {x g : Nat} {args : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g args)) :: tail) (hg : g < P.base.size) :
    ∃ rest block pre,
      tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
        uniqSets true true) = .ok rest ∧
      CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp'
        { source with rest := .bind x (.fir (.call g args)) :: rest } target ∧
      function.blocks[source.blk]? = some block ∧
      pre ++ (.bind x (.fir (.call g args)) :: rest) = block.body := by
  obtain ⟨all, hall, cur⟩ := cursor
  rw [head] at hall
  obtain ⟨rest, hrest, rfl⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      uniqSets true true)
    (cellsConsume_user_call (P := P) (l := layoutOf P) (L := cellsL F P) (f := source.fn)
      (x := x) (args := args) uniqSets hg) hall
  obtain ⟨block, pre, hblock, body⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.fir (.call g args)) :: rest }) lookup cur
  exact ⟨rest, block, pre, hrest, cur, hblock, body⟩

/-! ## Row 1: `.bind x (.arg arg) k` -/

theorem lib_arg_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {arg : Fir.Arg} {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.bind x (.arg arg) k) =
      .bind x (.arg arg) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_arg]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.arg arg) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧ Own.Plain.argIn live arg = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
      and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', hstepN, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  have hbind : Own.Plain.bindCtx Γ x (.arg arg) borrows uniqs F.ctors = .ok Γ' := by
    rw [← hstepN]; cases arg <;> rfl
  have hbindStep : Own.Plain.bindStep Γ x (.arg arg) borrows uniqs F.ctors true = .ok Γ' := by
    rw [← hstepN]; cases arg <;> rfl
  obtain ⟨hargAvail, havailSub⟩ := bindCtx_arg_avail' hbind
  have sourceArg : arg.eval sourceEnv = some logical :=
    Own.Plain.Result.ofOption_ok (by simpa only [Fir.evalRhs] using evaluation)
  obtain ⟨value, owned', lexicalArg, state, refs⟩ :=
    Own.Plain.arg_step_refs before.owned fresh hbind sourceArg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have fullArg : Own.evalArg source.env arg = some value := Cfg.Proof.evalArg_sub sub lexicalArg
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_arg P (layoutOf P) (cellsL F P) source.fn x arg
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at (source := { source with rest := .bind x (.fir (.arg arg)) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.arg arg)) ∈ block.body := by rw [← hbody]; simp
  have hlast : tail = [] → pre ++ [Cfg.Instr.bind x (.fir (.arg arg))] = block.body := by
    intro htail; subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'; exact hbody
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  obtain ⟨hnextCode, hvalOk, hresRep⟩ := cellsShape_arg_bind before.shape
    (by rw [cellsL_cert]; exact hparts.checked.wf) (by rw [cellsL_cert]; exact hparts.allBoxedOk)
    evaluation lexicalArg hargAvail
  have hdenRes : Own.Proof.Den H value logical := by
    cases arg with
    | var y =>
      obtain ⟨v', w', hv', hw', hd⟩ := before.owned.den y (hargAvail y rfl)
      rw [Option.some.inj (hv'.symm.trans lexicalArg),
        Option.some.inj (hw'.symm.trans sourceArg)] at hd
      exact hd
    | lit l =>
      simp only [Own.evalArg, Option.some.injEq] at lexicalArg; subst lexicalArg
      simp only [Fir.Arg.eval, Option.some.injEq] at sourceArg; subst sourceArg
      exact Own.Proof.den_lit H l
    | erased =>
      simp only [Own.evalArg, Option.some.injEq] at lexicalArg; subst lexicalArg
      simp only [Fir.Arg.eval, Option.some.injEq] at sourceArg; subst sourceArg
      exact Own.Proof.den_erased H
  have effect : Own.Plain.evalRhs (ownTables (libTablesOf F P pairs slow).base) source.env H
      (.arg arg) = .ok (value, H) := by simp [Own.Plain.evalRhs, Own.evalRhs, fullArg]
  have heffRc : Own.evalRhs .rc (ownTables (libTablesOf F P pairs slow).base) source.env H
      (.fir (.arg arg)) = .ok (value, H) := by simp [Own.evalRhs, fullArg]
  have hkeeps : ∀ y w, (libTablesOf F P pairs slow).varWidth source.fn y = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y w h =>
    facts.keepsVar source.fn y w ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hboxArg : (libTablesOf F P pairs slow).varWidth source.fn x = none →
      ∀ y, arg = .var y → (cellsW F P).mem source.fn y = false :=
    argBox_of_boxInstrOk (R := libTablesOf F P pairs slow) (W := cellsW F P) (f := source.fn)
      (x := x) (arg := arg)
      (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup block hb _ hi)
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  rcases cells_arg_step (R := libTablesOf F P pairs slow) (W := cellsW F P) (source := source)
      (x := x) (a := arg) (rest' := rest') (v := value) (cert := (cellsArrL F).cert)
      (certL := (cellsL F P).cert) (logical := logical) (sourceEnv := sourceEnv)
      lookup cursor hfun hdefs himmT before.frame.env supply real effect (cellsL_cert F P)
      hkeeps hboxArg before.shape.envOk sourceArg hdenRes hvalOk
      (FunOk.isWord_of_bind hfun before.frame.env.wl hb hi heffRc) inv callers with
    ⟨after, c, mem', bump', slots', lists', hdsts, trace, hcur, henv, hstep⟩ | failed
  · have hvalBnd : Own.Plain.Bounded H.size value := by
      cases arg with
      | var y => exact before.frame.bounded y value fullArg
      | lit _ | erased => cases fullArg; trivial
    have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) value := by
      cases arg with
      | var y =>
        have hlive : ¬ Rt.Proof.Fused (libTablesOf F P pairs slow).base function y :=
          Rt.Proof.instr_live blockLookup hbody y
            (by simp [Cfg.Check.rhsVars, Cfg.Check.argVars])
        exact before.frame.compatible y value fullArg hlive
      | lit _ | erased => cases fullArg; trivial
    have hresRep' : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem')
        (((cellsL F P).cert.fn source.fn).var x) value :=
      ValRepOk_preserve heap.arr.ready heap.arr.ordered hstep.kinds (LiveBack.refl H).2 hresRep
        ⟨logical, hdenRes⟩ hvalBnd
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
    have inv' := hstep.inv
    rw [← holdRoots_sameRefs refsAll] at inv'
    have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block' = none := by
      intro hempty block' hblock'
      rw [blockLookup] at hblock'; cases hblock'
      cases hf : fusable (libTablesOf F P pairs slow).base (useCounts function) block with
      | none => rfl
      | some q =>
        obtain ⟨init, c', a, a'⟩ := q
        exact absurd hf (notFusable_of_last (hlast hempty) (fun _ _ h => by cases h) init c' a a')
    exact lib_bind_continue (r := .arg arg) prog.libStopped next sourceLookup before continuation
      bodyScope hnextCode state typed
      (before.uok.bindStep hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi))
      (before.projNotIn.of_bindStep (r := .arg arg) (nc := true)
        (projOf_none_of_fresh before.owned fresh).1 hbindStep)
      (before.slotsNonArr.of_rset_sub (fun s hs => by
        rw [rset_bindStep (r := .arg arg) (nc := true) hbindStep] at hs; exact hs))
      havailSub heap.arr.ready heap.arr.ordered (CellsHeapState.of_slowHeap inv').1 hvalBnd
      (fun _ => hvalCtor) hvalOk hresRep' (Own.Plain.ReachablePreserved.refl H external)
      Own.Plain.PrivPreserved.refl (HeapHistory.refl _ _) (LiveBack.refl H) hstep.kinds
      (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
          exact trace)
      hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
      (fun block' hblock' => match tail with
        | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
        | _ :: _ => FusedDoneCells.of_rest (by simp))
      (fun block' hblock' => match tail with
        | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
        | _ :: _ => TestedWord.of_rest (by simp))
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped
      (by rw [hinit]; exact failed))

/-! ## Row 2: `.bind x (.ctor ctor args) k` -/

theorem lib_fieldless_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg}
    (zero : ctor.arity = 0) {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.bind x (.ctor ctor args) k) =
      .bind x (.ctor ctor args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_ctor]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.ctor ctor args) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, rhsScope, bodyScope⟩ := scope
  have arity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  have empty : args = [] := List.length_eq_zero_iff.mp (arity.trans zero)
  subst args
  have logicalEqual : Fir.Val.ctor ctor [] = logical := by
    simpa [Fir.evalRhs, Fir.evalArgs, zero] using evaluation
  subst logical
  obtain ⟨Γ', hstepN, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  have hbind : Own.Plain.bindCtx Γ x (.ctor ctor []) borrows uniqs F.ctors = .ok Γ' := by
    rw [← hstepN]; rfl
  have hbindStep : Own.Plain.bindStep Γ x (.ctor ctor []) borrows uniqs F.ctors true = .ok Γ' := by
    rw [← hstepN]; rfl
  have huok' : ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors) :=
    before.uok.bindStep (borrows := borrows) hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
  have hΓ : (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) = Γ' := by
    simpa [Own.Plain.bindCtx, zero] using hbind
  subst hΓ
  have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x])
      (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
      (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex Δ
      sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
      jUniqs (!Own.Plain.mapHasEnsureUnique bodies)
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns := by
    cases hcv : Own.Plain.ctor0Valid F.ctors ctor with
    | true =>
      simp only [↓reduceIte]
      exact before.owned.pre.bindImmUniq fresh (Own.Proof.den_ctor0 H ctor)
        ⟨(fun _ h => by cases h), fun _ => Own.Plain.ctor0Valid_ok hcv⟩ before.owned.counts
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact before.owned.pre.bindImm fresh (Own.Proof.den_ctor0 H ctor)
        (fun _ h => by cases h) before.owned.counts
  have havailSub : ∀ z, z ≠ x →
      (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x).avail z = true →
      Γ.avail z = true := fun z hne hz => by
    split at hz
    · exact cctx_setImmUniq_avail_ne hne hz
    · exact cctx_setImm_avail_ne hne hz
  have fieldless : ctor.fieldless = true := by simp [Fir.CtorInfo.fieldless, zero]
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout fieldless
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  cases hcons : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      (.bind x (.alloc ctor [] .shared)) (arrUniqSetsOf F bodies borrows uniqs true) true true with
  | error e => simp [List.mapM_cons, hcons, bind, Except.bind] at hmap
  | ok actual =>
  have hcons' := hcons
  rw [cellsConsume_alloc_eq] at hcons'
  obtain ⟨_, _, _, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons'
  rcases hcase with ⟨_, hactEq⟩ | ⟨hflF, _⟩
  rotate_left
  · rw [fieldless] at hflF; cases hflF
  subst hactEq
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true) hcons hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at
      (source := { source with rest := .bind x (.alloc ctor [] .shared) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.alloc ctor [] .shared) ∈ block.body := by rw [← hbody]; simp
  have hlast : tail = [] → pre ++ [Cfg.Instr.bind x (.alloc ctor [] .shared)] = block.body := by
    intro htail; subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'; exact hbody
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F (cellsL F P).cert fs
      (.bind x (.ctor ctor []) (Own.Plain.eraseCode k)) := by
    rcases hco0 with hco | ⟨_, _, _, _, _, hcase, _⟩
    · exact hco
    · cases hcase
  cases hcodeOk with | bind hrhsOk hkOk =>
  have hvalOkFs : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var x)
      (.ctor ctor []) := Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk evaluation
  have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) (.ctor ctor []) :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ _ (href.var_le x) hvalOkFs
  have heff : Own.evalRhs .rc (ownTables (libTablesOf F P pairs slow).base) source.env H
      (.alloc ctor [] .shared) = .ok (.ctor0 ctor, H) := by
    simp [Own.evalRhs, Own.evalArgs, zero, fieldless]
  have hwl : (cellsW F P).mem source.fn x = true → NatCells.WordLits.IsWord (.ctor0 ctor) :=
    FunOk.isWord_of_bind hfun before.frame.env.wl hb hi heff
  have hxTagged : (libTablesOf F P pairs slow).varWidth source.fn x = none :=
    tagged_of_keeps_ctor0 (R := libTablesOf F P pairs slow) (W := cellsW F P)
      (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert) (f := source.fn) (x := x)
      (H := H) (c := ctor) (cellsL_cert F P)
      (fun w h => facts.keepsVar source.fn x w
        ((cellsTablesOf_varWidth F P pairs slow source.fn x).symm.trans h))
      hvalOk hwl
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  obtain ⟨after, hdsts, trace, hcur, henv⟩ := cells_fieldless_step
    (R := libTablesOf F P pairs slow) (W := cellsW F P) (source := source) (x := x) (c := ctor)
    (rest' := rest') lookup cursor before.frame.env fieldless hxTagged real heff hwl
    memory context callers
  have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
    simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
  have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) (.ctor0 ctor) :=
    .inl ⟨⟨hof, hnotNat, htag⟩, fieldless⟩
  have hresRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory)
      (((cellsL F P).cert.fn source.fn).var x) (.ctor0 ctor) :=
    valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk
  have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
      fusable (libTablesOf F P pairs slow).base (useCounts function) block' = none := by
    intro hempty block' hblock'
    rw [blockLookup] at hblock'; cases hblock'
    cases hf : fusable (libTablesOf F P pairs slow).base (useCounts function) block with
    | none => rfl
    | some q =>
      obtain ⟨init, c', a, a'⟩ := q
      exact absurd hf (notFusable_of_last (hlast hempty) (fun _ _ h => by cases h) init c' a a')
  exact lib_bind_continue (r := .ctor ctor []) prog.libStopped next sourceLookup before
    continuation bodyScope ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
    state typed huok'
    (before.projNotIn.of_bindStep (r := .ctor ctor []) (nc := true)
      (projOf_none_of_fresh before.owned fresh).1 hbindStep)
    (before.slotsNonArr.of_rset_sub (fun s hs => by
      rw [rset_bindStep (r := .ctor ctor []) (nc := true) hbindStep] at hs; exact hs))
    havailSub heap.arr.ready heap.arr.ordered heap trivial (fun _ => hvalCtor) hvalOk hresRep
    (Own.Plain.ReachablePreserved.refl H external) Own.Plain.PrivPreserved.refl
    (HeapHistory.refl _ _) (LiveBack.refl H) (ArrKindsPreserved.refl H addresses memory)
    (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) hdsts]
        exact trace)
    hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
    (fun block' hblock' => match tail with
      | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
      | _ :: _ => FusedDoneCells.of_rest (by simp))
    (fun block' hblock' => match tail with
      | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
      | _ :: _ => TestedWord.of_rest (by simp))

theorem lib_alloc_wrapper_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg}
    (positive : 0 < ctor.arity) {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.bind x (.ctor ctor args) k) =
      .bind x (.ctor ctor args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_ctor]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, rhsScope, bodyScope⟩ := scope
  have argsArity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  obtain ⟨Γ', hstepN, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  have hbindOrig : Own.Plain.bindCtx Γ x (.ctor ctor args) borrows uniqs F.ctors = .ok Γ' := by
    rw [← hstepN]; rfl
  have hbindStep : Own.Plain.bindStep Γ x (.ctor ctor args) borrows uniqs F.ctors true =
      .ok Γ' := by rw [← hstepN]; rfl
  have hbind := hbindOrig
  have nonzero : (ctor.arity == 0) = false := by simp; omega
  simp only [Own.Plain.bindCtx, nonzero, Bool.false_eq_true, ↓reduceIte] at hbind
  obtain ⟨Γ₁, taken, hΓ⟩ := Own.Plain.except_bind_ok hbind
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, weaker⟩ :=
    Own.Plain.takeArgs_sem before.owned.takeInv taken
  have arity : fields.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans argsArity
  have logicalArity : logical.length = ctor.arity := den.length.symm.trans arity
  have evaluation : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical) := by
    rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, logicalArity]
  rw [evaluation, Sem.Result.bind_ok]
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (fields ++ (owned₁ ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [Own.Rc.refsIn_append] at h1 ⊢; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameArgs : Own.evalArgs source.env args = some fields := Cfg.Proof.evalArgs_sub sub ownArgs
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    checked_binding_realN adm.scopedProgram before.layout sourceLookup
      (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  cases hcons : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      (.bind x (.alloc ctor args .shared)) (arrUniqSetsOf F bodies borrows uniqs true) true
      true with
  | error e => simp [List.mapM_cons, hcons, bind, Except.bind] at hmap
  | ok actual =>
  have hcons' := hcons
  rw [cellsConsume_alloc_eq] at hcons'
  obtain ⟨_, _, _, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons'
  have hflF : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  rcases hcase with ⟨hflT, _⟩ | ⟨_, _, hsmall, idx, hci, hactEq⟩
  · rw [hflF] at hflT; cases hflT
  subst hactEq
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true) hcons hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at
      (source := { source with
        rest := .bind x (.fir (.call ((layoutOf P).allocWrapper idx) args)) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.call ((layoutOf P).allocWrapper idx) args)) ∈ block.body := by
    rw [← hbody]; simp
  have hlast : tail = [] →
      pre ++ [Cfg.Instr.bind x (.fir (.call ((layoutOf P).allocWrapper idx) args))] =
        block.body := by
    intro htail; subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'; exact hbody
  obtain ⟨lamC, hlamC, hlamTag, hlamAr, hshared⟩ := ctorIndex_binding hof positive hci
  have hidx : idx < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hlamC).1
  have hnobj : ctor.nobj = ctor.arity := by
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == ctor.key) with
    | none => simp [hf] at hof
    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hof; rw [← hof]; rfl
  have hnsc : ctor.nscalar = 0 := by
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == ctor.key) with
    | none => simp [hf] at hof
    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hof; rw [← hof]
  have hwrap := prog.runtime.allocWrap idx lamC hlamC
  rw [hlamAr] at hwrap
  have hproc := prog.runtime.allocProc idx lamC hlamC
  rw [hlamAr, hlamTag] at hproc
  have habi := cellsTablesOf_alloc_abi F P pairs slow hidx
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) (.ctor ctor logical) := by
    obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
    have hcodeOk : Fir.Shape.CodeOk F (cellsL F P).cert fs
        (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)) := by
      rcases hco0 with hco | ⟨_, _, _, _, _, hcase, _⟩
      · exact hco
      · cases hcase
    cases hcodeOk with | bind hrhsOk _ =>
    exact Fir.Proof.Shape.leSound Fir.Shape.arrEnc _ _ _ _ (href.var_le x)
      (Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk evaluation)
  have hkeeps : ∀ y w, (libTablesOf F P pairs slow).varWidth source.fn y = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y w h =>
    facts.keepsVar source.fn y w ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hxTagged : (libTablesOf F P pairs slow).varWidth source.fn x = none :=
    tagged_of_keeps_ctor (R := libTablesOf F P pairs slow) (W := cellsW F P)
      (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert) (f := source.fn) (x := x)
      (cellsL_cert F P) (fun w h => hkeeps x w h) hvalOk
  have hwl : (cellsW F P).mem source.fn x = false :=
    cells_allocWrapper_notWord adm facts hrange lookup hb hidx hi
  have hden : ∀ y v, Fir.Arg.var y ∈ args → source.env.get? y = some v →
      ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v w := by
    intro y v hy hv
    obtain ⟨v', w', hv', hw', hd⟩ := before.owned.den y (arr_takeArgs_avail taken y hy)
    rw [sub y v' hv'] at hv; cases hv
    exact ⟨w', hw', hd⟩
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hext : (fun l => Own.Rc.holdRoots external (owned₁ ++ slotVals) l +
      Own.Rc.refsIn l fields) = Own.Rc.holdRoots external (roots ++ slotVals) := by
    funext l; have := refsAll l
    simp only [Own.Rc.holdRoots, Own.Rc.refsIn_append] at this ⊢; omega
  rw [← hext] at inv
  have hfieldsOk : ∀ v ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) v :=
    before.frame.compatible.args (liveArgs_of (Rt.Proof.instr_live blockLookup hbody)) frameArgs
  have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
    simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
  have hbodyOk : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields } :=
    ⟨Or.inl ⟨⟨hof, hnotNat, htag⟩, hflF⟩, hfieldsOk⟩
  have hwordFree : ∀ a ∈ args, ¬ NatCells.WordOperand (cellsW F P) source.fn a :=
    (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup
      block hb _ hi).1.wordFree_of_nil habi.1
  rcases cells_alloc_call_step (R := libTablesOf F P pairs slow) (W := cellsW F P)
      (source := source) (x := x) (as := args) (rest' := rest') (cert := (cellsArrL F).cert)
      (certL := (cellsL F P).cert) (sourceEnv := sourceEnv) (H := H)
      lookup cursor (isElidedRcCall_libraryTables _ _ _ _)
      (fun h => by
        simp only [libTablesOf, libraryTables, cellsTablesOf_eq, NatCells.cellTables,
          ArrayNative.arrOpWrapperId, ArrayNative.arrBase, Layout.allocWrapper, Layout.init,
          Layout.incProc, Option.some.injEq] at h
        omega)
      hdefs himmT hb hi habi.1 habi.2
      hxTagged positive hsmall htag hneArr hnobj
      hnsc hshared hwrap hproc frameArgs arity (cellsL_cert F P) hkeeps before.shape.envOk
      hwordFree hden hbodyOk inv before.frame.bounded supply real before.frame.env hwl
      before.running callers with
    ⟨cost, mem', addresses', bump', slots', lists', after, hdsts, trace, hstep, hcur, henv⟩ |
      failed
  rotate_left
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failed)
  let allocated := H.alloc .rc { ctor, fields }
  have hfst : allocated.1 = .loc H.size := by dsimp only [allocated]; rw [Own.Proof.alloc_fst]
  have hvalBnd : Own.Plain.Bounded allocated.2.size allocated.1 := by
    rw [hfst]; show H.size < allocated.2.size; dsimp only [allocated]; rw [Own.Proof.alloc_size]
    omega
  have hreach := Own.Plain.ReachablePreserved.alloc H external { ctor, fields }
  have hle : ∀ l, Own.Rc.refsIn l owned₁ ≤ Own.Rc.refsIn l roots := fun l => by
    have := refs l; rw [Own.Rc.refsIn_append] at this; omega
  have pre₁ := before.owned.pre.weaker weaker inv₁.roots hle
  have hpriv_vs := cells_takeArgs_noPriv before.owned.privNoVar ownArgs taken
  have hloc_vs : ∀ l, pre₁.localPriv l → Own.Rc.refsIn l fields = 0 :=
    Own.Plain.taken_avoids_localPriv before.owned weaker inv₁.roots refs hpriv_vs
  have hprivLoc : Own.Plain.PrivPreserved H allocated.2 pre₁.localPriv :=
    Own.Plain.PrivPreserved.alloc pre₁.localPriv_closed hloc_vs
  have hpresDen : ∀ v w, Own.Proof.Den H v w → Own.Proof.Den allocated.2 v w :=
    fun _ _ hd => hd.ext (Own.Proof.Ext.alloc .rc H { ctor, fields })
  have pre₂ := pre₁.transport hpresDen (fun v hv => hv.alloc _) hreach
    (fun _ _ _ _ _ _ hac => Own.Plain.asCtor_alloc hac) hprivLoc
  have hbal' : Own.Rc.Balance allocated.2 external ((allocated.1 :: owned₁) ++ slotVals) := by
    have hba := Own.Rc.balance_alloc (b := { ctor, fields })
      (Own.Rc.balance_hold.mp (refsAll.balance before.owned.counts))
    have hr' := Own.Plain.balance_resume hba
    refine Own.Plain.SameRefs.balance ?_ hr'
    intro l; dsimp only [allocated]
    simp only [List.cons_append, Own.Rc.refsIn_append, Own.Rc.refsIn]; omega
  have hfresh0 := before.owned.counts H.size
  rw [Own.Rc.dynCount_fresh, Own.Rc.refsIn_append] at hfresh0
  have hcell' : allocated.2.cell? H.size = some (.live 1 .dyn { ctor, fields }) := by
    simpa [allocated, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H { ctor, fields }
  have hedge' : Own.Rc.edgeCount allocated.2 H.size = 0 := by
    dsimp only [allocated]; rw [Own.Rc.edgeCount_alloc]
    show Own.Rc.edgeCount H H.size + Own.Rc.refsIn H.size fields = 0
    have hfe : Own.Rc.edgeCount H H.size = 0 := by omega
    have hfr : Own.Rc.refsIn H.size fields = 0 := by
      have := refsAll H.size; simp only [Own.Rc.refsIn_append] at this; omega
    omega
  have hown0 : Own.Rc.refsIn H.size (owned₁ ++ slotVals) = 0 := by
    have := refsAll H.size; simp only [Own.Rc.refsIn_append] at this ⊢; omega
  have huniqNew : Own.Plain.UniqVal F.ctors allocated.2 external
      ((allocated.1 :: owned₁) ++ slotVals) allocated.1 (!Own.Plain.mapHasEnsureUnique bodies) := by
    rw [hfst]
    exact ⟨{ ctor, fields }, hcell', by omega, hedge', by simp [Own.Rc.refsIn, hown0]⟩
  have hnoPrivNew : ∀ l, pre₂.localPriv l → allocated.1 ≠ .loc l := fun l hl hEq => by
    rw [hfst] at hEq; cases hEq
    have := pre₁.localPriv_closed.1 _ (pre₁.localPrivK_of_privPreserved pre₂ hprivLoc hl)
    omega
  have state : Own.Plain.OwnedState (Own.Plain.signatures F) allocated.2 external (live ++ [x])
      ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) (sourceEnv.insert x (.ctor ctor logical))
      (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex Δ sourceJoins ownedJoins
      borrows uniqs retUniq F.ctors F.known priv rslots slotVals
      jUniqs (!Own.Plain.mapHasEnsureUnique bodies)
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
    (pre₂.bindUniqOwned fresh
      (Own.Proof.den_allocN .rc H ctor den (Own.natCellAt_of_key_ne hneArr)) hbal' huniqNew
      hnoPrivNew).markDun (fun hd =>
      ⟨by simp [Own.Plain.Ctx.isUniq_addUniqOwn], _, Src.NatMap.get?_insert_self ..,
        Own.Plain.DunVal.of_alloc_fields hbal' huniqNew
          (before.owned.pre.allDun_fields ownArgs hd)⟩)
  have hlb := LiveBack.of_alloc H .rc { ctor, fields }
  have hliveFwd : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
      ∃ r, allocated.2.cell? l' = some (.live r m b) := fun l' r0 m b hl' hc0 =>
    ⟨r0, by rw [(Own.Proof.Ext.alloc .rc H { ctor, fields }).2 l' hl']; exact hc0⟩
  have hargRep : ∀ a v, a ∈ args → Own.evalArg ownedEnv a = some v →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel allocated.2 addresses' mem')
        (Fir.Shape.argShape ((cellsL F P).cert.fn source.fn) a) v := fun a v ha hv => by
    have h0 := cellsShape_arg_valRepOk before.shape hv (fun y hy => by
      subst hy; exact arr_takeArgs_avail taken y ha)
    have hbv : Own.Plain.Bounded H.size v := by
      cases a with
      | var y => exact before.frame.bounded y v (sub y v hv)
      | lit _ | erased => cases hv; trivial
    exact ValRepOk_preserve_live heap.arr.ready heap.arr.ordered hstep.kinds hliveFwd hlb.2 h0 hbv
  have hne : ctor ≠ Fir.arrInfo fields.length := fun heq => hneArr (by rw [heq]; rfl)
  have hnoArrNew : (arrRepModel allocated.2 addresses' mem').asArr allocated.1 = none := by
    simp [allocated, Own.Proof.alloc_fst, arrRepModel, hcell', hne]
  have hctorNew : (arrRepModel allocated.2 addresses' mem').asCtor allocated.1 =
      some (ctor.key, fields) := by
    simp [allocated, Own.Proof.alloc_fst, arrRepModel, hcell', hne]
  obtain ⟨hnextCode, -, hresRep⟩ := cellsShape_ctor_bind before.shape hwf
    (by rw [cellsL_cert]; exact hparts.allBoxedOk) evaluation argsArity positive ownArgs
    hnoArrNew hctorNew hargRep
  have inv' := hstep.inv
  have hext' : (fun l => Own.Rc.holdRoots external (owned₁ ++ slotVals) l +
      Own.Rc.refsIn l [allocated.1]) =
      Own.Rc.holdRoots external ((allocated.1 :: owned₁) ++ slotVals) := by
    funext l
    simp only [Own.Rc.holdRoots, List.cons_append, Own.Rc.refsIn_append, Own.Rc.refsIn]; omega
  rw [hext'] at inv'
  have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
      fusable (libTablesOf F P pairs slow).base (useCounts function) block' = none := by
    intro hempty block' hblock'
    rw [blockLookup] at hblock'; cases hblock'
    cases hf : fusable (libTablesOf F P pairs slow).base (useCounts function) block with
    | none => rfl
    | some q =>
      obtain ⟨init, c', a, a'⟩ := q
      exact absurd hf (notFusable_of_last (hlast hempty) (fun _ _ h => by cases h) init c' a a')
  exact lib_bind_continue (r := .ctor ctor args) prog.libStopped next sourceLookup before
    continuation bodyScope hnextCode state typed
    (before.uok.bindStep (borrows := borrows) hbindOrig
      (fun y hu hi => (before.owned.uniqOk y hu).1 hi))
    (before.projNotIn.of_bindStep (r := .ctor ctor args) (nc := true)
      (projOf_none_of_fresh before.owned fresh).1 hbindStep)
    (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
      rw [rset_bindStep (r := .ctor ctor args) (nc := true) hbindStep] at hs; exact hs))
    (fun z hne hz => weaker.avail (arr_ctx_addUniqOwn_avail_ne hne hz))
    heap.arr.ready heap.arr.ordered (CellsHeapState.of_slowHeap inv').1 hvalBnd
    (fun _ => trivial) hvalOk hresRep hreach (hprivLoc.mono (fun _ h => Or.inl h))
    ⟨by rw [Own.Proof.alloc_size]; omega, hstep.retained⟩ hlb hstep.kinds trace hdsts
    ⟨rest', hrest', hcur⟩ (henv.withRest tail)
    (fun block' hblock' => match tail with
      | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
      | _ :: _ => FusedDoneCells.of_rest (by simp))
    (fun block' hblock' => match tail with
      | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
      | _ :: _ => TestedWord.of_rest (by simp))

theorem lib_alloc_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg}
    {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  rcases Nat.eq_zero_or_pos ctor.arity with zero | positive
  · exact lib_fieldless_result facts adm prog zero next
  · exact lib_alloc_wrapper_result facts adm prog positive next

/-! ## Row 3: `.bind x (.proj y c i) k` -/

theorem lib_proj_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x y : Fir.Var} {c : Key.CtorKey} {i : Nat}
    {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.proj y c i) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.bind x (.proj y c i) k) =
      .bind x (.proj y c i) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_proj]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.proj y c i) (by simp [Fir.Rhs.isArrPrim]) with
    stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧
      Own.Plain.rhsIn (Own.Plain.signatures F) live (.proj y c i) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', v, H', owned', typed, hb, state, reach, hpriv, hcase, heval, hden⟩ :=
    lib_proj_model adm before fresh evaluation
  obtain ⟨hyAvail, -, havailSub⟩ := bindStepN_proj_avail hb
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_proj_binding_lt adm.scopedProgram sourceLookup before.layout
  obtain ⟨t, halloc, hfa⟩ := prog.leaf
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_proj P (layoutOf P) (cellsL F P) source.fn x y c i
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.proj y c i) :: rest' })
    lookup cursor
  have hbBlk : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.proj y c i) ∈ block.body := by rw [← hbody]; simp
  have hnsArr : (libTablesOf F P pairs slow).base.known.natSucc ≠ some .arr := by
    rw [show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
      cellsTablesOf_base, arrTablesOf_known]
    exact adm.noArrNatSucc
  have hctArr : ∀ info, Fir.CtorInfo.ofKey (libTablesOf F P pairs slow).base.ctors .arr ≠
      some info := by
    intro info hof
    rw [show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
      cellsTablesOf_base, arrTablesOf_ctors] at hof
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == .arr) with
    | none => simp [hf] at hof
    | some ci =>
      have hany : P.base.ctors.any (·.key == .arr) = true :=
        List.any_eq_true.mpr ⟨ci, List.mem_of_find?_eq_some hf,
          List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
      have hna := adm.noArrCtor
      simp [hany] at hna
  have hkey : c ≠ .arr :=
    CellsCursor.proj_key (source := { source with rest := .bind x (.proj y c i) :: rest' })
      lookup cursor rfl hnsArr hctArr
  have hyNotFused : ¬ Rt.Proof.Fused (libTablesOf F P pairs slow).base function y :=
    Rt.Proof.instr_live (T := (libTablesOf F P pairs slow).base) blockLookup hbody y
      (by simp [Cfg.Check.rhsVars])
  have hknown : (arrTablesOf P pairs).known =
      (ownTables (libTablesOf F P pairs slow).base).known := by
    rw [show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
      cellsTablesOf_base]
    rfl
  obtain ⟨ext', hmodel⟩ := projModel_of_eval (R := libTablesOf F P pairs slow) (W := cellsW F P)
    hknown before.frame.env hyNotFused hkey heap.arr.ready heap.arr.compatible
    (fun u hu => before.canDup_avail heap.arr.ready hyAvail hu) heval
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  have hallBoxed : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true := by
    rw [cellsL_cert]; exact hparts.allBoxedOk
  obtain ⟨fs, href, hrhsOk, hcoK, henvK, hvalOk⟩ :=
    cellsShape_proj_bind before.shape hwf evaluation
  have hnw : (cellsW F P).mem source.fn x = false := by
    cases hm : (cellsW F P).mem source.fn x with
    | false => rfl
    | true => have h := hfun.bind block hbBlk x _ hi hm; cases h
  have hfit : ∀ w, (cellsTablesOf F P pairs slow).varWidth source.fn x = some w →
      ∃ n, v = .lit (.nat n) ∧ n < w.size ∧ n < 2 ^ 63 := by
    intro w hwx
    obtain ⟨n, hn, hlt, h63⟩ := instr_rawFit
      (cells_hkeeps (pairs := pairs) (slow := slow) w hwx) hden hvalOk
      (fun hm => by rw [hnw] at hm; cases hm)
    exact ⟨n, hn, hlt, h63 hnw⟩
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  have hlibFn : cellsLib (cellsTablesOf F P pairs slow) P.base.size source.fn = true :=
    cellsLib_true_of_lib hrange before.inLib
  rcases CellsCursor.step_proj_lib (R0 := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (source := { source with rest := .bind x (.proj y c i) :: rest' })
      prog.libStopped hlibFn lookup cursor hfun hdefs rfl real supply himmT
      (fun _ => arrBodyCtorOk_natBody P pairs) halloc hfa (before.frame.env.withRest _)
      before.frame.bounded hmodel hfit inv callers with
    ⟨after, mem', addresses', bump', slots', lists', cost, hdsts, trace, hcur, hss, henv⟩ |
    failed
  · have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block' = none := by
      intro htail block' hblock'
      subst htail
      rw [blockLookup] at hblock'; cases hblock'
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
      subst hrest'
      cases hf : fusable (libTablesOf F P pairs slow).base (useCounts function) block with
      | none => rfl
      | some q =>
        obtain ⟨init, c', a, a'⟩ := q
        exact absurd hf (notFusable_of_last hbody (fun _ _ h => by cases h) init c' a a')
    have hknownEq : (ownTables (libTablesOf F P pairs slow).base).known = F.known := by
      rw [show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
        cellsTablesOf_base, arrTablesOf_ownTables]
      exact congrArg Own.Tables.known
        (generate_tables (checkScopedProgramN_generate adm.scopedProgram))
    rcases hcase with ⟨hs1, rfl, refs⟩ | ⟨hnotSucc, hHeq, hownedEq⟩
    · rcases hmodel with ⟨-, -, hext', u, n, -, -, -, hpl⟩ | ⟨hneR, -⟩
      · have hlb : LiveBack H H' := by
          have h := hpl; unfold Own.Plain.placeNat at h
          split at h
          · obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact LiveBack.refl H
          · obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact LiveBack.of_alloc H .rc _
        have hbnd' : Own.Plain.Bounded H'.size v := by
          have h := hpl; unfold Own.Plain.placeNat at h
          split at h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; trivial
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            show H.size < (H.alloc .rc (Own.natBody n)).2.size
            rw [Own.Proof.alloc_size]; omega
        have hcompat : ArrValueCtorOk (arrTablesOf P pairs) v := by
          have h := hpl; unfold Own.Plain.placeNat at h
          split at h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; trivial
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; trivial
        have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
            (((cellsL F P).cert.fn source.fn).var x) v := valRepOk_of_placeNat hpl hden hvalOk
        have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c 0) = some y := by
          simp [Own.Plain.succProj, hs1]
        have hc : Own.Plain.primStep Γ Own.Plain.succSig x [.var y] = .ok Γ' := by
          have h := hb; unfold Own.Plain.bindStepN at h; rw [hsp] at h; exact h
        have huok : ArrayUniq.UOk Γ'
            (ArrayUniq.stepUniqBind uniqVars x (.proj y c 0) uniqs F.ctors) := by
          obtain ⟨-, rfl⟩ := Own.Plain.primStep_succSig hc
          simp only [ArrayUniq.stepUniqBind]
          exact ((show ArrayUniq.UOk (Γ.cutDunIf true) uniqVars from before.uok).erase x).addOwn x 1
        have inv' := hss.inv
        rw [hext', ← holdRoots_bind (slotVals := slotVals) refs] at inv'
        exact lib_bind_continue (r := .proj y c 0) prog.libStopped next sourceLookup before
          continuation bodyScope ⟨fs, href, hcoK, henvK⟩ state typed huok
          (before.projNotIn.of_insert (projOf_primStep hc)
            (projOf_none_of_fresh before.owned fresh).1
            (fun _ hz => ProjNotIn.stepUniqBind_sub hz))
          (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
            rw [rset_primStep hc] at hs; exact hs))
          havailSub heap.arr.ready heap.arr.ordered
          (CellsHeapState.of_slowHeap inv').1 hbnd' (fun _ => hcompat) hvalOk hrepOk reach hpriv
          (hss.history hlb.1) hlb hss.kinds
          (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
              exact trace)
          hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
          (fun block' hblock' => match tail with
            | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => FusedDoneCells.of_rest (by simp))
          (fun block' hblock' => match tail with
            | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => TestedWord.of_rest (by simp))
      · exact absurd (by rw [hknownEq]; exact hs1) hneR
    · subst H'
      subst owned'
      rcases hmodel with ⟨hsuccR, rfl, -⟩ | ⟨hnsR, -, hext', -⟩
      · exact absurd ⟨by rw [← hknownEq]; exact hsuccR, rfl⟩ hnotSucc
      · have hnsF : F.known.natSucc ≠ some c := by rw [← hknownEq]; exact hnsR
        have hownEv : Own.evalRhs .rc (ownTables (libTablesOf F P pairs slow).base)
            source.env H (.proj y c i) = .ok (v, H) := by
          have h := heval
          rw [Own.Plain.evalRhs_proj_of_not_succ _ _ _ (.inr (by simp [beq_false_of_ne hnsR]))] at h
          exact h
        obtain ⟨-, u, hySrc, hcell⟩ := ownProj_ok hownEv
        rcases hcell with ⟨hsuccT, -⟩ | ⟨ℓ, rc, m, b, rfl, hcl, -, hkeyB, hget⟩
        · exact absurd hsuccT hnsR
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
        obtain ⟨u₀, -, hu₀, -, -⟩ := before.owned.den y hyAvail
        have hvyOwn : ownedEnv.get? y = some (.loc ℓ) := by
          have hEq : u₀ = .loc ℓ := Option.some.inj ((sub y u₀ hu₀).symm.trans hySrc)
          rw [← hEq]; exact hu₀
        have hlb : LiveBack H H := LiveBack.refl H
        have hbnd' : Own.Plain.Bounded H.size v := by
          have hlt := Own.Proof.cell?_some hcl
          cases v with
          | lit _ | ctor0 _ | erased => trivial
          | loc ch =>
            have := (heap.arr.ordered ℓ rc m b hcl).2.2.2.2 ch (List.mem_of_getElem? hget)
            show ch < H.size; omega
        have hcompat : ArrValueCtorOk (arrTablesOf P pairs) v :=
          (heap.arr.compatible ℓ rc m b hcl).2 v (List.mem_of_getElem? hget)
        have hrepOk0 : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory)
            (((cellsL F P).cert.fn source.fn).var x) v :=
          cellsShape_proj_field_valRepOk before.shape hwf hallBoxed href hrhsOk hnsF hkey
            hyAvail hvyOwn hcl hkeyB hget
        have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses' mem')
            (((cellsL F P).cert.fn source.fn).var x) v :=
          ValRepOk_preserve heap.arr.ready heap.arr.ordered hss.kinds hlb.2 hrepOk0
            ⟨logical, hden⟩ hbnd'
        have hne : (F.known.natSucc == some c && i == 0) = false := by
          cases h : (F.known.natSucc == some c && i == 0)
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hnotSucc
        have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c i) = none := by
          simp only [Own.Plain.succProj, hne, Bool.false_eq_true, ↓reduceIte]
        have hc : Own.Plain.bindStep Γ x (.proj y c i) borrows uniqs F.ctors true = .ok Γ' := by
          have h := hb
          rw [Own.Plain.bindStepN_of_none hsp,
            Own.Plain.bindStep_duns_of_not_call (fun _ _ h => by cases h)] at h
          exact h
        have huok : ArrayUniq.UOk Γ'
            (ArrayUniq.stepUniqBind uniqVars x (.proj y c i) uniqs F.ctors) :=
          before.uok.bindStep
            (show Own.Plain.bindStep Γ x (.proj y c i) borrows uniqs F.ctors = .ok Γ' from hc)
            (fun z hu hi => (before.owned.uniqOk z hu).1 hi)
        have inv' := hss.inv
        rw [hext'] at inv'
        exact lib_bind_continue (r := .proj y c i) prog.libStopped next sourceLookup before
          continuation bodyScope ⟨fs, href, hcoK, henvK⟩ state typed huok
          (before.projNotIn.of_bindStep (r := .proj y c i) (nc := true)
            (projOf_none_of_fresh before.owned fresh).1 hc)
          (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
            rw [rset_bindStep (r := .proj y c i) (nc := true) hc] at hs; exact hs))
          havailSub heap.arr.ready heap.arr.ordered
          (CellsHeapState.of_slowHeap inv').1 hbnd' (fun _ => hcompat) hvalOk hrepOk reach hpriv
          (hss.history hlb.1) hlb hss.kinds
          (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
              exact trace)
          hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
          (fun block' hblock' => match tail with
            | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => FusedDoneCells.of_rest (by simp))
          (fun block' hblock' => match tail with
            | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => TestedWord.of_rest (by simp))
  · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

/-! ## Row 4: `.bind x (.prim (.word w op) args) k` -/

theorem lib_word_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {w : Src.Width} {op : Src.WordOp}
    {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.prim (.word w op) args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  have harr : ∀ aop, Lam.Prim.word w op ≠ .arr aop := fun _ h => by cases h
  rw [show Own.Plain.eraseCode (.bind x (.prim (.word w op) args) k) =
      .bind x (.prim (.word w op) args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_prim]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim (.word w op) args)
      (by simp [Fir.Rhs.isArrPrim, Lam.Prim.isArr]) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧
      Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.word w op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', v, H', owned', typed, hc, state, reach, hpriv, refs, -, heval, hden, vs, -,
    hvsSrc, -⟩ := lib_prim_model adm before fresh rfl evaluation
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨t, halloc, hfa⟩ := prog.leaf
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_prim P (layoutOf P) (cellsL F P) source.fn x harr args
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.fir (.prim (.word w op) args)) :: rest' })
    lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.prim (.word w op) args)) ∈ block.body := by
    rw [← hbody]; simp
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  obtain ⟨hnextCode, hvalOk⟩ := cellsShape_prim_bind before.shape hwf evaluation
  have hS := regShapes_var_of_instr adm sourceLookup lookup hb hi
  have hbox := wordBox_of_boxInstrOk (R := libTablesOf F P pairs slow)
    (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup block hb _ hi)
    hS hden hvalOk
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  have hep : Own.Plain.evalPrim (ownTables (libTablesOf F P pairs slow).base) H
      (.word w op) vs = .ok (v, H') := by
    have h := heval; rw [Own.Plain.evalRhs_prim_true _ _ _ rfl, hvsSrc] at h; exact h
  rcases cells_word_step (R := libTablesOf F P pairs slow) (W := cellsW F P)
      lookup cursor hfun before.frame.env supply hdefs himmT real halloc hfa
      (fun _ => arrBodyCtorOk_natBody P pairs) heval before.frame.bounded rfl
      (cells_hkeeps (pairs := pairs) (slow := slow)) hden hvalOk hbox inv callers with
    ⟨mem', addresses', bump', slots', lists', after, c, hdsts, trace, hcur, hss, henv⟩ | failed
  · have hlb : LiveBack H H' := by
      rcases evalPrim_cases hep with ⟨hH, -⟩ | ⟨n, -, hH, -⟩
      · rw [hH]; exact LiveBack.refl H
      · rw [hH]; exact LiveBack.of_alloc H .rc _
    have hbnd' : Own.Plain.Bounded H'.size v := by
      rcases evalPrim_cases hep with ⟨-, hnl⟩ | ⟨n, -, hH, hv⟩
      · cases v with
        | loc l => exact absurd rfl (hnl l)
        | lit _ | ctor0 _ | erased => trivial
      · subst hH hv
        show H.size < (H.alloc .rc (Own.natBody n)).2.size
        rw [Own.Proof.alloc_size]; omega
    have hepP : Own.Plain.evalPrim P.base.tables H (.word w op) vs = .ok (v, H') := by
      have h := hep
      rw [show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
        cellsTablesOf_base, arrTablesOf_ownTables] at h
      exact h
    have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (((cellsL F P).cert.fn source.fn).var x) v :=
      prim_valRepOk adm.noArrCtor hepP hden hvalOk
    have hbindStep : Own.Plain.bindStep Γ x (.prim (.word w op) args) borrows uniqs F.ctors true =
        .ok Γ' := by
      show Own.Plain.primStep Γ (Own.Plain.primSig F.ctors (.word w op) args.length true) x args =
        .ok Γ'
      rw [Own.Plain.primSig_of_not_arr _ rfl]; exact hc
    have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block' = none := by
      intro htail block' hblock'
      subst htail
      rw [blockLookup] at hblock'; cases hblock'
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
      subst hrest'; exact notFusable_of_word hbody
    have inv' := hss.inv
    rw [← holdRoots_bind (slotVals := slotVals) refs] at inv'
    exact lib_bind_continue (r := .prim (.word w op) args) prog.libStopped next sourceLookup before
      continuation bodyScope hnextCode state typed (uok_prim_true harr hc before.uok)
      (before.projNotIn.of_bindStep (r := .prim (.word w op) args) (nc := true)
        (projOf_none_of_fresh before.owned fresh).1 hbindStep)
      (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
        rw [rset_bindStep (r := .prim (.word w op) args) (nc := true) hbindStep] at hs; exact hs))
      (primStep_lamSig_avail_sub hc) heap.arr.ready heap.arr.ordered
      (CellsHeapState.of_slowHeap inv').1 hbnd'
      (fun _ => arrValueCtorOk_of_evalRhs_word heval) hvalOk hrepOk reach hpriv
      (hss.history hlb.1) hlb hss.kinds
      (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
          exact trace)
      hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
      (fun block' hblock' => match tail with
        | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
        | _ :: _ => FusedDoneCells.of_rest (by simp))
      (fun block' hblock' => match tail with
        | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
        | _ :: _ => TestedWord.of_rest (by simp))
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped
      (by rw [hinit]; exact failed))

/-! ## Row 5: `.bind x (.prim op args) k` (`Nat` primitive) -/

theorem lib_prim_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg}
    (hword : ∀ w wop, op ≠ .word w wop) (harr : ∀ aop, op ≠ .arr aop) {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  have notArr : op.isArr = false := by
    cases op <;> first | rfl | exact absurd rfl (harr _)
  have hop : Rt.NatCells.isNatPrim op = true := by
    cases op <;> first | rfl | exact absurd rfl (harr _) | exact absurd rfl (hword _ _)
  have hproc : NatCells.procPrim op = false := by
    cases before.primOk with | bind hp _ => exact hp
  have hpow : op ≠ .natPow := by rintro rfl; simp [NatCells.procPrim] at hproc
  have hgcd : op ≠ .natGcd := by rintro rfl; simp [NatCells.procPrim] at hproc
  rw [show Own.Plain.eraseCode (.bind x (.prim op args) k) =
      .bind x (.prim op args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_prim]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args)
      (by simpa [Fir.Rhs.isArrPrim] using notArr) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', v, H', owned', typed, hc, state, reach, hpriv, refs, havail, heval, hden, vs, -,
    hvsSrc, -⟩ := lib_prim_model adm before fresh notArr evaluation
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨t, halloc, hfa⟩ := prog.leaf
  have hT : BoolsOk (cellsTablesOf F P pairs slow).base := by
    rw [cellsTablesOf_base]; exact arrTablesOf_boolsOk P pairs
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_prim P (layoutOf P) (cellsL F P) source.fn x harr args
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at (source := { source with rest := .bind x (.fir (.prim op args)) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.prim op args)) ∈ block.body := by rw [← hbody]; simp
  have hlastR : tail = [] → rest' = [] := by
    intro htail; subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    exact hrest'.symm
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  obtain ⟨hnextCode, hvalOk⟩ := cellsShape_prim_bind before.shape hwf evaluation
  have hopd := before.operand_opd havail
  have htag64 := cells_htag64_tagged
    (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup block hb _ hi) hop
    adm.funsInv sourceLookup hopd
  have hb64 := cells_hb64 (pairs := pairs) (slow := slow)
    (fun y _ => adm.regBoundOk source.fn y) hopd
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  have hep : Own.Plain.evalPrim (ownTables (libTablesOf F P pairs slow).base) H op vs =
      .ok (v, H') := by
    have h := heval; rw [Own.Plain.evalRhs_prim_true _ _ _ notArr, hvsSrc] at h; exact h
  have hlibFn : cellsLib (cellsTablesOf F P pairs slow) P.base.size source.fn = true :=
    cellsLib_true_of_lib hrange before.inLib
  rcases CellsCursor.step_prim_lib (R0 := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (source := { source with rest := .bind x (.fir (.prim op args)) :: rest' })
      prog.libStopped hlibFn lookup cursor hfun (before.frame.env.withRest _) supply hdefs himmT rfl
      hop hpow hgcd real hT (fun _ hm => arrBodyCtorOk_natBody P pairs hm) hfa halloc heval
      before.frame.bounded htag64 (cells_hcmpx hop heval hden hvalOk) hb64
      (cells_hkeeps (pairs := pairs) (slow := slow)) hden hvalOk inv callers with
    ⟨mem', addresses', bump', slots', lists', after, c, hdsts, trace, hcur, hss, henv, hft⟩ |
    failed
  · have hlb : LiveBack H H' := by
      rcases evalPrim_cases hep with ⟨hH, -⟩ | ⟨n, -, hH, -⟩
      · rw [hH]; exact LiveBack.refl H
      · rw [hH]; exact LiveBack.of_alloc H .rc _
    have hbnd' : Own.Plain.Bounded H'.size v := by
      rcases evalPrim_cases hep with ⟨-, hnl⟩ | ⟨n, -, hH, hv⟩
      · cases v with
        | loc l => exact absurd rfl (hnl l)
        | lit _ | ctor0 _ | erased => trivial
      · subst hH hv
        show H.size < (H.alloc .rc (Own.natBody n)).2.size
        rw [Own.Proof.alloc_size]; omega
    have hcompat : ¬ Rt.Proof.Fused (libTablesOf F P pairs slow).base function x →
        ArrValueCtorOk (arrTablesOf P pairs) v := fun hlive => by
      have hep' : Own.Plain.evalPrim (ownTables (arrTablesOf P pairs)) H op vs = .ok (v, H') := by
        rw [← cellsTablesOf_base F P pairs slow]; exact hep
      exact arrValueCtorOk_of_evalPrim_nat (arrTablesOf_boolsOk P pairs) hop
        (fun hc' => by
          rw [← cellsTablesOf_base F P pairs slow]
          exact CellsCursor.prim_bools (R := libTablesOf F P pairs slow)
            (source := { source with rest := .bind x (.fir (.prim op args)) :: rest' })
            lookup cursor rfl hop heval hlive hc') hep'
    have hepP : Own.Plain.evalPrim P.base.tables H op vs = .ok (v, H') := by
      have h := hep
      rw [show (libTablesOf F P pairs slow).base = (cellsTablesOf F P pairs slow).base from rfl,
        cellsTablesOf_base, arrTablesOf_ownTables] at h
      exact h
    have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (((cellsL F P).cert.fn source.fn).var x) v :=
      prim_valRepOk adm.noArrCtor hepP hden hvalOk
    have hbindStep : Own.Plain.bindStep Γ x (.prim op args) borrows uniqs F.ctors true =
        .ok Γ' := by
      show Own.Plain.primStep Γ (Own.Plain.primSig F.ctors op args.length true) x args = .ok Γ'
      rw [Own.Plain.primSig_of_not_arr _ notArr]; exact hc
    have inv' := hss.inv
    rw [← holdRoots_bind (slotVals := slotVals) refs] at inv'
    exact lib_bind_continue (r := .prim op args) prog.libStopped next sourceLookup before
      continuation bodyScope hnextCode state typed (uok_prim_true harr hc before.uok)
      (before.projNotIn.of_bindStep (r := .prim op args) (nc := true)
        (projOf_none_of_fresh before.owned fresh).1 hbindStep)
      (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
        rw [rset_bindStep (r := .prim op args) (nc := true) hbindStep] at hs; exact hs))
      (primStep_lamSig_avail_sub hc) heap.arr.ready heap.arr.ordered
      (CellsHeapState.of_slowHeap inv').1 hbnd' hcompat hvalOk hrepOk reach hpriv
      (hss.history hlb.1) hlb hss.kinds
      (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
          exact trace)
      hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
      (fun block' hblock' => FusedDoneCells.of_rest_imp (hft block' hblock').1 hlastR)
      (fun block' hblock' => TestedWord.of_rest_imp (hft block' hblock').2 hlastR)
  · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

/-! ## Row 6: `.bind x (.prim (.arr op) args) k` -/

private theorem lib_evalArr_trap_ne_replicate {H : Own.Heap true} {op : Src.ArrOp}
    {vs : List Own.RVal} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (htrap : Own.Plain.evalArr H op vs lc = .trap) : op ≠ .replicate := by
  have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
    intro α o; cases o <;> simp [Sem.Result.ofOption]
  intro hrep; subst hrep
  unfold Own.Plain.evalArr at htrap
  cases hop : Src.ArrOp.replicate.eval (Own.pmodel H lc) (vs.map .val) with
  | trap => exact absurd (Src.ArrOp.eval_trap hop) (by decide)
  | stuck | timeout | resource _ => simp [hop] at htrap
  | ok pv =>
    simp only [hop] at htrap
    cases pv with
    | val u => exact hofOpt htrap
    | arr ps =>
      cases hp : Own.Plain.pvals ps with
      | none => simp [hp] at htrap
      | some us =>
        simp only [hp, Own.Plain.placeArr] at htrap
        cases us with
        | nil => exact hofOpt htrap
        | cons u us' =>
          simp only [Own.Plain.inPlace, Own.Plain.placeCopy] at htrap
          cases hinc : Own.Plain.incList H (u :: us') with
          | none => simp [hinc] at htrap
          | some _ => simp only [hinc] at htrap; exact hofOpt htrap
    | list ps =>
      cases lc with
      | none => simp at htrap
      | some pair =>
        cases hp : Own.Plain.pvals ps with
        | none => simp [hp] at htrap
        | some us =>
          simp only [hp] at htrap
          cases ha : Own.Plain.allocList pair.1 pair.2 H us with
          | none => simp [ha] at htrap
          | some _ => simp only [ha] at htrap; exact hofOpt htrap

private theorem lib_hc0_satVals {H : Own.Heap true} {ws : List (Option Src.Width)}
    {sats : List Bool} {vs : List Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0) :
    ∀ v ∈ satVals H ws sats vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
  intro v hv c hvc hck
  rcases mem_satVals hv with h | ⟨_, rfl⟩
  · exact hc0 v h c hvc hck
  · cases hvc

private theorem lib_hdup_satVals {H : Own.Heap true} {ws : List (Option Src.Width)}
    {sats : List Bool} {vs : List Own.RVal}
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) :
    ∀ v ∈ satVals H ws sats vs, Own.Rc.CanDup H v := by
  intro v hv
  rcases mem_satVals hv with h | ⟨_, rfl⟩
  · exact hdup v h
  · trivial

private theorem lib_hbnd_satVals {H : Own.Heap true} {ws : List (Option Src.Width)}
    {sats : List Bool} {vs : List Own.RVal}
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v) :
    ∀ v ∈ satVals H ws sats vs, Own.Plain.Bounded H.size v := by
  intro v hv
  rcases mem_satVals hv with h | ⟨_, rfl⟩
  · exact hbnd v h
  · trivial

private theorem lib_huniqA_satVals {H : Own.Heap true} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal} {p1 p2 : Bool}
    (h1 : p1 = true → op = .set) (h2 : p2 = true → op = .push)
    (huniqA : p1 = true ∨ p2 = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b)) :
    p1 = true ∨ p2 = true →
      ∀ a rest l, satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs = a :: rest →
        a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
  intro hp a rest l hsat hal
  have hheadFalse : (arrSatParams k op).headD false = false := by
    rcases hp with h | h
    · rw [h1 h]; cases k <;> rfl
    · rw [h2 h]; cases k <;> rfl
  cases vs with
  | nil => simp [satVals] at hsat
  | cons v0 vs' =>
    simp only [satVals, hheadFalse, satVal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.cons.injEq] at hsat
    obtain ⟨rfl, -⟩ := hsat
    exact huniqA hp v0 vs' l rfl hal

private theorem lib_hkInL_satVals {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {k : ElemKind} {op : Src.ArrOp} {vs : List Own.RVal}
    (hkInL : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs →
      LiveArrKind addresses mem l (.packed .w64)) :
    op = .ofLimbs → ∀ l, Own.RVal.loc l ∈
        satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs →
      LiveArrKind addresses mem l (.packed .w64) := by
  intro hol l hmem
  rcases mem_satVals hmem with h | ⟨_, h⟩
  · exact hkInL hol l h
  · cases h

private theorem lib_hbelow_satVals {H : Own.Heap true} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal}
    (hbelow : op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    op = .toList → k = .packed .w64 →
      ∀ a qs, satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs = [a] →
        a.asArr H = some qs → ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n) := by
  intro hop hk a qs hsat has
  subst hop hk
  rw [show arrSatParams (.packed .w64) .toList = [] from rfl, satVals_nil_sats] at hsat
  exact hbelow rfl rfl a qs hsat has

private theorem lib_arrPrim_call_trap_sat {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Lir.Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op)
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .trap) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ArrTrapOutcome lp callee entryEnv mem context := by
  have hne : op ≠ .replicate := lib_evalArr_trap_ne_replicate hev
  have hevSat : Own.Plain.evalArr H op
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) lc = .trap := by
    rw [evalArr_satVals hne (fun _ _ _ ha => asArr_length_lt_natCellMin ready ha)]
    exact hev
  exact arrPrim_call_trap hrun hwrap hll hlc hcid hsup htoListPin ready ordered
    (lib_hc0_satVals hc0) (fun k' => by rw [consumedVals_satVals]; exact hcons k')
    (lib_hdup_satVals hdup) (lib_hbnd_satVals hbnd) hargs
    ((arrInputsKindOk_satVals H lc addresses mem _ op vs).mpr hkIn)
    (lib_huniqA_satVals (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
      (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1) huniqA)
    hevSat

private theorem lib_arrPrim_call_ok_sat {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    (hofl : lp.funcs[ArrayNative.ofLimbsId l]? =
      some (wrapOfLimbs ((ArrayNative.staticFns l).forKind (.packed .w64))))
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Lir.Word} {res : Own.RVal}
    (hfit : ∀ (i : Nat) sw v,
      (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op).getD i none =
        some sw →
      vs[i]? = some v → ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size))
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op)
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (hkInL : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64))
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .ok (res, H'))
    (hbelow : op = .toList → ArrayNative.arrOpKind L f x op args true = .packed .w64 →
      ∀ a qs, vs = [a] → a.asArr H = some qs → ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcomeOk lp callee entryEnv mem context
        (ArrPrimRet (ArrayNative.arrOpKind L f x op args true) op H H' res addresses
          (arrNextExternal ext op vs res) context base limit mem slots) := by
  have callAtSat : Own.Plain.evalArr H op
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) lc = .ok (res, H') →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ProcOutcomeOk lp callee entryEnv mem context
          (ArrPrimRet (ArrayNative.arrOpKind L f x op args true) op H H' res addresses
            (arrNextExternal ext op vs res) context base limit mem slots) := by
    intro hevSat
    obtain ⟨wObj, entryEnv, hfn, hbind, hout⟩ := arrPrim_call_ok hrun hwrap hll hlc hofl hcid hsup
      htoListPin ready ordered (lib_hc0_satVals hc0)
      (fun k' => by rw [consumedVals_satVals]; exact hcons k')
      (lib_hdup_satVals hdup) (lib_hbnd_satVals hbnd) hargs
      ((arrInputsKindOk_satVals H lc addresses mem _ op vs).mpr hkIn)
      (lib_hkInL_satVals hkInL)
      (lib_huniqA_satVals (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
        (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1) huniqA)
      hevSat (lib_hbelow_satVals hbelow)
    rw [arrNextExternal_satVals] at hout
    exact ⟨wObj, entryEnv, hfn, hbind, hout⟩
  by_cases hrep : op = .replicate
  · subst hrep
    cases hk : ArrayNative.arrOpKind L f x .replicate args true with
    | boxed =>
      rw [← hk]
      refine callAtSat ?_
      rw [hk, show arrSatParams .boxed .replicate = [] from rfl, satVals_nil_sats]
      exact hev
    | packed pw =>
      have hargs' := hargs
      rw [hk] at hargs'
      rcases vs with _ | ⟨vn, _ | ⟨ve, _ | ⟨_, _⟩⟩⟩
      · simp [arrOpParamWidths, satVals] at hargs'; cases hargs'
      · simp [arrOpParamWidths, satVals] at hargs'; cases hargs' with | cons _ h => cases h
      · obtain ⟨n, hn, -⟩ := hfit 0 .w64 vn
          (by rw [hk]; simp [arrExpectedParamWidths, arrOpParamWidths, ArrayNative.x86ToSrcWidth])
          rfl
        by_cases hlt : n < 2 ^ 64
        · rw [← hk]
          refine callAtSat ?_
          rw [hk, evalArr_satVals_replicate_lt hn hlt]
          exact hev
        · have hmin : min n (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
          have hsat : satVals H (arrExpectedParamWidths (.packed pw) .replicate)
              (arrSatParams (.packed pw) .replicate) [vn, ve] =
              [.lit (.nat (2 ^ 64 - 1)), ve] := by
            simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
              ArrayNative.x86ToSrcWidth, hn, hmin]
          rw [hsat] at hargs'
          cases hargs' with
          | cons h0 hrest =>
            cases hrest with
            | cons _ hnil =>
              cases hnil
              obtain ⟨m, hm, -, rfl⟩ := h0
              simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
              rw [← hm]
              obtain ⟨fn, wf, entryEnv, hwid, hfn, hbind, hout⟩ :=
                arrCallOutcomeK_replicate_big hwrap ready (pw := pw) (H' := H')
                  (external' := arrNextExternal ext .replicate [vn, ve] res) (res := res)
                  (vs := [vn, ve])
              have hcid' : ArrayNative.arrStaticOpId l (.packed pw) .replicate true =
                  some callee := by
                have h1 : (Src.ArrOp.replicate == Src.ArrOp.set) = false := rfl
                have h2 : (Src.ArrOp.replicate == Src.ArrOp.push) = false := rfl
                simpa only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk] using hcid
              have hfnEq : fn = callee := Option.some.inj (hwid.symm.trans hcid')
              subst hfnEq
              exact ⟨wf, entryEnv, hfn, hbind, ProcOutcomeOk.of_arrCall hout (fun h => by cases h)⟩
      · simp [arrOpParamWidths, satVals] at hargs'
        cases hargs' with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  · refine callAtSat ?_
    rw [evalArr_satVals hrep (fun _ _ _ ha => asArr_length_lt_natCellMin ready ha)]
    exact hev

theorem lib_arrPrim_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {op : Src.ArrOp} {args : List Fir.Arg}
    {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.prim (.arr op) args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.bind x (.prim (.arr op) args) k) =
      .bind x (.prim (.arr op) args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_prim]
  have scope : x ∉ live ∧
      Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.arr op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have htables := generate_tables (checkScopedProgramN_generate adm.scopedProgram)
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  let lc := Fir.listCtors F.ctors F.known
  have hlcEq : Fir.listCtors P.base.ctors P.base.known = lc := by rw [hctorsEq, hknownEq]
  have hlcCtorOk : ∀ nilC consC, lc = some (nilC, consC) →
      (CtorOk (arrTablesOf P pairs) nilC ∧ nilC.fieldless = true) ∧
      (CtorOk (arrTablesOf P pairs) consC ∧ consC.fieldless = false) := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := adm.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm; exact hlm
    obtain ⟨n', c', hlc', _, hnilOk, hconsOk⟩ := listLayoutMatches_spec (pairs := pairs)
      adm.listLayoutOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact ⟨hnilOk, hconsOk⟩
  have htoListPin : op = .toList → lc.isSome = true := by
    intro hopEq; subst hopEq
    have hhasTL : F.hasToList = true := by
      cases htl : F.hasToList with
      | true => rfl
      | false =>
        exact absurd rfl (rhs_isToListPrim_ne (code_hasToList_bind (before.noToList htl)).1)
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := adm.listMatch
      simp only [hhasTL, Bool.not_true, Bool.false_and, Bool.false_or] at hlm; exact hlm
    obtain ⟨nilC, consC, hlc', _, _, _⟩ := listLayoutMatches_spec (pairs := pairs)
      adm.listLayoutOk hm
    rw [hlcEq] at hlc'; simp [hlc']
  obtain ⟨llW, hllW, hlcMatch, hwrapOk⟩ := prog.wrappers
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  change Own.Plain.primStep Γ (Own.Plain.primSig F.ctors (.arr op) args.length true) x args =
    .ok Γ' at hbind
  obtain ⟨Γ₁, hneed, htake, _, _⟩ := Own.Plain.primStep_ok hbind
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := Own.Plain.needArgs_sem before.owned.den havail
  obtain ⟨owned₁, _, hs₁, _⟩ := Own.Plain.takeConsumed_vals before.owned.takeInv hvs htake
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hframeArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub sub hvs
  obtain ⟨origFd, origB, horigF, horigB, horigI⟩ := at_bind_base_mem before.layout
  simp only [Own.immRhs] at horigI
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  cases hci : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      (.bind x (.fir (.prim (.arr op) args))) (arrUniqSetsOf F bodies borrows uniqs true)
      true true with
  | error e => simp [List.mapM_cons, hci, bind, Except.bind] at hmap
  | ok cinst =>
  obtain ⟨callee, hcidL, harity, rfl⟩ := cellsConsume_arrPrim hci
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true) hci hmap
  subst hcrest
  have hcid : (if op == .set && (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x
      then some (ArrayUniq.setUniqId (layoutOf P)
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true))
      else if op == .push && ArrayNative.staticPush (cellsArrL F)
          (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args then
        ArrayNative.pushUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true)
      else ArrayNative.arrStaticOpId (layoutOf P)
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op true) = some callee := by
    rwa [arrOpKind_cellsL, staticPush_cellsL] at hcidL
  have hcalleeGe := cellsArrPrim_callee_ge F P hcid
  have habi := cellsArrPrim_abi_expected F P pairs slow hcid
  have hsatP := cellsArrPrim_satParams F P pairs slow hcid
  have hsup : op ≠ .ofLimbs →
      routeArrOp (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op = true :=
    cells_routeArrOp hcid
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at
      (source := { source with rest := .bind x (.fir (.call callee args)) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.call callee args)) ∈ block.body := by rw [← hbody]; simp
  have hlast : tail = [] → pre ++ [Cfg.Instr.bind x (.fir (.call callee args))] = block.body := by
    intro htail; subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'; exact hbody
  have hlenVs : vs.length =
      (arrOpParamWidths (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true)
        op).length := by
    have hlv := Own.evalArgs_length source.env hframeArgs
    cases ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true <;> cases op <;>
      simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
  have hliveArgs : ∀ arg ∈ args,
      Rt.Proof.LiveArg (Rt.Proof.Fused (libTablesOf F P pairs slow).base function) arg :=
    liveArgs_of (Rt.Proof.instr_live blockLookup hbody)
  have hvsOk : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v :=
    before.frame.compatible.args hliveArgs hframeArgs
  have hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
    intro v hv c hvc hck
    have hok := hvsOk v hv
    rw [hvc] at hok
    rcases hok with ⟨hof, _⟩ | hEq
    · exfalso
      have htab := hof.table
      rw [arrTablesOf_ctors] at htab
      unfold Fir.CtorInfo.ofKey at htab; rw [hck] at htab
      cases hf : P.base.ctors.find? (·.key == .arr) with
      | none => simp [hf] at htab
      | some c' =>
        have hany : P.base.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        have hna := adm.noArrCtor; simp [hany] at hna
    · exact hEq
  have hconsBound : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      Own.Rc.holdRoots external (roots ++ slotVals) k' := fun k' => by
    have := hs₁ k'
    rw [show (Own.Plain.primSig F.ctors (.arr op) args.length true).args =
        (Own.Plain.arrSig op).args from rfl] at this
    simp only [Own.Rc.holdRoots, Own.Rc.refsIn_append] at this ⊢; omega
  have hdup : ∀ v ∈ vs, Own.Rc.CanDup H v := by
    intro v hv
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨w, -, hden⟩ := hds.get hi'
    exact canDup_of_den_unified heap.arr.ready hden
  have hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v :=
    arr_evalArgs_bounded before.frame.bounded hframeArgs
  have huniqA :
      (op == .set && (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x) = true ∨
      (op == .push && ArrayNative.staticPush (cellsArrL F)
          (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
    rintro (hu | hp) a rest l hvsEq haEq
    · have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
      have hisU : (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x = true := by
        simp only [Bool.and_eq_true] at hu; exact hu.2
      subst hopS
      cases args with
      | nil => simp [Own.evalArgs] at hvs; subst hvs; cases hvsEq
      | cons aArg restArgs =>
        cases ha0 : Own.evalArg ownedEnv aArg with
        | none => simp [Own.evalArgs, ha0] at hvs
        | some v0 =>
          cases hvr : Own.evalArgs ownedEnv restArgs with
          | none => simp [Own.evalArgs, ha0, hvr] at hvs
          | some vsr =>
            simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
            rw [← hvs, List.cons.injEq] at hvsEq; obtain ⟨rfl, rfl⟩ := hvsEq
            cases aArg with
            | lit _ | erased => simp [Own.evalArg] at ha0; rw [← ha0] at haEq; cases haEq
            | var arr =>
              have hgetT : ((arrUniqSetsOf F bodies borrows uniqs true).getD source.fn .leaf).get?
                  x = some true := by
                simpa [ArrayUniq.ProgramUniqSets.isUniqSet, Option.getD] using
                  (by cases hg : ((arrUniqSetsOf F bodies borrows uniqs true).getD source.fn
                          .leaf).get? x with
                      | none => simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU
                      | some b =>
                        cases b <;> simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU ⊢)
              have hcont := before.uniqSetsOk.1 arr restArgs rfl hgetT
              rcases before.uok arr hcont with himm | huniq
              · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
                have : v' = .loc l :=
                  Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this; exact absurd rfl (himmV l)
              · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
                have : v' = .loc l :=
                  Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this
                obtain ⟨b, hcb, _, _, _⟩ := hvu; exact ⟨b, hcb⟩
    · have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
      have hsp : ArrayNative.staticPush (cellsArrL F) (arrUniqSetsOf F bodies borrows uniqs true)
          source.fn x args = true := by simp only [Bool.and_eq_true] at hp; exact hp.2
      subst hopP
      obtain ⟨arr, restArgs, pw, hargsEq, hisD, -⟩ := ArrayNative.staticPush_packed hsp
      subst hargsEq
      cases ha0 : Own.evalArg ownedEnv (.var arr) with
      | none => simp [Own.evalArgs, ha0] at hvs
      | some v0 =>
        cases hvr : Own.evalArgs ownedEnv restArgs with
        | none => simp [Own.evalArgs, ha0, hvr] at hvs
        | some vsr =>
          simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
          rw [← hvs, List.cons.injEq] at hvsEq; obtain ⟨rfl, rfl⟩ := hvsEq
          have hgetT := DropUniq.isUniqDec_get? hisD
          rcases DropUniq.UniqDecsOkSome.classifiedPush before.uniqDecsOk before.uok hgetT with
            himm | huniq
          · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
            have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
            subst this; exact absurd rfl (himmV l)
          · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
            have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
            subst this
            obtain ⟨b, hcb, _, _, _⟩ := hvu; exact ⟨b, hcb⟩
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hprimShape := before.shape.toPrim
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  obtain ⟨hrhsOk, hkOk⟩ := codeOk_bind_arr_inv hcodeOk
  have harrC := hprimShape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hstore : WordDefs.packedStoreOk F (cellsArrL F) (cellsW F P) source.fn x op args = true :=
    adm.packedStores source.fn origFd horigF origB horigB _ horigI x op args rfl
  have hkeepF : ∀ y, (libTablesOf F P pairs slow).varWidth source.fn y = some .w64 →
      NatCells.keepsRaw .w64 (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y h =>
    facts.keepsVar source.fn y .w64
      ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → ws[i]? = some w →
      Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc
        (((cellsArrL F).cert.fn source.fn).var y) w := fun i y w ha hw =>
    hprimShape.envOk y w (firEvalArgs_get hws ha hw)
  have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
      (arrExpectedParamWidths (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op)
      args := by
    have hbox := (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup
      block hb _ hi).1
    simpa only [habi.1] using hbox
  have hwlOwned : ∀ y v, (cellsW F P).mem source.fn y = true → ownedEnv.get? y = some v →
      NatCells.WordLits.IsWord v := fun y v hm hv => before.frame.env.wl y v hm (sub y v hv)
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  rcases Own.Plain.arr_step before.owned fresh hbind with
    hstuck | ⟨hfirTrap, hownTrap⟩ | ⟨logical, res, H', owned', hfirOk, hownOk, st', hreach, hpriv⟩
  · rw [hstuck]; trivial
  · rw [hfirTrap]; simp only [Sem.Result.bind]
    have hevalTrap : Own.Plain.evalArr H op vs lc = .trap := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownTrap
    have hneStuck := evalArr_nonStuck_opEval (.inl hevalTrap)
    have hfitN := arr_prim_fitArgsN (natCells := true) hprimShape.envOk harrC.1 hvs hws hds rfl
      hneStuck
    have helemN := arrPrim_elemFit hprimShape.envOk harrC.1 hstore hvs hws hds hwlOwned
    have hkIn : ArrInputsKindOk H lc addresses memory
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op vs :=
      arr_prim_inputsKindOkN (natCells := true) heap.arr.ready heap.arr.ordered hparts
        hprimShape havail hvs hws hds hneStuck
        (arrPrim_hofList adm heap.arr.ready horigF horigB horigI hprimShape havail hvs hws hds
          hc0 harity hneStuck)
    rcases cells_arrPrim_step_trap (R := libTablesOf F P pairs slow) (W := cellsW F P)
        (cert := (cellsArrL F).cert) (σf := ((cellsArrL F).cert.fn source.fn).var)
        lookup cursor (isElidedRcCall_libraryTables _ _ _ _) before.frame.env supply hdefs himmT
        real hframeArgs hds hlenVs habi.1
        hsatP hfitN helemN hkeepF hvar htag inv
        (fun {mem₁ bump₁ slots₁ lists₁ words} hargsRel hstep => by
          have hkIn₁ := arrInputsKindOk_preserve hds hstep.kinds hkIn
          exact lib_arrPrim_call_trap_sat prog.runtime hwrapOk hllW hlcMatch hcid hsup htoListPin
            hstep.inv.ready heap.arr.ordered hc0 hconsBound hdup hbnd hargsRel hkIn₁ huniqA
            hevalTrap) callers with
      ⟨c, final, hstar, htrap⟩ | failed
    · exact .inl ⟨c, final, Star.libStopped prog.libStopped (by rw [hinit]; exact hstar),
        by rw [step_libStopped prog.libStopped, htrap]; split <;> rfl⟩
    · exact .inr (FailsHeap.libStopped prog.libStopped (by rw [hinit]; exact failed))
  · rw [hfirOk, Sem.Result.bind_ok]
    have hevalOk : Own.Plain.evalArr H op vs lc = .ok (res, H') := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownOk
    have hnoArrF : !F.ctors.any (·.key == .arr) = true := by
      rw [← hctorsEq]; simpa using adm.noArrCtor
    have hneStuck := evalArr_nonStuck_opEval (.inr ⟨(res, H'), hevalOk⟩)
    have hfitN := arr_prim_fitArgsN (natCells := true) hprimShape.envOk harrC.1 hvs hws hds rfl
      hneStuck
    have helemN := arrPrim_elemFit hprimShape.envOk harrC.1 hstore hvs hws hds hwlOwned
    have hkIn : ArrInputsKindOk H lc addresses memory
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op vs :=
      arr_prim_inputsKindOkN (natCells := true) heap.arr.ready heap.arr.ordered hparts
        hprimShape havail hvs hws hds hneStuck
        (arrPrim_hofList adm heap.arr.ready horigF horigB horigI hprimShape havail hvs hws hds
          hc0 harity hneStuck)
    have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
    have hvalOkFs : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var x) logical :=
      Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk hfirOk
    have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (((cellsL F P).cert.fn source.fn).var x) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ _ (href.var_le x) hvalOkFs
    have hvalOkA : Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc
        (((cellsArrL F).cert.fn source.fn).var x) logical := by
      simpa only [cellsL_cert] using hvalOk
    have hdenRes : Own.Proof.Den H' res logical := by
      obtain ⟨v', w', hv', hw', hd⟩ := st'.den x (arrPrim_avail_self hbind)
      have : v' = res := Option.some.inj (hv'.symm.trans (Src.NatMap.get?_insert_self ..))
      have : w' = logical := Option.some.inj (hw'.symm.trans (Src.NatMap.get?_insert_self ..))
      subst_vars; exact hd
    have hwordRes : (cellsW F P).mem source.fn x = true → NatCells.WordLits.IsWord res :=
      arrPrim_wordRes adm facts hrange lookup hb hi hcalleeGe habi.2 heap.arr.ready heap.packed
        hkIn hevalOk
    have hxKeeps : ∀ sw, (libTablesOf F P pairs slow).varWidth source.fn x = some sw →
        NatCells.keepsRaw sw (((cellsArrL F).cert.fn source.fn).var x)
          ((cellsW F P).mem source.fn x) = true := fun sw h =>
      facts.keepsVar source.fn x sw
        ((cellsTablesOf_varWidth F P pairs slow source.fn x).symm.trans h)
    have hget : (libTablesOf F P pairs slow).varWidth source.fn x = none →
        (libTablesOf F P pairs slow).retWidth callee = some .w64 →
        (((cellsArrL F).cert.fn source.fn).var x).le (.natLt (2 ^ 63)) = true := by
      intro hxN hg64
      rw [← cellsL_cert F P]
      exact adm.getFit source.fn x callee args function block lookup hb hi hg64 hxN
    have htoListSh := arrPrim_toListShape adm horigF horigB horigI before.shape.envOk hvs hws hds
    let Post := fun (mem₁ : X86.Memory) (_ : Lir.Word) (slots₁ : List Slot)
        (_ : Nat → List Lir.Word) (resW : Lir.Word) (mem' : X86.Memory)
        (addresses' : AddressMap) =>
      ArrPrimPost (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op H H' res
        addresses (arrNextExternal (Own.Rc.holdRoots external (roots ++ slotVals)) op vs res)
        context base limit mem₁ slots₁ resW mem' addresses'
    rcases cells_arrPrim_step (R := libTablesOf F P pairs slow) (W := cellsW F P)
        (cert := (cellsArrL F).cert) (σf := ((cellsArrL F).cert.fn source.fn).var)
        lookup cursor (isElidedRcCall_libraryTables _ _ _ _) before.frame.env supply hdefs himmT
        real hframeArgs hds hlenVs habi.1
        hsatP habi.2 hfitN helemN hkeepF hvar htag inv hdenRes hxKeeps hvalOkA hwordRes
        (fun {addresses' resW} hslot hsize => by
          have hcal : callee = ArrayNative.arrOpWrapperId (layoutOf P) 2 :=
            (Option.some.inj hsize).symm
          have hopSize : op = .size := by
            have hcid' : (if op == .set &&
                (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x then
                some (ArrayUniq.setUniqId (layoutOf P)
                  (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true))
              else if op == .push && ArrayNative.staticPush (cellsArrL F)
                  (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args then
                ArrayNative.pushUniqId (layoutOf P)
                  (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true)
              else ArrayNative.arrStaticOpId (layoutOf P)
                  (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op true) =
                some (ArrayNative.arrOpWrapperId (layoutOf P) 2) := hcal ▸ hcid
            generalize hk : ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true = k at hcid'
            by_cases hu : (op == .set &&
                (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x) = true
            · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid'
              cases k with
              | boxed =>
                simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex,
                  ArrayNative.arrOpWrapperId, ArrayNative.arrBase, Lir.FunId] at hcid'; omega
              | packed pw =>
                cases pw <;> simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase,
                  ArrayUniq.elemKindIndex, ArrayNative.arrOpWrapperId,
                  ArrayNative.arrBase, Lir.FunId] at hcid' <;> omega
            simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid'
            by_cases hp : (op == .push && ArrayNative.staticPush (cellsArrL F)
                (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args) = true
            · simp only [hp, ↓reduceIte] at hcid'
              cases k with
              | boxed => simp [ArrayNative.pushUniqId] at hcid'
              | packed pw =>
                cases pw <;> simp [ArrayNative.pushUniqId, ArrayNative.pushUniqWrapId,
                  ArrayNative.packedKindIndex, ArrayNative.arrOpWrapperId,
                  ArrayNative.arrBase] at hcid' <;> omega
            simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid'
            cases k with
            | boxed =>
              cases op <;> simp [ArrayNative.arrStaticOpId, arrOpIndex,
                ArrayNative.arrOpWrapperId, ArrayNative.arrBase] at hcid' <;> first | rfl | omega
            | packed pw =>
              cases op <;> first
              | rfl
              | (cases pw <;> simp [ArrayNative.arrStaticOpId, packedOpIndex,
                  ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
                  ArrayNative.packedKindIndex, ArrayNative.arrOpWrapperId,
                  ArrayNative.toLimbsId, ArrayNative.ofLimbsId,
                  ArrayNative.arrBase] at hcid' <;> omega)
          subst hopSize
          have hretN : (libTablesOf F P pairs slow).retWidth callee = none := by
            change (cellsTablesOf F P pairs slow).retWidth callee = none
            rw [habi.2]
            cases ArrayNative.arrOpKind (cellsArrL F) source.fn x .size args true <;> rfl
          rw [hretN] at hslot
          have hresLit : ∃ n, res = .lit (.nat n) := by
            unfold Own.Plain.evalArr at hevalOk
            cases hvsE : vs with
            | nil => simp [hvsE, Src.ArrOp.eval] at hevalOk
            | cons a rest =>
              cases rest with
              | cons _ _ => simp [hvsE, Src.ArrOp.eval] at hevalOk
              | nil =>
                simp only [hvsE, List.map_cons, List.map_nil, Src.ArrOp.eval, Own.pmodel,
                  Own.PVal.asArr] at hevalOk
                cases hasA : a.asArr H with
                | none => simp [hasA] at hevalOk
                | some es =>
                  simp only [hasA, Own.Plain.arrSig, Own.Plain.consumedVals, Own.Rc.dropAll,
                    Option.map_some, Own.Plain.placeVal, Sem.Result.ofOption,
                    Sem.Result.ok.injEq, Prod.mk.injEq] at hevalOk
                  exact ⟨_, hevalOk.1.symm⟩
          obtain ⟨n, rfl⟩ := hresLit
          exact .inl ⟨n, natWord_lt hslot, rfl⟩)
        hget Post
        (fun {mem₁ bump₁ slots₁ lists₁ words} hargsRel hstep => by
          have hkIn₁ := arrInputsKindOk_preserve hds hstep.kinds hkIn
          have hkInL₁ : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs →
              LiveArrKind addresses mem₁ l (.packed .w64) := by
            intro hol l hmem
            subst hol
            have hk64 : ArrayNative.arrOpKind (cellsArrL F) source.fn x .ofLimbs args true =
                .packed .w64 := by
              have hcid' := hcid
              have h1 : (Src.ArrOp.ofLimbs == Src.ArrOp.set) = false := rfl
              have h2 : (Src.ArrOp.ofLimbs == Src.ArrOp.push) = false := rfl
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcid'
              cases hkE : ArrayNative.arrOpKind (cellsArrL F) source.fn x .ofLimbs args true with
              | boxed => rw [hkE] at hcid'; simp [ArrayNative.arrStaticOpId, arrOpIndex] at hcid'
              | packed pw =>
                rw [hkE] at hcid'
                cases pw <;> simp [ArrayNative.arrStaticOpId] at hcid'
                rfl
            have hk0 := ofLimbs_inputsKindOk heap.arr.ready heap.arr.ordered hprimShape havail hvs
              harity hk64 l hmem
            obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hmem
            obtain ⟨w, -, hden⟩ := hds.get hi'
            obtain ⟨rc, m, b, hc, -⟩ := Own.Proof.den_locN hden
            exact hstep.kinds l rc m b (.packed .w64) (Own.Proof.cell?_some hc) hc hk0
          have hbelow₁ := arrPrim_toListBelow hstep.inv.ready
            (CellsHeapState.of_slowHeap hstep.inv).1.packed hkIn₁ htoListSh
          obtain ⟨wObj, entryEnv, hfn, hbindE, hout⟩ :=
            lib_arrPrim_call_ok_sat prog.runtime hwrapOk hllW hlcMatch prog.ofLimbs hcid hsup
              htoListPin hstep.inv.ready heap.arr.ordered hfitN hc0 hconsBound hdup hbnd hargsRel
              hkIn₁ hkInL₁ huniqA hevalOk hbelow₁
          refine ⟨wObj, entryEnv, hfn, hbindE, ?_⟩
          rcases hout with ⟨c, resW, mem', hret, addresses', hpost⟩ | hheap
          · obtain ⟨bump', slots', lists', hready', hkept', hresRel, haddr, hkinds', hresKind,
                hr, hw⟩ := hpost
            refine .inl ⟨c, resW, mem', hret, addresses',
              ⟨bump', slots', lists', hready', hkept', hresRel, haddr, hkinds', hresKind, hr, hw⟩,
              hresRel, fun y l hy => haddr l (before.frame.bounded y (.loc l) hy)⟩
          · exact .inr hheap) callers with
      ⟨mem₁, bump₁, slots₁, lists₁, resW, mem', addresses', after, c, hstep, hpost, hdsts,
        htrace, hcur, henv⟩ | failed
    · obtain ⟨bump', slots', lists', hready', _, _, holdAddr, hkinds', hresKindOk, _, _⟩ := hpost
      have hbalOwned : Own.Rc.Balance H' (Own.Rc.holdRoots external (owned' ++ slotVals)) [] := by
        intro l'; have := st'.counts l'
        simp only [Own.Rc.holdRoots, Own.Rc.refsIn, Nat.add_zero] at this ⊢; omega
      have hextEq : arrNextExternal (Own.Rc.holdRoots external (roots ++ slotVals)) op vs res =
          Own.Rc.holdRoots external (owned' ++ slotVals) :=
        arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
      have hready'' := hready'.congr_external hextEq
      obtain ⟨hheapOkCtor', hresOkCtor⟩ := heap.arr.compatible.evalArr hlcCtorOk hvsOk hevalOk
      obtain ⟨hHok', hgrow, hresBnd⟩ :=
        Own.Plain.evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) heap.arr.ordered hbnd
          hevalOk
      have hhist : HeapHistory H.size addresses H'.size addresses' := ⟨hgrow, holdAddr⟩
      have hlb : LiveBack H H' := LiveBack.of_evalArr hevalOk
      have hakAll : ArrKindsPreserved H H' addresses addresses' memory mem' :=
        arrKindsPreserved_trans hstep.kinds hkinds' (LiveBack.refl H) hlb
      have hkIn₁ := arrInputsKindOk_preserve hds hstep.kinds hkIn
      have hpacked' : PackedLitsAt H' addresses' mem' := by
        refine PackedLitsAt.of_arrPrim hevalOk (CellsHeapState.of_slowHeap hstep.inv).1.packed
          hstep.inv.ready hkinds' (listCtors_hcons F.ctors F.known) hresKindOk ?_
        intro w hkEq hno
        have hstored := arrPrim_storedLits
          (by simpa [hkEq] using hfitN) (by simpa [hkEq] using helemN)
        exact arrPrim_litGates hevalOk (CellsHeapState.of_slowHeap hstep.inv).1.packed
          hstep.inv.ready (by simpa [hkEq] using hkIn₁) hstored (by simpa [hkEq] using hsup)
          (fun _ _ h => ⟨(Fir.listCtors_spec h).2.2.1, (Fir.listCtors_spec h).2.2.2.1⟩) hno
      have heap' : CellsHeapState P pairs H' addresses' mem' external (owned' ++ slotVals)
          context base bump' limit regionBytes slots' lists' :=
        ⟨⟨hready'', hHok', hheapOkCtor', heap.arr.extent⟩, hpacked'⟩
      have hresRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
          (((cellsL F P).cert.fn source.fn).var x) res := by
        by_cases hol : op = .ofLimbs
        · subst hol; exact ofLimbs_resValRepOk hevalOk hdenRes hvalOk
        · rw [cellsL_cert]
          exact arr_prim_resValRepOkN (natCells := true) heap.arr.ready heap.arr.ordered hparts
            hprimShape havail hvs hws hds hbnd hnoArrF hevalOk hdenRes hvalOkA hakAll hlb
            hresKindOk (fun _ => hol)
      have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
          Rt.Lower.fusable (libTablesOf F P pairs slow).base (Rt.Lower.useCounts function)
            block' = none := by
        intro hempty block' hblock'
        rw [blockLookup] at hblock'; cases hblock'
        cases hf : Rt.Lower.fusable (libTablesOf F P pairs slow).base
            (Rt.Lower.useCounts function) block with
        | none => rfl
        | some q =>
          obtain ⟨init, c, a, a'⟩ := q
          exact absurd hf (notFusable_of_last (hlast hempty) (fun _ _ h => by cases h) init c a a')
      exact lib_bind_continue (r := .prim (.arr op) args) prog.libStopped next sourceLookup before
        continuation bodyScope ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
        st' typed
        (before.uok.bindStep (borrows := borrows) hbind
          (fun y hu hi => (before.owned.uniqOk y hu).1 hi))
        (before.projNotIn.of_primStep (projOf_none_of_fresh before.owned fresh).1 hbind)
        (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
          rw [rset_primStep hbind] at hs; exact hs))
        (arrPrim_avail_sub before.owned.pre.epochs hbind)
        heap.arr.ready heap.arr.ordered heap' hresBnd (fun _ => hresOkCtor) hvalOk hresRep
        hreach hpriv hhist hlb hakAll
        (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
            exact htrace)
        hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
        (fun block' hblock' => match tail with
          | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
          | _ :: _ => FusedDoneCells.of_rest (by simp))
        (fun block' hblock' => match tail with
          | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
          | _ :: _ => TestedWord.of_rest (by simp))
    · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped
        (by rw [hinit]; exact failed))

/-! ## Row 7: `.bind x (.call f args) k` -/

private theorem libraryTables_varWidth (R : Rt.NatCells.CellTables) (f x : Nat) :
    R.varWidth f x = (libraryTables R).varWidth f x := rfl

private theorem libraryTables_retWidth (R : Rt.NatCells.CellTables) (f : Nat) :
    R.retWidth f = (libraryTables R).retWidth f := rfl

private theorem libTablesOf_wrapSizeId_ne_lt {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f : Nat}
    (hf : f < P.base.size) :
    (libTablesOf F P pairs slow).wrapSizeId ≠ some f := by
  intro h
  simp only [libTablesOf, libraryTables, cellsTablesOf_eq, NatCells.cellTables,
    ArrayNative.arrOpWrapperId, ArrayNative.arrBase, Layout.init, Layout.incProc,
    layoutOf, Option.some.injEq] at h
  omega

private theorem lib_call_cont_step {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp' lp : Lir.Program} {function : Cfg.Fun}
    {bound : Nat} {source₀ : Cfg.Frame} {rest' : List Cfg.Instr} {x lbl pos dst : Nat}
    {ρl₁ : Lir.Env} {target : Lir.Frame} {H : Own.Heap true} {addresses : AddressMap}
    {mem₁ : X86.Memory} {ext : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {value : Fir.Val} {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv' : Nat → Prop}
    {retW : Option Src.Width} {retWord : Bool} {retShape : Fir.Shape.ShapeCert × Shape.Shape}
    {strictCtor0 retDun : Bool} {varX slotW : Option Src.Width} {wordX : Bool}
    {callers' : List Lir.Frame}
    (returned : CellsReturned P pairs lp H addresses mem₁ ext context base limit regionBytes
      value ctors retUniq priv' retW retWord retShape strictCtor0 retDun)
    (hW : slotW = retW)
    (hcont : CellSlot returned.addresses slotW returned.value returned.word →
      RetFit varX slotW returned.value →
      CellsEnvRel R W function returned.addresses bound source₀ ρl₁ →
      (wordX = true → NatCells.WordLits.IsWord returned.value) →
      ∃ after : Lir.Frame, after.dsts = [] ∧
        Sem.Star (Lir.semStep lp')
          (Lir.atState returned.memory context target.fn lbl (pos + 1)
            (ρl₁.insert dst returned.word) callers') 0
          (Lir.atState returned.memory context after.fn after.label after.pos after.env
            callers') ∧
        CellsCursor R (consumed P pairs) lp'
          { source₀ with rest := rest', env := source₀.env.insert x returned.value } after ∧
        CellsEnvRel R W function returned.addresses bound
          { source₀ with rest := rest', env := source₀.env.insert x returned.value } after.env)
    (hfit : RetFit varX slotW returned.value)
    (hrel : CellsEnvRel R W function returned.addresses bound source₀ ρl₁)
    (hwordRet : wordX = true → NatCells.WordLits.IsWord returned.value) :
    ∃ after : Lir.Frame, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp')
        (Lir.atState returned.memory context target.fn lbl (pos + 1)
          (ρl₁.insert dst returned.word) callers') 0
        (Lir.atState returned.memory context after.fn after.label after.pos after.env callers') ∧
      CellsCursor R (consumed P pairs) lp'
        { source₀ with rest := rest', env := source₀.env.insert x returned.value } after ∧
      CellsEnvRel R W function returned.addresses bound
        { source₀ with rest := rest', env := source₀.env.insert x returned.value } after.env := by
  subst hW
  exact hcont returned.represented hfit hrel hwordRet

theorem argsFit_toLib {R : Rt.NatCells.CellTables} {f : Fir.FunId}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
    (h : ArgsFit R f ws as vs) : ArgsFit (libraryTables R) f ws as vs := by
  induction h with
  | nil ws => exact .nil ws
  | cons h1 _ ih => exact .cons h1 ih

theorem lib_call_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    (smaller : ∀ c, c < clock → LibPhysicalAtClock F P pairs slow lp' lp c borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {sourceJoins : List Fir.JEntry} {x f : Fir.Var} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x (.call f args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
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
    simp [Own.immRhs, reserved, Nat.ne_of_lt range, Nat.ne_of_lt (Nat.lt_succ_of_lt range)]
  have nonReuse : isReuseOp P.base.size (.bind x (Own.immRhs (.call f args))) = false := by
    have h1 := Nat.lt_succ_of_lt range
    have h2 := Nat.lt_succ_of_lt h1
    have h3 := Nat.lt_succ_of_lt h2
    simp [Own.immRhs, isReuseOp, Nat.ne_of_lt h2, Nat.ne_of_lt h3]
  have destination := checked_bind_realN adm.scopedProgram before.layout sourceLookup
    ordinary nonReuse
  have arity := source_call_arity signature calleeLookup sourceArgs
  refine cellsResultAt_of_eq (cells_call_eval calleeLookup sourceArgs arity) ?_
  obtain ⟨fs, href, hkOk, henvFs, hretValFn, hretRep, hvalsOk, hrepsOk⟩ :=
    cells_call_shape before.shape (cells_boxTable (arrLayoutOk_parts adm.arrLayoutOk))
      sourceArgs ownArgs havArgs
  obtain ⟨rest', cblock, pre, hrest', ccursor, cblockLookup, cbody⟩ :=
    lib_consumed_call before.frame.cursor before.frame.lookup head range
  have hbMem : cblock ∈ function.blocks := List.mem_of_getElem? cblockLookup
  have hiMem : Cfg.Instr.bind x (.fir (.call f args)) ∈ cblock.body := by rw [← cbody]; simp
  have funOk := facts.funOk source.fn function srcRange before.frame.lookup
  have hlibF : (NatCells.libSet F slow).contains f = true := by
    have hcal : f ∈ Raw.calleesCode sourceFunction.body :=
      ((consumedFromFir_of_admission adm) source.fn function sourceFunction
        before.frame.lookup sourceLookup cblock hbMem).1 x f args hiMem sourceRange
    exact adm.libraryOk.2.1 source.fn sourceFunction f before.inLib sourceLookup hcal
  obtain ⟨calleeFd, -, -, calleeFdLookup, -, -⟩ :=
    prog.libFun f range (library_true_of_lib hlibF)
  have hboxCall := facts.boxOk source.fn function sourceFunction srcRange before.frame.lookup
    sourceLookup cblock hbMem _ hiMem
  have fits : ArgsFit (libTablesOf F P pairs slow) source.fn
      ((libTablesOf F P pairs slow).paramWidths f 0) args fields :=
    argsFit_toLib (cells_call_fits adm facts before.frame.lookup srcRange calleeLookup
      calleeFdLookup calleeArity hbMem hiMem before.frame.env.wl rfl before.shape.envOk frameArgs
      sourceArgs den hvalsOk hboxCall.1)
  have coerce : CoerceCallSpec lp' (ArrBodyCtorOk (arrTablesOf P pairs))
      (libTablesOf F P pairs slow) :=
    coerceCallSpec_of
  have hsame := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  rcases CellsCursor.step_call
      (source := { source with rest := .bind x (.fir (.call f args)) :: rest' }) coerce
      before.frame.lookup ccursor (before.frame.env.withRest _)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      (facts.defs source.fn function srcRange before.frame.lookup)
      (facts.immT source.fn function before.frame.lookup) rfl
      (isElidedRcCall_libraryTables _ _ _ _) destination frameArgs fits
      (heap.slowHeap before.owned.counts) callers with called | failure
  · obtain ⟨mem₁, bump₁, slots₁, lists₁, c₀, lbl, pos, dst, las, argumentWords, ρl₁,
      nativeFunction, output, hpos, traceCo, hstep, functionLookup, outputLookup, statement,
      evaluated, represented, hkeep1, hcont⟩ := called
    have liveArgs := fused_call_live (tables := (libTablesOf F P pairs slow).base)
      cblockLookup hiMem
    have compatible := before.frame.compatible.args liveArgs frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    have hrepsOk₁ : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem₁))
        ((cellsL F P).cert.fn f).params fields :=
      valRepOks_preserve heap.arr.ready heap.arr.ordered hstep.kinds (LiveBack.refl H) hrepsOk
        (fun v hv => ⟨forall2_den_mem den v hv,
          ownEvalArgs_bounded (fun z u hz => before.frame.bounded z u (sub z u hz)) ownArgs v hv⟩)
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
      entered, traceEntry, _, activation⟩ :=
      lib_entry_activation adm prog calleeLookup hlibF den balance hbrw huniq hdunCall privClosed
        hprivArgs represented
        (fun p v hpv hm => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpv
          obtain ⟨hpi, hvi⟩ := List.getElem?_zip_eq_some.mp hi
          rw [← consumed_params adm calleeLookup calleeFdLookup] at hpi
          exact cells_paramWord (funOk.call cblock hbMem x f args hiMem) calleeFdLookup
            frameArgs before.frame.env.wl i p v hpi hvi hm)
        compatible hvalsOk hrepsOk₁ fieldsArity
        (({ source with rest := sourceTail }, x) :: []) context
        ({ fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers)
    have calledStep : Lir.step lp' (Lir.atState mem₁ context target.fn lbl pos ρl₁ callers) =
        .next { mem := mem₁, ctx := context, stack := callee ::
          { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
            callers } true := by
      simpa [Lir.atState] using Lir.step_call (p := lp')
        (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ })
        (mem := mem₁) (ctx := context) (rest := callers)
        functionLookup outputLookup hpos statement evaluated entered
    have trace0 : Sem.Star (Lir.semStep lp')
        { mem := memory, ctx := context, stack := target :: callers } (c₀ + 1)
        { mem := mem₁, ctx := context, stack := callee ::
          { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
            callers } := by
      rw [hsame]; exact traceCo.trans (Lir.star_of_step calledStep)
    have traceLp : Sem.Star (Lir.semStep lp)
        { mem := memory, ctx := context, stack := target :: callers } (c₀ + 1)
        (Lir.atState mem₁ context f offset 0 targetEnv
          ({ fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
            callers)) := by
      have tr := trace0.trans traceEntry
      simp only [Nat.add_zero] at tr
      exact Star.libStopped prog.libStopped tr
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location; simp only [holdRoots, refsIn_append, List.append_nil]; omega
    have calleeHeap : CellsHeapState P pairs H addresses mem₁
        (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) context base bump₁ limit
        regionBytes slots₁ lists₁ :=
      (CellsHeapState.of_slowHeap (by rw [← nested]; exact hstep.inv)).1
    have hnofuse : sourceTail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro hempty block hb
      rw [cblockLookup] at hb; cases hb; subst hempty
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
      subst hrest'; exact not_fusable_call cbody
    cases clock with
    | zero =>
      refine cellsResultAt_of_eq (r' := .timeout) rfl ?_
      exact .inl (Sem.Reaches.timeout_of_star traceLp (by omega))
    | succ c =>
      have execution := smaller c (Nat.lt_succ_self _) [] body H addresses
        (holdRoots external (owned₁ ++ slotVals)) _ priv' .leaf [] _ _ _ _ _ _ .leaf _ _ _ [] []
        calleeSource consumedFd
        { fn := f, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
        { fn := f, label := offset, pos := 0, env := targetEnv } mem₁ context base bump₁ limit
        regionBytes slots₁ lists₁
        ({ fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } :: callers)
        calleeLookup activation calleeHeap
      rw [erased] at execution
      cases result : Fir.eval F c
          (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body with
      | ok value =>
        rw [result] at execution
        refine cellsResultAt_of_eq
          (r' := Fir.eval F (c + 1) (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
          ((later_succ_bind result).trans (Sem.Result.bind_ok _ _)) ?_
        rcases execution with ⟨returned, calleeCost, calleeTrace⟩ | failed
        · have retVal : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
              ((cellsL F P).cert.fn f).ret value := retShape_valOk returned.retValOk
          have retRep : RawW.ValRepOk (cellsL F P).cert
              (arrRepModel returned.heap returned.addresses returned.memory)
              ((cellsL F P).cert.fn f).ret returned.value := retShape_valRepOk returned.retRepOk
          have hvalOkXFs := hretValFn value retVal
          have hvalOkX : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
              (((cellsL F P).cert.fn source.fn).var x) value :=
            Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ value
              (href.var_le x) hvalOkXFs
          have hrepOkX := hretRep retRep
          have returnStep : Lir.step lp
              { mem := returned.memory, ctx := context, stack := returned.frame ::
                { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] } ::
                  callers } =
              .next (Lir.atState returned.memory context target.fn lbl (pos + 1)
                (ρl₁.insert dst returned.word) callers) false := by
            obtain ⟨_, _, _, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := returned.terminator
            have hevalArgsR : Lir.evalArgs returned.frame.env [opR] = some [returned.word] := by
              simp [Lir.evalArgs, hevalR]
            have hbindR : Lir.bindParams ρl₁ [dst] [returned.word] =
                some (ρl₁.insert dst returned.word) := by
              simp [Lir.bindParams]
            exact Lir.step_ret_caller hfnR hblkR hposR htermR hevalArgsR hbindR
          have hwordRet : (cellsW F P).mem source.fn x = true →
              NatCells.WordLits.IsWord returned.value :=
            fun hx => returned.wordRet (call_wordRet funOk hbMem hiMem range hx)
          dsimp only at hcont
          generalize hvarX : (libTablesOf F P pairs slow).varWidth source.fn x = varX at hcont
          generalize hslotW : (libTablesOf F P pairs slow).retWidth f = slotW at hcont
          have hfit : RetFit varX slotW returned.value :=
            cells_call_retFit facts href hretValFn hboxCall.2
              ((libraryTables_varWidth (cellsTablesOf F P pairs slow) source.fn x).trans hvarX)
              ((libraryTables_retWidth (cellsTablesOf F P pairs slow) f).trans hslotW) range
              returned.den retVal hwordRet
          have hrel : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function
              returned.addresses (funcFirst bodies source.fn sourceFunction)
              { source with rest := .bind x (.fir (.call f args)) :: rest' } ρl₁ :=
            ((before.frame.env.withRest _).of_keep hkeep1).mono
              (fun y l hy => returned.history.retained l (before.frame.bounded y _ hy))
          have hslotEq : slotW = (cellsL F P).retWidth f :=
            hslotW.symm.trans ((libraryTables_retWidth (cellsTablesOf F P pairs slow) f).symm.trans
              (facts.retWidth f range))
          obtain ⟨finalTarget, hfinalRun, tracePost, nextCursor, nextEnv⟩ :=
            lib_call_cont_step (source₀ := { source with rest := .bind x (.fir (.call f args)) :: rest' })
              returned hslotEq
              (fun h1 h2 h3 h4 => hcont (callers' := callers) h1 h2 h3 h4
                (fun h => absurd h (libTablesOf_wrapSizeId_ne_lt range)))
              hfit hrel hwordRet
          rw [← arr_state_eq hfinalRun] at tracePost
          have allTrace : Sem.Star (Lir.semStep lp)
              { mem := memory, ctx := context, stack := target :: callers } _
              { mem := returned.memory, ctx := context, stack := finalTarget :: callers } :=
            (traceLp.trans calleeTrace).trans
              ((Lir.star_of_step returnStep).trans (Star.libStopped prog.libStopped tracePost))
          obtain ⟨Γ', state, typed', uok', projNotIn', slotsNonArr', havailSub⟩ :=
            afterOwned returned.reachable returned.privPreserved returned.den returned.balance
              returned.uniqRet returned.dunRet returned.retNoPriv returned.liveBack
          have rootEq : holdRoots (holdRoots external (owned₁ ++ slotVals)) [returned.value] =
              holdRoots external ((returned.value :: owned₁) ++ slotVals) := by
            funext location
            simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
          have heapState : CellsHeapState P pairs returned.heap returned.addresses
              returned.memory external ((returned.value :: owned₁) ++ slotVals) context base
              returned.bump limit regionBytes returned.slots returned.lists :=
            ⟨⟨by rw [← rootEq]; exact returned.state.arr.ready, returned.state.arr.ordered,
              returned.state.arr.compatible, returned.state.arr.extent⟩, returned.state.packed⟩
          exact lib_bind_continue_lp (r := .call f args) next sourceLookup before resume bodyScope
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkXFs⟩
            state typed' uok' projNotIn' slotsNonArr' havailSub
            heap.arr.ready heap.arr.ordered heapState returned.bounded
            (fun _ => returned.compatible)
            hvalOkX hrepOkX returned.reachable.of_holdRoots (returned.privPreserved.mono privSub)
            returned.history returned.liveBack
            (arrKindsPreserved_trans hstep.kinds returned.arrKinds (LiveBack.refl H)
              returned.liveBack)
            allTrace hfinalRun ⟨rest', hrest', nextCursor⟩ (nextEnv.withRest sourceTail)
            (fun block hb => fusedDoneCells_of_unfused (hnofuse · block hb))
            (fun block hb => testedWord_of_unfused (hnofuse · block hb))
        · exact CellsResultAt.of_failsHeap (FailsHeap.prefix traceLp failed)
      | timeout =>
        rw [result] at execution
        refine cellsResultAt_of_eq (later_succ_bind result) ?_
        exact CellsTimeoutOrHeap.star traceLp fun _ => execution.down (by omega)
      | resource resource =>
        rw [result] at execution
        refine cellsResultAt_of_eq (later_succ_bind result) ?_
        exact FailsHeap.prefix traceLp execution
      | trap =>
        rw [result] at execution
        refine cellsResultAt_of_eq (later_succ_bind result) ?_
        rcases execution with ⟨cost, terminal, calleeTrace, trapped⟩ | failed
        · exact .inl ⟨_, terminal, traceLp.trans calleeTrace, trapped⟩
        · exact .inr (FailsHeap.prefix traceLp failed)
      | stuck =>
        refine cellsResultAt_of_eq (later_succ_bind result) ?_
        trivial
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped
      (by rw [hsame]; exact failure))

end IxCC.Cfg.Rc.Proof.Array.Cells
