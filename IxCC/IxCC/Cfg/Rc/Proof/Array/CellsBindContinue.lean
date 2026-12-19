import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep

/-!
# The continuation of a binding on the counted-cells route

From the activation before `x := r; k` and the owned state, heap state, shapes and machine run
after the binding, the frame, shape state and activation of `k` (`cells_bind_continue`).
-/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- Binding a value that is compatible unless its register is fused. -/
theorem arrFusedCtorOk_bind_live {tables : RTables} {Fz : Nat → Prop} {env : Own.Env}
    (h : ArrFusedCtorOk tables Fz env) (x : Nat) {v : Own.RVal}
    (hv : ¬ Fz x → ArrValueCtorOk tables v) : ArrFusedCtorOk tables Fz (env.insert x v) := by
  intro y u hy hnf
  by_cases hyx : y = x
  · subst hyx
    rw [Src.NatMap.get?_insert_self] at hy
    cases hy
    exact hv hnf
  · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
    exact h y u hy hnf

section Continue
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {slow : Rt.NatCells.NatSlow} {pairs : List (Nat × Cfg.Fun)}
  {lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}

/-- **The frame after a binding**: from the activation before `x := r; k`, the owned state,
heap state, shapes and machine run after the binding (the run `trace` to the frame
`after` of `k`, its cursor and register relation), the code has its `CellsResultAt` by that of
`k`. -/
theorem cells_bind_continue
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
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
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
    (compatible' : ¬ Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function x →
      ArrValueCtorOk (arrTablesOf P pairs) v')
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
  have activation : CellsActivation F P pairs slow lp heap' addresses' mem' external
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
      user := before.user }
  exact CellsResultAt.prefix trace reach hpriv history liveBack kinds (Nat.le_add_right _ _)
    (next heap' addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
      (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors) (live ++ [x]) Γ' Δ
      (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex ownedJoins
      sourceFunction function { source with rest := sourceTail, env := source.env.insert x v' }
      after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
      activation heapState)

end Continue

end IxCC.Cfg.Rc.Proof.Array.Cells
