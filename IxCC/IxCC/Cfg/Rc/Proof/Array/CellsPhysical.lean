import IxCC.Cfg.Rc.Proof.Array.CellsCtlSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Fir.Proof.Mono

/-! # The whole-code induction of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The cells analogue of `eval_physical_arr` / `checked_physical_arr` (`Sound.lean`):

* `CellsRowResults` bundles the result statement of every code form (`CellsCtlSpecs.lean`,
  `CellsInstrSpecs.lean`, `CallResultSpec`) at every clock, and `EntryActivationSpec`;
* `CellsActivation.declare` and `cells_declare_result` discharge the join declaration `.jp`, which
  emits no code: the continuation runs with the join entry pushed;
* `cells_bind_result` dispatches a binding over its right-hand side;
* `eval_physical_cells` is the induction over the code at one clock, on the measure of `Fir.eval`
  (the code's size plus the sizes of the uncharged join bodies, then `sizeOf` the owned code);
* `checked_physical_cells` closes it by strong induction on the clock: every activation of a user
  function has its `CellsResultAt` at every clock. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own.Plain (Ctx JCtx)

/-! ## The join declaration -/

/-- **An activation at a join declaration** is an activation of its continuation with the join
point pushed: on the context `Δ`, the lexical joins, and the source and owned join stacks. -/
theorem CellsActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp : Lir.Program} {H : Own.Heap true}
    {addresses : AddressMap} {memory : X86.Memory} {S : StaticSet} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses memory S external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound
      function source target borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars
      strictCtor0 duns retDun jDuns) :
    CellsActivation F P pairs slow lp H addresses memory S external live Γ (Δ.insert j captured)
      sourceEnv ownedEnv roots ((j, live) :: lex)
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont bound function source target borrows uniqs retUniq priv rslots slotVals
      jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkCode_jp_with before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F (cellsL F P).cert fs
      (Own.Plain.eraseCode (.jp j params captured rec body cont)) := by
    rcases hco0 with hco | ⟨b, _, alts, d, _, heq, _⟩
    · exact hco
    · simp [Own.Plain.eraseCode] at heq
  simp only [Own.Plain.eraseCode] at hcodeOk
  cases hcodeOk with | jp hpsOk hbodyOk hcontOk =>
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hnswB : ∀ x,
      (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode body) .leaf).contains x = true →
      (cellsL F P).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_mono F.known (Own.Plain.eraseCode cont) _ x hx)
  have hnswC : ∀ x,
      (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode cont) .leaf).contains x = true →
      (cellsL F P).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode cont) _ x hx)
  have hshape' : CellsShapeState F (cellsL F P) H addresses memory source.fn Γ sourceEnv ownedEnv
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont := {
    codeOk := ⟨fs, href, .inl hcontOk, henvFs⟩
    codeFlows := hflows.2
    arrCode := harrC.2
    noSwitchRaw := hnswC
    envOk := before.shape.envOk
    envRepOk := before.shape.envRepOk
    immEnvRepOk := before.shape.immEnvRepOk
    joinsOk := fun je hje => by
      rcases List.mem_cons.mp hje with rfl | hmem
      · exact ⟨fs, href, hpsOk, hbodyOk, hflows.1, harrC.1, hnswB, henvFs⟩
      · exact before.shape.joinsOk je hmem
    joinsImmRepOk := fun je hje x v hx himm => by
      rcases List.mem_cons.mp hje with rfl | hmem
      · exact before.shape.immEnvRepOk x v hx himm
      · exact before.shape.joinsImmRepOk je hmem x v hx himm }
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, hshape', ?_, before.running,
    fun hno => (code_hasToList_jp (before.noToList hno)).2, ?_,
    before.uok, before.uniqSetsOk.2, ?_, before.uniqDecsOk.jpCont, ?_, before.projNotIn,
    before.slotsNonArr, before.user⟩
  · simpa only [Own.Plain.stackArities, List.map_cons] using contScope
  · intro hno je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact (code_hasToList_jp (before.noToList hno)).1
    · exact before.joinsNoToList hno je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqSetsOk.1
    · exact before.joinsUniqOk je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqDecsOk.jpBody
    · exact before.joinsDecsOk je hmem

/-- **`.jp j params captured rec body cont`** on the cells route: the continuation runs under the
join entry pushed, at the same clock. -/
theorem cells_declare_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {slow : Rt.NatCells.NatSlow}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {clock : Nat}
    {duns : Own.Plain.DunSigs} {sourceJoins : List Fir.JEntry}
    {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool} {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      CellsPhysicalCode F P pairs slow lp clock
        ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
           isRec := rec } :: sourceJoins) cont borrows bodies uniqs duns) :
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.jp j params captured rec body cont)
      borrows bodies uniqs duns := by
  intro H addresses S external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont))) _ _ _ _ _ _ _ _
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses S external retUniq priv rslots slotVals jUniqs retDun jDuns
    uniqVars live Γ (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _
    sourceFunction function source target memory context base bump limit regionBytes slots lists
    callers sourceLookup before.declare heap

/-! ## The result lemmas, bundled -/

/-- **The result lemmas of the cells induction**, one field per code form at every clock (the
join declaration is `cells_declare_result`), and the entry of a user function. -/
structure CellsRowResults (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) : Prop where
  arg : ∀ clock, ArgResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  alloc : ∀ clock, AllocResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  proj : ∀ clock, ProjResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  word : ∀ clock, WordResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  prim : ∀ clock, PrimResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  arrPrim : ∀ clock,
    ArrPrimResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  inc : ∀ clock, IncResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  dec : ∀ clock, DecResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  reset : ∀ clock, ResetResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  reuse : ∀ clock, ReuseResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  dropSlot : ∀ clock,
    DropSlotResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  ensureUnique : ∀ clock,
    EnsureUniqueResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  call : ∀ clock, CallResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  jump : ∀ clock, JumpResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  case : ∀ clock, CaseResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  ret : ∀ clock, RetResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  tail : ∀ clock, TailResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  trap : ∀ clock, TrapResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  entry : EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp

/-! ## The induction -/

section Induction
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program}

/-- **A binding** on the cells route, dispatched over the five right-hand sides, a primitive split
into word, array and `Nat` operations. -/
theorem cells_bind_result
    (rows : CellsRowResults F bodies P borrows uniqs ll slow main pairs functions lp)
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (program : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    {clock : Nat}
    (smaller : ∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.bind x rhs k) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  cases rhs with
  | arg arg => exact rows.arg clock x arg admission program sourceJoins k next
  | ctor ctor args => exact rows.alloc clock x ctor args admission program sourceJoins k next
  | proj y key i => exact rows.proj clock x y key i admission program sourceJoins k next
  | prim op args =>
    cases op with
    | word w op => exact rows.word clock x w op args admission program sourceJoins k next
    | arr op => exact rows.arrPrim clock x op args admission program sourceJoins k next
    | _ =>
      exact rows.prim clock x _ args (fun _ _ h => by cases h) (fun _ h => by cases h)
        admission program sourceJoins k next
  | call f args => exact rows.call clock admission program smaller sourceJoins x f args k next

/-- **Whole-code simulation of the cell lowering at `clock`**, given every activation's code at
the clocks below: well-founded induction on
`((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)`, the measure of
`Fir.eval` at one clock (a free jump runs a join body at the same clock). -/
theorem eval_physical_cells
    (rows : CellsRowResults F bodies P borrows uniqs ll slow main pairs functions lp)
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (program : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs))) (clock : Nat)
    (smaller : ∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    CellsPhysicalCode F P pairs slow lp clock sourceJoins code borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  match code with
  | .act (.inc x n) k =>
    exact rows.inc clock x n admission program sourceJoins k
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact rows.dec clock x admission program sourceJoins k
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .reset s x ctor fields uniq k =>
    exact rows.reset clock s x ctor fields uniq admission program sourceJoins k
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .reuse x s ctor args uniq k =>
    exact rows.reuse clock x s ctor args uniq admission program sourceJoins k
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .dropSlot s k =>
    exact rows.dropSlot clock s admission program sourceJoins k
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .ensureUnique dst src k =>
    exact rows.ensureUnique clock dst src admission program sourceJoins k
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .bind x rhs k =>
    exact cells_bind_result rows admission program smaller
      (eval_physical_cells rows admission program clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply cells_declare_result
    intro sourceEnv
    exact eval_physical_cells rows admission program clock smaller
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins) cont
  | .jmp j args =>
    apply rows.jump clock admission program smaller sourceJoins j args
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact eval_physical_cells rows admission program clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply rows.case clock admission program sourceJoins x alts dflt
    intro body smallerBody
    exact eval_physical_cells rows admission program clock smaller sourceJoins body
  | .ret arg => exact rows.ret clock admission program sourceJoins arg
  | .tcall f args => exact rows.tail clock admission program smaller sourceJoins f args
  | .trap => exact rows.trap clock admission program sourceJoins
termination_by ((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)
decreasing_by
  all_goals simp_wf
  all_goals rw [Prod.lex_def]
  all_goals first
    | (right; refine ⟨rfl, ?_⟩; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.reset.sizeOf_spec]; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.dropSlot.sizeOf_spec]; omega)
    | (left; rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size, Fir.jweight, Fir.JEntry.weight,
        Bool.false_eq_true, ↓reduceIte] at *; omega)

/-- **Whole-code simulation of the cell lowering at every clock**: every activation of a user
function, at any code, has its `CellsResultAt` in the program `lp`. -/
theorem checked_physical_cells
    (rows : CellsRowResults F bodies P borrows uniqs ll slow main pairs functions lp)
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (program : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs))) :
    ∀ clock, CellsPhysicalAtClock F P pairs slow lp clock borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller =>
    intro sourceJoins code
    exact eval_physical_cells rows admission program clock smaller sourceJoins code

end Induction

end IxCC.Cfg.Rc.Proof.Array.Cells
