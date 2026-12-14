import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsStepAlloc

/-! # The allocation row of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_fieldless_result`: `x := ctor; k` with a field-less `ctor` (the field-less case of
`AllocResultSpec`), through `CellsCursor.step_alloc`, with the step (`cells_fieldless_step`) and
the tagging of `x` (`tagged_of_keeps_ctor0`) as lemmas over plain tables, and the new frame and
activation from `cells_bind_frame` and `cells_bind_activation`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- **A field-less constructor is bound tagged**: a raw width at `x` would hold a natural
(`instr_rawFit`), and a field-less constructor is none. Over tables `R`, word definitions `W` and
shape certificates `cert = certL` taken as plain variables. -/
theorem tagged_of_keeps_ctor0 {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert certL : Fir.Shape.ShapeCert} {f : Nat} {x : Fir.Var} {H : Own.Heap true}
    {c : Fir.CtorInfo} (hcert : certL = cert)
    (keeps : ∀ w, R.varWidth f x = some w →
      NatCells.keepsRaw w ((cert.fn f).var x) (W.mem f x) = true)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn f).var x) (.ctor c []))
    (hword : W.mem f x = true → NatCells.WordLits.IsWord (.ctor0 c)) :
    R.varWidth f x = none := by
  subst hcert
  cases hwx : R.varWidth f x with
  | none => rfl
  | some sw =>
    obtain ⟨n, hn, -⟩ := instr_rawFit (keeps sw hwx) (Own.Proof.den_ctor0 H c) hvalOk hword
    cases hn

/-- **`CellsCursor.step_alloc` at a field-less constructor**, at the frame `source` whose rest is
`x := c` followed by `rest'`, over plain tables `R`: the single move of `c`'s immediate into `x`,
in no clock step. -/
theorem cells_fieldless_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {x : Nat} {c : Fir.CtorInfo} {rest' : List Cfg.Instr}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp { source with rest := .bind x (.alloc c [] .shared) :: rest' }
      target)
    {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (hfl : c.fieldless = true) (hxTagged : R.varWidth source.fn x = none) (real : x < bound)
    {T : Own.Tables} {H : Own.Heap true}
    (effect : Own.evalRhs .rc T source.env H (.alloc c [] .shared) = .ok (.ctor0 c, H))
    (hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord (.ctor0 c))
    (mem : X86.Memory) (ctx : Lir.Word) (callers : List Lir.Frame) :
    ∃ after : Lir.Frame, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := rest', env := source.env.insert x (.ctor0 c) }
        after ∧
      CellsEnvRel R W fd addresses bound
        { source with rest := rest', env := source.env.insert x (.ctor0 c) } after.env := by
  have himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd)
      (source.env.insert x (.ctor0 c)) := by
    intro z v hz hv
    rw [Src.NatMap.get?_insert] at hv
    split at hv
    · cases hv; exact .inr ⟨c, rfl⟩
    · exact env.imm z v hz hv
  obtain ⟨-, -, after, hdsts, trace, hcur, henv⟩ := CellsCursor.step_alloc
    (source := { source with rest := .bind x (.alloc c [] .shared) :: rest' })
    lookup cursor (env.withRest _) rfl hfl hxTagged real effect himm hwl mem ctx callers
  exact ⟨after, hdsts, trace, hcur, henv⟩

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`x := ctor; k` with a field-less `ctor` on the cells route** (the analogue of
`arr_fieldless_result`), through `CellsCursor.step_alloc`. -/
theorem cells_fieldless_result (facts : CellsFunFacts F bodies P pairs slow)
    (x : Fir.Var) (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0) :
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.ctor ctor args)) := by
  intro adm prog sourceJoins k next H addresses external retUniq priv rslots slotVals
    jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction
    function source target memory context base bump limit regionBytes slots lists callers
    sourceLookup before heap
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
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns := by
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout fieldless
  -- the consumed code at the cursor
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  cases hcons : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      (.bind x (.alloc ctor [] .shared)) (arrUniqSetsOf F bodies borrows uniqs true) true true with
  | error e =>
    simp [List.mapM_cons, hcons, bind, Except.bind] at hmap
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
  have hi : Cfg.Instr.bind x (.alloc ctor [] .shared) ∈ block.body := by
    rw [← hbody]; simp
  have hlast : tail = [] → pre ++ [Cfg.Instr.bind x (.alloc ctor [] .shared)] = block.body := by
    intro htail
    subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'
    exact hbody
  -- shapes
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
      (.ctor ctor []) :=
    Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk evaluation
  have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) (.ctor ctor []) :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ _ (href.var_le x) hvalOkFs
  have heff : Own.evalRhs .rc (ownTables (cellsTablesOf F P pairs slow).base) source.env H
      (.alloc ctor [] .shared) = .ok (.ctor0 ctor, H) := by
    simp [Own.evalRhs, Own.evalArgs, zero, fieldless]
  have hwl : (cellsW F P).mem source.fn x = true → NatCells.WordLits.IsWord (.ctor0 ctor) :=
    FunOk.isWord_of_bind hfun before.frame.env.wl hb hi heff
  have hxTagged : (cellsTablesOf F P pairs slow).varWidth source.fn x = none :=
    tagged_of_keeps_ctor0 (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert) (f := source.fn) (x := x)
      (H := H) (c := ctor) (cellsL_cert F P)
      (fun w h => facts.keepsVar source.fn x w
        ((cellsTablesOf_varWidth F P pairs slow source.fn x).symm.trans h))
      hvalOk hwl
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  obtain ⟨after, hdsts, trace, hcur, henv⟩ := cells_fieldless_step
    (R := cellsTablesOf F P pairs slow) (W := cellsW F P) (source := source) (x := x) (c := ctor)
    (rest' := rest') lookup cursor before.frame.env fieldless hxTagged real heff hwl
    memory context callers
  have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
    simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
  have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) (.ctor0 ctor) :=
    .inl ⟨⟨hof, hnotNat, htag⟩, fieldless⟩
  have frame := cells_bind_frame (H := H)
    (bound := funcFirst bodies source.fn sourceFunction) lookup hrest' hcur henv blockLookup
    hlast (fun _ _ h => by cases h) before.frame.bounded trivial before.frame.compatible hvalCtor
  have hresRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory)
      (((cellsL F P).cert.fn source.fn).var x) (.ctor0 ctor) :=
    valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk
  have hshape' := CellsShapeState.bind_update before.shape heap.arr.ready heap.arr.ordered
    (ArrKindsPreserved.refl H addresses memory) (LiveBack.refl H)
    (fun z v hz => before.frame.bounded z v (sub z v hz))
    ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep
    havailSub (fun z v hne ha hz => by
      obtain ⟨v', w', hv', _, hd⟩ := before.owned.den z (havailSub z hne ha)
      rw [hz] at hv'; cases hv'
      exact ⟨w', hd⟩)
  have activation := cells_bind_activation before fresh hbindStep huok' state typed
    (continuation (.ctor0 ctor)) frame hshape' bodyScope hdsts
  exact CellsResultAt.prefix
    (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) hdsts]
        exact trace)
    (Own.Plain.ReachablePreserved.refl H external) Own.Plain.PrivPreserved.refl
    (HeapHistory.refl _ _) (LiveBack.refl H) (ArrKindsPreserved.refl H addresses memory)
    (by omega)
    (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
      (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors) (live ++ [x])
      (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
      (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex
      ownedJoins sourceFunction function
      { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after memory context
      base bump limit regionBytes slots lists callers sourceLookup activation heap)

end

end IxCC.Cfg.Rc.Proof.Array.Cells
