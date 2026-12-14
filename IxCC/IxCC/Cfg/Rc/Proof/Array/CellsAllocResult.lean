import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsStepAlloc
import IxCC.Cfg.Rc.Proof.Array.CellsRcUniqResult
import IxCC.Cfg.Rc.Proof.Array.ReuseSteps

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
/-! ## A constructor with fields -/

/-- The allocation wrapper's call takes and returns tagged words, with no width list. -/
theorem cellsTablesOf_alloc_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) {idx : Nat} (hidx : idx < (layoutOf P).ctors.length) :
    (cellsTablesOf F P pairs slow).paramWidths ((layoutOf P).allocWrapper idx) 0 = [] ∧
    (cellsTablesOf F P pairs slow).retWidth ((layoutOf P).allocWrapper idx) = none := by
  have hge : P.base.size ≤ (layoutOf P).allocWrapper idx := by
    simp [Layout.allocWrapper, layoutOf]; omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hge, cellsTablesOf_retWidth_ge F P pairs slow hge]
  exact arrRawTablesOf_alloc_abi F P pairs hidx

/-- The allocation wrappers are not packed element reads. -/
theorem isPackedGet_allocWrapper (P : Program) {idx : Nat}
    (hidx : idx < (layoutOf P).ctors.length) :
    WordDefs.isPackedGet (layoutOf P) ((layoutOf P).allocWrapper idx) = false := by
  cases h : WordDefs.isPackedGet (layoutOf P) ((layoutOf P).allocWrapper idx) with
  | false => rfl
  | true =>
    simp only [WordDefs.isPackedGet, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at h
    simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
      Option.some.injEq, ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
      ArrayNative.arrBase, ArrayNative.packedKindIndex, Layout.allocWrapper, Layout.init,
      Layout.incProc] at h
    omega

/-- **The destination of an allocation wrapper's call is not word-defined**: a member is bound
by a call only of a function in `W.rets`, which is a consumed function, or of a packed element
read's wrapper. -/
theorem cells_allocWrapper_notWord {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow) {f : Nat} {fd : Cfg.Fun}
    (hf : f < P.base.size) (lookup : (consumed P pairs).fun? f = some fd)
    {b : Cfg.Block} (hb : b ∈ fd.blocks) {x idx : Nat} {args : List Fir.Arg}
    (hidx : idx < (layoutOf P).ctors.length)
    (hi : Cfg.Instr.bind x (.fir (.call ((layoutOf P).allocWrapper idx) args)) ∈ b.body) :
    (cellsW F P).mem f x = false := by
  cases hm : (cellsW F P).mem f x with
  | false => rfl
  | true =>
    exfalso
    have hF := facts.funOk f fd hf lookup
    rcases NatCells.WordLits.wordRhs_call (hF.bind b hb x _ hi hm) with hr | hp
    · have hs := (NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1).rets _ hr
      have hge : P.base.size ≤ (layoutOf P).allocWrapper idx := by
        simp [Layout.allocWrapper, layoutOf]; omega
      rw [cellsConsumed_fun_none adm.consuming hge] at hs
      cases hs
    · rw [isPackedGet_allocWrapper P hidx] at hp
      cases hp

/-- **`ArgsFit` at an empty width list** (every operand tagged), over tables `R`, word
definitions `W` and shape certificates `cert = certL` taken as plain variables: no operand is
word-defined, so a raw `.w64` operand holds a natural below `2^63` (`fit_of_keepsRaw`). -/
theorem argsFit_nil_of_keeps {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert certL : Fir.Shape.ShapeCert} {f : Nat} {H : Own.Heap true} {ρ : Own.Env}
    {sourceEnv : Fir.Env} (hcert : certL = cert)
    (keeps : ∀ y w, R.varWidth f y = some w →
      NatCells.keepsRaw w ((cert.fn f).var y) (W.mem f y) = true)
    (envOk : Fir.Shape.EnvOk certL Fir.Shape.arrEnc (certL.fn f) sourceEnv) :
    ∀ (as : List Fir.Arg) (vs : List Own.RVal), (∀ a ∈ as, ¬ NatCells.WordOperand W f a) →
      (∀ y v, Fir.Arg.var y ∈ as → ρ.get? y = some v →
        ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v w) →
      Own.evalArgs ρ as = some vs → ArgsFit R f [] as vs
  | [], vs, _, _, h => by
    simp only [Own.evalArgs, Option.some.injEq] at h
    subst h
    exact .nil []
  | a :: as, vs, hw, hd, h => by
    cases ha : Own.evalArg ρ a with
    | none => simp [Own.evalArgs, ha] at h
    | some v =>
      cases has : Own.evalArgs ρ as with
      | none => simp [Own.evalArgs, ha, has] at h
      | some vs' =>
        have hvs : v :: vs' = vs := by simpa [Own.evalArgs, ha, has] using h
        subst hvs
        refine .cons (fun y hy h64 n hv => ?_) (argsFit_nil_of_keeps hcert keeps envOk as vs'
          (fun a' h' => hw a' (List.mem_cons_of_mem _ h'))
          (fun y v hy => hd y v (List.mem_cons_of_mem _ hy)) has)
        subst hy hv
        obtain ⟨w, hw', hden⟩ := hd y _ List.mem_cons_self (by simpa [Own.evalArg] using ha)
        have hmem : W.mem f y = false := by
          cases hm : W.mem f y with
          | false => rfl
          | true => exact absurd ⟨y, rfl, hm⟩ (hw _ List.mem_cons_self)
        subst hcert
        have hk := keeps y .w64 h64
        rw [hmem] at hk
        exact (fit_of_keepsRaw hk hden (envOk y w hw') n rfl).2

/-- **A constructor value is bound tagged**: a raw width at `x` would make `x`'s shape a natural
one. Over tables `R`, word definitions `W` and shape certificates `cert = certL` taken as plain
variables. -/
theorem tagged_of_keeps_ctor {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert certL : Fir.Shape.ShapeCert} {f : Nat} {x : Fir.Var} {c : Fir.CtorInfo}
    {ws : List Fir.Val} (hcert : certL = cert)
    (keeps : ∀ w, R.varWidth f x = some w →
      NatCells.keepsRaw w ((cert.fn f).var x) (W.mem f x) = true)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn f).var x) (.ctor c ws)) :
    R.varWidth f x = none := by
  subst hcert
  cases hwx : R.varWidth f x with
  | none => rfl
  | some sw =>
    have hk := keeps sw hwx
    simp only [NatCells.keepsRaw, Bool.and_eq_true] at hk
    obtain ⟨n, hn, -⟩ := Fir.Proof.Shape.valOk_natLt_inv
      (Fir.Proof.Shape.leSound Fir.Shape.arrEnc _ _ _ _ hk.1 hvalOk)
    cases hn


/-- **Taken operands avoid the private locations**: a location of `priv` that no available
register holds is referenced by none of the values the operands evaluate to. -/
theorem cells_takeArgs_noPriv {Γ Γ₁ : Ctx} {ρo : Own.Env} {priv : Nat → Prop}
    (hpriv : ∀ l, priv l → ∀ x, Γ.avail x = true → ρo.get? x ≠ some (.loc l))
    {args : List Fir.Arg} {vs : List Own.RVal}
    (hev : Own.evalArgs ρo args = some vs) (ht : Γ.takeArgs args = .ok Γ₁) :
    ∀ l, priv l → Own.Rc.refsIn l vs = 0 := by
  intro l hl
  by_cases hnz : Own.Rc.refsIn l vs = 0
  · exact hnz
  · exfalso
    have hmem : Own.RVal.loc l ∈ vs := Own.Plain.mem_of_refsIn_pos (by omega)
    have hfind : ∀ (as' : List Fir.Arg) (vs' : List Own.RVal) (Γa Γb : Ctx),
        Own.evalArgs ρo as' = some vs' → Γa.takeArgs as' = .ok Γb →
        Own.Plain.Ctx.Weaker Γa Γ → Own.RVal.loc l ∈ vs' → False := by
      intro as'
      induction as' with
      | nil => intro vs' _ _ hev' _ _ hm'; simp [Own.evalArgs] at hev'; subst hev'; cases hm'
      | cons a as'' ih =>
        intro vs' Γa Γb hev' hta' hwa hm'
        cases ha : Own.evalArg ρo a with
        | none => simp [Own.evalArgs, ha] at hev'
        | some v0 =>
          cases has : Own.evalArgs ρo as'' with
          | none => simp [Own.evalArgs, ha, has] at hev'
          | some vs'' =>
            have : v0 :: vs'' = vs' := by simpa [Own.evalArgs, ha, has] using hev'
            subst this
            simp only [Own.Plain.Ctx.takeArgs] at hta'
            cases hta0 : Γa.takeArg a with
            | error _ => rw [hta0] at hta'; cases hta'
            | ok Γm =>
              rw [hta0] at hta'
              rcases List.mem_cons.mp hm' with hEq | hm''
              · subst hEq
                cases a with
                | lit _ | erased => simp [Own.evalArg] at ha
                | var y =>
                  have havy : Γa.avail y = true := by
                    rcases Own.Plain.Ctx.take_ok hta0 with ⟨hi', _⟩ | ⟨_, n, hn, _⟩
                    · simp [Own.Plain.Ctx.avail_eq, hi']
                    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
                  exact hpriv l hl y (hwa.avail havy) ha
              · exact ih vs'' Γm Γb has hta' ((Own.Plain.Ctx.takeArg_weaker hta0).trans hwa) hm''
    exact hfind args vs Γ Γ₁ hev ht (Own.Plain.Ctx.Weaker.refl Γ) hmem

/-- **The shapes at `x := ctor args`** (`ctor` with fields), over a plain layout `L`: from the
shape state of `.bind x (.ctor ctor args) k`, the shape facts of `k` with `x` bound, the
constructor value's shape at `x`'s declared shape, and the representation of the new cell at
that shape in the model after the allocation (`hnoArr`, `hctor`, the operands' representations
`hargRep`). -/
theorem cellsShape_ctor_bind {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} {k : Own.Plain.Code}
    {logical : List Fir.Val} {fields : List Own.RVal} {value : Own.RVal}
    {rep : RawW.RepModel Own.RVal}
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.ctor ctor args) k))
    (hwf : L.cert.WF)
    (hallBoxed : Fir.ShapeInfer.allBoxedTableOk L.cert
      (Fir.ShapeInfer.allBoxedTable L.cert) = true)
    (evaluation : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical))
    (argsArity : args.length = ctor.arity) (positive : 0 < ctor.arity)
    (ownArgs : Own.evalArgs ownedEnv args = some fields)
    (hnoArr : rep.asArr value = none) (hctor : rep.asCtor value = some (ctor.key, fields))
    (hargRep : ∀ a v, a ∈ args → Own.evalArg ownedEnv a = some v →
      RawW.ValRepOk L.cert rep (Fir.Shape.argShape (L.cert.fn f) a) v) :
    (∃ fs : Fir.Shape.FunShapes,
      FsRefines fs (L.cert.fn f) ∧
      CellsCodeOk F L fs (sourceEnv.insert x (.ctor ctor logical)) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs (sourceEnv.insert x (.ctor ctor logical))) ∧
    Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) (.ctor ctor logical) ∧
    RawW.ValRepOk L.cert rep ((L.cert.fn f).var x) value := by
  obtain ⟨fs, href, hco0, henvFs⟩ := hshape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F L.cert fs
      (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)) := by
    rcases hco0 with hco | ⟨_, _, _, _, _, hcase, _⟩
    · exact hco
    · cases hcase
  cases hcodeOk with | bind hrhsOk hkOk =>
  have hvalOkFs : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc (fs.var x) (.ctor ctor logical) :=
    Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk evaluation
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  refine ⟨⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩,
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ _ (href.var_le x) hvalOkFs, ?_⟩
  have hflRhs := hflows.1
  have hctorShape : ∀ {r τ}, Fir.Shape.RhsOk F L.cert fs r τ → r = .ctor ctor args →
      τ = .any ∨
      (∃ d D fl, τ = .data d ∧ L.cert.data? d = some D ∧ (ctor.key, fl) ∈ D.ctors ∧
        Fir.Shape.ArgsOk fs args fl) ∨
      (∃ σ₁ σ₂, τ = .fn σ₁ σ₂) := by
    intro r τ hr hEq
    induction hr with
    | ctorData hD hmem hargs => cases hEq; exact .inr (.inl ⟨_, _, _, rfl, hD, hmem, hargs⟩)
    | ctorEnum _ _ => cases hEq; simp at argsArity; omega
    | ctorFn _ => cases hEq; exact .inr (.inr ⟨_, _, rfl⟩)
    | ctorAny => cases hEq; exact .inl rfl
    | @weaken _ _ τ' _ hle ih =>
      rcases ih hEq with rfl | ⟨d, D, fl, rfl, hD, hmem, hargs⟩ | ⟨σ₁, σ₂, rfl⟩
      · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
      · cases τ' with
        | any => exact .inl rfl
        | data d' =>
          have : d = d' := by simpa [Shape.Shape.le] using hle
          subst this; exact .inr (.inl ⟨d, D, fl, rfl, hD, hmem, hargs⟩)
        | _ => simp [Shape.Shape.le] at hle
      · cases τ' with
        | any => exact .inl rfl
        | fn a b => exact .inr (.inr ⟨a, b, rfl⟩)
        | _ => simp [Shape.Shape.le] at hle
    | _ => cases hEq
  rcases hctorShape hrhsOk rfl with hAny | ⟨d, D, fl, hData, hD, hmem, hargsOk⟩ | ⟨σ₁, σ₂, hFn⟩
  · have hAny0 : (L.cert.fn f).var x = .any :=
      (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
    rw [hAny0] at hflRhs ⊢
    exact .any (.ctor hnoArr hctor
      (reuse_args_allBoxed_of_flow_any hallBoxed hflRhs ownArgs hargRep))
  · have hData0 : (L.cert.fn f).var x = .data d :=
      (href.var_eq_of_not_natLt x (fun _ h => by rw [hData] at h; cases h)).symm.trans hData
    rw [hData0] at hflRhs ⊢
    have hcf : Fir.Shape.ctorFields D ctor.key = some fl := by
      unfold Fir.Shape.ctorFields
      cases hf : D.ctors.find? (·.1 == ctor.key) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf (ctor.key, fl) hmem
        simp at hnone
      | some pair =>
        have hm2 := List.mem_of_find?_eq_some hf
        have hk2 : pair.1 = ctor.key := beq_iff_eq.mp
          (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == ctor.key) hf)
        have heqFl : pair.2 = fl := hwf d D hD ctor.key pair.2 fl (hk2 ▸ hm2) hmem
        simp [heqFl]
    simp only [hD, Option.bind_some, hcf] at hflRhs
    exact .data hD hmem hnoArr hctor
      (reuse_args_valRepOk_of_flow href hallBoxed hargsOk hflRhs ownArgs hargRep)
  · have hFn0 : (L.cert.fn f).var x = .fn σ₁ σ₂ :=
      (href.var_eq_of_not_natLt x (fun _ h => by rw [hFn] at h; cases h)).symm.trans hFn
    rw [hFn0] at hflRhs ⊢
    exact .fn (.ctor hnoArr hctor
      (reuse_args_allBoxed_of_flow_any hallBoxed hflRhs ownArgs hargRep))

/-- **The activation after a binding `x := r` that moves the heap** (`H` to `H'`, `addresses` to
`addresses'`): the activation of `.bind x r k` with the context's step, and the owned state,
typing, layout, frame, shape state and reuse slots of `k` with `x` bound. -/
theorem cells_heap_bind_activation {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp : Lir.Program}
    {H H' : Own.Heap true} {addresses addresses' : AddressMap} {mem mem' : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots owned' : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {x : Fir.Var}
    {r : Fir.Rhs} {k : Own.Plain.Code} {logical : Fir.Val} {value : Own.RVal} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target after : Lir.Frame}
    {tail : List Cfg.Instr} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses mem external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x r k) bound function source
      target borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns
      retDun jDuns)
    (fresh : x ∉ live)
    (hbindStep : Own.Plain.bindStep Γ x r borrows uniqs F.ctors true = .ok Γ')
    (uok : ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors))
    (state : Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
      (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex Δ sourceJoins ownedJoins
      borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs strictCtor0 duns retDun
      jDuns)
    (typed : checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 true duns
      retDun jDuns = .ok ())
    (layout : At F P { source with rest := tail, env := source.env.insert x value }
      (ownedEnv.insert x value) ownedJoins k rslots)
    (frame : CellsFrameState F P pairs slow lp addresses' H' bound function
      { source with rest := tail, env := source.env.insert x value } after uniqSets)
    (shape : CellsShapeState F (cellsL F P) H' addresses' mem' source.fn Γ'
      (sourceEnv.insert x logical) (ownedEnv.insert x value) sourceJoins ownedJoins k)
    (scope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    (running : after.dsts = []) (slotsNonArr : SlotsNonArr H' Γ' rslots) :
    CellsActivation F P pairs slow lp H' addresses' mem' external (live ++ [x]) Γ' Δ
      (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex sourceJoins ownedJoins k
      bound function { source with rest := tail, env := source.env.insert x value } after
      borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets
      (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors) strictCtor0 duns retDun
      jDuns where
  owned := state
  typed := typed
  layout := layout
  frame := frame
  shape := shape
  scope := scope
  running := running
  noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
  joinsNoToList := before.joinsNoToList
  uok := uok
  uniqSetsOk := before.uniqSetsOk.2
  joinsUniqOk := before.joinsUniqOk
  uniqDecsOk := before.uniqDecsOk.bind
  joinsDecsOk := before.joinsDecsOk
  projNotIn := before.projNotIn.of_bindStep (r := r) (nc := true)
    (projOf_none_of_fresh before.owned fresh).1 hbindStep
  slotsNonArr := slotsNonArr
  user := before.user

/-- **`cells_alloc_step` at the frame `source` whose rest is `x := g as` followed by `rest'`**,
over plain tables `R`, for an allocation wrapper `g` with no width list: the operands' fit from
`argsFit_nil_of_keeps`, the registers known immediate kept by `immVarsOf_bind`. -/
theorem cells_alloc_call_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {x g p : Nat} {as : List Fir.Arg} {rest' : List Cfg.Instr}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp { source with rest := .bind x (.fir (.call g as)) :: rest' }
      target)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    {b : Cfg.Block} (hb : b ∈ fd.blocks) (hi : Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body)
    (hnil : R.paramWidths g 0 = []) (hret : R.retWidth g = none)
    (hxTagged : R.varWidth source.fn x = none)
    {ctor : Fir.CtorInfo} (hpos : 0 < ctor.arity) (hsmall : ctor.arity ≤ Rt.maxFields)
    (htag : ctor.tag ≤ Rt.maxTag) (hneArr : ctor.key ≠ .arr)
    (hnobj : ctor.nobj = ctor.arity) (hnsc : ctor.nscalar = 0)
    (hshared : ctor.fieldKinds = List.replicate ctor.arity .shared)
    (hwrap : lp.funcs[g]? = some (allocationWrapper p ctor.arity))
    (hproc : lp.funcs[p]? = some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)))
    {ok : Own.Body → Prop}
    {fields : List Own.RVal} (hargs : Own.evalArgs source.env as = some fields)
    (hlen : fields.length = ctor.arity)
    {H : Own.Heap true} {cert certL : Fir.Shape.ShapeCert} {sourceEnv : Fir.Env}
    (hcert : certL = cert)
    (keeps : ∀ y w, R.varWidth source.fn y = some w →
      NatCells.keepsRaw w ((cert.fn source.fn).var y) (W.mem source.fn y) = true)
    (envOk : Fir.Shape.EnvOk certL Fir.Shape.arrEnc (certL.fn source.fn) sourceEnv)
    (wordFree : ∀ a ∈ as, ¬ NatCells.WordOperand W source.fn a)
    (hden : ∀ y v, Fir.Arg.var y ∈ as → source.env.get? y = some v →
      ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v w)
    {addresses : AddressMap} (okNew : ok { ctor, fields })
    {mem : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : SlowHeap ok H addresses mem (fun k => ext k + Own.Rc.refsIn k fields) ctx base bump
      limit regionBytes slots lists)
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {bound : Nat} (supply : bound ≤ supOf fd) (real : x < bound)
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (hwl : W.mem source.fn x = false)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (cost : Nat) (mem' : X86.Memory) (addresses' : AddressMap) (bump' : Lir.Word)
        (slots' : List Slot) (lists' : Nat → List Lir.Word) (after : Lir.Frame), after.dsts = [] ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      SlowStep ok H addresses mem (H.alloc .rc { ctor, fields }).2 addresses' mem'
        (fun k => ext k + Own.Rc.refsIn k [(H.alloc .rc { ctor, fields }).1]) ctx base bump' limit
        regionBytes slots' lists' ∧
      CellsCursor R P lp { source with rest := rest' } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := rest', env := source.env.insert x (H.alloc .rc { ctor, fields }).1 }
        after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  have fit : ArgsFit R source.fn (R.paramWidths g 0) as fields := by
    rw [hnil]
    exact argsFit_nil_of_keeps hcert keeps envOk as fields wordFree hden hargs
  have hparams : ∀ w ∈ R.paramWidths g 0, w = none := by
    rw [hnil]; intro w hw; cases hw
  have himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd)
      (source.env.insert x (H.alloc .rc { ctor, fields }).1) :=
    immVarsOf_bind (T := ownTables R.base) (H := H) hdefs env.raws env.imm hb hi trivial
  exact cells_alloc_step (source := { source with rest := .bind x (.fir (.call g as)) :: rest' })
    lookup cursor rfl hparams hret hxTagged hpos hsmall htag hneArr hnobj hnsc hshared hwrap hproc
    hargs hlen fit okNew (fun y u hy hu => env.imm y u (by rw [← himmT]; exact hy) hu) heap
    bounded supply real (env.withRest _) himm (fun h => by rw [hwl] at h; cases h) running callers

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`x := ctor args; k` with a constructor with fields on the cells route** (the analogue of
`arr_allocation_result`), through `cells_alloc_step`. Two program-level facts are hypotheses:
`wordFree`, no word-defined operand at a call with no width list (the word-boxing gate), and
`retained`, a slow step keeps the address of every old location. -/
theorem cells_alloc_wrapper_result (facts : CellsFunFacts F bodies P pairs slow)
    (wordFree : ∀ f fd, (consumed P pairs).fun? f = some fd → ∀ b ∈ fd.blocks,
      ∀ x g as, Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body →
      (cellsTablesOf F P pairs slow).paramWidths g 0 = [] →
      ∀ a ∈ as, ¬ NatCells.WordOperand (cellsW F P) f a)
    (retained : ∀ {ok : Own.Body → Prop} {H H' : Own.Heap true} {addresses addresses' : AddressMap}
      {mem mem' : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
      {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word},
      SlowStep ok H addresses mem H' addresses' mem' ext ctx base bump limit regionBytes slots
        lists → ∀ l, l < H.size → addresses' l = addresses l)
    (x : Fir.Var) (ctor : Fir.CtorInfo) (args : List Fir.Arg) (positive : 0 < ctor.arity) :
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.ctor ctor args)) := by
  intro adm prog sourceJoins k next H addresses external retUniq priv rslots slotVals
    jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction
    function source target memory context base bump limit regionBytes slots lists callers
    sourceLookup before heap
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
      .ok Γ' := by
    rw [← hstepN]; rfl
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
  -- the consumed code at the cursor
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  cases hcons : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      (.bind x (.alloc ctor args .shared)) (arrUniqSetsOf F bodies borrows uniqs true) true
      true with
  | error e =>
    simp [List.mapM_cons, hcons, bind, Except.bind] at hmap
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
    intro htail
    subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'
    exact hbody
  -- the wrapper and its procedure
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
  -- shapes and widths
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
  have hkeeps : ∀ y w, (cellsTablesOf F P pairs slow).varWidth source.fn y = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y w h =>
    facts.keepsVar source.fn y w ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hxTagged : (cellsTablesOf F P pairs slow).varWidth source.fn x = none :=
    tagged_of_keeps_ctor (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert) (f := source.fn) (x := x)
      (cellsL_cert F P) (fun w h => hkeeps x w h) hvalOk
  have hwl : (cellsW F P).mem source.fn x = false :=
    cells_allocWrapper_notWord adm facts hrange lookup hb hidx hi
  have hden : ∀ y v, Fir.Arg.var y ∈ args → source.env.get? y = some v →
      ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v w := by
    intro y v hy hv
    obtain ⟨v', w', hv', hw', hd⟩ := before.owned.den y (arr_takeArgs_avail taken y hy)
    rw [sub y v' hv'] at hv
    cases hv
    exact ⟨w', hw', hd⟩
  -- the heap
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
  rcases cells_alloc_call_step (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (source := source) (x := x) (as := args) (rest' := rest') (cert := (cellsArrL F).cert)
      (certL := (cellsL F P).cert) (sourceEnv := sourceEnv) (H := H)
      lookup cursor hdefs himmT hb hi habi.1 habi.2 hxTagged positive hsmall htag hneArr hnobj
      hnsc hshared hwrap hproc frameArgs arity (cellsL_cert F P) hkeeps before.shape.envOk
      (wordFree source.fn function lookup block hb x _ args hi habi.1) hden hbodyOk inv
      before.frame.bounded supply real before.frame.env hwl before.running callers with
    ⟨cost, mem', addresses', bump', slots', lists', after, hdsts, trace, hstep, hcur, henv⟩ |
      failed
  rotate_left
  · exact CellsResultAt.of_failsHeap failed
  let allocated := H.alloc .rc { ctor, fields }
  have hsize : allocated.2.size = H.size + 1 := by
    dsimp only [allocated]; rw [Own.Proof.alloc_size]
  have hfst : allocated.1 = .loc H.size := by
    dsimp only [allocated]; rw [Own.Proof.alloc_fst]
  have hbounded' : Own.Plain.EnvBounded allocated.2.size source.env := fun z v hz =>
    (before.frame.bounded z v hz).mono (by omega)
  have hvalBnd : Own.Plain.Bounded allocated.2.size allocated.1 := by
    rw [hfst]; show H.size < allocated.2.size; omega
  have frame := cells_bind_frame (H := allocated.2) (value := allocated.1)
    (bound := funcFirst bodies source.fn sourceFunction) lookup hrest' hcur henv blockLookup
    hlast (fun _ _ h => by cases h) hbounded' hvalBnd before.frame.compatible trivial
  -- the owned state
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
    dsimp only [allocated]
    rw [Own.Rc.edgeCount_alloc]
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
  -- shapes after the allocation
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
  have hshape' := CellsShapeState.bind_update
    (Γ' := (Γ₁.addUniqOwn x).markDun x (Γ.allDun args))
    before.shape heap.arr.ready heap.arr.ordered hstep.kinds hlb
    (fun z v hz => before.frame.bounded z v (sub z v hz)) hnextCode hvalOk
    hresRep (fun z hne hz => weaker.avail (arr_ctx_addUniqOwn_avail_ne hne hz))
    (fun z v hne ha hz => by
      obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
      rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
      have : v' = v := Option.some.inj (hv'.symm.trans hz)
      subst this
      exact ⟨w', hdw⟩)
  -- the activation, the heap, the result
  have activation := cells_heap_bind_activation before fresh hbindStep
    (before.uok.bindStep (borrows := borrows) hbindOrig
      (fun y hu hi => (before.owned.uniqOk y hu).1 hi)) state typed
    (continuation allocated.1) frame hshape' bodyScope hdsts
    (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
      rw [rset_bindStep (r := .ctor ctor args) (nc := true) hbindStep] at hs; exact hs))
  have inv' := hstep.inv
  have hext' : (fun l => Own.Rc.holdRoots external (owned₁ ++ slotVals) l +
      Own.Rc.refsIn l [allocated.1]) =
      Own.Rc.holdRoots external ((allocated.1 :: owned₁) ++ slotVals) := by
    funext l
    simp only [Own.Rc.holdRoots, List.cons_append, Own.Rc.refsIn_append, Own.Rc.refsIn]; omega
  rw [hext'] at inv'
  have heap' := (CellsHeapState.of_slowHeap inv').1
  exact CellsResultAt.prefix trace hreach (hprivLoc.mono (fun _ h => Or.inl h))
    ⟨by rw [Own.Proof.alloc_size]; omega, fun l hl => retained hstep l hl⟩ hlb hstep.kinds
    (by omega)
    (next allocated.2 addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
      (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors) (live ++ [x]) _ Δ
      (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1)
      (allocated.1 :: owned₁) lex ownedJoins sourceFunction function
      { source with rest := tail, env := source.env.insert x allocated.1 } after mem' context
      base bump' limit regionBytes slots' lists' callers sourceLookup activation heap')

/-- **`x := ctor args; k` on the cells route**, field-less or not: `AllocResultSpec`, under the
two program-level hypotheses of `cells_alloc_wrapper_result`. -/
theorem cells_alloc_result (facts : CellsFunFacts F bodies P pairs slow)
    (wordFree : ∀ f fd, (consumed P pairs).fun? f = some fd → ∀ b ∈ fd.blocks,
      ∀ x g as, Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body →
      (cellsTablesOf F P pairs slow).paramWidths g 0 = [] →
      ∀ a ∈ as, ¬ NatCells.WordOperand (cellsW F P) f a)
    (retained : ∀ {ok : Own.Body → Prop} {H H' : Own.Heap true} {addresses addresses' : AddressMap}
      {mem mem' : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
      {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word},
      SlowStep ok H addresses mem H' addresses' mem' ext ctx base bump limit regionBytes slots
        lists → ∀ l, l < H.size → addresses' l = addresses l) :
    AllocResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x ctor args
  rcases Nat.eq_zero_or_pos ctor.arity with zero | positive
  · exact cells_fieldless_result facts x ctor args zero
  · exact cells_alloc_wrapper_result facts wordFree retained x ctor args positive

end

end IxCC.Cfg.Rc.Proof.Array.Cells
