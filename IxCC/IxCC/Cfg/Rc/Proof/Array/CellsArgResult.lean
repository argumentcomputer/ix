import IxCC.Cfg.Rc.Proof.Array.CellsRowHelpers
import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGates

/-! # The argument row of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_arg_result`: `ArgResultSpec`, through `CellsCursor.step_arg`, with the shape facts at the
binding (`cellsShape_arg_bind`) and the operand's fit (`argFit_of_keeps`) as lemmas over plain
layouts and tables. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- **The shapes at `x := a`**: from the shape state of `.bind x (.arg a) k`, the shape facts of
`k` with `x` bound, the bound value's shape at `x`'s declared shape, and the representation of the
operand's value at that shape. -/
theorem cellsShape_arg_bind {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {arg : Fir.Arg} {k : Own.Plain.Code} {logical : Fir.Val} {value : Own.RVal}
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.arg arg) k))
    (hwf : L.cert.WF)
    (hallBoxed : Fir.ShapeInfer.allBoxedTableOk L.cert
      (Fir.ShapeInfer.allBoxedTable L.cert) = true)
    (evaluation : Fir.evalRhs F sourceEnv (.arg arg) = .ok logical)
    (lexicalArg : Own.evalArg ownedEnv arg = some value)
    (hargAvail : ∀ y, arg = .var y → Γ.avail y = true) :
    (∃ fs : Fir.Shape.FunShapes,
      FsRefines fs (L.cert.fn f) ∧
      CellsCodeOk F L fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs (sourceEnv.insert x logical)) ∧
    Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) logical ∧
    RawW.ValRepOk L.cert (arrRepModel H addresses mem) ((L.cert.fn f).var x) value := by
  obtain ⟨fs, href, hco0, henvFs⟩ := hshape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F L.cert fs
      (.bind x (.arg arg) (Own.Plain.eraseCode k)) := by
    rcases hco0 with hco | ⟨_, _, _, _, _, hcase, _⟩
    · exact hco
    · cases hcase
  cases hcodeOk with | bind hrhsOk hkOk =>
  have hvalOkFs : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc (fs.var x) logical :=
    Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk evaluation
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have hargLe : ShapeLeRep (Fir.Shape.argShape fs arg) ((L.cert.fn f).var x) := by
    have rec_le : ∀ {r τ}, Fir.Shape.RhsOk F L.cert fs r τ → r = .arg arg →
        ShapeLeRep (Fir.Shape.argShape fs arg) τ := by
      intro r τ hr hEq
      induction hr with
      | arg ha =>
        cases hEq
        exact ShapeLeRep.of_le (by
          cases ha with | var h => exact h | nat h => exact h | str => rfl | erased h => exact h)
      | weaken _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
      | _ => cases hEq
    exact ShapeLeRep.trans (rec_le hrhsOk rfl) (ShapeLeRep.of_le (href.var_le x))
  exact ⟨⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩,
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ _ (href.var_le x) hvalOkFs,
    href.flowOkRep_sound_rep hallBoxed hargLe hflows.1
      (cellsShape_arg_valRepOk hshape lexicalArg hargAvail)⟩

/-- The boxing clause of `x := a`: a tagged `x` takes no word-defined register. -/
theorem argBox_of_boxInstrOk {R : Rt.NatCells.CellTables} {L : Raw.ArrLayout}
    {S : Src.NatMap IxCC.Shape.Shape} {W : WordDefs.WordDefs} {f : Nat} {x : Fir.Var}
    {arg : Fir.Arg} (h : NatCells.BoxInstrOk R.toRawTables L S W f (.bind x (.fir (.arg arg)))) :
    R.varWidth f x = none → ∀ y, arg = .var y → W.mem f y = false := by
  intro hwx y hy
  subst hy
  cases hm : W.mem f y with
  | false => rfl
  | true => exact absurd ⟨y, rfl, hm⟩ (h hwx)

/-- **`ArgFit` at a binding `x := a`**, over tables `R`, word definitions `W` and shape
certificates `cert = certL` taken as plain variables: the raw registers pass `keepsRaw`, a tagged
`x` has no word-defined operand, and the bound value has `x`'s shape. -/
theorem argFit_of_keeps {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert certL : Fir.Shape.ShapeCert} {f : Nat} {x : Fir.Var} {arg : Fir.Arg}
    {value : Own.RVal} {logical : Fir.Val} {H : Own.Heap true} {sourceEnv : Fir.Env}
    (hcert : certL = cert)
    (keeps : ∀ y w, R.varWidth f y = some w →
      NatCells.keepsRaw w ((cert.fn f).var y) (W.mem f y) = true)
    (box : R.varWidth f x = none → ∀ y, arg = .var y → W.mem f y = false)
    (envOk : Fir.Shape.EnvOk certL Fir.Shape.arrEnc (certL.fn f) sourceEnv)
    (sourceArg : arg.eval sourceEnv = some logical) (hden : Own.Proof.Den H value logical)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn f).var x) logical)
    (hword : W.mem f x = true → NatCells.WordLits.IsWord value) :
    ArgFit R f (R.varWidth f x) arg value := by
  subst hcert
  cases hwx : R.varWidth f x with
  | none =>
    intro y hy hy64 n hv
    have hwf := box hwx y hy
    subst hy hv
    have hk := keeps y .w64 hy64
    rw [hwf] at hk
    exact (fit_of_keepsRaw hk hden (envOk y logical sourceArg) n rfl).2
  | some sw =>
    obtain ⟨n, hn, hlt, -⟩ := instr_rawFit (keeps x sw hwx) hden hvalOk hword
    exact ⟨n, hn, hlt⟩

/-- A block that is not fused has nothing to say past its last instruction. -/
theorem FusedDoneCells.of_notFusable {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {block : Cfg.Block} {H : Own.Heap true} {source : Cfg.Frame}
    (h : fusable R.base (useCounts fd) block = none) : FusedDoneCells R fd block H source := by
  intro init c a a' hf
  rw [h] at hf
  cases hf

/-- A block that is not fused tests no word past its last instruction. -/
theorem TestedWord.of_notFusable {R : Rt.NatCells.CellTables} {fd : Cfg.Fun} {block : Cfg.Block}
    {addresses : AddressMap} {source : Cfg.Frame} {target : Lir.Env}
    (h : fusable R.base (useCounts fd) block = none) :
    TestedWord R fd block addresses source target := by
  intro init c a a' hf
  rw [h] at hf
  cases hf

/-- **The frame after a binding `x := r`** (`r` not a primitive): the step's cursor at the
consumed rest and its register relation, the source env with `x` bound to a bounded,
constructor-compatible value; the block is fused only if an instruction follows the binding. -/
theorem cells_bind_frame {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp : Lir.Program} {addresses : AddressMap}
    {H : Own.Heap true} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {after : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets} {x : Nat} {r : Own.Rhs}
    {value : Own.RVal} {tail rest' pre : List Cfg.Instr} {block : Cfg.Block}
    (lookup : (consumed P pairs).fun? source.fn = some function)
    (hrest' : tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      instr uniqSets true true) = .ok rest')
    (hcur : CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
      { source with rest := rest', env := source.env.insert x value } after)
    (henv : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses bound
      { source with rest := rest', env := source.env.insert x value } after.env)
    (blockLookup : function.blocks[source.blk]? = some block)
    (hlast : tail = [] → pre ++ [Cfg.Instr.bind x r] = block.body)
    (hr : ∀ op as, r ≠ .fir (.prim op as))
    (below63 : Below63Env (cellsTablesOf F P pairs slow) source.fn source.env)
    (hval63 : (cellsTablesOf F P pairs slow).below63 source.fn x = true → ImmVal value)
    (bounded : Own.Plain.EnvBounded H.size source.env) (hvalBnd : Own.Plain.Bounded H.size value)
    (compatible : ArrFusedCtorOk (arrTablesOf P pairs)
      (Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function) source.env)
    (hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) value) :
    CellsFrameState F P pairs slow lp addresses H bound function
      { source with rest := tail, env := source.env.insert x value } after uniqSets := by
  have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) block' = none := by
    intro hempty block' hblock'
    rw [blockLookup] at hblock'
    cases hblock'
    cases hf : fusable (cellsTablesOf F P pairs slow).base (useCounts function) block with
    | none => rfl
    | some q =>
      obtain ⟨init, c, a, a'⟩ := q
      exact absurd hf (notFusable_of_last (hlast hempty) hr init c a a')
  have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
    intro z v hz
    by_cases hzx : z = x
    · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
    · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact bounded z v hz
  refine {
    lookup := lookup
    cursor := ⟨rest', hrest', hcur⟩
    env := henv.withRest tail
    below63 := below63.insert hval63
    bounded := hbound'
    compatible := compatible.bind x hvalCtor
    fused := fun block' hblock' => ?_
    tested := fun block' hblock' => ?_ }
  · cases tail with
    | nil => exact FusedDoneCells.of_notFusable (hnf rfl block' hblock')
    | cons _ _ => exact FusedDoneCells.of_rest (by simp)
  · cases tail with
    | nil => exact TestedWord.of_notFusable (hnf rfl block' hblock')
    | cons _ _ => exact TestedWord.of_rest (by simp)

/-- **The activation after a binding `x := r`**: the activation of `.bind x r k` with the context's
step, and the owned state, typing, layout, frame and shape state of `k` with `x` bound. -/
theorem cells_bind_activation {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp : Lir.Program} {H : Own.Heap true}
    {addresses : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {live : List Fir.Var} {Γ Γ' : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots owned' : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {x : Fir.Var} {r : Fir.Rhs} {k : Own.Plain.Code}
    {logical : Fir.Val} {value : Own.RVal} {bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target after : Lir.Frame} {tail : List Cfg.Instr}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses mem external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x r k) bound function source
      target borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns
      retDun jDuns)
    (fresh : x ∉ live)
    (hbindStep : Own.Plain.bindStep Γ x r borrows uniqs F.ctors true = .ok Γ')
    (uok : ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors))
    (state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x]) Γ'
      (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex Δ sourceJoins ownedJoins
      borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs strictCtor0 duns retDun
      jDuns)
    (typed : checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 true duns
      retDun jDuns = .ok ())
    (layout : At F P { source with rest := tail, env := source.env.insert x value }
      (ownedEnv.insert x value) ownedJoins k rslots)
    (frame : CellsFrameState F P pairs slow lp addresses H bound function
      { source with rest := tail, env := source.env.insert x value } after uniqSets)
    (shape : CellsShapeState F (cellsL F P) H addresses mem' source.fn Γ'
      (sourceEnv.insert x logical) (ownedEnv.insert x value) sourceJoins ownedJoins k)
    (scope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    (running : after.dsts = []) :
    CellsActivation F P pairs slow lp H addresses mem' external (live ++ [x]) Γ' Δ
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
  slotsNonArr := before.slotsNonArr.of_rset_sub (fun s hs => by
    rw [rset_bindStep (r := r) (nc := true) hbindStep] at hs; exact hs)
  user := before.user

/-- **`CellsCursor.step_arg` at the frame `source` whose rest is `x := a` followed by `rest'`**,
over plain tables `R`, with the operand's fit from `argFit_of_keeps`: the premises are stated at
`source` itself, and the conclusion keeps the facts the row reads. -/
theorem cells_arg_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {x : Nat} {a : Fir.Arg} {rest' : List Cfg.Instr}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp { source with rest := .bind x (.fir (.arg a)) :: rest' } target)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    {ok : Own.Body → Prop} {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd) (real : x < bound)
    {H : Own.Heap true} {v : Own.RVal}
    (effect : Own.Plain.evalRhs (ownTables R.base) source.env H (.arg a) = .ok (v, H))
    {cert certL : Fir.Shape.ShapeCert} {logical : Fir.Val} {sourceEnv : Fir.Env}
    (hcert : certL = cert)
    (keeps : ∀ y w, R.varWidth source.fn y = some w →
      NatCells.keepsRaw w ((cert.fn source.fn).var y) (W.mem source.fn y) = true)
    (box : R.varWidth source.fn x = none → ∀ y, a = .var y → W.mem source.fn y = false)
    (envOk : Fir.Shape.EnvOk certL Fir.Shape.arrEnc (certL.fn source.fn) sourceEnv)
    (sourceArg : a.eval sourceEnv = some logical) (hden : Own.Proof.Den H v logical)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn source.fn).var x) logical)
    (hword : W.mem source.fn x = true → NatCells.WordLits.IsWord v)
    {mem : X86.Memory} {ctx : Lir.Word} {ext : Nat → Nat} {base bump limit : Lir.Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Lir.Frame) (c : Nat) (mem' : X86.Memory) (bump' : Lir.Word) (slots' : List Slot)
        (lists' : Nat → List Lir.Word),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := rest', env := source.env.insert x v } after ∧
      CellsEnvRel R W fd addresses bound
        { source with rest := rest', env := source.env.insert x v } after.env ∧
      SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists') ∨
    FailsHeap lp (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
  rcases CellsCursor.step_arg (source := { source with rest := .bind x (.fir (.arg a)) :: rest' })
      lookup cursor rfl hfun hdefs himmT (env.withRest _) supply real effect
      (argFit_of_keeps hcert keeps box envOk sourceArg hden hvalOk hword) inv callers with
    ⟨-, ⟨after, c, mem', bump', slots', lists', -, hdsts, trace, hcur, henv, hstep, -⟩ |
      failed⟩
  · exact .inl ⟨after, c, mem', bump', slots', lists', hdsts, trace, hcur, henv, hstep⟩
  · exact .inr failed

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`x := a; k` on the cells route** (the analogue of `arr_argument_result`), through
`CellsCursor.step_arg`. -/
theorem cells_arg_result (facts : CellsFunFacts F bodies P pairs slow) :
    ArgResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x arg adm prog sourceJoins k next H addresses external retUniq priv rslots slotVals
    jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction
    function source target memory context base bump limit regionBytes slots lists callers
    sourceLookup before heap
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
  -- the program and the function
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  -- the consumed code at the cursor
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
  have hi : Cfg.Instr.bind x (.fir (.arg arg)) ∈ block.body := by
    rw [← hbody]; simp
  have hlast : tail = [] → pre ++ [Cfg.Instr.bind x (.fir (.arg arg))] = block.body := by
    intro htail
    subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'
    exact hbody
  -- shapes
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
  -- the model's step and the operand's fit
  have effect : Own.Plain.evalRhs (ownTables (cellsTablesOf F P pairs slow).base) source.env H
      (.arg arg) = .ok (value, H) := by
    simp [Own.Plain.evalRhs, Own.evalRhs, fullArg]
  have heffRc : Own.evalRhs .rc (ownTables (cellsTablesOf F P pairs slow).base) source.env H
      (.fir (.arg arg)) = .ok (value, H) := by
    simp [Own.evalRhs, fullArg]
  have hkeeps : ∀ y w, (cellsTablesOf F P pairs slow).varWidth source.fn y = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y w h =>
    facts.keepsVar source.fn y w ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hboxArg : (cellsTablesOf F P pairs slow).varWidth source.fn x = none →
      ∀ y, arg = .var y → (cellsW F P).mem source.fn y = false :=
    argBox_of_boxInstrOk (R := cellsTablesOf F P pairs slow) (W := cellsW F P) (f := source.fn)
      (x := x) (arg := arg)
      (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup block hb _ hi)
  -- the heap
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  rcases cells_arg_step (R := cellsTablesOf F P pairs slow) (W := cellsW F P) (source := source)
      (x := x) (a := arg) (rest' := rest') (v := value)
      (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert) (logical := logical)
      (sourceEnv := sourceEnv) lookup cursor hfun hdefs himmT before.frame.env supply
      real effect (cellsL_cert F P) hkeeps hboxArg before.shape.envOk sourceArg hdenRes hvalOk
      (FunOk.isWord_of_bind hfun before.frame.env.wl hb hi heffRc) inv callers with
    ⟨after, c, mem', bump', slots', lists', hdsts, trace, hcur, henv, hstep⟩ | failed
  · have hvalBnd : Own.Plain.Bounded H.size value := by
      cases arg with
      | var y => exact before.frame.bounded y value fullArg
      | lit _ | erased => cases fullArg; trivial
    have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) value := by
      cases arg with
      | var y =>
        have hlive : ¬ Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function y :=
          Rt.Proof.instr_live blockLookup hbody y
            (by simp [Cfg.Check.rhsVars, Cfg.Check.argVars])
        exact before.frame.compatible y value fullArg hlive
      | lit _ | erased => cases fullArg; trivial
    have frame := cells_bind_frame (H := H) (bound := funcFirst bodies source.fn
      sourceFunction) lookup hrest' hcur henv blockLookup hlast (fun _ _ h => by cases h)
      before.frame.below63 (cells_below63_immVal hdenRes hvalOk)
      before.frame.bounded hvalBnd before.frame.compatible hvalCtor
    have hEnvBnd : Own.Plain.EnvBounded H.size ownedEnv :=
      fun z v hz => before.frame.bounded z v (sub z v hz)
    have hresRep' : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem')
        (((cellsL F P).cert.fn source.fn).var x) value :=
      ValRepOk_preserve heap.arr.ready heap.arr.ordered hstep.kinds (LiveBack.refl H).2 hresRep
        ⟨logical, hdenRes⟩ hvalBnd
    have hshape' := CellsShapeState.bind_update before.shape heap.arr.ready heap.arr.ordered
      hstep.kinds (LiveBack.refl H) hEnvBnd hnextCode hvalOk hresRep' havailSub
      (fun z v hne ha hz => by
        obtain ⟨v', w', hv', _, hd⟩ := before.owned.den z (havailSub z hne ha)
        rw [hz] at hv'; cases hv'
        exact ⟨w', hd⟩)
    have activation := cells_bind_activation before fresh hbindStep
      (before.uok.bindStep hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)) state typed
      (continuation value) frame hshape' bodyScope hdsts
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
    have inv' := hstep.inv
    rw [← holdRoots_sameRefs refsAll] at inv'
    have heap' := (CellsHeapState.of_slowHeap inv').1
    exact CellsResultAt.prefix
      (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
          exact trace)
      (Own.Plain.ReachablePreserved.refl H external) Own.Plain.PrivPreserved.refl
      (HeapHistory.refl _ _) (LiveBack.refl H) hstep.kinds (by omega)
      (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
        (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors) (live ++ [x]) Γ' Δ
        (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
        sourceFunction function { source with rest := tail, env := source.env.insert x value }
        after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
        activation heap')
  · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

end

end IxCC.Cfg.Rc.Proof.Array.Cells
