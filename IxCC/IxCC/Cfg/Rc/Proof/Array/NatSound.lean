import IxCC.Cfg.Rc.Proof.Array.NatSteps
import IxCC.Cfg.Rc.Proof.Array.ControlSteps
import IxCC.Cfg.Rc.Proof.Array.Sound

/-! # End-to-End Soundness for the Unified Arbitrary-Precision `Nat` RC Route (`NatSound.lean`)

Completes **Obligations O10 (runtime wiring) and O11 (end-to-end whole-code simulation)** on the
unified counted heap (`UnifiedAllocatorReady` + `ArrNatHeapCtorOk` + `Gen.decArr`), composing all
verified obligations across lanes N1 and N2:

* **O1** (N1 `jcb/bignat-own` @ `aa3fc5898`): `Own.Plain.OwnedState` + `primStep`/`lamSig` +
  arbitrary-precision `NatCell` denotation & `asArr` fix;
* **O4p2 + O5** (`ebe956e63`): `UnifiedLiveCell.nat`, `UnifiedAllocatorReady.inc_or_fails`,
  `decArr_release_unified` `.nat` arm;
* **O3 + O10** (`bcb3db617`): single-call `Post`-parameterized execution `primCode_nat_exec` for
  all 16 arbitrary-precision `Nat` primitives (14 inline `natSlowCode` + `natPowBig`/`natGcdBig`);
* **O6 + O8** (`8c4bb7834`): `arrNat_prim_cursor_step`, `ownedState_slowHeapStep`,
  `rcPost_slowPathForm`, `fusable_slowOf_none`;
* **O7 + O9** (`a81495dd5`): `arrNat_dynamic_switch` (natural leaf cells in `natSwitch` and
  `tagSwitch`) and `arrNat_projection_step` + `noSuccProj_block`;
* **O11 (this module)**:
  * `eval_physical_arrNat` / `checked_physical_arrNat`: whole-code simulation over ANY
    `lp : Lir.Program` satisfying `ArrNatProgramOk P pairs E lp` (works directly for both
    `ArrayNatLower.lowerPublic` and lane N3's linked programs);
  * `arrNat_entry_eval_sim` / `arrNat_entry_eval_refines`: general per-function `Sem.Sim` &
    `Sem.Behaviour.Refines` from `Fir.run` to `Lir.eval`;
  * `arrNat_public_init_heap` / `arrNat_public_drop_sound`: `cx_init` and `cx_drop` (`Gen.decArr`)
    on `ArrayNatLower.lowerPublic`;
  * `arrNat_public_entry_eval_sim` / `arrNat_public_entry_eval_refines` /
    `arrNat_object_call_sound`: full `Fir.run` → `ArrayNatLower.lowerPublic` → x86-64
    `X86.ObjectEval.call` soundness, given `SlowEntriesRc` for the linked BigNat library entries `E`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Terminals (`ret`, `trap`) and Join Declaration (`jp`) -/

theorem ArrNatActivation.return_value
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {roots : List Own.RVal}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : ArrNatActivation F P pairs E lp H addresses external live Γ Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins (.ret arg) bound function source target
      borrows uniqs retUniq priv rslots slotVals)
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrNatHeapState P pairs E H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ value logical word,
      Own.evalArg ownedEnv arg = some value ∧ Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      ArrNatHeapState P pairs E H addresses memory external [value]
        context base bump limit regionBytes slots lists ∧
      Rt.Proof.RetAt lp target word ∧
      valueWord addresses value = some word ∧ Own.Plain.Bounded H.size value ∧
      ArrValueCtorOk (arrNatTablesOf P pairs E) value ∧
      (∀ k, priv k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value)) ∨
    Sem.Fails (Lir.semStep lp)
      { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨hretU, Γ', ht, hcl⟩ := Own.Plain.checkCode_ret before.typed
  obtain ⟨value, logical, owned₁, ownValue, sourceValue, den, inv₁, refs, hwk⟩ :=
    Own.Plain.takeArg_sem before.owned.takeInv ht
  obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
  have hnil := Own.Plain.closed_nil htok₁ hcl
  subst hnil
  have ho := Own.Plain.EnvRoots.nil_inv hr₁
  subst ho
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hwk.rset).closed_nil (Own.Plain.closed_rset hcl)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have balance : Balance H external [value] := refs.balance (by simpa using before.owned.counts)
  have retNoPriv : ∀ k, priv k → value ≠ .loc k := by
    intro k hk hEq; subst hEq
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue
    | var y =>
      have havy : Γ.avail y = true := by
        rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
        · simp [Own.Plain.Ctx.avail_eq, hi]
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
      exact before.owned.privNoVar k hk y havy ownValue
  have uniqRet : retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value := by
    intro hru
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue; subst ownValue; trivial
    | var y =>
      obtain ⟨_, u', hu', hvu⟩ := before.owned.uniqOk y (hretU hru y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hvu.sameRefs (fun k => by simpa using refs k)
  have frameValue := Cfg.Proof.evalArg_sub before.lexical.1 ownValue
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := { params, body := acc.reverse, term := .ret arg }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function :=
    Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
  subst actual
  obtain ⟨consumedBody, _, consumedBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have argLive : Rt.Proof.LiveArg (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) arg :=
    fun y _ => arrNat_fused_false P pairs E function y
  have compatible := before.frame.compatible.arg argLive frameValue
  have heap' : ArrNatHeapState P pairs E H addresses memory external [value]
      context base bump limit regionBytes slots lists :=
    ⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.ready, heap.ordered, heap.compatible,
      heap.extent⟩
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  rcases Cursor.ret position before.frame.lookup consumedBlock rfl rfl before.frame.words.ofFused
      (arrNatTablesOf_rawRet P pairs E source.fn)
      (arr_argFits_noRaw (arrNatTablesOf_rawVar P pairs E source.fn) arg) frameValue
      before.running memory context callers with returned | failure
  · obtain ⟨word, represented, ret⟩ := returned
    exact .inl ⟨value, logical, word, ownValue, sourceValue, den, balance, heap', ret, represented,
      Own.Plain.den_bounded den, compatible, retNoPriv, uniqRet⟩
  · exact .inr failure

section Terminals
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_physical_return
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    (arg : Fir.Arg) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.ret arg) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers _ before heap
  rcases before.return_value admission.scopedProgram admission.consuming heap callers with
    returned | failure
  · obtain ⟨value, logical, word, _, sourceValue, den, balance, heap', ret, represented, bounded,
      compatible, retNoPriv, uniqRet⟩ := returned
    show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Fir.eval F clock sourceEnv sourceJoins (.ret arg)) F.ctors retUniq priv
    rw [Fir.eval_ret, sourceValue]
    exact .inl ⟨{
      heap := H, addresses, memory, bump, slots, lists, frame := target, value, word, den, balance
      state := heap', terminator := ret, represented, bounded, compatible
      preserved := (Own.Plain.ReachablePreserved.refl H external).externalPreserved
      reachable := Own.Plain.ReachablePreserved.refl H external
      history := HeapHistory.refl H.size addresses
      privPreserved := Own.Plain.PrivPreserved.refl before.owned.privNoEdge
      retNoPriv, uniqRet }, 0, .refl _⟩
  · exact ArrNatResultAt.of_fails failure

theorem arrNat_physical_trap
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins .trap borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers _ before _
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins .trap) F.ctors retUniq priv
  rw [Fir.eval_trap]
  obtain ⟨fd, _, params, acc, _, _, _, _, lookup, range, layout, cursor, _⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := { params, body := acc.reverse, term := .trap }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry admission.consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  obtain ⟨body, _, targetBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  exact .inl ⟨0, _, .refl _,
    position.trap consumedLookup targetBlock rfl rfl before.running memory context callers⟩

theorem arrNat_physical_declare {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool}
    {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      ArrNatPhysicalCode F P pairs E lp clock
        ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
           isRec := rec } :: sourceJoins) cont borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins
      (.jp j params captured rec body cont) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont)))
    F.ctors retUniq priv
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses external retUniq priv rslots slotVals live Γ
    (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _ sourceFunction function
    source target memory context base bump limit regionBytes slots lists callers sourceLookup
    before.declare heap

end Terminals

/-! ## Section 2: Edge Traversal & Entry Activation -/

theorem arrNat_take_edge {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {fn blockId : Nat} {original actual : Cfg.Fun}
    {block targetBlock : Cfg.Block} {F : Lir.Func} {starts : Src.NatMap Nat} {off low : Nat}
    {C : List PBlock}
    (consuming : ArrayNative.consumeFunction P (layoutOf P) original = .ok actual)
    (actualLookup : (consumed P pairs).fun? fn = some actual)
    (blockLookup : original.blocks[blockId]? = some block)
    (functionLookup : lp.funcs[fn]? = some F)
    (layout : Lowered (arrNatTablesOf P pairs E) fn actual F starts)
    (start : starts.get? blockId = some off) (held : Holds fn F off starts C) (lower : off ≤ low)
    {e : Cfg.Edge} (member : e ∈ block.term.edges)
    (targetLookup : original.blocks[e.target]? = some targetBlock)
    {pe : PEdge} {le : Lir.Edge} (edge : EdgeOk C fn (arrNatTablesOf P pairs E) e pe)
    (resolved : resolveEdge fn off starts pe = .ok le)
    {addresses : AddressMap} {bound : Nat} {lexical saved cfgEnv : Own.Env}
    {registerEnv : Lir.Env}
    (sub : EnvSub lexical cfgEnv) (savedSub : EnvSub saved cfgEnv)
    (registers : FusedWords addresses (Fused (arrNatTablesOf P pairs E) actual) bound cfgEnv registerEnv)
    {values : List Own.RVal} (arguments : Own.evalArgs lexical e.args = some values)
    (arity : targetBlock.params.length = values.length)
    (real : ∀ x ∈ targetBlock.params.map Prod.fst, x < bound)
    {mem : X86.Memory} {context : Lir.Word} {callers : List Lir.Frame} {initial : Lir.State}
    (reached : ReachesEdge lp fn F mem context callers low initial le registerEnv) :
    Sem.Fails (Lir.semStep lp) initial ∨
      ∃ offset charges label words after,
        starts.get? e.target = some offset ∧ low ≤ label ∧
        ListRel (fun v w => valueWord addresses v = some w) values words ∧
        Lir.bindParams registerEnv (targetBlock.params.map Prod.fst) words = some after ∧
        Sem.Star (Lir.semStep lp) initial (charges + (decide (offset ≤ label)).toNat)
          (Lir.atState mem context fn offset 0 after callers) ∧
        e.back = decide (e.target ≤ blockId) ∧
        e.back.toNat ≤ charges + (decide (offset ≤ label)).toNat ∧
        (e.back = true → decide (offset ≤ label) = true) ∧
        ArrNatConsumedCursor P pairs E lp
          { fn, blk := e.target, rest := targetBlock.body,
            env := Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values }
          { fn, label := offset, pos := 0, env := after } ∧
        EnvSub (Own.bindAll saved (targetBlock.params.map Prod.fst) values)
          (Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values) ∧
        FusedWords addresses (Fused (arrNatTablesOf P pairs E) actual) bound
          (Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values) after := by
  obtain ⟨_, _, _, _, _, blocksMap⟩ := arrConsume_function_parts consuming
  obtain ⟨_, _, actualBlockLookup⟩ := blocksMap blockLookup
  obtain ⟨targetBody, targetConsumed, actualTargetLookup⟩ := blocksMap targetLookup
  have frameArgs : Own.evalArgs cfgEnv e.args = some values := Cfg.Proof.evalArgs_sub sub arguments
  obtain ⟨offset, _, _, _, targetStart, _⟩ := layout.chunk actualTargetLookup
  obtain ⟨physicalBlock, physicalLookup, params⟩ := layout.head actualTargetLookup targetStart
  have head : headParams actual e.target { targetBlock with body := targetBody } =
      targetBlock.params.map Prod.fst := by
    unfold headParams
    cases merged : mergedOf actual
    · simp
    · simp [merged_target merged actualBlockLookup member]
  have back : e.back = true → offset ≤ low := by
    intro hb
    rw [layout.edges actualBlockLookup member] at hb
    have := layout.mono targetStart start (of_decide_eq_true hb)
    omega
  obtain ⟨charges, label, pos, labelLower, trace, step⟩ := reached
  rcases edge with ⟨operands, lowered, rfl⟩ | ⟨cold, lowered, rfl, coldBlock⟩
  · simp only [resolveEdge, resolveTgt, targetStart, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at resolved
    subst resolved
    have hlow : Rt.Lower.operands fn e.args = .ok (some operands) := by
      rw [arrNatTablesOf_operandsAt] at lowered; exact lowered
    obtain ⟨words, actualEval, represented, _⟩ :=
      fused_operands_words registers hlow (edge_live actualBlockLookup member) frameArgs
    obtain ⟨after, binding, related⟩ :=
      registers.bindParams represented (by simpa using arity) real
    have jump := step words physicalBlock after actualEval physicalLookup
      ((params.trans head) ▸ binding)
    have charged : e.back = true → decide (offset ≤ label) = true := by
      intro hb
      exact decide_eq_true (Nat.le_trans (back hb) labelLower)
    have costBound : e.back.toNat ≤ charges + (decide (offset ≤ label)).toNat := by
      cases hb : e.back
      · simp
      · rw [charged hb]; simp
    refine .inr ⟨offset, charges, label, words, after, targetStart, labelLower, represented,
      binding, trace.trans (Lir.star_of_step jump), layout.edges actualBlockLookup member,
      costBound, charged,
      ⟨targetBody, targetConsumed,
        Cursor.head actualLookup functionLookup layout actualTargetLookup targetStart _ _⟩,
      Cfg.Proof.Sub.bindAll savedSub _ _, related⟩
  · simp only [resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at resolved
    subst resolved
    obtain ⟨cblock, cresolved, cblockLookup⟩ := held coldBlock
    obtain ⟨cparams, cbody, cterminal⟩ := resolveBlock_ok cresolved
    simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at cterminal
    have jump := step [] cblock registerEnv rfl cblockLookup (by simp [cparams, Lir.bindParams])
    refine .inl ⟨charges + (decide (off + cold ≤ label)).toNat, _, .natOverflow,
      trace.trans (Lir.star_of_step jump), ?_⟩
    exact Lir.semStep_fail.2 (Lir.fail_at functionLookup cblockLookup
      (by rw [← Array.length_toList, cbody]; rfl) cterminal.symm)

theorem arrNat_entry_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {f : Nat} {source : Fir.Fun} (sourceLookup : F.fun? f = some source)
    {H : Own.Heap} {external : Nat → Nat} {addresses : AddressMap} {priv : Nat → Prop}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v)
    (hprivB : ∀ l, priv l → l < H.size)
    (hprivE : ∀ l, priv l → Own.Rc.edgeCount H l = 0)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ values → v ≠ .loc l)
    (represented : ListRel (fun v w => valueWord addresses v = some w) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrNatTablesOf P pairs E) value)
    (arity : values.length = source.params.length)
    (sourceCallers : List (Cfg.Frame × Fir.Var)) (mem : X86.Memory) (context : Lir.Word)
    (callers : List Lir.Frame) :
    let params := source.params.map Prod.fst
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    let retU := (uniqs.getD f ([], false)).2
    ∃ fd block consumedFd callee targetEnv offset body,
      P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      Own.Plain.eraseCode body = source.body ∧
      Lir.enter lp f words = some callee ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := callee :: callers } 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      step P (.call f values sourceCallers H) =
        .next (.run {
          fn := f, blk := 0, rest := block.body
          env := Own.bindAll .leaf params values } sourceCallers H) true ∧
      ArrNatActivation F P pairs E lp H addresses external params (Ctx.entryWith params bs us) .leaf
        (Fir.bindAll .leaf params logical) (Own.bindAll .leaf params values)
        (Own.Plain.selectOwnedVals bs values) [] [] []
        body (funcFirst bodies f source) consumedFd
        { fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf params values }
        { fn := f, label := offset, pos := 0, env := targetEnv }
        borrows uniqs retU priv .leaf [] := by
  dsimp only
  obtain ⟨body, range, bodyLookup, erased, typed, fresh, scope⟩ :=
    checked_owned_body admission.scopedProgram sourceLookup
  have generation := (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have rangeP : f < P.base.size := by rw [generate_size generation]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_block admission.scopedProgram range sourceLookup bodyLookup
  have real := functionBounds_params bounds blockLookup
  obtain ⟨original, consumedFd, func, starts, origLookup, receipt, consumedLookup, targetLookup, layout⟩ :=
    admission.programOk.source f rangeP
  have sameOrig : original = fd := Option.some.inj (origLookup.symm.trans lookup)
  subst original
  obtain ⟨body', bodyRun, entryBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have wordArity : words.length = block.params.length :=
    represented.length_eq.symm.trans (arity.trans length.symm)
  obtain ⟨callee, _, targetEnv, offset, entered, binding, trace, rawCursor⟩ :=
    Cursor.enter consumedLookup targetLookup layout entryBlock
      (Own.bindAll .leaf (block.params.map Prod.fst) values) words wordArity mem context callers
  have registers : FusedWords addresses (Fused (arrNatTablesOf P pairs E) consumedFd)
      (funcFirst bodies f source)
      (Own.bindAll .leaf (block.params.map Prod.fst) values) targetEnv :=
    FusedWords.empty.boundParams represented (by simpa using length.trans arity.symm) real binding
  have cursor : ArrNatConsumedCursor P pairs E lp
      { fn := f, blk := 0, rest := block.body,
        env := Own.bindAll .leaf (block.params.map Prod.fst) values }
      { fn := f, label := offset, pos := 0, env := targetEnv } :=
    ⟨body', bodyRun, rawCursor⟩
  rw [params] at cursor registers
  obtain ⟨sourceStep, atEntry⟩ := checked_entry_at admission.scopedProgram range sourceLookup
    bodyLookup lookup blockLookup values arity sourceCallers H
  exact ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
    entered, trace, sourceStep,
    ⟨Own.Plain.ownedState_entryFull_exact (Own.Plain.signatures F) H external _
        (borrows.getD f []) (uniqs.getD f ([], false)).1 values logical den (by simpa using arity)
        fresh balance hbrw borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known priv
        huniq hprivB hprivE hprivArgs,
      typed, atEntry,
      ⟨consumedLookup, cursor, registers,
        (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den),
        (ArrFusedCtorOk.empty (arrNatTablesOf P pairs E) _).bindAll _ _ compatible⟩,
      scope, rfl, by rw [erased]; exact progHasNonNatPrim_fun admission.onlyNatPrims range sourceLookup,
      fun _ h => nomatch h⟩⟩

/-! ## Section 3: Obligation O7 — Switch & Case (`arrNat_switch_reaches`, `arrNat_case_result`) -/

private theorem arrNat_admitted_switch_checks {P : Program} (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (accepted : Rt.checkSwitches P.base = .ok ())
    {f label x : Nat} {function : Cfg.Fun} {block : Cfg.Block}
    (functionLookup : P.base.fun? f = some function)
    (blockLookup : function.blocks[label]? = some block)
    {alts : List (Key.CtorKey × Cfg.Edge)} {default : Option Cfg.Edge}
    (terminator : block.term = .switch x alts default) :
    pinsApart (arrNatTablesOf P pairs E).known = true ∧
      switchOk (arrNatTablesOf P pairs E) alts default = true := by
  obtain ⟨hp, hsw⟩ := arr_admitted_switch_checks pairs accepted functionLookup blockLookup terminator
  have hkk : ∀ k, keyKind (arrNatTablesOf P pairs E) k = keyKind (arrTablesOf P pairs) k :=
    fun _ => rfl
  have htd : ∀ as, testsDistinct (arrNatTablesOf P pairs E) as =
      testsDistinct (arrTablesOf P pairs) as := by
    intro as; induction as with
    | nil => rfl
    | cons _ _ ih => simp only [testsDistinct, ih, altTest, hkk]
  have hna : ∀ k, natAlt (arrNatTablesOf P pairs E) k = natAlt (arrTablesOf P pairs) k :=
    fun k => by simp [natAlt, hkk]
  exact ⟨hp, by simpa only [switchOk, htd, hna] using hsw⟩

/-- Unified BigNat switch dispatch: never fused (`fusable_slowOf_none`); dispatches `.loc ℓ`
(both user constructors AND natural leaf cells `NatCell`) via O7 `arrNat_dynamic_switch`, and
non-cell values via `scalar_switch` + `arrNat_compatible_dispatches`. -/
theorem arrNat_switch_reaches {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr)
    (htags : ∀ c ∈ P.base.ctors, c.arity > 0 → c.tag ≤ Rt.maxTag)
    {source : Cfg.Frame} {target : Lir.Frame}
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : ArrNatFrameState P pairs E lp addresses H.size bound function source target)
    (range : source.fn < P.base.size) {fd : Cfg.Fun} {block : Cfg.Block}
    (sourceLookup : P.base.fun? source.fn = some fd)
    (blockLookup : fd.blocks[source.blk]? = some block)
    (finished : source.rest = []) {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)}
    {default : Option Cfg.Edge} (terminal : block.term = .switch x alts default)
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrNatHeapCtorOk (arrNatTablesOf P pairs E) H)
    (real : bound ≤ supOf function)
    {value : Own.RVal} (lookup : source.env.get? x = some value)
    {key : Key.CtorKey} {fields : List Own.RVal}
    (constructor : value.asCtor (arrNatTablesOf P pairs E).known H = some (key, fields))
    {edge : Cfg.Edge} (selected : Cfg.selectEdge key alts default = some edge)
    (callers : List Lir.Frame) :
    (∃ F starts off C low pe le targetEnv,
      lp.funcs[source.fn]? = some F ∧ Lowered (arrNatTablesOf P pairs E) source.fn function F starts ∧
      starts.get? source.blk = some off ∧ Holds source.fn F off starts C ∧ off ≤ low ∧
      EdgeOk C source.fn (arrNatTablesOf P pairs E) edge pe ∧
      edge.back = decide (edge.target ≤ source.blk) ∧
      resolveEdge source.fn off starts pe = .ok le ∧
      ReachesEdge lp source.fn F mem context callers low
        (Lir.atState mem context target.fn target.label target.pos target.env callers) le targetEnv ∧
      FusedWords addresses (Fused (arrNatTablesOf P pairs E) function) bound source.env targetEnv) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨original, actual, origLookup, receipt, actualLookup⟩ := arrConsumeAll_entry consuming range
  have sameOrig : original = fd := Option.some.inj (origLookup.symm.trans sourceLookup)
  subst original
  have sameAct : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  obtain ⟨body', _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨rest, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  obtain ⟨pins, accepted⟩ := arrNat_admitted_switch_checks pairs E switches sourceLookup blockLookup terminal
  obtain ⟨fd', block', F, starts, off, C, state, final, hfd, hb, hF, layout, start,
    held, lowering, extension, labels, opened, supply, _, fn, label, pos⟩ := rawCursor
  have sameFd : fd' = function := Option.some.inj (hfd.symm.trans frame.lookup)
  subst fd'
  have sameBlock : block' = { block with body := body' } :=
    Option.some.inj (hb.symm.trans actualBlockLookup)
  subst block'
  have lowering0 := rest_nil lowering
  rw [fusable_slowOf_none (arrNatTablesOf_natSlow P pairs E)] at lowering0
  simp only [terminal, term] at lowering0
  have materialized : ¬ Fused (arrNatTablesOf P pairs E) function x :=
    arrNat_fused_false P pairs E function x
  have fresh : bound ≤ state.fresh := Nat.le_trans real supply
  have hneArr : key ≠ .arr :=
    arr_selectEdge_ne_arr lowering0 (keyKind_arr_none hnoArr hnoZ hnoS) accepted selected
  have reaches : ∃ pe le targetEnv,
      EdgeOk C source.fn (arrNatTablesOf P pairs E) edge pe ∧
      edge.back = decide (edge.target ≤ source.blk) ∧
      resolveEdge source.fn off starts pe = .ok le ∧
      ReachesEdge lp source.fn F mem context callers (off + state.cur)
        (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
        le targetEnv ∧
      FusedWords addresses (Fused (arrNatTablesOf P pairs E) function) bound source.env targetEnv := by
    by_cases cell : ∃ location, value = .loc location
    · obtain ⟨location, rfl⟩ := cell
      obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, h5, _⟩ :=
        arrNat_dynamic_switch hF held lowering0 labels opened (Grows.refl _) extension
          pins accepted htags ready compatibleHeap frame.words fresh materialized lookup
          constructor selected hneArr
      exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h5⟩
    · have hnotNat : ∀ l rc m b, value = .loc l → H.cell? l = some (.live rc m b) →
          Own.natCell? m b = none :=
        fun l _ _ _ heq _ => False.elim (cell ⟨l, heq⟩)
      have hdis : Dispatches (arrNatTablesOf P pairs E) H value alts :=
        arrNat_compatible_dispatches pins accepted (frame.compatible x value lookup materialized)
          compatibleHeap hnotNat constructor selected hneArr
      have hvalOk : ValueCtorOk (arrNatTablesOf P pairs E) value := by
        have hok := frame.compatible x value lookup materialized
        cases value with
        | lit _ | loc _ | erased => trivial
        | ctor0 c =>
          rcases hok with h1 | hArr
          · exact h1
          · exfalso
            simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at constructor
            rw [hArr] at constructor; exact hneArr constructor.1.symm
      obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, h5, _⟩ :=
        scalar_switch hF held lowering0 labels opened (Grows.refl _) extension
          frame.words fresh materialized lookup constructor selected hdis hvalOk
          (fun l eq => cell ⟨l, eq⟩)
      exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h5⟩
  obtain ⟨pe, le, targetEnv, edgeOk, back, resolved, reached, words⟩ := reaches
  refine .inl ⟨F, starts, off, C, off + state.cur, pe, le, targetEnv, hF, layout,
    start, held, Nat.le_add_right _ _, edgeOk, back, resolved, ?_, words⟩
  simpa only [fn, label, pos] using reached

theorem arrNat_case_entry {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr)
    (htags : ∀ c ∈ P.base.ctors, c.arity > 0 → c.tag ≤ Rt.maxTag)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {default : Option Own.Plain.Code}
    {key : Key.CtorKey} {body : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.case x alts default) rslots)
    (selected : ownCase key alts default = some body)
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : ArrNatFrameState P pairs E lp addresses H.size bound function source target)
    (range : source.fn < P.base.size) (real : bound ≤ supOf function)
    {value : Own.RVal} (lookup : ρ.get? x = some value) {fields : List Own.RVal}
    (constructor : value.asCtor (arrNatTablesOf P pairs E).known H = some (key, fields))
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrNatHeapCtorOk (arrNatTablesOf P pairs E) H)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ after final cost,
      At F P after ρ saved body rslots ∧
      ArrNatFrameState P pairs E lp addresses H.size bound function after final ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧
      final.dsts = [] ∧ after.fn = source.fn) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  have lexical : EnvSub ρ source.env := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := sourceState; exact sub
  obtain ⟨fd, block, edges, fallback, edge, targetBlock, sourceLookup, blockLookup,
    finished, terminal, choice, noArgs, _, targetLookup, noParams, enteredLayout⟩ :=
    case_layout sourceState selected
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans sourceLookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have member : edge ∈ block.term.edges := by
    rw [terminal]
    simp only [Cfg.Term.edges, List.mem_append, List.mem_map, Option.mem_toList]
    rw [selectEdge_dflt] at choice
    cases initial : Cfg.selectEdge key edges none with
    | some chosen => rw [initial] at choice; cases choice; exact .inl (selectEdge_mem initial)
    | none => rw [initial] at choice; exact .inr choice
  have same := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases arrNat_switch_reaches consuming switches hnoArr hnoZ hnoS htags frame range sourceLookup
      blockLookup finished terminal ready compatibleHeap real (lexical x value lookup) constructor
      choice callers with reached | failure
  · obtain ⟨native, starts, off, chunks, low, pe, le, targetEnv, nativeLookup, layout, start,
      held, lower, edgeOk, _, resolved, reached, words⟩ := reached
    have arguments : Own.evalArgs ρ edge.args = some [] := by simp [noArgs, Own.evalArgs]
    rcases arrNat_take_edge receipt frame.lookup blockLookup nativeLookup layout start held lower
        member targetLookup edgeOk resolved lexical lexical words arguments
        (by simp [noParams]) (by simp [noParams]) reached with failure | success
    · exact .inr (same.symm ▸ failure)
    · obtain ⟨offset, charges, currentLabel, _, finalEnv, _, _, _, _, trace, _, _, _,
        entered, _, registers⟩ := success
      simp only [noParams, List.map_nil, Own.bindAll] at entered registers
      let after : Cfg.Frame := { source with blk := edge.target, rest := targetBlock.body }
      let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := finalEnv }
      rw [← same] at trace
      exact .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, enteredLayout,
        ⟨frame.lookup, entered, registers, frame.bounded, frame.compatible⟩, trace, rfl, rfl⟩
  · exact .inr (same.symm ▸ failure)

private theorem firCase_hasNonNatPrim {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : ArrayNatLower.altsHaveNonNatPrim alts = false)
    (hd : ArrayNatLower.optHasNonNatPrim d = false)
    (hsel : firCase key alts d = some body) : ArrayNatLower.codeHasNonNatPrim body = false := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [ArrayNatLower.optHasNonNatPrim] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [ArrayNatLower.altsHaveNonNatPrim, Bool.or_eq_false_iff] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

section CaseStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_case_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (next : ∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      ArrNatPhysicalCode F P pairs E lp clock sourceJoins body borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.case x alts dflt)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
    (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt))) F.ctors retUniq priv
  rw [Fir.eval_case]
  obtain ⟨hneed, typedAlts, typedOpt⟩ := Own.Plain.checkCode_case before.typed
  cases lookup : sourceEnv.get? x with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some logical =>
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    cases constructor : logical.asCtor F.known with
    | none => trivial
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      simp only []
      rw [firCase_eval]
      cases selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) with
      | none => trivial
      | some fbody =>
        simp only []
        obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ :=
          ownCase_erase x key alts dflt typedAlts typedOpt fbody selected
        have havail := Own.Plain.Ctx.need_avail hneed
        obtain ⟨value, actualLogical, ownedLookup, logicalLookup, den⟩ := before.owned.den x havail
        have equal : actualLogical = logical := Option.some.inj (logicalLookup.symm.trans lookup)
        subst actualLogical
        obtain ⟨ownFields, ownCtor, _⟩ :=
          (Own.Plain.Values.asCtor_den F.known den).1 key fields constructor
        have known : (arrNatTablesOf P pairs E).known = F.known := by
          rw [arrNatTablesOf_known]
          exact congrArg Own.Tables.known
            (generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2)
        have ctor : value.asCtor (arrNatTablesOf P pairs E).known H = some (key, ownFields) := by
          rw [known]; exact ownCtor
        obtain ⟨fd, _, _, _, _, _, _, _, fdLookup, range, _⟩ := before.layout
        have programSize : P.base.size = F.size :=
          generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
        have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
        obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
          arrConsumeAll_entry admission.consuming nativeRange
        have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans fdLookup)
        subst original
        have actualEqual : actual = function :=
          Option.some.inj (actualLookup.symm.trans before.frame.lookup)
        subst actual
        have real := arrChecked_consumed_sup admission.scopedProgram range sourceLookup fdLookup receipt
        rcases arrNat_case_entry admission.consuming admission.switches admission.noArrCtor
            admission.noArrNatZero admission.noArrNatSucc admission.tagsFit before.layout chosen
            before.frame nativeRange real ownedLookup ctor heap.ready heap.compatible
            before.running callers with success | failure
        · obtain ⟨after, final, cost, layout, frame, trace, running, sameFn⟩ := success
          have caseScope : Own.Plain.scopeOk (Own.Plain.signatures F) live
              (Own.Plain.stackArities sourceJoins)
              (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt)) = true := before.scope
          have parts : x ∈ live ∧ Own.Plain.scopeAlts (Own.Plain.signatures F) live
              (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseAlts alts) = true ∧
              Own.Plain.scopeOpt (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
                (Own.Plain.eraseOpt dflt) = true := by
            simpa [Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using caseScope
          have ownedB : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γb sourceEnv
              ownedEnv roots lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known
              priv rslots slotVals := by
            rcases hΓb with rfl | rfl
            · exact before.owned
            · exact before.owned.setCtor parts.1 ownedLookup ownCtor
          have activation : ArrNatActivation F P pairs E lp H addresses
              external live Γb Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins body
              (funcFirst bodies after.fn sourceFunction) function after final
              borrows uniqs retUniq priv rslots slotVals :=
            ⟨ownedB, typed, layout, by simpa only [sameFn] using frame,
              by rw [erased]; exact firCase_scope parts.2.1 parts.2.2 selected, running,
              by rw [erased]; obtain ⟨hal, hd⟩ := codeHasNonNatPrim_case before.onlyNatPrims; exact firCase_hasNonNatPrim hal hd selected,
              before.joinsOnlyNatPrims⟩
          have smaller : (Own.Plain.eraseCode body).size <
              (Own.Plain.eraseCode (.case x alts dflt)).size := by
            have size := firCase_size selected
            rw [erased]
            simp only [Own.Plain.eraseCode, Fir.Code.size]
            omega
          rw [← erased]
          exact ArrNatResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
            (HeapHistory.refl _ _) (by omega)
            (next body smaller H addresses external retUniq priv rslots slotVals live Γb Δ
              sourceEnv ownedEnv roots lex ownedJoins
              sourceFunction function after final memory context base bump limit regionBytes slots
              lists callers (by simpa only [sameFn] using sourceLookup) activation heap)
        · exact ArrNatResultAt.of_fails failure

end CaseStep

/-! ## Section 4: Join Jumps (`arrNat_jump_entry`, `arrNat_jump_result`) -/

theorem arrNat_jump_entry
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} (consuming : ArrayNative.consumeAll P = .ok pairs)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved rest : List Own.Plain.JEntry}
    {j : Fir.JoinId} {args : List Fir.Arg} {entry : Own.Plain.JEntry} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.jmp j args) rslots)
    (found : Own.Plain.lookupJ j saved = some (entry, rest))
    {values : List Own.RVal} (arguments : Own.evalArgs ρ args = some values)
    (arity : values.length = entry.params.length)
    {addresses : AddressMap} {heapSize bound : Nat} {function : Cfg.Fun}
    (frame : ArrNatFrameState P pairs E lp addresses heapSize bound function source target)
    (range : source.fn < P.base.size)
    (paramsReal : ∀ fd, P.base.fun? source.fn = some fd →
      ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
        ∀ x ∈ block.params.map Prod.fst, x < bound)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ after final cost,
      At F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf ∧
      ArrNatFrameState P pairs E lp addresses heapSize bound function after final ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧
      entry.charged.toNat ≤ cost ∧ final.dsts = [] ∧ after.fn = source.fn) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, _, params, acc, _, _, _, slotBase, lookup, sourceRange, sourceLayout, cursor,
    sub, _, _, _, _, _, _, joins⟩ := sourceState
  obtain ⟨bj, _, ps, loEntry, loBody, bodyFirst, label, _, previous, _,
    paramsEq, _, bodyLayout, savedSub, savedBelow, psLower, bodyLower, bodySlot, psUpper,
    bodyNames, bodyVb, bodyRc⟩ := joins.lookup found
  let edge : Cfg.Edge := { target := bj, args, back := entry.charged }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.jumpTerm, Cfg.Fun.block?, label, edge, block]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨terminal, targetLookup⟩ := Cfg.Proof.impl_head bodyLayout
  let targetBlock : Cfg.Block := {
    params := ps
    body := Cfg.Proof.spine (skeleton P.base.size bodyFirst entry.body F.ctors slotBase)
    term := terminal }
  have targetLookup' : fd.blocks[bj]? = some targetBlock := by
    simpa only [Cfg.Fun.block?, List.reverse_nil, List.nil_append] using targetLookup
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  obtain ⟨_, _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨restInstrs, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst restInstrs
  obtain ⟨native, starts, off, chunks, low, pe, le, nativeLookup, layout, start, held,
      nativeLower, edgeOk, _, resolved, reached⟩ :=
    rawCursor.jump_reaches frame.lookup actualBlockLookup rfl
      (show ({ block with body := _ } : Cfg.Block).term = .jump edge from rfl) mem context callers
  have length : targetBlock.params.length = values.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have real := paramsReal fd lookup bj targetBlock targetLookup'
  have same := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases arrNat_take_edge receipt frame.lookup blockLookup nativeLookup layout start held nativeLower
      member targetLookup' edgeOk resolved sub savedSub frame.words arguments length real
      reached with failure | success
  · exact .inr (same.symm ▸ failure)
  · obtain ⟨offset, charges, currentLabel, _, targetEnv, _, _, _, _, trace, _, costBound, _,
      entered, _, registers⟩ := success
    let after : Cfg.Frame := { source with
      blk := bj, rest := targetBlock.body
      env := Own.bindAll source.env (ps.map Prod.fst) values }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := targetEnv }
    have restored : At F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf := by
      refine ⟨fd, _, ps, [], bj + 1, bodyFirst, loBody, slotBase, lookup, sourceRange, bodyLayout, rfl,
        ?_, ?_, bodySlot, SlotSub.leaf slotBase _, bodyNames, bodyVb, bodyRc, ?_⟩
      · rw [paramsEq]; exact Cfg.Proof.Sub.bindAll savedSub _ _
      · apply Cfg.Proof.below_bindAll
          (fun y value hy => Nat.lt_of_lt_of_le (savedBelow y value hy) bodyLower) ?_ values
        intro y hy; rw [paramsEq] at hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact psUpper p hp
      · have agree : ∀ y, y < loEntry →
            (Own.bindAll source.env (ps.map Prod.fst) values).get? y = source.env.get? y := by
          intro y hy
          apply Cfg.Proof.bindAll_get_notin
          intro member
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
          exact (Nat.not_lt_of_ge (psLower p hp)) hy
        have tail := (previous.agree agree).mono bodyLower
        unfold Own.Plain.JEntry.after
        cases recCase : entry.isRec with
        | false => simpa [recCase] using tail
        | true =>
          simp only [↓reduceIte]
          have self := Joins.cons (e := { entry with charged := true }) (ps := ps) (bj := bj)
            (previous.agree agree) bodyLower paramsEq (fun _ => recCase)
            (by simpa [recCase] using bodyLayout)
            (fun y value hy => by rw [agree y (savedBelow y value hy)]; exact savedSub y value hy)
            savedBelow psLower bodyLower bodySlot psUpper bodyNames bodyVb bodyRc
          simpa [recCase] using self
    have frameArgs : Own.evalArgs source.env args = some values := Cfg.Proof.evalArgs_sub sub arguments
    have compatible := frame.compatible.args (edge_live actualBlockLookup member) frameArgs
    have bounded := frame.bounded.args args frameArgs
    rw [← same] at trace
    exact .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, restored,
      ⟨frame.lookup, entered, registers, frame.bounded.bindAll _ bounded,
        frame.compatible.bindAll _ _ compatible⟩,
      trace, costBound, rfl, rfl⟩

section JumpStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_jump_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    (smaller : ∀ k, k < clock → ArrNatPhysicalAtClock F P pairs E lp k borrows bodies uniqs)
    {j : Fir.JoinId} {args : List Fir.Arg}
    (next : ∀ entry rest, Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
        ArrNatPhysicalCode F P pairs E lp clock (entry.after rest) body borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.jmp j args) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.jmp j args))
    F.ctors retUniq priv
  rw [Fir.eval_jmp]
  obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := Own.Plain.checkCode_jmp before.typed
  cases found : Fir.lookupJ j sourceJoins with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some pair =>
    obtain ⟨entry, rest⟩ := pair
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    obtain ⟨vs, ws, eo, resto, ownArgs, sourceArgs, lengths, ownedLookup, params, charged, body⟩ :=
      Own.Plain.jump_body_refs before.owned hΔ h1 h2 h3 found
    obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
    have hsnil := (hsk.same ((Own.Plain.Ctx.takeVars_weaker h2).rset.trans
      (Own.Plain.Ctx.takeArgs_weaker h1).rset)).closed_nil (Own.Plain.closed_rset h3)
    subst hsnil
    have hsv := Own.Plain.EnvRoots.nil_inv hsr
    subst hsv
    simp only [sourceArgs, Sem.Result.bind_ok]
    by_cases length : ws.length = entry.params.length
    · obtain ⟨Δb, Γb, lexd, lexb, owned', state, typed, erased, scope, refs⟩ := body length
      have sourceRange : source.fn < F.size := by
        obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout; exact range
      have programSize : P.base.size = F.size :=
        generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
      have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
      have arity : vs.length = eo.params.length := by rw [params, lengths]; exact length
      have realParams : ∀ fd, P.base.fun? source.fn = some fd →
          ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
            ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies source.fn sourceFunction :=
        fun fd fdLookup label block blockLookup =>
          checked_block_params admission.scopedProgram sourceRange sourceLookup fdLookup blockLookup
      rcases arrNat_jump_entry admission.consuming before.layout ownedLookup ownArgs arity before.frame
          nativeRange realParams before.running memory context callers with entered | failure
      · obtain ⟨after, final, cost, afterLayout, afterFrame, trace, costBound, running, sameFn⟩ := entered
        obtain ⟨hentryNP, hafterNP⟩ := lookupJ_hasNonNatPrim before.joinsOnlyNatPrims found
        have activation : ArrNatActivation F P pairs E lp H addresses
            external (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies after.fn sourceFunction) function after final
            borrows uniqs retUniq priv .leaf [] :=
          ⟨state, typed, afterLayout, by simpa only [sameFn] using afterFrame,
            by rw [erased]; exact scope, running, by rw [erased]; exact hentryNP, hafterNP⟩
        have heap' : ArrNatHeapState P pairs E H addresses memory external (owned' ++ [])
            context base bump limit regionBytes slots lists :=
          ⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs]; simpa using heap.ready),
            heap.ordered, heap.compatible, heap.extent⟩
        have lookupAfter : F.fun? after.fn = some sourceFunction := by
          simpa only [sameFn] using sourceLookup
        have hreach : Own.Plain.ReachablePreserved H H external :=
          Own.Plain.ReachablePreserved.refl H external
        have hpriv : Own.Plain.PrivPreserved H H priv :=
          Own.Plain.PrivPreserved.refl before.owned.privNoEdge
        have history : HeapHistory H.size addresses H.size addresses :=
          ⟨Nat.le_refl _, fun _ _ => rfl⟩
        simp only [Fir.jumpTo, ite_eq_left length]
        rw [← erased]
        cases isCharged : entry.charged with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ArrNatResultAt.prefix trace hreach hpriv history (by omega)
            (next entry rest found isCharged eo.body erased H addresses external retUniq priv
              .leaf [] (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction function
              after final memory context base bump limit regionBytes slots lists callers
              lookupAfter activation heap')
        | true =>
          simp only [↓reduceIte]
          have hcost1 : 1 ≤ cost := by simpa only [charged, isCharged, Bool.toNat_true] using costBound
          cases clock with
          | zero =>
            simp only [Sem.later_zero]
            exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
          | succ k =>
            simp only [Sem.later_succ]
            exact ArrNatResultAt.prefix trace hreach hpriv history (by omega)
              (smaller k (Nat.lt_succ_self _) (entry.after rest) eo.body H addresses external retUniq priv
                .leaf [] (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction function
                after final memory context base bump limit regionBytes slots lists callers
                lookupAfter activation heap')
      · exact ArrNatResultAt.of_fails failure
    · simp only [Fir.jumpTo, ite_eq_right length]; trivial

end JumpStep

/-! ## Section 5: Non-Tail Calls and Tail Calls (`arrNat_call_result`, `arrNat_tail_result`) -/

theorem arrNat_self_entry_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    {H : Heap} {addresses : AddressMap} {external : Nat → Nat} {priv : Nat → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {rslots : Src.NatMap Own.RVal}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (sourceState : At F P source ρ saved (.tcall source.fn args) rslots)
    (frame : ArrNatFrameState P pairs E lp addresses H.size (funcFirst bodies source.fn sourceFunction)
      function source target)
    {fields : List RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ρ args = some fields)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v)
    (hprivB : ∀ l, priv l → l < H.size)
    (hprivE : ∀ l, priv l → Own.Rc.edgeCount H l = 0)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (arity : fields.length = sourceFunction.params.length)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word)
    (sourceCallers : List (Cfg.Frame × Fir.Var)) (callers : List Lir.Frame) :
    let bs := borrows.getD source.fn []
    let us := (uniqs.getD source.fn ([], false)).1
    let retU := (uniqs.getD source.fn ([], false)).2
    (∃ after final cost body,
      Own.Plain.eraseCode body = sourceFunction.body ∧
      ArrNatActivation F P pairs E lp H addresses external (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) bs us) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] [] []
        body (funcFirst bodies source.fn sourceFunction) function after final
        borrows uniqs retU priv .leaf [] ∧
      after.fn = source.fn ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧ 1 ≤ cost) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, _, params, acc, _, _, _, _, lookup, range, layout, cursor, sub, _⟩ := sourceState
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let edge : Cfg.Edge := { target := 0, args, back := true }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?]
      using layout
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨body, _, bodyLookup, erased, typed, fresh, sourceScope⟩ :=
    checked_owned_body admission.scopedProgram sourceLookup
  obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, _, bounds⟩ :=
    checked_entry_block admission.scopedProgram range sourceLookup bodyLookup
  have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
  subst entryFd
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry admission.consuming nativeRange
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  obtain ⟨_, _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨restInstrs, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst restInstrs
  obtain ⟨native, starts, off, chunks, _, pe, le, nativeLookup, lowering, start, held,
      nativeLower, edgeOk, _, resolved, reached⟩ :=
    rawCursor.jump_reaches frame.lookup actualBlockLookup rfl rfl mem context callers
  have length : entryBlock.params.length = fields.length := entryLength.trans arity.symm
  have same := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases arrNat_take_edge receipt frame.lookup blockLookup nativeLookup lowering start held nativeLower
      member entryBlockLookup edgeOk resolved sub (Cfg.Proof.sub_leaf source.env) frame.words
      arguments length (functionBounds_params bounds entryBlockLookup) reached with failure | success
  · exact .inr (same.symm ▸ failure)
  · obtain ⟨offset, charges, label, _, targetEnv, _, _, _, _, trace, _, costBound, _,
      entered, savedSub, registers⟩ := success
    have frameArgs := Cfg.Proof.evalArgs_sub sub arguments
    have compatible := frame.compatible.args (edge_live actualBlockLookup member) frameArgs
    obtain ⟨_, entryAt⟩ := checked_entry_at admission.scopedProgram range sourceLookup bodyLookup
      lookup entryBlockLookup fields arity sourceCallers H
    have entryAt' := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
      (sourceFunction.params.map Prod.fst) fields)
    rw [entryParams] at entered registers savedSub
    let after : Cfg.Frame := {
      fn := source.fn, blk := 0, rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := targetEnv }
    rw [← same] at trace
    exact .inl ⟨after, final, charges + (decide (offset ≤ label)).toNat, body, erased,
      ⟨Own.Plain.ownedState_entryFull_exact (Own.Plain.signatures F) H external _
          (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1 fields logical den
          (by simpa using arity) fresh balance hbrw borrows uniqs
          (uniqs.getD source.fn ([], false)).2 F.ctors F.known priv
          huniq hprivB hprivE hprivArgs,
        typed, entryAt', ⟨frame.lookup, entered, registers,
          frame.bounded.bindAll _ (Own.Plain.dens_bounded den),
          frame.compatible.bindAll _ _ compatible⟩, sourceScope, rfl,
        by rw [erased]; exact progHasNonNatPrim_fun admission.onlyNatPrims range sourceLookup,
        fun _ h => nomatch h⟩,
      rfl, trace, costBound⟩

private theorem nat_evalArgs_mem_arg {ρo : Own.Env} :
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
        · obtain ⟨a', hm'', ha'⟩ := nat_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem nat_evalArgs_mem_split {ρo : Own.Env} :
    ∀ (bs : List Bool) (args : List Fir.Arg) (vs : List RVal),
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ Own.Plain.selectOwnedVals bs vs ∨
        ∃ a, a ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) ∧
          Own.evalArg ρo a = some v
  | _, [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | [], a :: as, _, hev, v, hm => by
    left; rw [Own.Plain.selectOwnedVals_nil_left]; exact hm
  | b :: bs, a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases b with
        | false =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl List.mem_cons_self
          · rcases nat_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases nat_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem nat_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Own.Plain.Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact nat_checkCallBorrowed_zip h x hm
  | true :: bs, a :: as, h, x, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm
    cases a with
    | var y =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable y with
      | false => simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact nat_checkCallBorrowed_zip h x hm'
    | lit _ | erased =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact nat_checkCallBorrowed_zip h x hm'

section CallSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_call_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    (smaller : ∀ k, k < clock → ArrNatPhysicalAtClock F P pairs E lp k borrows bodies uniqs)
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x (.call f args) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.call f args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  have scopeParts : x ∉ live ∧
      ((Own.Plain.signatures F).lookup f = some args.length ∧ args.all (Own.Plain.argIn live) = true) ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true, and_assoc]
      using before.scope
  obtain ⟨fresh, ⟨signature, _⟩, bodyScope⟩ := scopeParts
  obtain ⟨calleeSource, sourceRange, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup signature
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have range : f < P.base.size := by simpa only [programSize] using sourceRange
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
  simp only [Own.Plain.bindCtx] at hbind
  obtain ⟨Γ₁, taken, hrest⟩ := Own.Plain.except_bind_ok hbind
  obtain ⟨_, hcb, hΓ⟩ := Own.Plain.except_bind_ok hrest
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  let retU := (uniqs.getD f ([], false)).2
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, weaker, hbrw, huniq, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_call_sem before.owned taken hcb
  have hle₁ : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
    have := refs l; rw [refsIn_append] at this; omega
  have hwkClr := Own.Plain.Ctx.clearBorrowedUniq_weaker Γ₁ bs args
  have hownClr := Own.Plain.Ctx.clearBorrowedUniq_own Γ₁ bs args
  obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
  have hrootsClr : ∃ toks, Own.Plain.Ctx.Tokens (Γ₁.clearBorrowedUniq bs args) toks ∧
      Own.Plain.EnvRoots ownedEnv toks owned₁ :=
    ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
  have pre₁ := before.owned.pre.weaker (hwkClr.trans weaker) hrootsClr hle₁
  have pre₂ := pre₁.release
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals)
      (Own.Plain.selectOwnedVals bs fields ++ (owned₁ ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [refsIn_append] at h1 ⊢; dsimp only [bs]; omega
  have balance : Balance H (holdRoots external (owned₁ ++ slotVals))
      (Own.Plain.selectOwnedVals bs fields) :=
    balance_hold.mp (refsAll.balance before.owned.counts)
  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩
    · obtain ⟨a, hma, ha⟩ := nat_evalArgs_mem_arg ownArgs (.loc l) hv
      cases a with
      | lit _ | erased => simp [Own.evalArg] at ha
      | var y => exact before.owned.privNoVar l hp y (havArgs y hma) ha
    · rcases nat_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨skeys, hsk, hsroots⟩ := before.owned.slotRoots
        have hrs0 : Γ.rset.get? s = some (cls, u) := by
          rw [← (hwkClr.trans weaker).rset]; exact hrs
        obtain ⟨sv, hsv, hcase⟩ := before.owned.rsetOk s cls u hrs0
        have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
        rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
        · cases hc0
        · cases hEq'
          have hmS : RVal.loc l ∈ slotVals :=
            hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
          have hp1 := Own.Rc.refsIn_pos hmS
          have hp2 := Own.Rc.refsIn_pos hownV
          rw [refsIn_append, refs l, refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hbrwY := nat_checkCallBorrowed_zip hcb y hma
          obtain ⟨skeys, hsk, hsroots⟩ := before.owned.slotRoots
          have hrs0 : Γ.rset.get? s = some (cls, u) := by
            rw [← (hwkClr.trans weaker).rset]; exact hrs
          obtain ⟨sv, hsv, hcase⟩ := before.owned.rsetOk s cls u hrs0
          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
          rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
          · cases hc0
          · cases hEq'
            have hmS : RVal.loc l ∈ slotVals :=
              hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
            have hpS := Own.Rc.refsIn_pos hmS
            simp only [Own.Plain.Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
            rcases hbrwY with (hi | hpb) | htk
            · obtain ⟨u', hu', himm⟩ := before.owned.immOk y (by rw [← weaker.isImm y]; exact hi)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact himm l rfl
            · obtain ⟨u', hu', hreach⟩ := before.owned.pbrwOk y (by rw [← weaker.isPbrw y]; exact hpb)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
            · have hpO := Own.Rc.refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
              rw [refsIn_append, refs l, refsIn_append] at hrefsL; omega
    · rcases nat_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨_, v', hv', hvu⟩ := pre₂.uniqOk z huz
        have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
        obtain ⟨_, _, _, _, hrefsL⟩ := hvu
        have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
          obtain ⟨_, v0, hv0, hvu0⟩ := before.owned.uniqOk z ((hwkClr.trans weaker).isUniq z huz)
          have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
          obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
        have hp1 := Own.Rc.refsIn_pos hownV
        rw [refsIn_append, refs l, refsIn_append] at hrefs0
        rw [refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hneYZ : y ≠ z := fun hEq => by
            subst hEq
            exact Own.Plain.Ctx.clearBorrowedUniq_avoids Γ₁ bs args huz hiz (.var y) hma rfl
          have hbrwY := nat_checkCallBorrowed_zip hcb y hma
          obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
          have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
          obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
          simp only [Own.Plain.Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
          rcases hbrwY with (hi | hpb) | htk
          · obtain ⟨u', hu', himm⟩ := before.owned.immOk y (by rw [← weaker.isImm y]; exact hi)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact himm l rfl
          · obtain ⟨u', hu', hreach⟩ := before.owned.pbrwOk y (by rw [← weaker.isPbrw y]; exact hpb)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
          · have hyMem : y ∈ toks₁ := htok₁.mem htk
            have hzTok : Γ₁.tokens z = 1 := by
              have h1 := (hmeta hiz).1
              change (Γ₁.clearBorrowedUniq bs args).tokens z = 1 at h1
              rw [Own.Plain.Ctx.tokens_eq, hownClr.1] at h1; exact h1
            have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
            have h2 := Own.Plain.envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
            rw [refsIn_append] at hrefsL; omega
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  obtain ⟨sourceTail, callHead, resume⟩ := before.layout.bind_continuation
  have head : source.rest = .bind x (.fir (.call f args)) :: sourceTail := callHead
  have ordinary : reserved P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [reserved, show f ≠ P.base.size by omega, show f ≠ P.base.size + 1 by omega]
  have nonReuse : isReuseOp P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [isReuseOp, show f ≠ P.base.size + 2 by omega, show f ≠ P.base.size + 3 by omega]
  have destination := checked_bind_real admission.scopedProgram before.layout sourceLookup
    ordinary nonReuse
  have arity := source_call_arity signature calleeLookup sourceArgs
  rw [Fir.eval_bindCall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  rw [ite_eq_left arity]
  have hcons := arrConsume_user_call (P := P) (l := layoutOf P) (x := x) (args := args) range
  rcases before.frame.cursor.call head hcons memory context callers with called | failure
  · obtain ⟨operands, nativeFunction, output, operandsLowered, functionLookup,
      outputLookup, position, statement, continuation⟩ := called
    have liveArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) a :=
      fun _ _ y _ => arrNat_fused_false P pairs E function y
    obtain ⟨argumentWords, evaluated, represented, _⟩ :=
      fused_operands_words before.frame.words operandsLowered liveArgs frameArgs
    have compatible := before.frame.compatible.args liveArgs frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    let saved : Lir.Frame := { target with pos := target.pos + 1, dsts := [x] }
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
      entered, traceEntry, _, activation⟩ :=
      arrNat_entry_activation admission calleeLookup (priv := pre₂.localPriv) den balance hbrw huniq
        (fun l hl => (pre₂.localPriv_facts hl).1) (fun l hl => (pre₂.localPriv_facts hl).2)
        hprivArgs represented compatible fieldsArity
        (({ source with rest := sourceTail }, x) :: []) memory context (saved :: callers)
    have hrun := before.running
    have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
      cases target; simp_all
    have calledStep : Lir.step lp
        { mem := memory, ctx := context, stack := target :: callers } =
        .next { mem := memory, ctx := context, stack := callee :: saved :: callers } true := by
      simpa [hteq, saved] using Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        functionLookup outputLookup position statement evaluated entered
    have trace := (Lir.star_of_step calledStep).trans traceEntry
    simp only [Bool.toNat_true, Nat.add_zero] at trace
    have savedFrame : ArrNatFrameState P pairs E lp addresses H.size
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := sourceTail } saved :=
      ⟨before.frame.lookup, continuation.withEnvs source.env target.env [x], before.frame.words,
        before.frame.bounded, before.frame.compatible⟩
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals bs fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location
      simp only [holdRoots, refsIn_append, List.append_nil, bs]
      omega
    have calleeHeap : ArrNatHeapState P pairs E H addresses memory
        (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
      ⟨by rw [← nested]; exact heap.ready, heap.ordered, heap.compatible, heap.extent⟩
    cases clock with
    | zero =>
      simp only [Sem.later_zero, Sem.Result.bind]
      exact .inl (Sem.Reaches.timeout_of_star trace (by omega))
    | succ smallerClock =>
      simp only [Sem.later_succ]
      let calleeCfg : Cfg.Frame := {
        fn := f, blk := 0, rest := block.body
        env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
      let calleeNative : Lir.Frame := { fn := f, label := offset, pos := 0, env := targetEnv }
      have execution := smaller smallerClock (Nat.lt_succ_self _) [] body H addresses
        (holdRoots external (owned₁ ++ slotVals)) retU pre₂.localPriv .leaf []
        (calleeSource.params.map Prod.fst)
        (Ctx.entryWith (calleeSource.params.map Prod.fst) bs us) .leaf
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
        (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] []
        calleeSource consumedFd calleeCfg calleeNative memory context base bump limit regionBytes
        slots lists (saved :: callers) calleeLookup activation calleeHeap
      rw [erased] at execution
      cases result : Fir.eval F smallerClock
          (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body with
      | ok value =>
        rw [result] at execution
        simp only [Sem.Result.bind]
        rcases execution with ⟨returned, calleeCost, calleeTrace⟩ | failed
        · have reachCallee : Own.Plain.ReachablePreserved H returned.heap
              (holdRoots external (owned₁ ++ slotVals)) := returned.reachable
          have pre₃ := pre₂.call (Own.Plain.release_borrowed pre₁.epochs) reachCallee
            returned.privPreserved
          have hbalAfter : Balance returned.heap external ((returned.value :: owned₁) ++ slotVals) := by
            have hr' := Own.Plain.balance_resume returned.balance
            refine Own.Plain.SameRefs.balance ?_ hr'
            intro l; simp only [List.cons_append, refsIn_append, refsIn]; omega
          let finalSource : Cfg.Frame :=
            { source with rest := sourceTail, env := source.env.insert x returned.value }
          let finalTarget : Lir.Frame :=
            { saved with env := saved.env.insert x returned.word, dsts := [] }
          have returnStep : Lir.step lp
              { mem := returned.memory, ctx := context, stack := returned.frame :: saved :: callers } =
              .next { mem := returned.memory, ctx := context, stack := finalTarget :: callers } false := by
            obtain ⟨_, _, _, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := returned.terminator
            have hevalArgsR : Lir.evalArgs returned.frame.env [opR] = some [returned.word] := by
              simp [Lir.evalArgs, hevalR]
            have hbindR : Lir.bindParams saved.env saved.dsts [returned.word] =
                some (saved.env.insert x returned.word) := by
              simp [saved, Lir.bindParams]
            exact Lir.step_ret_caller hfnR hblkR hposR htermR hevalArgsR hbindR
          have resumedFrame : ArrNatFrameState P pairs E lp returned.addresses returned.heap.size
              (funcFirst bodies source.fn sourceFunction) function finalSource finalTarget :=
            ⟨savedFrame.lookup,
              savedFrame.cursor.withEnvs finalSource.env finalTarget.env [],
              (returned.history.words savedFrame.words savedFrame.bounded).bind destination
                returned.represented,
              (savedFrame.bounded.mono returned.history.growth).insert x returned.bounded,
              savedFrame.compatible.bind x returned.compatible⟩
          have rootEq : holdRoots (holdRoots external (owned₁ ++ slotVals)) [returned.value] =
              holdRoots external ((returned.value :: owned₁) ++ slotVals) := by
            funext location
            simp only [holdRoots, List.cons_append, refsIn_append, refsIn]
            omega
          have resumedHeap : ArrNatHeapState P pairs E returned.heap returned.addresses
              returned.memory external ((returned.value :: owned₁) ++ slotVals) context base
              returned.bump limit regionBytes returned.slots returned.lists :=
            ⟨by rw [← rootEq]; exact returned.state.ready, returned.state.ordered,
              returned.state.compatible, returned.state.extent⟩
          have hreach : Own.Plain.ReachablePreserved H returned.heap external :=
            reachCallee.of_holdRoots
          have hpriv' : Own.Plain.PrivPreserved H returned.heap priv :=
            returned.privPreserved.mono (fun _ h => Or.inl h)
          have allTrace := trace.trans (calleeTrace.trans (Lir.star_of_step returnStep))
          cases hru : (uniqs.getD f ([], false)).2 with
          | true =>
            simp only [hru, ↓reduceIte] at typed
            have hvU : Own.Plain.UniqVal F.ctors returned.heap external
                ((returned.value :: owned₁) ++ slotVals) returned.value := by
              have hvU0 := returned.uniqRet hru
              cases hvEq : returned.value with
              | lit _ | erased => trivial
              | ctor0 c => simpa [hvEq, Own.Plain.UniqVal] using hvU0
              | loc l =>
                rw [hvEq] at hvU0
                obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
                simp only [holdRoots, refsIn_append] at hextH
                exact ⟨b, hc, by omega, hedge,
                  by simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega⟩
            have state := pre₃.bindUniqOwned fresh returned.den hbalAfter hvU returned.retNoPriv
            have resumed : ArrNatActivation F P pairs E lp returned.heap returned.addresses external
                (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex sourceJoins ownedJoins k
                (funcFirst bodies source.fn sourceFunction) function finalSource finalTarget
                borrows uniqs retUniq priv rslots slotVals :=
              ⟨state, typed, resume returned.value, resumedFrame, bodyScope, rfl,
                (codeHasNonNatPrim_bind before.onlyNatPrims).2, before.joinsOnlyNatPrims⟩
            exact ArrNatResultAt.prefix allTrace hreach hpriv' returned.history (by omega)
              (next returned.heap returned.addresses external retUniq priv rslots slotVals
                (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
                finalTarget returned.memory context base returned.bump limit regionBytes
                returned.slots returned.lists callers sourceLookup resumed resumedHeap)
          | false =>
            simp only [hru, Bool.false_eq_true, ↓reduceIte] at typed
            have state := pre₃.bindOwned fresh returned.den hbalAfter returned.retNoPriv
            have resumed : ArrNatActivation F P pairs E lp returned.heap returned.addresses external
                (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex sourceJoins ownedJoins k
                (funcFirst bodies source.fn sourceFunction) function finalSource finalTarget
                borrows uniqs retUniq priv rslots slotVals :=
              ⟨state, typed, resume returned.value, resumedFrame, bodyScope, rfl,
                (codeHasNonNatPrim_bind before.onlyNatPrims).2, before.joinsOnlyNatPrims⟩
            exact ArrNatResultAt.prefix allTrace hreach hpriv' returned.history (by omega)
              (next returned.heap returned.addresses external retUniq priv rslots slotVals
                (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
                finalTarget returned.memory context base returned.bump limit regionBytes
                returned.slots returned.lists callers sourceLookup resumed resumedHeap)
        · exact ArrNatResultAt.of_fails (fails_prefix trace failed)
      | timeout =>
        rw [result] at execution
        simp only [Sem.Result.bind]
        exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
      | resource resource =>
        rw [result] at execution
        simp only [Sem.Result.bind]
        exact fails_prefix trace execution
      | trap =>
        rw [result] at execution
        simp only [Sem.Result.bind]
        rcases execution with ⟨cost, terminal, calleeTrace, trapped⟩ | failed
        · exact .inl ⟨_, terminal, trace.trans calleeTrace, trapped⟩
        · exact .inr (fails_prefix trace failed)
      | stuck => trivial
  · exact ArrNatResultAt.of_fails (by rw [arr_state_eq before.running]; exact failure)

theorem arrNat_tail_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    (smaller : ∀ k, k < clock → ArrNatPhysicalAtClock F P pairs E lp k borrows bodies uniqs)
    {f : Fir.FunId} {args : List Fir.Arg} :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.tcall f args) borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrNatResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.tcall f args))
    F.ctors retUniq priv
  have scope : (Own.Plain.signatures F).lookup f = some args.length ∧
      args.all (Own.Plain.argIn live) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true] using before.scope
  obtain ⟨calleeSource, _, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup scope.1
  obtain ⟨hretU, Γ', taken, htb, closed⟩ := Own.Plain.checkCode_tcall before.typed
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  let retU := (uniqs.getD f ([], false)).2
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, hw₁, hbrw, huniq, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_tail_sem before.owned taken htb closed
  obtain ⟨toks₁, tokens₁, roots₁⟩ := inv₁.roots
  have none := Own.Plain.closed_nil tokens₁ closed
  subst none
  have empty := Own.Plain.EnvRoots.nil_inv roots₁
  subst empty
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hw₁.rset).closed_nil (Own.Plain.closed_rset closed)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    obtain ⟨a, hma, ha⟩ := nat_evalArgs_mem_arg ownArgs (.loc l) hv
    cases a with
    | lit _ | erased => simp [Own.evalArg] at ha
    | var y => exact before.owned.privNoVar l hl y (havArgs y hma) ha
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals bs fields) := by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals bs fields) :=
    refs'.balance (by simpa using before.owned.counts)
  have calleeHeap : ArrNatHeapState P pairs E H addresses memory external
      (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
    ⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs']; simpa using heap.ready),
      heap.ordered, heap.compatible, heap.extent⟩
  have arity := source_call_arity scope.1 calleeLookup sourceArgs
  have fieldsArity : fields.length = calleeSource.params.length :=
    (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  have hreach : Own.Plain.ReachablePreserved H H external :=
    Own.Plain.ReachablePreserved.refl H external
  have hpriv : Own.Plain.PrivPreserved H H priv :=
    Own.Plain.PrivPreserved.refl before.owned.privNoEdge
  have history : HeapHistory H.size addresses H.size addresses := ⟨Nat.le_refl _, fun _ _ => rfl⟩
  rw [Fir.eval_tcall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  rw [ite_eq_left arity]
  have entryLayout := before.layout
  obtain ⟨fd, _, params, acc, _, _, _, _, lookup, sourceRange, layout, cursor, _⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let sourceBlock : Cfg.Block :=
    { params, body := acc.reverse, term := Cfg.Proof.tcallTerm source.fn f args }
  have blockLookup : fd.blocks[source.blk]? = some sourceBlock := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  by_cases self : f = source.fn
  · subst f
    have sameCallee : calleeSource = sourceFunction :=
      Option.some.inj (calleeLookup.symm.trans sourceLookup)
    subst calleeSource
    rcases arrNat_self_entry_activation admission sourceLookup entryLayout before.frame ownArgs
        den balance hbrw huniq before.owned.privBound before.owned.privNoEdge hprivArgs
        fieldsArity before.running memory context [] callers with entered | failure
    · obtain ⟨after, final, cost, body, erased, activation, sameFn, trace, charged⟩ := entered
      cases clock with
      | zero =>
        simp only [Sem.later_zero]
        exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
      | succ next' =>
        simp only [Sem.later_succ]
        have execution := smaller next' (Nat.lt_succ_self _) [] body H addresses external retU priv .leaf []
          (sourceFunction.params.map Prod.fst)
          (Ctx.entryWith (sourceFunction.params.map Prod.fst) bs us) .leaf
          (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
          (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
          (Own.Plain.selectOwnedVals bs fields) [] [] sourceFunction
          function after final memory context base bump limit regionBytes slots lists callers
          (by rw [sameFn]; exact sourceLookup) (by simpa only [sameFn] using activation) calleeHeap
        rw [erased] at execution
        exact ArrNatResultAt.prefix trace hreach hpriv history (by omega)
          (ArrNatResultAt.weaken (fun hr => ⟨hretU hr, rfl⟩) (fun _ h => h) execution)
    · exact ArrNatResultAt.of_fails failure
  · have terminal : sourceBlock.term = .tcall f args := by
      simp [sourceBlock, Cfg.Proof.tcallTerm, self]
    obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
      arrConsumeAll_entry admission.consuming nativeRange
    have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
    subst original
    have sameActual : actual = function :=
      Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
    subst actual
    obtain ⟨consumedBody, _, consumedBlock⟩ :=
      (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
    have argsLive : ∀ arg ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) arg :=
      fun _ _ y _ => arrNat_fused_false P pairs E function y
    have compatible := before.frame.compatible.args argsLive frameArgs
    obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
    rw [finished] at consumeRest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
    subst rest
    have fits : Cfg.Rc.Raw.argsFit ((arrNatTablesOf P pairs E).rawVar source.fn)
        ((arrNatTablesOf P pairs E).rawParams f 0) args = true :=
      arr_argsFit_noRaw (arrNatTablesOf_rawVar P pairs E source.fn) (by simp) args
    rcases position.tail_receipt before.frame.lookup consumedBlock rfl terminal
        before.frame.words.ofFused (RawWords.of_noRaw (arrNatTablesOf_rawVar P pairs E source.fn))
        fits frameArgs before.running memory context callers with success | failure
    · obtain ⟨argumentWords, nativeFunction, output, operands, represented, functionLookup,
        outputLookup, pos, term, evaluated⟩ := success
      have hrepTagged : ListRel (fun v w => valueWord addresses v = some w) fields argumentWords :=
        SlotsRel.to_tagged (by simp) represented
      obtain ⟨originalFd, block, consumedFd, callee, targetEnv, offset, body, _, _, erased,
        entered, traceEntry, _, activation⟩ :=
        arrNat_entry_activation admission calleeLookup (priv := priv) den balance hbrw huniq
          before.owned.privBound before.owned.privNoEdge hprivArgs hrepTagged compatible
          fieldsArity [] memory context callers
      have hrun := before.running
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      have called : Lir.step lp
          { mem := memory, ctx := context, stack := target :: callers } =
          .next { mem := memory, ctx := context, stack := callee :: callers } true := by
        simpa [hteq] using Lir.step_tail (mem := memory) (ctx := context) (rest := callers)
          functionLookup outputLookup pos term evaluated entered
      have trace := (Lir.star_of_step called).trans traceEntry
      simp only [Bool.toNat_true, Nat.add_zero] at trace
      cases clock with
      | zero =>
        simp only [Sem.later_zero]
        exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
      | succ next' =>
        simp only [Sem.later_succ]
        have execution := smaller next' (Nat.lt_succ_self _) [] body H addresses external retU priv .leaf []
          (calleeSource.params.map Prod.fst)
          (Ctx.entryWith (calleeSource.params.map Prod.fst) bs us) .leaf
          (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
          (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
          (Own.Plain.selectOwnedVals bs fields) [] [] calleeSource
          consumedFd
          { fn := f, blk := 0, rest := block.body,
            env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
          { fn := f, label := offset, pos := 0, env := targetEnv }
          memory context base bump limit regionBytes slots lists callers
          calleeLookup activation calleeHeap
        rw [erased] at execution
        exact ArrNatResultAt.prefix trace hreach hpriv history (by omega)
          (ArrNatResultAt.weaken (fun hr => ⟨hretU hr, rfl⟩) (fun _ h => h) execution)
    · exact ArrNatResultAt.of_fails failure

end CallSteps

/-! ## Section 6: Obligation O11 — Whole-Code Simulation (`eval_physical_arrNat`) -/

section BindDispatch
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {clock : Nat} {sourceJoins : List Fir.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

theorem arrNat_bind_result
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    (smaller : ∀ k, k < clock → ArrNatPhysicalAtClock F P pairs E lp k borrows bodies uniqs)
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : ArrNatPhysicalCode F P pairs E lp clock sourceJoins k borrows bodies uniqs) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins (.bind x rhs k) borrows bodies uniqs := by
  cases rhs with
  | arg arg => exact arrNat_argument_result admission arg next
  | ctor ctor args =>
    by_cases zero : ctor.arity = 0
    · exact arrNat_fieldless_result admission ctor args zero next
    · exact arrNat_allocation_result admission (by omega) next
  | proj y key i => exact arrNat_projection_result admission y key i next
  | prim op args => exact arrNat_prim_result admission op args next
  | call f args => exact arrNat_call_result admission smaller next

end BindDispatch

/-- **Obligation O11: Whole-code physical simulation on the unified arbitrary-precision `Nat` RC
route**, by well-founded induction on `((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)`.
Holds for ANY `lp : Lir.Program` satisfying `ArrNatProgramOk P pairs E lp` (both
`ArrayNatLower.lowerPublic` and lane N3's linked programs). -/
theorem eval_physical_arrNat {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs) (clock : Nat)
    (smaller : ∀ next, next < clock → ArrNatPhysicalAtClock F P pairs E lp next borrows bodies uniqs)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    ArrNatPhysicalCode F P pairs E lp clock sourceJoins code borrows bodies uniqs := by
  match code with
  | .act (.inc x n) k =>
    exact arrNat_physical_inc admission (eval_physical_arrNat admission clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact arrNat_physical_dec admission (eval_physical_arrNat admission clock smaller sourceJoins k)
  | .reset .. => exact arrNat_physical_reset
  | .reuse .. => exact arrNat_physical_reuse
  | .dropSlot s k =>
    exact arrNat_physical_dropSlot admission (eval_physical_arrNat admission clock smaller sourceJoins k)
  | .bind x rhs k =>
    exact arrNat_bind_result admission smaller
      (eval_physical_arrNat admission clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply arrNat_physical_declare
    intro sourceEnv
    exact eval_physical_arrNat admission clock smaller
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins) cont
  | .jmp j args =>
    apply arrNat_jump_result admission smaller
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact eval_physical_arrNat admission clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply arrNat_case_result admission
    intro body _
    exact eval_physical_arrNat admission clock smaller sourceJoins body
  | .ret arg => exact arrNat_physical_return admission arg
  | .tcall f args => exact arrNat_tail_result admission smaller
  | .trap => exact arrNat_physical_trap admission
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

/-- **Whole-code physical simulation on the unified BigNat RC route, at every clock.** -/
theorem checked_physical_arrNat {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs) :
    ∀ clock, ArrNatPhysicalAtClock F P pairs E lp clock borrows bodies uniqs := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller => exact eval_physical_arrNat admission clock smaller

/-! ## Section 7: Per-Function Entry Simulation, `cx_init`, `cx_drop`, & x86-64 Soundness -/

theorem arrNat_accepted_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {E : NatLower.Entries}
    {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered) :
    lowered.runtime.program.funcs[lowered.runtime.init]? = some Rt.Procs.cxInit := by
  obtain ⟨original, native, rfl, _⟩ := arrayNatLowerPublic_parts accepted
  obtain ⟨main, pairs, funcs, _, _, _, _, _, _, _, _, _, _, _, hlen, hprog, hinit, _⟩ :=
    arrayNatLower_parts native
  have lookup : original.program.funcs[original.init]? = some Rt.Procs.cxInit := by
    rw [hprog, hinit]
    have hraw : (ArrayNatLower.rawProgram (layoutOf P) E funcs main ll).funcs[(layoutOf P).init]? =
        some Rt.Procs.cxInit := by
      have h1 := arrNatRaw_init (l := layoutOf P) (E := E) (funcs := funcs) hlen main ll
      have hlt : (layoutOf P).init < (ArrayNatLower.rawProgram (layoutOf P) E funcs main ll).funcs.size := by
        simp only [ArrayNatLower.rawProgram, ArrayNative.wrappers, ArrayNative.procedures,
          ArrayNative.arrayProcs, Layout.init, Layout.incProc, List.size_toArray,
          List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_zipIdx]
        have hlen' : funcs.length = (layoutOf P).sourceCount := hlen
        omega
      rw [rawPublicArrNatProgram, Array.getElem?_push_lt hlt] at h1
      rw [Array.getElem?_eq_getElem hlt]
      exact h1
    simp only [Lir.Program.splitCriticalEdges_eq, Array.getElem?_map, hraw, Option.map_some,
      Public.Spec.cxInit_split]
  exact (Public.Spec.assemble_existing original (layoutOf P)
    (Array.getElem?_eq_some_iff.mp lookup).1).trans lookup

/-- Executing `cx_init` initializes an `ArrNatHeapState` over the empty unified heap. -/
theorem arrNat_public_init_heap {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {E : NatLower.Entries}
    {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered)
    (pairs : List (Nat × Cfg.Fun))
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      ArrNatHeapState P pairs E {} (fun _ => none) initialized (fun _ => 0) []
        context base base limit size.toNat [] (fun _ => []) := by
  obtain ⟨left, initialized, base, limit, execution, post, ready, extent⟩ :=
    Init.cxInit_ready_extent (q := { lowered.runtime.program with main := lowered.runtime.init })
      (arrNat_accepted_init accepted) rfl region readable
  refine ⟨left, initialized, base, limit, execution, post, ?_, Own.Rc.heapOk_empty,
    arrNatHeapCtorOk_empty _, extent⟩
  exact ready.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)

/-- Calling `cx_drop` (`lowered.drop`) on any live root `value` (including natural leaf cells!)
runs unified `Gen.decArr`, drops `value` via `Own.Rc.dropAll`, and restores `ArrNatHeapState`. -/
theorem arrNat_public_drop_sound {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {E : NatLower.Entries}
    {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {value : Own.RVal} {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hvw : valueWord addresses value = some word)
    (heap : ArrNatHeapState P pairs E H addresses memory external [value]
      context base bump limit regionBytes slots lists) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      ArrNatHeapState P pairs E H' addresses mem' external []
        context base bump limit regionBytes slots' lists' ∧
      ∀ clock, 1 + charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop }
          clock [word] memory context = .ok ([1], mem') := by
  obtain ⟨original, native, hlowEq, _⟩ := arrayNatLowerPublic_parts accepted
  obtain ⟨main', pairs', funcs', _, _, _, _, _, _, _, _, hca', _, hfn', hlen, hprog, _⟩ :=
    arrayNatLower_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have hdropIdx : lowered.drop = (ArrayNatLower.rawProgram (layoutOf P) E funcs main' ll).funcs.size := by
    rw [hlowEq]
    simp [Public.Spec.assemble, hprog, Lir.Program.splitCriticalEdges_eq]
  let srcLp := arrNatSourceStage P E (arrNatRawSource config P pairs E) lowered.drop ll
  have hlenSrc := arr_source_stage_len P (arrNatRawSource config P pairs E)
  have hdropRaw : srcLp.funcs[lowered.drop]? = some (Public.dropWrapper (layoutOf P).decProc) := by
    have hsz : (ArrayNatLower.rawProgram (layoutOf P) E
        (List.map (arrNatRawSource config P pairs E) (List.range P.base.size)) lowered.drop ll).funcs.size =
        (ArrayNatLower.rawProgram (layoutOf P) E funcs main' ll).funcs.size := by
      simp [ArrayNatLower.rawProgram, hlen]
    rw [hdropIdx, ← hsz]
    exact arrNatRaw_drop lowered.drop ll
  have hprocRaw : srcLp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
    arrNatRaw_dec_proc hlenSrc lowered.drop ll
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun k => external k + refsIn k [value]) context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext k; simp [holdRoots]
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, hret0⟩ :=
    decArr_release_unified hprocRaw hreadySplit hvw
  have hbal : Balance H external [value] := by
    intro k
    have hb := hreadySplit.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at hb ⊢
    omega
  have hHok' : Own.Rc.HeapOk H' := by
    obtain ⟨H₂, hd₂, _, hok₂⟩ := dropAll_heapOk H [value] hbal heap.ordered
    rw [hdrop] at hd₂; cases hd₂; exact hok₂
  have heap' : ArrNatHeapState P pairs E H' addresses mem' external []
      context base bump limit regionBytes slots' lists' :=
    ⟨hready'.congr_external (by funext k; simp [holdRoots, refsIn]), hHok',
      heap.compatible.dropAll H [value] hdrop, heap.extent⟩
  refine ⟨H', mem', slots', lists', charges, hdrop, heap', ?_⟩
  let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
  let fDrop0 : Lir.Frame := { fn := lowered.drop, label := 0, pos := 0, env := wEnv }
  let fDrop1 : Lir.Frame := { fn := lowered.drop, label := 0, pos := 1, env := wEnv }
  let fDec : Lir.Frame := { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word }
  have henterWrap : Lir.enter srcLp lowered.drop [word] = some fDrop0 := by
    simp [Lir.enter, hdropRaw, Public.dropWrapper, decrementWrapper, Lir.bindParams, wEnv, fDrop0]
  have hinitState : Lir.State.initial srcLp [word] memory context =
      some { mem := memory, ctx := context, stack := [fDrop0] } := by
    simp only [Lir.State.initial]
    rw [show srcLp.main = lowered.drop from rfl, henterWrap]; rfl
  have henterProc : Lir.enter srcLp (layoutOf P).decProc [word] = some fDec := by
    simp [Lir.enter, hprocRaw, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv, fDec]
  have hw0 : wEnv[0]? = some word := by simp [wEnv]
  have hcall : Lir.step srcLp { mem := memory, ctx := context, stack := [fDrop0] } =
      .next { mem := memory, ctx := context, stack := [fDec, fDrop1] } true := by
    have hblk : (Public.dropWrapper (layoutOf P).decProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
    exact Lir.step_call hdropRaw hblk (by simp [fDrop0]) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval, fDrop0, hw0]) henterProc
  have hprocStar := hret0 fDrop1 [] rfl
  have hdone : Lir.step srcLp { mem := mem', ctx := context, stack := [fDrop1] } =
      .done [1] mem' := by
    have hblk : (Public.dropWrapper (layoutOf P).decProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
    exact Lir.step_ret_done hdropRaw hblk rfl rfl (by simp [Lir.evalArgs, Lir.Arg.eval])
  have hstar : Sem.Star (Lir.semStep srcLp)
      { mem := memory, ctx := context, stack := [fDrop0] } (1 + charges)
      { mem := mem', ctx := context, stack := [fDrop1] } :=
    (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hprocStar
  intro clock hclk
  have hreaches : Sem.Reaches (Lir.semStep srcLp)
      { mem := memory, ctx := context, stack := [fDrop0] } clock (.ok ([1], mem')) :=
    Sem.Reaches.of_final hstar (Lir.semStep_done.mpr hdone ▸ .done) hclk
  have hsrcEval : Lir.eval srcLp clock [word] memory context = .ok ([1], mem') :=
    (Lir.runs_eval hinitState).eq hreaches
  have htr := arrNat_accepted_eval_transfer accepted hca hfn lowered.drop [word] memory context clock
    (by rw [hsrcEval]; intro h; cases h)
  exact htr.trans hsrcEval

section EntrySim
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {lp : Lir.Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {lowered : Public.Lowered} {root : Nat} {sourceFunction : Fir.Fun}
  {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
  {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
  {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
  {slots : List Slot} {lists : Nat → List Lir.Word}

/-- **General per-function entry simulation** over ANY `lp : Lir.Program` satisfying
`ArrNatProgramOk P pairs E lp` (with `lp.main = root`). Ready for direct instantiation on both
`ArrayNatLower.lowerPublic` and lane N3's linked programs. -/
theorem arrNat_entry_eval_sim
    (admission : ArrNatCodeAdmission F bodies P pairs E lp borrows uniqs)
    (hmain : lp.main = root)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrNatTablesOf P pairs E) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrNatHeapState P pairs E H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    Sem.Sim (ArrNatReturnedOutput P pairs E lp H addresses external context base limit regionBytes)
      Nat.succ (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval lp clock words memory context) := by
  apply arrNatResultAt_eval_sim_succ
  · have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
    simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
    rfl
  · intro clock
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, lookup, blockLookup, erased,
      entered, trace, _, activation⟩ := arrNat_entry_activation admission sourceLookup den balance
      hbrw huniq (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
      represented compatible arity [] memory context []
    have body := checked_physical_arrNat admission clock [] code H addresses external
      (uniqs.getD root ([], false)).2 (fun _ => False) .leaf []
      (sourceFunction.params.map Prod.fst)
      (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD root [])
        (uniqs.getD root ([], false)).1) .leaf
      (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
      (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values)
      (Own.Plain.selectOwnedVals (borrows.getD root []) values) [] [] sourceFunction
      consumedFd
      { fn := root, blk := 0, rest := block.body,
        env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values }
      { fn := root, label := offset, pos := 0, env := targetEnv }
      memory context base bump limit regionBytes slots lists [] sourceLookup activation
      (by simpa only [List.append_nil] using heap)
    rw [erased] at body
    have hinit : Lir.State.initial lp words memory context =
        some { mem := memory, ctx := context, stack := [callee] } := by
      simp only [Lir.State.initial, hmain, entered]; rfl
    have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
    refine ⟨_, hinit, ?_⟩
    rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun, ite_eq_left sourceArity]
    simp only [Sem.later]
    exact ArrNatResultAt.weaken (fun h => by cases h) (fun _ h => False.elim h)
      (ArrNatResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl (fun _ h => False.elim h))
        (HeapHistory.refl _ _) (by omega) body)

/-- **End-to-end FIR → `ArrayNatLower.lowerPublic` LIR simulation** at any exported root, given
`SlowEntriesRc` for the linked BigNat slow-path entries `E`. -/
theorem arrNat_public_entry_eval_sim
    {funcs : List Lir.Func}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (honlyNat : ArrayNatLower.progHasNonNatPrim F = false)
    (hslow : SlowEntriesRc
      (arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll) E
      (boolValOf (arrNatTablesOf P pairs E)))
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrNatTablesOf P pairs E) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrNatHeapState P pairs E H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll
    Sem.Sim (ArrNatReturnedOutput P pairs E raw H addresses external context base limit regionBytes)
      Nat.succ (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) := by
  obtain ⟨original, native, _, _⟩ := arrayNatLowerPublic_parts accepted
  obtain ⟨_, pairs', funcs', hsc, hna, hnz, hns, _, hsw, _, hcellOk, hca', hnsp, hfn', _⟩ :=
    arrayNatLower_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have adm : ArrNatCodeAdmission F bodies P pairs E
      (arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll) borrows uniqs :=
    ⟨hsc, hna, hnz, hns, layout_ctors_tag_le hcellOk, hca, hnsp, hsw, honlyNat,
      arrNat_programOk_of_lower hca hfn root ll hslow⟩
  exact eval_transfer_sim
    (arrNat_accepted_eval_transfer accepted hca hfn root words memory context)
    (arrNat_entry_eval_sim adm rfl sourceLookup den balance hbrw huniq represented compatible
      arity heap)

/-- Behavioral refinement corollary (`Sem.Behaviour.Refines`) for `ArrayNatLower.lowerPublic`. -/
theorem arrNat_public_entry_eval_refines
    {funcs : List Lir.Func}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (honlyNat : ArrayNatLower.progHasNonNatPrim F = false)
    (hslow : SlowEntriesRc
      (arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll) E
      (boolValOf (arrNatTablesOf P pairs E)))
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrNatTablesOf P pairs E) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrNatHeapState P pairs E H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll
    Sem.Behaviour.Refines
      (ArrNatReturnedOutput P pairs E raw H addresses external context base limit regionBytes)
      (Sem.behaviour (fun clock => Fir.run F clock root logical))
      (Sem.behaviour (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context)) :=
  Sem.Sim.refines (Fir.run_mono F root logical) (Lir.eval_mono _ words memory context)
    (arrNat_public_entry_eval_sim accepted hca hfn honlyNat hslow sourceLookup den balance hbrw
      huniq represented compatible arity heap)

/-- **Full end-to-end FIR → x86-64 object soundness** on the unified arbitrary-precision `Nat`
RC route: composes `arrNat_public_entry_eval_sim` with `Backend.call_sim_export` into
`X86.ObjectEval.call`. -/
theorem arrNat_object_call_sound
    {funcs : List Lir.Func}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (honlyNat : ArrayNatLower.progHasNonNatPrim F = false)
    (hslow : SlowEntriesRc
      (arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll) E
      (boolValOf (arrNatTablesOf P pairs E)))
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrNatTablesOf P pairs E) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrNatHeapState P pairs E H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists)
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc} {sym : String}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[root]? = some xf)
    (hconv : xf.conv = .sysvExport sym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv { l with main := root } bcfg.reps core₀ retAddr words memory context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    let raw := arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        ArrNatReturnedOutput P pairs E raw H addresses external context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => (art.stacked.program.blocks.size + 1) * (k + 1) + 1)
      (fun clock => Fir.run F clock root logical)
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) := by
  have hfront := arrNat_public_entry_eval_sim accepted hca hfn honlyNat hslow sourceLookup den
    balance hbrw huniq represented compatible arity heap
  have hback := Backend.call_sim_export hs hv he hapart hf hconv words memory context core₀
    baseAddr retAddr flags inv hout
  exact Sem.Sim.comp (X86.ObjectEval.call_mono art.object sym baseAddr core₀ flags) hfront hback

end EntrySim

end IxCC.Cfg.Rc.Proof.Array
