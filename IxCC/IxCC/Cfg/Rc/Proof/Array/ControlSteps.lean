import IxCC.Cfg.Rc.Proof.Array.BasicSteps
import IxCC.Cfg.Rc.Proof.Native.ReturnCursor
import IxCC.Cfg.Rc.Proof.Native.TrapCursor
import IxCC.Cfg.Rc.Proof.Native.EntryCursor
import IxCC.Cfg.Rc.Proof.Physical.Jump
import IxCC.Cfg.Rc.Proof.Physical.CaseLayout
import IxCC.Cfg.Rc.Proof.Physical.CaseSelection
import IxCC.Cfg.Rc.Proof.Physical.CaseResult
import IxCC.Cfg.Rc.Proof.Physical.EntryActivation
import IxCC.Cfg.Rc.Proof.Physical.TailCall
import IxCC.Cfg.Rc.Proof.Physical.TailResult
import IxCC.Cfg.Rc.Proof.Physical.Bridge.DynamicTag
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarSwitch
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedSwitch
import IxCC.Cfg.Rc.Proof.Physical.Bridge.SwitchAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedBindings
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Cfg.Rc.Proof.JumpStep
import IxCC.Cfg.Rc.Proof.Extend
import IxCC.Own.Plain.Proof.Owned.Joins
import IxCC.Own.Plain.Proof.Owned.Takes
import IxCC.Own.Plain.Proof.Values
import IxCC.Own.Plain.Proof.Frames
import IxCC.Fir.Proof.Unfold

/-! # Certified RC Array Control-Flow Step Lemmas (`ControlSteps.lean`)

Proves all control-flow and terminal `ArrPhysicalCode` step lemmas for the certified RC array
route (`ArrayNative.lower` / `ArrayPublic.lower`):
* Section 1: Terminals & join declaration (`arr_physical_return`, `arr_physical_trap`,
  `arr_physical_declare`).
* Section 2: Consumed source layout, tagged edge traversal, and entry activation
  (`arr_source_layout`, `arr_take_edge`, `arr_entry_activation`).
* Section 3: Pattern matching (`arr_compatible_dispatches`, `arr_dynamic_switch`,
  `arr_switch_reaches`, `arr_case_entry`, `arr_case_result`).
* Section 4: Join jumps (`arr_jump_entry`, `arr_jump_result`).
* Section 5: Non-tail & tail calls (`arr_self_entry_activation`, `arr_call_result`,
  `arr_tail_result`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Terminals (`ret`, `trap`) and Join Declaration (`jp`) -/

theorem arr_argFits_noRaw {rawVar : Nat → Bool} (h : ∀ x, rawVar x = false) (arg : Fir.Arg) :
    Cfg.Rc.Raw.argFits rawVar false arg = true := by
  cases arg with
  | var x => simp [Cfg.Rc.Raw.argFits, h x]
  | lit _ | erased => rfl

theorem arr_argsFit_noRaw {rawVar : Nat → Bool} (h : ∀ x, rawVar x = false)
    {rs : List Bool} (hrs : ∀ r ∈ rs, r = false) :
    ∀ args : List Fir.Arg, Cfg.Rc.Raw.argsFit rawVar rs args = true
  | [] => rfl
  | a :: as => by
    cases rs with
    | nil =>
      simp only [Cfg.Rc.Raw.argsFit, Bool.and_eq_true]
      exact ⟨arr_argFits_noRaw h a, arr_argsFit_noRaw h (by simp) as⟩
    | cons r rs' =>
      have hr : r = false := hrs r List.mem_cons_self
      subst hr
      simp only [Cfg.Rc.Raw.argsFit, Bool.and_eq_true]
      exact ⟨arr_argFits_noRaw h a, arr_argsFit_noRaw h (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) as⟩

theorem ArrFusedCtorOk.arg {tables : Rt.Lower.Tables} {F : Nat → Prop} {env : Own.Env}
    (h : ArrFusedCtorOk tables F env) {a : Fir.Arg} (hlive : LiveArg F a) {v : Own.RVal}
    (hev : Own.evalArg env a = some v) : ArrValueCtorOk tables v := by
  cases a with
  | var y => exact h y v hev (hlive y rfl)
  | lit _ | erased => cases hev; trivial

theorem ArrActivation.return_value
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {pairs : List (Nat × Cfg.Fun)} (consuming : ArrayNative.consumeAll P = .ok pairs)
    (functions : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {roots : List Own.RVal}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : ArrActivation F P pairs (arrSourceStage P functions main ll) H addresses
      external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins (.ret arg)
      bound function source target borrows uniqs retUniq priv rslots slotVals)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ value logical word,
      Own.evalArg ownedEnv arg = some value ∧ Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      ArrHeapState P pairs H addresses memory external [value]
        context base bump limit regionBytes slots lists ∧
      Rt.Proof.RetAt (arrSourceStage P functions main ll) target word ∧
      valueWord addresses value = some word ∧ Own.Plain.Bounded H.size value ∧
      ArrValueCtorOk (arrTablesOf P pairs) value ∧
      (∀ k, priv k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value)) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P functions main ll))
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
  have argLive : Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg :=
    fused_term_live consumedBlock (args := [arg]) (fun x member => by
      simp only [Rt.Proof.otherUses, List.mem_append]
      exact .inr (by simpa [Cfg.Check.termVars] using Rt.Proof.argVars_of_mem member)) arg (by simp)
  have compatible := before.frame.compatible.arg argLive frameValue
  have heap' : ArrHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists :=
    ⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.ready, heap.ordered, heap.compatible,
      heap.extent⟩
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hnoRaw := arrTablesOf_noRaw P pairs
  rcases Cursor.ret position before.frame.lookup consumedBlock rfl rfl before.frame.words.ofFused
      (hnoRaw.ret source.fn) (arr_argFits_noRaw (hnoRaw.var source.fn) arg) frameValue
      before.running memory context callers with returned | failure
  · obtain ⟨word, represented, ret⟩ := returned
    exact .inl ⟨value, logical, word, ownValue, sourceValue, den, balance, heap', ret, represented,
      Own.Plain.den_bounded den, compatible, retNoPriv, uniqRet⟩
  · exact .inr failure

section Terminals
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.ret arg`** on the certified RC array route. -/
theorem arr_physical_return
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (arg : Fir.Arg) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.ret arg) borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  rcases before.return_value admission.scopedProgram admission.consuming
      (arrRawSource config P pairs) main sourceLookup heap callers with success | failure
  · obtain ⟨value, logical, word, _, sourceValue, den, balance, afterState, ret, represented,
      bounded, compatible, retNoPriv, uniqRet⟩ := success
    show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.ret arg))
      F.ctors retUniq priv
    simp only [Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    let returned : ArrReturned P pairs
        (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses
        external context base limit regionBytes logical F.ctors retUniq priv := {
      heap := H
      addresses := addresses
      memory := memory
      bump := bump
      slots := slots
      lists := lists
      frame := target
      value := value
      word := word
      den := den
      balance := balance
      state := afterState
      terminator := ret
      represented := represented
      bounded := bounded
      compatible := compatible
      preserved := fun _ _ _ h => h
      reachable := Own.Plain.ReachablePreserved.refl H external
      history := ⟨Nat.le_refl _, fun _ _ => rfl⟩
      privPreserved := Own.Plain.PrivPreserved.refl before.owned.privNoEdge
      retNoPriv := retNoPriv
      uniqRet := uniqRet }
    exact .inl ⟨returned, 0, .refl _⟩
  · exact ArrResultAt.of_fails failure

/-- **`.trap`** on the certified RC array route. -/
theorem arr_physical_trap
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins .trap borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    F.ctors retUniq priv
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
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

/-- **`.jp j params captured rec body cont`** on the certified RC array route. -/
theorem arr_physical_declare {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool}
    {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      ArrPhysicalCode F P config pairs main clock
        ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
           isRec := rec } :: sourceJoins) cont borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins
      (.jp j params captured rec body cont) borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont)))
    F.ctors retUniq priv
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses external retUniq priv rslots slotVals live Γ
    (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _ sourceFunction function
    source target memory context base bump limit regionBytes slots lists callers sourceLookup
    before.declare heap

end Terminals

/-! ## Section 2: Consumed Source Layout, Edge Traversal, and Entry Activation -/

/-- Recover the lowered `Rt.Proof.Lowered` receipt for a source function in `arrSourceStage`. -/
theorem arr_source_layout {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) {f : Nat} (range : f < P.base.size)
    (ll : ListLayout := {}) :
    ∃ original fd starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) original = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[f]? =
        some (arrRawSource config P pairs f) ∧
      Rt.Proof.Lowered (arrTablesOf P pairs) f fd (arrRawSource config P pairs f) starts := by
  obtain ⟨original, fd, hsource, hconsume, hlookup⟩ := arrConsumeAll_entry consuming range
  obtain ⟨fd', target, hlookup', htarget, _⟩ :=
    (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [range])
  rw [hlookup] at hlookup'
  cases hlookup'
  obtain ⟨params, raw, hraw, _, _⟩ := Rt.Proof.function_spec htarget
  obtain ⟨starts, hlayout⟩ := Rt.Proof.functionRaw_lowered hraw
    s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
  refine ⟨original, fd, starts, hsource, hconsume, hlookup, ?_, ?_⟩
  · have hlen := arr_source_stage_len P (arrRawSource config P pairs)
    rw [arrSourceStage, rawPublicArrProgram_get, hlen]
    simp [layoutOf, range]
  · simpa [arrRawSource, hlookup, hraw] using hlayout

/-- Traverse a lowered CFG edge on the certified RC array route (all registers tagged). -/
theorem arr_take_edge {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {fn blockId : Nat} {original actual : Cfg.Fun} {block targetBlock : Cfg.Block}
    {F : Lir.Func} {starts : Src.NatMap Nat} {off low : Nat} {C : List PBlock}
    (consuming : ArrayNative.consumeFunction P (layoutOf P) original = .ok actual)
    (actualLookup : (consumed P pairs).fun? fn = some actual)
    (blockLookup : original.blocks[blockId]? = some block)
    (functionLookup : lp.funcs[fn]? = some F)
    (layout : Lowered (arrTablesOf P pairs) fn actual F starts)
    (start : starts.get? blockId = some off) (held : Holds fn F off starts C) (lower : off ≤ low)
    {e : Cfg.Edge} (member : e ∈ block.term.edges)
    (targetLookup : original.blocks[e.target]? = some targetBlock)
    {pe : PEdge} {le : Lir.Edge} (edge : EdgeOk C fn (arrTablesOf P pairs) e pe)
    (resolved : resolveEdge fn off starts pe = .ok le)
    {addresses : AddressMap} {bound : Nat} {lexical saved cfgEnv : Own.Env}
    {registerEnv : Lir.Env}
    (sub : EnvSub lexical cfgEnv) (savedSub : EnvSub saved cfgEnv)
    (registers : FusedWords addresses (Fused (arrTablesOf P pairs) actual) bound cfgEnv registerEnv)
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
        ArrConsumedCursor P pairs lp
          { fn, blk := e.target, rest := targetBlock.body,
            env := Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values }
          { fn, label := offset, pos := 0, env := after } ∧
        EnvSub (Own.bindAll saved (targetBlock.params.map Prod.fst) values)
          (Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values) ∧
        FusedWords addresses (Fused (arrTablesOf P pairs) actual) bound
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
      simpa [Rt.Proof.operandsAt_noRaw (arrTablesOf_noRaw P pairs)] using lowered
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

/-- Construct the complete source/native `ArrActivation` on function entry. -/
theorem arr_entry_activation {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hnoToList : F.hasToList = false)
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f : Nat} {source : Fir.Fun} (sourceLookup : F.fun? f = some source)
    {H : Own.Heap} {external : Nat → Nat} {addresses : AddressMap}
    {priv : Nat → Prop}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v)
    (hprivB : ∀ l, priv l → l < H.size)
    (hprivE : ∀ l, priv l → Own.Rc.edgeCount H l = 0)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ values → v ≠ .loc l)
    (represented : ListRel (fun v w => valueWord addresses v = some w) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = source.params.length)
    (sourceCallers : List (Cfg.Frame × Fir.Var)) (mem : X86.Memory) (context : Lir.Word)
    (callers : List Lir.Frame) (ll : ListLayout := {}) :
    let lp := arrSourceStage P (arrRawSource config P pairs) main ll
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
          fn := f
          blk := 0
          rest := block.body
          env := Own.bindAll .leaf params values } sourceCallers H) true ∧
      ArrActivation F P pairs lp H addresses external params (Ctx.entryWith params bs us) .leaf
        (Fir.bindAll .leaf params logical) (Own.bindAll .leaf params values)
        (Own.Plain.selectOwnedVals bs values) [] [] []
        body (funcFirst bodies f source) consumedFd
        { fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf params values }
        { fn := f, label := offset, pos := 0, env := targetEnv }
        borrows uniqs retU priv .leaf [] := by
  dsimp only
  obtain ⟨body, range, bodyLookup, erased, typed, fresh, scope⟩ :=
    checked_owned_body checked sourceLookup
  have generation := (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have rangeP : f < P.base.size := by rw [generate_size generation]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_block checked range sourceLookup bodyLookup
  have real := functionBounds_params bounds blockLookup
  obtain ⟨original, consumedFd, starts, origLookup, receipt, consumedLookup, targetLookup, layout⟩ :=
    arr_source_layout consuming lowered main rangeP ll
  have sameOrig : original = fd := Option.some.inj (origLookup.symm.trans lookup)
  subst original
  obtain ⟨body', bodyRun, entryBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have wordArity : words.length = block.params.length :=
    represented.length_eq.symm.trans (arity.trans length.symm)
  obtain ⟨callee, prior, targetEnv, offset, entered, binding, trace, rawCursor⟩ :=
    Cursor.enter consumedLookup targetLookup layout entryBlock
      (Own.bindAll .leaf (block.params.map Prod.fst) values) words wordArity mem context callers
  have registers : FusedWords addresses (Fused (arrTablesOf P pairs) consumedFd)
      (funcFirst bodies f source)
      (Own.bindAll .leaf (block.params.map Prod.fst) values) targetEnv :=
    FusedWords.empty.boundParams represented (by simpa using length.trans arity.symm) real binding
  have cursor : ArrConsumedCursor P pairs (arrSourceStage P (arrRawSource config P pairs) main ll)
      { fn := f, blk := 0, rest := block.body,
        env := Own.bindAll .leaf (block.params.map Prod.fst) values }
      { fn := f, label := offset, pos := 0, env := targetEnv } :=
    ⟨body', bodyRun, rawCursor⟩
  rw [params] at cursor registers
  obtain ⟨sourceStep, atEntry⟩ := checked_entry_at checked range sourceLookup bodyLookup
    lookup blockLookup values arity sourceCallers H
  refine ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
    entered, trace, sourceStep, ?_⟩
  refine ⟨Own.Plain.ownedState_entryFull_exact (Own.Plain.signatures F) H external _
      (borrows.getD f []) (uniqs.getD f ([], false)).1 values logical den (by simpa using arity)
      fresh balance hbrw borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known priv
      huniq hprivB hprivE hprivArgs,
    typed, atEntry,
    ⟨consumedLookup, cursor, registers,
      (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den),
      (ArrFusedCtorOk.empty (arrTablesOf P pairs) _).bindAll _ _ compatible⟩,
    scope, rfl, ?_, by rw [erased]; exact program_hasToList_fun hnoToList range sourceLookup,
    fun _ h => nomatch h⟩
  intro actualBlock actualBlockLookup
  have sameBlock : actualBlock = { block with body := body' } :=
    Option.some.inj (actualBlockLookup.symm.trans entryBlock)
  subst actualBlock
  intro init condition left right fused empty
  have emptyBody : block.body = [] := empty
  rw [emptyBody] at bodyRun
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at bodyRun
  have bodyNil : body' = [] := bodyRun.symm
  obtain ⟨x, op, alts, default, actualBody, _⟩ := Rt.Proof.fusable_some fused
  simp only [bodyNil, List.length_cons, List.length_nil] at actualBody
  have lengths := congrArg List.length actualBody
  simp at lengths

/-! ## Section 3: Pattern Matching / Case (`arr_case_result`) -/

/-- The reserved `.arr` constructor key has `keyKind = none` under admitted tables. -/
theorem arr_keyKind_arr_none {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr) :
    keyKind (arrTablesOf P pairs) .arr = none := by
  unfold keyKind
  rw [arrTablesOf_known, arrTablesOf_ctors]
  have h1 : (P.base.known.natZero == some .arr) = false := by
    simp [beq_false_of_ne hnoZ]
  have h2 : (P.base.known.natSucc == some .arr) = false := by
    simp [beq_false_of_ne hnoS]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  unfold Fir.CtorInfo.ofKey
  cases hf : P.base.ctors.find? (·.key == .arr) with
  | none => rfl
  | some c' =>
    exfalso
    have hany : P.base.ctors.any (·.key == .arr) = true :=
      List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
        List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
    simp [hany] at hnoArr

/-- No admitted switch (with `switchOk` and lowered `switch`) can select the reserved `.arr` key! -/
theorem arr_selectEdge_ne_arr {T : Rt.Lower.Tables} {f : Fir.FunId} {src x : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hrun : (switch f T src x alts d).run st = .ok ((), st'))
    (harrNone : keyKind T .arr = none)
    (hok : switchOk T alts d = true)
    {key : Key.CtorKey} {e : Cfg.Edge} (hsel : Cfg.selectEdge key alts d = some e) :
    key ≠ .arr := by
  intro heq; subst heq
  simp only [switchOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨rfl, _⟩, _⟩ := hok
  obtain ⟨q, hq, hqk⟩ := selectEdge_key hsel
  unfold switch at hrun
  obtain ⟨es, st₁, h₁, _⟩ := run_bind hrun
  have hmem : ∀ {as : List (Key.CtorKey × Cfg.Edge)} {bs : List (KeyKind × PEdge)}
      {s₀ s₁ : St}, (as.mapM (switchAlt f T src)).run s₀ = .ok (bs, s₁) →
      ∀ p ∈ as, keyKind T p.1 ≠ none := by
    intro as
    induction as with
    | nil => intro _ _ _ _ _ hm; cases hm
    | cons hd tl ih =>
      intro bs s₀ s₁ hm p hp
      simp only [List.mapM_cons] at hm
      obtain ⟨b0, sm, hhead, hrest⟩ := run_bind hm
      rcases List.mem_cons.mp hp with rfl | htl
      · unfold switchAlt at hhead
        cases hk : keyKind T p.1 with
        | none =>
          rw [hk] at hhead
          exact False.elim (throw_not_ok _ _ (by rw [hhead]; rfl))
        | some kk => intro hc; exact Option.some_ne_none kk hc
      · obtain ⟨bt, sf, htlRun, _⟩ := run_bind hrest
        exact ih htlRun p htl
  have hne := hmem h₁ q hq
  rw [hqk] at hne
  exact hne harrNone

/-- `Dispatches` over `ArrHeapCtorOk` when `key ≠ .arr`, derived directly from `compatible_dispatches`
by masking array cells to `.dead` and stripping fields (which `Accepts` does not inspect). -/
theorem arr_compatible_dispatches {T : Rt.Lower.Tables} {H : Own.Heap}
    {v : Own.RVal} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {key : Key.CtorKey} {fs : List Own.RVal} {e : Cfg.Edge}
    (hpins : pinsApart T.known = true) (hok : switchOk T alts d = true)
    (hv : ArrValueCtorOk T v) (hheap : ArrHeapCtorOk T H)
    (hac : v.asCtor T.known H = some (key, fs))
    (hsel : Cfg.selectEdge key alts d = some e)
    (hneArr : key ≠ .arr) :
    Dispatches T H v alts := by
  have hvalOk : ValueCtorOk T v := by
    cases v with
    | lit _ | loc _ | erased => trivial
    | ctor0 c =>
      rcases hv with hokC | hArr
      · exact hokC
      · exfalso
        simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hac
        rw [hArr] at hac; exact hneArr hac.1.symm
  let maskCell : Own.Cell → Own.Cell
    | .dead => .dead
    | .live rc m b =>
      if b.ctor.key == .arr then .dead else .live rc m { ctor := b.ctor, fields := [] }
  let Hmask : Own.Heap := { cells := H.cells.map maskCell }
  have hHmask_cell : ∀ l, Hmask.cell? l = (H.cell? l).map maskCell := by
    intro l; simp [Hmask, Own.Heap.cell?, Array.getElem?_map]
  have hHmask_ok : HeapCtorOk T Hmask := by
    intro l rc m b hc
    rw [hHmask_cell] at hc
    cases h0 : H.cell? l with
    | none => simp [h0] at hc
    | some c0 =>
      rw [h0] at hc
      cases c0 with
      | dead => simp [maskCell] at hc
      | live rc0 m0 b0 =>
        simp only [Option.map_some, maskCell] at hc
        by_cases ha : (b0.ctor.key == .arr) = true
        · simp [ha] at hc
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc
          obtain ⟨rfl, rfl, rfl⟩ := hc
          rcases (hheap l rc0 m0 b0 h0).1 with ⟨hcok, hfl⟩ | ⟨harr, _⟩
          · exact ⟨hcok, hfl, fun _ hu => nomatch hu⟩
          · exfalso; rw [harr] at ha; simp [Fir.arrInfo] at ha
  have hacMask : ∃ fs', v.asCtor T.known Hmask = some (key, fs') := by
    cases v with
    | lit l =>
      cases l with
      | str _ => simp [Own.RVal.asCtor] at hac
      | nat n => cases n <;> exact ⟨fs, hac⟩
    | ctor0 _ | erased => exact ⟨fs, hac⟩
    | loc ℓ =>
      simp only [Own.RVal.asCtor] at hac ⊢
      cases h0 : H.cell? ℓ with
      | none => simp [h0] at hac
      | some c0 =>
        cases c0 with
        | dead => simp [h0] at hac
        | live rc m b =>
          have hne := hheap.ne_natInfo ℓ rc m b h0
          simp only [h0, Own.natCell?_of_ctor_ne hne, Option.some.injEq, Prod.mk.injEq] at hac
          obtain ⟨rfl, _⟩ := hac
          have hneB : (b.ctor.key == .arr) = false := beq_false_of_ne hneArr
          rw [hHmask_cell, h0]
          exact ⟨[], by simp only [Option.map_some, maskCell, hneB, Bool.false_eq_true, ↓reduceIte,
            Own.natCell?_of_ne _ hne]⟩
  obtain ⟨fs', hacM⟩ := hacMask
  have hdisM := compatible_dispatches hpins hok hvalOk hHmask_ok hacM hsel
  have haccIff : ∀ k, Accepts T H k v ↔ Accepts T Hmask k v := by
    intro k
    unfold Accepts
    cases hk : keyKind T k with
    | none => rfl
    | some kk =>
      cases kk with
      | zero | succ | imm _ => rfl
      | cell t =>
        cases v with
        | lit _ | ctor0 _ | erased =>
          constructor <;> (rintro ⟨_, _, _, _, h, _⟩; cases h)
        | loc ℓ =>
          constructor
          · rintro ⟨ℓ', rc, m, b, hEq, hcell, htag⟩
            cases hEq
            have hcell' : H.cell? ℓ = some (.live rc m b) := hcell
            have hneB : (b.ctor.key == .arr) = false := by
              simp only [Own.RVal.asCtor, hcell',
                Own.natCell?_of_ctor_ne (hheap.ne_natInfo ℓ rc m b hcell'), Option.some.injEq,
                Prod.mk.injEq] at hac
              exact beq_false_of_ne (hac.1.symm ▸ hneArr)
            refine ⟨ℓ, rc, m, { ctor := b.ctor, fields := [] }, rfl, ?_, htag⟩
            show Hmask.cell? ℓ = _
            rw [hHmask_cell, hcell']
            simp only [Option.map_some, maskCell, hneB, Bool.false_eq_true, ↓reduceIte]
          · rintro ⟨ℓ', rc, m, b, hEq, hcell, htag⟩
            cases hEq
            have hcell' : Hmask.cell? ℓ = some (.live rc m b) := hcell
            rw [hHmask_cell] at hcell'
            cases h0 : H.cell? ℓ with
            | none => simp [h0] at hcell'
            | some c0 =>
              cases c0 with
              | dead => simp [h0, maskCell] at hcell'
              | live rc0 m0 b0 =>
                simp only [h0, Option.map_some, maskCell] at hcell'
                by_cases ha : (b0.ctor.key == .arr) = true
                · simp [ha] at hcell'
                · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Own.Cell.live.injEq] at hcell'
                  obtain ⟨rfl, rfl, rfl⟩ := hcell'
                  exact ⟨ℓ, rc0, m0, b0, rfl, h0, htag⟩
  refine ⟨hdisM.1, fun p hp c fs0 hac0 => ?_⟩
  rw [hac] at hac0
  simp only [Option.some.injEq, Prod.mk.injEq] at hac0
  obtain ⟨rfl, _⟩ := hac0
  rw [haccIff p.1]
  exact hdisM.2 p hp key fs' hacM

/-- Switch dispatch for a dynamic `.loc ℓ` scrutinee over `UnifiedAllocatorReady`. -/
theorem arr_dynamic_switch {T : Rt.Lower.Tables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : Src.NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' stF : St}
    (hrun : (switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st) (ho : Open st)
    (hg : Grows st' stF) (hC : Ext C stF)
    {addresses : AddressMap} {H : Own.Heap} {ctx base bump limit : Lir.Word} {mem : X86.Memory}
    {external : Nat → Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    {rest : List Lir.Frame} {D : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (hready : UnifiedAllocatorReady H addresses mem external ctx base bump limit slots lists)
    (hρ : FusedWords addresses D sup ρ ρl) (hsup : sup ≤ st.fresh) (hxD : ¬ D x)
    {ℓ : Nat} (hv : ρ.get? x = some (.loc ℓ)) {c : Key.CtorKey} {fs : List Own.RVal}
    (hac : (Own.RVal.loc ℓ).asCtor T.known H = some (c, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e)
    (hdis : Dispatches T H (.loc ℓ) alts) (hneArr : c ≠ .arr)
    (hnc : ∀ l r m b, H.cell? l = some (.live r m b) → Own.natCell? m b = none) :
    ∃ pe le ρl', EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      FusedWords addresses D sup ρ ρl' ∧ ∀ y, y < sup → ρl'[y]? = ρl[y]? := by
  obtain ⟨wx, hrel, hwx⟩ := hρ.word hv hxD
  unfold switch at hrun
  obtain ⟨es, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨dd, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, hf₁, ho₁, hrel₁⟩ := alts_run (mapM_run h₁) hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, hf₂, ho₂, hdd⟩ := dflt_run h₃ hl₁
  have ho₂' := ho₂ (ho₁ ho)
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  have hfresh : st₂.fresh = st.fresh := hf₂.trans hf₁
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltIn C f T src alts es p q →
      EdgeOk C f T p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun p q h => ⟨h.1.2.1, h.1.2.2⟩
  dsimp only at h₄
  split at h₄
  · rename_i hnats
    obtain ⟨hall, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
        (natSwitch x es dd).run st₂ = .ok ((), st') := by
      split at h₄
      · exact ⟨by assumption, h₄⟩
      · exfalso
        obtain ⟨_, s, h₅, -⟩ := run_bind h₄
        exact throw_not_ok _ _ (by rw [h₅]; rfl)
    obtain ⟨t, rfl⟩ := natSwitch_grows h₆
    have hgF : Grows st₁ stF := (hg₂.trans (grows_close ho₂' t)).trans hg
    have hallNat : ∀ q ∈ es, q.1.isNat = true := by
      have h' : ∀ (a : KeyKind) (b : PEdge), (a, b) ∈ es → a.isNat = true := by simpa using hall
      intro q hq; exact h' q.1 q.2 hq
    obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ es := by
      cases es with
      | nil => simp at hnats
      | cons q _ => exact ⟨q, by simp⟩
    obtain ⟨p₀, hp₀, hpq₀⟩ := (hrel₁ hgF hC).exists_left hq₀
    obtain ⟨n, impossible⟩ := hdis.1 p₀ hp₀ (by rw [hpq₀.1]; simp [hallNat q₀ hq₀])
    cases impossible
  · rename_i hnats
    have hnone : ∀ q ∈ es, q.1.isNat = false := by
      intro q hq
      cases hqn : q.1.isNat
      · rfl
      · exfalso; apply hnats
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
    have hg₂F : Grows st₂ stF := (tagSwitch_grows h₄ hl₂ ho₂').trans hg
    have hgF : Grows st₁ stF := hg₂.trans hg₂F
    have hrelM : ListRel (AltIn C f T src alts es) alts es := ListRel.with_mem (hrel₁ hgF hC)
    have hddF := hdd hg₂F hC
    simp only [Own.RVal.asCtor, Own.Heap.cell?] at hac
    split at hac
    · rename_i rc mode b hcell
      simp only [hnc ℓ rc mode b hcell, Option.some.injEq, Prod.mk.injEq] at hac
      obtain ⟨rfl, -⟩ := hac
      have hcell' : H.cell? ℓ = some (.live rc mode b) := hcell
      obtain ⟨rfl, _⟩ := hready.idle.placed ℓ rc mode b hcell'
      obtain ⟨_, slot, _, _, placed, hlc⟩ := hready.idle.live_slot hcell'
      have equal : slot.address = wx := Option.some.inj (placed.symm.trans hrel)
      cases hlc with
      | arr hctorArr _ _ _ _ _ =>
        exfalso; exact hneArr (by rw [hctorArr]; rfl)
      | nat _ hb _ =>
        exfalso; exact hneArr (by rw [hb]; rfl)
      | ctor _ _ hcellAt =>
        rw [equal] at hcellAt
        have heven := live_pointer_even hcellAt
        have htag := live_tag_read hcellAt
        obtain ⟨pe, hpick, hok, hb⟩ : ∃ pe, (if cellTests es = [] then chainOrPick wx (immTests es) dd
            else chainOrPick (UInt64.ofNat b.ctor.tag) (cellTests es) dd) = some pe ∧ EdgeOk C f T e pe ∧
            e.back = decide (e.target ≤ src) := by
          by_cases hce : cellTests es = []
          · simp only [hce, ↓reduceIte]
            have hnoCell : ∀ q ∈ es, cellTest q = none := List.filterMap_eq_nil_iff.1 hce
            refine pick_tests hR (link_tests (g := immTest) (fun _ _ _ h => immTest_snd h)
              (fun p q hpq => ?_) hrelM) hddF hsel
            obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
            constructor
            · rintro ⟨a, pe, hga, ha⟩
              obtain ⟨w, hw, rfl, -⟩ := immTest_some.1 hga
              simp only [immOf, Option.some.injEq] at ha
              subst ha; rw [hw] at hk
              obtain ⟨t, rfl⟩ := keyKind_imm hk
              have := ctor0Word_odd t
              have h0 := and_one_toNat (ctor0Word t)
              rw [heven] at h0; simp at h0; omega
            · intro hpc
              have hAcc := (hdis.2 p hp b.ctor.key b.fields (by simp [Own.RVal.asCtor, Own.Heap.cell?, hcell, hnc ℓ rc _ b hcell'])).2 hpc
              obtain ⟨k, e'⟩ := q
              cases k with
              | imm w => simp only at hk; simp only [Accepts, hk, valWord] at hAcc; cases hAcc
              | cell t => exact absurd (hnoCell _ hq) (by simp [cellTest])
              | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
              | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
          · simp only [hce, ↓reduceIte]
            refine pick_tests hR (link_tests (g := cellTest) (fun _ _ _ h => cellTest_snd h)
              (fun p q hpq => ?_) hrelM) hddF hsel
            obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
            have hiff := hdis.2 p hp b.ctor.key b.fields (by simp [Own.RVal.asCtor, Own.Heap.cell?, hcell, hnc ℓ rc _ b hcell'])
            rw [← hiff]
            obtain ⟨k, e'⟩ := q
            simp only at hk
            cases k with
            | cell t =>
              simp only [Accepts, hk]
              constructor
              · rintro ⟨a, pe, hga, ha⟩
                obtain ⟨t', ht', rfl, -⟩ := cellTest_some.1 hga
                cases ht'; simp only [immOf, Option.some.injEq] at ha
                exact ⟨ℓ, rc, .dyn, b, rfl, hcell, ha.symm⟩
              · rintro ⟨ℓ', rc', mode', b', hℓ, hcell', htag'⟩
                cases hℓ; rw [hcell] at hcell'; cases hcell'
                exact ⟨_, _, rfl, by simp [immOf, htag']⟩
            | imm w =>
              simp only [Accepts, hk, valWord]
              constructor
              · rintro ⟨a, pe, hga, -⟩; simp [cellTest] at hga
              · intro h; cases h
            | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
            | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
        obtain ⟨le, ρl', hle, hρl', hr⟩ := tagSwitch_even (mem := mem) (ctx := ctx) (rest := rest)
          hF hH h₄ hl₂ ho₂' hg hC hwx heven htag hpick
        refine ⟨pe, le, ρl', hok, hb, hle, hr, ?_⟩
        rcases hρl' with rfl | rfl
        · exact ⟨hρ, fun _ _ => rfl⟩
        · exact ⟨hρ.marker (hfresh ▸ hsup) _, fun y hy =>
            Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (hfresh ▸ hsup)))⟩
    · cases hac

/-- Read switch checks from `Rt.checkSwitches P.base = .ok ()` for `arrTablesOf P pairs`. -/
theorem arr_admitted_switch_checks {P : Program} (pairs : List (Nat × Cfg.Fun))
    (accepted : Rt.checkSwitches P.base = .ok ())
    {f label x : Nat} {function : Cfg.Fun} {block : Cfg.Block}
    (functionLookup : P.base.fun? f = some function)
    (blockLookup : function.blocks[label]? = some block)
    {alts : List (Key.CtorKey × Cfg.Edge)} {default : Option Cfg.Edge}
    (terminator : block.term = .switch x alts default) :
    pinsApart (arrTablesOf P pairs).known = true ∧
      switchOk (arrTablesOf P pairs) alts default = true := by
  have checked := checkSwitches_ok accepted
  simp only [switchesOk, Bool.and_eq_true, List.all_eq_true] at checked
  have selected := checked.2 _ (Src.NatMap.mem_toList functionLookup)
    block (List.mem_of_getElem? blockLookup)
  simp only [blockSwitchOk, terminator] at selected
  have hkk : ∀ k, keyKind (arrTablesOf P pairs) k = keyKind (Rt.Lower.tables P.base) k := fun k => by
    simp [keyKind, arrTablesOf_known, arrTablesOf_ctors, Rt.Lower.tables]
  have distinct : ∀ alternatives, testsDistinct (arrTablesOf P pairs) alternatives =
      testsDistinct (Rt.Lower.tables P.base) alternatives := by
    intro alternatives
    induction alternatives with
    | nil => rfl
    | cons head tail ih =>
      simp only [testsDistinct, ih, altTest, hkk]
  have natural : ∀ key, natAlt (arrTablesOf P pairs) key =
      natAlt (Rt.Lower.tables P.base) key := fun k => by
    simp [natAlt, hkk]
  refine ⟨by simpa [arrTablesOf_known] using checked.1, ?_⟩
  simpa only [switchOk, distinct, natural] using selected

/-- Unified-heap switch cursor dispatch (`fused_switch`, `arr_dynamic_switch`, or `scalar_switch`). -/
theorem arr_switch_reaches {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr)
    {source : Cfg.Frame} {target : Lir.Frame}
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : ArrFrameState P pairs lp addresses H.size bound function source target)
    (range : source.fn < P.base.size) {fd : Cfg.Fun} {block : Cfg.Block}
    (sourceLookup : P.base.fun? source.fn = some fd)
    (blockLookup : fd.blocks[source.blk]? = some block)
    (finished : source.rest = []) {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)}
    {default : Option Cfg.Edge} (terminal : block.term = .switch x alts default)
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrHeapCtorOk (arrTablesOf P pairs) H)
    (real : bound ≤ supOf function)
    (done : ∀ b, function.blocks[source.blk]? = some b →
      FusedDone (arrTablesOf P pairs) function b source)
    {value : Own.RVal} (lookup : source.env.get? x = some value)
    {key : Key.CtorKey} {fields : List Own.RVal}
    (constructor : value.asCtor (arrTablesOf P pairs).known H = some (key, fields))
    {edge : Cfg.Edge} (selected : Cfg.selectEdge key alts default = some edge)
    (callers : List Lir.Frame) :
    (∃ F starts off C low pe le targetEnv,
      lp.funcs[source.fn]? = some F ∧ Lowered (arrTablesOf P pairs) source.fn function F starts ∧
      starts.get? source.blk = some off ∧ Holds source.fn F off starts C ∧ off ≤ low ∧
      EdgeOk C source.fn (arrTablesOf P pairs) edge pe ∧
      edge.back = decide (edge.target ≤ source.blk) ∧
      resolveEdge source.fn off starts pe = .ok le ∧
      ReachesEdge lp source.fn F mem context callers low
        (Lir.atState mem context target.fn target.label target.pos target.env callers) le targetEnv ∧
      FusedWords addresses (Fused (arrTablesOf P pairs) function) bound source.env targetEnv) ∨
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
  obtain ⟨pins, accepted⟩ := arr_admitted_switch_checks pairs switches sourceLookup blockLookup terminal
  obtain ⟨fd', block', F, starts, off, C, state, final, hfd, hb, hF, layout, start,
    held, lowering, extension, labels, opened, supply, _, fn, label, pos⟩ := rawCursor
  have sameFd : fd' = function := Option.some.inj (hfd.symm.trans frame.lookup)
  subst fd'
  have sameBlock : block' = { block with body := body' } :=
    Option.some.inj (hb.symm.trans actualBlockLookup)
  subst block'
  have lowering0 := rest_nil lowering
  cases fused : fusable (arrTablesOf P pairs) (useCounts function) { block with body := body' } with
  | some row =>
    obtain ⟨init, condition, left, right⟩ := row
    simp only [fused] at lowering0
    have hdone : FusedDone (arrTablesOf P pairs) function { block with body := body' }
        { source with rest := [] } := by
      have hsEq : { source with rest := [] } = source := by cases source; simp_all
      rw [hsEq]; exact done { block with body := body' } actualBlockLookup
    rcases fused_switch hF held actualBlockLookup fused rfl hdone lowering0 labels opened
        (Grows.refl _) extension frame.words terminal lookup constructor selected with
        success | failure
    · obtain ⟨pe, le, targetEnv, edgeOk, back, resolved, reached, words⟩ := success
      refine .inl ⟨F, starts, off, C, off + state.cur, pe, le, targetEnv, hF, layout,
        start, held, Nat.le_add_right _ _, edgeOk, back, resolved, ?_, words⟩
      simpa only [fn, label, pos] using reached
    · exact .inr (by simpa only [fn, label, pos] using failure)
  | none =>
    rw [fused] at lowering0
    simp only [terminal, term] at lowering0
    have materialized : ¬ Fused (arrTablesOf P pairs) function x := by
      intro omitted
      have impossible := (fused_once omitted actualBlockLookup).2 alts default terminal
      rw [fused] at impossible; cases impossible
    have fresh : bound ≤ state.fresh := Nat.le_trans real supply
    have hneArr : key ≠ .arr :=
      arr_selectEdge_ne_arr lowering0 (arr_keyKind_arr_none hnoArr hnoZ hnoS) accepted selected
    have hdis : Dispatches (arrTablesOf P pairs) H value alts :=
      arr_compatible_dispatches pins accepted (frame.compatible x value lookup materialized)
        compatibleHeap constructor selected hneArr
    have reaches : ∃ pe le targetEnv,
        EdgeOk C source.fn (arrTablesOf P pairs) edge pe ∧
        edge.back = decide (edge.target ≤ source.blk) ∧
        resolveEdge source.fn off starts pe = .ok le ∧
        ReachesEdge lp source.fn F mem context callers (off + state.cur)
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
          le targetEnv ∧
        FusedWords addresses (Fused (arrTablesOf P pairs) function) bound source.env targetEnv := by
      by_cases cell : ∃ location, value = .loc location
      · obtain ⟨location, rfl⟩ := cell
        obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, h5, _⟩ :=
          arr_dynamic_switch hF held lowering0 labels opened (Grows.refl _) extension
            ready frame.words fresh materialized lookup constructor selected hdis hneArr
            compatibleHeap.noNat
        exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h5⟩
      · have hvalOk : ValueCtorOk (arrTablesOf P pairs) value := by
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

/-- Enter the selected branch of a `case` on the certified RC array route. -/
theorem arr_case_entry {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {default : Option Own.Plain.Code}
    {key : Key.CtorKey} {body : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.case x alts default) rslots)
    (selected : ownCase key alts default = some body)
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : ArrFrameState P pairs lp addresses H.size bound function source target)
    (range : source.fn < P.base.size) (real : bound ≤ supOf function)
    (done : ∀ block, function.blocks[source.blk]? = some block →
      FusedDone (arrTablesOf P pairs) function block source)
    {value : Own.RVal} (lookup : ρ.get? x = some value) {fields : List Own.RVal}
    (constructor : value.asCtor (arrTablesOf P pairs).known H = some (key, fields))
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrHeapCtorOk (arrTablesOf P pairs) H)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ after final cost,
      At F P after ρ saved body rslots ∧
      ArrFrameState P pairs lp addresses H.size bound function after final ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧
      final.dsts = [] ∧ after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        FusedDone (arrTablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  have lexical : EnvSub ρ source.env := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := sourceState
    exact sub
  obtain ⟨fd, block, edges, fallback, edge, targetBlock, sourceLookup, blockLookup,
    finished, terminal, choice, noArgs, forward, targetLookup, noParams, enteredLayout⟩ :=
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
    | some chosen =>
      rw [initial] at choice; cases choice; exact .inl (selectEdge_mem initial)
    | none => rw [initial] at choice; exact .inr choice
  have same := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases arr_switch_reaches consuming switches hnoArr hnoZ hnoS frame range sourceLookup blockLookup
      finished terminal ready compatibleHeap real done (lexical x value lookup) constructor choice
      callers with reached | failure
  · obtain ⟨native, starts, off, chunks, low, pe, le, targetEnv, nativeLookup, layout, start,
      held, lower, edgeOk, back, resolved, reached, words⟩ := reached
    have arguments : Own.evalArgs ρ edge.args = some [] := by simp [noArgs, Own.evalArgs]
    rcases arr_take_edge receipt frame.lookup blockLookup nativeLookup layout start held lower
        member targetLookup edgeOk resolved lexical lexical words arguments
        (by simp [noParams]) (by simp [noParams]) reached with failure | success
    · exact .inr (same.symm ▸ failure)
    · obtain ⟨offset, charges, currentLabel, values, finalEnv, targetStart, labelLower, represented,
        binding, trace, actualBack, costBound, charged, entered, savedEnv, registers⟩ := success
      simp only [noParams, List.map_nil, Own.bindAll] at entered registers
      let after : Cfg.Frame := { source with blk := edge.target, rest := targetBlock.body }
      let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := finalEnv }
      rw [← same] at trace
      refine .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, enteredLayout,
        ⟨frame.lookup, entered, registers, frame.bounded, frame.compatible⟩,
        trace, rfl, rfl, ?_⟩
      intro consumedTarget foundTarget
      obtain ⟨targetBody, mapping, actualTarget⟩ :=
        (arrConsume_function_parts receipt).2.2.2.2.2 targetLookup
      rw [foundTarget] at actualTarget; cases actualTarget
      intro init condition left right fused empty
      have originalEmpty : targetBlock.body = [] := empty
      have actualEmpty : targetBody = [] := by
        simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
      obtain ⟨x, op, alts, default, nonempty, _⟩ := fusable_some fused
      simp [actualEmpty] at nonempty
  · exact .inr (same.symm ▸ failure)

private theorem firCase_hasToList {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code}
    {body : Fir.Code}
    (hal : Fir.altsHaveToList alts = false) (hd : Fir.optHasToList d = false)
    (hsel : firCase key alts d = some body) : body.hasToList = false := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.optHasToList] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.altsHaveToList, Bool.or_eq_false_iff] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

section CaseStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.case x alts dflt`** on the certified RC array route. -/
theorem arr_case_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (next : ∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      ArrPhysicalCode F P config pairs main clock sourceJoins body borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.case x alts dflt)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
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
        have known : (arrTablesOf P pairs).known = F.known := by
          rw [arrTablesOf_known]
          exact congrArg Own.Tables.known
            (generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2)
        have ctor : value.asCtor (arrTablesOf P pairs).known H = some (key, ownFields) := by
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
        rcases arr_case_entry admission.consuming admission.switches admission.noArrCtor
            admission.noArrNatZero admission.noArrNatSucc before.layout chosen before.frame
            nativeRange real before.fused ownedLookup ctor heap.ready heap.compatible
            before.running callers with success | failure
        · obtain ⟨after, final, cost, layout, frame, trace, running, sameFn, fused⟩ := success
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
          have activation : ArrActivation F P pairs
              (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses
              external live Γb Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins body
              (funcFirst bodies after.fn sourceFunction) function after final
              borrows uniqs retUniq priv rslots slotVals :=
            ⟨ownedB, typed, layout, by simpa only [sameFn] using frame,
              by rw [erased]; exact firCase_scope parts.2.1 parts.2.2 selected, running, fused,
              by rw [erased]; obtain ⟨hal, hd⟩ := code_hasToList_case before.noToList; exact firCase_hasToList hal hd selected,
              before.joinsNoToList⟩
          have smaller : (Own.Plain.eraseCode body).size <
              (Own.Plain.eraseCode (.case x alts dflt)).size := by
            have size := firCase_size selected
            rw [erased]
            simp only [Own.Plain.eraseCode, Fir.Code.size]
            omega
          rw [← erased]
          exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
            (HeapHistory.refl _ _) (by omega)
            (next body smaller H addresses external retUniq priv rslots slotVals live Γb Δ
              sourceEnv ownedEnv roots lex ownedJoins
              sourceFunction function after final memory context base bump limit regionBytes slots
              lists callers (by simpa only [sameFn] using sourceLookup) activation heap)
        · exact ArrResultAt.of_fails failure

end CaseStep

/-! ## Section 4: Join Jumps (`arr_jump_entry`, `arr_jump_result`) -/

/-- Enter the selected join block on the certified RC array route. -/
theorem arr_jump_entry
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved rest : List Own.Plain.JEntry}
    {j : Fir.JoinId} {args : List Fir.Arg} {entry : Own.Plain.JEntry} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.jmp j args) rslots)
    (found : Own.Plain.lookupJ j saved = some (entry, rest))
    {values : List Own.RVal} (arguments : Own.evalArgs ρ args = some values)
    (arity : values.length = entry.params.length)
    {addresses : AddressMap} {heapSize bound : Nat} {function : Cfg.Fun}
    (frame : ArrFrameState P pairs lp addresses heapSize bound function source target)
    (range : source.fn < P.base.size)
    (paramsReal : ∀ fd, P.base.fun? source.fn = some fd →
      ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
        ∀ x ∈ block.params.map Prod.fst, x < bound)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ after final cost,
      At F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf ∧
      ArrFrameState P pairs lp addresses heapSize bound function after final ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧
      entry.charged.toNat ≤ cost ∧ final.dsts = [] ∧
      after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        FusedDone (arrTablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := sourceState
  obtain ⟨bj, scope', ps, loEntry, loBody, bodyFirst, label, idEq, previous, lower,
    paramsEq, chargeRec, bodyLayout, savedSub, savedBelow, psLower, bodyLower, bodySlot, psUpper,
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
      nativeLower, edgeOk, back, resolved, reached⟩ :=
    rawCursor.jump_reaches frame.lookup actualBlockLookup rfl
      (show ({ block with body := _ } : Cfg.Block).term = .jump edge from rfl) mem context callers
  have length : targetBlock.params.length = values.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have real := paramsReal fd lookup bj targetBlock targetLookup'
  have same := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases arr_take_edge receipt frame.lookup blockLookup nativeLookup layout start held nativeLower
      member targetLookup' edgeOk resolved sub savedSub frame.words arguments length real
      reached with failure | success
  · exact .inr (same.symm ▸ failure)
  · obtain ⟨offset, charges, currentLabel, words, targetEnv, targetStart, labelLower, represented,
      binding, trace, actualBack, costBound, charged, entered, savedEnv, registers⟩ := success
    let after : Cfg.Frame := { source with
      blk := bj
      rest := targetBlock.body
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
    refine .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, restored,
      ⟨frame.lookup, entered, registers, frame.bounded.bindAll _ bounded,
        frame.compatible.bindAll _ _ compatible⟩,
      trace, costBound, rfl, rfl, ?_⟩
    intro consumedTarget foundTarget
    obtain ⟨targetBody, mapping, actualTarget⟩ :=
      (arrConsume_function_parts receipt).2.2.2.2.2 targetLookup'
    rw [foundTarget] at actualTarget; cases actualTarget
    intro init condition left right fused empty
    have originalEmpty : targetBlock.body = [] := empty
    have actualEmpty : targetBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
    obtain ⟨x, op, alts, default, nonempty, _⟩ := fusable_some fused
    simp [actualEmpty] at nonempty

section JumpStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.jmp j args`** on the certified RC array route. -/
theorem arr_jump_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll)
    {j : Fir.JoinId} {args : List Fir.Arg}
    (next : ∀ entry rest, Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
        ArrPhysicalCode F P config pairs main clock (entry.after rest) body borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.jmp j args) borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.jmp j args))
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
        obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
        exact range
      have programSize : P.base.size = F.size :=
        generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
      have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
      have arity : vs.length = eo.params.length := by rw [params, lengths]; exact length
      have realParams : ∀ fd, P.base.fun? source.fn = some fd →
          ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
            ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies source.fn sourceFunction :=
        fun fd fdLookup label block blockLookup =>
          checked_block_params admission.scopedProgram sourceRange sourceLookup fdLookup blockLookup
      rcases arr_jump_entry admission.consuming before.layout ownedLookup ownArgs arity before.frame
          nativeRange realParams before.running memory context callers with entered | failure
      · obtain ⟨after, final, cost, afterLayout, afterFrame, trace, costBound, running, sameFn,
          fused⟩ := entered
        obtain ⟨hentryTL, hafterTL⟩ := lookupJ_hasToList before.joinsNoToList found
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses
            external (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies after.fn sourceFunction) function after final
            borrows uniqs retUniq priv .leaf [] :=
          ⟨state, typed, afterLayout, by simpa only [sameFn] using afterFrame,
            by rw [erased]; exact scope, running, fused, by rw [erased]; exact hentryTL, hafterTL⟩
        have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ [])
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
          exact ArrResultAt.prefix trace hreach hpriv history (by omega)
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
            exact ArrResultAt.prefix trace hreach hpriv history (by omega)
              (smaller k (Nat.lt_succ_self _) (entry.after rest) eo.body H addresses external retUniq priv
                .leaf [] (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction function
                after final memory context base bump limit regionBytes slots lists callers
                lookupAfter activation heap')
      · exact ArrResultAt.of_fails failure
    · simp only [Fir.jumpTo, ite_eq_right length]; trivial

end JumpStep

/-! ## Section 5: Non-Tail Calls and Tail Calls (`arr_call_result`, `arr_tail_result`) -/

/-- Self-tail back-edge re-entry into block 0 on the certified RC array route. -/
theorem arr_self_entry_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hnoToList : F.hasToList = false)
    {pairs : List (Nat × Cfg.Fun)} (consuming : ArrayNative.consumeAll P = .ok pairs)
    {lp : Lir.Program}
    {H : Heap} {addresses : AddressMap} {external : Nat → Nat} {priv : Nat → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {rslots : Src.NatMap Own.RVal}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (sourceState : At F P source ρ saved (.tcall source.fn args) rslots)
    (frame : ArrFrameState P pairs lp addresses H.size (funcFirst bodies source.fn sourceFunction)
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
      ArrActivation F P pairs lp H addresses external (sourceFunction.params.map Prod.fst)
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
  obtain ⟨fd, scopeNames, params, acc, next, supply, low, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, joins⟩ := sourceState
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let edge : Cfg.Edge := { target := 0, args, back := true }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?]
      using layout
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨body, _, bodyLookup, erased, typed, fresh, sourceScope⟩ :=
    checked_owned_body checked sourceLookup
  obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, _, bounds⟩ :=
    checked_entry_block checked range sourceLookup bodyLookup
  have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
  subst entryFd
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry consuming nativeRange
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  obtain ⟨_, _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨restInstrs, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst restInstrs
  obtain ⟨native, starts, off, chunks, lowLabel, pe, le, nativeLookup, lowering, start, held,
      nativeLower, edgeOk, back, resolved, reached⟩ :=
    rawCursor.jump_reaches frame.lookup actualBlockLookup rfl rfl mem context callers
  have length : entryBlock.params.length = fields.length := entryLength.trans arity.symm
  have same := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases arr_take_edge receipt frame.lookup blockLookup nativeLookup lowering start held nativeLower
      member entryBlockLookup edgeOk resolved sub (Cfg.Proof.sub_leaf source.env) frame.words
      arguments length (functionBounds_params bounds entryBlockLookup) reached with failure | success
  · exact .inr (same.symm ▸ failure)
  · obtain ⟨offset, charges, label, argumentWords, targetEnv, targetStart, labelLower, represented,
      binding, trace, actualBack, costBound, charged, entered, savedSub, registers⟩ := success
    have frameArgs := Cfg.Proof.evalArgs_sub sub arguments
    have compatible := frame.compatible.args (edge_live actualBlockLookup member) frameArgs
    obtain ⟨sourceStep, entryAt⟩ := checked_entry_at checked range sourceLookup bodyLookup
      lookup entryBlockLookup fields arity sourceCallers H
    have entryAt' := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
      (sourceFunction.params.map Prod.fst) fields)
    rw [entryParams] at entered registers savedSub
    let after : Cfg.Frame := {
      fn := source.fn
      blk := 0
      rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := targetEnv }
    rw [← same] at trace
    refine .inl ⟨after, final, charges + (decide (offset ≤ label)).toNat, body, erased, ?_, rfl,
      trace, costBound⟩
    refine ⟨Own.Plain.ownedState_entryFull_exact (Own.Plain.signatures F) H external _
        (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1 fields logical den
        (by simpa using arity) fresh balance hbrw borrows uniqs
        (uniqs.getD source.fn ([], false)).2 F.ctors F.known priv
        huniq hprivB hprivE hprivArgs,
      typed, entryAt', ⟨frame.lookup, entered, registers,
        frame.bounded.bindAll _ (Own.Plain.dens_bounded den),
        frame.compatible.bindAll _ _ compatible⟩, sourceScope, rfl, ?_,
      by rw [erased]; exact program_hasToList_fun hnoToList range sourceLookup,
      fun _ h => nomatch h⟩
    intro consumedTarget foundTarget
    obtain ⟨entryBody, mapping, actualTarget⟩ :=
      (arrConsume_function_parts receipt).2.2.2.2.2 entryBlockLookup
    rw [foundTarget] at actualTarget; cases actualTarget
    intro init condition left right fused empty
    have originalEmpty : entryBlock.body = [] := empty
    have actualEmpty : entryBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
    obtain ⟨x, op, alts, default, nonempty, _⟩ := fusable_some fused
    simp [actualEmpty] at nonempty

private theorem arr_evalArgs_mem_arg {ρo : Own.Env} :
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
        · obtain ⟨a', hm'', ha'⟩ := arr_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem arr_evalArgs_mem_split {ρo : Own.Env} :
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
          · rcases arr_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases arr_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem arr_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Own.Plain.Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact arr_checkCallBorrowed_zip h x hm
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
        · exact arr_checkCallBorrowed_zip h x hm'
    | lit _ | erased =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact arr_checkCallBorrowed_zip h x hm'

section CallSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.bind x (.call f args) k`** on the certified RC array route. -/
theorem arr_call_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll)
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.call f args) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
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
    intro l
    have h1 := refs l
    simp only [refsIn_append] at h1 ⊢; dsimp only [bs]; omega
  have balance : Balance H (holdRoots external (owned₁ ++ slotVals))
      (Own.Plain.selectOwnedVals bs fields) :=
    balance_hold.mp (refsAll.balance before.owned.counts)
  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩
    · obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
      cases a with
      | lit _ | erased => simp [Own.evalArg] at ha
      | var y => exact before.owned.privNoVar l hp y (havArgs y hma) ha
    · rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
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
          have hbrwY := arr_checkCallBorrowed_zip hcb y hma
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
    · rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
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
          have hbrwY := arr_checkCallBorrowed_zip hcb y hma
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
    have liveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
    obtain ⟨argumentWords, evaluated, represented, _⟩ :=
      fused_operands_words before.frame.words operandsLowered liveArgs frameArgs
    have compatible := before.frame.compatible.args liveArgs frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    let saved : Lir.Frame := { target with pos := target.pos + 1, dsts := [x] }
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
      entered, traceEntry, _, activation⟩ :=
      arr_entry_activation admission.scopedProgram admission.noToList admission.consuming admission.lowering main
        calleeLookup (priv := pre₂.localPriv) den balance hbrw huniq
        (fun l hl => (pre₂.localPriv_facts hl).1) (fun l hl => (pre₂.localPriv_facts hl).2)
        hprivArgs represented compatible fieldsArity
        (({ source with rest := sourceTail }, x) :: []) memory context (saved :: callers) ll
    have hrun := before.running
    have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
      cases target; simp_all
    have calledStep : Lir.step (arrSourceStage P (arrRawSource config P pairs) main ll)
        { mem := memory, ctx := context, stack := target :: callers } =
        .next { mem := memory, ctx := context, stack := callee :: saved :: callers } true := by
      simpa [hteq, saved] using Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        functionLookup outputLookup position statement evaluated entered
    have trace := (Lir.star_of_step calledStep).trans traceEntry
    simp only [Bool.toNat_true, Nat.add_zero] at trace
    have savedFrame : ArrFrameState P pairs
        (arrSourceStage P (arrRawSource config P pairs) main ll)
        addresses H.size (funcFirst bodies source.fn sourceFunction) function
        { source with rest := sourceTail } saved :=
      ⟨before.frame.lookup, continuation.withEnvs source.env target.env [x], before.frame.words,
        before.frame.bounded, before.frame.compatible⟩
    have fused : ∀ value block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block
          { source with rest := sourceTail, env := source.env.insert x value } :=
      fun value => arrConsumed_call_done before.frame.lookup before.frame.cursor head
        hcons (source.env.insert x value)
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals bs fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location
      simp only [holdRoots, refsIn_append, List.append_nil, bs]
      omega
    have calleeHeap : ArrHeapState P pairs H addresses memory (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
      ⟨by rw [← nested]; exact heap.ready, heap.ordered, heap.compatible, heap.extent⟩
    cases clock with
    | zero =>
      simp only [Sem.later_zero, Sem.Result.bind]
      exact .inl (Sem.Reaches.timeout_of_star trace (by omega))
    | succ smallerClock =>
      simp only [Sem.later_succ]
      let calleeCfg : Cfg.Frame := {
        fn := f
        blk := 0
        rest := block.body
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
          have returnStep : Lir.step (arrSourceStage P (arrRawSource config P pairs) main ll)
              { mem := returned.memory, ctx := context, stack := returned.frame :: saved :: callers } =
              .next { mem := returned.memory, ctx := context, stack := finalTarget :: callers } false := by
            obtain ⟨hretRun, fnR, blkR, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := returned.terminator
            have hevalArgsR : Lir.evalArgs returned.frame.env [opR] = some [returned.word] := by
              simp [Lir.evalArgs, hevalR]
            have hbindR : Lir.bindParams saved.env saved.dsts [returned.word] =
                some (saved.env.insert x returned.word) := by
              simp [saved, Lir.bindParams]
            exact Lir.step_ret_caller hfnR hblkR hposR htermR hevalArgsR hbindR
          have resumedFrame : ArrFrameState P pairs
              (arrSourceStage P (arrRawSource config P pairs) main ll)
              returned.addresses returned.heap.size (funcFirst bodies source.fn sourceFunction)
              function finalSource finalTarget :=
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
          have resumedHeap : ArrHeapState P pairs returned.heap returned.addresses returned.memory
              external ((returned.value :: owned₁) ++ slotVals) context base returned.bump limit
              regionBytes returned.slots returned.lists :=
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
            have resumed : ArrActivation F P pairs
                (arrSourceStage P (arrRawSource config P pairs) main ll) returned.heap
                returned.addresses external (live ++ [x])
                ((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex sourceJoins ownedJoins k
                (funcFirst bodies source.fn sourceFunction) function
                finalSource finalTarget borrows uniqs retUniq priv rslots slotVals :=
              ⟨state, typed, resume returned.value, resumedFrame, bodyScope, rfl,
                fused returned.value, (code_hasToList_bind before.noToList).2, before.joinsNoToList⟩
            exact ArrResultAt.prefix allTrace hreach hpriv' returned.history (by omega)
              (next returned.heap returned.addresses external retUniq priv rslots slotVals
                (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
                finalTarget returned.memory context base returned.bump limit regionBytes
                returned.slots returned.lists callers sourceLookup resumed resumedHeap)
          | false =>
            simp only [hru, Bool.false_eq_true, ↓reduceIte] at typed
            have state := pre₃.bindOwned fresh returned.den hbalAfter returned.retNoPriv
            have resumed : ArrActivation F P pairs
                (arrSourceStage P (arrRawSource config P pairs) main ll) returned.heap
                returned.addresses external (live ++ [x])
                ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex sourceJoins ownedJoins k
                (funcFirst bodies source.fn sourceFunction) function
                finalSource finalTarget borrows uniqs retUniq priv rslots slotVals :=
              ⟨state, typed, resume returned.value, resumedFrame, bodyScope, rfl,
                fused returned.value, (code_hasToList_bind before.noToList).2, before.joinsNoToList⟩
            exact ArrResultAt.prefix allTrace hreach hpriv' returned.history (by omega)
              (next returned.heap returned.addresses external retUniq priv rslots slotVals
                (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1) Δ
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
                finalTarget returned.memory context base returned.bump limit regionBytes
                returned.slots returned.lists callers sourceLookup resumed resumedHeap)
        · exact ArrResultAt.of_fails (fails_prefix trace failed)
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
  · exact ArrResultAt.of_fails (by rw [arr_state_eq before.running]; exact failure)

/-- **`.tcall f args`** on the certified RC array route. -/
theorem arr_tail_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll)
    {f : Fir.FunId} {args : List Fir.Arg} :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.tcall f args) borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.tcall f args))
    F.ctors retUniq priv
  have scope : (Own.Plain.signatures F).lookup f = some args.length ∧
      args.all (Own.Plain.argIn live) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true] using before.scope
  obtain ⟨calleeSource, calleeRange, calleeLookup, calleeArity⟩ :=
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
    obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
    cases a with
    | lit _ | erased => simp [Own.evalArg] at ha
    | var y => exact before.owned.privNoVar l hl y (havArgs y hma) ha
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals bs fields) := by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals bs fields) :=
    refs'.balance (by simpa using before.owned.counts)
  have calleeHeap : ArrHeapState P pairs H addresses memory external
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
  obtain ⟨fd, scopeNames, params, acc, next, supply, low, slotBase, lookup, sourceRange, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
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
    rcases arr_self_entry_activation admission.scopedProgram admission.noToList admission.consuming sourceLookup
        entryLayout before.frame ownArgs den balance hbrw huniq
        before.owned.privBound before.owned.privNoEdge hprivArgs fieldsArity before.running
        memory context [] callers with entered | failure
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
        exact ArrResultAt.prefix trace hreach hpriv history (by omega)
          (ArrResultAt.weaken (fun hr => ⟨hretU hr, rfl⟩) (fun _ h => h) execution)
    · exact ArrResultAt.of_fails failure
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
    have argsLive : ∀ arg ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg :=
      fused_term_live consumedBlock (fun x member => by
        simp only [Rt.Proof.otherUses, List.mem_append]
        exact .inr (by simpa [sourceBlock, Cfg.Proof.tcallTerm, self, Cfg.Check.termVars]
          using Rt.Proof.argVars_of_mem member))
    have compatible := before.frame.compatible.args argsLive frameArgs
    obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
    rw [finished] at consumeRest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
    subst rest
    have hnoRaw := arrTablesOf_noRaw P pairs
    have fits : Cfg.Rc.Raw.argsFit ((arrTablesOf P pairs).rawVar source.fn)
        ((arrTablesOf P pairs).rawParams f 0) args = true :=
      arr_argsFit_noRaw (hnoRaw.var source.fn) (by simp [hnoRaw.params f 0]) args
    rcases position.tail_receipt before.frame.lookup consumedBlock rfl terminal
        before.frame.words.ofFused (RawWords.of_noRaw (hnoRaw.var source.fn)) fits
        frameArgs before.running memory context callers with success | failure
    · obtain ⟨argumentWords, nativeFunction, output, operands, represented, functionLookup,
        outputLookup, pos, term, evaluated⟩ := success
      have hrepTagged : ListRel (fun v w => valueWord addresses v = some w) fields argumentWords :=
        SlotsRel.to_tagged (by simp [hnoRaw.params f 0]) represented
      obtain ⟨originalFd, block, consumedFd, callee, targetEnv, offset, body, calleeCfgLookup,
        calleeBlockLookup, erased, entered, traceEntry, _, activation⟩ :=
        arr_entry_activation admission.scopedProgram admission.noToList admission.consuming admission.lowering main
          calleeLookup (priv := priv) den balance hbrw huniq
          before.owned.privBound before.owned.privNoEdge hprivArgs hrepTagged compatible
          fieldsArity [] memory context callers ll
      have hrun := before.running
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      have called : Lir.step (arrSourceStage P (arrRawSource config P pairs) main ll)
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
        exact ArrResultAt.prefix trace hreach hpriv history (by omega)
          (ArrResultAt.weaken (fun hr => ⟨hretU hr, rfl⟩) (fun _ h => h) execution)
    · exact ArrResultAt.of_fails failure

end CallSteps

end IxCC.Cfg.Rc.Proof.Array
