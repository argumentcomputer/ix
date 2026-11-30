import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedCompletion
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarRaw
import IxCC.Rt.Proof.StepTerm

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower
open IxCC.Rt.Rc.Procs
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

/-- The real fusedEnd receipt over the omitted registers (`Omit`, omitting both fused comparisons
and raw registers) and raw registers (`RawWords`). When either operand is a raw register it reads
at `rawFlag` and untags tagged operands; otherwise it reads both tagged. Every register below the
supply keeps its word. -/
theorem fused_switch_omit
    {T : Tables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (functionLookup : lp.funcs[fn]? = some F) (layout : Holds f F off starts C)
    {function : Cfg.Fun} {index : Nat} {block : Cfg.Block}
    (blockLookup : function.blocks[index]? = some block)
    {init : List Cfg.Instr} {cond : Lir.Cond} {a b : Fir.Arg}
    (receipt : fusable T (useCounts function) block = some (init, cond, a, b))
    {frame : Cfg.Frame} (empty : frame.rest = []) (done : FusedDone T function block frame)
    {st st' stF : St} (lowered : (fusedEnd f T index block cond a b).run st = .ok ((), st'))
    (labels : Labels st) (opened : Open st) (growth : Grows st' stF) (complete : Ext C stF)
    {addresses : AddressMap} {bound : Nat} {target : Lir.Env}
    (fresh : bound ≤ st.fresh)
    (registers : FusedWords addresses (Omit T f function) bound frame.env target)
    (raws : RawWords (T.rawVar f) frame.env target)
    {heap : Own.Heap} {mem : X86.Memory} {context : Word} {callers : List Lir.Frame}
    {x : Nat} {value : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    {alts : List (Key.CtorKey × Cfg.Edge)} {default : Option Cfg.Edge} {edge : Cfg.Edge}
    (terminator : block.term = .switch x alts default)
    (lookup : frame.env.get? x = some value)
    (constructor : value.asCtor T.known heap = some (key, fields))
    (selected : Cfg.selectEdge key alts default = some edge) :
    (∃ pe le target', EdgeOk C f T edge pe ∧ edge.back = decide (edge.target ≤ index) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem context callers (off + st.cur)
        (Lir.atState mem context fn (off + st.cur) st.acc.length target callers) le target' ∧
      FusedWords addresses (Omit T f function) bound frame.env target' ∧
      RawWords (T.rawVar f) frame.env target') ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context fn (off + st.cur) st.acc.length target callers) := by
  obtain ⟨y, op, actualAlts, actualDefault, body, comparison, actualTerm, _, _⟩ := fusable_some receipt
  have terms := actualTerm.symm.trans terminator
  simp only [Cfg.Term.switch.injEq] at terms
  obtain ⟨rfl, rfl, rfl⟩ := terms
  obtain ⟨y', op', va, vb, result, body', evaluated, resultEffect, resultLookup⟩ :=
    done init cond a b receipt empty
  rw [body] at body'
  simp only [List.append_cancel_left_eq, List.cons.injEq, Cfg.Instr.bind.injEq,
    Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq, and_true] at body'
  obtain ⟨rfl, rfl⟩ := body'
  have resultEqual : result = value := Option.some.inj (resultLookup.symm.trans lookup)
  subst result
  have liveFused : ∀ a₀ ∈ [a, b], LiveArg (Fused T function) a₀ :=
    fused_prim_live blockLookup (x := y) (op := op) (by rw [body]; simp)
  unfold fusedEnd at lowered
  cases hraw : hasRawVar T f [a, b] with
  | true =>
    simp only [hraw, ↓reduceIte] at lowered
    obtain ⟨operands, next, operandLowering, endLowering⟩ := run_bind lowered
    have operandState : next = st ∧ Lower.operandsAt f ([a, b].map (rawFlag T f)) [a, b] = .ok operands := by
      simp only [StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
        bind, Except.bind] at operandLowering
      split at operandLowering
      · cases operandLowering
      · rename_i actual actualLowering
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at operandLowering
        obtain ⟨rfl, rfl⟩ := operandLowering
        exact ⟨rfl, actualLowering⟩
    obtain ⟨rfl, operandsReceipt⟩ := operandState
    cases operands with
    | none =>
      rw [close_run] at endLowering
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at endLowering
      change closeSt _ (.fail .natOverflow) = st' at endLowering
      exact .inr (fails_closed functionLookup
        (closedAt_of (t := .fail .natOverflow) layout
          (by simpa only [endLowering] using growth) complete rfl)
        mem context target callers)
    | some las =>
      obtain ⟨us, st₁, hu, endLowering'⟩ := run_bind endLowering
      obtain ⟨ss, state, _, noCall, untagged⟩ := Scalar.untagAt_run (mem := mem) (ctx := context) hu
      obtain ⟨_, labels₁, opened₁⟩ := Mono.untagAt' T f [a, b] las hu labels opened
      obtain ⟨words, wordEvaluation, slots, reads⟩ :=
        slot_operands_words registers raws operandsReceipt (Scalar.argsFit_rawFlag T f [a, b])
          liveFused evaluated
      simp only [Own.primResult] at resultEffect
      cases natural : Own.natArgs [va, vb] with
      | none => simp [natural] at resultEffect
      | some ns =>
        obtain ⟨p, q, rfl, rfl, rfl⟩ := natArgs_two natural
        have nums := Scalar.slots_untag slots (by simp) natural
        obtain ⟨wu, wv, hzip, hwu, hwv⟩ :
            ∃ wu wv, List.zipWith Scalar.untagWord ([a, b].map (rawFlag T f)) words = [wu, wv] ∧
              wu.toNat = p ∧ wv.toNat = q := by
          generalize hzs : List.zipWith Scalar.untagWord ([a, b].map (rawFlag T f)) words = zs at nums
          rcases nums with _ | ⟨hp, rest⟩
          rcases rest with _ | ⟨hq, hnil⟩
          cases hnil
          exact ⟨_, _, rfl, hp, hq⟩
        obtain ⟨ρl₁, exec, keep₁, evalUs, _⟩ := untagged target words wordEvaluation
          (fun la member y equal => Nat.lt_of_lt_of_le (reads la member y equal) fresh)
        rw [hzip] at evalUs
        obtain ⟨u, u', rfl, uEval, u'Eval⟩ := Scalar.evalArgs_two_inv evalUs
        rw [terminator] at endLowering'
        simp only at endLowering'
        have growth₁ : Grows st₁ st' := fusedSwitch_grows endLowering' labels₁ opened₁
        have ext₁ : Ext C { next with acc := ss.reverse ++ next.acc, fresh := st₁.fresh } :=
          state ▸ (growth₁.trans growth).ext complete
        have star₁ := straight_star (rest := callers) functionLookup layout ext₁ opened noCall exec
        have selectedKey : (if cond.holds .w64 wu wv then T.known.boolTrue else T.known.boolFalse) =
            some key := by
          simp only [natural] at resultEffect
          rw [Scalar.cmp_sem_raw comparison hwu hwv] at resultEffect
          simp only at resultEffect
          exact key_of_bool resultEffect constructor
        obtain ⟨pe, le, edgeOk, back, resolved, reached₁⟩ := fused_sim
          (mem := mem) (ctx := context) (rest := callers) functionLookup layout endLowering'
          labels₁ opened₁ growth complete uEval u'Eval selectedKey selected
        have hcur : st₁.cur = next.cur := by rw [state]
        have hacc : st₁.acc = ss.reverse ++ next.acc := by rw [state]
        rw [hcur, hacc] at reached₁
        have reached := reached₁.prepend star₁ (Nat.le_refl _)
        have registers' : FusedWords addresses (Omit T f function) bound frame.env ρl₁ :=
          registers.agree fun found _ => keep₁ _ (Nat.lt_of_lt_of_le (registers.dom found) fresh)
        have raws' : RawWords (T.rawVar f) frame.env ρl₁ :=
          raws.agree fun found _ => keep₁ _ (Nat.lt_of_lt_of_le (registers.dom found) fresh)
        exact .inl ⟨pe, le, ρl₁, edgeOk, back, resolved, reached, registers', raws'⟩
  | false =>
    simp only [hraw, Bool.false_eq_true, ↓reduceIte] at lowered
    obtain ⟨operands, next, operandLowering, endLowering⟩ := run_bind lowered
    have operandState : next = st ∧ Lower.operands f [a, b] = .ok operands := by
      simp only [StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
        bind, Except.bind] at operandLowering
      split at operandLowering
      · cases operandLowering
      · rename_i actual actualLowering
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at operandLowering
        obtain ⟨rfl, rfl⟩ := operandLowering
        exact ⟨rfl, actualLowering⟩
    obtain ⟨rfl, operandsReceipt⟩ := operandState
    split at endLowering
    · rename_i left right
      rw [terminator] at endLowering
      simp only at endLowering
      have liveOmit : ∀ a₀ ∈ [a, b], LiveArg (Omit T f function) a₀ := by
        intro a₀ ha₀ y eq omitted
        subst a₀
        rcases omitted with fused | raw
        · exact liveFused (.var y) ha₀ y rfl fused
        · have htag := hasRawVar_arg_false hraw y (fused_argVars_member ha₀)
          rw [htag] at raw
          cases raw
      obtain ⟨words, wordEvaluation, represented, _⟩ :=
        fused_operands_words registers operandsReceipt liveOmit evaluated
      obtain ⟨wa, wb, rfl, hva, hvb⟩ : ∃ wa wb, words = [wa, wb] ∧
          valueWord addresses va = some wa ∧ valueWord addresses vb = some wb := by
        rcases represented with _ | ⟨head, rest⟩
        rcases rest with _ | ⟨second, rest⟩
        cases rest
        exact ⟨_, _, rfl, head, second⟩
      obtain ⟨leftEval, rightEval⟩ := lir_evalArgs_two wordEvaluation
      have selectedKey : (if cond.holds .w64 wa wb then T.known.boolTrue else T.known.boolFalse) =
          some key := by
        simp only [Own.primResult] at resultEffect
        cases natural : Own.natArgs [va, vb] with
        | none => simp [natural] at resultEffect
        | some ns =>
          obtain ⟨p, q, rfl, rfl, rfl⟩ := natArgs_two natural
          simp only [natural] at resultEffect
          rw [cmp_sem comparison hva hvb] at resultEffect
          simp only at resultEffect
          exact key_of_bool resultEffect constructor
      obtain ⟨pe, le, edgeOk, back, resolved, reached⟩ := fused_sim
        (mem := mem) (ctx := context) (rest := callers) functionLookup layout endLowering
        labels opened growth complete leftEval rightEval selectedKey selected
      exact .inl ⟨pe, le, target, edgeOk, back, resolved, reached, registers, raws⟩
    · rw [close_run] at endLowering
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at endLowering
      change closeSt _ (.fail .natOverflow) = st' at endLowering
      exact .inr (fails_closed functionLookup
        (closedAt_of (t := .fail .natOverflow) layout
          (by simpa only [endLowering] using growth) complete rfl)
        mem context target callers)

/-- The real fusedEnd receipt when the function has no raw registers (used on the array route). -/
theorem fused_switch
    {T : Tables} {f : Fir.FunId} (noRaw : ∀ y, T.rawVar f y = false)
    {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (functionLookup : lp.funcs[fn]? = some F) (layout : Holds f F off starts C)
    {function : Cfg.Fun} {index : Nat} {block : Cfg.Block}
    (blockLookup : function.blocks[index]? = some block)
    {init : List Cfg.Instr} {cond : Lir.Cond} {a b : Fir.Arg}
    (receipt : fusable T (useCounts function) block = some (init, cond, a, b))
    {frame : Cfg.Frame} (empty : frame.rest = []) (done : FusedDone T function block frame)
    {st st' stF : St} (lowered : (fusedEnd f T index block cond a b).run st = .ok ((), st'))
    (labels : Labels st) (opened : Open st) (growth : Grows st' stF) (complete : Ext C stF)
    {addresses : AddressMap} {bound : Nat} {target : Lir.Env}
    (registers : FusedWords addresses (Fused T function) bound frame.env target)
    {heap : Own.Heap} {mem : X86.Memory} {context : Word} {callers : List Lir.Frame}
    {x : Nat} {value : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    {alts : List (Key.CtorKey × Cfg.Edge)} {default : Option Cfg.Edge} {edge : Cfg.Edge}
    (terminator : block.term = .switch x alts default)
    (lookup : frame.env.get? x = some value)
    (constructor : value.asCtor T.known heap = some (key, fields))
    (selected : Cfg.selectEdge key alts default = some edge) :
    (∃ pe le target', EdgeOk C f T edge pe ∧ edge.back = decide (edge.target ≤ index) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem context callers (off + st.cur)
        (Lir.atState mem context fn (off + st.cur) st.acc.length target callers) le target' ∧
      FusedWords addresses (Fused T function) bound frame.env target') ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context fn (off + st.cur) st.acc.length target callers) := by
  obtain ⟨y, op, actualAlts, actualDefault, body, comparison, actualTerm, _, _⟩ := fusable_some receipt
  have terms := actualTerm.symm.trans terminator
  simp only [Cfg.Term.switch.injEq] at terms
  obtain ⟨rfl, rfl, rfl⟩ := terms
  obtain ⟨y', op', va, vb, result, body', evaluated, resultEffect, resultLookup⟩ :=
    done init cond a b receipt empty
  rw [body] at body'
  simp only [List.append_cancel_left_eq, List.cons.injEq, Cfg.Instr.bind.injEq,
    Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq, and_true] at body'
  obtain ⟨rfl, rfl⟩ := body'
  have resultEqual : result = value := Option.some.inj (resultLookup.symm.trans lookup)
  subst result
  unfold fusedEnd at lowered
  have hnr : hasRawVar T f [a, b] = false := hasRawVar_false noRaw _
  simp only [hnr, Bool.false_eq_true, ↓reduceIte] at lowered
  obtain ⟨operands, next, operandLowering, endLowering⟩ := run_bind lowered
  have operandState : next = st ∧ Lower.operands f [a, b] = .ok operands := by
    simp only [StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
      bind, Except.bind] at operandLowering
    split at operandLowering
    · cases operandLowering
    · rename_i actual actualLowering
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at operandLowering
      obtain ⟨rfl, rfl⟩ := operandLowering
      exact ⟨rfl, actualLowering⟩
  obtain ⟨rfl, operandsReceipt⟩ := operandState
  split at endLowering
  · rename_i left right
    rw [terminator] at endLowering
    simp only at endLowering
    obtain ⟨words, wordEvaluation, represented, _⟩ :=
      fused_compare_operands_words registers blockLookup receipt operandsReceipt evaluated
    obtain ⟨wa, wb, rfl, hva, hvb⟩ : ∃ wa wb, words = [wa, wb] ∧
        valueWord addresses va = some wa ∧ valueWord addresses vb = some wb := by
      rcases represented with _ | ⟨head, rest⟩
      rcases rest with _ | ⟨second, rest⟩
      cases rest
      exact ⟨_, _, rfl, head, second⟩
    obtain ⟨leftEval, rightEval⟩ := lir_evalArgs_two wordEvaluation
    have selectedKey : (if cond.holds .w64 wa wb then T.known.boolTrue else T.known.boolFalse) =
        some key := by
      simp only [Own.primResult] at resultEffect
      cases natural : Own.natArgs [va, vb] with
      | none => simp [natural] at resultEffect
      | some ns =>
        obtain ⟨p, q, rfl, rfl, rfl⟩ := natArgs_two natural
        simp only [natural] at resultEffect
        rw [cmp_sem comparison hva hvb] at resultEffect
        simp only at resultEffect
        exact key_of_bool resultEffect constructor
    obtain ⟨pe, le, edgeOk, back, resolved, reached⟩ := fused_sim
      (mem := mem) (ctx := context) (rest := callers) functionLookup layout endLowering
      labels opened growth complete leftEval rightEval selectedKey selected
    exact .inl ⟨pe, le, target, edgeOk, back, resolved, reached, registers⟩
  · rw [close_run] at endLowering
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at endLowering
    change closeSt _ (.fail .natOverflow) = st' at endLowering
    exact .inr (fails_closed functionLookup
      (closedAt_of (t := .fail .natOverflow) layout
        (by simpa only [endLowering] using growth) complete rfl)
      mem context target callers)


end IxCC.Cfg.Rc.Proof.Physical.Bridge
