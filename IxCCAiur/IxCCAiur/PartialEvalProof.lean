import IxCCAiur.PartialEvalSVal
import IxCCAiur.PartialEvalArith56
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

open private forall₂_replicate from IxCCAiur.PartialEvalValEq

/-! ## Section 6: Main Mutual Backward Simulation & Top-Level Composition -/

section BackwardSim

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Syntactic & Environment Helpers -/

mutual

theorem isCleanExpr_imp_isPlainExpr : ∀ e : Expr, isCleanExpr e = true → isPlainExpr e = true
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by cases h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    isCleanList_imp_isPlainList xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    isCleanExpr_imp_isPlainExpr x h
  | .binary _ l r, h => by
    simp only [isCleanExpr, isPlainExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCleanExpr_imp_isPlainExpr l h.1, isCleanExpr_imp_isPlainExpr r h.2⟩
  | .letValue _ rhs body, h => by
    simp only [isCleanExpr, isPlainExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCleanExpr_imp_isPlainExpr rhs h.1.2, isCleanExpr_imp_isPlainExpr body h.2⟩
  | .matchValue scrut arms, h => by
    simp only [isCleanExpr, isPlainExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCleanExpr_imp_isPlainExpr scrut h.1, isCleanArms_imp_isPlainArms arms h.2⟩

theorem isCleanList_imp_isPlainList : ∀ xs : List Expr, isCleanList xs = true → isPlainList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanList, isPlainList, Bool.and_eq_true] at h ⊢
    exact ⟨isCleanExpr_imp_isPlainExpr x h.1, isCleanList_imp_isPlainList xs h.2⟩

theorem isCleanArms_imp_isPlainArms :
    ∀ arms : List (Pat × Expr), isCleanArms arms = true → isPlainArms arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isCleanArms, isPlainArms, Bool.and_eq_true] at h ⊢
    exact ⟨isCleanExpr_imp_isPlainExpr b h.1.2, isCleanArms_imp_isPlainArms rest h.2⟩

end

omit [Field F] [DecidableEq F] in
theorem notPEGe_of_not_hasPEPrefix {y : String} (h : hasPEPrefix y = false) : NotPEGe 0 y := by
  intro n _ heq
  subst heq
  rw [hasPEPrefix_peVarName] at h
  cases h

omit [Field F] [DecidableEq F] in
theorem qualifyName_of_noDoubleColon {nm : String} (h : hasDoubleColon nm.toList = false) :
    qualifyName nm = qualified nm := by
  unfold qualifyName
  simp [h]

omit [Field F] [DecidableEq F] in
theorem callsAnyArms_of_mem {ns : List String} {p : Pat} {b : Expr} {arms : List (Pat × Expr)}
    (hmem : (p, b) ∈ arms) (hcall : callsAny ns b = true) :
    callsAnyArms ns arms = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [callsAnyArms, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact Or.inl hcall
    · exact Or.inr (ih htl)

omit [Field F] [DecidableEq F] in
theorem mem_fns_of_mem_fnMap {fns : List Fn} {nm : String} {callee : Fn}
    (h : (nm, callee) ∈ fns.map fun f => (f.name, f)) :
    callee ∈ fns ∧ callee.name = nm := by
  obtain ⟨g, hg, heq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨hg, rfl⟩

omit [Field F] [DecidableEq F] in
theorem peFn_name (cfg : PEConfig) (fnMap : List (String × Fn)) (f : Fn) :
    (peFn cfg fnMap f).name = f.name := by
  unfold peFn; split <;> rfl

omit [Field F] [DecidableEq F] in
theorem peFn_params (cfg : PEConfig) (fnMap : List (String × Fn)) (f : Fn) :
    (peFn cfg fnMap f).params = f.params := by
  unfold peFn; split <;> rfl

omit [Field F] [DecidableEq F] in
theorem partialEvalFns_map_name (cfg : PEConfig) (fns : List Fn) :
    (partialEvalFns cfg fns).map (·.name) = fns.map (·.name) := by
  unfold partialEvalFns
  rw [List.map_map]
  exact List.map_congr_left fun f _ => peFn_name cfg _ f

omit [DecidableEq F] in
theorem map_qualifyArms (arms : List (Pat × Expr)) :
    ((arms.map fun (p, b) => (qualifyPat p, qualifyExpr b)).map
        fun (p, b) => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) p,
          Aiur.Generic.Expr.map (Nat.cast : Nat → F) b)) =
      arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [List.map_cons, qualifyPatF, qualifyExprF, ih]

theorem evalLetsN_emitResidual_inv {w : World F} {d : Nat}
    {loc0 loc2 : Environment F Nat} {bs : LetBinds} {rhs : Expr} {st : PEState}
    {h0 h2 : Heap F}
    (ev : EvalLetsN w d loc0 (emitResidual bs rhs st).1.1 h0 loc2 h2) :
    ∃ locM hM rOpt,
      EvalLetsN w d loc0 bs h0 locM hM ∧
      EvalExprN w d [] locM (qualifyExprF F rhs) hM rOpt h2 ∧
      loc2.find? (·.1 == peVarName st.nextId) = some (peVarName st.nextId, rOpt) := by
  simp only [emitResidual, allocFresh] at ev
  obtain ⟨locM, hM, evBs, evLast⟩ := ev.split_append
  cases evLast with
  | cons evRhs hm evNil =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    cases evNil
    exact ⟨locM, hM, _, evBs, evRhs, by simp⟩

/-! ### Core Mutual Backward Simulation (`peExpr_backward`, `peExprList_backward`, `peArms_backward`) -/

set_option maxHeartbeats 2400000 in
mutual

theorem peExpr_backward (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpec fns wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (e : Expr) (st : PEState)
      {locOpt locOpt' locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F},
      isCleanExpr e = true →
      scopedExpr (senv.map Prod.fst) e = true →
      (∀ nm, callsAny [nm] e = true → ∃ f ∈ fns, callsAny [nm] f.body = true) →
      SEnvNotPEGe st.nextId senv →
      EnvDenotes hOpt1 hOrig1 locOpt senv locOrig →
      EvalLetsN wOpt d locOpt
        (peExpr cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv e st).1.1
        hOpt1 locOpt' hOpt2 →
      ∃ vOrig hOrig2,
        EvalExpr wOrig [] locOrig (qualifyExprF F e) hOrig1 vOrig hOrig2 ∧
        SValDenotes hOpt2 hOrig2 locOpt'
          (peExpr cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv e st).1.2 vOrig
  | _, _, _, _, .literal n, st, _, _, _, _, _, _, _, _, _, _, _, ev => by
    rw [peExpr] at ev ⊢
    by_cases hlt : n < natLimit
    · simp only [hlt, ↓reduceIte] at ev ⊢
      cases ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨.field (n : F), _, .literal, ⟨hlt, rfl⟩⟩
    · simp only [hlt, ↓reduceIte] at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      cases evBs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs
      exact ⟨.field (n : F), _, .literal, ⟨.field (n : F), hfind, by rw [ValEq]⟩⟩
  | _, _, _, senv, .var x, st, _, _, _, _, _, _, _, hsc, _, _, henv, ev => by
    rw [peExpr] at ev ⊢
    cases hl : senv.lookup x with
    | none =>
      exact absurd hl (lookup_ne_none_of_mem_map_fst (List.contains_iff_mem.mp hsc))
    | some sv =>
      rw [hl] at ev; dsimp only at ev ⊢
      cases ev
      obtain ⟨vOrig, hfindOrig, hsv⟩ := henv x sv hl
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨vOrig, _, .var hfindOrig, hsv⟩
  | _, _, _, _, .global _ _, _, _, _, _, _, _, _, hc, _, _, _, _, _ => by cases hc
  | _, _, _, _, .control _ _, _, _, _, _, _, _, _, hc, _, _, _, _, _ => by cases hc
  | fuel, cur, dyn, senv, .tuple xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    rw [map_qualifyExpr_map_cast]
    exact ⟨.tuple vsOrig, hOrig2, .tuple evArgs, ⟨vsOrig, rfl, hvs⟩⟩
  | fuel, cur, dyn, senv, .array xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    rw [map_qualifyExpr_map_cast]
    exact ⟨.tuple vsOrig, hOrig2, .array evArgs, ⟨vsOrig, rfl, hvs⟩⟩
  | fuel, cur, dyn, senv, .construct en targs c xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases targs with
    | some ts =>
      cases ts with
      | nil =>
        dsimp only at ev ⊢
        obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
          peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hvs; dsimp only at hvs
        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, Aiur.Generic.Expr.map]
        rw [map_qualifyExpr_map_cast]
        exact ⟨_, hOrig2, .construct evArgs, ⟨vsOrig, by rw [instanceName_nil], hvs⟩⟩
      | cons t ts =>
        dsimp only at ev ⊢
        obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
        obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
          peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
        rw [h1] at hvs; dsimp only at hvs
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
        rw [map_qualifyExpr_map_cast] at evRhs ⊢
        cases evRhs with
        | construct hargs =>
          have hveq := evalArgsN_reifySValList_backward hvs hargs
          exact ⟨_, hOrig2, .construct evArgs, ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, hveq⟩⟩⟩
    | none =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
        peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hvs; dsimp only at hvs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      rw [map_qualifyExpr_map_cast] at evRhs ⊢
      cases evRhs with
      | construct hargs =>
        have hveq := evalArgsN_reifySValList_backward hvs hargs
        exact ⟨_, hOrig2, .construct evArgs, ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, hveq⟩⟩⟩
  | fuel, cur, dyn, senv, .constructAs ps ty c xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    rw [map_qualifyExpr_map_cast] at evRhs ⊢
    cases evRhs with
    | constructAs hargs =>
      have hveq := evalArgsN_reifySValList_backward hvs hargs
      exact ⟨_, hOrig2, .constructAs evArgs, ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, hveq⟩⟩⟩
  | fuel, cur, dyn, senv, .record hd xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    rw [map_qualifyExpr_map_cast] at evRhs ⊢
    cases evRhs with
    | record hargs =>
      have hveq := evalArgsN_reifySValList_backward hvs hargs
      exact ⟨_, hOrig2, .record evArgs,
        ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, recordHead_order_valEq _ hveq (by simp [ValEq, ValEqList])⟩⟩⟩
  | fuel, cur, dyn, senv, .update ps xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    rw [map_qualifyExpr_map_cast] at evRhs ⊢
    cases evRhs with
    | update hargs hu =>
      have hveq := evalArgsN_reifySValList_backward hvs hargs
      obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hveq hu
      exact ⟨rOrig, hOrig2, .update evArgs hu', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .repeat x n, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
      peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | «repeat» evRe =>
      have hveq := evalExprN_reifySVal_backward hsv evRe
      exact ⟨.tuple (List.replicate n vOrig), hOrig2, .repeat evX,
        ⟨_, hfind, by rw [ValEq, valEqList_iff_forall₂]; exact forall₂_replicate hveq n⟩⟩
  | fuel, cur, dyn, senv, .slice x s t, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
      peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | slice evRe hs =>
      have hveq := evalExprN_reifySVal_backward hsv evRe
      obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hveq hs
      exact ⟨rOrig, hOrig2, .slice evX hs', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .member x fld, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
      peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | member evRe hm =>
      have hveq := evalExprN_reifySVal_backward hsv evRe
      obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hveq hm
      exact ⟨rOrig, hOrig2, .member evX hm', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .store x, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases hds : cfg.deferStore with
    | true =>
      rw [hds] at ev
      simp only [↓reduceIte] at ev ⊢
      obtain ⟨vOrig, hOrigM, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine ⟨.ptr vOrig.type hOrigM.length, hOrigM ++ [vOrig], .store evX, ?_⟩
      exact ⟨vOrig.type, hOrigM.length, vOrig, rfl, by simp, rfl,
        hsv.mono_heaps (Heap.Extends.refl _) (Heap.Extends.append_right _ _)⟩
    | false =>
      rw [hds] at ev
      simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrigM, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | store evRe =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        refine ⟨.ptr vOrig.type hOrigM.length, hOrigM ++ [vOrig], .store evX, _, hfind, ?_⟩
        rw [ValEq]
        refine ⟨hveq.type_eq, by simp, _, vOrig, by simp, by simp, rfl, rfl, ?_⟩
        exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hveq
  | fuel, cur, dyn, senv, .load x, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases sv with
    | ptr inner =>
      dsimp only at ev ⊢
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
      rw [h1] at hsv; dsimp only at hsv
      rcases hsv with ⟨t, a, wOrig, rfl, ha, hty, hw⟩
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨wOrig, hOrig2, .load evX (by simp [loadValue, ha, hty]), hw⟩
    | lit _ | subLit _ _ | var _ | tuple _ | array _ | ctor _ _ _ =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | load evRe hl =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨rOrig, hl', hr⟩ := loadValue_valEq hveq hl
        exact ⟨rOrig, hOrig2, .load evX hl', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .project x i, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases sv with
    | tuple svs | array svs =>
      dsimp only at ev ⊢
      cases hi : svs[i]? with
      | some svi =>
        rw [hi] at ev; dsimp only at ev ⊢
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hsv; dsimp only at hsv
        rcases hsv with ⟨vs, rfl, hvs⟩
        obtain ⟨vi, hvi, hviDen⟩ := svalListDenotes_getElem?_some hvs hi
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨vi, hOrig2, .project evX (by simp [projectValue, hvi]), hviDen⟩
      | none =>
        rw [hi] at ev; dsimp only at ev ⊢
        obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
        rw [h1] at hsv; dsimp only at hsv
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
        cases evRhs with
        | project evRe hp =>
          have hveq := evalExprN_reifySVal_backward hsv evRe
          obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hveq hp
          exact ⟨rOrig, hOrig2, .project evX hp', ⟨_, hfind, hr⟩⟩
    | lit _ | subLit _ _ | var _ | ctor _ _ _ | ptr _ =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | project evRe hp =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hveq hp
        exact ⟨rOrig, hOrig2, .project evX hp', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .index x i, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases sv with
    | tuple svs | array svs =>
      dsimp only at ev ⊢
      cases hi : svs[i]? with
      | some svi =>
        rw [hi] at ev; dsimp only at ev ⊢
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hsv; dsimp only at hsv
        rcases hsv with ⟨vs, rfl, hvs⟩
        obtain ⟨vi, hvi, hviDen⟩ := svalListDenotes_getElem?_some hvs hi
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨vi, hOrig2, .index evX (by simp [projectValue, hvi]), hviDen⟩
      | none =>
        rw [hi] at ev; dsimp only at ev ⊢
        obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
        rw [h1] at hsv; dsimp only at hsv
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
        cases evRhs with
        | index evRe hp =>
          have hveq := evalExprN_reifySVal_backward hsv evRe
          obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hveq hp
          exact ⟨rOrig, hOrig2, .index evX hp', ⟨_, hfind, hr⟩⟩
    | lit _ | subLit _ _ | var _ | ctor _ _ _ | ptr _ =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | index evRe hp =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hveq hp
        exact ⟨rOrig, hOrig2, .index evX hp', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .hint ty k ch, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv k st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evK, hsv⟩ :=
      peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv k st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | hint evRe ht =>
      exact ⟨_, hOrig2, .hint evK (by rw [← haux.typed_eq]; exact ht),
        ⟨_, hfind, ValEq.refl_of_pointerFree (Constant.toValue_pointerFree _)⟩⟩
  | fuel, cur, dyn, senv, .neg x, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases sv with
    | lit n =>
      cases n with
      | zero =>
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hsv; dsimp only at hsv
        rcases hsv with ⟨h0, rfl⟩
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨.field ((0 : Nat) : F), hOrig2, .neg evX (by simp [evalNeg]), ⟨h0, rfl⟩⟩
      | succ m =>
        obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
        rw [h1] at hsv; dsimp only at hsv
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
        cases evRhs with
        | neg evRe hop =>
          have hveq := evalExprN_reifySVal_backward hsv evRe
          obtain ⟨hop', hr⟩ := evalNeg_valEq hveq hop
          exact ⟨_, hOrig2, .neg evX hop', ⟨_, hfind, hr⟩⟩
    | subLit _ _ | var _ | tuple _ | array _ | ctor _ _ _ | ptr _ =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | neg evRe hop =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨hop', hr⟩ := evalNeg_valEq hveq hop
        exact ⟨_, hOrig2, .neg evX hop', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .binary op l r, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at hc hsc
    have hcallsL : ∀ nm, callsAny [nm] l = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hcallsR : ∀ nm, callsAny [nm] r = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hfnCleanMap : ∀ p ∈ fns.map fun f => (f.name, f), isCleanExpr p.2.body = true :=
      fun p hp => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hp; hfnClean p.2 hmem
    have hfnScopedMap : ∀ p ∈ fns.map fun f => (f.name, f), scopedExpr (p.2.params.map Prod.fst) p.2.body = true :=
      fun p hp => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hp; hfnScoped p.2 hmem
    rw [peExpr] at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv l st hc.1 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv l st with ⟨⟨b1, sv1⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    have hsyn2 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv r st1 hc.2 hsc.2 (hsenv.mono hsyn1.1)
    rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv r st1 with ⟨⟨b2, sv2⟩, st2⟩
    rw [h2] at hsyn2 ev ⊢; dsimp only at hsyn2 ev ⊢
    have hboth : ∀ {locM2 : Environment F Nat} {hOptM2 : Heap F},
        EvalLetsN wOpt d locOpt (b1 ++ b2) hOpt1 locM2 hOptM2 →
        ∃ vL hOrigM vR hOrig2,
          EvalExpr wOrig [] locOrig (qualifyExprF F l) hOrig1 vL hOrigM ∧
          EvalExpr wOrig [] locOrig (qualifyExprF F r) hOrigM vR hOrig2 ∧
          SValDenotes hOptM2 hOrig2 locM2 sv1 vL ∧
          SValDenotes hOptM2 hOrig2 locM2 sv2 vR := by
      intro locM2 hOptM2 evBoth
      obtain ⟨locM1, hOptM1, evB1, evB2⟩ := evBoth.split_append
      obtain ⟨vL, hOrigM, evL, hsv1⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv l st hc.1 hsc.1 hcallsL hsenv henv (by rw [h1]; exact evB1)
      rw [h1] at hsv1; dsimp only at hsv1
      have henvM := EnvDenotes.lift evB1.heap_extends evL.heap_extends
        (evB1.preserves_notPEGe hsyn1.2.1) hsenv henv
      obtain ⟨vR, hOrig2, evR, hsv2⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv r st1 hc.2 hsc.2 hcallsR (hsenv.mono hsyn1.1) henvM (by rw [h2]; exact evB2)
      rw [h2] at hsv2; dsimp only at hsv2
      have hsv1' := SValDenotes.lift evB2.heap_extends evR.heap_extends
        (evB2.preserves_notPEGe hsyn2.2.1) hsyn1.2.2 hsv1
      exact ⟨vL, hOrigM, vR, hOrig2, evL, evR, hsv1', hsv2⟩
    have hfallback :
        EvalLetsN wOpt d locOpt (emitResidual (b1 ++ b2) (.binary op (reifySVal sv1) (reifySVal sv2)) st2).1.1
          hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExpr wOrig [] locOrig (qualifyExprF F (.binary op l r)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt'
            (emitResidual (b1 ++ b2) (.binary op (reifySVal sv1) (reifySVal sv2)) st2).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, hsv1, hsv2⟩ := hboth evBs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | binary evRe1 evRe2 hop =>
        have hveq1 := evalExprN_reifySVal_backward hsv1 evRe1
        have hsv2' := hsv2.mono_heaps evRe1.heap_extends (Heap.Extends.refl _)
        have hveq2 := evalExprN_reifySVal_backward hsv2' evRe2
        have hveq1' := hveq1.mono_heaps evRe2.heap_extends (Heap.Extends.refl _)
        obtain ⟨hop', hr⟩ := evalBinOp_valEq hveq1' hveq2 hop
        exact ⟨_, hOrig2, .binary evL evR hop', ⟨_, hfind, hr⟩⟩
    cases op with
    | add =>
      cases sv1 with
      | lit a =>
        cases sv2 with
        | lit b =>
          dsimp only at ev ⊢
          by_cases hcond : (a < natLimit && b < natLimit && a + b < natLimit) = true
          · simp only [hcond, ↓reduceIte] at ev ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            exact ⟨.field ((a + b : Nat) : F), hOrig2,
              .binary evL evR (by simp [evalBinOp, Nat.cast_add]), ⟨hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢
            exact hfallback ev
        | _ => exact hfallback ev
      | _ => exact hfallback ev
    | sub =>
      cases sv1 with
      | lit a =>
        cases sv2 with
        | lit b =>
          dsimp only at ev ⊢
          by_cases hcond : (a < natLimit && b < natLimit) = true
          · simp only [hcond, ↓reduceIte] at ev ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            by_cases hle : b ≤ a
            · simp only [hle, ↓reduceIte] at ev ⊢
              obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              exact ⟨.field ((a - b : Nat) : F), hOrig2,
                .binary evL evR (by simp [evalBinOp, Nat.cast_sub hle]), ⟨by omega, rfl⟩⟩
            · simp only [hle, ↓reduceIte] at ev ⊢
              obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              exact ⟨.field ((a : F) - (b : F)), hOrig2,
                .binary evL evR (by simp [evalBinOp]), ⟨by omega, hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢
            exact hfallback ev
        | _ => exact hfallback ev
      | _ => exact hfallback ev
    | mul =>
      cases sv1 with
      | lit a =>
        cases sv2 with
        | lit b =>
          dsimp only at ev ⊢
          by_cases hcond : (a < natLimit && b < natLimit && a * b < natLimit) = true
          · simp only [hcond, ↓reduceIte] at ev ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            exact ⟨.field ((a * b : Nat) : F), hOrig2,
              .binary evL evR (by simp [evalBinOp, Nat.cast_mul]), ⟨hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢
            exact hfallback ev
        | _ => exact hfallback ev
      | _ => exact hfallback ev
    | div => exact hfallback ev
  | fuel, cur, dyn, senv, .builtin op xs, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hfallback :
        EvalLetsN wOpt d locOpt (emitResidual bs (.builtin op (reifySValList svs)) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExpr wOrig [] locOrig (qualifyExprF F (.builtin op xs)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bs (.builtin op (reifySValList svs)) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
        peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hvs; dsimp only at hvs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      rw [map_qualifyExpr_map_cast] at evRhs ⊢
      cases evRhs with
      | builtin hargs ha =>
        have hveq := evalArgsN_reifySValList_backward hvs hargs
        obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hveq ha
        exact ⟨rOrig, hOrig2, .builtin evArgs ha', ⟨_, hfind, hr⟩⟩
    cases op with
    | assertEq msg =>
      cases svs with
      | cons sv1 rest1 =>
        cases sv1 with
        | lit a =>
          cases rest1 with
          | cons sv2 rest2 =>
            cases sv2 with
            | lit b =>
              cases rest2 with
              | nil =>
                dsimp only at ev ⊢
                by_cases hcond : (a == b && a < natLimit) = true
                · simp only [hcond, ↓reduceIte] at ev ⊢
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                  obtain ⟨rfl, _⟩ := hcond
                  obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
                    peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
                      fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
                  rw [h1] at hvs; dsimp only at hvs
                  cases vsOrig with
                  | nil => exact False.elim hvs
                  | cons v1 vs1 =>
                    cases vs1 with
                    | nil => exact False.elim hvs.2
                    | cons v2 vs2 =>
                      cases vs2 with
                      | cons _ _ => exact False.elim hvs.2.2
                      | nil =>
                        rcases hvs.1 with ⟨_, rfl⟩
                        rcases hvs.2.1 with ⟨_, rfl⟩
                        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        rw [map_qualifyExpr_map_cast]
                        exact ⟨.tuple [], hOrig2,
                          .builtin evArgs (by simp [Builtin.apply, evalAssertEq, Value.pointerFree]),
                          ⟨[], rfl, trivial⟩⟩
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢
                  exact hfallback ev
              | cons _ _ => exact hfallback ev
            | _ => exact hfallback ev
          | nil => exact hfallback ev
        | _ => exact hfallback ev
      | nil => exact hfallback ev
    | _ => exact hfallback ev
  | fuel, cur, dyn, senv, .letValue p rhs body, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at hc hsc
    have hcallsRhs : ∀ nm, callsAny [nm] rhs = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hcallsBody : ∀ nm, callsAny [nm] body = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peExpr] at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv rhs st hc.1.2 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv rhs st with ⟨⟨bRhs, svRhs⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    cases hm : matchPatSVal p svRhs with
    | matched sbinds =>
      rw [hm] at ev; dsimp only at ev ⊢
      rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (sbinds ++ senv) body st1 with ⟨⟨bBody, svBody⟩, st2⟩
      dsimp only at ev ⊢
      obtain ⟨locM, hOptM, evRhs, evBody⟩ := ev.split_append
      obtain ⟨vRhs, hOrigM, evOrigRhs, hsvRhs⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv rhs st hc.1.2 hsc.1 hcallsRhs hsenv henv (by rw [h1]; exact evRhs)
      rw [h1] at hsvRhs; dsimp only at hsvRhs
      have hms := matchPatSVal_sound fc wOrig p svRhs vRhs hsvRhs
      rw [hm] at hms; dsimp only at hms
      obtain ⟨origBinds, hmOrig, hbd⟩ := hms
      have henvM := EnvDenotes.lift evRhs.heap_extends evOrigRhs.heap_extends
        (evRhs.preserves_notPEGe hsyn1.2.1) hsenv henv
      have ⟨hnb, hnames⟩ := matchPatSVal_notPEGe_aux p svRhs sbinds hsyn1.2.2 hm
      have hscB : scopedExpr ((sbinds ++ senv).map Prod.fst) body = true := by
        rw [List.map_append, hnames]; exact hsc.2
      obtain ⟨vBody, hOrig2, evOrigBody, hsvBody⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn (sbinds ++ senv) body st1 hc.2 hscB hcallsBody
          (hnb.append (hsenv.mono hsyn1.1)) (hbd.extend_env henvM) evBody
      rw [h2] at hsvBody; dsimp only at hsvBody
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨vBody, hOrig2, .letValue evOrigRhs hmOrig evOrigBody, hsvBody⟩
    | noMatch | unknown =>
      rw [hm] at ev; dsimp only at ev ⊢
      have hfp := freshPat_props p st1 hc.1.1
      rcases hf : freshPat p st1 with ⟨⟨p', pBinds⟩, st2⟩
      rw [hf] at hfp; dsimp only at hfp ev ⊢
      rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (pBinds ++ senv) body st2 with ⟨⟨bBody, svBody⟩, st3⟩
      dsimp only at ev ⊢
      obtain ⟨locM1, hOptM1, evPre, evBody⟩ := ev.split_append
      obtain ⟨locM, hOptM, evRhs, evPat⟩ := evPre.split_append
      cases evPat with
      | cons evReify hmOpt evNil =>
        rename_i _ vOpt optBinds
        cases evNil
        obtain ⟨vRhs, hOrigM, evOrigRhs, hsvRhs⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv rhs st hc.1.2 hsc.1 hcallsRhs hsenv henv (by rw [h1]; exact evRhs)
        rw [h1] at hsvRhs; dsimp only at hsvRhs
        have hveq := evalExprN_reifySVal_backward hsvRhs evReify
        have hfm := freshPat_matchPattern_sound haux p st1 vOpt vRhs (some optBinds) hc.1.1 hveq hmOpt
        rw [hf] at hfm; dsimp only at hfm
        obtain ⟨origBinds, hmOrig, hrange, hbd_fn⟩ := hfm
        have hbd := hbd_fn (optBinds ++ locM) (fun _ _ _ _ hf' => find?_append_of_some hf')
        have hpres : ∀ y, NotPEGe st.nextId y →
            (optBinds ++ locM).find? (·.1 == y) = locOpt.find? (·.1 == y) := fun y hy => by
          rw [find?_append_skip_of_binds_inRange hrange (hy.mono hsyn1.1)]
          exact evRhs.preserves_notPEGe hsyn1.2.1 y hy
        have henvM := EnvDenotes.lift (evRhs.heap_extends.trans evReify.heap_extends)
          evOrigRhs.heap_extends hpres hsenv henv
        have hscB : scopedExpr ((pBinds ++ senv).map Prod.fst) body = true := by
          rw [List.map_append, hfp.2.2.2]; exact hsc.2
        rw [hf] at evBody; dsimp only at evBody
        obtain ⟨vBody, hOrig2, evOrigBody, hsvBody⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn (pBinds ++ senv) body st2 hc.2 hscB hcallsBody
            (hfp.2.2.1.append (hsenv.mono (Nat.le_trans hsyn1.1 hfp.1)))
            (hbd.extend_env henvM) evBody
        rw [h2] at hsvBody; dsimp only at hsvBody
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨vBody, hOrig2, .letValue evOrigRhs hmOrig evOrigBody, hsvBody⟩
  | fuel, cur, dyn, senv, .matchValue scrut arms, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at hc hsc
    have hcallsS : ∀ nm, callsAny [nm] scrut = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hcallsA : ∀ nm, callsAnyArms [nm] arms = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peExpr.eq_def] at ev ⊢; dsimp only at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv scrut st hc.1 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv scrut st with ⟨⟨bScrut, svScrut⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    cases hsel : selectArmSVal svScrut arms with
    | some pair =>
      rcases pair with ⟨sbinds, armBody⟩
      rw [hsel] at ev; dsimp only at ev ⊢
      have _ : sizeOf armBody < sizeOf arms := PartialEval.selectArmSVal_sizeOf hsel
      rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (sbinds ++ senv) armBody st1 with ⟨⟨bArm, svArm⟩, st2⟩
      dsimp only at ev ⊢
      obtain ⟨locM, hOptM, evScrut, evArm⟩ := ev.split_append
      obtain ⟨vScrut, hOrigM, evOrigScrut, hsvScrut⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv scrut st hc.1 hsc.1 hcallsS hsenv henv (by rw [h1]; exact evScrut)
      rw [h1] at hsvScrut; dsimp only at hsvScrut
      obtain ⟨origBinds, hselOrig, hbd⟩ := selectArmSVal_sound fc wOrig hsvScrut hsel
      have ⟨hcArm, hnb, hscArm⟩ := selectArmSVal_clean_and_scoped hsyn1.2.2 hc.2 hsc.2 hsel
      have hscArm' : scopedExpr ((sbinds ++ senv).map Prod.fst) armBody = true := by
        rw [List.map_append]; exact hscArm
      obtain ⟨pArm, hmemArm⟩ := PartialEval.selectArmSVal_mem hsel
      have hcallsArm : ∀ nm, callsAny [nm] armBody = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
        fun nm h => hcallsA nm (callsAnyArms_of_mem hmemArm h)
      have henvM := EnvDenotes.lift evScrut.heap_extends evOrigScrut.heap_extends
        (evScrut.preserves_notPEGe hsyn1.2.1) hsenv henv
      obtain ⟨vArm, hOrig2, evOrigArm, hsvArm⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn (sbinds ++ senv) armBody st1 hcArm hscArm' hcallsArm
          (hnb.append (hsenv.mono hsyn1.1)) (hbd.extend_env henvM) evArm
      rw [h2] at hsvArm; dsimp only at hsvArm
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      rw [map_qualifyArms]
      exact ⟨vArm, hOrig2, .matchValue evOrigScrut hselOrig evOrigArm, hsvArm⟩
    | none =>
      rw [hsel] at ev; dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evScrut, evMatch, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vScrut, hOrigM, evOrigScrut, hsvScrut⟩ :=
        peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv scrut st hc.1 hsc.1 hcallsS hsenv henv (by rw [h1]; exact evScrut)
      rw [h1] at hsvScrut; dsimp only at hsvScrut
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evMatch ⊢
      rw [map_qualifyArms] at evMatch ⊢
      cases evMatch with
      | matchValue evReify hselOpt evArmOpt =>
        have hveqScrut := evalExprN_reifySVal_backward hsvScrut evReify
        have henvM := EnvDenotes.lift (evScrut.heap_extends.trans evReify.heap_extends)
          evOrigScrut.heap_extends (evScrut.preserves_notPEGe hsyn1.2.1) hsenv henv
        obtain ⟨origBinds, armBodyOrig, rOrig, hOrig2, hselOrig, evOrigArm, hrEq⟩ :=
          peArms_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur _ senv arms st1 hc.2 hsc.2 hcallsA (hsenv.mono hsyn1.1) henvM
            hveqScrut hselOpt evArmOpt
        exact ⟨rOrig, hOrig2, .matchValue evOrigScrut hselOrig evOrigArm, ⟨_, hfind, hrEq⟩⟩
  | fuel, cur, dyn, senv, .call nm targs xs, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    have hcallsXs : ∀ m, callsAnyList [m] xs = true → ∃ f ∈ fns, callsAny [m] f.body = true :=
      fun m h => hcalls m (by simp [callsAny, h])
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bArgs, svArgs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hargs : ∀ {locM hOptM},
        EvalLetsN wOpt d locOpt bArgs hOpt1 locM hOptM →
        ∃ vsOrig hOrigM,
          EvalArgs wOrig [] locOrig (xs.map (qualifyExprF F)) hOrig1 vsOrig hOrigM ∧
          SValListDenotes hOptM hOrigM locM svArgs vsOrig := by
      intro locM hOptM evBs
      obtain ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩ :=
        peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv xs st hc hsc hcallsXs hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hvs; dsimp only at hvs
      exact ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩
    have hfallback :
        EvalLetsN wOpt d locOpt (emitResidual bArgs (.call nm targs (reifySValList svArgs)) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExpr wOrig [] locOrig (qualifyExprF F (.call nm targs xs)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bArgs (.call nm targs (reifySValList svArgs)) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩ := hargs evBs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      rw [map_qualifyExpr_map_cast] at evRhs ⊢
      cases evRhs with
      | call hlt hargsOpt hfnOpt =>
        have hveqArgs := evalArgsN_reifySValList_backward hvs hargsOpt
        obtain ⟨rOrig, hOrig2, evFnOrig, hrEq⟩ := hcall hlt hveqArgs hfnOpt
        exact ⟨rOrig, hOrig2, .call evOrigArgs evFnOrig, ⟨_, hfind, hrEq⟩⟩
    cases targs with
    | none => exact hfallback ev
    | some ts =>
      cases ts with
      | cons t ts => exact hfallback ev
      | nil =>
        dsimp only at ev ⊢
        cases hfold : tryFoldHelperCall nm svArgs with
        | some svRes =>
          rw [hfold] at ev; dsimp only at ev ⊢
          obtain ⟨vsOrig, hOrig2, evOrigArgs, hvs⟩ := hargs ev
          have hcalled : ∃ f ∈ fns, callsAny [nm] f.body = true :=
            hcalls nm (by simp [callsAny])
          obtain ⟨vRes, evFnOrig, hsvRes⟩ := tryFoldHelperCall_sound harith hcalled hvs hfold
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, Aiur.Generic.Expr.map]
          rw [map_qualifyExpr_map_cast]
          exact ⟨vRes, hOrig2, .call evOrigArgs (by simpa [instanceName_nil] using evFnOrig), hsvRes⟩
        | none =>
          rw [hfold] at ev; dsimp only at ev ⊢
          cases fuel with
          | zero => exact hfallback ev
          | succ fuel' =>
            dsimp only at ev ⊢
            cases hcal : lookupEligibleCallee cfg (fns.map fun f => (f.name, f)) dyn nm svArgs st1.specSteps with
            | none =>
              rw [hcal] at ev; dsimp only at ev ⊢
              exact hfallback ev
            | some callee =>
              rw [hcal] at ev; dsimp only at ev ⊢
              have hspec := PartialEval.lookupEligibleCallee_spec hcal
              have hcalleeMem : callee ∈ fns := (mem_fns_of_mem_fnMap hspec.1).1
              have hcalleeArity : callee.params.length = svArgs.length := hspec.2.2
              have hcalleeNm : callee.name = nm := (mem_fns_of_mem_fnMap hspec.1).2
              have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
                fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
              have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
                fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
              have hsyn1 := peExprList_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
                (fuel' + 1) cur dyn senv xs st hc hsc hsenv
              rw [h1] at hsyn1; dsimp only at hsyn1
              let st2 : PEState := { st1 with specSteps := st1.specSteps - 1 }
              let calleeSEnv : SEnv := (callee.params.map Prod.fst).zip svArgs
              rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel' (some nm) dyn calleeSEnv callee.body st2 with
                ⟨⟨bCal, svRes⟩, st3⟩
              dsimp only [st2, calleeSEnv] at h2
              rw [h2] at ev ⊢; dsimp only at ev ⊢
              obtain ⟨locM, hOptM, evArgs, evCal⟩ := ev.split_append
              obtain ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩ := hargs evArgs
              have hscCal : scopedExpr (calleeSEnv.map Prod.fst) callee.body = true := by
                dsimp only [calleeSEnv]
                rw [map_fst_zip_eq (by simp [hcalleeArity])]
                exact hfnScoped callee hcalleeMem
              have hcalSEnv : SEnvNotPEGe st2.nextId calleeSEnv := by
                intro q hq
                exact svalListNotPEGe_iff_forall.mp hsyn1.2.2 q.2 (List.of_mem_zip hq).2
              have hcallsCal : ∀ m, callsAny [m] callee.body = true → ∃ f ∈ fns, callsAny [m] f.body = true :=
                fun m h => ⟨callee, hcalleeMem, h⟩
              obtain ⟨vRes, hOrig2, evCalBody, hsvRes⟩ :=
                peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
                  fuel' (some nm) dyn calleeSEnv callee.body st2
                  (hfnClean callee hcalleeMem) hscCal hcallsCal hcalSEnv
                  (envDenotes_zip hvs) (by dsimp only [st2, calleeSEnv]; rw [h2]; exact evCal)
              dsimp only [st2, calleeSEnv] at hsvRes; rw [h2] at hsvRes; dsimp only at hsvRes
              have hlenOrig : vsOrig.length = (callee.params.map Prod.fst).length := by
                rw [List.length_map, ← svalListDenotes_length_eq hvs, hcalleeArity]
              have hprep := hOrigProv callee hcalleeMem vsOrig hlenOrig
              have hqnm : qualifyName nm = qualified callee.name := by
                rw [← hcalleeNm]
                exact qualifyName_of_noDoubleColon (hNoColon callee hcalleeMem)
              have evFnOrig : EvalFn wOrig (qualifyName nm) vsOrig hOrigM vRes hOrig2 := by
                rw [hqnm]
                exact EvalFn.intro hprep evCalBody
              simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, Aiur.Generic.Expr.map]
              rw [map_qualifyExpr_map_cast]
              exact ⟨vRes, hOrig2, .call evOrigArgs (by simpa [instanceName_nil] using evFnOrig), hsvRes⟩
termination_by fuel _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf e)

theorem peExprList_backward (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpec fns wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (xs : List Expr) (st : PEState)
      {locOpt locOpt' locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F},
      isCleanList xs = true →
      scopedList (senv.map Prod.fst) xs = true →
      (∀ nm, callsAnyList [nm] xs = true → ∃ f ∈ fns, callsAny [nm] f.body = true) →
      SEnvNotPEGe st.nextId senv →
      EnvDenotes hOpt1 hOrig1 locOpt senv locOrig →
      EvalLetsN wOpt d locOpt
        (peExprList cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv xs st).1.1
        hOpt1 locOpt' hOpt2 →
      ∃ vsOrig hOrig2,
        EvalArgs wOrig [] locOrig (xs.map (qualifyExprF F)) hOrig1 vsOrig hOrig2 ∧
        SValListDenotes hOpt2 hOrig2 locOpt'
          (peExprList cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv xs st).1.2 vsOrig
  | _, _, _, _, [], st, _, _, _, _, _, _, _, _, _, _, _, ev => by
    rw [peExprList] at ev ⊢
    cases ev
    exact ⟨[], _, .nil, trivial⟩
  | fuel, cur, dyn, senv, x :: xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanList, scopedList, Bool.and_eq_true] at hc hsc
    have hcallsX : ∀ nm, callsAny [nm] x = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyList, h])
    have hcallsXs : ∀ nm, callsAnyList [nm] xs = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyList, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peExprList] at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv x st hc.1 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨b1, sv1⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    have hsyn2 := peExprList_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv xs st1 hc.2 hsc.2 (hsenv.mono hsyn1.1)
    rcases h2 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st1 with ⟨⟨b2, svs⟩, st2⟩
    rw [h2] at hsyn2 ev ⊢; dsimp only at hsyn2 ev ⊢
    obtain ⟨locM, hOptM, evB1, evB2⟩ := ev.split_append
    obtain ⟨vOrig, hOrigM, evX, hsv1⟩ :=
      peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc.1 hsc.1 hcallsX hsenv henv (by rw [h1]; exact evB1)
    rw [h1] at hsv1; dsimp only at hsv1
    have henvM := EnvDenotes.lift evB1.heap_extends evX.heap_extends
      (evB1.preserves_notPEGe hsyn1.2.1) hsenv henv
    obtain ⟨vsOrig, hOrig2, evXs, hvs⟩ :=
      peExprList_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st1 hc.2 hsc.2 hcallsXs (hsenv.mono hsyn1.1) henvM (by rw [h2]; exact evB2)
    rw [h2] at hvs; dsimp only at hvs
    have hsv1' := SValDenotes.lift evB2.heap_extends evXs.heap_extends
      (evB2.preserves_notPEGe hsyn2.2.1) hsyn1.2.2 hsv1
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evX evXs, ⟨hsv1', hvs⟩⟩
termination_by fuel _ _ _ xs _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf xs)

theorem peArms_backward (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpec fns wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (arms : List (Pat × Expr)) (st : PEState)
      {locOpt locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F}
      {vOpt vOrig rOpt : SourceValue F} {optBinds : Environment F Nat}
      {armBodyOpt : Aiur.Generic.Expr F},
      isCleanArms arms = true →
      scopedArms (senv.map Prod.fst) arms = true →
      (∀ nm, callsAnyArms [nm] arms = true → ∃ f ∈ fns, callsAny [nm] f.body = true) →
      SEnvNotPEGe st.nextId senv →
      EnvDenotes hOpt1 hOrig1 locOpt senv locOrig →
      ValEq hOpt1 hOrig1 hOpt1.length vOpt vOrig →
      SourceSemantics.selectArm wOpt [] hOpt1 vOpt
        ((peArms cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv arms st).1.map
          fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) = .ok (some (optBinds, armBodyOpt)) →
      EvalExprN wOpt d [] (optBinds ++ locOpt) armBodyOpt hOpt1 rOpt hOpt2 →
      ∃ origBinds armBodyOrig rOrig hOrig2,
        SourceSemantics.selectArm wOrig [] hOrig1 vOrig
          (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
          .ok (some (origBinds, armBodyOrig)) ∧
        EvalExpr wOrig [] (origBinds ++ locOrig) armBodyOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, [], st, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsel, _ => by
    rw [peArms] at hsel; simp [SourceSemantics.selectArm] at hsel
  | fuel, cur, dyn, senv, (p, b) :: rest, st, locOpt, locOrig, hOpt1, hOpt2, hOrig1, vOpt, vOrig, rOpt, optBinds, armBodyOpt,
      hc, hsc, hcalls, hsenv, henv, hv, hsel, evArm => by
    simp only [isCleanArms, scopedArms, Bool.and_eq_true] at hc hsc
    have hcallsB : ∀ nm, callsAny [nm] b = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyArms, h])
    have hcallsRest : ∀ nm, callsAnyArms [nm] rest = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyArms, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peArms] at hsel
    have hfp := freshPat_props p st hc.1.1
    rcases hf : freshPat p st with ⟨⟨p', pBinds⟩, st1⟩
    rw [hf] at hfp hsel; dsimp only at hfp hsel
    have hscB : scopedExpr ((pBinds ++ senv).map Prod.fst) b = true := by
      rw [List.map_append, hfp.2.2.2]; exact hsc.1
    have hsynB := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn (pBinds ++ senv) b st1 hc.1.2 hscB (hfp.2.2.1.append (hsenv.mono hfp.1))
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (pBinds ++ senv) b st1 with ⟨⟨bArm, svArm⟩, st2⟩
    rw [h1] at hsynB hsel; dsimp only at hsynB hsel
    rcases h2 : peArms cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv rest st2 with ⟨rest', st3⟩
    rw [h2] at hsel; dsimp only at hsel
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : wOpt.matchPattern [] hOpt1 (qualifyPatF F p') vOpt with
    | error e => simp [hm, bind, Except.bind] at hsel
    | ok optM =>
      simp only [hm, bind, Except.bind] at hsel
      cases optM with
      | some ob1 =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        have hfm := freshPat_matchPattern_sound haux p st vOpt vOrig (some ob1) hc.1.1 hv (by rw [hf]; exact hm)
        rw [hf] at hfm; dsimp only at hfm
        obtain ⟨origBinds, hmOrig, hrange, hbd_fn⟩ := hfm
        have hbd := hbd_fn (ob1 ++ locOpt) (fun _ _ _ _ hf' => find?_append_of_some hf')
        have henvExt := EnvDenotes.lift (Heap.Extends.refl _) (Heap.Extends.refl _)
          (fun y hy => find?_append_skip_of_binds_inRange hrange hy) hsenv henv
        obtain ⟨loc2, hOptM, evLets, evReify⟩ := evalExprN_wrapLetsTail_inv evArm
        obtain ⟨rOrig, hOrig2, evOrigB, hsvArm⟩ :=
          peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn (pBinds ++ senv) b st1 hc.1.2 hscB hcallsB
            (hfp.2.2.1.append (hsenv.mono hfp.1)) (hbd.extend_env henvExt) (by rw [h1]; exact evLets)
        rw [h1] at hsvArm; dsimp only at hsvArm
        have hrEq := evalExprN_reifySVal_backward hsvArm evReify
        exact ⟨origBinds, qualifyExprF F b, rOrig, hOrig2,
          by simp [hmOrig, bind, Except.bind], evOrigB, hrEq⟩
      | none =>
        have hmOrig := freshPat_matchPattern_sound haux p st vOpt vOrig none hc.1.1 hv (by rw [hf]; exact hm)
        obtain ⟨origBinds, armBodyOrig, rOrig, hOrig2, hselRest, evOrigArm, hrEq⟩ :=
          peArms_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv rest st2 hc.2 hsc.2 hcallsRest
            (hsenv.mono (Nat.le_trans hfp.1 hsynB.1)) henv hv (by rw [h2]; exact hsel) evArm
        exact ⟨origBinds, armBodyOrig, rOrig, hOrig2,
          by simp [hmOrig, hselRest, bind, Except.bind], evOrigArm, hrEq⟩
termination_by fuel _ _ _ arms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf arms)

end

/-! ### Function-Level & Program-Level Backward Simulation -/

theorem peFn_backward (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOptHas : WorldHasFns wOpt (partialEvalFns cfg fns))
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpec fns wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig)
    {f : Fn} (hf : f ∈ fns)
    {argsOpt argsOrig : List (SourceValue F)} {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (ev : EvalFnN wOpt d (qualified f.name) argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFn wOrig (qualified f.name) argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  let fnMap := fns.map fun g => (g.name, g)
  have hfOptMem : peFn cfg fnMap f ∈ partialEvalFns cfg fns :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  have hfnHas : WorldHasFn wOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (peFn cfg fnMap f).body) := by
    have := hOptHas (peFn cfg fnMap f) hfOptMem
    rwa [peFn_name, peFn_params] at this
  have hplainFns : ∀ g ∈ fns, isPlainExpr g.body = true :=
    fun g hg => isCleanExpr_imp_isPlainExpr g.body (hfnClean g hg)
  have hplainOpt : isPlainExpr (qualifyExprF F (peFn cfg fnMap f).body) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact PartialEval.isPlainExpr_partialEvalFns cfg hplainFns (peFn cfg fnMap f) hfOptMem
  obtain ⟨hlenOpt, evBody⟩ := Backward.evalFnN_plain_inv hfnHas hplainOpt ev
  have hlenOrig : argsOrig.length = (f.params.map Prod.fst).length := by
    rw [← hargs.length_eq, hlenOpt]
  have hprepOrig := hOrigProv f hf argsOrig hlenOrig
  unfold peFn at evBody
  by_cases hskip : (!f.typeParams.isEmpty || cfg.noSpecFns.contains f.name ||
      (f.params.map Prod.fst).any hasPEPrefix) = true
  · simp only [hskip, ↓reduceIte] at evBody
    have henvEq := EnvValEq.zip (ks := f.params.map Prod.fst) hargs
    obtain ⟨rOrig, hOrig2, evOrigBody, hrEq⟩ :=
      evalExprN_valEq_transfer haux hcall henvEq evBody
    exact ⟨rOrig, hOrig2, EvalFn.intro hprepOrig evOrigBody, hrEq⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at evBody
    have hnoPref : ∀ p ∈ f.params.map Prod.fst, hasPEPrefix p = false := by
      intro p hp
      cases hpf : hasPEPrefix p with
      | false => rfl
      | true =>
        have hany : (f.params.map Prod.fst).any hasPEPrefix = true :=
          List.any_eq_true.mpr ⟨p, hp, hpf⟩
        simp [hany] at hskip
    let initSEnv : SEnv := f.params.map fun (p, _) => (p, SVal.var p)
    have hinitSEnv_eq : initSEnv = (f.params.map Prod.fst).map fun p => (p, SVal.var p) := by
      simp [initSEnv, List.map_map, Function.comp_def]
    have hinitMapFst : initSEnv.map Prod.fst = f.params.map Prod.fst := by
      rw [hinitSEnv_eq, List.map_map]; simp [Function.comp_def]
    have hinitNotPE : SEnvNotPEGe 0 initSEnv := by
      intro q hq
      rw [hinitSEnv_eq] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact notPEGe_of_not_hasPEPrefix (hnoPref p hp)
    have hinitDen : EnvDenotes hOpt1 hOrig1 ((f.params.map Prod.fst).zip argsOpt)
        initSEnv ((f.params.map Prod.fst).zip argsOrig) := by
      rw [hinitSEnv_eq]
      exact envDenotes_init hargs hlenOpt.symm
    have hscF : scopedExpr (initSEnv.map Prod.fst) f.body = true := by
      rw [hinitMapFst]; exact hfnScoped f hf
    have hcallsF : ∀ nm, callsAny [nm] f.body = true → ∃ g ∈ fns, callsAny [nm] g.body = true :=
      fun nm h => ⟨f, hf, h⟩
    rcases hpe : peExpr cfg fnMap cfg.maxSpecDepth (some f.name) [] initSEnv f.body
        { nextId := 0, specSteps := cfg.maxSpecSteps } with ⟨⟨binds, sv⟩, stEnd⟩
    rw [hpe] at evBody; dsimp only at evBody
    obtain ⟨loc1, hOptM, evLets, evReify⟩ := evalExprN_wrapLetsTail_inv evBody
    obtain ⟨rOrig, hOrig2, evOrigBody, hsv⟩ :=
      peExpr_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        cfg.maxSpecDepth (some f.name) [] initSEnv f.body
        { nextId := 0, specSteps := cfg.maxSpecSteps }
        (hfnClean f hf) hscF hcallsF hinitNotPE hinitDen (by rw [hpe]; exact evLets)
    rw [hpe] at hsv; dsimp only at hsv
    have hrEq := evalExprN_reifySVal_backward hsv evReify
    exact ⟨rOrig, hOrig2, EvalFn.intro hprepOrig evOrigBody, hrEq⟩

/-- Depth-indexed backward simulation for `partialEvalFns` by strong induction on call depth `d`. -/
theorem partialEvalFns_evalFnN_backward (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F}
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOptHas : WorldHasFns wOpt (partialEvalFns cfg fns))
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : PrepareSameOnNonProg wOpt wOrig)
    (hClosed : PrepareClosedOnProg wOpt wOrig (partialEvalFns cfg fns))
    (harith : Arith56WorldSpec fns wOrig) :
    ∀ (d : Nat) {nm : String} {argsOpt argsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig →
      EvalFnN wOpt d nm argsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm argsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro nm argsOpt argsOrig hOpt1 hOpt2 hOrig1 rOpt hargs ev
    have hcall : ∀ {d' : Nat} {m : String} {vsOpt vsOrig : List (SourceValue F)}
        {ha1 ha2 hb1 : Heap F} {ro : SourceValue F},
        d' < d →
        ValEqList ha1 hb1 ha1.length vsOpt vsOrig →
        EvalFnN wOpt d' m vsOpt ha1 ro ha2 →
        ∃ rOrig hb2,
          EvalFn wOrig m vsOrig hb1 rOrig hb2 ∧
          ValEq ha2 hb2 ha2.length ro rOrig :=
      fun hlt hvs hev => ih _ hlt hvs hev
    by_cases hmem : ∃ f ∈ fns, qualified f.name = nm
    · obtain ⟨f, hf, rfl⟩ := hmem
      exact peFn_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOptHas hOrigProv harith
        hcall hf hargs ev
    · have hnotOpt : ∀ g ∈ partialEvalFns cfg fns, qualified g.name ≠ nm := by
        intro g hg heq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        rw [peFn_name] at heq
        exact hmem ⟨f, hf, heq⟩
      have hprepSame : ∀ types loc1 body,
          wOpt.prepare nm argsOpt = .ok (types, loc1, body) →
          ∃ pnames : List String, loc1 = pnames.zip argsOpt ∧
            wOrig.prepare nm argsOrig = .ok (types, pnames.zip argsOrig, body) := by
        intro types loc1 body hp
        cases hnp : isProgQName nm with
        | false => exact hNonProg nm argsOpt argsOrig types loc1 body hnp hargs.length_eq hp
        | true => exact hClosed nm argsOpt argsOrig types loc1 body hnp hnotOpt hargs.length_eq hp
      cases ev with
      | intro prep bodyEv =>
        obtain ⟨pnames, rfl, prepOrig⟩ := hprepSame _ _ _ prep
        obtain ⟨rOrig, hOrig2, evOrig, hrEq⟩ :=
          evalExprN_valEq_transfer haux hcall (EnvValEq.zip hargs) bodyEv
        exact ⟨rOrig, hOrig2, EvalFn.intro prepOrig evOrig, hrEq⟩
      | returned prep exitEv =>
        obtain ⟨pnames, rfl, prepOrig⟩ := hprepSame _ _ _ prep
        obtain ⟨rOrig, hOrig2, evOrig, hrEq⟩ :=
          evalExitN_valEq_transfer haux hcall (EnvValEq.zip hargs) exitEv
        exact ⟨rOrig, hOrig2, EvalFn.returned prepOrig evOrig, hrEq⟩

/-- Full backward `EvalFn` simulation for `partialEvalFns`: any execution in a world
implementing `partialEvalFns cfg fns` simulates back to `wOrig` with `ValEq` output. -/
theorem partialEvalFns_backward (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F}
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOptHas : WorldHasFns wOpt (partialEvalFns cfg fns))
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : PrepareSameOnNonProg wOpt wOrig)
    (hClosed : PrepareClosedOnProg wOpt wOrig (partialEvalFns cfg fns))
    (harith : Arith56WorldSpec fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (ev : EvalFn wOpt nm argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFn wOrig nm argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  exact partialEvalFns_evalFnN_backward fc cfg fns haux hfnClean hfnScoped hNoColon hOptHas
    hOrigProv hNonProg hClosed harith d hargs evN

/-- End-to-end backward `EvalFn` simulation for `partialEvalFnsPruned` (combining partial
evaluation, specialization, constant folding, and `pruneUnreachable`). -/
theorem partialEvalFnsPruned_backward (fc : FieldCompatible64 F) (cfg : PEConfig)
    (roots : List String) (fns : List Fn)
    {wPruned wOrig : World F}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wPruned wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hPrunedHas : WorldHasFns wPruned (partialEvalFnsPruned cfg roots fns))
    (hOnlyKept : ∀ f ∈ partialEvalFns cfg fns, f ∉ partialEvalFnsPruned cfg roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : PrepareSameOnNonProg wPruned wOrig)
    (hClosed : PrepareClosedOnProg wPruned wOrig (partialEvalFnsPruned cfg roots fns))
    (harith : Arith56WorldSpec fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (ev : EvalFn wPruned nm argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFn wOrig nm argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  unfold partialEvalFnsPruned at hPrunedHas hOnlyKept hClosed
  cases hprune : cfg.prune with
  | false =>
    simp only [hprune, Bool.false_eq_true, ↓reduceIte] at hPrunedHas hClosed
    exact partialEvalFns_backward fc cfg fns haux hfnClean hfnScoped hNoColon
      hPrunedHas hOrigProv hNonProg hClosed harith hargs ev
  | true =>
    simp only [hprune, ↓reduceIte] at hPrunedHas hOnlyKept hClosed
    let optFns := partialEvalFns cfg fns
    let wOverlay := overlayWorld wPruned optFns
    have evOverlay : EvalFn wOverlay nm argsOpt hOpt1 rOpt hOpt2 :=
      pruneUnreachable_overlay_backward hPrunedHas hOnlyKept ev
    have hNodupOpt : (optFns.map (·.name)).Nodup := by
      dsimp only [optFns]; rw [partialEvalFns_map_name]; exact hNodup
    have hauxOverlay : SameAuxWorld wOverlay wOrig :=
      (sameAuxWorld_overlayWorld wPruned optFns).trans haux
    have hHasOverlay : WorldHasFns wOverlay optFns :=
      overlayWorld_hasFns wPruned hNodupOpt
    have hNonProgOverlay : PrepareSameOnNonProg wOverlay wOrig := by
      intro m a1 a2 types loc1 body hnp hlen hp
      rw [overlayWorld_prepare_nonProg wPruned optFns hnp] at hp
      exact hNonProg m a1 a2 types loc1 body hnp hlen hp
    have hClosedOverlay : PrepareClosedOnProg wOverlay wOrig optFns := by
      intro m a1 a2 types loc1 body hp hnotOpt hlen hprep
      have hfindNone : optFns.find? (fun f => qualified f.name == m) = none := by
        rw [List.find?_eq_none]
        intro f hf hbeq
        exact hnotOpt f hf (beq_iff_eq.mp hbeq)
      unfold wOverlay overlayWorld at hprep
      dsimp only at hprep
      rw [hfindNone] at hprep
      have hnotPruned : ∀ f ∈ pruneUnreachable roots optFns, qualified f.name ≠ m := by
        intro f hf
        exact hnotOpt f (List.mem_filter.mp hf).1
      exact hClosed m a1 a2 types loc1 body hp hnotPruned hlen hprep
    exact partialEvalFns_backward fc cfg fns hauxOverlay hfnClean hfnScoped hNoColon
      hHasOverlay hOrigProv hNonProgOverlay hClosedOverlay harith hargs evOverlay

/-- Entrypoint backward soundness theorem for `partialEvalProg` / `partialEvalFnsPruned`:
for pointer-free entry arguments `args` and pointer-free output `r`, any execution of the
partially evaluated + pruned program yields an execution of the original program with the
**exact identical result `r`** (starting from empty heap `[]`). -/
theorem partialEval_entry_backward (fc : FieldCompatible64 F) (cfg : PEConfig)
    (roots : List String) (fns : List Fn)
    {wPruned wOrig : World F}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wPruned wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hPrunedHas : WorldHasFns wPruned (partialEvalFnsPruned cfg roots fns))
    (hOnlyKept : ∀ f ∈ partialEvalFns cfg fns, f ∉ partialEvalFnsPruned cfg roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : PrepareSameOnNonProg wPruned wOrig)
    (hClosed : PrepareClosedOnProg wPruned wOrig (partialEvalFnsPruned cfg roots fns))
    (harith : Arith56WorldSpec fns wOrig)
    {entry : String} {args : List (SourceValue F)} {r : SourceValue F} {hOpt' : Heap F}
    (hargsPf : ∀ a ∈ args, a.pointerFree = true)
    (hrPf : r.pointerFree = true)
    (ev : EvalFn wPruned (qualified entry) args [] r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified entry) args [] r hOrig' := by
  have hargsEq : ValEqList ([] : Heap F) ([] : Heap F) ([] : Heap F).length args args := by
    clear ev
    rw [valEqList_iff_forall₂]
    induction args with
    | nil => exact .nil
    | cons a as ih =>
      exact .cons (ValEq.refl_of_pointerFree (hargsPf a List.mem_cons_self))
        (ih (fun x hx => hargsPf x (List.mem_cons_of_mem _ hx)))
  obtain ⟨rOrig, hOrig', evOrig, hrEq⟩ :=
    partialEvalFnsPruned_backward fc cfg roots fns hNodup haux hfnClean hfnScoped hNoColon
      hPrunedHas hOnlyKept hOrigProv hNonProg hClosed harith hargsEq ev
  have hrId : r = rOrig := ValEq.eq_of_pointerFree hrPf hrEq
  subst hrId
  exact ⟨hOrig', evOrig⟩

end BackwardSim

/-! ## Section 7: Axiom Audit -/

/-- info: 'IxCC.AiurBackend.PartialEvalProof.partialEvalFns_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partialEvalFns_backward

/--
info: 'IxCC.AiurBackend.PartialEvalProof.partialEvalFnsPruned_backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialEvalFnsPruned_backward

/--
info: 'IxCC.AiurBackend.PartialEvalProof.partialEval_entry_backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialEval_entry_backward

/-- info: 'IxCC.AiurBackend.PartialEvalProof.arith56WorldSpec_of_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arith56WorldSpec_of_world

/-- info: 'IxCC.AiurBackend.PartialEval.isPlainExpr_partialEvalProg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PartialEval.isPlainExpr_partialEvalProg

end IxCC.AiurBackend.PartialEvalProof
