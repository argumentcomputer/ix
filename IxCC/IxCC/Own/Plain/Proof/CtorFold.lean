import IxCC.Own.Plain.CtorFold
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.UnpackProjJp

/-! # Soundness of `Own.Plain.CtorFold`

Proves exact-clock refinement `Sim Eq id (firRun P i) (firRun (CtorFold.run P) i)` and
call-level `Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (CtorFold.run P) k f vs)`,
plus metadata preservation (`run_size`, `run_exports`, `run_ctors`, `run_known`, `run_fun_params`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.CtorFold

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)
open IxCC.Own.Plain.SpecInline (allDistinct varNotBound varNotBoundAlts varNotBoundOpt
  argUsesVar argsUseVar rhsUsesVar addArgSet addArgsSet addRhsSet
  unionSet eraseAllSet CtorEnv lookupCtor cenvKill cenvKillAll)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt eval_insert_not_free)

/-! ## Metadata helpers -/

private theorem natMap_get?_map {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact natMap_get?_map f z (k / 2)
      · exact natMap_get?_map f o (k / 2)

theorem foldProg_size (P : Program) : (foldProg P).size = P.size := rfl
theorem foldProg_exports (P : Program) : (foldProg P).exports = P.exports := rfl
theorem foldProg_ctors (P : Program) : (foldProg P).ctors = P.ctors := rfl
theorem foldProg_known (P : Program) : (foldProg P).known = P.known := rfl

theorem foldProg_fun? (P : Program) (f : FunId) :
    (foldProg P).fun? f = (P.fun? f).map foldFun :=
  natMap_get?_map foldFun P.funs f

theorem evalRhs_foldProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (foldProg P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

theorem foldTailJpProg_size (P : Program) : (foldTailJpProg P).size = P.size := rfl
theorem foldTailJpProg_exports (P : Program) : (foldTailJpProg P).exports = P.exports := rfl
theorem foldTailJpProg_ctors (P : Program) : (foldTailJpProg P).ctors = P.ctors := rfl
theorem foldTailJpProg_known (P : Program) : (foldTailJpProg P).known = P.known := rfl

theorem foldTailJpProg_fun? (P : Program) (f : FunId) :
    (foldTailJpProg P).fun? f = (P.fun? f).map foldTailJpFun :=
  natMap_get?_map foldTailJpFun P.funs f

theorem evalRhs_foldTailJpProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (foldTailJpProg P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

theorem dropDeadProg_size (P : Program) : (dropDeadProg P).size = P.size := rfl
theorem dropDeadProg_exports (P : Program) : (dropDeadProg P).exports = P.exports := rfl
theorem dropDeadProg_ctors (P : Program) : (dropDeadProg P).ctors = P.ctors := rfl
theorem dropDeadProg_known (P : Program) : (dropDeadProg P).known = P.known := rfl

theorem dropDeadProg_fun? (P : Program) (f : FunId) :
    (dropDeadProg P).fun? f = (P.fun? f).map dropDeadFun :=
  natMap_get?_map dropDeadFun P.funs f

theorem evalRhs_dropDeadProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (dropDeadProg P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  refine ⟨dropDeadFun (foldFun (UnpackProjJp.hoistFun P.ctors P.known
    (UnpackProjJp.unpackFun P.known (foldTailJpFun (foldFun fd))))), ?_, rfl⟩
  rw [run, dropDeadProg_fun?, foldProg_fun?, UnpackProjJp.run_fun?, foldTailJpProg_fun?,
    foldProg_fun?, hfd]
  rfl

/-! ## Stage 1: Exact-equality soundness of `foldProg` -/

private def AlOk (al : AliasEnv) (ρ : Env) : Prop :=
  ∀ w a, (w, a) ∈ al → ρ.get? w = a.eval ρ

private def CenvOk (cenv : CtorEnv) (ρ : Env) : Prop :=
  ∀ w ci es, (w, ci, es) ∈ cenv →
    ci.key ≠ .arr ∧ es.length = ci.arity ∧
    ∃ vs, evalArgs ρ es = some vs ∧ ρ.get? w = some (.ctor ci vs)

private theorem lookupAlias_mem :
    ∀ {al : AliasEnv} {x : Var} {a : Arg}, lookupAlias x al = some a → (x, a) ∈ al
  | [], _, _, h => by simp [lookupAlias] at h
  | (w, a') :: rest, x, a, h => by
    simp only [lookupAlias] at h
    split at h
    · next hwx =>
      simp only [beq_iff_eq] at hwx
      simp only [Option.some.injEq] at h
      subst hwx; subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupAlias_mem h)

private theorem lookupCtor_mem :
    ∀ {cenv : CtorEnv} {x : Var} {ci : CtorInfo} {es : List Arg},
      lookupCtor x cenv = some (ci, es) → (x, ci, es) ∈ cenv
  | [], _, _, _, h => by simp [lookupCtor] at h
  | (w, ci', es') :: rest, x, ci, es, h => by
    simp only [lookupCtor] at h
    split at h
    · next hwx =>
      simp only [beq_iff_eq] at hwx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hwx
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupCtor_mem h)

private theorem substArg_eval {al : AliasEnv} {ρ : Env} (hAl : AlOk al ρ) (a : Arg) :
    (substArg al a).eval ρ = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [substArg]
    cases hl : lookupAlias x al with
    | none => rfl
    | some a' =>
      simp only [Option.getD_some]
      exact (hAl x a' (lookupAlias_mem hl)).symm

private theorem substArgs_eval {al : AliasEnv} {ρ : Env} (hAl : AlOk al ρ) :
    ∀ (as : List Arg), evalArgs ρ (substArgs al as) = evalArgs ρ as
  | [] => rfl
  | a :: rest => by
    simp only [substArgs, evalArgs, substArg_eval hAl a, substArgs_eval hAl rest]

private theorem substVar_get? {al : AliasEnv} {ρ : Env} (hAl : AlOk al ρ) (x : Var) :
    ρ.get? (substVar al x) = ρ.get? x := by
  unfold substVar
  cases hl : lookupAlias x al with
  | none => rfl
  | some a =>
    cases a with
    | var y => exact (hAl x (.var y) (lookupAlias_mem hl)).symm
    | lit _ | erased => rfl

private theorem arg_eval_insert_ne {ρ : Env} {x : Var} {v : Val} {a : Arg}
    (h : argUsesVar x a = false) :
    a.eval (ρ.insert x v) = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at h
    exact Src.NatMap.get?_insert_ne ρ v h

private theorem evalArgs_insert_ne {ρ : Env} {x : Var} {v : Val} :
    ∀ {as : List Arg}, argsUseVar x as = false → evalArgs (ρ.insert x v) as = evalArgs ρ as
  | [], _ => rfl
  | a :: rest, h => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at h
    simp only [evalArgs, arg_eval_insert_ne h.1, evalArgs_insert_ne h.2]

private theorem alOk_kill {al : AliasEnv} {ρ : Env} (hAl : AlOk al ρ) (x : Var) (v : Val) :
    AlOk (alKill al x) (ρ.insert x v) := by
  intro w a hm
  simp only [alKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hm
  obtain ⟨hmem, hne, hnu⟩ := hm
  rw [Src.NatMap.get?_insert_ne ρ v hne, arg_eval_insert_ne hnu]
  exact hAl w a hmem

private theorem alOk_bind {al : AliasEnv} {ρ : Env} (hAl : AlOk al ρ) (x : Var) (a : Arg)
    {v : Val} (ha : a.eval ρ = some v) :
    AlOk (alBind al x a) (ρ.insert x v) := by
  unfold alBind
  split
  · next hnu =>
    simp only [Bool.not_eq_true'] at hnu
    intro w a' hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
      rw [Src.NatMap.get?_insert_self, arg_eval_insert_ne hnu, ha]
    · exact alOk_kill hAl x v w a' htail
  · exact alOk_kill hAl x v

private theorem cenvOk_kill {cenv : CtorEnv} {ρ : Env} (hC : CenvOk cenv ρ) (x : Var) (v : Val) :
    CenvOk (cenvKill cenv x) (ρ.insert x v) := by
  intro w ci es hm
  simp only [cenvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hm
  obtain ⟨hmem, hne, hnu⟩ := hm
  obtain ⟨harr, hlen, vs, hev, hget⟩ := hC w ci es hmem
  exact ⟨harr, hlen, vs, by rw [evalArgs_insert_ne hnu]; exact hev,
    by rw [Src.NatMap.get?_insert_ne ρ v hne]; exact hget⟩

private theorem cenvOk_bindAny {cenv : CtorEnv} {ρ : Env} (hC : CenvOk cenv ρ)
    (x : Var) (ci : CtorInfo) (es : List Arg) {vs : List Val}
    (hev : evalArgs ρ es = some vs) :
    CenvOk (cenvBindAny cenv x ci es) (ρ.insert x (.ctor ci vs)) := by
  unfold cenvBindAny
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hcond
    obtain ⟨⟨hnu, hlen⟩, harr⟩ := hcond
    intro w ci' es' hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
      exact ⟨harr, hlen, vs, by rw [evalArgs_insert_ne hnu]; exact hev,
        Src.NatMap.get?_insert_self ρ x _⟩
    · exact cenvOk_kill hC x (.ctor ci vs) w ci' es' htail
  · exact cenvOk_kill hC x (.ctor ci vs)

private theorem bindAll_get?_not_mem :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env} {y : Var},
      ps.contains y = false → (bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, ρ, y, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [bindAll]
    rw [bindAll_get?_not_mem h.2, Src.NatMap.get?_insert_ne ρ v h.1]

private theorem arg_eval_bindAll_not_mem {ps : List Var} {vs : List Val} {ρ : Env} {a : Arg}
    (h : ps.any (fun p => argUsesVar p a) = false) :
    a.eval (bindAll ρ ps vs) = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    have hnm : ps.contains y = false := by
      cases hc : ps.contains y with
      | false => rfl
      | true =>
        have hmem : y ∈ ps := List.contains_iff_mem.mp hc
        have hany : ps.any (fun p => argUsesVar p (.var y)) = true :=
          List.any_eq_true.mpr ⟨y, hmem, by simp [argUsesVar]⟩
        rw [hany] at h; cases h
    exact bindAll_get?_not_mem hnm

private theorem evalArgs_bindAll_not_mem {ps : List Var} {vs : List Val} {ρ : Env} :
    ∀ {es : List Arg}, ps.any (fun p => argsUseVar p es) = false →
      evalArgs (bindAll ρ ps vs) es = evalArgs ρ es
  | [], _ => rfl
  | a :: rest, h => by
    have ha : ps.any (fun p => argUsesVar p a) = false := by
      cases h1 : ps.any (fun p => argUsesVar p a) with
      | false => rfl
      | true =>
        obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp h1
        have : ps.any (fun q => argsUseVar q (a :: rest)) = true :=
          List.any_eq_true.mpr ⟨p, hp, by simp [argsUseVar, hpa]⟩
        rw [this] at h; cases h
    have hr : ps.any (fun p => argsUseVar p rest) = false := by
      cases h1 : ps.any (fun p => argsUseVar p rest) with
      | false => rfl
      | true =>
        obtain ⟨p, hp, hpr⟩ := List.any_eq_true.mp h1
        have : ps.any (fun q => argsUseVar q (a :: rest)) = true :=
          List.any_eq_true.mpr ⟨p, hp, by simp [argsUseVar, hpr]⟩
        rw [this] at h; cases h
    simp only [evalArgs, arg_eval_bindAll_not_mem ha, evalArgs_bindAll_not_mem hr]

private theorem evalArgs_getElem? {ρ : Env} :
    ∀ {es : List Arg} {vs : List Val} {i : Nat} {e : Arg},
      evalArgs ρ es = some vs → es[i]? = some e →
      ∃ v, vs[i]? = some v ∧ e.eval ρ = some v
  | [], _, _, _, _, he => by simp at he
  | a :: rest, vs, i, e, hev, he => by
    simp only [evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at hev
      | some vs' =>
        simp only [ha, hr, Option.some.injEq] at hev
        subst hev
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he ⊢
          subst he
          exact ⟨v0, rfl, ha⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at he ⊢
          exact evalArgs_getElem? hr he

private def JEntryFold (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  ∃ al cenv,
    AlOk al e₁.env ∧ CenvOk cenv e₁.env ∧
    (∀ w a, (w, a) ∈ al →
      e₁.params.contains w = false ∧ e₁.params.any (fun p => argUsesVar p a) = false) ∧
    (∀ w ci es, (w, ci, es) ∈ cenv →
      e₁.params.contains w = false ∧ e₁.params.any (fun p => argsUseVar p es) = false) ∧
    e₂.body = foldCode al cenv e₁.body

private theorem JEntryFold.after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryFold e₁ e₂) (hr : Forall2 JEntryFold r₁ r₂) :
    Forall2 JEntryFold (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, al, cenv, hAl, hC, hAlDisj, hCDisj, hbody⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true =>
    exact .cons ⟨hid, rfl, henv, hps, rfl, al, cenv, hAl, hC, hAlDisj, hCDisj, hbody⟩ hr

private theorem lookupJ_fold (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 JEntryFold J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryFold e₁ e₂ ∧ Forall2 JEntryFold r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_fold j hrest

private theorem eval_foldCode_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall P k g vs = evalCall (foldProg P) k g vs)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J₁ J₂ al cenv,
      AlOk al ρ → CenvOk cenv ρ → Forall2 JEntryFold J₁ J₂ →
      eval P k0 ρ J₁ c = eval (foldProg P) k0 ρ J₂ (foldCode al cenv c)) :
    ∀ m c ρ J₁ J₂ al cenv, c.size + jweight J₁ ≤ m →
      AlOk al ρ → CenvOk cenv ρ → Forall2 JEntryFold J₁ J₂ →
      eval P k ρ J₁ c = eval (foldProg P) k ρ J₂ (foldCode al cenv c) := by
  let Q := foldProg P
  intro m; induction m with
  | zero => intro c _ J₁ _ _ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J₁ J₂ al cenv hm hAl hC hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | arg a =>
        simp only [foldCode]
        rw [eval_bind_arg, eval_bind_arg]
        have hr : evalRhs Q ρ (.arg (substArg al a)) = evalRhs P ρ (.arg a) := by
          simp only [evalRhs, substArg_eval hAl a]
        rw [hr]
        cases ha : a.eval ρ with
        | none => simp [evalRhs, ha]; rfl
        | some v =>
          simp only [evalRhs, ha, Result.ofOption, Result.bind_ok]
          have ha' : (substArg al a).eval ρ = some v := by rw [substArg_eval hAl a, ha]
          exact ih body (ρ.insert x v) J₁ J₂ (alBind al x (substArg al a)) (cenvKill cenv x) hSz
            (alOk_bind hAl x (substArg al a) ha') (cenvOk_kill hC x v) hJ
      | ctor ci es =>
        simp only [foldCode]
        rw [eval_bind_ctor, eval_bind_ctor]
        have hr : evalRhs Q ρ (.ctor ci (substArgs al es)) = evalRhs P ρ (.ctor ci es) := by
          simp only [evalRhs, substArgs_eval hAl es]
        rw [hr]
        cases hev : evalArgs ρ es with
        | none => simp [evalRhs, hev]; rfl
        | some vs =>
          simp only [evalRhs, hev]
          split
          · simp only [Result.bind_ok]
            have hev' : evalArgs ρ (substArgs al es) = some vs := by rw [substArgs_eval hAl es, hev]
            exact ih body (ρ.insert x (.ctor ci vs)) J₁ J₂
              (alKill al x) (cenvBindAny cenv x ci (substArgs al es)) hSz
              (alOk_kill hAl x (.ctor ci vs)) (cenvOk_bindAny hC x ci (substArgs al es) hev') hJ
          · rfl
      | proj y ck i =>
        simp only [foldCode]
        have hgy : ρ.get? (substVar al y) = ρ.get? y := substVar_get? hAl y
        cases hl : lookupCtor (substVar al y) cenv with
        | none =>
          simp only []
          rw [eval_bind_proj, eval_bind_proj]
          have hr : evalRhs Q ρ (.proj (substVar al y) ck i) = evalRhs P ρ (.proj y ck i) := by
            simp only [evalRhs, hgy, Q, foldProg_known]
          rw [hr]
          cases evalRhs P ρ (.proj y ck i) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih body (ρ.insert x v) J₁ J₂ (alKill al x) (cenvKill cenv x) hSz
              (alOk_kill hAl x v) (cenvOk_kill hC x v) hJ
          | timeout | resource _ | trap | stuck => rfl
        | some pair =>
          obtain ⟨ci, es⟩ := pair
          by_cases hck : ci.key = ck
          · simp only [hck, beq_self_eq_true, ↓reduceIte]
            cases hei : es[i]? with
            | none =>
              rw [eval_bind_proj, eval_bind_proj]
              have hr : evalRhs Q ρ (.proj (substVar al y) ck i) = evalRhs P ρ (.proj y ck i) := by
                simp only [evalRhs, hgy, Q, foldProg_known]
              rw [hr]
              cases evalRhs P ρ (.proj y ck i) with
              | ok v =>
                simp only [Result.bind_ok]
                exact ih body (ρ.insert x v) J₁ J₂ (alKill al x) (cenvKill cenv x) hSz
                  (alOk_kill hAl x v) (cenvOk_kill hC x v) hJ
              | timeout | resource _ | trap | stuck => rfl
            | some e =>
              obtain ⟨_, _, vs, hev, hget⟩ := hC (substVar al y) ci es (lookupCtor_mem hl)
              obtain ⟨v, hvAt, heEval⟩ := evalArgs_getElem? hev hei
              have hρy : ρ.get? y = some (.ctor ci vs) := hgy.symm.trans hget
              have hSrc : evalRhs P ρ (.proj y ck i) = .ok v := by
                simp only [evalRhs, hρy, Val.asCtor, hck, ↓reduceIte, hvAt, Result.ofOption]
              have he' : (substArg al e).eval ρ = some v := by rw [substArg_eval hAl e, heEval]
              have hTgt : evalRhs Q ρ (.arg (substArg al e)) = .ok v := by
                simp only [evalRhs, he', Result.ofOption]
              rw [eval_bind_proj, eval_bind_arg, hSrc, hTgt, Result.bind_ok, Result.bind_ok]
              exact ih body (ρ.insert x v) J₁ J₂ (alBind al x (substArg al e)) (cenvKill cenv x) hSz
                (alOk_bind hAl x (substArg al e) he') (cenvOk_kill hC x v) hJ
          · simp only [beq_eq_false_iff_ne.mpr hck, Bool.false_eq_true, ↓reduceIte]
            rw [eval_bind_proj, eval_bind_proj]
            have hr : evalRhs Q ρ (.proj (substVar al y) ck i) = evalRhs P ρ (.proj y ck i) := by
              simp only [evalRhs, hgy, Q, foldProg_known]
            rw [hr]
            cases evalRhs P ρ (.proj y ck i) with
            | ok v =>
              simp only [Result.bind_ok]
              exact ih body (ρ.insert x v) J₁ J₂ (alKill al x) (cenvKill cenv x) hSz
                (alOk_kill hAl x v) (cenvOk_kill hC x v) hJ
            | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [foldCode]
        rw [eval_bind_prim, eval_bind_prim]
        have hr : evalRhs Q ρ (.prim op (substArgs al as)) = evalRhs P ρ (.prim op as) := by
          simp only [evalRhs, substArgs_eval hAl as]
          rfl
        rw [hr]
        cases evalRhs P ρ (.prim op as) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih body (ρ.insert x v) J₁ J₂ (alKill al x) (cenvKill cenv x) hSz
            (alOk_kill hAl x v) (cenvOk_kill hC x v) hJ
        | timeout | resource _ | trap | stuck => rfl
      | call g as =>
        simp only [foldCode]
        rw [eval_bindCall, eval_bindCall, substArgs_eval hAl as]
        cases evalArgs ρ as with
        | none => rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, hCall g ws]
          cases evalCall Q k g ws with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih body (ρ.insert x v) J₁ J₂ (alKill al x) (cenvKill cenv x) hSz
              (alOk_kill hAl x v) (cenvOk_kill hC x v) hJ
          | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [foldCode]
      rw [eval_jp, eval_jp]
      have hAlB : AlOk (alKillAll al ps) ρ := fun w a hm => by
        simp only [alKillAll, List.mem_filter] at hm; exact hAl w a hm.1
      have hCB : CenvOk (cenvKillAll cenv ps) ρ := fun w ci es hm => by
        simp only [cenvKillAll, List.mem_filter] at hm; exact hC w ci es hm.1
      have hAlDisj : ∀ w a, (w, a) ∈ alKillAll al ps →
          ps.contains w = false ∧ ps.any (fun p => argUsesVar p a) = false := by
        intro w a hm
        simp only [alKillAll, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact hm.2
      have hCDisj : ∀ w ci es, (w, ci, es) ∈ cenvKillAll cenv ps →
          ps.contains w = false ∧ ps.any (fun p => argsUseVar p es) = false := by
        intro w ci es hm
        simp only [cenvKillAll, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact hm.2
      have he : JEntryFold
          { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ, params := ps,
            body := foldCode (alKillAll al ps) (cenvKillAll cenv ps) b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, alKillAll al ps, cenvKillAll cenv ps,
          hAlB, hCB, hAlDisj, hCDisj, rfl⟩
      exact ih body ρ _ _ al cenv
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hAl hC (.cons he hJ)
    | jmp j as =>
      simp only [foldCode]
      rw [eval_jmp, eval_jmp, substArgs_eval hAl as]
      rcases lookupJ_fold j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          have hafter := he.after hrest
          obtain ⟨_, hchg, henv, hps, _, alE, cenvE, hAlE, hCE, hAlDisj, hCDisj, hbody⟩ := he
          rw [hchg, henv, hps, hbody]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            have hAlJ : AlOk alE (bindAll e₁.env e₁.params ws) := fun w a hm => by
              obtain ⟨hnm, hnu⟩ := hAlDisj w a hm
              rw [bindAll_get?_not_mem hnm, arg_eval_bindAll_not_mem hnu]
              exact hAlE w a hm
            have hCJ : CenvOk cenvE (bindAll e₁.env e₁.params ws) := fun w ci es hm => by
              obtain ⟨hnm, hnu⟩ := hCDisj w ci es hm
              obtain ⟨harr, hel, vs, hev, hget⟩ := hCE w ci es hm
              exact ⟨harr, hel, vs, by rw [evalArgs_bindAll_not_mem hnu]; exact hev,
                by rw [bindAll_get?_not_mem hnm]; exact hget⟩
            cases hc : e₁.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [Sem.later_succ]
                exact hSmall k0 rfl e₁.body _ _ _ alE cenvE hAlJ hCJ hafter
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := lookupJ_weight j h1
              have hwa := e₁.jweight_after r₁
              exact ih e₁.body _ _ _ alE cenvE
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hAlJ hCJ hafter
          · simp [hlen]
    | case y alts d =>
      simp only [foldCode]
      have hgy : ρ.get? (substVar al y) = ρ.get? y := substVar_get? hAl y
      cases hl : lookupCtor (substVar al y) cenv with
      | none =>
        rw [eval_case, eval_case, hgy, foldProg_known]
        cases ρ.get? y with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor P.known with
          | none => rfl
          | some pair =>
            have hAlts : ∀ (as' : List Alt),
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                evalAlts P k ρ J₁ pair.1 as' d =
                  evalAlts Q k ρ J₂ pair.1 (foldAlts al cenv as') (foldOpt al cenv d) := by
              intro as'; induction as' with
              | nil =>
                intro hsz; simp only [foldAlts]; rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => simp only [foldOpt]
                | some dc =>
                  simp only [foldOpt]
                  exact ih dc ρ J₁ J₂ al cenv (by simp [Code.optSize] at hsz; omega) hAl hC hJ
              | cons a rest ihR =>
                intro hsz
                cases a with
                | mk ak ab =>
                  simp only [foldAlts]; rw [evalAlts_cons, evalAlts_cons]
                  split
                  · exact ih ab ρ J₁ J₂ al cenv (by simp [Code.altsSize] at hsz; omega) hAl hC hJ
                  · exact ihR (by simp [Code.altsSize] at hsz; omega)
            exact hAlts alts (by simp [Code.size] at hm; omega)
      | some pair =>
        obtain ⟨ci, es⟩ := pair
        obtain ⟨_, _, vs, _, hget⟩ := hC (substVar al y) ci es (lookupCtor_mem hl)
        have hρy : ρ.get? y = some (.ctor ci vs) := hgy.symm.trans hget
        rw [eval_case, hρy]
        simp only [Result.ofOption, Result.bind_ok, Val.asCtor]
        have hFind : ∀ (as' : List Alt),
            Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
            evalAlts P k ρ J₁ ci.key as' d =
              eval Q k ρ J₂ (foldCaseFindAlt (substVar al y) ci.key al cenv as' d) := by
          intro as'; induction as' with
          | nil =>
            intro hsz
            cases d with
            | none =>
              simp only [foldCaseFindAlt]
              rw [evalAlts_nil, eval_case, hget]
              simp only [Result.ofOption, Result.bind_ok, Val.asCtor, evalAlts_nil]
            | some dc =>
              simp only [foldCaseFindAlt]
              rw [evalAlts_nil]
              exact ih dc ρ J₁ J₂ al cenv (by simp [Code.optSize] at hsz; omega) hAl hC hJ
          | cons a rest ihR =>
            intro hsz
            cases a with
            | mk ak ab =>
              simp only [foldCaseFindAlt]
              rw [evalAlts_cons]
              split
              · exact ih ab ρ J₁ J₂ al cenv (by simp [Code.altsSize] at hsz; omega) hAl hC hJ
              · exact ihR (by simp [Code.altsSize] at hsz; omega)
        exact hFind alts (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [foldCode]
      rw [eval_ret, eval_ret, substArg_eval hAl a]
    | tcall g as =>
      simp only [foldCode]
      rw [eval_tcall, eval_tcall, substArgs_eval hAl as]
      cases evalArgs ρ as with
      | none => rfl
      | some ws => exact hCall g ws
    | trap =>
      simp only [foldCode]
      rw [eval_trap, eval_trap]

private theorem foldProg_ind (P : Program) :
    ∀ k, (∀ g vs, evalCall P k g vs = evalCall (foldProg P) k g vs) ∧
      (∀ c ρ J₁ J₂ al cenv, AlOk al ρ → CenvOk cenv ρ → Forall2 JEntryFold J₁ J₂ →
        eval P k ρ J₁ c = eval (foldProg P) k ρ J₂ (foldCode al cenv c)) := by
  intro k; induction k with
  | zero =>
    have hC : ∀ g vs, evalCall P 0 g vs = evalCall (foldProg P) 0 g vs := by
      intro g vs; rw [evalCall_eq, evalCall_eq, foldProg_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, foldFun]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
    exact ⟨hC, fun c ρ J₁ J₂ al cenv hAl hC' hJ =>
      eval_foldCode_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁)
        c ρ J₁ J₂ al cenv (Nat.le_refl _) hAl hC' hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, evalCall P (k0 + 1) g vs = evalCall (foldProg P) (k0 + 1) g vs := by
      intro g vs; rw [evalCall_eq, evalCall_eq, foldProg_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, foldFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]
          exact ih.2 fd.body _ [] [] [] [] (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) .nil
        · simp [hlen]
    exact ⟨hC, fun c ρ J₁ J₂ al cenv hAl hC' hJ =>
      eval_foldCode_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c ρ J₁ J₂ al cenv (Nat.le_refl _) hAl hC' hJ⟩

theorem foldProg_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (foldProg P) k f vs) where
  forward k _ := ⟨k, by
    show Result.Refines Eq (evalCall P k f vs) (evalCall (foldProg P) k f vs)
    rw [(foldProg_ind P k).1 f vs]
    exact Result.Refines.refl fun _ => rfl⟩
  timeout k h := .inl (by
    show evalCall (foldProg P) k f vs = .timeout
    rw [← (foldProg_ind P k).1 f vs]
    exact h)

theorem foldProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (foldProg P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (foldProg P) (r, ns))
  unfold firRun; rw [foldProg_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [foldProg_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, foldFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact foldProg_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (foldProg_call_sim P f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

/-! ## Stage 1.5: Exact-clock soundness of `foldTailJpProg` -/

private theorem refines_eq_trans {α : Type} {a b c : Result α}
    (h1 : Result.Refines Eq a b) (h2 : Result.Refines Eq b c) : Result.Refines Eq a c := by
  cases h1 with
  | stuck => exact .stuck
  | trap => cases h2 with | trap => exact .trap | resource e => exact .resource e
  | timeout => cases h2 with | timeout => exact .timeout | resource e => exact .resource e
  | resource e => cases h2 with | resource e' => exact .resource e'
  | ok h =>
    subst h
    cases h2 with
    | ok h' => exact .ok h'
    | resource e => exact .resource e

private def EnvTailOk (ρ₀ : Env) (ps : List Var) (tas : List Arg) (ρ : Env) : Prop :=
  ∀ z, Arg.var z ∈ tas → ps.contains z = false → ρ.get? z = ρ₀.get? z

private theorem tailArgsNotBound_bind {ps : List Var} {tas : List Arg} {x : Var} {r : Rhs} {k : Code}
    (h : tailArgsNotBound ps tas (.bind x r k) = true) :
    (∀ z, Arg.var z ∈ tas → ps.contains z = false → x ≠ z) ∧
    tailArgsNotBound ps tas k = true := by
  unfold tailArgsNotBound at h ⊢
  rw [List.all_eq_true] at h ⊢
  refine ⟨fun z hz hnp => ?_, fun a ha => ?_⟩
  · have h1 := h (.var z) hz
    simp only [hnp, Bool.false_or, varNotBound, Bool.and_eq_true, bne_iff_ne] at h1
    exact h1.1
  · have h1 := h a ha
    cases a with
    | var z =>
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hp | hnb
      · exact .inl hp
      · simp only [varNotBound, Bool.and_eq_true] at hnb
        exact .inr hnb.2
    | lit _ | erased => rfl

private theorem tailArgsNotBound_jp {ps : List Var} {tas : List Arg}
    {j : JoinId} {ps' : List Var} {rec : Bool} {b k : Code}
    (h : tailArgsNotBound ps tas (.jp j ps' rec b k) = true) :
    (∀ z, Arg.var z ∈ tas → ps.contains z = false → ps'.contains z = false) ∧
    tailArgsNotBound ps tas b = true ∧
    tailArgsNotBound ps tas k = true := by
  unfold tailArgsNotBound at h
  rw [List.all_eq_true] at h
  refine ⟨fun z hz hnp => ?_, ?_, ?_⟩
  · have h1 := h (.var z) hz
    simp only [hnp, Bool.false_or, varNotBound, Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.1.1
  · unfold tailArgsNotBound; rw [List.all_eq_true]; intro a ha
    have h1 := h a ha
    cases a with
    | var z =>
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hp | hnb
      · exact .inl hp
      · simp only [varNotBound, Bool.and_eq_true] at hnb
        exact .inr hnb.1.2
    | lit _ | erased => rfl
  · unfold tailArgsNotBound; rw [List.all_eq_true]; intro a ha
    have h1 := h a ha
    cases a with
    | var z =>
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hp | hnb
      · exact .inl hp
      · simp only [varNotBound, Bool.and_eq_true] at hnb
        exact .inr hnb.2
    | lit _ | erased => rfl

private theorem tailArgsNotBound_case {ps : List Var} {tas : List Arg} {s : Var}
    {alts : List Alt} {d : Option Code}
    (h : tailArgsNotBound ps tas (.case s alts d) = true) :
    (∀ a ∈ alts, tailArgsNotBound ps tas a.body = true) ∧
    (∀ dc, d = some dc → tailArgsNotBound ps tas dc = true) := by
  unfold tailArgsNotBound at h
  rw [List.all_eq_true] at h
  refine ⟨fun alt halt => ?_, fun dc hdc => ?_⟩
  · unfold tailArgsNotBound; rw [List.all_eq_true]; intro a ha
    have h1 := h a ha
    cases a with
    | var z =>
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hp | hnb
      · exact .inl hp
      · right
        simp only [varNotBound, Bool.and_eq_true] at hnb
        have hmem : ∀ l : List Alt, varNotBoundAlts z l = true → alt ∈ l → varNotBound z alt.body = true := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons hd tl ih =>
            intro hnb' hm
            cases hd with
            | mk _ bd =>
              simp only [varNotBoundAlts, Bool.and_eq_true] at hnb'
              rcases List.mem_cons.mp hm with rfl | htl
              · exact hnb'.1
              · exact ih hnb'.2 htl
        exact hmem alts hnb.1 halt
    | lit _ | erased => rfl
  · subst hdc
    unfold tailArgsNotBound; rw [List.all_eq_true]; intro a ha
    have h1 := h a ha
    cases a with
    | var z =>
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hp | hnb
      · exact .inl hp
      · simp only [varNotBound, varNotBoundOpt, Bool.and_eq_true] at hnb
        exact .inr hnb.2
    | lit _ | erased => rfl

private theorem evalArgs_length {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → vs.length = as.length
  | [], _, h => by simp [evalArgs] at h; subst h; rfl
  | a :: rest, vs, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at h
      | some vs' =>
        simp only [ha, hr, Option.some.injEq] at h
        subst h
        simp [evalArgs_length hr]

private theorem substTailVar_eval {ρ₀ ρ : Env} :
    ∀ {ps : List Var} {as : List Arg} {vs : List Val} {x : Var},
      allDistinct ps = true →
      evalArgs ρ as = some vs →
      vs.length = ps.length →
      (ps.contains x = false → ρ.get? x = ρ₀.get? x) →
      (substTailVar x ps as).eval ρ = (bindAll ρ₀ ps vs).get? x
  | [], [], [], _, _, _, _, hfree => by
    simp only [substTailVar, Arg.eval, bindAll]
    exact hfree rfl
  | p :: ps, a :: as, v :: vs, x, hdist, hev, hlen, hfree => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v0 =>
      cases hr : evalArgs ρ as with
      | none => simp [ha, hr] at hev
      | some vs' =>
        simp only [ha, hr, Option.some.injEq, List.cons.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        simp only [substTailVar, bindAll]
        by_cases hpx : p = x
        · subst hpx
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ha, bindAll_get?_not_mem hdist.1, Src.NatMap.get?_insert_self]
        · simp only [beq_eq_false_iff_ne.mpr hpx, Bool.false_eq_true, ↓reduceIte]
          refine substTailVar_eval hdist.2 hr hlen fun hnm => ?_
          rw [Src.NatMap.get?_insert_ne ρ₀ v0 (Ne.symm hpx)]
          apply hfree
          simp only [List.contains_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpx), hnm, Bool.or_self]
  | [], _ :: _, _, _, _, hev, hlen, _ => by
    have h1 := evalArgs_length hev; rw [hlen] at h1; simp at h1
  | _ :: _, [], _, _, _, hev, hlen, _ => by
    have h1 := evalArgs_length hev; rw [hlen] at h1; simp at h1
  | _ :: _, _ :: _, [], _, _, _, hlen, _ => by simp at hlen

private theorem substTailArgs_eval {ρ₀ ρ : Env} {ps : List Var} {as : List Arg} {vs : List Val}
    (hdist : allDistinct ps = true) (hev : evalArgs ρ as = some vs) (hlen : vs.length = ps.length) :
    ∀ {tas : List Arg}, EnvTailOk ρ₀ ps tas ρ →
      evalArgs ρ (substTailArgs ps as tas) = evalArgs (bindAll ρ₀ ps vs) tas
  | [], _ => rfl
  | a :: rest, hok => by
    have hrest : EnvTailOk ρ₀ ps rest ρ := fun z hm hnp => hok z (List.mem_cons_of_mem _ hm) hnp
    have ha : (substTailArg ps as a).eval ρ = a.eval (bindAll ρ₀ ps vs) := by
      cases a with
      | lit _ | erased => rfl
      | var z => exact substTailVar_eval hdist hev hlen (hok z List.mem_cons_self)
    have hih := substTailArgs_eval hdist hev hlen hrest
    simp only [substTailArgs, List.map_cons, evalArgs] at hih ⊢
    rw [ha, hih]

private def JEntryTail (j : JoinId) (ρ₀ : Env) (ps : List Var) (g : FunId) (tas : List Arg)
    (e₁ e₂ : JEntry) : Prop :=
  e₁.id ≠ j ∧ e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  tailArgsNotBound ps tas e₁.body = true ∧
  checkTailJmps j ps.length e₁.body = true ∧
  EnvTailOk ρ₀ ps tas e₁.env ∧
  (∀ z, Arg.var z ∈ tas → ps.contains z = false → e₁.params.contains z = false) ∧
  e₂.body = rewriteTailJmps j ps g tas e₁.body

private theorem JEntryTail.after {j : JoinId} {ρ₀ : Env} {ps : List Var} {g : FunId}
    {tas : List Arg} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryTail j ρ₀ ps g tas e₁ e₂) (hr : Forall2 (JEntryTail j ρ₀ ps g tas) r₁ r₂) :
    Forall2 (JEntryTail j ρ₀ ps g tas) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hne, hid, _, henv, hps, hrec, hnb, hchk, hok, hdisj, hbody⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hne, hid, rfl, henv, hps, rfl, hnb, hchk, hok, hdisj, hbody⟩ hr

private theorem jentry_after_append (e : JEntry) (r₁ tail : List JEntry) :
    e.after (r₁ ++ tail) = e.after r₁ ++ tail := by
  unfold JEntry.after; split <;> rfl

private theorem lookupJ_tail_hit {j : JoinId} {ρ₀ : Env} {ps : List Var} {g : FunId}
    {tas : List Arg} (e : JEntry) (heId : e.id = j) (J₀ : List JEntry) :
    ∀ {inner₁ inner₂ : List JEntry}, Forall2 (JEntryTail j ρ₀ ps g tas) inner₁ inner₂ →
      lookupJ j (inner₁ ++ e :: J₀) = some (e, J₀)
  | [], [], .nil => by simp [lookupJ, heId]
  | e₁ :: r₁, e₂ :: r₂, .cons he hrest => by
    simp only [List.cons_append, lookupJ, he.1, ↓reduceIte]
    exact lookupJ_tail_hit e heId J₀ hrest

private theorem lookupJ_tail_ne {j j' : JoinId} (hne : j' ≠ j) {ρ₀ : Env} {ps : List Var}
    {g : FunId} {tas : List Arg} (e : JEntry) (heId : e.id = j) (J₀ : List JEntry) :
    ∀ {inner₁ inner₂ : List JEntry}, Forall2 (JEntryTail j ρ₀ ps g tas) inner₁ inner₂ →
      (lookupJ j' (inner₁ ++ e :: J₀) = lookupJ j' J₀ ∧ lookupJ j' (inner₂ ++ J₀) = lookupJ j' J₀) ∨
      ∃ e₁ r₁ e₂ r₂,
        lookupJ j' (inner₁ ++ e :: J₀) = some (e₁, r₁ ++ e :: J₀) ∧
        lookupJ j' (inner₂ ++ J₀) = some (e₂, r₂ ++ J₀) ∧
        JEntryTail j ρ₀ ps g tas e₁ e₂ ∧ Forall2 (JEntryTail j ρ₀ ps g tas) r₁ r₂
  | [], [], .nil => .inl ⟨by simp [lookupJ, heId, hne.symm], rfl⟩
  | e₁ :: r₁, e₂ :: r₂, .cons he hrest => by
    simp only [List.cons_append, lookupJ, he.2.1]
    split
    · exact .inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_tail_ne hne e heId J₀ hrest

private theorem eval_rewriteTailJmps (Q : Program) (j : JoinId) (ρ₀ : Env) (ps : List Var)
    (g : FunId) (tas : List Arg) (hdist : allDistinct ps = true) :
    let eT : JEntry :=
      { id := j, charged := false, env := ρ₀, params := ps, body := .tcall g tas, isRec := false }
    ∀ k m c ρ inner₁ inner₂ J₀,
      c.size + jweight (inner₁ ++ eT :: J₀) ≤ m →
      tailArgsNotBound ps tas c = true →
      checkTailJmps j ps.length c = true →
      EnvTailOk ρ₀ ps tas ρ →
      Forall2 (JEntryTail j ρ₀ ps g tas) inner₁ inner₂ →
      Result.Refines Eq
        (eval Q k ρ (inner₁ ++ eT :: J₀) c)
        (eval Q k ρ (inner₂ ++ J₀) (rewriteTailJmps j ps g tas c)) := by
  intro eT k
  induction k with
  | zero =>
    intro m; induction m with
    | zero => intro c _ _ _ _ hm; cases c <;> simp [Code.size] at hm
    | succ m ih =>
      intro c ρ inner₁ inner₂ J₀ hm hnb hchk hok hJ
      cases c with
      | bind x r body =>
        have hSz : body.size + jweight (inner₁ ++ eT :: J₀) ≤ m := by simp [Code.size] at hm; omega
        obtain ⟨hneZ, hnbK⟩ := tailArgsNotBound_bind hnb
        simp only [checkTailJmps] at hchk
        have hok' : ∀ v, EnvTailOk ρ₀ ps tas (ρ.insert x v) := fun v z hz hnp => by
          rw [Src.NatMap.get?_insert_ne ρ v (hneZ z hz hnp).symm]; exact hok z hz hnp
        cases r with
        | call f as =>
          simp only [rewriteTailJmps]; rw [eval_bindCall, eval_bindCall]
          cases evalArgs ρ as with
          | none => exact .stuck
          | some ws =>
            simp only [Result.ofOption, Result.bind_ok]
            cases evalCall Q 0 f ws with
            | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
            | timeout => exact .timeout
            | resource r => exact .resource r
            | trap => exact .trap
            | stuck => exact .stuck
        | arg a =>
          simp only [rewriteTailJmps]; rw [eval_bind_arg, eval_bind_arg]
          cases evalRhs Q ρ (.arg a) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
        | ctor ci as =>
          simp only [rewriteTailJmps]; rw [eval_bind_ctor, eval_bind_ctor]
          cases evalRhs Q ρ (.ctor ci as) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
        | proj y ck i =>
          simp only [rewriteTailJmps]; rw [eval_bind_proj, eval_bind_proj]
          cases evalRhs Q ρ (.proj y ck i) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
        | prim op as =>
          simp only [rewriteTailJmps]; rw [eval_bind_prim, eval_bind_prim]
          cases evalRhs Q ρ (.prim op as) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
      | jp j' ps' rec b body =>
        obtain ⟨hdisj, hnbB, hnbK⟩ := tailArgsNotBound_jp hnb
        simp only [checkTailJmps, Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hneJ, hchkB⟩, hchkK⟩ := hchk
        simp only [rewriteTailJmps]; rw [eval_jp, eval_jp]
        have he : JEntryTail j ρ₀ ps g tas
            { id := j', charged := false, env := ρ, params := ps', body := b, isRec := rec }
            { id := j', charged := false, env := ρ, params := ps',
              body := rewriteTailJmps j ps g tas b, isRec := rec } :=
          ⟨hneJ, rfl, rfl, rfl, rfl, rfl, hnbB, hchkB, hok, hdisj, rfl⟩
        exact ih body ρ (_ :: inner₁) (_ :: inner₂) J₀
          (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hnbK hchkK hok (.cons he hJ)
      | jmp j' as =>
        simp only [rewriteTailJmps]
        by_cases hj : j' = j
        · subst hj
          simp only [beq_self_eq_true, ↓reduceIte]
          simp only [checkTailJmps, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
          rw [eval_jmp, eval_tcall, lookupJ_tail_hit eT rfl J₀ hJ]
          cases hev : evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            have hlen : vs.length = ps.length := (evalArgs_length hev).trans hchk
            simp only [Result.ofOption, Result.bind_ok, jumpTo, eT, hlen, ↓reduceIte,
              Bool.false_eq_true, eval_tcall, substTailArgs_eval hdist hev hlen hok]
            exact Result.Refines.refl fun _ => rfl
        · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte]
          rw [eval_jmp, eval_jmp]
          rcases lookupJ_tail_ne hj eT rfl J₀ hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
          · rw [h1, h2]; exact Result.Refines.refl fun _ => rfl
          · rw [h1, h2]
            cases evalArgs ρ as with
            | none => exact .stuck
            | some ws =>
              simp only [Result.ofOption, Result.bind_ok, jumpTo]
              have hafter := he.after hrest
              obtain ⟨_, _, hchg, henv, hps, _, hnbE, hchkE, hokE, hdisjE, hbodyE⟩ := he
              rw [hchg, henv, hps, hbodyE, jentry_after_append, jentry_after_append]
              by_cases hlen : ws.length = e₁.params.length
              · simp only [hlen, ↓reduceIte]
                have hokJ : EnvTailOk ρ₀ ps tas (bindAll e₁.env e₁.params ws) := fun z hz hnp => by
                  rw [bindAll_get?_not_mem (hdisjE z hz hnp)]; exact hokE z hz hnp
                cases hc : e₁.charged with
                | true => simp only [↓reduceIte]; exact .timeout
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hw := lookupJ_weight j' h1
                  have hwa := e₁.jweight_after (r₁ ++ eT :: J₀)
                  rw [jentry_after_append] at hwa
                  exact ih e₁.body _ _ _ J₀
                    (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hnbE hchkE hokJ hafter
              · simp only [hlen, ↓reduceIte]; exact .stuck
      | case s alts d =>
        obtain ⟨hnbA, hnbD⟩ := tailArgsNotBound_case hnb
        simp only [checkTailJmps, Bool.and_eq_true] at hchk
        simp only [rewriteTailJmps]; rw [eval_case, eval_case]
        cases ρ.get? s with
        | none => exact .stuck
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor Q.known with
          | none => exact .stuck
          | some pair =>
            have hAlts : ∀ (as' : List Alt),
                (∀ a ∈ as', tailArgsNotBound ps tas a.body = true) →
                checkTailJmpsAlts j ps.length as' = true →
                Code.altsSize as' + Code.optSize d + jweight (inner₁ ++ eT :: J₀) ≤ m →
                Result.Refines Eq (evalAlts Q 0 ρ (inner₁ ++ eT :: J₀) pair.1 as' d)
                  (evalAlts Q 0 ρ (inner₂ ++ J₀) pair.1
                    (rewriteTailJmpsAlts j ps g tas as') (rewriteTailJmpsOpt j ps g tas d)) := by
              intro as'; induction as' with
              | nil =>
                intro _ _ hsz
                simp only [rewriteTailJmpsAlts]; rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => exact .stuck
                | some dc =>
                  simp only [rewriteTailJmpsOpt]
                  exact ih dc ρ inner₁ inner₂ J₀ (by simp [Code.optSize] at hsz; omega)
                    (hnbD dc rfl) hchk.2 hok hJ
              | cons a rest ihR =>
                intro hna hca hsz
                cases a with
                | mk ak ab =>
                  simp only [checkTailJmpsAlts, Bool.and_eq_true] at hca
                  simp only [rewriteTailJmpsAlts]; rw [evalAlts_cons, evalAlts_cons]
                  split
                  · exact ih ab ρ inner₁ inner₂ J₀ (by simp [Code.altsSize] at hsz; omega)
                      (hna _ List.mem_cons_self) hca.1 hok hJ
                  · exact ihR (fun x hx => hna x (List.mem_cons_of_mem _ hx)) hca.2
                      (by simp [Code.altsSize] at hsz; omega)
            exact hAlts alts hnbA hchk.1 (by simp [Code.size] at hm; omega)
      | ret a => simp only [rewriteTailJmps]; rw [eval_ret, eval_ret]; exact Result.Refines.refl fun _ => rfl
      | tcall h as => simp only [rewriteTailJmps]; rw [eval_tcall, eval_tcall]; exact Result.Refines.refl fun _ => rfl
      | trap => simp only [rewriteTailJmps]; rw [eval_trap, eval_trap]; exact .trap
  | succ k0 ihk =>
    intro m; induction m with
    | zero => intro c _ _ _ _ hm; cases c <;> simp [Code.size] at hm
    | succ m ih =>
      intro c ρ inner₁ inner₂ J₀ hm hnb hchk hok hJ
      cases c with
      | bind x r body =>
        have hSz : body.size + jweight (inner₁ ++ eT :: J₀) ≤ m := by simp [Code.size] at hm; omega
        obtain ⟨hneZ, hnbK⟩ := tailArgsNotBound_bind hnb
        simp only [checkTailJmps] at hchk
        have hok' : ∀ v, EnvTailOk ρ₀ ps tas (ρ.insert x v) := fun v z hz hnp => by
          rw [Src.NatMap.get?_insert_ne ρ v (hneZ z hz hnp).symm]; exact hok z hz hnp
        cases r with
        | call f as =>
          simp only [rewriteTailJmps]; rw [eval_bindCall, eval_bindCall]
          cases evalArgs ρ as with
          | none => exact .stuck
          | some ws =>
            simp only [Result.ofOption, Result.bind_ok]
            cases evalCall Q (k0 + 1) f ws with
            | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
            | timeout => exact .timeout
            | resource r => exact .resource r
            | trap => exact .trap
            | stuck => exact .stuck
        | arg a =>
          simp only [rewriteTailJmps]; rw [eval_bind_arg, eval_bind_arg]
          cases evalRhs Q ρ (.arg a) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
        | ctor ci as =>
          simp only [rewriteTailJmps]; rw [eval_bind_ctor, eval_bind_ctor]
          cases evalRhs Q ρ (.ctor ci as) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
        | proj y ck i =>
          simp only [rewriteTailJmps]; rw [eval_bind_proj, eval_bind_proj]
          cases evalRhs Q ρ (.proj y ck i) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
        | prim op as =>
          simp only [rewriteTailJmps]; rw [eval_bind_prim, eval_bind_prim]
          cases evalRhs Q ρ (.prim op as) with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) inner₁ inner₂ J₀ hSz hnbK hchk (hok' v) hJ
          | timeout => exact .timeout
          | resource r => exact .resource r
          | trap => exact .trap
          | stuck => exact .stuck
      | jp j' ps' rec b body =>
        obtain ⟨hdisj, hnbB, hnbK⟩ := tailArgsNotBound_jp hnb
        simp only [checkTailJmps, Bool.and_eq_true, bne_iff_ne] at hchk
        obtain ⟨⟨hneJ, hchkB⟩, hchkK⟩ := hchk
        simp only [rewriteTailJmps]; rw [eval_jp, eval_jp]
        have he : JEntryTail j ρ₀ ps g tas
            { id := j', charged := false, env := ρ, params := ps', body := b, isRec := rec }
            { id := j', charged := false, env := ρ, params := ps',
              body := rewriteTailJmps j ps g tas b, isRec := rec } :=
          ⟨hneJ, rfl, rfl, rfl, rfl, rfl, hnbB, hchkB, hok, hdisj, rfl⟩
        exact ih body ρ (_ :: inner₁) (_ :: inner₂) J₀
          (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hnbK hchkK hok (.cons he hJ)
      | jmp j' as =>
        simp only [rewriteTailJmps]
        by_cases hj : j' = j
        · subst hj
          simp only [beq_self_eq_true, ↓reduceIte]
          simp only [checkTailJmps, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
          rw [eval_jmp, eval_tcall, lookupJ_tail_hit eT rfl J₀ hJ]
          cases hev : evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            have hlen : vs.length = ps.length := (evalArgs_length hev).trans hchk
            simp only [Result.ofOption, Result.bind_ok, jumpTo, eT, hlen, ↓reduceIte,
              Bool.false_eq_true, eval_tcall, substTailArgs_eval hdist hev hlen hok]
            exact Result.Refines.refl fun _ => rfl
        · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte]
          rw [eval_jmp, eval_jmp]
          rcases lookupJ_tail_ne hj eT rfl J₀ hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
          · rw [h1, h2]; exact Result.Refines.refl fun _ => rfl
          · rw [h1, h2]
            cases evalArgs ρ as with
            | none => exact .stuck
            | some ws =>
              simp only [Result.ofOption, Result.bind_ok, jumpTo]
              have hafter := he.after hrest
              obtain ⟨_, _, hchg, henv, hps, _, hnbE, hchkE, hokE, hdisjE, hbodyE⟩ := he
              rw [hchg, henv, hps, hbodyE, jentry_after_append, jentry_after_append]
              by_cases hlen : ws.length = e₁.params.length
              · simp only [hlen, ↓reduceIte]
                have hokJ : EnvTailOk ρ₀ ps tas (bindAll e₁.env e₁.params ws) := fun z hz hnp => by
                  rw [bindAll_get?_not_mem (hdisjE z hz hnp)]; exact hokE z hz hnp
                cases hc : e₁.charged with
                | true =>
                  simp only [↓reduceIte, Sem.later_succ]
                  exact ihk _ e₁.body _ _ _ J₀ (Nat.le_refl _) hnbE hchkE hokJ hafter
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hw := lookupJ_weight j' h1
                  have hwa := e₁.jweight_after (r₁ ++ eT :: J₀)
                  rw [jentry_after_append] at hwa
                  exact ih e₁.body _ _ _ J₀
                    (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hnbE hchkE hokJ hafter
              · simp only [hlen, ↓reduceIte]; exact .stuck
      | case s alts d =>
        obtain ⟨hnbA, hnbD⟩ := tailArgsNotBound_case hnb
        simp only [checkTailJmps, Bool.and_eq_true] at hchk
        simp only [rewriteTailJmps]; rw [eval_case, eval_case]
        cases ρ.get? s with
        | none => exact .stuck
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor Q.known with
          | none => exact .stuck
          | some pair =>
            have hAlts : ∀ (as' : List Alt),
                (∀ a ∈ as', tailArgsNotBound ps tas a.body = true) →
                checkTailJmpsAlts j ps.length as' = true →
                Code.altsSize as' + Code.optSize d + jweight (inner₁ ++ eT :: J₀) ≤ m →
                Result.Refines Eq (evalAlts Q (k0 + 1) ρ (inner₁ ++ eT :: J₀) pair.1 as' d)
                  (evalAlts Q (k0 + 1) ρ (inner₂ ++ J₀) pair.1
                    (rewriteTailJmpsAlts j ps g tas as') (rewriteTailJmpsOpt j ps g tas d)) := by
              intro as'; induction as' with
              | nil =>
                intro _ _ hsz
                simp only [rewriteTailJmpsAlts]; rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => exact .stuck
                | some dc =>
                  simp only [rewriteTailJmpsOpt]
                  exact ih dc ρ inner₁ inner₂ J₀ (by simp [Code.optSize] at hsz; omega)
                    (hnbD dc rfl) hchk.2 hok hJ
              | cons a rest ihR =>
                intro hna hca hsz
                cases a with
                | mk ak ab =>
                  simp only [checkTailJmpsAlts, Bool.and_eq_true] at hca
                  simp only [rewriteTailJmpsAlts]; rw [evalAlts_cons, evalAlts_cons]
                  split
                  · exact ih ab ρ inner₁ inner₂ J₀ (by simp [Code.altsSize] at hsz; omega)
                      (hna _ List.mem_cons_self) hca.1 hok hJ
                  · exact ihR (fun x hx => hna x (List.mem_cons_of_mem _ hx)) hca.2
                      (by simp [Code.altsSize] at hsz; omega)
            exact hAlts alts hnbA hchk.1 (by simp [Code.size] at hm; omega)
      | ret a => simp only [rewriteTailJmps]; rw [eval_ret, eval_ret]; exact Result.Refines.refl fun _ => rfl
      | tcall h as => simp only [rewriteTailJmps]; rw [eval_tcall, eval_tcall]; exact Result.Refines.refl fun _ => rfl
      | trap => simp only [rewriteTailJmps]; rw [eval_trap, eval_trap]; exact .trap

private def JEntryFoldTail (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧ e₂.body = foldTailJpCode e₁.body

private theorem JEntryFoldTail.after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryFoldTail e₁ e₂) (hr : Forall2 JEntryFoldTail r₁ r₂) :
    Forall2 JEntryFoldTail (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, hb⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, hb⟩ hr

private theorem lookupJ_foldTail (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 JEntryFoldTail J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryFoldTail e₁ e₂ ∧ Forall2 JEntryFoldTail r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_foldTail j hrest

private theorem eval_foldTailJp_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (foldTailJpProg P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J₁ J₂, Forall2 JEntryFoldTail J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ J₁ c) (eval (foldTailJpProg P) k0 ρ J₂ (foldTailJpCode c))) :
    ∀ m c ρ J₁ J₂, c.size + jweight J₁ ≤ m → Forall2 JEntryFoldTail J₁ J₂ →
      Result.Refines Eq (eval P k ρ J₁ c) (eval (foldTailJpProg P) k ρ J₂ (foldTailJpCode c)) := by
  let Q := foldTailJpProg P
  intro m; induction m with
  | zero => intro c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J₁ J₂ hm hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [foldTailJpCode]; rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hc := hCall g ws
          generalize evalCall P k g ws = r1 at hc
          generalize evalCall Q k g ws = r2 at hc
          cases hc with
          | ok heq => subst heq; simp only [Result.bind_ok]; exact ih body (ρ.insert x _) J₁ J₂ hSz hJ
          | timeout => exact .timeout
          | resource f => exact .resource f
          | trap => exact .trap
          | stuck => exact .stuck
      | arg a =>
        simp only [foldTailJpCode]; rw [eval_bind_arg, eval_bind_arg, evalRhs_foldTailJpProg]
        cases evalRhs P ρ (.arg a) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | ctor ci as =>
        simp only [foldTailJpCode]; rw [eval_bind_ctor, eval_bind_ctor, evalRhs_foldTailJpProg]
        cases evalRhs P ρ (.ctor ci as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | proj y ck i =>
        simp only [foldTailJpCode]; rw [eval_bind_proj, eval_bind_proj, evalRhs_foldTailJpProg]
        cases evalRhs P ρ (.proj y ck i) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | prim op as =>
        simp only [foldTailJpCode]; rw [eval_bind_prim, eval_bind_prim, evalRhs_foldTailJpProg]
        cases evalRhs P ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
    | jp j ps rec b body =>
      have he : JEntryFoldTail
          { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ, params := ps, body := foldTailJpCode b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hbase : Result.Refines Eq
          (eval P k ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J₁) body)
          (eval Q k ρ ({ id := j, charged := false, env := ρ, params := ps, body := foldTailJpCode b, isRec := rec } :: J₂)
            (foldTailJpCode body)) :=
        ih body ρ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) (.cons he hJ)
      simp only [foldTailJpCode]
      cases rec with
      | true => rw [eval_jp, eval_jp]; exact hbase
      | false =>
        cases hb' : foldTailJpCode b with
        | tcall g tas =>
          dsimp only
          by_cases hcond : (allDistinct ps && tailArgsNotBound ps tas (foldTailJpCode body) &&
              checkTailJmps j ps.length (foldTailJpCode body)) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨hdist, hnb⟩, hchk⟩ := hcond
            rw [eval_jp]
            rw [hb'] at hbase
            let eT : JEntry := { id := j, charged := false, env := ρ, params := ps, body := .tcall g tas, isRec := false }
            have hstep2 := eval_rewriteTailJmps Q j ρ ps g tas hdist k
              ((foldTailJpCode body).size + jweight (eT :: J₂))
              (foldTailJpCode body) ρ [] [] J₂ (Nat.le_refl _) hnb hchk (fun _ _ _ => rfl) .nil
            exact refines_eq_trans hbase hstep2
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            rw [eval_jp, eval_jp, ← hb']
            exact hbase
        | bind _ _ _ => dsimp only; rw [eval_jp, eval_jp, ← hb']; exact hbase
        | jp _ _ _ _ _ => dsimp only; rw [eval_jp, eval_jp, ← hb']; exact hbase
        | jmp _ _ => dsimp only; rw [eval_jp, eval_jp, ← hb']; exact hbase
        | case _ _ _ => dsimp only; rw [eval_jp, eval_jp, ← hb']; exact hbase
        | ret _ => dsimp only; rw [eval_jp, eval_jp, ← hb']; exact hbase
        | trap => dsimp only; rw [eval_jp, eval_jp, ← hb']; exact hbase
    | jmp j as =>
      simp only [foldTailJpCode]; rw [eval_jmp, eval_jmp]
      rcases lookupJ_foldTail j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          have hafter := he.after hrest
          obtain ⟨_, hchg, henv, hps, _, hbody⟩ := he
          rw [hchg, henv, hps, hbody]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e₁.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => exact .timeout
              | succ k0 => simp only [Sem.later_succ]; exact hSmall k0 rfl e₁.body _ _ _ hafter
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := lookupJ_weight j h1
              have hwa := e₁.jweight_after r₁
              exact ih e₁.body _ _ _ (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hafter
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [foldTailJpCode]; rw [eval_case, eval_case, foldTailJpProg_known]
      cases ρ.get? s with
      | none => exact .stuck
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor P.known with
        | none => exact .stuck
        | some pair =>
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ J₁ pair.1 as' d)
                (evalAlts Q k ρ J₂ pair.1 (foldTailJpAlts as') (foldTailJpOpt d)) := by
            intro as'; induction as' with
            | nil =>
              intro hsz; simp only [foldTailJpAlts]; rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [foldTailJpOpt]
                exact ih dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons a rest ihR =>
              intro hsz
              cases a with
              | mk ak ab =>
                simp only [foldTailJpAlts]; rw [evalAlts_cons, evalAlts_cons]
                split
                · exact ih ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                · exact ihR (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [foldTailJpCode]; rw [eval_ret, eval_ret]; exact Result.Refines.refl fun _ => rfl
    | tcall g as =>
      simp only [foldTailJpCode]; rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws => exact hCall g ws
    | trap => simp only [foldTailJpCode]; rw [eval_trap, eval_trap]; exact .trap

private theorem foldTailJpProg_ind (P : Program) :
    ∀ k, (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (foldTailJpProg P) k g vs)) ∧
      (∀ c ρ J₁ J₂, Forall2 JEntryFoldTail J₁ J₂ →
        Result.Refines Eq (eval P k ρ J₁ c) (eval (foldTailJpProg P) k ρ J₂ (foldTailJpCode c))) := by
  intro k; induction k with
  | zero =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (foldTailJpProg P) 0 g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, foldTailJpProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, foldTailJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c ρ J₁ J₂ hJ =>
      eval_foldTailJp_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁)
        c ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs) (evalCall (foldTailJpProg P) (k0 + 1) g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, foldTailJpProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, foldTailJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]; exact ih.2 fd.body _ [] [] .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c ρ J₁ J₂ hJ =>
      eval_foldTailJp_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩

theorem foldTailJpProg_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (foldTailJpProg P) k f vs) where
  forward k _ := ⟨k, (foldTailJpProg_ind P k).1 f vs⟩
  timeout k h := by
    have hr := (foldTailJpProg_ind P k).1 f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem foldTailJpProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (foldTailJpProg P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (foldTailJpProg P) (r, ns))
  unfold firRun; rw [foldTailJpProg_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [foldTailJpProg_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, foldTailJpFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact foldTailJpProg_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (foldTailJpProg_call_sim P f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

/-! ## Stage 2: Exact-clock soundness of `dropDeadProg` -/

private theorem contains_leaf (x : Var) : (Src.NatMap.leaf : Src.NatSet).contains x = false := rfl

private theorem contains_insert (s : Src.NatSet) (y x : Var) :
    (s.insert y).contains x = ((y == x) || s.contains x) := by
  unfold Src.NatSet.insert Src.NatMap.contains
  by_cases h : x = y
  · subst h; rw [Src.NatMap.get?_insert_self]; simp
  · rw [Src.NatMap.get?_insert_ne _ _ h]; simp [Ne.symm h]

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (x : Nat) :
    (m.erase x).get? x = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {x y : Nat}
    (hne : y ≠ x) : (m.erase x).get? y = m.get? y := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp [hne]

private theorem contains_erase (s : Src.NatSet) (y x : Var) :
    (s.erase y).contains x = ((y != x) && s.contains x) := by
  unfold Src.NatMap.contains
  by_cases h : x = y
  · subst h; rw [nm_get?_erase_self]; simp
  · rw [nm_get?_erase_ne h]; simp [Ne.symm h]

private theorem contains_unionSet :
    ∀ (s1 s2 : Src.NatSet) (x : Var), (unionSet s1 s2).contains x = (s1.contains x || s2.contains x)
  | .leaf, s2, x => by simp [unionSet, Src.NatMap.contains, Src.NatMap.get?]
  | .node _ _ _, .leaf, x => by simp [unionSet, Src.NatMap.contains, Src.NatMap.get?]
  | .node v1 z1 o1, .node v2 z2 o2, x => by
    simp only [unionSet, Src.NatMap.contains, Src.NatMap.get?]
    split
    · cases v1 <;> cases v2 <;> rfl
    · split
      · exact contains_unionSet z1 z2 (x / 2)
      · exact contains_unionSet o1 o2 (x / 2)

private theorem contains_addArgSet (s : Src.NatSet) (a : Arg) (x : Var) :
    (addArgSet s a).contains x = (argHas x a || s.contains x) := by
  cases a with
  | var y => exact contains_insert s y x
  | lit _ | erased => rfl

private theorem contains_addArgsSet (s : Src.NatSet) :
    ∀ (as : List Arg) (x : Var), (addArgsSet s as).contains x = (argsHas x as || s.contains x)
  | [], _ => rfl
  | a :: rest, x => by
    simp only [addArgsSet, argsHas, contains_addArgSet, contains_addArgsSet s rest x, Bool.or_assoc]

private theorem contains_addRhsSet (s : Src.NatSet) (r : Rhs) (x : Var) :
    (addRhsSet s r).contains x = (rhsHas x r || s.contains x) := by
  cases r with
  | arg a => exact contains_addArgSet s a x
  | ctor _ as | call _ as | prim _ as => exact contains_addArgsSet s as x
  | proj y _ _ => exact contains_insert s y x

private theorem contains_eraseAllSet :
    ∀ (ps : List Var) (s : Src.NatSet) (x : Var),
      (eraseAllSet s ps).contains x = (!ps.contains x && s.contains x)
  | [], s, x => by simp [eraseAllSet]
  | p :: ps, s, x => by
    simp only [eraseAllSet, List.contains_cons, contains_eraseAllSet ps (s.erase p) x, contains_erase]
    by_cases hxp : x = p
    · subst hxp; simp
    · have hp : (p == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
      have hx : (x == p) = false := beq_eq_false_iff_ne.mpr hxp
      have hne : (p != x) = true := by simp [bne, hp]
      simp [hx, hne]

mutual
private theorem dropDeadPureFV_fv :
    ∀ (c : Code) (x : Var), (dropDeadPureFV c).2.contains x = freeInCode x (dropDeadPureFV c).1
  | .bind y r k, x => by
    have ih := dropDeadPureFV_fv k x
    cases r with
    | ctor ci as =>
      simp only [dropDeadPureFV]
      cases hk : dropDeadPureFV k with
      | mk k' fv =>
        rw [hk] at ih
        by_cases hmem : fv.contains y = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, freeInCode, rhsHas,
            contains_addArgsSet, contains_erase, ih]
        · have hmf : fv.contains y = false := Bool.eq_false_iff.mpr hmem
          simp only [hmf, Bool.not_false, ↓reduceIte, ih]
    | arg a =>
      simp only [dropDeadPureFV]
      cases hk : dropDeadPureFV k with
      | mk k' fv =>
        rw [hk] at ih
        by_cases hmem : fv.contains y = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, freeInCode, rhsHas,
            contains_addArgSet, contains_erase, ih]
        · have hmf : fv.contains y = false := Bool.eq_false_iff.mpr hmem
          simp only [hmf, Bool.not_false, ↓reduceIte, ih]
    | proj z ck i =>
      simp only [dropDeadPureFV]
      cases hk : dropDeadPureFV k with
      | mk k' fv =>
        rw [hk] at ih
        by_cases hmem : fv.contains y = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, freeInCode, rhsHas,
            contains_insert, contains_erase, ih]
        · have hmf : fv.contains y = false := Bool.eq_false_iff.mpr hmem
          simp only [hmf, Bool.not_false, ↓reduceIte, ih]
    | prim op as =>
      simp only [dropDeadPureFV]
      cases hk : dropDeadPureFV k with
      | mk k' fv =>
        rw [hk] at ih
        simp only [freeInCode, contains_addRhsSet, contains_erase, ih]
    | call g as =>
      simp only [dropDeadPureFV]
      cases hk : dropDeadPureFV k with
      | mk k' fv =>
        rw [hk] at ih
        simp only [freeInCode, contains_addRhsSet, contains_erase, ih]
  | .jp j ps rec b k, x => by
    have ihb := dropDeadPureFV_fv b x
    have ihk := dropDeadPureFV_fv k x
    simp only [dropDeadPureFV]
    cases hb : dropDeadPureFV b with
    | mk b' bfv =>
      cases hk : dropDeadPureFV k with
      | mk k' kfv =>
        rw [hb] at ihb; rw [hk] at ihk
        simp only [freeInCode, contains_unionSet, contains_eraseAllSet, ihb, ihk]
  | .jmp _ as, x => by simp [dropDeadPureFV, freeInCode, contains_addArgsSet, contains_leaf]
  | .case s alts d, x => by
    have iha := dropDeadPureAltsFV_fv alts x
    have ihd := dropDeadPureOptFV_fv d x
    simp only [dropDeadPureFV]
    cases ha : dropDeadPureAltsFV alts with
    | mk alts' afv =>
      cases hd : dropDeadPureOptFV d with
      | mk d' dfv =>
        rw [ha] at iha; rw [hd] at ihd
        simp only [freeInCode, contains_insert, contains_unionSet, iha, ihd, Bool.or_assoc]
  | .ret a, x => by simp [dropDeadPureFV, freeInCode, contains_addArgSet, contains_leaf]
  | .tcall _ as, x => by simp [dropDeadPureFV, freeInCode, contains_addArgsSet, contains_leaf]
  | .trap, _ => rfl

private theorem dropDeadPureAltsFV_fv :
    ∀ (alts : List Alt) (x : Var),
      (dropDeadPureAltsFV alts).2.contains x = freeInAlts x (dropDeadPureAltsFV alts).1
  | [], _ => rfl
  | .mk ak ab :: rest, x => by
    have ihb := dropDeadPureFV_fv ab x
    have ihr := dropDeadPureAltsFV_fv rest x
    simp only [dropDeadPureAltsFV]
    cases hb : dropDeadPureFV ab with
    | mk ab' bfv =>
      cases hr : dropDeadPureAltsFV rest with
      | mk rest' rfv =>
        rw [hb] at ihb; rw [hr] at ihr
        simp only [freeInAlts, contains_unionSet, ihb, ihr]

private theorem dropDeadPureOptFV_fv :
    ∀ (d : Option Code) (x : Var),
      (dropDeadPureOptFV d).2.contains x = freeInOpt x (dropDeadPureOptFV d).1
  | none, _ => rfl
  | some c, x => by
    have ih := dropDeadPureFV_fv c x
    simp only [dropDeadPureOptFV]
    cases hc : dropDeadPureFV c with
    | mk c' cfv => rw [hc] at ih; exact ih
end

private def JEntryDrop (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧ e₂.body = (dropDeadPureFV e₁.body).1

private theorem JEntryDrop.after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryDrop e₁ e₂) (hr : Forall2 JEntryDrop r₁ r₂) :
    Forall2 JEntryDrop (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, hb⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, hb⟩ hr

private theorem lookupJ_drop (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 JEntryDrop J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryDrop e₁ e₂ ∧ Forall2 JEntryDrop r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_drop j hrest

private theorem evalRhs_pure_cases (P : Program) (ρ : Env) (r : Rhs)
    (hpure : (∃ ci as, r = .ctor ci as) ∨ (∃ a, r = .arg a) ∨ (∃ y ck i, r = .proj y ck i)) :
    evalRhs P ρ r = .stuck ∨ ∃ v, evalRhs P ρ r = .ok v := by
  rcases hpure with ⟨ci, as, rfl⟩ | ⟨a, rfl⟩ | ⟨y, ck, i, rfl⟩
  · simp only [evalRhs]
    cases hA : evalArgs ρ as with
    | none => exact .inl rfl
    | some vs =>
      by_cases hlen : vs.length = ci.arity
      · simp only [hlen, ↓reduceIte]; exact .inr ⟨_, rfl⟩
      · simp only [hlen, ↓reduceIte]; exact .inl trivial
  · simp only [evalRhs]
    cases hA : a.eval ρ with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  · simp only [evalRhs]
    cases hY : ρ.get? y with
    | none => exact .inl rfl
    | some v =>
      dsimp only
      cases hC : v.asCtor P.known with
      | none => exact .inl rfl
      | some p =>
        dsimp only
        by_cases hck : p.1 = ck
        · simp only [hck, ↓reduceIte]
          cases hF : p.2[i]? with
          | none => exact .inl rfl
          | some w => exact .inr ⟨w, rfl⟩
        · simp only [hck, ↓reduceIte]; exact .inl trivial

private theorem eval_dropDeadPure_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (dropDeadProg P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J₁ J₂, Forall2 JEntryDrop J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ J₁ c) (eval (dropDeadProg P) k0 ρ J₂ (dropDeadPureFV c).1)) :
    ∀ m c ρ J₁ J₂, c.size + jweight J₁ ≤ m → Forall2 JEntryDrop J₁ J₂ →
      Result.Refines Eq (eval P k ρ J₁ c) (eval (dropDeadProg P) k ρ J₂ (dropDeadPureFV c).1) := by
  let Q := dropDeadProg P
  intro m; induction m with
  | zero => intro c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J₁ J₂ hm hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | ctor ci as =>
        simp only [dropDeadPureFV]
        have hfv := dropDeadPureFV_fv body x
        cases hk : dropDeadPureFV body with
        | mk k' fv =>
          rw [hk] at hfv
          rw [eval_bind_ctor]
          rcases evalRhs_pure_cases P ρ (.ctor ci as) (.inl ⟨ci, as, rfl⟩) with hst | ⟨v, hok⟩
          · rw [hst]; exact .stuck
          · rw [hok, Result.bind_ok]
            cases hmem : fv.contains x with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [eval_bind_ctor, evalRhs_dropDeadProg, hok, Result.bind_ok]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep; exact hstep
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep
              have hu : freeInCode x k' = false := by rw [← hfv, hmem]
              rw [eval_insert_not_free hu] at hstep
              exact hstep
      | arg a =>
        simp only [dropDeadPureFV]
        have hfv := dropDeadPureFV_fv body x
        cases hk : dropDeadPureFV body with
        | mk k' fv =>
          rw [hk] at hfv
          rw [eval_bind_arg]
          rcases evalRhs_pure_cases P ρ (.arg a) (.inr (.inl ⟨a, rfl⟩)) with hst | ⟨v, hok⟩
          · rw [hst]; exact .stuck
          · rw [hok, Result.bind_ok]
            cases hmem : fv.contains x with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [eval_bind_arg, evalRhs_dropDeadProg, hok, Result.bind_ok]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep; exact hstep
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep
              have hu : freeInCode x k' = false := by rw [← hfv, hmem]
              rw [eval_insert_not_free hu] at hstep
              exact hstep
      | proj y ck i =>
        simp only [dropDeadPureFV]
        have hfv := dropDeadPureFV_fv body x
        cases hk : dropDeadPureFV body with
        | mk k' fv =>
          rw [hk] at hfv
          rw [eval_bind_proj]
          rcases evalRhs_pure_cases P ρ (.proj y ck i) (.inr (.inr ⟨y, ck, i, rfl⟩)) with hst | ⟨v, hok⟩
          · rw [hst]; exact .stuck
          · rw [hok, Result.bind_ok]
            cases hmem : fv.contains x with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [eval_bind_proj, evalRhs_dropDeadProg, hok, Result.bind_ok]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep; exact hstep
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep
              have hu : freeInCode x k' = false := by rw [← hfv, hmem]
              rw [eval_insert_not_free hu] at hstep
              exact hstep
      | call g as =>
        simp only [dropDeadPureFV]
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hc := hCall g ws
          generalize evalCall P k g ws = r1 at hc
          generalize evalCall Q k g ws = r2 at hc
          cases hc with
          | ok heq => subst heq; simp only [Result.bind_ok]; exact ih body (ρ.insert x _) J₁ J₂ hSz hJ
          | timeout => exact .timeout
          | resource f => exact .resource f
          | trap => exact .trap
          | stuck => exact .stuck
      | prim op as =>
        simp only [dropDeadPureFV]; rw [eval_bind_prim, eval_bind_prim, evalRhs_dropDeadProg]
        cases evalRhs P ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
    | jp j ps rec b body =>
      simp only [dropDeadPureFV]; rw [eval_jp, eval_jp]
      have he : JEntryDrop
          { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ, params := ps, body := (dropDeadPureFV b).1, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ih body ρ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) (.cons he hJ)
    | jmp j as =>
      simp only [dropDeadPureFV]; rw [eval_jmp, eval_jmp]
      rcases lookupJ_drop j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          have hafter := he.after hrest
          obtain ⟨_, hchg, henv, hps, _, hbody⟩ := he
          rw [hchg, henv, hps, hbody]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e₁.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => exact .timeout
              | succ k0 => simp only [Sem.later_succ]; exact hSmall k0 rfl e₁.body _ _ _ hafter
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := lookupJ_weight j h1
              have hwa := e₁.jweight_after r₁
              exact ih e₁.body _ _ _ (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hafter
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [dropDeadPureFV]; rw [eval_case, eval_case, dropDeadProg_known]
      cases ρ.get? s with
      | none => exact .stuck
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor P.known with
        | none => exact .stuck
        | some pair =>
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ J₁ pair.1 as' d)
                (evalAlts Q k ρ J₂ pair.1 (dropDeadPureAltsFV as').1 (dropDeadPureOptFV d).1) := by
            intro as'; induction as' with
            | nil =>
              intro hsz; simp only [dropDeadPureAltsFV]; rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [dropDeadPureOptFV]
                exact ih dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons a rest ihR =>
              intro hsz
              cases a with
              | mk ak ab =>
                simp only [dropDeadPureAltsFV]; rw [evalAlts_cons, evalAlts_cons]
                split
                · exact ih ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                · exact ihR (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [dropDeadPureFV]; rw [eval_ret, eval_ret]; exact Result.Refines.refl fun _ => rfl
    | tcall g as =>
      simp only [dropDeadPureFV]; rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws => exact hCall g ws
    | trap => simp only [dropDeadPureFV]; rw [eval_trap, eval_trap]; exact .trap

private theorem dropDeadProg_ind (P : Program) :
    ∀ k, (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (dropDeadProg P) k g vs)) ∧
      (∀ c ρ J₁ J₂, Forall2 JEntryDrop J₁ J₂ →
        Result.Refines Eq (eval P k ρ J₁ c) (eval (dropDeadProg P) k ρ J₂ (dropDeadPureFV c).1)) := by
  intro k; induction k with
  | zero =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (dropDeadProg P) 0 g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, dropDeadProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, dropDeadFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c ρ J₁ J₂ hJ =>
      eval_dropDeadPure_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁)
        c ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs) (evalCall (dropDeadProg P) (k0 + 1) g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, dropDeadProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, dropDeadFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]; exact ih.2 fd.body _ [] [] .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c ρ J₁ J₂ hJ =>
      eval_dropDeadPure_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩

theorem dropDeadProg_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (dropDeadProg P) k f vs) where
  forward k _ := ⟨k, (dropDeadProg_ind P k).1 f vs⟩
  timeout k h := by
    have hr := (dropDeadProg_ind P k).1 f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem dropDeadProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (dropDeadProg P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (dropDeadProg P) (r, ns))
  unfold firRun; rw [dropDeadProg_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [dropDeadProg_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, dropDeadFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact dropDeadProg_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (dropDeadProg_call_sim P f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

/-! ## Combined simulation for `CtorFold.run` -/

theorem run_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) :=
  let P1 := foldProg P
  let P2 := foldTailJpProg P1
  let P3 := UnpackProjJp.run P2
  let P4 := foldProg P3
  let s12 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P2 k f vs) :=
    (Sim.comp (Fir.run_mono P2 f vs) (foldProg_call_sim P f vs)
      (foldTailJpProg_call_sim P1 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  let s13 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P3 k f vs) :=
    (Sim.comp (Fir.run_mono P3 f vs) s12
      (UnpackProjJp.run_call_sim P2 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  let s14 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P4 k f vs) :=
    (Sim.comp (Fir.run_mono P4 f vs) s13
      (foldProg_call_sim P3 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  (Sim.comp (Fir.run_mono (run P) f vs) s14
    (dropDeadProg_call_sim P4 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) :=
  let P1 := foldProg P
  let P2 := foldTailJpProg P1
  let P3 := UnpackProjJp.run P2
  let P4 := foldProg P3
  let s12 : Sim Eq id (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (foldProg_sim P i)
      (foldTailJpProg_sim P1 i)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  let s13 : Sim Eq id (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12
      (UnpackProjJp.run_sim P2 i)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  let s14 : Sim Eq id (firRun P i) (firRun P4 i) :=
    (Sim.comp (Lang.mono P4 i) s13
      (foldProg_sim P3 i)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  (Sim.comp (Lang.mono (run P) i) s14
    (dropDeadProg_sim P4 i)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.CtorFold
