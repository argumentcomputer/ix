import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Own.Plain.Proof.UnboxProd
import IxCC.Own.Plain.Proof.SpecInline
import IxCC.Own.Plain.Proof.NatDemand
import IxCC.Own.Plain.Proof.AlphaRename

/-! # Combined soundness proof for `IxCC.Own.Plain.FirOpt` -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir
open IxCC.Sem (Result Sim Lang Forall2)

/-! ## Soundness of `unTailBorrow` (`Sim Eq id`) -/

private theorem unTailBorrow_size (P : Program) : (unTailBorrow P).size = P.size := rfl
private theorem unTailBorrow_exports (P : Program) : (unTailBorrow P).exports = P.exports := rfl
private theorem unTailBorrow_ctors (P : Program) : (unTailBorrow P).ctors = P.ctors := rfl
private theorem unTailBorrow_known (P : Program) : (unTailBorrow P).known = P.known := rfl

private theorem evalRhs_unTailBorrow (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (unTailBorrow P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private def JEntryUT (pred : FunId → List Arg → Bool) (fresh : Var) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧
  e₁.charged = e₂.charged ∧
  e₁.env = e₂.env ∧
  e₁.params = e₂.params ∧
  e₂.body = unTailCode pred fresh e₁.body ∧
  e₁.isRec = e₂.isRec

private theorem JEntryUT.after {pred : FunId → List Arg → Bool} {fresh : Var}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryUT pred fresh e₁ e₂) (hr : Forall2 (JEntryUT pred fresh) r₁ r₂) :
    Forall2 (JEntryUT pred fresh) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hp, hb, hrec⟩ := he
  unfold JEntry.after; rw [← hrec]
  split
  · exact .cons ⟨hid, rfl, henv, hp, hb, rfl⟩ hr
  · exact hr

private theorem lookupJ_UT {pred : FunId → List Arg → Bool} {fresh : Var} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JEntryUT pred fresh) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂,
        lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryUT pred fresh e₁ e₂ ∧ Forall2 (JEntryUT pred fresh) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, ← he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_UT j hrest

private theorem unTailBorrow_fun? (P : Program) (f : FunId) :
    ∃ pred fresh, (unTailBorrow P).fun? f =
      (P.fun? f).map (fun fd => { fd with body := unTailCode pred fresh fd.body }) := by
  unfold unTailBorrow Fir.Program.fun?
  dsimp only
  rw [CafHoist.mapWithKeyAux_get? _ P.funs 0 1 f]
  simp only [Nat.zero_add, Nat.one_mul]
  cases h : P.funs.get? f with
  | none => exact ⟨fun _ _ => false, 0, rfl⟩
  | some fd => exact ⟨_, _, rfl⟩

mutual
private theorem eval_unTailCode_eq (P : Program) (k : Nat) (pred : FunId → List Arg → Bool)
    (fresh : Var) (ρ : Env) {J₁ J₂ : List JEntry} (c : Code)
    (hJ : Forall2 (JEntryUT pred fresh) J₁ J₂) :
    eval (unTailBorrow P) k ρ J₂ (unTailCode pred fresh c) = eval P k ρ J₁ c := by
  cases c with
  | bind x r body =>
    cases r with
    | call g as =>
      simp only [unTailCode]
      rw [eval_bindCall, eval_bindCall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        rw [evalCall_unTailBorrow_eq P k g vs]
        cases evalCall P k g vs with
        | ok v =>
          simp only [Result.bind_ok]
          exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
        | timeout | resource _ | trap | stuck => rfl
    | arg a =>
      simp only [unTailCode]; rw [eval_bind_arg, eval_bind_arg, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.arg a) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
    | ctor ci as =>
      simp only [unTailCode]; rw [eval_bind_ctor, eval_bind_ctor, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.ctor ci as) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
    | proj z ci i =>
      simp only [unTailCode]; rw [eval_bind_proj, eval_bind_proj, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.proj z ci i) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
    | prim op as =>
      simp only [unTailCode]; rw [eval_bind_prim, eval_bind_prim, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.prim op as) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
  | jp j ps rec b body =>
    simp only [unTailCode]; rw [eval_jp, eval_jp]
    exact eval_unTailCode_eq P k pred fresh ρ body
      (.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hJ)
  | jmp j as =>
    simp only [unTailCode]; rw [eval_jmp, eval_jmp]
    rcases lookupJ_UT j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Result.ofOption, Result.bind_ok]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        obtain ⟨hid, hch, henv, hps, hbd, hrec⟩ := he
        simp only [Result.bind_ok, jumpTo, ← hps, ← hch, ← henv, hbd]
        by_cases hlen : vs.length = e₁.params.length
        · simp only [hlen, ↓reduceIte]
          cases hch1 : e₁.charged with
          | true =>
            cases k with
            | zero => rfl
            | succ k' =>
              simp only [Sem.later_succ]
              exact eval_unTailCode_eq P k' pred fresh (bindAll e₁.env e₁.params vs) e₁.body
                (JEntryUT.after ⟨hid, hch, henv, hps, hbd, hrec⟩ hr)
          | false =>
            exact eval_unTailCode_eq P k pred fresh (bindAll e₁.env e₁.params vs) e₁.body
              (JEntryUT.after ⟨hid, hch, henv, hps, hbd, hrec⟩ hr)
        · simp only [hlen, ↓reduceIte]
  | case s alts d =>
    simp only [unTailCode]; rw [eval_case, eval_case]
    cases ρ.get? s with
    | none => rfl
    | some v =>
      simp only [Result.ofOption, Result.bind_ok, unTailBorrow_known]
      cases v.asCtor P.known with
      | none => rfl
      | some p => exact evalAlts_unTailCode_eq P k pred fresh ρ p.1 alts d hJ
  | ret a => simp only [unTailCode]; rw [eval_ret, eval_ret]
  | tcall g as =>
    simp only [unTailCode]
    by_cases h : pred g as = true
    · simp only [h, ↓reduceIte]
      rw [eval_bindCall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        rw [evalCall_unTailBorrow_eq P k g vs]
        cases evalCall P k g vs with
        | ok v =>
          simp only [Result.bind_ok, eval_ret, Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
        | timeout | resource _ | trap | stuck => rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs => exact evalCall_unTailBorrow_eq P k g vs
  | trap => simp only [unTailCode]; rw [eval_trap, eval_trap]
termination_by (k, c.size + jweight J₁, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [Code.size]; omega)
    | (apply Prod.Lex.left; simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (apply Prod.Lex.left
       have _hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at _hw
       simp only [Code.size]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left
       have _hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at _hw
       simp only [Code.size]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

private theorem evalAlts_unTailCode_eq (P : Program) (k : Nat) (pred : FunId → List Arg → Bool)
    (fresh : Var) (ρ : Env) {J₁ J₂ : List JEntry} (key : Key.CtorKey)
    (alts : List Alt) (d : Option Code)
    (hJ : Forall2 (JEntryUT pred fresh) J₁ J₂) :
    evalAlts (unTailBorrow P) k ρ J₂ key (unTailAlts pred fresh alts) (unTailOpt pred fresh d) =
      evalAlts P k ρ J₁ key alts d := by
  cases alts with
  | nil =>
    simp only [unTailAlts]; rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => rfl
    | some c => simp only [unTailOpt]; exact eval_unTailCode_eq P k pred fresh ρ c hJ
  | cons a rest =>
    cases a with
    | mk ak ab =>
      simp only [unTailAlts]; rw [evalAlts_cons, evalAlts_cons]
      split
      · exact eval_unTailCode_eq P k pred fresh ρ ab hJ
      · exact evalAlts_unTailCode_eq P k pred fresh ρ key rest d hJ
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J₁ + 1, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.altsSize, Code.optSize]
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := Code.size_pos ab; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; have := Code.size_pos ab; omega)

private theorem evalCall_unTailBorrow_eq (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (unTailBorrow P) k f vs = evalCall P k f vs := by
  rw [evalCall_eq, evalCall_eq]
  obtain ⟨pred, fresh, hfun⟩ := unTailBorrow_fun? P f
  rw [hfun]
  cases P.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ↓reduceIte]
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [Sem.later_succ]
        exact eval_unTailCode_eq P k' pred fresh (bindAll .leaf (fd.params.map (·.1)) vs) fd.body .nil
    · simp only [hlen, ↓reduceIte]
termination_by (k, 0, 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left; omega
end

private theorem unTailBorrow_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (unTailBorrow P) k f vs) where
  forward k _ := ⟨k, by
    change Result.Refines Eq (evalCall P k f vs) (evalCall (unTailBorrow P) k f vs)
    rw [evalCall_unTailBorrow_eq]
    exact Result.Refines.refl (fun _ => rfl)⟩
  timeout k h := by
    left
    change evalCall P k f vs = .timeout at h
    change evalCall (unTailBorrow P) k f vs = .timeout
    rw [evalCall_unTailBorrow_eq]; exact h

theorem unTailBorrow_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (unTailBorrow P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (unTailBorrow P) (r, ns))
  unfold firRun
  rw [unTailBorrow_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    obtain ⟨pred, fresh, hfun⟩ := unTailBorrow_fun? P f
    simp only [hfun]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact unTailBorrow_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (unTailBorrow_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

/-! ## Shared `NatMap` / `Env` helpers -/

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α}
    (hne : y ≠ x) : (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v hne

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

private theorem nm_map_get? {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact nm_map_get? f z (k / 2)
      · exact nm_map_get? f o (k / 2)

private def EnvEq (ρ₁ ρ₂ : Env) : Prop := ∀ x, ρ₁.get? x = ρ₂.get? x

private theorem envEq_refl (ρ : Env) : EnvEq ρ ρ := fun _ => rfl

private theorem envEq_insert {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) (x : Var) (v : Val) :
    EnvEq (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro y
  by_cases hy : y = x
  · subst hy; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hy, nm_get?_insert_ne hy]; exact h y

private theorem envEq_bindAll {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) :
    ∀ (ps : List Var) (vs : List Val), EnvEq (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], _ => h
  | _ :: _, [] => h
  | p :: ps, v :: vs => envEq_bindAll (envEq_insert h p v) ps vs

private theorem envEq_evalArg {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) (a : Arg) :
    Arg.eval ρ₁ a = Arg.eval ρ₂ a := by
  cases a with
  | var x => exact h x
  | lit _ | erased => rfl

private theorem envEq_evalArgs {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) :
    ∀ (as : List Arg), evalArgs ρ₁ as = evalArgs ρ₂ as
  | [] => rfl
  | a :: as => by simp only [evalArgs, envEq_evalArg h a, envEq_evalArgs h as]

private theorem envEq_evalRhs {P : Program} {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) (r : Rhs) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, envEq_evalArg h a]
  | ctor ci as => simp only [evalRhs, envEq_evalArgs h as]
  | proj y ck i => simp only [evalRhs, h y]
  | prim op as => simp only [evalRhs, envEq_evalArgs h as]
  | call _ _ => rfl

private theorem bindAll_get?_not_mem :
    ∀ {ps : List Nat} {vs : List Val} {ρ : Env} {y : Nat},
      y ∉ ps → (bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, ρ, y, hnot => by
    simp only [bindAll]
    rw [bindAll_get?_not_mem (fun h => hnot (List.mem_cons_of_mem p h))]
    exact nm_get?_insert_ne (fun h => hnot (h ▸ List.mem_cons_self))

private theorem all_append {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).all p = (xs.all p && ys.all p) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

private theorem allWithKeyAux_get? {α : Type} (p : Nat → α → Bool) :
    ∀ (m : Src.NatMap α) (base stride k : Nat) (a : α),
      allWithKeyAux p base stride m = true →
      m.get? k = some a →
      p (base + stride * k) a = true
  | .leaf, _, _, _, _, _, h => by simp [Src.NatMap.get?] at h
  | .node v z o, base, stride, k, a, hall, hget => by
    simp only [allWithKeyAux, Bool.and_eq_true] at hall
    simp only [Src.NatMap.get?] at hget
    split at hget
    · rename_i hk0
      simp only [beq_iff_eq] at hk0; subst hk0
      rw [hget] at hall
      simpa using hall.1.1
    · split at hget
      · rename_i hk0 hmod
        simp only [beq_iff_eq] at hmod
        have ih := allWithKeyAux_get? p z base (2 * stride) (k / 2) a hall.1.2 hget
        have hkeq : 2 * (k / 2) = k := by omega
        have heq : base + 2 * stride * (k / 2) = base + stride * k := by
          calc base + 2 * stride * (k / 2) = base + stride * (2 * (k / 2)) := by
                rw [Nat.mul_comm 2 stride, Nat.mul_assoc]
            _ = base + stride * k := by rw [hkeq]
        rwa [heq] at ih
      · rename_i hk0 hmod
        simp only [beq_iff_eq] at hmod
        have ih := allWithKeyAux_get? p o (base + stride) (2 * stride) (k / 2) a hall.2 hget
        have hkeq : 2 * (k / 2) + 1 = k := by omega
        have heq : base + stride + 2 * stride * (k / 2) = base + stride * k := by
          calc base + stride + 2 * stride * (k / 2)
              = base + (stride * (2 * (k / 2)) + stride) := by
                  rw [Nat.mul_comm 2 stride, Nat.mul_assoc]; omega
            _ = base + stride * (2 * (k / 2) + 1) := by rw [Nat.mul_succ]
            _ = base + stride * k := by rw [hkeq]
        rwa [heq] at ih

private theorem allCalleesBelow_body {P : Program} (h : allCalleesBelow P = true)
    {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    (directCallees fd.body).all (· < P.size) = true := by
  simp only [allCalleesBelow, Bool.and_eq_true] at h
  have := allWithKeyAux_get? _ P.funs 0 1 f fd h.1 hfd
  simpa using this

private theorem allCalleesBelow_export {P : Program} (h : allCalleesBelow P = true)
    {f : FunId} (hf : f ∈ P.exports) : f < P.size := by
  simp only [allCalleesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 f hf

/-! ## Soundness of `DeadFunStub` (`Sim Eq id`) -/

namespace DeadFunStub

theorem applyStub_size (P : Program) (reach : Src.NatSet) : (applyStub P reach).size = P.size := rfl
theorem applyStub_exports (P : Program) (reach : Src.NatSet) : (applyStub P reach).exports = P.exports := rfl
theorem applyStub_ctors (P : Program) (reach : Src.NatSet) : (applyStub P reach).ctors = P.ctors := rfl
theorem applyStub_known (P : Program) (reach : Src.NatSet) : (applyStub P reach).known = P.known := rfl

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem run_eq_ite (P : Program) :
    let adj : Src.NatMap (List FunId) := P.funs.map fun fd => directCallees fd.body
    let reach := bfsAux adj (P.size * 4 + P.exports.length + 1) .leaf P.exports
    run P = if isReachClosed P reach then applyStub P reach else P := by
  unfold run applyStub; dsimp only
  split <;> rfl

private theorem evalRhs_applyStub (P : Program) (reach : Src.NatSet) (ρ : Env) (r : Rhs) :
    evalRhs (applyStub P reach) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem applyStub_fun?_reach (P : Program) (reach : Src.NatSet) {f : FunId}
    (hr : reach.contains f = true) :
    (applyStub P reach).fun? f = P.fun? f := by
  unfold applyStub Fir.Program.fun?
  dsimp only
  rw [CafHoist.mapWithKeyAux_get? _ P.funs 0 1 f]
  simp only [Nat.zero_add, Nat.one_mul, hr, ↓reduceIte]
  cases P.funs.get? f <;> rfl

private theorem isReachClosed_export {P : Program} {reach : Src.NatSet}
    (hcl : isReachClosed P reach = true) {f : FunId} (hf : f ∈ P.exports) :
    reach.contains f = true := by
  simp only [isReachClosed, Bool.and_eq_true, List.all_eq_true] at hcl
  exact hcl.1 f hf

private theorem isReachClosed_body {P : Program} {reach : Src.NatSet}
    (hcl : isReachClosed P reach = true) {f : FunId}
    (hr : reach.contains f = true) {fd : Fun} (hfd : P.fun? f = some fd) :
    (directCallees fd.body).all (reach.contains ·) = true := by
  simp only [isReachClosed, Bool.and_eq_true] at hcl
  have h := allWithKeyAux_get? _ P.funs 0 1 f fd hcl.2 hfd
  simp only [Nat.zero_add, Nat.one_mul, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  exact h

private def ReachJ (reach : Src.NatSet) (J : List JEntry) : Prop :=
  ∀ e ∈ J, (directCallees e.body).all (reach.contains ·) = true

private theorem reachJ_lookup {reach : Src.NatSet} {J : List JEntry} (hJ : ReachJ reach J)
    (j : JoinId) {e : JEntry} {rest : List JEntry} (hl : lookupJ j J = some (e, rest)) :
    (directCallees e.body).all (reach.contains ·) = true ∧ ReachJ reach (e.after rest) := by
  induction J with
  | nil => simp [lookupJ] at hl
  | cons e0 r ih =>
    simp only [lookupJ] at hl
    by_cases he : e0.id = j
    · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨hJ e0 List.mem_cons_self, fun x hx => ?_⟩
      unfold JEntry.after at hx
      split at hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hJ e0 List.mem_cons_self
        · exact hJ x (List.mem_cons_of_mem _ hx')
      · exact hJ x (List.mem_cons_of_mem _ hx)
    · simp only [he, ↓reduceIte] at hl
      exact ih (fun x hx => hJ x (List.mem_cons_of_mem _ hx)) hl

private theorem eval_applyStub_step (P : Program) (reach : Src.NatSet)
    (hcl : isReachClosed P reach = true) (k : Nat)
    (hCall : ∀ g vs, reach.contains g = true → evalCall (applyStub P reach) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J,
      (directCallees c).all (reach.contains ·) = true → ReachJ reach J →
      eval (applyStub P reach) k0 ρ J c = eval P k0 ρ J c) :
    ∀ m c ρ J, c.size + jweight J ≤ m →
      (directCallees c).all (reach.contains ·) = true → ReachJ reach J →
      eval (applyStub P reach) k ρ J c = eval P k ρ J c := by
  intro m; induction m with
  | zero => intro c _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J hm hc hJ
    cases c with
    | bind x r body =>
      have hbodySz : body.size + jweight J ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [directCallees, List.all_cons, Bool.and_eq_true] at hc
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, hCall g vs hc.1]
          cases evalCall P k g vs with
          | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J hbodySz hc.2 hJ
          | _ => rfl
      | arg a =>
        simp only [directCallees] at hc
        rw [eval_bind_arg, eval_bind_arg, evalRhs_applyStub]
        cases evalRhs P ρ (.arg a) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J hbodySz hc hJ
        | _ => rfl
      | ctor ci as =>
        simp only [directCallees] at hc
        rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applyStub]
        cases evalRhs P ρ (.ctor ci as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J hbodySz hc hJ
        | _ => rfl
      | proj y ck i =>
        simp only [directCallees] at hc
        rw [eval_bind_proj, eval_bind_proj, evalRhs_applyStub]
        cases evalRhs P ρ (.proj y ck i) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J hbodySz hc hJ
        | _ => rfl
      | prim op as =>
        simp only [directCallees] at hc
        rw [eval_bind_prim, eval_bind_prim, evalRhs_applyStub]
        cases evalRhs P ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J hbodySz hc hJ
        | _ => rfl
    | jp j ps rec b body =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hc
      rw [eval_jp, eval_jp]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      have hJ' : ReachJ reach ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J) := by
        intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hc.1
        · exact hJ e hrest
      exact ih body ρ _ hsz hc.2 hJ'
    | jmp j as =>
      rw [eval_jmp, eval_jmp]
      cases hl : lookupJ j J with
      | none => rfl
      | some p =>
        obtain ⟨e, rest⟩ := p
        obtain ⟨heBody, hJ'⟩ := reachJ_lookup hJ j hl
        simp only [Result.ofOption, Result.bind_ok]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : e.charged with
            | true =>
              cases k with
              | zero => rfl
              | succ k0 => exact hSmall k0 rfl e.body (bindAll e.env e.params vs) (e.after rest) heBody hJ'
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega) heBody hJ'
          · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hc
      rw [eval_case, eval_case, applyStub_known]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              (directCalleesAlts as').all (reach.contains ·) = true →
              evalAlts (applyStub P reach) k ρ J key as' d = evalAlts P k ρ J key as' d := by
            intro as'; induction as' with
            | nil =>
              intro hsz _
              cases d with
              | none => simp only [evalAlts]
              | some dc =>
                simp only [evalAlts, directCalleesOpt] at hc ⊢
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega) hc.2 hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz ha
                simp only [directCalleesAlts, all_append, Bool.and_eq_true] at ha
                simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega) ha.1 hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega) ha.2
          exact hAlts alts (by simp [Code.size] at hm; omega) hc.1
    | ret a => rw [eval_ret, eval_ret]
    | tcall g as =>
      simp only [directCallees, List.all_cons, List.all_nil, Bool.and_true] at hc
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        exact hCall g vs hc
    | trap => rw [eval_trap, eval_trap]

private theorem eval_and_call_applyStub (P : Program) (reach : Src.NatSet)
    (hcl : isReachClosed P reach = true) :
    ∀ k,
      (∀ g vs, reach.contains g = true → evalCall (applyStub P reach) k g vs = evalCall P k g vs) ∧
      (∀ c ρ J, (directCallees c).all (reach.contains ·) = true → ReachJ reach J →
        eval (applyStub P reach) k ρ J c = eval P k ρ J c) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, reach.contains g = true → evalCall (applyStub P reach) 0 g vs = evalCall P 0 g vs := by
      intro g vs hr
      simp only [evalCall, applyStub_fun?_reach P reach hr]
    exact ⟨hCall, fun c ρ J hc hJ =>
      eval_applyStub_step P reach hcl 0 hCall (fun _ h => by omega) (c.size + jweight J) c ρ J (Nat.le_refl _) hc hJ⟩
  | succ k0 ih =>
    have hCall : ∀ g vs, reach.contains g = true → evalCall (applyStub P reach) (k0 + 1) g vs = evalCall P (k0 + 1) g vs := by
      intro g vs hr
      simp only [evalCall, applyStub_fun?_reach P reach hr]
      cases hfd : P.fun? g with
      | none => rfl
      | some fd =>
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact ih.2 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) []
            (isReachClosed_body hcl hr hfd) (fun _ h => nomatch h)
        · simp only [hlen, ↓reduceIte]
    exact ⟨hCall, fun c ρ J hc hJ =>
      eval_applyStub_step P reach hcl (k0 + 1) hCall (fun _ h => by cases h; exact ih.2)
        (c.size + jweight J) c ρ J (Nat.le_refl _) hc hJ⟩

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  rw [run_eq_ite P]
  let reach := bfsAux (P.funs.map fun fd => directCallees fd.body) (P.size * 4 + P.exports.length + 1) .leaf P.exports
  change Sim Eq id (firRun P i) (firRun (if isReachClosed P reach then applyStub P reach else P) i)
  split
  · rename_i hcl
    obtain ⟨r, ns⟩ := i
    show Sim Eq id (firRun P (r, ns)) (firRun (applyStub P reach) (r, ns))
    unfold firRun
    rw [applyStub_exports]
    cases hget : P.exports[r]? with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some f =>
      dsimp only
      have hmem : f ∈ P.exports := List.mem_of_getElem? hget
      have hr := isReachClosed_export hcl hmem
      rw [applyStub_fun?_reach P reach hr]
      cases P.fun? f with
      | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some fd =>
        have hcallSim : ∀ vs, Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (applyStub P reach) k f vs) := by
          intro vs
          refine ⟨fun k _ => ⟨k, by rw [(eval_and_call_applyStub P reach hcl k).1 f vs hr]; exact Result.Refines.refl (fun _ => rfl)⟩,
                  fun k h => Or.inl (by rw [(eval_and_call_applyStub P reach hcl k).1 f vs hr]; exact h)⟩
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]
          exact hcallSim (litArgs ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hcallSim (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl
  · exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩, timeout := fun _ h => Or.inl h }

end DeadFunStub

/-! ## Soundness of `SpecConstCtor` (`Sim Eq id`) -/

namespace SpecConstCtor

theorem applySpecs_size_le (P : Program) (specs : List Spec) :
    P.size ≤ (applySpecs P specs).size := by
  simp only [applySpecs]; omega

theorem applySpecs_exports (P : Program) (specs : List Spec) :
    (applySpecs P specs).exports = P.exports := rfl

theorem applySpecs_ctors (P : Program) (specs : List Spec) :
    (applySpecs P specs).ctors = P.ctors := rfl

theorem applySpecs_known (P : Program) (specs : List Spec) :
    (applySpecs P specs).known = P.known := rfl

private theorem step_eq_ite (P : Program) :
    let specs := discoverSpecs P
    step P = if specsOk P specs then applySpecs P specs else P := by
  unfold step applySpecs; dsimp only
  split <;> rfl

theorem step_size_le (P : Program) : P.size ≤ (step P).size := by
  rw [step_eq_ite P]; split
  · exact applySpecs_size_le P _
  · exact Nat.le_refl _

theorem run_size_le (P : Program) : P.size ≤ (run P).size :=
  Nat.le_trans (step_size_le P) (step_size_le (step P))

theorem step_exports (P : Program) : (step P).exports = P.exports := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl

theorem step_ctors (P : Program) : (step P).ctors = P.ctors := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl

theorem step_known (P : Program) : (step P).known = P.known := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem evalRhs_applySpecs (P : Program) (specs : List Spec) (ρ : Env) (r : Rhs) :
    evalRhs (applySpecs P specs) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem foldl_insert_other {α β : Type} (f : α → FunId) (g : α → Option β)
    (k : FunId) :
    ∀ (xs : List α) (m : Src.NatMap β),
      (∀ x ∈ xs, f x ≠ k) →
      (xs.foldl (fun acc x => match g x with | some b => acc.insert (f x) b | none => acc) m).get? k = m.get? k
  | [], _, _ => rfl
  | x :: xs, m, hne => by
    simp only [List.foldl_cons]
    have hx : f x ≠ k := hne x List.mem_cons_self
    have hrest : ∀ y ∈ xs, f y ≠ k := fun y hy => hne y (List.mem_cons_of_mem _ hy)
    rw [foldl_insert_other f g k xs _ hrest]
    cases g x with
    | none => rfl
    | some b => exact nm_get?_insert_ne (Ne.symm hx)

private theorem foldl_insert_mem {α β : Type} (f : α → FunId) (g : α → Option β) :
    ∀ (xs : List α) (m : Src.NatMap β) (s : α) (b : β),
      SpecInline.allDistinct (xs.map f) = true →
      s ∈ xs → g s = some b →
      (xs.foldl (fun acc x => match g x with | some v => acc.insert (f x) v | none => acc) m).get? (f s) = some b
  | [], _, _, _, _, hmem, _ => nomatch hmem
  | x :: xs, m, s, b, hdist, hmem, hgs => by
    simp only [List.map_cons, SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hgs]
      have hne : ∀ y ∈ xs, f y ≠ f s := by
        intro y hy heq
        have hmemf : f s ∈ xs.map f := heq ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
        have hct : (xs.map f).contains (f s) = true := List.contains_iff_mem.mpr hmemf
        rw [hdist.1] at hct; cases hct
      rw [foldl_insert_other f g (f s) xs _ hne, nm_get?_insert_self]
    · exact foldl_insert_mem f g xs _ s b hdist.2 hrest hgs

private theorem specsOk_calleesBelow {P : Program} {specs : List Spec} (hok : specsOk P specs = true) :
    allCalleesBelow P = true := by
  simp only [specsOk, Bool.and_eq_true] at hok
  exact hok.1.1.2

private theorem specsOk_entry {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) :
    s.orig < P.size ∧ P.size ≤ s.specId ∧ s.specId < P.size + specs.length ∧
    P.fun? s.specId = none ∧
    (∀ ci, some ci ∈ s.mask → isSpecCtor0 P.known ci = true) ∧
    ∃ gfd, P.fun? s.orig = some gfd ∧
      s.mask.length = gfd.params.length ∧
      SpecInline.allDistinct (gfd.params.map (·.1)) = true := by
  simp only [specsOk, Bool.and_eq_true] at hok
  have he := List.all_eq_true.mp hok.1.2 s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hnone : P.fun? s.specId = none := by
    cases h : P.fun? s.specId
    · rfl
    · rw [h] at he; simp at he
  have hci : ∀ ci, some ci ∈ s.mask → isSpecCtor0 P.known ci = true := by
    intro ci hmem
    exact List.all_eq_true.mp he.1.2 (some ci) hmem
  cases hfd : P.fun? s.orig with
  | none => rw [hfd] at he; simp at he
  | some gfd =>
    rw [hfd] at he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨he.1.1.1.1.1.1, he.1.1.1.1.1.2, he.1.1.1.1.2, hnone, hci, gfd, rfl, he.2.1.1, he.2.1.2⟩

private theorem foldl_spec_other (P : Program) (specs : List Spec) (k : FunId) :
    ∀ (xs : List Spec) (m : Src.NatMap Fun),
      (∀ s ∈ xs, s.specId ≠ k) →
      (xs.foldl (fun m s =>
        match P.fun? s.orig with
        | some gfd => m.insert s.specId (makeSpecFun P.known specs s gfd)
        | none => m) m).get? k = m.get? k
  | [], _, _ => rfl
  | s :: xs, m, hne => by
    simp only [List.foldl_cons]
    have hs : s.specId ≠ k := hne s List.mem_cons_self
    have hrest : ∀ y ∈ xs, y.specId ≠ k := fun y hy => hne y (List.mem_cons_of_mem _ hy)
    rw [foldl_spec_other P specs k xs _ hrest]
    cases P.fun? s.orig with
    | none => rfl
    | some gfd => exact nm_get?_insert_ne (Ne.symm hs)

private theorem foldl_spec_mem (P : Program) (specs : List Spec) :
    ∀ (xs : List Spec) (m : Src.NatMap Fun) (s : Spec) (gfd : Fun),
      SpecInline.allDistinct (xs.map (·.specId)) = true →
      s ∈ xs → P.fun? s.orig = some gfd →
      (xs.foldl (fun m x =>
        match P.fun? x.orig with
        | some gfd => m.insert x.specId (makeSpecFun P.known specs x gfd)
        | none => m) m).get? s.specId = some (makeSpecFun P.known specs s gfd)
  | [], _, _, _, _, hmem, _ => nomatch hmem
  | x :: xs, m, s, gfd, hdist, hmem, hgs => by
    simp only [List.map_cons, SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hgs]
      have hne : ∀ y ∈ xs, y.specId ≠ s.specId := by
        intro y hy heq
        have hmemf : s.specId ∈ xs.map (·.specId) := heq ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
        have hct : (xs.map (·.specId)).contains s.specId = true := List.contains_iff_mem.mpr hmemf
        rw [hdist.1] at hct; cases hct
      rw [foldl_spec_other P specs s.specId xs _ hne, nm_get?_insert_self]
    · exact foldl_spec_mem P specs xs _ s gfd hdist.2 hrest hgs

private theorem applySpecs_fun?_lt {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {g : FunId} (hg : g < P.size) :
    (applySpecs P specs).fun? g = (P.fun? g).map fun fd => { fd with body := rewriteCode P.known specs .leaf fd.body } := by
  have hne : ∀ s ∈ specs, s.specId ≠ g := by
    intro s hs heq
    have hge := (specsOk_entry hok hs).2.1
    rw [heq] at hge
    exact Nat.not_le_of_gt hg hge
  exact (foldl_spec_other P specs g specs
    (P.funs.map fun fd => { fd with body := rewriteCode P.known specs .leaf fd.body }) hne).trans
    (nm_map_get? _ P.funs g)

private theorem applySpecs_fun?_spec {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) :
    ∃ gfd, P.fun? s.orig = some gfd ∧
      (applySpecs P specs).fun? s.specId = some (makeSpecFun P.known specs s gfd) := by
  obtain ⟨_, _, _, _, _, gfd, hfd, _, _⟩ := specsOk_entry hok hs
  refine ⟨gfd, hfd, ?_⟩
  simp only [specsOk, Bool.and_eq_true] at hok
  change (applySpecs P specs).funs.get? s.specId = _
  unfold applySpecs
  dsimp only
  exact foldl_spec_mem P specs specs _ s gfd hok.2 hs hfd

private def CEnv0Ok (cenv : Src.NatMap Fir.CtorInfo) (ρ : Env) : Prop :=
  ∀ x ci, cenv.get? x = some ci → ρ.get? x = some (.ctor ci []) ∧ ci.arity = 0

private theorem cenv0Ok_leaf (ρ : Env) : CEnv0Ok .leaf ρ := by
  intro x ci h; simp [Src.NatMap.get?] at h

private theorem cenv0Ok_envEq {cenv : Src.NatMap Fir.CtorInfo} {ρ₁ ρ₂ : Env}
    (hc : CEnv0Ok cenv ρ₁) (heq : EnvEq ρ₁ ρ₂) : CEnv0Ok cenv ρ₂ := by
  intro x ci hx; rw [← heq x]; exact hc x ci hx

private theorem cenv0Ok_insert {cenv : Src.NatMap Fir.CtorInfo} {ρ : Env}
    (h : CEnv0Ok cenv ρ) (x : Var) (ci : Fir.CtorInfo) (ha : ci.arity = 0) :
    CEnv0Ok (cenv.insert x ci) (ρ.insert x (.ctor ci [])) := by
  intro y cy hy
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self] at hy; cases hy
    exact ⟨nm_get?_insert_self _ _ _, ha⟩
  · rw [nm_get?_insert_ne hyx] at hy; rw [nm_get?_insert_ne hyx]; exact h y cy hy

private theorem cenv0Ok_erase {cenv : Src.NatMap Fir.CtorInfo} {ρ : Env}
    (h : CEnv0Ok cenv ρ) (x : Var) (v : Val) :
    CEnv0Ok (cenv.erase x) (ρ.insert x v) := by
  intro y cy hy
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_erase_self] at hy; cases hy
  · rw [nm_get?_erase_ne hyx] at hy; rw [nm_get?_insert_ne hyx]; exact h y cy hy

private theorem cenv0Ok_nextCEnv0 {P : Program} {cenv : Src.NatMap Fir.CtorInfo} {ρ : Env}
    (h : CEnv0Ok cenv ρ) (x : Var) (r : Rhs) {v : Val}
    (hr : match r with
          | .call _ _ => True
          | _ => evalRhs P ρ r = .ok v) :
    CEnv0Ok (nextCEnv0 P.known cenv x r) (ρ.insert x v) := by
  cases r with
  | call _ _ => exact cenv0Ok_erase h x v
  | proj _ _ _ | prim _ _ => exact cenv0Ok_erase h x v
  | arg a =>
    cases a with
    | lit _ | erased => exact cenv0Ok_erase h x v
    | var y =>
      simp only [nextCEnv0]
      cases hcy : cenv.get? y with
      | none => exact cenv0Ok_erase h x v
      | some ci =>
        obtain ⟨hρy, har⟩ := h y ci hcy
        simp only [evalRhs, Arg.eval, hρy, Result.ofOption, Result.ok.injEq] at hr
        subst hr
        exact cenv0Ok_insert h x ci har
  | ctor ci as =>
    cases as with
    | cons _ _ => exact cenv0Ok_erase h x v
    | nil =>
      simp only [nextCEnv0]
      by_cases hsp : isSpecCtor0 P.known ci = true
      · simp only [hsp, ↓reduceIte]
        have har : ci.arity = 0 := by
          simp only [isSpecCtor0, Bool.and_eq_true, beq_iff_eq] at hsp; exact hsp.1.1.1
        simp only [evalRhs, evalArgs, List.length_nil, har, ↓reduceIte, Result.ok.injEq] at hr
        subst hr
        exact cenv0Ok_insert h x ci har
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        exact cenv0Ok_erase h x v

private theorem cenv0Ok_eraseAll_bindAll :
    ∀ {ps : List Var} {vs : List Val} {cenv : Src.NatMap Fir.CtorInfo} {ρ : Env},
      CEnv0Ok cenv ρ → CEnv0Ok (SpecInline.eraseAll cenv ps) (bindAll ρ ps vs)
  | [], _, _, _, h => h
  | _ :: _, [], cenv, ρ, h => by
    intro x ci hx
    have hsub : ∀ qs (m : Src.NatMap Fir.CtorInfo),
        (SpecInline.eraseAll m qs).get? x = some ci → m.get? x = some ci := by
      intro qs; induction qs with
      | nil => intro _ hm; exact hm
      | cons q qs ih =>
        intro m hm
        have h1 := ih (m.erase q) hm
        by_cases hxq : x = q
        · subst hxq; rw [nm_get?_erase_self] at h1; cases h1
        · rwa [nm_get?_erase_ne hxq] at h1
    exact h x ci (hsub _ _ hx)
  | p :: ps, v :: vs, cenv, ρ, h =>
    @cenv0Ok_eraseAll_bindAll ps vs (cenv.erase p) (ρ.insert p v) (cenv0Ok_erase h p v)

private def ValsMatchMask : List Val → List (Option Fir.CtorInfo) → Prop
  | [], [] => True
  | v :: vs, some ci :: ms => v = .ctor ci [] ∧ ci.arity = 0 ∧ ValsMatchMask vs ms
  | _ :: vs, none :: ms => ValsMatchMask vs ms
  | _, _ => False

private theorem argsMatchMask_eval {cenv : Src.NatMap Fir.CtorInfo} {ρ : Env}
    (hc : CEnv0Ok cenv ρ) :
    ∀ {as : List Arg} {ms : List (Option Fir.CtorInfo)} {vs : List Val},
      argsMatchMask cenv as ms = true →
      evalArgs ρ as = some vs →
      evalArgs ρ (keepUnmasked as ms) = some (keepUnmasked vs ms) ∧ ValsMatchMask vs ms
  | [], [], [], _, _ => ⟨rfl, trivial⟩
  | [], [], _ :: _, _, hev => by simp [evalArgs] at hev
  | [], _ :: _, _, hm, _ => by simp [argsMatchMask] at hm
  | _ :: _, [], _, hm, _ => by simp [argsMatchMask] at hm
  | a :: as, some ci :: ms, vs, hm, hev => by
    cases a with
    | lit _ | erased => simp [argsMatchMask] at hm
    | var v0 =>
      simp only [argsMatchMask, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨hρv0, har⟩ := hc v0 ci hm.1
      simp only [evalArgs, Arg.eval, hρv0] at hev
      cases hr : evalArgs ρ as with
      | none => rw [hr] at hev; cases hev
      | some restVs =>
        rw [hr] at hev; simp only [Option.some.injEq] at hev; subst hev
        obtain ⟨hkeep, hvm⟩ := argsMatchMask_eval hc hm.2 hr
        exact ⟨hkeep, rfl, har, hvm⟩
  | a :: as, none :: ms, vs, hm, hev => by
    simp only [argsMatchMask] at hm
    simp only [evalArgs] at hev
    cases ha : Arg.eval ρ a with
    | none => rw [ha] at hev; cases hev
    | some v0 =>
      cases hr : evalArgs ρ as with
      | none => rw [ha, hr] at hev; cases hev
      | some restVs =>
        rw [ha, hr] at hev; simp only [Option.some.injEq] at hev; subst hev
        obtain ⟨hkeep, hvm⟩ := argsMatchMask_eval hc hm hr
        exact ⟨by simp [keepUnmasked, evalArgs, ha, hkeep], hvm⟩

private theorem argsMatchMask_eval_none {cenv : Src.NatMap Fir.CtorInfo} {ρ : Env}
    (hc : CEnv0Ok cenv ρ) :
    ∀ {as : List Arg} {ms : List (Option Fir.CtorInfo)},
      argsMatchMask cenv as ms = true →
      evalArgs ρ as = none →
      evalArgs ρ (keepUnmasked as ms) = none
  | [], [], _, hev => by simp [evalArgs] at hev
  | [], _ :: _, hm, _ => by simp [argsMatchMask] at hm
  | _ :: _, [], hm, _ => by simp [argsMatchMask] at hm
  | a :: as, some ci :: ms, hm, hev => by
    cases a with
    | lit _ | erased => simp [argsMatchMask] at hm
    | var v0 =>
      simp only [argsMatchMask, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨hρv0, _⟩ := hc v0 ci hm.1
      simp only [evalArgs, Arg.eval, hρv0] at hev
      cases hr : evalArgs ρ as with
      | none => exact @argsMatchMask_eval_none cenv ρ hc as ms hm.2 hr
      | some _ => rw [hr] at hev; cases hev
  | a :: as, none :: ms, hm, hev => by
    simp only [argsMatchMask] at hm
    simp only [evalArgs] at hev
    simp only [keepUnmasked, evalArgs]
    cases ha : Arg.eval ρ a with
    | none => rfl
    | some v0 =>
      rw [ha] at hev
      cases hr : evalArgs ρ as with
      | none => rw [argsMatchMask_eval_none hc hm hr]
      | some _ => rw [hr] at hev; cases hev

private theorem findSpec_mem {cenv : Src.NatMap Fir.CtorInfo} {g : FunId} {as : List Arg}
    {newId : FunId} {dynAs : List Arg} :
    ∀ {specs : List Spec}, findSpec cenv g as specs = some (newId, dynAs) →
      ∃ s ∈ specs, s.orig = g ∧ s.specId = newId ∧
        argsMatchMask cenv as s.mask = true ∧ dynAs = keepUnmasked as s.mask
  | [], h => by simp [findSpec] at h
  | s :: rest, h => by
    simp only [findSpec] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨s, List.mem_cons_self, hc.1, h.1, hc.2, h.2.symm⟩
    · obtain ⟨s', hm, h1, h2, h3, h4⟩ := findSpec_mem h
      exact ⟨s', List.mem_cons_of_mem _ hm, h1, h2, h3, h4⟩

private theorem keepUnmasked_length {α β : Type} :
    ∀ (xs : List α) (ys : List β) (ms : List (Option Fir.CtorInfo)),
      xs.length = ys.length →
      (keepUnmasked xs ms).length = (keepUnmasked ys ms).length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: xs, _ :: ys, [], h => by simpa [keepUnmasked] using h
  | _ :: xs, _ :: ys, none :: ms, h => by
    simp only [keepUnmasked, List.length_cons]
    exact congrArg Nat.succ (keepUnmasked_length xs ys ms (Nat.succ.inj h))
  | _ :: xs, _ :: ys, some _ :: ms, h =>
    keepUnmasked_length xs ys ms (Nat.succ.inj h)

private theorem keepUnmasked_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (ms : List (Option Fir.CtorInfo)),
      (keepUnmasked xs ms).map f = keepUnmasked (xs.map f) ms
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, none :: ms => by simp only [keepUnmasked, List.map_cons, keepUnmasked_map f xs ms]
  | _ :: xs, some _ :: ms => keepUnmasked_map f xs ms

private theorem mem_keepUnmasked {α : Type} :
    ∀ {xs : List α} {ms : List (Option Fir.CtorInfo)} {a : α},
      a ∈ keepUnmasked xs ms → a ∈ xs
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | x :: xs, none :: ms, a, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_keepUnmasked ht)
  | _ :: xs, some _ :: ms, a, h => List.mem_cons_of_mem _ (mem_keepUnmasked h)

private theorem bindAll_insert_comm {p : Var} {v : Val} :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env},
      p ∉ ps →
      EnvEq ((bindAll ρ ps vs).insert p v) (bindAll (ρ.insert p v) ps vs)
  | [], _, _, _ => envEq_refl _
  | _ :: _, [], _, _ => envEq_refl _
  | q :: qs, u :: us, ρ, hnot => by
    have hpq : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : p ∉ qs := fun h => hnot (List.mem_cons_of_mem _ h)
    have hcomm : EnvEq ((ρ.insert q u).insert p v) ((ρ.insert p v).insert q u) := by
      intro y
      by_cases hyp : y = p
      · subst hyp; rw [nm_get?_insert_self, nm_get?_insert_ne hpq, nm_get?_insert_self]
      · by_cases hyq : y = q
        · subst hyq; rw [nm_get?_insert_ne hyp, nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hyp, nm_get?_insert_ne hyq, nm_get?_insert_ne hyq, nm_get?_insert_ne hyp]
    intro y
    rw [bindAll, bindAll, bindAll_insert_comm hnot' y]
    exact envEq_bindAll hcomm qs us y

private theorem eval_prefixCtor0 (Q : Program) (k : Nat) (body : Code) :
    ∀ (ps : List (Var × Fir.Rep)) (ms : List (Option Fir.CtorInfo)) (vs : List Val) (ρ₀ ρ₁ : Env),
      ms.length = ps.length → vs.length = ps.length →
      SpecInline.allDistinct (ps.map (·.1)) = true →
      ValsMatchMask vs ms →
      EnvEq ρ₁ (bindAll ρ₀ ((keepUnmasked ps ms).map (·.1)) (keepUnmasked vs ms)) →
      ∃ ρ',
        eval Q k ρ₁ [] (prefixCtor0 ps ms body) = eval Q k ρ' [] body ∧
        EnvEq ρ' (bindAll ρ₀ (ps.map (·.1)) vs) ∧
        CEnv0Ok (seedCEnv0 ps ms) ρ'
  | [], [], [], ρ₀, ρ₁, _, _, _, _, hρ => ⟨ρ₁, rfl, hρ, cenv0Ok_leaf _⟩
  | (p, _) :: ps, none :: ms, v :: vs, ρ₀, ρ₁, hml, hvl, hdist, hvm, hρ => by
    simp only [List.map_cons, SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [keepUnmasked, List.map_cons, bindAll, prefixCtor0, seedCEnv0] at hρ ⊢
    exact eval_prefixCtor0 Q k body ps ms vs (ρ₀.insert p v) ρ₁
      (Nat.succ.inj hml) (Nat.succ.inj hvl) hdist.2 hvm hρ
  | (p, _) :: ps, some ci :: ms, v :: vs, ρ₀, ρ₁, hml, hvl, hdist, hvm, hρ => by
    obtain ⟨rfl, har, hvm'⟩ := hvm
    simp only [List.map_cons, SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hpnot : p ∉ ps.map (·.1) := by
      intro hmem; have := List.contains_iff_mem.mpr hmem; rw [hdist.1] at this; cases this
    have hpnotK : p ∉ (keepUnmasked ps ms).map (·.1) := fun h => by
      rw [keepUnmasked_map] at h; exact hpnot (mem_keepUnmasked h)
    have hρ' : EnvEq (ρ₁.insert p (.ctor ci []))
        (bindAll (ρ₀.insert p (.ctor ci [])) ((keepUnmasked ps ms).map (·.1)) (keepUnmasked vs ms)) := by
      intro y
      calc (ρ₁.insert p (.ctor ci [])).get? y
          = ((bindAll ρ₀ ((keepUnmasked ps ms).map (·.1)) (keepUnmasked vs ms)).insert p (.ctor ci [])).get? y :=
            envEq_insert hρ p (.ctor ci []) y
        _ = (bindAll (ρ₀.insert p (.ctor ci [])) ((keepUnmasked ps ms).map (·.1)) (keepUnmasked vs ms)).get? y :=
            bindAll_insert_comm hpnotK y
    obtain ⟨ρ', hev, heq, hce⟩ := eval_prefixCtor0 Q k body ps ms vs
      (ρ₀.insert p (.ctor ci [])) (ρ₁.insert p (.ctor ci []))
      (Nat.succ.inj hml) (Nat.succ.inj hvl) hdist.2 hvm' hρ'
    refine ⟨ρ', ?_, heq, ?_⟩
    · simp only [prefixCtor0]
      rw [eval_bind_ctor]
      simp only [evalRhs, evalArgs, List.length_nil, har, ↓reduceIte, Result.bind_ok]
      exact hev
    · intro y cy hy
      by_cases hyp : y = p
      · subst hyp
        simp only [seedCEnv0] at hy
        rw [nm_get?_insert_self] at hy; cases hy
        refine ⟨?_, har⟩
        rw [heq y, bindAll_get?_not_mem hpnot, nm_get?_insert_self]
      · simp only [seedCEnv0] at hy
        rw [nm_get?_insert_ne hyp] at hy
        exact hce y cy hy
  | [], _ :: _, _, _, _, hml, _, _, _, _ => by simp at hml
  | _ :: _, [], _, _, _, hml, _, _, _, _ => by simp at hml
  | _ :: _, _ :: _, [], _, _, _, hvl, _, _, _ => by simp at hvl

private def SpecJRel (P : Program) (specs : List Spec) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧
  e₁.charged = e₂.charged ∧
  EnvEq e₁.env e₂.env ∧
  e₁.params = e₂.params ∧
  e₁.isRec = e₂.isRec ∧
  (directCallees e₁.body).all (· < P.size) = true ∧
  ∃ cenv, CEnv0Ok cenv e₁.env ∧ e₂.body = rewriteCode P.known specs (SpecInline.eraseAll cenv e₁.params) e₁.body

private theorem specJRel_after {P : Program} {specs : List Spec}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : SpecJRel P specs e₁ e₂) (hr : Forall2 (SpecJRel P specs) r₁ r₂) :
    Forall2 (SpecJRel P specs) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hp, hrec, hcb, hc⟩ := he
  unfold JEntry.after; rw [← hrec]
  split
  · exact .cons ⟨hid, rfl, henv, hp, rfl, hcb, hc⟩ hr
  · exact hr

private theorem specJRel_lookup {P : Program} {specs : List Spec} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (SpecJRel P specs) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂,
        lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        SpecJRel P specs e₁ e₂ ∧ Forall2 (SpecJRel P specs) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, ← he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact specJRel_lookup j hrest

private theorem eval_applySpecs_step (P : Program) (specs : List Spec)
    (hok : specsOk P specs = true) (k : Nat)
    (hCallOrig : ∀ g vs, g < P.size → evalCall (applySpecs P specs) k g vs = evalCall P k g vs)
    (hCallSpec : ∀ s ∈ specs, ∀ fullVs, ValsMatchMask fullVs s.mask →
      evalCall (applySpecs P specs) k s.specId (keepUnmasked fullVs s.mask) = evalCall P k s.orig fullVs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ cenv c ρ₁ ρ₂ J₁ J₂, (directCallees c).all (· < P.size) = true →
        EnvEq ρ₁ ρ₂ → CEnv0Ok cenv ρ₁ → Forall2 (SpecJRel P specs) J₁ J₂ →
        eval (applySpecs P specs) k0 ρ₂ J₂ (rewriteCode P.known specs cenv c) = eval P k0 ρ₁ J₁ c) :
    ∀ m cenv c ρ₁ ρ₂ J₁ J₂,
      c.size + jweight J₁ ≤ m →
      (directCallees c).all (· < P.size) = true →
      EnvEq ρ₁ ρ₂ → CEnv0Ok cenv ρ₁ → Forall2 (SpecJRel P specs) J₁ J₂ →
      eval (applySpecs P specs) k ρ₂ J₂ (rewriteCode P.known specs cenv c) = eval P k ρ₁ J₁ c := by
  intro m; induction m with
  | zero => intro _ c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro cenv c ρ₁ ρ₂ J₁ J₂ hm hcb hρ hcenv hJ
    cases c with
    | bind x r body =>
      have hbodySz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
        simp only [rewriteCode]
        cases hfs : findSpec cenv g as specs with
        | none =>
          rw [eval_bindCall, eval_bindCall, ← envEq_evalArgs hρ]
          cases hev : evalArgs ρ₁ as with
          | none => rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok, hCallOrig g vs hcb.1]
            cases evalCall P k g vs with
            | ok v =>
              simp only [Result.bind_ok]
              exact ih (nextCEnv0 P.known cenv x (.call g as)) body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
                hbodySz hcb.2 (envEq_insert hρ x v) (cenv0Ok_nextCEnv0 hcenv x (.call g as) trivial) hJ
            | _ => rfl
        | some pair =>
          obtain ⟨newId, dynAs⟩ := pair
          obtain ⟨s, hsMem, rfl, rfl, hmask, rfl⟩ := findSpec_mem hfs
          rw [eval_bindCall, eval_bindCall, ← envEq_evalArgs hρ]
          cases hev : evalArgs ρ₁ as with
          | none =>
            rw [argsMatchMask_eval_none hcenv hmask hev]; rfl
          | some vs =>
            obtain ⟨hkeep, hvm⟩ := argsMatchMask_eval hcenv hmask hev
            rw [hkeep]
            simp only [Result.ofOption, Result.bind_ok, hCallSpec s hsMem vs hvm]
            cases evalCall P k s.orig vs with
            | ok v =>
              simp only [Result.bind_ok]
              exact ih (nextCEnv0 P.known cenv x (.call s.specId (keepUnmasked as s.mask))) body
                (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ hbodySz hcb.2 (envEq_insert hρ x v)
                (cenv0Ok_nextCEnv0 hcenv x (.call s.specId (keepUnmasked as s.mask)) trivial) hJ
            | _ => rfl
      | arg a =>
        simp only [directCallees] at hcb
        simp only [rewriteCode]
        rw [eval_bind_arg, eval_bind_arg, evalRhs_applySpecs, ← envEq_evalRhs hρ]
        cases hr : evalRhs P ρ₁ (.arg a) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih (nextCEnv0 P.known cenv x (.arg a)) body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            hbodySz hcb (envEq_insert hρ x v) (cenv0Ok_nextCEnv0 hcenv x (.arg a) hr) hJ
        | _ => rfl
      | ctor ci as =>
        simp only [directCallees] at hcb
        simp only [rewriteCode]
        rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, ← envEq_evalRhs hρ]
        cases hr : evalRhs P ρ₁ (.ctor ci as) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih (nextCEnv0 P.known cenv x (.ctor ci as)) body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            hbodySz hcb (envEq_insert hρ x v) (cenv0Ok_nextCEnv0 hcenv x (.ctor ci as) hr) hJ
        | _ => rfl
      | proj y ck i =>
        simp only [directCallees] at hcb
        simp only [rewriteCode]
        rw [eval_bind_proj, eval_bind_proj, evalRhs_applySpecs, ← envEq_evalRhs hρ]
        cases hr : evalRhs P ρ₁ (.proj y ck i) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih (nextCEnv0 P.known cenv x (.proj y ck i)) body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            hbodySz hcb (envEq_insert hρ x v) (cenv0Ok_nextCEnv0 hcenv x (.proj y ck i) hr) hJ
        | _ => rfl
      | prim op as =>
        simp only [directCallees] at hcb
        simp only [rewriteCode]
        rw [eval_bind_prim, eval_bind_prim, evalRhs_applySpecs, ← envEq_evalRhs hρ]
        cases hr : evalRhs P ρ₁ (.prim op as) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih (nextCEnv0 P.known cenv x (.prim op as)) body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            hbodySz hcb (envEq_insert hρ x v) (cenv0Ok_nextCEnv0 hcenv x (.prim op as) hr) hJ
        | _ => rfl
    | jp j ps rec b body =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      simp only [rewriteCode]
      rw [eval_jp, eval_jp]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      have hje : SpecJRel P specs
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps,
            body := rewriteCode P.known specs (SpecInline.eraseAll cenv ps) b, isRec := rec } :=
        ⟨rfl, rfl, hρ, rfl, rfl, hcb.1, ⟨cenv, hcenv, rfl⟩⟩
      exact ih cenv body ρ₁ ρ₂ _ _ hsz hcb.2 hρ hcenv (.cons hje hJ)
    | jmp j as =>
      simp only [rewriteCode]
      rw [eval_jmp, eval_jmp, ← envEq_evalArgs hρ]
      rcases specJRel_lookup j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [Result.ofOption, Result.bind_ok]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.bind_ok, jumpTo]
          obtain ⟨hid, hch, henv, hps, hrec, hcbJ, cenvJ, hcenvJ, hbodyJ⟩ := he
          rw [← hps, ← hch, hbodyJ]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hce : e₁.charged with
            | true =>
              cases k with
              | zero => rfl
              | succ k0 =>
                exact hSmall k0 rfl (SpecInline.eraseAll cenvJ e₁.params) e₁.body
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) hcbJ
                  (envEq_bindAll henv e₁.params vs)
                  (cenv0Ok_eraseAll_bindAll hcenvJ)
                  (specJRel_after ⟨hid, hch, henv, hps, hrec, hcbJ, ⟨cenvJ, hcenvJ, hbodyJ⟩⟩ hr)
            | false =>
              have hw := lookupJ_weight j h1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              exact ih (SpecInline.eraseAll cenvJ e₁.params) e₁.body
                (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hce] at hm hw ⊢; omega) hcbJ
                (envEq_bindAll henv e₁.params vs)
                (cenv0Ok_eraseAll_bindAll hcenvJ)
                (specJRel_after ⟨hid, hch, henv, hps, hrec, hcbJ, ⟨cenvJ, hcenvJ, hbodyJ⟩⟩ hr)
          · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      simp only [rewriteCode]
      rw [eval_case, eval_case, applySpecs_known, ← hρ s]
      cases ρ₁.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              (directCalleesAlts as').all (· < P.size) = true →
              evalAlts (applySpecs P specs) k ρ₂ J₂ key (rewriteAlts P.known specs cenv as') (rewriteOpt P.known specs cenv d) =
                evalAlts P k ρ₁ J₁ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro hsz _
              cases d with
              | none => simp only [rewriteAlts, rewriteOpt, evalAlts]
              | some dc =>
                simp only [rewriteAlts, rewriteOpt, evalAlts]
                simp only [directCalleesOpt] at hcb
                exact ih cenv dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hcb.2 hρ hcenv hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz ha
                simp only [directCalleesAlts, all_append, Bool.and_eq_true] at ha
                simp only [rewriteAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih cenv ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) ha.1 hρ hcenv hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega) ha.2
          exact hAlts alts (by simp [Code.size] at hm; omega) hcb.1
    | ret a => simp only [rewriteCode]; rw [eval_ret, eval_ret, ← envEq_evalArg hρ]
    | tcall g as =>
      simp only [directCallees, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hcb
      simp only [rewriteCode]
      cases hfs : findSpec cenv g as specs with
      | none =>
        rw [eval_tcall, eval_tcall, ← envEq_evalArgs hρ]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok]
          exact hCallOrig g vs hcb
      | some pair =>
        obtain ⟨newId, dynAs⟩ := pair
        obtain ⟨s, hsMem, rfl, rfl, hmask, rfl⟩ := findSpec_mem hfs
        rw [eval_tcall, eval_tcall, ← envEq_evalArgs hρ]
        cases hev : evalArgs ρ₁ as with
        | none => rw [argsMatchMask_eval_none hcenv hmask hev]; rfl
        | some vs =>
          obtain ⟨hkeep, hvm⟩ := argsMatchMask_eval hcenv hmask hev
          rw [hkeep]
          simp only [Result.ofOption, Result.bind_ok]
          exact hCallSpec s hsMem vs hvm
    | trap => simp only [rewriteCode]; rw [eval_trap, eval_trap]

private theorem valsMatchMask_length :
    ∀ {vs : List Val} {ms : List (Option Fir.CtorInfo)},
      ValsMatchMask vs ms → vs.length = ms.length
  | [], [], _ => rfl
  | _ :: vs, some _ :: ms, ⟨_, _, h⟩ => congrArg Nat.succ (valsMatchMask_length h)
  | _ :: vs, none :: ms, h => congrArg Nat.succ (valsMatchMask_length h)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem eval_and_call_applySpecs (P : Program) (specs : List Spec)
    (hok : specsOk P specs = true) :
    ∀ k,
      (∀ g vs, g < P.size → evalCall (applySpecs P specs) k g vs = evalCall P k g vs) ∧
      (∀ s ∈ specs, ∀ fullVs, ValsMatchMask fullVs s.mask →
        evalCall (applySpecs P specs) k s.specId (keepUnmasked fullVs s.mask) = evalCall P k s.orig fullVs) ∧
      (∀ cenv c ρ₁ ρ₂ J₁ J₂, (directCallees c).all (· < P.size) = true →
        EnvEq ρ₁ ρ₂ → CEnv0Ok cenv ρ₁ → Forall2 (SpecJRel P specs) J₁ J₂ →
        eval (applySpecs P specs) k ρ₂ J₂ (rewriteCode P.known specs cenv c) = eval P k ρ₁ J₁ c) := by
  intro k; induction k with
  | zero =>
    have hCallOrig : ∀ g vs, g < P.size → evalCall (applySpecs P specs) 0 g vs = evalCall P 0 g vs := by
      intro g vs hg
      simp only [evalCall, applySpecs_fun?_lt hok hg]
      cases P.fun? g <;> rfl
    have hCallSpec : ∀ s ∈ specs, ∀ fullVs, ValsMatchMask fullVs s.mask →
        evalCall (applySpecs P specs) 0 s.specId (keepUnmasked fullVs s.mask) = evalCall P 0 s.orig fullVs := by
      intro s hs fullVs hvm
      obtain ⟨_, _, _, _, _, gfd, hfd, hml, _⟩ := specsOk_entry hok hs
      obtain ⟨gfd', hfd', hsp⟩ := applySpecs_fun?_spec hok hs
      have hsame : gfd' = gfd := Option.some.inj (hfd'.symm.trans hfd); subst gfd'
      have hvl : fullVs.length = gfd.params.length := (valsMatchMask_length hvm).trans hml
      have hkl : (keepUnmasked fullVs s.mask).length = (keepUnmasked gfd.params s.mask).length :=
        keepUnmasked_length fullVs gfd.params s.mask hvl
      simp only [evalCall, hsp, hfd, makeSpecFun, hvl, hkl, ↓reduceIte]
    exact ⟨hCallOrig, hCallSpec, fun cenv c ρ₁ ρ₂ J₁ J₂ hcb hρ hcenv hJ =>
      eval_applySpecs_step P specs hok 0 hCallOrig hCallSpec (fun _ h => by omega)
        (c.size + jweight J₁) cenv c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hcb hρ hcenv hJ⟩
  | succ k0 ih =>
    have hCallOrig : ∀ g vs, g < P.size → evalCall (applySpecs P specs) (k0 + 1) g vs = evalCall P (k0 + 1) g vs := by
      intro g vs hg
      simp only [evalCall, applySpecs_fun?_lt hok hg]
      cases hfd : P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact ih.2.2 .leaf fd.body (bindAll .leaf (fd.params.map (·.1)) vs)
            (bindAll .leaf (fd.params.map (·.1)) vs) [] []
            (allCalleesBelow_body (specsOk_calleesBelow hok) hfd)
            (envEq_refl _) (cenv0Ok_leaf _) .nil
        · simp only [hlen, ↓reduceIte]
    have hCallSpec : ∀ s ∈ specs, ∀ fullVs, ValsMatchMask fullVs s.mask →
        evalCall (applySpecs P specs) (k0 + 1) s.specId (keepUnmasked fullVs s.mask) = evalCall P (k0 + 1) s.orig fullVs := by
      intro s hs fullVs hvm
      obtain ⟨_, _, _, _, _, gfd, hfd, hml, hdist⟩ := specsOk_entry hok hs
      obtain ⟨gfd', hfd', hsp⟩ := applySpecs_fun?_spec hok hs
      have hsame : gfd' = gfd := Option.some.inj (hfd'.symm.trans hfd); subst gfd'
      have hvl : fullVs.length = gfd.params.length := (valsMatchMask_length hvm).trans hml
      have hkl : (keepUnmasked fullVs s.mask).length = (keepUnmasked gfd.params s.mask).length :=
        keepUnmasked_length fullVs gfd.params s.mask hvl
      simp only [evalCall, hsp, hfd, makeSpecFun, hvl, hkl, ↓reduceIte]
      obtain ⟨ρ', hev, heq, hce⟩ := eval_prefixCtor0 (applySpecs P specs) k0
        (rewriteCode P.known specs (seedCEnv0 gfd.params s.mask) gfd.body)
        gfd.params s.mask fullVs .leaf
        (bindAll .leaf ((keepUnmasked gfd.params s.mask).map (·.1)) (keepUnmasked fullVs s.mask))
        hml hvl hdist hvm (envEq_refl _)
      rw [hev]
      exact ih.2.2 (seedCEnv0 gfd.params s.mask) gfd.body
        (bindAll .leaf (gfd.params.map (·.1)) fullVs) ρ' [] []
        (allCalleesBelow_body (specsOk_calleesBelow hok) hfd)
        (fun x => (heq x).symm)
        (cenv0Ok_envEq hce heq) .nil
    exact ⟨hCallOrig, hCallSpec, fun cenv c ρ₁ ρ₂ J₁ J₂ hcb hρ hcenv hJ =>
      eval_applySpecs_step P specs hok (k0 + 1) hCallOrig hCallSpec
        (fun _ h => by cases h; exact ih.2.2)
        (c.size + jweight J₁) cenv c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hcb hρ hcenv hJ⟩

theorem step_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (step P) i) := by
  rw [step_eq_ite P]
  let specs := discoverSpecs P
  change Sim Eq id (firRun P i) (firRun (if specsOk P specs then applySpecs P specs else P) i)
  split
  · rename_i hok
    obtain ⟨r, ns⟩ := i
    show Sim Eq id (firRun P (r, ns)) (firRun (applySpecs P specs) (r, ns))
    unfold firRun
    rw [applySpecs_exports]
    cases hget : P.exports[r]? with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some f =>
      dsimp only
      have hf : f < P.size := allCalleesBelow_export (specsOk_calleesBelow hok) (List.mem_of_getElem? hget)
      rw [applySpecs_fun?_lt hok hf]
      cases P.fun? f with
      | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some fd =>
        simp only [Option.map_some]
        have hcallSim : ∀ vs, Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (applySpecs P specs) k f vs) := by
          intro vs
          refine ⟨fun k _ => ⟨k, by rw [(eval_and_call_applySpecs P specs hok k).1 f vs hf]; exact Result.Refines.refl (fun _ => rfl)⟩,
                  fun k h => Or.inl (by rw [(eval_and_call_applySpecs P specs hok k).1 f vs hf]; exact h)⟩
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]
          exact hcallSim (litArgs ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hcallSim (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl
  · exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩, timeout := fun _ h => Or.inl h }

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  unfold run
  exact (Sim.comp (Lang.mono (step (step P)) i) (step_sim P i) (step_sim (step P) i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

end SpecConstCtor

/-! ## Soundness of `Trmc` (`Sim Eq id`) -/

namespace Trmc

theorem applySpecs_size_le (P : Program) (specs : List Spec) :
    P.size ≤ (applySpecs P specs).size := by
  simp only [applySpecs]; omega

theorem applySpecs_exports (P : Program) (specs : List Spec) :
    (applySpecs P specs).exports = P.exports := rfl

theorem applySpecs_ctors (P : Program) (specs : List Spec) :
    (applySpecs P specs).ctors = P.ctors := rfl

theorem applySpecs_known (P : Program) (specs : List Spec) :
    (applySpecs P specs).known = P.known := rfl

private theorem run_eq_ite (P : Program) :
    let specs := discoverSpecs P
    run P = if specsOk P specs then applySpecs P specs else P := by
  unfold run applySpecs; dsimp only
  split <;> rfl

theorem run_size_le (P : Program) : P.size ≤ (run P).size := by
  rw [run_eq_ite P]; split
  · exact applySpecs_size_le P _
  · exact Nat.le_refl _

theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem evalRhs_applySpecs (P : Program) (specs : List Spec) (ρ : Env) (r : Rhs) :
    evalRhs (applySpecs P specs) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem specsOk_calleesBelow {P : Program} {specs : List Spec} (hok : specsOk P specs = true) :
    allCalleesBelow P = true := by
  simp only [specsOk, Bool.and_eq_true] at hok
  exact hok.1.1.1.2

private theorem specsOk_entry {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) :
    s.orig < P.size ∧ P.size ≤ s.loop1Id ∧ P.size ≤ s.loop2Id ∧ s.loop1Id ≠ s.loop2Id ∧
    validConsCtor P s.consCtor s.pos = true ∧
    validNilCtor P s.consCtor.key s.nilCtor = true ∧
    ∃ fd, P.fun? s.orig = some fd ∧
      s.accVar = CafHoist.freshBase fd ∧
      s.accNext = CafHoist.freshBase fd + 1 ∧
      s.baseRes = CafHoist.freshBase fd + 2 ∧
      s.nilVar = CafHoist.freshBase fd + 3 ∧
      SpecInline.allDistinct (fd.params.map (·.1)) = true ∧
      (checkTrmcBody s.orig fd.params.length s.consCtor s.pos
        (insertVars .leaf (fd.params.map (·.1))) fd.body).1 = true := by
  simp only [specsOk, Bool.and_eq_true] at hok
  have he := List.all_eq_true.mp hok.1.1.2 s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at he
  cases hfd : P.fun? s.orig with
  | none => rw [hfd] at he; simp at he
  | some fd =>
    rw [hfd] at he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨he.1.1.1.1.1.1.1.1.1.1, he.1.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.2,
      he.1.1.1.1.1.2, he.1.1.2, he.1.2, fd, rfl,
      he.2.1.1.1.1.1.1.1.1.1, he.2.1.1.1.1.1.1.1.1.2,
      he.2.1.1.1.1.1.1.1.2, he.2.1.1.1.1.1.1.2, he.2.1.1.1.1.1.2, he.2.2.1⟩

private theorem applySpecs_foldl_other (P : Program) (g : FunId) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun),
      (∀ s ∈ specs, s.orig ≠ g ∧ s.loop1Id ≠ g ∧ s.loop2Id ≠ g) →
      (specs.foldl (fun acc s =>
        match P.fun? s.orig with
        | none => acc
        | some fd =>
          ((acc.insert s.orig (makeWrapperFun s fd)).insert s.loop1Id (makeLoop1Fun s fd)).insert
            s.loop2Id (makeLoop2Fun s fd)) m).get? g = m.get? g
  | [], _, _ => rfl
  | s :: rest, m, hne => by
    simp only [List.foldl_cons]
    have hs := hne s List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.orig ≠ g ∧ x.loop1Id ≠ g ∧ x.loop2Id ≠ g :=
      fun x hx => hne x (List.mem_cons_of_mem _ hx)
    rw [applySpecs_foldl_other P g rest _ hrest]
    cases P.fun? s.orig with
    | none => rfl
    | some fd =>
      rw [nm_get?_insert_ne (Ne.symm hs.2.2), nm_get?_insert_ne (Ne.symm hs.2.1),
          nm_get?_insert_ne (Ne.symm hs.1)]

private theorem applySpecs_fun?_other {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {g : FunId} (hg : g < P.size) (hnot : ∀ s ∈ specs, s.orig ≠ g) :
    (applySpecs P specs).fun? g = P.fun? g := by
  change (applySpecs P specs).funs.get? g = P.funs.get? g
  unfold applySpecs
  dsimp only
  apply applySpecs_foldl_other P g specs P.funs
  intro s hs
  obtain ⟨_, h1, h2, _⟩ := specsOk_entry hok hs
  exact ⟨hnot s hs, Nat.ne_of_gt (Nat.lt_of_lt_of_le hg h1), Nat.ne_of_gt (Nat.lt_of_lt_of_le hg h2)⟩

private theorem allDistinct_flatMap_pair_ne :
    ∀ {specs : List Spec} {s t : Spec},
      SpecInline.allDistinct (specs.flatMap fun x => [x.loop1Id, x.loop2Id]) = true →
      s ∈ specs → t ∈ specs → s ≠ t →
      s.loop1Id ≠ t.loop1Id ∧ s.loop1Id ≠ t.loop2Id ∧ s.loop2Id ≠ t.loop1Id ∧ s.loop2Id ≠ t.loop2Id
  | [], _, _, _, hs, _, _ => nomatch hs
  | x :: xs, s, t, hdist, hs, ht, hne => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdist
    obtain ⟨⟨_, h1not⟩, h2not, hrest⟩ := hdist
    have hmem_not : ∀ (v : FunId), (xs.flatMap fun y => [y.loop1Id, y.loop2Id]).contains v = false →
        ∀ y ∈ xs, v ≠ y.loop1Id ∧ v ≠ y.loop2Id := by
      intro v hnc y hy
      constructor
      · intro heq; subst heq
        have hm : y.loop1Id ∈ xs.flatMap fun z => [z.loop1Id, z.loop2Id] :=
          List.mem_flatMap.mpr ⟨y, hy, List.mem_cons_self⟩
        have hc := List.contains_iff_mem.mpr hm; rw [hnc] at hc; cases hc
      · intro heq; subst heq
        have hm : y.loop2Id ∈ xs.flatMap fun z => [z.loop1Id, z.loop2Id] :=
          List.mem_flatMap.mpr ⟨y, hy, List.mem_cons_of_mem _ List.mem_cons_self⟩
        have hc := List.contains_iff_mem.mpr hm; rw [hnc] at hc; cases hc
    rcases List.mem_cons.mp hs with rfl | hs'
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact absurd rfl hne
      · have h1 := hmem_not s.loop1Id h1not t ht'
        have h2 := hmem_not s.loop2Id h2not t ht'
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · have h1 := hmem_not t.loop1Id h1not s hs'
        have h2 := hmem_not t.loop2Id h2not s hs'
        exact ⟨Ne.symm h1.1, Ne.symm h2.1, Ne.symm h1.2, Ne.symm h2.2⟩
      · exact allDistinct_flatMap_pair_ne hrest hs' ht' hne

private theorem allDistinct_orig_ne :
    ∀ {specs : List Spec} {s t : Spec},
      SpecInline.allDistinct (specs.map (·.orig)) = true →
      s ∈ specs → t ∈ specs → s ≠ t → s.orig ≠ t.orig
  | [], _, _, _, hs, _, _ => nomatch hs
  | x :: xs, s, t, hdist, hs, ht, hne => by
    simp only [List.map_cons, SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    rcases List.mem_cons.mp hs with rfl | hs'
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact absurd rfl hne
      · intro heq
        have hm : s.orig ∈ xs.map (·.orig) := List.mem_map.mpr ⟨t, ht', heq.symm⟩
        have hc := List.contains_iff_mem.mpr hm; rw [hdist.1] at hc; cases hc
    · rcases List.mem_cons.mp ht with rfl | ht'
      · intro heq
        have hm : t.orig ∈ xs.map (·.orig) := List.mem_map.mpr ⟨s, hs', heq⟩
        have hc := List.contains_iff_mem.mpr hm; rw [hdist.1] at hc; cases hc
      · exact allDistinct_orig_ne hdist.2 hs' ht' hne

private theorem allDistinct_orig_not_mem_post :
    ∀ (a b : List Spec) (y : Spec),
      SpecInline.allDistinct ((a ++ y :: b).map (·.orig)) = true → y ∉ b
  | [], b, y, hd, hm => by
    simp only [List.nil_append, List.map_cons, SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
    have hmem : y.orig ∈ b.map (·.orig) := List.mem_map.mpr ⟨y, hm, rfl⟩
    have hc : (b.map (·.orig)).contains y.orig = true := List.contains_iff_mem.mpr hmem
    rw [hd.1] at hc; cases hc
  | _ :: a, b, y, hd, hm => by
    simp only [List.cons_append, List.map_cons, SpecInline.allDistinct, Bool.and_eq_true] at hd
    exact allDistinct_orig_not_mem_post a b y hd.2 hm

private theorem applySpecs_fun?_spec_aux (P : Program) (specs : List Spec)
    (hok : specsOk P specs = true) {s : Spec} (hs : s ∈ specs) :
    ∃ fd, P.fun? s.orig = some fd ∧
      (applySpecs P specs).fun? s.orig = some (makeWrapperFun s fd) ∧
      (applySpecs P specs).fun? s.loop1Id = some (makeLoop1Fun s fd) ∧
      (applySpecs P specs).fun? s.loop2Id = some (makeLoop2Fun s fd) := by
  obtain ⟨hsOrig, hsL1, hsL2, h12, _, _, fd, hfd, _⟩ := specsOk_entry hok hs
  have hokOrig : SpecInline.allDistinct (specs.map (·.orig)) = true := by
    simp only [specsOk, Bool.and_eq_true] at hok; exact hok.1.2
  have hokPair : SpecInline.allDistinct (specs.flatMap fun x => [x.loop1Id, x.loop2Id]) = true := by
    simp only [specsOk, Bool.and_eq_true] at hok; exact hok.2
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hs
  have hnePost : ∀ x ∈ post, x ≠ s := by
    intro x hx heq; subst heq
    exact allDistinct_orig_not_mem_post pre post x (hsp ▸ hokOrig) hx
  refine ⟨fd, hfd, ?_, ?_, ?_⟩
  · have hdisj : ∀ x ∈ post, x.orig ≠ s.orig ∧ x.loop1Id ≠ s.orig ∧ x.loop2Id ≠ s.orig := by
      intro x hx
      have hxMem : x ∈ specs := hsp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      obtain ⟨_, hxL1, hxL2, _⟩ := specsOk_entry hok hxMem
      exact ⟨allDistinct_orig_ne hokOrig hxMem hs (hnePost x hx),
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hsOrig hxL1),
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hsOrig hxL2)⟩
    change (applySpecs P specs).funs.get? s.orig = _
    unfold applySpecs; dsimp only
    rw [hsp, List.foldl_append, List.foldl_cons]
    refine (applySpecs_foldl_other P s.orig post _ hdisj).trans ?_
    rw [hfd]
    rw [nm_get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsOrig hsL2)),
        nm_get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsOrig hsL1)),
        nm_get?_insert_self]
  · have hdisj : ∀ x ∈ post, x.orig ≠ s.loop1Id ∧ x.loop1Id ≠ s.loop1Id ∧ x.loop2Id ≠ s.loop1Id := by
      intro x hx
      have hxMem : x ∈ specs := hsp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      obtain ⟨hxOrig, _, _, _⟩ := specsOk_entry hok hxMem
      have hfp := allDistinct_flatMap_pair_ne hokPair hxMem hs (hnePost x hx)
      exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le hxOrig hsL1), hfp.1, hfp.2.2.1⟩
    change (applySpecs P specs).funs.get? s.loop1Id = _
    unfold applySpecs; dsimp only
    rw [hsp, List.foldl_append, List.foldl_cons]
    refine (applySpecs_foldl_other P s.loop1Id post _ hdisj).trans ?_
    rw [hfd, nm_get?_insert_ne h12, nm_get?_insert_self]
  · have hdisj : ∀ x ∈ post, x.orig ≠ s.loop2Id ∧ x.loop1Id ≠ s.loop2Id ∧ x.loop2Id ≠ s.loop2Id := by
      intro x hx
      have hxMem : x ∈ specs := hsp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      obtain ⟨hxOrig, _, _, _⟩ := specsOk_entry hok hxMem
      have hfp := allDistinct_flatMap_pair_ne hokPair hxMem hs (hnePost x hx)
      exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le hxOrig hsL2), hfp.2.1, hfp.2.2.2⟩
    change (applySpecs P specs).funs.get? s.loop2Id = _
    unfold applySpecs; dsimp only
    rw [hsp, List.foldl_append, List.foldl_cons]
    refine (applySpecs_foldl_other P s.loop2Id post _ hdisj).trans ?_
    rw [hfd, nm_get?_insert_self]

/-! ### Accumulator stack semantics and `loop2` evaluation -/

private def buildAcc (consCtor nilCtor : Fir.CtorInfo) (pos : Nat) : List (List Val) → Val
  | [] => .ctor nilCtor []
  | fs :: rest => .ctor consCtor (fs.set pos (buildAcc consCtor nilCtor pos rest))

private def applyFrames (consCtor : Fir.CtorInfo) (pos : Nat) : List (List Val) → Val → Val
  | [], base => base
  | fs :: rest, base => applyFrames consCtor pos rest (.ctor consCtor (fs.set pos base))

private def FramesOk (arity : Nat) (frames : List (List Val)) : Prop :=
  ∀ fs ∈ frames, fs.length = arity

private def mapOk (f : Val → Val) : Result Val → Result Val
  | .ok v => .ok (f v)
  | .timeout => .timeout
  | .resource r => .resource r
  | .trap => .trap
  | .stuck => .stuck

private theorem eval_bindProjs (Q : Program) (k : Nat) (consCtor : Fir.CtorInfo) (fs : List Val) :
    ∀ (idx rem : Nat) (body : Code) (ρ : Env),
      ρ.get? 0 = some (.ctor consCtor fs) →
      idx + rem = fs.length →
      ∃ ρ',
        eval Q k ρ [] (bindProjs consCtor.key idx rem body) = eval Q k ρ' [] body ∧
        ρ'.get? 0 = ρ.get? 0 ∧
        ρ'.get? 1 = ρ.get? 1 ∧
        (∀ j, j < idx → ρ'.get? (2 + j) = ρ.get? (2 + j)) ∧
        (∀ j, idx ≤ j → j < idx + rem → ρ'.get? (2 + j) = fs[j]?)
  | _, 0, _, ρ, _, _ => ⟨ρ, rfl, rfl, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | idx, rem + 1, body, ρ, h0, hlen => by
    have hlt : idx < fs.length := by omega
    have hget : fs[idx]? = some fs[idx] := List.getElem?_eq_getElem hlt
    have hρ1_0 : (ρ.insert (2 + idx) fs[idx]).get? 0 = some (.ctor consCtor fs) := by
      rw [nm_get?_insert_ne (by omega), h0]
    obtain ⟨ρ', hev, h'0, h'1, hlt', hge'⟩ :=
      eval_bindProjs Q k consCtor fs (idx + 1) rem body (ρ.insert (2 + idx) fs[idx]) hρ1_0 (by omega)
    refine ⟨ρ', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [bindProjs]
      rw [eval_bind_proj]
      simp only [evalRhs, h0, Val.asCtor, ↓reduceIte, hget, Result.ofOption, Result.bind_ok]
      exact hev
    · rw [h'0, nm_get?_insert_ne (by omega)]
    · rw [h'1, nm_get?_insert_ne (by omega)]
    · intro j hj
      rw [hlt' j (by omega), nm_get?_insert_ne (by omega)]
    · intro j hj1 hj2
      by_cases heq : j = idx
      · subst heq
        rw [hlt' j (by omega), nm_get?_insert_self, hget]
      · exact hge' j (by omega) (by omega)

private theorem evalArgs_loop2_ctorArgs {ρ : Env} {fs : List Val} {base : Val} {pos : Nat}
    (h1 : ρ.get? 1 = some base) (hfs : ∀ j < fs.length, j ≠ pos → ρ.get? (2 + j) = fs[j]?) :
    ∀ (n : Nat), n ≤ fs.length →
      evalArgs ρ ((List.range n).map fun j => if j == pos then Arg.var 1 else Arg.var (2 + j)) =
        some ((fs.set pos base).take n) := by
  intro n; induction n with
  | zero => intro _; simp [evalArgs]
  | succ n ih =>
    intro hle
    have hrange : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    rw [hrange, List.map_append, List.map_singleton]
    have happ : ∀ (as bs : List Arg) (vs1 vs2 : List Val),
        evalArgs ρ as = some vs1 → evalArgs ρ bs = some vs2 →
        evalArgs ρ (as ++ bs) = some (vs1 ++ vs2) := by
      intro as bs vs1 vs2 h1' h2'
      induction as generalizing vs1 with
      | nil => simp [evalArgs] at h1'; subst h1'; exact h2'
      | cons a as ihA =>
        simp only [List.cons_append, evalArgs] at h1' ⊢
        cases ha : Arg.eval ρ a with
        | none => rw [ha] at h1'; cases h1'
        | some v =>
          rw [ha] at h1'
          cases has : evalArgs ρ as with
          | none => rw [has] at h1'; cases h1'
          | some vs' =>
            rw [has] at h1'; simp only [Option.some.injEq] at h1'; subst h1'
            rw [ihA vs' has]; rfl
    have hlast : Arg.eval ρ (if n == pos then Arg.var 1 else Arg.var (2 + n)) =
        some ((fs.set pos base)[n]'(by rw [List.length_set]; omega)) := by
      by_cases hnp : n = pos
      · subst hnp
        simp only [beq_self_eq_true, ↓reduceIte, Arg.eval, h1, List.getElem_set_self]
      · have hbf : (n == pos) = false := beq_false_of_ne hnp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Arg.eval, hfs n (by omega) hnp]
        rw [List.getElem_set_ne (Ne.symm hnp), List.getElem?_eq_getElem (by omega : n < fs.length)]
    have htake : (fs.set pos base).take (n + 1) =
        (fs.set pos base).take n ++ [(fs.set pos base)[n]'(by rw [List.length_set]; omega)] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; omega)]
    rw [htake]
    exact happ _ _ _ _ (ih (by omega)) (by simp only [evalArgs, hlast])

private theorem eval_loop2_step (P : Program) (specs : List Spec) (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) :
    ∀ (frames : List (List Val)) (base : Val) (k : Nat),
      FramesOk s.consCtor.arity frames →
      (frames.length < k →
        evalCall (applySpecs P specs) k s.loop2Id [buildAcc s.consCtor s.nilCtor s.pos frames, base] =
          .ok (applyFrames s.consCtor s.pos frames base)) ∧
      (evalCall (applySpecs P specs) k s.loop2Id [buildAcc s.consCtor s.nilCtor s.pos frames, base] = .timeout ∨
        evalCall (applySpecs P specs) k s.loop2Id [buildAcc s.consCtor s.nilCtor s.pos frames, base] =
          .ok (applyFrames s.consCtor s.pos frames base)) := by
  obtain ⟨_, _, _, _, hvc, hvn, origFd, _, _⟩ := specsOk_entry hok hs
  obtain ⟨fd', _, _, _, hloop2⟩ := applySpecs_fun?_spec_aux P specs hok hs
  have hposLt : s.pos < s.consCtor.arity := by
    simp only [validConsCtor, Bool.and_eq_true, decide_eq_true_eq] at hvc; exact hvc.1.1.1.1.1.2
  have hkeyNe : s.nilCtor.key ≠ s.consCtor.key := by
    simp only [validNilCtor, Bool.and_eq_true, bne_iff_ne] at hvn; exact hvn.1.1.2
  intro frames; induction frames with
  | nil =>
    intro base k _
    cases k with
    | zero =>
      refine ⟨fun h => by omega, Or.inl ?_⟩
      simp [evalCall, hloop2, makeLoop2Fun]
    | succ k0 =>
      have hev : evalCall (applySpecs P specs) (k0 + 1) s.loop2Id
          [buildAcc s.consCtor s.nilCtor s.pos [], base] = .ok base := by
        simp only [evalCall, hloop2, makeLoop2Fun, List.length_cons, List.length_nil, ↓reduceIte,
          List.map_cons, List.map_nil, bindAll, buildAcc]
        rw [eval_case]
        simp only [nm_get?_insert_ne (by omega : (0 : Nat) ≠ 1), nm_get?_insert_self,
          Result.ofOption, Result.bind_ok, Val.asCtor, evalAlts, ↓reduceIte]
        rw [eval_ret]
        simp [Arg.eval, nm_get?_insert_self, Result.ofOption]
      exact ⟨fun _ => hev, Or.inr hev⟩
  | cons fs rest ih =>
    intro base k hokF
    have hflen : fs.length = s.consCtor.arity := hokF fs List.mem_cons_self
    have hokR : FramesOk s.consCtor.arity rest := fun x hx => hokF x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero =>
      refine ⟨fun h => by omega, Or.inl ?_⟩
      simp [evalCall, hloop2, makeLoop2Fun]
    | succ k0 =>
      have hstep :
          evalCall (applySpecs P specs) (k0 + 1) s.loop2Id
            [buildAcc s.consCtor s.nilCtor s.pos (fs :: rest), base] =
          evalCall (applySpecs P specs) k0 s.loop2Id
            [buildAcc s.consCtor s.nilCtor s.pos rest, .ctor s.consCtor (fs.set s.pos base)] := by
        have hLHS :
            evalCall (applySpecs P specs) (k0 + 1) s.loop2Id
              [buildAcc s.consCtor s.nilCtor s.pos (fs :: rest), base] =
            eval (applySpecs P specs) k0
              ((Src.NatMap.leaf.insert 0 (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos rest)))).insert 1 base)
              [] (.case 0 [.mk s.nilCtor.key (.ret (.var 1)), .mk s.consCtor.key (makeLoop2ConsBody s)] none) := by
          simp only [evalCall, hloop2, makeLoop2Fun, List.length_cons, List.length_nil, ↓reduceIte,
            List.map_cons, List.map_nil, bindAll, buildAcc]
        rw [hLHS, eval_case]
        have h0 : ((Src.NatMap.leaf.insert 0 (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos rest)))).insert 1 base).get? 0 =
            some (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos rest))) := by
          rw [nm_get?_insert_ne (by omega), nm_get?_insert_self]
        have h1 : ((Src.NatMap.leaf.insert 0 (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos rest)))).insert 1 base).get? 1 =
            some base := nm_get?_insert_self _ _ _
        simp only [h0, Result.ofOption, Result.bind_ok, Val.asCtor, evalAlts, hkeyNe, ↓reduceIte]
        unfold makeLoop2ConsBody
        obtain ⟨ρ', hevP, _, h'1, _, hge'⟩ := eval_bindProjs (applySpecs P specs) k0 s.consCtor
          (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos rest)) 0 s.consCtor.arity _ _
          h0 (by rw [List.length_set]; omega)
        rw [hevP, eval_bind_ctor]
        have hfs' : ∀ j < fs.length, j ≠ s.pos → ρ'.get? (2 + j) = fs[j]? := by
          intro j hj hne
          rw [hge' j (Nat.zero_le _) (by omega), List.getElem?_set_ne (Ne.symm hne)]
        have hargs := evalArgs_loop2_ctorArgs (h'1.trans h1) hfs' s.consCtor.arity (by omega)
        have htakeAll : (fs.set s.pos base).take s.consCtor.arity = fs.set s.pos base :=
          List.take_of_length_le (by rw [List.length_set]; omega)
        rw [htakeAll] at hargs
        simp only [evalRhs, hargs, List.length_set, hflen, ↓reduceIte, Result.bind_ok]
        rw [eval_tcall]
        have hposGet : ρ'.get? (2 + s.pos) = some (buildAcc s.consCtor s.nilCtor s.pos rest) := by
          rw [hge' s.pos (Nat.zero_le _) (by omega), List.getElem?_set_self (by omega)]
        simp only [evalArgs, Arg.eval, nm_get?_insert_ne (by omega : 2 + s.pos ≠ 2 + s.consCtor.arity),
          hposGet, nm_get?_insert_self, Result.ofOption, Result.bind_ok]
      rw [hstep]
      have hih := ih (.ctor s.consCtor (fs.set s.pos base)) k0 hokR
      exact ⟨fun hlt => hih.1 (by simp at hlt; omega), hih.2⟩

/-! ### Freshness, boundness, and TRMC leaf evaluation helpers -/

private def EnvLt (bound : Var) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, x < bound → ρ₁.get? x = ρ₂.get? x

private theorem envLt_insert_lt {b : Var} {ρ₁ ρ₂ : Env} (h : EnvLt b ρ₁ ρ₂)
    {x : Var} (v : Val) : EnvLt b (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact h y hy

private theorem envLt_insert_ge_right {b : Var} {ρ₁ ρ₂ : Env} (h : EnvLt b ρ₁ ρ₂)
    {x : Var} (hx : b ≤ x) (v : Val) : EnvLt b ρ₁ (ρ₂.insert x v) := by
  intro y hy
  rw [nm_get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hx))]
  exact h y hy

private theorem envLt_evalArg {b : Var} {ρ₁ ρ₂ : Env} (h : EnvLt b ρ₁ ρ₂) {a : Arg}
    (ha : CafHoist.maxArgVar a < b) : Arg.eval ρ₁ a = Arg.eval ρ₂ a := by
  cases a with
  | var x => exact h x (by simpa [CafHoist.maxArgVar] using ha)
  | lit _ | erased => rfl

private theorem envLt_evalArgs {b : Var} {ρ₁ ρ₂ : Env} (h : EnvLt b ρ₁ ρ₂) :
    ∀ {as : List Arg}, CafHoist.maxArgsVar as < b → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: as, hlt => by
    simp only [CafHoist.maxArgsVar, Nat.max_lt] at hlt
    simp only [evalArgs, envLt_evalArg h hlt.1, envLt_evalArgs h hlt.2]

private theorem envLt_evalRhs {P : Program} {b : Var} {ρ₁ ρ₂ : Env} (h : EnvLt b ρ₁ ρ₂) {r : Rhs}
    (hr : CafHoist.maxRhsVar r < b) : evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, envLt_evalArg h (by simpa [CafHoist.maxRhsVar] using hr)]
  | ctor ci as => simp only [evalRhs, envLt_evalArgs h (by simpa [CafHoist.maxRhsVar] using hr)]
  | proj y ck i => simp only [evalRhs, h y (by simpa [CafHoist.maxRhsVar] using hr)]
  | prim op as => simp only [evalRhs, envLt_evalArgs h (by simpa [CafHoist.maxRhsVar] using hr)]
  | call _ _ => rfl

private theorem freshBase_gt_body (fd : Fun) : CafHoist.maxCodeVar fd.body < CafHoist.freshBase fd := by
  dsimp only [CafHoist.freshBase]
  omega

private theorem foldl_max_param_ge :
    ∀ (ps : List (Var × Fir.Rep)) (acc : Nat), acc ≤ ps.foldl (fun a p => Nat.max a p.1) acc
  | [], acc => Nat.le_refl acc
  | p :: ps, acc => Nat.le_trans (Nat.le_max_left acc p.1) (foldl_max_param_ge ps (Nat.max acc p.1))

private theorem foldl_max_param_mem :
    ∀ {ps : List (Var × Fir.Rep)} {acc : Nat} {p : Var × Fir.Rep},
      p ∈ ps → p.1 ≤ ps.foldl (fun a q => Nat.max a q.1) acc
  | [], _, _, h => nomatch h
  | q :: qs, acc, p, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right acc p.1) (foldl_max_param_ge qs (Nat.max acc p.1))
    · exact foldl_max_param_mem ht

private theorem freshBase_gt_param (fd : Fun) {p : Var × Fir.Rep} (hp : p ∈ fd.params) :
    p.1 < CafHoist.freshBase fd := by
  have hmem := foldl_max_param_mem (acc := 0) hp
  have h1 : p.1 ≤ fd.params.foldl (fun m (x : Var × Fir.Rep) => max m x.1) 0 := hmem
  have h2 : fd.params.foldl (fun m (x : Var × Fir.Rep) => max m x.1) 0 <
      Nat.max fd.vars (Nat.max (fd.params.foldl (fun m (x : Var × Fir.Rep) => max m x.1) 0)
        (Nat.max (fd.letContracts.foldl (fun m (x : Var × Ixon.V3.LetMode) => max m x.1) 0) (CafHoist.maxCodeVar fd.body)) + 1) := by
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  exact Nat.lt_of_le_of_lt h1 h2

private def BoundOk (bound : Src.NatSet) (ρ : Env) : Prop :=
  ∀ x, bound.contains x = true → (ρ.get? x).isSome = true

private theorem boundOk_insert {bound : Src.NatSet} {ρ : Env} (h : BoundOk bound ρ) (x : Var) (v : Val) :
    BoundOk (bound.insert x) (ρ.insert x v) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self]; rfl
  · rw [nm_get?_insert_ne hyx]
    apply h y
    unfold Src.NatSet.insert Src.NatMap.contains at hy
    rw [nm_get?_insert_ne hyx] at hy
    exact hy

private theorem boundOk_bindAll :
    ∀ (ps : List Var) (vs : List Val) (bound : Src.NatSet) (ρ : Env),
      vs.length = ps.length → BoundOk bound ρ →
      BoundOk (insertVars bound ps) (bindAll ρ ps vs)
  | [], [], _, _, _, h => h
  | p :: ps, v :: vs, bound, ρ, hlen, h =>
    boundOk_bindAll ps vs (bound.insert p) (ρ.insert p v) (Nat.succ.inj hlen) (boundOk_insert h p v)
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h

private theorem evalArgs_append_one {ρ : Env} {as : List Arg} {vs : List Val} {a : Arg} {v : Val}
    (has : evalArgs ρ as = some vs) (ha : Arg.eval ρ a = some v) :
    evalArgs ρ (as ++ [a]) = some (vs ++ [v]) := by
  induction as generalizing vs with
  | nil => simp [evalArgs] at has; subst has; simp [evalArgs, ha]
  | cons a0 as ih =>
    simp only [List.cons_append, evalArgs] at has ⊢
    cases h0 : Arg.eval ρ a0 with
    | none => rw [h0] at has; cases has
    | some v0 =>
      rw [h0] at has
      cases hr : evalArgs ρ as with
      | none => rw [hr] at has; cases has
      | some vs' =>
        rw [hr] at has; simp only [Option.some.injEq] at has; subst has
        rw [ih hr]; rfl

private theorem evalArgs_append_one_none {ρ : Env} {as : List Arg} {a : Arg}
    (has : evalArgs ρ as = none) :
    evalArgs ρ (as ++ [a]) = none := by
  induction as with
  | nil => simp [evalArgs] at has
  | cons a0 as ih =>
    simp only [List.cons_append, evalArgs] at has ⊢
    cases h0 : Arg.eval ρ a0 with
    | none => rfl
    | some v0 =>
      rw [h0] at has
      cases hr : evalArgs ρ as with
      | none => rw [ih hr]
      | some _ => rw [hr] at has; cases has

private theorem evalArgs_vars_bindAll :
    ∀ (ps : List Var) (vs : List Val) (ρ : Env),
      vs.length = ps.length → SpecInline.allDistinct ps = true →
      evalArgs (bindAll ρ ps vs) (ps.map Arg.var) = some vs
  | [], [], _, _, _ => rfl
  | p :: ps, v :: vs, ρ, hlen, hdist => by
    simp only [SpecInline.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hpnot : p ∉ ps := fun h => by
      have := List.contains_iff_mem.mpr h; rw [hdist.1] at this; cases this
    simp only [List.map_cons, bindAll, evalArgs, Arg.eval]
    rw [bindAll_get?_not_mem hpnot, nm_get?_insert_self,
      evalArgs_vars_bindAll ps vs (ρ.insert p v) (Nat.succ.inj hlen) hdist.2]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

private theorem otherArgsBound_eval {bound : Src.NatSet} {pos : Nat} {r accVar : Var}
    {ρ₁ ρ₂ : Env} {accVal : Val}
    (hb : BoundOk bound ρ₁) (hρ : EnvLt accVar ρ₁ ρ₂) (hacc : ρ₂.get? accVar = some accVal) :
    ∀ {cargs : List Arg},
      CafHoist.maxArgsVar cargs < accVar →
      pos < cargs.length →
      otherArgsBound bound pos r cargs = true →
      ∃ fs : List Val, fs.length = cargs.length ∧
        evalArgs ρ₂ (cargs.set pos (.var accVar)) = some (fs.set pos accVal) ∧
        ∀ rv : Val, evalArgs (ρ₁.insert r rv) cargs = some (fs.set pos rv) := by
  intro cargs hmax hpos hob
  have hall : ∀ (j : Nat) (hj : j < cargs.length),
      if j = pos then cargs[j] = .var r
      else match cargs[j] with
        | .var v => v ≠ r ∧ bound.contains v = true
        | _ => True := by
    intro j hj
    simp only [otherArgsBound, List.all_eq_true] at hob
    have hmem : (cargs[j], j) ∈ cargs.zipIdx := by
      have hlen : (cargs.zipIdx).length = cargs.length := List.length_zipIdx
      have hget : (cargs.zipIdx)[j]'(by omega) = (cargs[j], j) := by simp
      rw [← hget]; exact List.getElem_mem _
    have h := hob (cargs[j], j) hmem
    by_cases hjp : j = pos
    · subst hjp; simpa using h
    · have hbf : (j == pos) = false := beq_false_of_ne hjp
      simp only [hjp, ↓reduceIte, hbf, Bool.false_eq_true] at h ⊢
      cases hc : cargs[j] with
      | lit _ | erased => trivial
      | var v =>
        rw [hc] at h
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        exact h
  have hvarLt : ∀ (j : Nat) (hj : j < cargs.length), CafHoist.maxArgVar cargs[j] < accVar := by
    intro j hj
    have haux : ∀ (xs : List Arg) (a : Arg), a ∈ xs → CafHoist.maxArgVar a ≤ CafHoist.maxArgsVar xs := by
      intro xs; induction xs with
      | nil => intro _ h; nomatch h
      | cons x xs ih =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ht
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih a ht) (Nat.le_max_right _ _)
    exact Nat.lt_of_le_of_lt (haux cargs cargs[j] (List.getElem_mem hj)) hmax
  -- Build `fs` of length `cargs.length` by evaluating each element in `ρ₁` (using `.lit (.nat 0)` at `pos`).
  let evalOne (a : Arg) : Val := (Arg.eval ρ₁ a).getD (.lit (.nat 0))
  let fs : List Val := cargs.map evalOne
  refine ⟨fs, List.length_map .., ?_, ?_⟩
  · -- Show `evalArgs ρ₂ (cargs.set pos (.var accVar)) = some (fs.set pos accVal)`
    have hlist : ∀ (as : List Arg) (vs : List Val) (hl : as.length = vs.length),
        (∀ j (hj : j < as.length), Arg.eval ρ₂ as[j] = some (vs[j]'(by omega))) →
        evalArgs ρ₂ as = some vs := by
      intro as; induction as with
      | nil => intro vs hl _; cases vs with | nil => rfl | cons _ _ => simp at hl
      | cons a as ih =>
        intro vs hl hget
        cases vs with
        | nil => simp at hl
        | cons v vs =>
          simp only [evalArgs]
          have h0 := hget 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          rw [h0, ih vs (Nat.succ.inj hl) (fun j hj => hget (j + 1) (Nat.succ_lt_succ hj))]
    apply hlist _ _ (by simp [fs])
    intro j hj
    have hjc : j < cargs.length := by simpa using hj
    by_cases hjp : j = pos
    · subst hjp
      simp only [List.getElem_set_self, Arg.eval, hacc]
    · simp only [List.getElem_set_ne (Ne.symm hjp)]
      have harg := hall j hjc
      simp only [hjp, ↓reduceIte] at harg
      rw [← envLt_evalArg hρ (hvarLt j hjc)]
      cases hcj : cargs[j] with
      | lit l => simp [fs, evalOne, hcj, Arg.eval]
      | erased => simp [fs, evalOne, hcj, Arg.eval]
      | var v =>
        rw [hcj] at harg
        have hsome := hb v harg.2
        cases hv : ρ₁.get? v with
        | none => rw [hv] at hsome; cases hsome
        | some val => simp [fs, evalOne, hcj, Arg.eval, hv]
  · intro rv
    have hlist : ∀ (as : List Arg) (vs : List Val) (hl : as.length = vs.length),
        (∀ j (hj : j < as.length), Arg.eval (ρ₁.insert r rv) as[j] = some (vs[j]'(by omega))) →
        evalArgs (ρ₁.insert r rv) as = some vs := by
      intro as; induction as with
      | nil => intro vs hl _; cases vs with | nil => rfl | cons _ _ => simp at hl
      | cons a as ih =>
        intro vs hl hget
        cases vs with
        | nil => simp at hl
        | cons v vs =>
          simp only [evalArgs]
          have h0 := hget 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          rw [h0, ih vs (Nat.succ.inj hl) (fun j hj => hget (j + 1) (Nat.succ_lt_succ hj))]
    apply hlist _ _ (by simp [fs])
    intro j hj
    by_cases hjp : j = pos
    · subst hjp
      have harg := hall j hj
      simp only [↓reduceIte] at harg
      simp only [harg, List.getElem_set_self, Arg.eval, nm_get?_insert_self]
    · simp only [List.getElem_set_ne (Ne.symm hjp)]
      have harg := hall j hj
      simp only [hjp, ↓reduceIte] at harg
      cases hcj : cargs[j] with
      | lit l => simp [fs, evalOne, hcj, Arg.eval]
      | erased => simp [fs, evalOne, hcj, Arg.eval]
      | var v =>
        rw [hcj] at harg
        have hsome := hb v harg.2
        cases hv : ρ₁.get? v with
        | none => rw [hv] at hsome; cases hsome
        | some val =>
          simp only [fs, evalOne, List.getElem_map, hcj, Arg.eval, nm_get?_insert_ne harg.1, hv, Option.getD_some]

/-! ### Forward simulation for `Trmc` -/

private theorem eval_forward_plain (P : Program) (specs : List Spec) (k : Nat)
    (hCall : ∀ g vs, g < P.size → evalCall P k g vs ≠ .timeout →
      ∃ k', evalCall (applySpecs P specs) k' g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J,
      (directCallees c).all (· < P.size) = true →
      (∀ e ∈ J, (directCallees e.body).all (· < P.size) = true) →
      eval P k0 ρ J c ≠ .timeout →
      ∃ k', eval (applySpecs P specs) k' ρ J c = eval P k0 ρ J c) :
    ∀ m c ρ J, c.size + jweight J ≤ m →
      (directCallees c).all (· < P.size) = true →
      (∀ e ∈ J, (directCallees e.body).all (· < P.size) = true) →
      eval P k ρ J c ≠ .timeout →
      ∃ k', eval (applySpecs P specs) k' ρ J c = eval P k ρ J c := by
  intro m; induction m with
  | zero => intro c _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J hm hcb hJ hnt
    cases c with
    | bind x r body =>
      have hbodySz : body.size + jweight J ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
        rw [eval_bindCall] at hnt
        cases hev : evalArgs ρ as with
        | none => exact ⟨0, by rw [eval_bindCall, eval_bindCall, hev]; rfl⟩
        | some vs =>
          rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
          have hcn : evalCall P k g vs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
          obtain ⟨k1, hk1⟩ := hCall g vs hcb.1 hcn
          cases hcg : evalCall P k g vs with
          | timeout => exact absurd hcg hcn
          | stuck | trap | resource _ =>
            refine ⟨k1, ?_⟩
            rw [eval_bindCall, eval_bindCall, hev]; simp only [Result.ofOption, Result.bind_ok, hk1, hcg]; rfl
          | ok v =>
            rw [hcg] at hnt; simp only [Result.bind_ok] at hnt
            obtain ⟨k2, hk2⟩ := ih body (ρ.insert x v) J hbodySz hcb.2 hJ hnt
            let k' := Nat.max k1 k2
            have hk1' : evalCall (applySpecs P specs) k' g vs = .ok v :=
              (evalCall_mono (applySpecs P specs) g vs (Nat.le_max_left k1 k2)
                (show evalCall (applySpecs P specs) k1 g vs ≠ .timeout by rw [hk1, hcg]; intro h; cases h)).trans (hk1.trans hcg)
            have hk2' : eval (applySpecs P specs) k' (ρ.insert x v) J body = eval P k (ρ.insert x v) J body :=
              (eval_mono (applySpecs P specs) (ρ.insert x v) J body (Nat.le_max_right k1 k2)
                (show eval (applySpecs P specs) k2 (ρ.insert x v) J body ≠ .timeout by rw [hk2]; exact hnt)).trans hk2
            refine ⟨k', ?_⟩
            rw [eval_bindCall, eval_bindCall, hev]; simp only [Result.ofOption, Result.bind_ok, hk1', hcg, hk2']
      | arg a =>
        simp only [directCallees] at hcb
        rw [eval_bind_arg] at hnt
        cases hr : evalRhs P ρ (.arg a) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (ρ.insert x v) J hbodySz hcb hJ hnt
          exact ⟨k', by rw [eval_bind_arg, eval_bind_arg, evalRhs_applySpecs, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_arg, eval_bind_arg, evalRhs_applySpecs, hr]; rfl⟩
      | ctor ci as =>
        simp only [directCallees] at hcb
        rw [eval_bind_ctor] at hnt
        cases hr : evalRhs P ρ (.ctor ci as) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (ρ.insert x v) J hbodySz hcb hJ hnt
          exact ⟨k', by rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, hr]; rfl⟩
      | proj y ck i =>
        simp only [directCallees] at hcb
        rw [eval_bind_proj] at hnt
        cases hr : evalRhs P ρ (.proj y ck i) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (ρ.insert x v) J hbodySz hcb hJ hnt
          exact ⟨k', by rw [eval_bind_proj, eval_bind_proj, evalRhs_applySpecs, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_proj, eval_bind_proj, evalRhs_applySpecs, hr]; rfl⟩
      | prim op as =>
        simp only [directCallees] at hcb
        rw [eval_bind_prim] at hnt
        cases hr : evalRhs P ρ (.prim op as) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (ρ.insert x v) J hbodySz hcb hJ hnt
          exact ⟨k', by rw [eval_bind_prim, eval_bind_prim, evalRhs_applySpecs, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_prim, eval_bind_prim, evalRhs_applySpecs, hr]; rfl⟩
    | jp j ps rec b body =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      rw [eval_jp] at hnt
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      have hJ' : ∀ e ∈ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J),
          (directCallees e.body).all (· < P.size) = true := by
        intro e he; rcases List.mem_cons.mp he with rfl | ht; exact hcb.1; exact hJ e ht
      obtain ⟨k', hk'⟩ := ih body ρ _ hsz hcb.2 hJ' hnt
      exact ⟨k', by rw [eval_jp, eval_jp]; exact hk'⟩
    | jmp j as =>
      rw [eval_jmp] at hnt
      cases hl : lookupJ j J with
      | none => exact ⟨0, by rw [eval_jmp, eval_jmp, hl]; rfl⟩
      | some p =>
        obtain ⟨e, rest⟩ := p; rw [hl] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
        cases hev : evalArgs ρ as with
        | none => exact ⟨0, by rw [eval_jmp, eval_jmp, hl, hev]; rfl⟩
        | some vs =>
          rw [hev] at hnt; simp only [Result.bind_ok, jumpTo] at hnt
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte] at hnt
            have hlookupMem : ∀ (J0 : List JEntry), (∀ x ∈ J0, (directCallees x.body).all (· < P.size) = true) →
                lookupJ j J0 = some (e, rest) →
                (directCallees e.body).all (· < P.size) = true ∧
                ∀ x ∈ e.after rest, (directCallees x.body).all (· < P.size) = true := by
              intro J0; induction J0 with
              | nil => intro _ h; simp [lookupJ] at h
              | cons e0 r0 ih0 =>
                intro hJ0 hl0; simp only [lookupJ] at hl0
                by_cases hid : e0.id = j
                · simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl0
                  obtain ⟨rfl, rfl⟩ := hl0
                  refine ⟨hJ0 e0 List.mem_cons_self, fun x hx => ?_⟩
                  unfold JEntry.after at hx; split at hx
                  · rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hJ0 e0 List.mem_cons_self
                    · exact hJ0 x (List.mem_cons_of_mem _ hx')
                  · exact hJ0 x (List.mem_cons_of_mem _ hx)
                · simp only [hid, ↓reduceIte] at hl0
                  exact ih0 (fun x hx => hJ0 x (List.mem_cons_of_mem _ hx)) hl0
            obtain ⟨heBody, hJ'⟩ := hlookupMem J hJ hl
            cases hch : e.charged with
            | true =>
              rw [hch] at hnt
              cases k with
              | zero => exact absurd rfl hnt
              | succ k0 =>
                obtain ⟨k', hk'⟩ := hSmall k0 rfl e.body (bindAll e.env e.params vs) (e.after rest) heBody hJ' hnt
                exact ⟨k' + 1, by rw [eval_jmp, eval_jmp, hl, hev]; simp [Result.ofOption, jumpTo, hlen, hch, hk']⟩
            | false =>
              rw [hch] at hnt
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              obtain ⟨k', hk'⟩ := ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega) heBody hJ' hnt
              exact ⟨k', by rw [eval_jmp, eval_jmp, hl, hev]; simp [Result.ofOption, jumpTo, hlen, hch, hk']⟩
          · exact ⟨0, by rw [eval_jmp, eval_jmp, hl, hev]; simp [Result.ofOption, jumpTo, hlen]⟩
    | case s alts d =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      rw [eval_case] at hnt
      cases hs : ρ.get? s with
      | none => exact ⟨0, by rw [eval_case, eval_case, hs]; rfl⟩
      | some v =>
        rw [hs] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
        cases hac : v.asCtor P.known with
        | none => exact ⟨0, by rw [eval_case, eval_case, applySpecs_known, hs]; simp [Result.ofOption, hac]⟩
        | some kv =>
          obtain ⟨key, _⟩ := kv; rw [hac] at hnt
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              (directCalleesAlts as').all (· < P.size) = true →
              evalAlts P k ρ J key as' d ≠ .timeout →
              ∃ k', evalAlts (applySpecs P specs) k' ρ J key as' d = evalAlts P k ρ J key as' d := by
            intro as'; induction as' with
            | nil =>
              intro hsz _ hnt'
              cases d with
              | none => exact ⟨0, by simp only [evalAlts]⟩
              | some dc =>
                simp only [directCalleesOpt] at hcb
                simp only [evalAlts] at hnt' ⊢
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega) hcb.2 hJ hnt'
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz ha hnt'
                simp only [directCalleesAlts, all_append, Bool.and_eq_true] at ha
                simp only [evalAlts] at hnt' ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega) ha.1 hJ hnt'
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ihA (by simp [Code.altsSize] at hsz; omega) ha.2 hnt'
          obtain ⟨k', hk'⟩ := hAlts alts (by simp [Code.size] at hm; omega) hcb.1 hnt
          exact ⟨k', by rw [eval_case, eval_case, applySpecs_known, hs]; simp [Result.ofOption, hac, hk']⟩
    | ret a => exact ⟨0, by rw [eval_ret, eval_ret]⟩
    | tcall g as =>
      simp only [directCallees, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hcb
      rw [eval_tcall] at hnt
      cases hev : evalArgs ρ as with
      | none => exact ⟨0, by rw [eval_tcall, eval_tcall, hev]; rfl⟩
      | some vs =>
        rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
        obtain ⟨k', hk'⟩ := hCall g vs hcb hnt
        exact ⟨k', by rw [eval_tcall, eval_tcall, hev]; simp [Result.ofOption, hk']⟩
    | trap => exact ⟨0, by rw [eval_trap, eval_trap]⟩

private theorem eval_forward_loop1_aux (P : Program) (specs : List Spec) (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) {fd : Fun} (hfd : P.fun? s.orig = some fd) (k : Nat)
    (hCall : ∀ g vs, g < P.size → evalCall P k g vs ≠ .timeout →
      ∃ k', evalCall (applySpecs P specs) k' g vs = evalCall P k g vs)
    (hSelf : ∀ vs, evalCall P k s.orig vs ≠ .timeout →
      ∀ frames, FramesOk s.consCtor.arity frames →
        ∃ k', evalCall (applySpecs P specs) k' s.loop1Id
          (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
          mapOk (applyFrames s.consCtor s.pos frames) (evalCall P k s.orig vs)) :
    ∀ (m : Nat) (c : Code) (bound : Src.NatSet) (ρ₁ ρ₂ : Env) (frames : List (List Val)),
      c.size ≤ m →
      (checkTrmcBody s.orig fd.params.length s.consCtor s.pos bound c).1 = true →
      (directCallees c).all (· < P.size) = true →
      CafHoist.maxCodeVar c < s.accVar →
      BoundOk bound ρ₁ →
      EnvLt s.accVar ρ₁ ρ₂ →
      ρ₂.get? s.accVar = some (buildAcc s.consCtor s.nilCtor s.pos frames) →
      FramesOk s.consCtor.arity frames →
      eval P k ρ₁ [] c ≠ .timeout →
      ∃ k', eval (applySpecs P specs) k' ρ₂ [] (rewriteLoop1 s c) =
        mapOk (applyFrames s.consCtor s.pos frames) (eval P k ρ₁ [] c) := by
  obtain ⟨_, _, _, _, hvc, _, fd0, hfd0, haccEq, hnextEq, hbaseEq, _, _, _⟩ := specsOk_entry hok hs
  have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
  have hposLt : s.pos < s.consCtor.arity := by
    simp only [validConsCtor, Bool.and_eq_true, decide_eq_true_eq] at hvc; exact hvc.1.1.1.1.1.2
  intro m; induction m with
  | zero => intro c _ _ _ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c bound ρ₁ ρ₂ frames hm hchk hcb hmax hb hρ hacc hokF hnt
    cases c with
    | bind x r body =>
      have hbodySz : body.size ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g recArgs =>
        have hcallFall :
            (if g == s.orig then (false, false) else checkTrmcBody s.orig fd.params.length s.consCtor s.pos (bound.insert x) body).1 = true →
            rewriteLoop1 s (.bind x (.call g recArgs) body) = .bind x (.call g recArgs) (rewriteLoop1 s body) →
            ∃ k', eval (applySpecs P specs) k' ρ₂ [] (rewriteLoop1 s (.bind x (.call g recArgs) body)) =
              mapOk (applyFrames s.consCtor s.pos frames) (eval P k ρ₁ [] (.bind x (.call g recArgs) body)) := by
          intro hchkF hrwF
          rw [hrwF]
          by_cases hgf : g = s.orig
          · simp [hgf] at hchkF
          · have hne : (g == s.orig) = false := beq_false_of_ne hgf
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchkF
            simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
            simp only [CafHoist.maxCodeVar, CafHoist.maxRhsVar, Nat.max_lt] at hmax
            rw [eval_bindCall] at hnt
            cases hrec : evalArgs ρ₁ recArgs with
            | none => exact ⟨0, by rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]; rfl⟩
            | some rvs =>
              rw [hrec] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
              have hcn : evalCall P k g rvs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
              obtain ⟨k1, hk1⟩ := hCall g rvs hcb.1 hcn
              cases hcg : evalCall P k g rvs with
              | timeout => exact absurd hcg hcn
              | stuck | trap | resource _ =>
                exact ⟨k1, by rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]; simp [Result.ofOption, hk1, hcg, Result.bind, mapOk]⟩
              | ok v =>
                rw [hcg] at hnt; simp only [Result.bind_ok] at hnt
                obtain ⟨k2, hk2⟩ := ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
                  hbodySz hchkF hcb.2 hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
                  (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
                let k' := Nat.max k1 k2
                have hk1' : evalCall (applySpecs P specs) k' g rvs = .ok v :=
                  (evalCall_mono (applySpecs P specs) g rvs (Nat.le_max_left k1 k2)
                    (show evalCall (applySpecs P specs) k1 g rvs ≠ .timeout by rw [hk1, hcg]; intro h; cases h)).trans (hk1.trans hcg)
                have hk2' : eval (applySpecs P specs) k' (ρ₂.insert x v) [] (rewriteLoop1 s body) =
                    mapOk (applyFrames s.consCtor s.pos frames) (eval P k (ρ₁.insert x v) [] body) :=
                  (eval_mono (applySpecs P specs) (ρ₂.insert x v) [] (rewriteLoop1 s body) (Nat.le_max_right k1 k2)
                    (show eval (applySpecs P specs) k2 (ρ₂.insert x v) [] (rewriteLoop1 s body) ≠ .timeout by
                      rw [hk2]; cases he : eval P k (ρ₁.insert x v) [] body with | timeout => exact absurd he hnt | _ => intro h; cases h)).trans hk2
                exact ⟨k', by rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]; simp [Result.ofOption, hk1', hcg, hk2']⟩
        cases body with
        | bind res rhs2 body2 =>
          cases rhs2 with
          | ctor ci' cargs =>
            cases body2 with
            | ret retArg =>
              cases retArg with
              | var res' =>
                by_cases hgf : g = s.orig
                · subst hgf
                  simp only [checkTrmcBody, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
                  obtain ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, hxr⟩, hclen⟩, hob⟩ := hchk
                  simp only [rewriteLoop1, beq_self_eq_true, ↓reduceIte]
                  simp only [CafHoist.maxCodeVar, CafHoist.maxRhsVar, CafHoist.maxArgVar, Nat.max_lt] at hmax
                  have hrecMax : CafHoist.maxArgsVar recArgs < s.accVar := hmax.1.2
                  have hcargsMax : CafHoist.maxArgsVar cargs < s.accVar := hmax.2.1.2
                  obtain ⟨fs, hflen, hevC2, hevC1⟩ :=
                    otherArgsBound_eval hb hρ hacc hcargsMax (by omega) hob
                  have hfsAr : fs.length = s.consCtor.arity := hflen.trans hclen
                  have hokF' : FramesOk s.consCtor.arity (fs :: frames) := by
                    intro y hy; rcases List.mem_cons.mp hy with rfl | ht; exact hfsAr; exact hokF y ht
                  rw [eval_bindCall] at hnt
                  cases hrec : evalArgs ρ₁ recArgs with
                  | none =>
                    refine ⟨0, ?_⟩
                    rw [eval_bind_ctor]
                    simp only [evalRhs, hevC2, List.length_set, hfsAr, ↓reduceIte, Result.bind_ok]
                    rw [eval_tcall]
                    have haccLe : s.accVar ≤ s.accNext := by rw [haccEq, hnextEq]; exact Nat.le_succ _
                    have hrec2 : evalArgs (ρ₂.insert s.accNext (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos frames)))) recArgs = none := by
                      rw [← envLt_evalArgs (envLt_insert_ge_right hρ haccLe _) hrecMax]; exact hrec
                    rw [evalArgs_append_one_none hrec2, eval_bindCall, hrec]; rfl
                  | some rvs =>
                    rw [hrec] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
                    have hcn : evalCall P k s.orig rvs ≠ .timeout := by
                      intro h; rw [h] at hnt; exact hnt rfl
                    obtain ⟨k', hk'⟩ := hSelf rvs hcn (fs :: frames) hokF'
                    refine ⟨k', ?_⟩
                    rw [eval_bind_ctor]
                    simp only [evalRhs, hevC2, List.length_set, hfsAr, ↓reduceIte, Result.bind_ok]
                    rw [eval_tcall]
                    have haccLe : s.accVar ≤ s.accNext := by rw [haccEq, hnextEq]; exact Nat.le_succ _
                    have hrec2 : evalArgs (ρ₂.insert s.accNext (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos frames)))) recArgs = some rvs := by
                      rw [← envLt_evalArgs (envLt_insert_ge_right hρ haccLe _) hrecMax]; exact hrec
                    rw [evalArgs_append_one hrec2 (v := .ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos frames))) (by simp only [Arg.eval, nm_get?_insert_self])]
                    simp only [Result.ofOption, Result.bind_ok]
                    change evalCall (applySpecs P specs) k' s.loop1Id (rvs ++ [buildAcc s.consCtor s.nilCtor s.pos (fs :: frames)]) = _
                    rw [hk', eval_bindCall, hrec]; simp only [Result.ofOption, Result.bind_ok]
                    cases hcall : evalCall P k s.orig rvs with
                    | timeout => exact absurd hcall hcn
                    | stuck | trap | resource _ => rfl
                    | ok rv =>
                      simp only [Result.bind_ok]
                      rw [eval_bind_ctor]
                      simp only [evalRhs, hevC1 rv, List.length_set, hfsAr, ↓reduceIte, Result.bind_ok]
                      rw [eval_ret]
                      simp only [Arg.eval, nm_get?_insert_self, Result.ofOption, mapOk, applyFrames]
                · have hne : (g == s.orig) = false := beq_false_of_ne hgf
                  simp only [rewriteLoop1, hne, Bool.false_eq_true, ↓reduceIte]
                  simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
                  simp only [CafHoist.maxCodeVar, CafHoist.maxRhsVar, CafHoist.maxArgVar, Nat.max_lt] at hmax
                  rw [eval_bindCall] at hnt
                  cases hrec : evalArgs ρ₁ recArgs with
                  | none =>
                    refine ⟨0, ?_⟩
                    rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]; rfl
                  | some rvs =>
                    rw [hrec] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
                    have hcn : evalCall P k g rvs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
                    obtain ⟨k1, hk1⟩ := hCall g rvs hcb.1 hcn
                    cases hcg : evalCall P k g rvs with
                    | timeout => exact absurd hcg hcn
                    | stuck | trap | resource _ =>
                      refine ⟨k1, ?_⟩
                      rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]
                      simp only [Result.ofOption, Result.bind_ok, hk1, hcg]; rfl
                    | ok v1 =>
                      rw [hcg] at hnt; simp only [Result.bind_ok] at hnt
                      have hρ1 : EnvLt s.accVar (ρ₁.insert x v1) (ρ₂.insert x v1) := envLt_insert_lt hρ v1
                      have hacc1 : (ρ₂.insert x v1).get? s.accVar = some (buildAcc s.consCtor s.nilCtor s.pos frames) := by
                        rw [nm_get?_insert_ne (by omega), hacc]
                      rw [eval_bind_ctor] at hnt
                      cases hct : evalRhs P (ρ₁.insert x v1) (.ctor ci' cargs) with
                      | ok v2 =>
                        rw [hct] at hnt; simp only [Result.bind_ok] at hnt
                        have hρ2 : EnvLt s.accVar ((ρ₁.insert x v1).insert res v2) ((ρ₂.insert x v1).insert res v2) :=
                          envLt_insert_lt hρ1 v2
                        have hacc2 : ((ρ₂.insert x v1).insert res v2).get? s.accVar =
                            some (buildAcc s.consCtor s.nilCtor s.pos frames) := by
                          rw [nm_get?_insert_ne (by omega), hacc1]
                        rw [eval_ret] at hnt
                        cases hres' : ((ρ₁.insert x v1).insert res v2).get? res' with
                        | none =>
                          refine ⟨k1, ?_⟩
                          rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]
                          simp only [Result.ofOption, Result.bind_ok, hk1, hcg]
                          rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, ← envLt_evalRhs hρ1 (by simpa [CafHoist.maxRhsVar] using hmax.2.1.2), hct]
                          simp only [Result.bind_ok]; rw [eval_tcall, eval_ret]
                          simp [evalArgs, Arg.eval, hacc2, ← hρ2 res' hmax.2.2, hres', Result.ofOption, Result.bind, mapOk]
                        | some vret =>
                          let k' := Nat.max k1 (frames.length + 1)
                          have hk1' : evalCall (applySpecs P specs) k' g rvs = .ok v1 :=
                            (evalCall_mono (applySpecs P specs) g rvs (Nat.le_max_left k1 (frames.length + 1))
                              (show evalCall (applySpecs P specs) k1 g rvs ≠ .timeout by rw [hk1, hcg]; intro h; cases h)).trans (hk1.trans hcg)
                          have hloop2 := (eval_loop2_step P specs hok hs frames vret k' hokF).1
                            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right k1 _))
                          refine ⟨k', ?_⟩
                          rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]
                          simp only [Result.ofOption, Result.bind_ok, hk1', hcg]
                          rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, ← envLt_evalRhs hρ1 (by simpa [CafHoist.maxRhsVar] using hmax.2.1.2), hct]
                          simp only [Result.bind_ok]; rw [eval_tcall, eval_ret]
                          simp only [evalArgs, Arg.eval, hacc2, ← hρ2 res' hmax.2.2, hres',
                            Result.ofOption, Result.bind_ok, hloop2, mapOk]
                      | _ =>
                        refine ⟨k1, ?_⟩
                        rw [eval_bindCall, eval_bindCall, ← envLt_evalArgs hρ hmax.1.2, hrec]
                        simp only [Result.ofOption, Result.bind_ok, hk1, hcg]
                        rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, ← envLt_evalRhs hρ1 (by simpa [CafHoist.maxRhsVar] using hmax.2.1.2), hct]
                        rfl
              | lit _ | erased => exact hcallFall hchk rfl
            | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap => exact hcallFall hchk rfl
          | arg _ | proj _ _ _ | prim _ _ | call _ _ => exact hcallFall hchk rfl
        | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap => exact hcallFall hchk rfl
      | arg a =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_arg] at hnt
        cases hr : evalRhs P ρ₁ (.arg a) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
          exact ⟨k', by rw [eval_bind_arg, eval_bind_arg, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_arg, eval_bind_arg, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; rfl⟩
      | ctor ci as =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_ctor] at hnt
        cases hr : evalRhs P ρ₁ (.ctor ci as) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
          exact ⟨k', by rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; rfl⟩
      | proj y ck i =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_proj] at hnt
        cases hr : evalRhs P ρ₁ (.proj y ck i) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
          exact ⟨k', by rw [eval_bind_proj, eval_bind_proj, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_proj, eval_bind_proj, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; rfl⟩
      | prim op as =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_prim] at hnt
        cases hr : evalRhs P ρ₁ (.prim op as) with
        | ok v =>
          rw [hr] at hnt; simp only [Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
          exact ⟨k', by rw [eval_bind_prim, eval_bind_prim, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; simpa using hk'⟩
        | _ => exact ⟨0, by rw [eval_bind_prim, eval_bind_prim, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2, hr]; rfl⟩
    | jp _ _ _ _ _ => simp [checkTrmcBody] at hchk
    | jmp _ _ => simp [checkTrmcBody] at hchk
    | case scrut alts d =>
      simp only [checkTrmcBody, Bool.and_eq_true] at hchk
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
      simp only [rewriteLoop1]
      rw [eval_case] at hnt
      cases hsc : ρ₁.get? scrut with
      | none => exact ⟨0, by rw [eval_case, eval_case, ← hρ scrut hmax.1, hsc]; rfl⟩
      | some v =>
        rw [hsc] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
        cases hac : v.asCtor P.known with
        | none => exact ⟨0, by rw [eval_case, eval_case, applySpecs_known, ← hρ scrut hmax.1, hsc]; simp [Result.ofOption, hac, Result.bind, mapOk]⟩
        | some kv =>
          obtain ⟨key, _⟩ := kv; rw [hac] at hnt
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d ≤ m →
              (checkTrmcAlts s.orig fd.params.length s.consCtor s.pos bound as').1 = true →
              (directCalleesAlts as').all (· < P.size) = true →
              CafHoist.maxAltsVar as' < s.accVar →
              evalAlts P k ρ₁ [] key as' d ≠ .timeout →
              ∃ k', evalAlts (applySpecs P specs) k' ρ₂ [] key (rewriteLoop1Alts s as') (rewriteLoop1Opt s d) =
                mapOk (applyFrames s.consCtor s.pos frames) (evalAlts P k ρ₁ [] key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz _ _ _ hnt'
              cases d with
              | none => exact ⟨0, by simp [rewriteLoop1Alts, rewriteLoop1Opt, evalAlts, mapOk]⟩
              | some dc =>
                simp only [checkTrmcOpt] at hchk
                simp only [directCalleesOpt] at hcb
                simp only [CafHoist.maxOptVar] at hmax
                simp only [rewriteLoop1Alts, rewriteLoop1Opt, evalAlts] at hnt' ⊢
                exact ih dc bound ρ₁ ρ₂ frames (by simp [Code.optSize] at hsz; omega) hchk.2 hcb.2 hmax.2.2 hb hρ hacc hokF hnt'
            | cons alt rest ihR =>
              cases alt with
              | mk ak ab =>
                intro hsz hchkA hcbA hmaxA hnt'
                simp only [checkTrmcAlts, Bool.and_eq_true] at hchkA
                simp only [directCalleesAlts, all_append, Bool.and_eq_true] at hcbA
                simp only [CafHoist.maxAltsVar, Nat.max_lt] at hmaxA
                simp only [rewriteLoop1Alts, evalAlts] at hnt' ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ih ab bound ρ₁ ρ₂ frames (by simp [Code.altsSize] at hsz; omega) hchkA.1 hcbA.1 hmaxA.1 hb hρ hacc hokF hnt'
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ihR (by simp [Code.altsSize] at hsz; omega) hchkA.2 hcbA.2 hmaxA.2 hnt'
          obtain ⟨k', hk'⟩ := hAlts alts (by simp [Code.size] at hm; omega) hchk.1 hcb.1 hmax.2.1 hnt
          exact ⟨k', by rw [eval_case, eval_case, applySpecs_known, ← hρ scrut hmax.1, hsc]; simp [Result.ofOption, hac, hk']⟩
    | ret a =>
      simp only [rewriteLoop1]
      simp only [CafHoist.maxCodeVar] at hmax
      have ha2 : Arg.eval ρ₂ a = Arg.eval ρ₁ a := (envLt_evalArg hρ hmax).symm
      cases ha : Arg.eval ρ₁ a with
      | none =>
        refine ⟨0, ?_⟩
        rw [eval_tcall, eval_ret, evalArgs, Arg.eval, hacc, evalArgs, ha2, ha]
        rfl
      | some v =>
        let k' := frames.length + 1
        have hloop2 := (eval_loop2_step P specs hok hs frames v k' hokF).1 (Nat.lt_succ_self _)
        refine ⟨k', ?_⟩
        rw [eval_tcall, eval_ret, evalArgs, Arg.eval, hacc, evalArgs, ha2, ha]
        simp only [evalArgs, Result.ofOption, Result.bind_ok, hloop2, mapOk]
    | tcall g as =>
      simp only [directCallees, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hcb
      simp only [CafHoist.maxCodeVar] at hmax
      simp only [rewriteLoop1]
      by_cases hgf : g = s.orig
      · subst hgf
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [eval_tcall] at hnt
        cases hev : evalArgs ρ₁ as with
        | none =>
          refine ⟨0, ?_⟩
          rw [eval_tcall, eval_tcall, evalArgs_append_one_none (by rw [← envLt_evalArgs hρ hmax]; exact hev), hev]; rfl
        | some vs =>
          rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
          obtain ⟨k', hk'⟩ := hSelf vs hnt frames hokF
          refine ⟨k', ?_⟩
          rw [eval_tcall, eval_tcall, evalArgs_append_one (by rw [← envLt_evalArgs hρ hmax]; exact hev) (v := buildAcc s.consCtor s.nilCtor s.pos frames) (by simp only [Arg.eval, hacc]), hev]
          simp only [Result.ofOption, Result.bind_ok, hk']
      · have hne : (g == s.orig) = false := beq_false_of_ne hgf
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [eval_tcall] at hnt
        cases hev : evalArgs ρ₁ as with
        | none =>
          refine ⟨0, ?_⟩
          rw [eval_bindCall, eval_tcall, ← envLt_evalArgs hρ hmax, hev]; rfl
        | some vs =>
          rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt
          obtain ⟨k1, hk1⟩ := hCall g vs hcb hnt
          cases hcg : evalCall P k g vs with
          | timeout => exact absurd hcg hnt
          | stuck | trap | resource _ =>
            refine ⟨k1, ?_⟩
            rw [eval_bindCall, eval_tcall, ← envLt_evalArgs hρ hmax, hev]
            simp only [Result.ofOption, Result.bind_ok, hk1, hcg]; rfl
          | ok v =>
            let k' := Nat.max k1 (frames.length + 1)
            have hk1' : evalCall (applySpecs P specs) k' g vs = .ok v :=
              (evalCall_mono (applySpecs P specs) g vs (Nat.le_max_left k1 (frames.length + 1))
                (show evalCall (applySpecs P specs) k1 g vs ≠ .timeout by rw [hk1, hcg]; intro h; cases h)).trans (hk1.trans hcg)
            have hloop2 := (eval_loop2_step P specs hok hs frames v k' hokF).1
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right k1 _))
            refine ⟨k', ?_⟩
            rw [eval_bindCall, eval_tcall, ← envLt_evalArgs hρ hmax, hev]
            simp only [Result.ofOption, Result.bind_ok, hk1', hcg]
            rw [eval_tcall]
            have haccNe : s.accVar ≠ s.baseRes := by
              rw [haccEq, hbaseEq]; exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
            simp only [evalArgs, Arg.eval, nm_get?_insert_ne haccNe,
              hacc, nm_get?_insert_self, Result.ofOption, Result.bind_ok, hloop2, mapOk]
    | trap => exact ⟨0, by rw [rewriteLoop1, eval_trap, eval_trap]; rfl⟩

private theorem eval_forward_loop1 (P : Program) (specs : List Spec) (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) {fd : Fun} (hfd : P.fun? s.orig = some fd) (k : Nat)
    (hCall : ∀ g vs, g < P.size → evalCall P k g vs ≠ .timeout →
      ∃ k', evalCall (applySpecs P specs) k' g vs = evalCall P k g vs)
    (hSelf : ∀ vs, evalCall P k s.orig vs ≠ .timeout →
      ∀ frames, FramesOk s.consCtor.arity frames →
        ∃ k', evalCall (applySpecs P specs) k' s.loop1Id
          (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
          mapOk (applyFrames s.consCtor s.pos frames) (evalCall P k s.orig vs))
    (c : Code) (bound : Src.NatSet) (ρ₁ ρ₂ : Env) (frames : List (List Val)) :
    (checkTrmcBody s.orig fd.params.length s.consCtor s.pos bound c).1 = true →
    (directCallees c).all (· < P.size) = true →
    CafHoist.maxCodeVar c < s.accVar →
    BoundOk bound ρ₁ →
    EnvLt s.accVar ρ₁ ρ₂ →
    ρ₂.get? s.accVar = some (buildAcc s.consCtor s.nilCtor s.pos frames) →
    FramesOk s.consCtor.arity frames →
    eval P k ρ₁ [] c ≠ .timeout →
    ∃ k', eval (applySpecs P specs) k' ρ₂ [] (rewriteLoop1 s c) =
      mapOk (applyFrames s.consCtor s.pos frames) (eval P k ρ₁ [] c) :=
  eval_forward_loop1_aux P specs hok hs hfd k hCall hSelf c.size c bound ρ₁ ρ₂ frames (Nat.le_refl _)

private theorem evalCall_forward_all (P : Program) (specs : List Spec) (hok : specsOk P specs = true) :
    ∀ k,
      (∀ g vs, g < P.size → evalCall P k g vs ≠ .timeout →
        ∃ k', evalCall (applySpecs P specs) k' g vs = evalCall P k g vs) ∧
      (∀ s ∈ specs, ∀ vs, evalCall P k s.orig vs ≠ .timeout →
        ∀ frames, FramesOk s.consCtor.arity frames →
          ∃ k', evalCall (applySpecs P specs) k' s.loop1Id
            (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
            mapOk (applyFrames s.consCtor s.pos frames) (evalCall P k s.orig vs)) ∧
      (∀ c ρ J, (directCallees c).all (· < P.size) = true →
        (∀ e ∈ J, (directCallees e.body).all (· < P.size) = true) →
        eval P k ρ J c ≠ .timeout →
        ∃ k', eval (applySpecs P specs) k' ρ J c = eval P k ρ J c) := by
  intro k; induction k with
  | zero =>
    have hSelf : ∀ s ∈ specs, ∀ vs, evalCall P 0 s.orig vs ≠ .timeout →
        ∀ frames, FramesOk s.consCtor.arity frames →
          ∃ k', evalCall (applySpecs P specs) k' s.loop1Id
            (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
            mapOk (applyFrames s.consCtor s.pos frames) (evalCall P 0 s.orig vs) := by
      intro s hs vs hnt frames _
      obtain ⟨fd, hfd, _, hloop1, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
      simp only [evalCall, hfd] at hnt ⊢
      by_cases hlen : vs.length = fd.params.length
      · simp [hlen] at hnt
      · refine ⟨0, ?_⟩
        simp only [evalCall, hloop1, makeLoop1Fun, List.length_append, List.length_singleton]
        have hlen' : (vs.length + 1 = fd.params.length + 1) ↔ vs.length = fd.params.length := by omega
        simp [hlen', hlen, mapOk]
    have hCall : ∀ g vs, g < P.size → evalCall P 0 g vs ≠ .timeout →
        ∃ k', evalCall (applySpecs P specs) k' g vs = evalCall P 0 g vs := by
      intro g vs hg hnt
      by_cases hex : ∃ s ∈ specs, s.orig = g
      · obtain ⟨s, hs, rfl⟩ := hex
        obtain ⟨fd, hfd, hwrap, _, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
        simp only [evalCall, hfd] at hnt ⊢
        by_cases hlen : vs.length = fd.params.length
        · simp [hlen] at hnt
        · exact ⟨0, by simp [evalCall, hwrap, makeWrapperFun, hlen]⟩
      · have hnot : ∀ s ∈ specs, s.orig ≠ g := fun s hs h => hex ⟨s, hs, h⟩
        exact ⟨0, by simp [evalCall, applySpecs_fun?_other hok hg hnot]⟩
    exact ⟨hCall, hSelf, fun c ρ J hcb hJ hnt =>
      eval_forward_plain P specs 0 hCall (fun _ h => by omega) (c.size + jweight J) c ρ J (Nat.le_refl _) hcb hJ hnt⟩
  | succ k0 ih =>
    have hSelf : ∀ s ∈ specs, ∀ vs, evalCall P (k0 + 1) s.orig vs ≠ .timeout →
        ∀ frames, FramesOk s.consCtor.arity frames →
          ∃ k', evalCall (applySpecs P specs) k' s.loop1Id
            (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
            mapOk (applyFrames s.consCtor s.pos frames) (evalCall P (k0 + 1) s.orig vs) := by
      intro s hs vs hnt frames hokF
      obtain ⟨_, _, _, _, _, _, fd0, hfd0, haccEq, _, _, _, hdist, hchk⟩ := specsOk_entry hok hs
      obtain ⟨fd, hfd, _, hloop1, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
      have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
      simp only [evalCall, hfd] at hnt ⊢
      by_cases hlen : vs.length = fd.params.length
      · simp only [hlen, ↓reduceIte] at hnt ⊢
        have hba : bindAll .leaf ((fd.params ++ [(s.accVar, Fir.Rep.tobj)]).map (·.1))
            (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
            (bindAll .leaf (fd.params.map (·.1)) vs).insert s.accVar (buildAcc s.consCtor s.nilCtor s.pos frames) := by
          have hcat : ∀ (ps : List Var) (vs0 : List Val) (ρ0 : Env) (x : Var) (vx : Val),
              vs0.length = ps.length →
              bindAll ρ0 (ps ++ [x]) (vs0 ++ [vx]) = (bindAll ρ0 ps vs0).insert x vx := by
            intro ps; induction ps with
            | nil => intro vs0 ρ0 x vx hl; cases vs0 with | nil => rfl | cons _ _ => simp at hl
            | cons p ps ihp =>
              intro vs0 ρ0 x vx hl
              cases vs0 with
              | nil => simp at hl
              | cons v0 vs0 => exact ihp vs0 (ρ0.insert p v0) x vx (Nat.succ.inj hl)
          simpa [List.map_append] using hcat (fd.params.map (·.1)) vs .leaf s.accVar _ (by simpa using hlen)
        obtain ⟨k', hk'⟩ := eval_forward_loop1 P specs hok hs hfd k0 ih.1 (ih.2.1 s hs) fd.body
          (insertVars .leaf (fd.params.map (·.1)))
          (bindAll .leaf (fd.params.map (·.1)) vs)
          ((bindAll .leaf (fd.params.map (·.1)) vs).insert s.accVar (buildAcc s.consCtor s.nilCtor s.pos frames))
          frames hchk
          (allCalleesBelow_body (specsOk_calleesBelow hok) hfd)
          (by rw [haccEq]; exact freshBase_gt_body fd)
          (boundOk_bindAll (fd.params.map (·.1)) vs .leaf .leaf (by simpa using hlen) (fun _ h => by simp [Src.NatMap.contains, Src.NatMap.get?] at h))
          (envLt_insert_ge_right (fun _ _ => rfl) (Nat.le_refl _) _)
          (nm_get?_insert_self _ _ _) hokF hnt
        refine ⟨k' + 1, ?_⟩
        simp only [evalCall, hloop1, makeLoop1Fun, List.length_append, List.length_singleton, hlen, ↓reduceIte, hba]
        exact hk'
      · refine ⟨0, ?_⟩
        simp only [evalCall, hloop1, makeLoop1Fun, List.length_append, List.length_singleton]
        have hlen' : (vs.length + 1 = fd.params.length + 1) ↔ vs.length = fd.params.length := by omega
        simp [hlen', hlen, mapOk]
    have hCall : ∀ g vs, g < P.size → evalCall P (k0 + 1) g vs ≠ .timeout →
        ∃ k', evalCall (applySpecs P specs) k' g vs = evalCall P (k0 + 1) g vs := by
      intro g vs hg hnt
      by_cases hex : ∃ s ∈ specs, s.orig = g
      · obtain ⟨s, hs, rfl⟩ := hex
        obtain ⟨_, _, _, _, _, hvn, fd0, hfd0, _, _, _, hnilEq, hdist, _⟩ := specsOk_entry hok hs
        obtain ⟨fd, hfd, hwrap, _, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
        have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
        have hnilAr : s.nilCtor.arity = 0 := by
          simp only [validNilCtor, Bool.and_eq_true, beq_iff_eq] at hvn; exact hvn.1.1.1.1.1
        obtain ⟨k', hk'⟩ := hSelf s hs vs hnt [] (fun _ h => nomatch h)
        simp only [mapOk, applyFrames] at hk'
        have hmapId : ∀ r : Result Val, (match r with | .ok v => .ok v | .timeout => .timeout | .resource f => .resource f | .trap => .trap | .stuck => .stuck) = r := by
          intro r; cases r <;> rfl
        have hk'' : evalCall (applySpecs P specs) k' s.loop1Id (vs ++ [.ctor s.nilCtor []]) = evalCall P (k0 + 1) s.orig vs := by
          simpa [buildAcc, mapOk, hmapId] using hk'
        by_cases hlen : vs.length = fd.params.length
        · refine ⟨k' + 1, ?_⟩
          simp only [evalCall, hwrap, makeWrapperFun, hlen, ↓reduceIte]
          rw [eval_bind_ctor]
          simp only [evalRhs, evalArgs, List.length_nil, hnilAr, ↓reduceIte, Result.bind_ok]
          rw [eval_tcall]
          have hparamLt : ∀ p ∈ fd.params.map (·.1), p < s.nilVar := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            have h1 := freshBase_gt_param fd hq
            have h2 : CafHoist.freshBase fd ≤ s.nilVar := by rw [hnilEq]; exact Nat.le_add_right _ 3
            exact Nat.lt_of_lt_of_le h1 h2
          have hevP : evalArgs ((bindAll .leaf (fd.params.map (·.1)) vs).insert s.nilVar (.ctor s.nilCtor []))
              (fd.params.map fun p => Arg.var p.1) = some vs := by
            have hmap : (fd.params.map fun p => Arg.var p.1) = (fd.params.map (·.1)).map Arg.var := by
              rw [List.map_map]; rfl
            rw [hmap]
            have hmaxP : CafHoist.maxArgsVar ((fd.params.map (·.1)).map Arg.var) < s.nilVar := by
              have haux : ∀ (xs : List Var), (∀ x ∈ xs, x < s.nilVar) →
                  CafHoist.maxArgsVar (xs.map Arg.var) < s.nilVar := by
                intro xs; induction xs with
                | nil => intro _; simp [CafHoist.maxArgsVar]; rw [hnilEq]; exact Nat.zero_lt_succ _
                | cons x xs ihx =>
                  intro hall
                  simp only [List.map_cons, CafHoist.maxArgsVar, CafHoist.maxArgVar, Nat.max_lt]
                  exact ⟨hall x List.mem_cons_self, ihx (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
              exact haux _ hparamLt
            rw [← envLt_evalArgs (envLt_insert_ge_right (fun _ _ => rfl) (Nat.le_refl _) _) hmaxP]
            exact evalArgs_vars_bindAll (fd.params.map (·.1)) vs .leaf (by simpa using hlen) hdist
          rw [evalArgs_append_one hevP (v := .ctor s.nilCtor []) (by simp only [Arg.eval, nm_get?_insert_self])]
          simp only [Result.ofOption, Result.bind_ok, hk'']
          simp only [evalCall, hfd, hlen, ↓reduceIte]
        · exact ⟨0, by simp [evalCall, hwrap, hfd, makeWrapperFun, hlen]⟩
      · have hnot : ∀ s ∈ specs, s.orig ≠ g := fun s hs h => hex ⟨s, hs, h⟩
        simp only [evalCall, applySpecs_fun?_other hok hg hnot] at hnt ⊢
        cases hfd : P.fun? g with
        | none => exact ⟨0, rfl⟩
        | some fd =>
          rw [hfd] at hnt
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte] at hnt ⊢
            obtain ⟨k', hk'⟩ := ih.2.2 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) []
              (allCalleesBelow_body (specsOk_calleesBelow hok) hfd) (fun _ h => nomatch h) hnt
            exact ⟨k' + 1, by simp [evalCall, applySpecs_fun?_other hok hg hnot, hfd, hlen, hk']⟩
          · exact ⟨0, by simp [evalCall, applySpecs_fun?_other hok hg hnot, hfd, hlen]⟩
    exact ⟨hCall, hSelf, fun c ρ J hcb hJ hnt =>
      eval_forward_plain P specs (k0 + 1) hCall (fun _ h => by cases h; exact ih.2.2)
        (c.size + jweight J) c ρ J (Nat.le_refl _) hcb hJ hnt⟩

/-! ### Backward non-timeout simulation for `Trmc` (`clockMap = id`) -/

private theorem eval_backward_plain (P : Program) (specs : List Spec) (hok : specsOk P specs = true) (k : Nat)
    (hCall : ∀ g vs, g < P.size → evalCall (applySpecs P specs) k g vs ≠ .timeout → evalCall P k g vs ≠ .timeout)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J,
      (directCallees c).all (· < P.size) = true →
      (∀ e ∈ J, (directCallees e.body).all (· < P.size) = true) →
      eval (applySpecs P specs) k0 ρ J c ≠ .timeout → eval P k0 ρ J c ≠ .timeout) :
    ∀ m c ρ J, c.size + jweight J ≤ m →
      (directCallees c).all (· < P.size) = true →
      (∀ e ∈ J, (directCallees e.body).all (· < P.size) = true) →
      eval (applySpecs P specs) k ρ J c ≠ .timeout → eval P k ρ J c ≠ .timeout := by
  intro m; induction m with
  | zero => intro c _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J hm hcb hJ hnt
    cases c with
    | bind x r body =>
      have hbodySz : body.size + jweight J ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
        rw [eval_bindCall] at hnt ⊢
        cases hev : evalArgs ρ as with
        | none => intro h; cases h
        | some vs =>
          rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
          have hcn' : evalCall (applySpecs P specs) k g vs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
          have hcn := hCall g vs hcb.1 hcn'
          cases hcg : evalCall P k g vs with
          | timeout => exact absurd hcg hcn
          | stuck | trap | resource _ => intro h; cases h
          | ok v =>
            obtain ⟨k1, hk1⟩ := (evalCall_forward_all P specs hok k).1 g vs hcb.1 hcn
            have hcg' : evalCall (applySpecs P specs) k g vs = .ok v := by
              have hmono := evalCall_mono (P := applySpecs P specs) g vs
              rw [hmono.eq_of_ne_timeout hcn' (by rw [hk1, hcg]; intro h; cases h), hk1, hcg]
            rw [hcg'] at hnt; simp only [Result.bind_ok] at hnt ⊢
            exact ih body (ρ.insert x v) J hbodySz hcb.2 hJ hnt
      | arg a =>
        simp only [directCallees] at hcb
        rw [eval_bind_arg, evalRhs_applySpecs] at hnt; rw [eval_bind_arg]
        cases hr : evalRhs P ρ (.arg a) with
        | ok v => rw [hr] at hnt; exact ih body (ρ.insert x v) J hbodySz hcb hJ hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
      | ctor ci as =>
        simp only [directCallees] at hcb
        rw [eval_bind_ctor, evalRhs_applySpecs] at hnt; rw [eval_bind_ctor]
        cases hr : evalRhs P ρ (.ctor ci as) with
        | ok v => rw [hr] at hnt; exact ih body (ρ.insert x v) J hbodySz hcb hJ hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
      | proj y ck i =>
        simp only [directCallees] at hcb
        rw [eval_bind_proj, evalRhs_applySpecs] at hnt; rw [eval_bind_proj]
        cases hr : evalRhs P ρ (.proj y ck i) with
        | ok v => rw [hr] at hnt; exact ih body (ρ.insert x v) J hbodySz hcb hJ hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
      | prim op as =>
        simp only [directCallees] at hcb
        rw [eval_bind_prim, evalRhs_applySpecs] at hnt; rw [eval_bind_prim]
        cases hr : evalRhs P ρ (.prim op as) with
        | ok v => rw [hr] at hnt; exact ih body (ρ.insert x v) J hbodySz hcb hJ hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
    | jp j ps rec b body =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      rw [eval_jp] at hnt ⊢
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      have hJ' : ∀ e ∈ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J),
          (directCallees e.body).all (· < P.size) = true := by
        intro e he; rcases List.mem_cons.mp he with rfl | ht; exact hcb.1; exact hJ e ht
      exact ih body ρ _ hsz hcb.2 hJ' hnt
    | jmp j as =>
      rw [eval_jmp] at hnt ⊢
      cases hl : lookupJ j J with
      | none => intro h; cases h
      | some p =>
        obtain ⟨e, rest⟩ := p; rw [hl] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
        cases hev : evalArgs ρ as with
        | none => intro h; cases h
        | some vs =>
          rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok, jumpTo] at hnt ⊢
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte] at hnt ⊢
            have hlookupMem : ∀ (J0 : List JEntry), (∀ x ∈ J0, (directCallees x.body).all (· < P.size) = true) →
                lookupJ j J0 = some (e, rest) →
                (directCallees e.body).all (· < P.size) = true ∧
                ∀ x ∈ e.after rest, (directCallees x.body).all (· < P.size) = true := by
              intro J0; induction J0 with
              | nil => intro _ h; simp [lookupJ] at h
              | cons e0 r0 ih0 =>
                intro hJ0 hl0; simp only [lookupJ] at hl0
                by_cases hid : e0.id = j
                · simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl0
                  obtain ⟨rfl, rfl⟩ := hl0
                  refine ⟨hJ0 e0 List.mem_cons_self, fun x hx => ?_⟩
                  unfold JEntry.after at hx; split at hx
                  · rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hJ0 e0 List.mem_cons_self
                    · exact hJ0 x (List.mem_cons_of_mem _ hx')
                  · exact hJ0 x (List.mem_cons_of_mem _ hx)
                · simp only [hid, ↓reduceIte] at hl0
                  exact ih0 (fun x hx => hJ0 x (List.mem_cons_of_mem _ hx)) hl0
            obtain ⟨heBody, hJ'⟩ := hlookupMem J hJ hl
            cases hch : e.charged with
            | true =>
              rw [hch] at hnt
              cases k with
              | zero => exact absurd rfl hnt
              | succ k0 => exact hSmall k0 rfl e.body (bindAll e.env e.params vs) (e.after rest) heBody hJ' hnt
            | false =>
              rw [hch] at hnt
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega) heBody hJ' hnt
          · simp only [hlen, ↓reduceIte]; intro h; cases h
    | case s alts d =>
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      rw [eval_case, applySpecs_known] at hnt; rw [eval_case]
      cases hs : ρ.get? s with
      | none => intro h; cases h
      | some v =>
        rw [hs] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
        cases hac : v.asCtor P.known with
        | none => intro h; cases h
        | some kv =>
          obtain ⟨key, _⟩ := kv; rw [hac] at hnt
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              (directCalleesAlts as').all (· < P.size) = true →
              evalAlts (applySpecs P specs) k ρ J key as' d ≠ .timeout →
              evalAlts P k ρ J key as' d ≠ .timeout := by
            intro as'; induction as' with
            | nil =>
              intro hsz _ hnt'
              cases d with
              | none => simp only [evalAlts]; intro h; cases h
              | some dc =>
                simp only [directCalleesOpt] at hcb
                simp only [evalAlts] at hnt' ⊢
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega) hcb.2 hJ hnt'
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz ha hnt'
                simp only [directCalleesAlts, all_append, Bool.and_eq_true] at ha
                simp only [evalAlts] at hnt' ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega) ha.1 hJ hnt'
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ihA (by simp [Code.altsSize] at hsz; omega) ha.2 hnt'
          exact hAlts alts (by simp [Code.size] at hm; omega) hcb.1 hnt
    | ret a => rw [eval_ret]; cases Arg.eval ρ a <;> simp [Result.ofOption]
    | tcall g as =>
      simp only [directCallees, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hcb
      rw [eval_tcall] at hnt ⊢
      cases hev : evalArgs ρ as with
      | none => intro h; cases h
      | some vs =>
        rw [hev] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
        exact hCall g vs hcb hnt
    | trap => rw [eval_trap]; intro h; cases h

private theorem eval_backward_loop1_aux (P : Program) (specs : List Spec) (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) {fd : Fun} (hfd : P.fun? s.orig = some fd) (k : Nat)
    (hCall : ∀ g vs, g < P.size → evalCall (applySpecs P specs) k g vs ≠ .timeout → evalCall P k g vs ≠ .timeout)
    (hSelf : ∀ vs frames, FramesOk s.consCtor.arity frames →
      evalCall (applySpecs P specs) k s.loop1Id (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) ≠ .timeout →
      evalCall P k s.orig vs ≠ .timeout) :
    ∀ (m : Nat) (c : Code) (bound : Src.NatSet) (ρ₁ ρ₂ : Env) (frames : List (List Val)),
      c.size ≤ m →
      (checkTrmcBody s.orig fd.params.length s.consCtor s.pos bound c).1 = true →
      (directCallees c).all (· < P.size) = true →
      CafHoist.maxCodeVar c < s.accVar →
      BoundOk bound ρ₁ →
      EnvLt s.accVar ρ₁ ρ₂ →
      ρ₂.get? s.accVar = some (buildAcc s.consCtor s.nilCtor s.pos frames) →
      FramesOk s.consCtor.arity frames →
      eval (applySpecs P specs) k ρ₂ [] (rewriteLoop1 s c) ≠ .timeout →
      eval P k ρ₁ [] c ≠ .timeout := by
  obtain ⟨_, _, _, _, hvc, _, fd0, hfd0, haccEq, hnextEq, hbaseEq, _, _, _⟩ := specsOk_entry hok hs
  have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
  have hposLt : s.pos < s.consCtor.arity := by
    simp only [validConsCtor, Bool.and_eq_true, decide_eq_true_eq] at hvc; exact hvc.1.1.1.1.1.2
  intro m; induction m with
  | zero => intro c _ _ _ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c bound ρ₁ ρ₂ frames hm hchk hcb hmax hb hρ hacc hokF hnt
    cases c with
    | bind x r body =>
      have hbodySz : body.size ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g recArgs =>
        have hcallFall :
            (if g == s.orig then (false, false) else checkTrmcBody s.orig fd.params.length s.consCtor s.pos (bound.insert x) body).1 = true →
            rewriteLoop1 s (.bind x (.call g recArgs) body) = .bind x (.call g recArgs) (rewriteLoop1 s body) →
            eval P k ρ₁ [] (.bind x (.call g recArgs) body) ≠ .timeout := by
          intro hchkF hrwF
          rw [hrwF] at hnt
          by_cases hgf : g = s.orig
          · simp [hgf] at hchkF
          · have hne : (g == s.orig) = false := beq_false_of_ne hgf
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchkF
            simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
            simp only [CafHoist.maxCodeVar, CafHoist.maxRhsVar, Nat.max_lt] at hmax
            rw [eval_bindCall] at hnt ⊢
            cases hrec : evalArgs ρ₁ recArgs with
            | none => intro h; cases h
            | some rvs =>
              rw [← envLt_evalArgs hρ hmax.1.2, hrec] at hnt
              simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
              have hcn' : evalCall (applySpecs P specs) k g rvs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
              have hcn := hCall g rvs hcb.1 hcn'
              cases hcg : evalCall P k g rvs with
              | timeout => exact absurd hcg hcn
              | stuck | trap | resource _ => intro h; cases h
              | ok v =>
                obtain ⟨k1, hk1⟩ := (evalCall_forward_all P specs hok k).1 g rvs hcb.1 hcn
                have hcg' : evalCall (applySpecs P specs) k g rvs = .ok v := by
                  have hmono := evalCall_mono (P := applySpecs P specs) g rvs
                  rw [hmono.eq_of_ne_timeout hcn' (by rw [hk1, hcg]; intro h; cases h), hk1, hcg]
                rw [hcg'] at hnt; simp only [Result.bind_ok] at hnt ⊢
                exact ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
                  hbodySz hchkF hcb.2 hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
                  (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
        cases body with
        | bind res rhs2 body2 =>
          cases rhs2 with
          | ctor ci' cargs =>
            cases body2 with
            | ret retArg =>
              cases retArg with
              | var res' =>
                by_cases hgf : g = s.orig
                · subst hgf
                  simp only [checkTrmcBody, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
                  obtain ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, _⟩, hclen⟩, hob⟩ := hchk
                  simp only [rewriteLoop1, beq_self_eq_true, ↓reduceIte] at hnt
                  simp only [CafHoist.maxCodeVar, CafHoist.maxRhsVar, CafHoist.maxArgVar, Nat.max_lt] at hmax
                  obtain ⟨fs, hflen, hevC2, hevC1⟩ :=
                    otherArgsBound_eval hb hρ hacc hmax.2.1.2 (by omega) hob
                  have hfsAr : fs.length = s.consCtor.arity := hflen.trans hclen
                  have hokF' : FramesOk s.consCtor.arity (fs :: frames) := by
                    intro y hy; rcases List.mem_cons.mp hy with rfl | ht; exact hfsAr; exact hokF y ht
                  rw [eval_bind_ctor] at hnt
                  simp only [evalRhs, hevC2, List.length_set, hfsAr, ↓reduceIte, Result.bind_ok] at hnt
                  rw [eval_tcall] at hnt; rw [eval_bindCall]
                  cases hrec : evalArgs ρ₁ recArgs with
                  | none => intro h; cases h
                  | some rvs =>
                    have haccLe : s.accVar ≤ s.accNext := by rw [haccEq, hnextEq]; exact Nat.le_succ _
                    have hrec2 : evalArgs (ρ₂.insert s.accNext (.ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos frames)))) recArgs = some rvs := by
                      rw [← envLt_evalArgs (envLt_insert_ge_right hρ haccLe _) hmax.1.2]; exact hrec
                    rw [evalArgs_append_one hrec2 (v := .ctor s.consCtor (fs.set s.pos (buildAcc s.consCtor s.nilCtor s.pos frames))) (by simp only [Arg.eval, nm_get?_insert_self])] at hnt
                    simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
                    have hcn := hSelf rvs (fs :: frames) hokF' hnt
                    cases hcg : evalCall P k s.orig rvs with
                    | timeout => exact absurd hcg hcn
                    | stuck | trap | resource _ => intro h; cases h
                    | ok rv =>
                      simp only [Result.bind_ok]; rw [eval_bind_ctor]
                      simp only [evalRhs, hevC1 rv, List.length_set, hfsAr, ↓reduceIte, Result.bind_ok]
                      rw [eval_ret]; simp [Arg.eval, nm_get?_insert_self, Result.ofOption]
                · have hne : (g == s.orig) = false := beq_false_of_ne hgf
                  simp only [rewriteLoop1, hne, Bool.false_eq_true, ↓reduceIte] at hnt
                  simp only [directCallees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcb
                  simp only [CafHoist.maxCodeVar, CafHoist.maxRhsVar, CafHoist.maxArgVar, Nat.max_lt] at hmax
                  rw [eval_bindCall] at hnt ⊢
                  cases hrec : evalArgs ρ₁ recArgs with
                  | none => intro h; cases h
                  | some rvs =>
                    rw [← envLt_evalArgs hρ hmax.1.2, hrec] at hnt
                    simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
                    have hcn' : evalCall (applySpecs P specs) k g rvs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
                    have hcn := hCall g rvs hcb.1 hcn'
                    cases hcg : evalCall P k g rvs with
                    | timeout => exact absurd hcg hcn
                    | stuck | trap | resource _ => intro h; cases h
                    | ok v1 =>
                      simp only [Result.bind_ok]; rw [eval_bind_ctor]
                      cases hct : evalRhs P (ρ₁.insert x v1) (.ctor ci' cargs) with
                      | ok v2 =>
                        simp only [Result.bind_ok]; rw [eval_ret]; simp only [Arg.eval]
                        cases ((ρ₁.insert x v1).insert res v2).get? res' <;> simp [Result.ofOption]
                      | timeout =>
                        simp only [evalRhs] at hct
                        cases hca : evalArgs (ρ₁.insert x v1) cargs with
                        | none => rw [hca] at hct; cases hct
                        | some cvs => rw [hca] at hct; dsimp only at hct; split at hct <;> cases hct
                      | _ => intro h; cases h
              | lit _ | erased => exact hcallFall hchk rfl
            | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap => exact hcallFall hchk rfl
          | arg _ | proj _ _ _ | prim _ _ | call _ _ => exact hcallFall hchk rfl
        | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap => exact hcallFall hchk rfl
      | arg a =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb hnt ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_arg, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2] at hnt; rw [eval_bind_arg]
        cases hr : evalRhs P ρ₁ (.arg a) with
        | ok v =>
          rw [hr] at hnt
          exact ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
      | ctor ci as =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb hnt ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_ctor, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2] at hnt; rw [eval_bind_ctor]
        cases hr : evalRhs P ρ₁ (.ctor ci as) with
        | ok v =>
          rw [hr] at hnt
          exact ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
      | proj y ck i =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb hnt ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_proj, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2] at hnt; rw [eval_bind_proj]
        cases hr : evalRhs P ρ₁ (.proj y ck i) with
        | ok v =>
          rw [hr] at hnt
          exact ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
      | prim op as =>
        simp only [checkTrmcBody, rewriteLoop1, directCallees] at hchk hcb hnt ⊢
        simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
        rw [eval_bind_prim, evalRhs_applySpecs, ← envLt_evalRhs hρ hmax.1.2] at hnt; rw [eval_bind_prim]
        cases hr : evalRhs P ρ₁ (.prim op as) with
        | ok v =>
          rw [hr] at hnt
          exact ih body (bound.insert x) (ρ₁.insert x v) (ρ₂.insert x v) frames
            hbodySz hchk hcb hmax.2 (boundOk_insert hb x v) (envLt_insert_lt hρ v)
            (by rw [nm_get?_insert_ne (by omega), hacc]) hokF hnt
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
        | _ => intro h; cases h
    | jp _ _ _ _ _ => simp [checkTrmcBody] at hchk
    | jmp _ _ => simp [checkTrmcBody] at hchk
    | case scrut alts d =>
      simp only [checkTrmcBody, Bool.and_eq_true] at hchk
      simp only [directCallees, all_append, Bool.and_eq_true] at hcb
      simp only [CafHoist.maxCodeVar, Nat.max_lt] at hmax
      simp only [rewriteLoop1] at hnt
      rw [eval_case, applySpecs_known, ← hρ scrut hmax.1] at hnt; rw [eval_case]
      cases hsc : ρ₁.get? scrut with
      | none => intro h; cases h
      | some v =>
        rw [hsc] at hnt; simp only [Result.ofOption, Result.bind_ok] at hnt ⊢
        cases hac : v.asCtor P.known with
        | none => intro h; cases h
        | some kv =>
          obtain ⟨key, _⟩ := kv; rw [hac] at hnt
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d ≤ m →
              (checkTrmcAlts s.orig fd.params.length s.consCtor s.pos bound as').1 = true →
              (directCalleesAlts as').all (· < P.size) = true →
              CafHoist.maxAltsVar as' < s.accVar →
              evalAlts (applySpecs P specs) k ρ₂ [] key (rewriteLoop1Alts s as') (rewriteLoop1Opt s d) ≠ .timeout →
              evalAlts P k ρ₁ [] key as' d ≠ .timeout := by
            intro as'; induction as' with
            | nil =>
              intro hsz _ _ _ hnt'
              cases d with
              | none => simp only [evalAlts]; intro h; cases h
              | some dc =>
                simp only [checkTrmcOpt] at hchk
                simp only [directCalleesOpt] at hcb
                simp only [CafHoist.maxOptVar] at hmax
                simp only [rewriteLoop1Alts, rewriteLoop1Opt, evalAlts] at hnt' ⊢
                exact ih dc bound ρ₁ ρ₂ frames (by simp [Code.optSize] at hsz; omega) hchk.2 hcb.2 hmax.2.2 hb hρ hacc hokF hnt'
            | cons alt rest ihR =>
              cases alt with
              | mk ak ab =>
                intro hsz hchkA hcbA hmaxA hnt'
                simp only [checkTrmcAlts, Bool.and_eq_true] at hchkA
                simp only [directCalleesAlts, all_append, Bool.and_eq_true] at hcbA
                simp only [CafHoist.maxAltsVar, Nat.max_lt] at hmaxA
                simp only [rewriteLoop1Alts, evalAlts] at hnt' ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ih ab bound ρ₁ ρ₂ frames (by simp [Code.altsSize] at hsz; omega) hchkA.1 hcbA.1 hmaxA.1 hb hρ hacc hokF hnt'
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ihR (by simp [Code.altsSize] at hsz; omega) hchkA.2 hcbA.2 hmaxA.2 hnt'
          exact hAlts alts (by simp [Code.size] at hm; omega) hchk.1 hcb.1 hmax.2.1 hnt
    | ret a => rw [eval_ret]; cases Arg.eval ρ₁ a <;> simp [Result.ofOption]
    | tcall g as =>
      simp only [directCallees, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hcb
      simp only [CafHoist.maxCodeVar] at hmax
      simp only [rewriteLoop1] at hnt
      rw [eval_tcall]
      cases hev : evalArgs ρ₁ as with
      | none => intro h; cases h
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        by_cases hgf : g = s.orig
        · subst hgf
          simp only [beq_self_eq_true, ↓reduceIte] at hnt
          rw [eval_tcall, evalArgs_append_one (by rw [← envLt_evalArgs hρ hmax]; exact hev) (v := buildAcc s.consCtor s.nilCtor s.pos frames) (by simp only [Arg.eval, hacc])] at hnt
          simp only [Result.ofOption, Result.bind_ok] at hnt
          exact hSelf vs frames hokF hnt
        · have hne : (g == s.orig) = false := beq_false_of_ne hgf
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hnt
          rw [eval_bindCall, ← envLt_evalArgs hρ hmax, hev] at hnt
          simp only [Result.ofOption, Result.bind_ok] at hnt
          have hcn' : evalCall (applySpecs P specs) k g vs ≠ .timeout := by intro h; rw [h] at hnt; exact hnt rfl
          exact hCall g vs hcb hcn'
    | trap => rw [eval_trap]; intro h; cases h

private theorem eval_backward_loop1 (P : Program) (specs : List Spec) (hok : specsOk P specs = true)
    {s : Spec} (hs : s ∈ specs) {fd : Fun} (hfd : P.fun? s.orig = some fd) (k : Nat)
    (hCall : ∀ g vs, g < P.size → evalCall (applySpecs P specs) k g vs ≠ .timeout → evalCall P k g vs ≠ .timeout)
    (hSelf : ∀ vs frames, FramesOk s.consCtor.arity frames →
      evalCall (applySpecs P specs) k s.loop1Id (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) ≠ .timeout →
      evalCall P k s.orig vs ≠ .timeout)
    (c : Code) (bound : Src.NatSet) (ρ₁ ρ₂ : Env) (frames : List (List Val)) :
    (checkTrmcBody s.orig fd.params.length s.consCtor s.pos bound c).1 = true →
    (directCallees c).all (· < P.size) = true →
    CafHoist.maxCodeVar c < s.accVar →
    BoundOk bound ρ₁ →
    EnvLt s.accVar ρ₁ ρ₂ →
    ρ₂.get? s.accVar = some (buildAcc s.consCtor s.nilCtor s.pos frames) →
    FramesOk s.consCtor.arity frames →
    eval (applySpecs P specs) k ρ₂ [] (rewriteLoop1 s c) ≠ .timeout →
    eval P k ρ₁ [] c ≠ .timeout :=
  eval_backward_loop1_aux P specs hok hs hfd k hCall hSelf c.size c bound ρ₁ ρ₂ frames (Nat.le_refl _)

private theorem evalCall_backward_all (P : Program) (specs : List Spec) (hok : specsOk P specs = true) :
    ∀ k,
      (∀ g vs, g < P.size → evalCall (applySpecs P specs) k g vs ≠ .timeout → evalCall P k g vs ≠ .timeout) ∧
      (∀ s ∈ specs, ∀ vs frames, FramesOk s.consCtor.arity frames →
        evalCall (applySpecs P specs) k s.loop1Id (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) ≠ .timeout →
        evalCall P k s.orig vs ≠ .timeout) ∧
      (∀ c ρ J, (directCallees c).all (· < P.size) = true →
        (∀ e ∈ J, (directCallees e.body).all (· < P.size) = true) →
        eval (applySpecs P specs) k ρ J c ≠ .timeout → eval P k ρ J c ≠ .timeout) := by
  intro k; induction k with
  | zero =>
    have hSelf : ∀ s ∈ specs, ∀ vs frames, FramesOk s.consCtor.arity frames →
        evalCall (applySpecs P specs) 0 s.loop1Id (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) ≠ .timeout →
        evalCall P 0 s.orig vs ≠ .timeout := by
      intro s hs vs frames _ hnt
      obtain ⟨fd, hfd, _, hloop1, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
      simp only [evalCall, hloop1, makeLoop1Fun, List.length_append, List.length_singleton] at hnt
      simp only [evalCall, hfd]
      by_cases hlen : vs.length = fd.params.length
      · have : vs.length + 1 = fd.params.length + 1 := by omega
        simp [this] at hnt
      · simp [hlen]
    have hCall : ∀ g vs, g < P.size → evalCall (applySpecs P specs) 0 g vs ≠ .timeout → evalCall P 0 g vs ≠ .timeout := by
      intro g vs hg hnt
      by_cases hex : ∃ s ∈ specs, s.orig = g
      · obtain ⟨s, hs, rfl⟩ := hex
        obtain ⟨fd, hfd, hwrap, _, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
        simp only [evalCall, hwrap, makeWrapperFun] at hnt
        simp only [evalCall, hfd]
        exact hnt
      · have hnot : ∀ s ∈ specs, s.orig ≠ g := fun s hs h => hex ⟨s, hs, h⟩
        simpa [evalCall, applySpecs_fun?_other hok hg hnot] using hnt
    exact ⟨hCall, hSelf, fun c ρ J hcb hJ hnt =>
      eval_backward_plain P specs hok 0 hCall (fun _ h => by omega) (c.size + jweight J) c ρ J (Nat.le_refl _) hcb hJ hnt⟩
  | succ k0 ih =>
    have hSelf : ∀ s ∈ specs, ∀ vs frames, FramesOk s.consCtor.arity frames →
        evalCall (applySpecs P specs) (k0 + 1) s.loop1Id (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) ≠ .timeout →
        evalCall P (k0 + 1) s.orig vs ≠ .timeout := by
      intro s hs vs frames hokF hnt
      obtain ⟨_, _, _, _, _, _, fd0, hfd0, haccEq, _, _, _, _, hchk⟩ := specsOk_entry hok hs
      obtain ⟨fd, hfd, _, hloop1, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
      have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
      simp only [evalCall, hloop1, makeLoop1Fun, List.length_append, List.length_singleton] at hnt
      simp only [evalCall, hfd]
      by_cases hlen : vs.length = fd.params.length
      · have hlen1 : vs.length + 1 = fd.params.length + 1 := by omega
        simp only [hlen1, ↓reduceIte] at hnt
        simp only [hlen, ↓reduceIte]
        have hba : bindAll .leaf ((fd.params ++ [(s.accVar, Fir.Rep.tobj)]).map (·.1))
            (vs ++ [buildAcc s.consCtor s.nilCtor s.pos frames]) =
            (bindAll .leaf (fd.params.map (·.1)) vs).insert s.accVar (buildAcc s.consCtor s.nilCtor s.pos frames) := by
          have hcat : ∀ (ps : List Var) (vs0 : List Val) (ρ0 : Env) (x : Var) (vx : Val),
              vs0.length = ps.length →
              bindAll ρ0 (ps ++ [x]) (vs0 ++ [vx]) = (bindAll ρ0 ps vs0).insert x vx := by
            intro ps; induction ps with
            | nil => intro vs0 ρ0 x vx hl; cases vs0 with | nil => rfl | cons _ _ => simp at hl
            | cons p ps ihp =>
              intro vs0 ρ0 x vx hl
              cases vs0 with
              | nil => simp at hl
              | cons v0 vs0 => exact ihp vs0 (ρ0.insert p v0) x vx (Nat.succ.inj hl)
          simpa [List.map_append] using hcat (fd.params.map (·.1)) vs .leaf s.accVar _ (by simpa using hlen)
        rw [hba] at hnt
        exact eval_backward_loop1 P specs hok hs hfd k0 ih.1 (ih.2.1 s hs) fd.body
          (insertVars .leaf (fd.params.map (·.1)))
          (bindAll .leaf (fd.params.map (·.1)) vs)
          ((bindAll .leaf (fd.params.map (·.1)) vs).insert s.accVar (buildAcc s.consCtor s.nilCtor s.pos frames))
          frames hchk
          (allCalleesBelow_body (specsOk_calleesBelow hok) hfd)
          (by rw [haccEq]; exact freshBase_gt_body fd)
          (boundOk_bindAll (fd.params.map (·.1)) vs .leaf .leaf (by simpa using hlen) (fun _ h => by simp [Src.NatMap.contains, Src.NatMap.get?] at h))
          (envLt_insert_ge_right (fun _ _ => rfl) (Nat.le_refl _) _)
          (nm_get?_insert_self _ _ _) hokF hnt
      · simp [hlen]
    have hCall : ∀ g vs, g < P.size → evalCall (applySpecs P specs) (k0 + 1) g vs ≠ .timeout → evalCall P (k0 + 1) g vs ≠ .timeout := by
      intro g vs hg hnt
      by_cases hex : ∃ s ∈ specs, s.orig = g
      · obtain ⟨s, hs, rfl⟩ := hex
        obtain ⟨_, _, _, _, _, hvn, fd0, hfd0, _, _, _, hnilEq, hdist, _⟩ := specsOk_entry hok hs
        obtain ⟨fd, hfd, hwrap, _, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
        have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
        have hnilAr : s.nilCtor.arity = 0 := by
          simp only [validNilCtor, Bool.and_eq_true, beq_iff_eq] at hvn; exact hvn.1.1.1.1.1
        simp only [evalCall, hwrap, makeWrapperFun] at hnt
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte] at hnt
          rw [eval_bind_ctor] at hnt
          simp only [evalRhs, evalArgs, List.length_nil, hnilAr, ↓reduceIte, Result.bind_ok] at hnt
          rw [eval_tcall] at hnt
          have hparamLt : ∀ p ∈ fd.params.map (·.1), p < s.nilVar := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            have h1 := freshBase_gt_param fd hq
            have h2 : CafHoist.freshBase fd ≤ s.nilVar := by rw [hnilEq]; exact Nat.le_add_right _ 3
            exact Nat.lt_of_lt_of_le h1 h2
          have hevP : evalArgs ((bindAll .leaf (fd.params.map (·.1)) vs).insert s.nilVar (.ctor s.nilCtor []))
              (fd.params.map fun p => Arg.var p.1) = some vs := by
            have hmap : (fd.params.map fun p => Arg.var p.1) = (fd.params.map (·.1)).map Arg.var := by
              rw [List.map_map]; rfl
            rw [hmap]
            have hmaxP : CafHoist.maxArgsVar ((fd.params.map (·.1)).map Arg.var) < s.nilVar := by
              have haux : ∀ (xs : List Var), (∀ x ∈ xs, x < s.nilVar) →
                  CafHoist.maxArgsVar (xs.map Arg.var) < s.nilVar := by
                intro xs; induction xs with
                | nil => intro _; simp [CafHoist.maxArgsVar]; rw [hnilEq]; exact Nat.zero_lt_succ _
                | cons x xs ihx =>
                  intro hall
                  simp only [List.map_cons, CafHoist.maxArgsVar, CafHoist.maxArgVar, Nat.max_lt]
                  exact ⟨hall x List.mem_cons_self, ihx (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
              exact haux _ hparamLt
            rw [← envLt_evalArgs (envLt_insert_ge_right (fun _ _ => rfl) (Nat.le_refl _) _) hmaxP]
            exact evalArgs_vars_bindAll (fd.params.map (·.1)) vs .leaf (by simpa using hlen) hdist
          rw [evalArgs_append_one hevP (v := .ctor s.nilCtor []) (by simp only [Arg.eval, nm_get?_insert_self])] at hnt
          simp only [Result.ofOption, Result.bind_ok] at hnt
          have h0 := ih.2.1 s hs vs [] (fun _ h => nomatch h) (by simpa [buildAcc] using hnt)
          intro hto
          have hmon : evalCall P (k0 + 1) s.orig vs = evalCall P k0 s.orig vs :=
            evalCall_mono (P := P) s.orig vs (Nat.le_succ k0) h0
          rw [hto] at hmon; exact h0 hmon.symm
        · simp [evalCall, hfd, hlen]
      · have hnot : ∀ s ∈ specs, s.orig ≠ g := fun s hs h => hex ⟨s, hs, h⟩
        simp only [evalCall, applySpecs_fun?_other hok hg hnot] at hnt ⊢
        cases hfd : P.fun? g with
        | none => intro h; cases h
        | some fd =>
          rw [hfd] at hnt
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte] at hnt ⊢
            exact ih.2.2 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) []
              (allCalleesBelow_body (specsOk_calleesBelow hok) hfd) (fun _ h => nomatch h) hnt
          · simp [hlen]
    exact ⟨hCall, hSelf, fun c ρ J hcb hJ hnt =>
      eval_backward_plain P specs hok (k0 + 1) hCall (fun _ h => by cases h; exact ih.2.2)
        (c.size + jweight J) c ρ J (Nat.le_refl _) hcb hJ hnt⟩

private theorem applySpecs_fun?_params {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {f : FunId} (hf : f < P.size) {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (applySpecs P specs).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  by_cases hex : ∃ s ∈ specs, s.orig = f
  · obtain ⟨s, hs, rfl⟩ := hex
    obtain ⟨fd0, hfd0, hwrap, _, _⟩ := applySpecs_fun?_spec_aux P specs hok hs
    have hsame : fd0 = fd := Option.some.inj (hfd0.symm.trans hfd); subst fd0
    exact ⟨makeWrapperFun s fd, hwrap, rfl⟩
  · have hnot : ∀ s ∈ specs, s.orig ≠ f := fun s hs h => hex ⟨s, hs, h⟩
    exact ⟨fd, by rw [applySpecs_fun?_other hok hf hnot, hfd], rfl⟩

private theorem applySpecs_fun?_none {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    {f : FunId} (hf : f < P.size) (hnone : P.fun? f = none) :
    (applySpecs P specs).fun? f = none := by
  have hnot : ∀ s ∈ specs, s.orig ≠ f := by
    intro s hs heq
    obtain ⟨_, _, _, _, _, _, fd, hfd, _⟩ := specsOk_entry hok hs
    rw [heq, hnone] at hfd; cases hfd
  rw [applySpecs_fun?_other hok hf hnot, hnone]

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  rw [run_eq_ite P]
  let specs := discoverSpecs P
  change Sim Eq id (firRun P i) (firRun (if specsOk P specs then applySpecs P specs else P) i)
  split
  · rename_i hok
    obtain ⟨r, ns⟩ := i
    show Sim Eq id (firRun P (r, ns)) (firRun (applySpecs P specs) (r, ns))
    unfold firRun
    rw [applySpecs_exports]
    cases hget : P.exports[r]? with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some f =>
      dsimp only
      have hf : f < P.size := allCalleesBelow_export (specsOk_calleesBelow hok) (List.mem_of_getElem? hget)
      cases hfd : P.fun? f with
      | none =>
        rw [applySpecs_fun?_none hok hf hfd]
        exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some fd =>
        obtain ⟨fd', hfd', hplen⟩ := applySpecs_fun?_params hok hf hfd
        rw [hfd']
        have hcallSim : ∀ vs, Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (applySpecs P specs) k f vs) := by
          intro vs
          refine ⟨fun k hk => ?_, fun k hto => Or.inl ?_⟩
          · obtain ⟨k', hk'⟩ := (evalCall_forward_all P specs hok k).1 f vs hf hk
            exact ⟨k', by rw [hk']; exact Result.Refines.refl (fun _ => rfl)⟩
          · by_cases hnt : evalCall (applySpecs P specs) k f vs = .timeout
            · exact hnt
            · exact absurd hto ((evalCall_backward_all P specs hok k).1 f vs hf hnt)
        dsimp only
        rw [hplen]
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]
          exact hcallSim (litArgs ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hcallSim (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl
  · exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩, timeout := fun _ h => Or.inl h }

end Trmc

/-! ## Soundness of `DedupFun` (`Sim Eq id`) -/

namespace DedupFun

theorem applyCanon_size (P : Program) (canon : Src.NatMap FunId) : (applyCanon P canon).size = P.size := rfl
theorem applyCanon_exports (P : Program) (canon : Src.NatMap FunId) : (applyCanon P canon).exports = P.exports := rfl
theorem applyCanon_ctors (P : Program) (canon : Src.NatMap FunId) : (applyCanon P canon).ctors = P.ctors := rfl
theorem applyCanon_known (P : Program) (canon : Src.NatMap FunId) : (applyCanon P canon).known = P.known := rfl

theorem step_size (P : Program) : (step P).size = P.size := rfl
theorem step_exports (P : Program) : (step P).exports = P.exports := rfl
theorem step_ctors (P : Program) : (step P).ctors = P.ctors := rfl
theorem step_known (P : Program) : (step P).known = P.known := rfl

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem step_eq_ite (P : Program) :
    let canon := discoverCanon P
    step P = if !isEmpty canon && canonOk P canon then applyCanon P canon else P := by
  unfold step applyCanon; dsimp only
  split <;> rfl

private theorem evalRhs_applyCanon (P : Program) (canon : Src.NatMap FunId) (ρ : Env) (r : Rhs) :
    evalRhs (applyCanon P canon) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem applyCanon_fun? (P : Program) (canon : Src.NatMap FunId) (f : FunId) :
    (applyCanon P canon).fun? f =
      (P.fun? f).map (fun fd => { fd with body := rewriteCode canon fd.body }) := by
  unfold applyCanon Fir.Program.fun?
  dsimp only
  rw [CafHoist.mapWithKeyAux_get? _ P.funs 0 1 f]

mutual
private theorem codeEq_eq : ∀ {c1 c2 : Code}, codeEq c1 c2 = true → c1 = c2
  | .bind x1 r1 k1, .bind x2 r2 k2, h => by
    simp only [codeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, codeEq_eq h.2]
  | .jp j1 ps1 rec1 b1 k1, .jp j2 ps2 rec2 b2 k2, h => by
    simp only [codeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, codeEq_eq h.1.2, codeEq_eq h.2]
  | .jmp j1 as1, .jmp j2 as2, h => by
    simp only [codeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .case s1 alts1 d1, .case s2 alts2 d2, h => by
    simp only [codeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, altsEq_eq h.1.2, optEq_eq h.2]
  | .ret a1, .ret a2, h => by
    simp only [codeEq, beq_iff_eq] at h; rw [h]
  | .tcall g1 as1, .tcall g2 as2, h => by
    simp only [codeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .trap, .trap, _ => rfl
  | .bind .., .jp .., h | .bind .., .jmp .., h | .bind .., .case .., h
  | .bind .., .ret .., h | .bind .., .tcall .., h | .bind .., .trap, h
  | .jp .., .bind .., h | .jp .., .jmp .., h | .jp .., .case .., h
  | .jp .., .ret .., h | .jp .., .tcall .., h | .jp .., .trap, h
  | .jmp .., .bind .., h | .jmp .., .jp .., h | .jmp .., .case .., h
  | .jmp .., .ret .., h | .jmp .., .tcall .., h | .jmp .., .trap, h
  | .case .., .bind .., h | .case .., .jp .., h | .case .., .jmp .., h
  | .case .., .ret .., h | .case .., .tcall .., h | .case .., .trap, h
  | .ret .., .bind .., h | .ret .., .jp .., h | .ret .., .jmp .., h
  | .ret .., .case .., h | .ret .., .tcall .., h | .ret .., .trap, h
  | .tcall .., .bind .., h | .tcall .., .jp .., h | .tcall .., .jmp .., h
  | .tcall .., .case .., h | .tcall .., .ret .., h | .tcall .., .trap, h
  | .trap, .bind .., h | .trap, .jp .., h | .trap, .jmp .., h
  | .trap, .case .., h | .trap, .ret .., h | .trap, .tcall .., h => by cases h

private theorem altsEq_eq : ∀ {a1 a2 : List Alt}, altsEq a1 a2 = true → a1 = a2
  | [], [], _ => rfl
  | .mk k1 b1 :: r1, .mk k2 b2 :: r2, h => by
    simp only [altsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, codeEq_eq h.1.2, altsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [altsEq] at h

private theorem optEq_eq : ∀ {o1 o2 : Option Code}, optEq o1 o2 = true → o1 = o2
  | none, none, _ => rfl
  | some c1, some c2, h => congrArg some (codeEq_eq h)
  | none, some _, h | some _, none, h => by cases h
end

private theorem canonOk_get? {P : Program} {canon : Src.NatMap FunId}
    (hok : canonOk P canon = true) {f g : FunId} (hfg : canon.get? f = some g) :
    ∃ fd gd, P.fun? f = some fd ∧ P.fun? g = some gd ∧ fd.params = gd.params ∧ fd.body = gd.body := by
  have h := allWithKeyAux_get? _ canon 0 1 f g hok hfg
  simp only [Nat.zero_add, Nat.one_mul] at h
  cases hfd : P.fun? f with
  | none => rw [hfd] at h; cases h
  | some fd =>
    rw [hfd] at h
    cases hgd : P.fun? g with
    | none => rw [hgd] at h; cases h
    | some gd =>
      rw [hgd] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨fd, gd, rfl, rfl, h.1, codeEq_eq h.2⟩

private theorem evalCall_canon_eq {P : Program} {canon : Src.NatMap FunId}
    (hok : canonOk P canon = true) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall P k (resolve canon f) vs = evalCall P k f vs := by
  unfold resolve Src.NatMap.getD
  cases hfg : canon.get? f with
  | none => rfl
  | some g =>
    obtain ⟨fd, gd, hfd, hgd, hps, hbd⟩ := canonOk_get? hok hfg
    cases k <;> simp [evalCall, hfd, hgd, hps, hbd]

private def DedupJRel (canon : Src.NatMap FunId) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧
  e₁.charged = e₂.charged ∧
  e₁.env = e₂.env ∧
  e₁.params = e₂.params ∧
  e₂.body = rewriteCode canon e₁.body ∧
  e₁.isRec = e₂.isRec

private theorem dedupJRel_after {canon : Src.NatMap FunId} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : DedupJRel canon e₁ e₂) (hr : Forall2 (DedupJRel canon) r₁ r₂) :
    Forall2 (DedupJRel canon) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hp, hb, hrec⟩ := he
  unfold JEntry.after; rw [← hrec]
  split
  · exact .cons ⟨hid, rfl, henv, hp, hb, rfl⟩ hr
  · exact hr

private theorem dedupJRel_lookup {canon : Src.NatMap FunId} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (DedupJRel canon) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂,
        lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        DedupJRel canon e₁ e₂ ∧ Forall2 (DedupJRel canon) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, ← he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact dedupJRel_lookup j hrest

private theorem eval_applyCanon_step (P : Program) (canon : Src.NatMap FunId)
    (hok : canonOk P canon = true) (k : Nat)
    (hCall : ∀ g vs, evalCall (applyCanon P canon) k g vs = evalCall P k g vs)
    (hSmall : ∀ k', k' + 1 = k → ∀ c ρ J₁ J₂,
      Forall2 (DedupJRel canon) J₁ J₂ →
      eval (applyCanon P canon) k' ρ J₂ (rewriteCode canon c) = eval P k' ρ J₁ c) :
    ∀ m c ρ J₁ J₂, c.size + jweight J₁ ≤ m →
      Forall2 (DedupJRel canon) J₁ J₂ →
      eval (applyCanon P canon) k ρ J₂ (rewriteCode canon c) = eval P k ρ J₁ c := by
  intro m
  induction m with
  | zero => intro c _ J₁ _ hm _; have := Code.size_pos c; omega
  | succ m ih =>
    intro c ρ J₁ J₂ hm hJ
    cases c with
    | ret a => simp only [rewriteCode]; rw [eval_ret, eval_ret]
    | trap => simp only [rewriteCode]; rw [eval_trap, eval_trap]
    | tcall g as =>
      simp only [rewriteCode]
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        rw [hCall (resolve canon g) vs, evalCall_canon_eq hok k g vs]
    | bind x r body =>
      have hbodySz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [rewriteCode]
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok]
          rw [hCall (resolve canon g) vs, evalCall_canon_eq hok k g vs]
          cases evalCall P k g vs with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih body (ρ.insert x v) J₁ J₂ hbodySz hJ
          | _ => rfl
      | arg a =>
        simp only [rewriteCode]
        rw [eval_bind_arg, eval_bind_arg, evalRhs_applyCanon]
        cases evalRhs P ρ (.arg a) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hbodySz hJ
        | _ => rfl
      | ctor ci as =>
        simp only [rewriteCode]
        rw [eval_bind_ctor, eval_bind_ctor, evalRhs_applyCanon]
        cases evalRhs P ρ (.ctor ci as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hbodySz hJ
        | _ => rfl
      | proj y ck i =>
        simp only [rewriteCode]
        rw [eval_bind_proj, eval_bind_proj, evalRhs_applyCanon]
        cases evalRhs P ρ (.proj y ck i) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hbodySz hJ
        | _ => rfl
      | prim op as =>
        simp only [rewriteCode]
        rw [eval_bind_prim, eval_bind_prim, evalRhs_applyCanon]
        cases evalRhs P ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hbodySz hJ
        | _ => rfl
    | jp j ps rec b body =>
      simp only [rewriteCode]
      rw [eval_jp, eval_jp]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      exact ih body ρ _ _ hsz (.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hJ)
    | jmp j as =>
      simp only [rewriteCode]
      rw [eval_jmp, eval_jmp]
      rcases dedupJRel_lookup j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [Result.ofOption, Result.bind_ok]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.bind_ok, jumpTo]
          obtain ⟨hid, hch, henv, hps, hbd, hrec⟩ := he
          rw [← hps, ← hch, ← henv, hbd]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hce : e₁.charged with
            | true =>
              cases k with
              | zero => rfl
              | succ k0 =>
                exact hSmall k0 rfl e₁.body (bindAll e₁.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂)
                  (dedupJRel_after ⟨hid, hch, henv, hps, hbd, hrec⟩ hr)
            | false =>
              have hw := lookupJ_weight j h1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              exact ih e₁.body (bindAll e₁.env e₁.params vs)
                (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hce] at hm hw ⊢; omega)
                (dedupJRel_after ⟨hid, hch, henv, hps, hbd, hrec⟩ hr)
          · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [rewriteCode]
      rw [eval_case, eval_case, applyCanon_known]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts (applyCanon P canon) k ρ J₂ key (rewriteAlts canon as') (rewriteOpt canon d) =
                evalAlts P k ρ J₁ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro hsz
              cases d with
              | none => simp only [rewriteAlts, rewriteOpt, evalAlts]
              | some dc =>
                simp only [rewriteAlts, rewriteOpt, evalAlts]
                exact ih dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz
                simp only [rewriteAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)

private theorem eval_and_call_applyCanon (P : Program) (canon : Src.NatMap FunId)
    (hok : canonOk P canon = true) :
    ∀ k,
      (∀ g vs, evalCall (applyCanon P canon) k g vs = evalCall P k g vs) ∧
      (∀ c ρ J₁ J₂, Forall2 (DedupJRel canon) J₁ J₂ →
        eval (applyCanon P canon) k ρ J₂ (rewriteCode canon c) = eval P k ρ J₁ c) := by
  intro k
  induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (applyCanon P canon) 0 g vs = evalCall P 0 g vs := by
      intro g vs
      simp only [evalCall, applyCanon_fun?]
      cases P.fun? g <;> rfl
    exact ⟨hCall, fun c ρ J₁ J₂ hJ =>
      eval_applyCanon_step P canon hok 0 hCall (fun _ h => by omega)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hCall : ∀ g vs, evalCall (applyCanon P canon) (k0 + 1) g vs = evalCall P (k0 + 1) g vs := by
      intro g vs
      simp only [evalCall, applyCanon_fun?]
      cases hfd : P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact ih.2 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) [] [] .nil
        · simp only [hlen, ↓reduceIte]
    exact ⟨hCall, fun c ρ J₁ J₂ hJ =>
      eval_applyCanon_step P canon hok (k0 + 1) hCall
        (fun _ h => by cases h; exact ih.2)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩

theorem step_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (step P) i) := by
  rw [step_eq_ite P]
  let canon := discoverCanon P
  change Sim Eq id (firRun P i) (firRun (if !isEmpty canon && canonOk P canon then applyCanon P canon else P) i)
  split
  · rename_i hcond
    have hok : canonOk P canon = true := (Bool.and_eq_true _ _).mp hcond |>.2
    obtain ⟨r, ns⟩ := i
    show Sim Eq id (firRun P (r, ns)) (firRun (applyCanon P canon) (r, ns))
    unfold firRun
    rw [applyCanon_exports]
    cases P.exports[r]? with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some f =>
      dsimp only
      rw [applyCanon_fun?]
      cases P.fun? f with
      | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some fd =>
        simp only [Option.map_some]
        have hcallSim : ∀ vs, Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (applyCanon P canon) k f vs) := by
          intro vs
          refine ⟨fun k _ => ⟨k, by rw [(eval_and_call_applyCanon P canon hok k).1 f vs]; exact Result.Refines.refl (fun _ => rfl)⟩,
                  fun k h => Or.inl (by rw [(eval_and_call_applyCanon P canon hok k).1 f vs]; exact h)⟩
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]
          exact hcallSim (litArgs ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hcallSim (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl
  · exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩, timeout := fun _ h => Or.inl h }

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  unfold run
  have s12 : Sim Eq id (firRun P i) (firRun (step (step P)) i) :=
    (Sim.comp (Lang.mono (step (step P)) i) (step_sim P i) (step_sim (step P) i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono (step (step (step P))) i) s12 (step_sim (step (step P)) i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

end DedupFun

/-! ## Combined `FirOpt.run` soundness -/

private theorem runCore_size_le (P : Program) : P.size ≤ (runCore P).size := by
  unfold runCore
  dsimp only
  rw [AlphaRename.run_size, NatDemand.run_size, Sink.run_size, DeadFunStub.run_size,
      DedupFun.run_size, AlphaRename.run_size, DeadFunStub.run_size]
  have h7 := Trmc.run_size_le (SpecInline.run (SpecConstCtor.run (SpecInline.run (UnboxProd.run (CafHoist.run (Sink.run P))))))
  rw [SpecInline.run_size] at h7
  have h5 := SpecConstCtor.run_size_le (SpecInline.run (UnboxProd.run (CafHoist.run (Sink.run P))))
  rw [SpecInline.run_size] at h5
  have h3 := UnboxProd.run_size_le (CafHoist.run (Sink.run P))
  rw [CafHoist.run_size, Sink.run_size] at h3
  exact Nat.le_trans h3 (Nat.le_trans h5 h7)

private theorem runCore_exports (P : Program) : (runCore P).exports = P.exports := by
  simp only [runCore, AlphaRename.run_exports, NatDemand.run_exports, Sink.run_exports,
    DeadFunStub.run_exports, DedupFun.run_exports, Trmc.run_exports, SpecInline.run_exports,
    SpecConstCtor.run_exports, UnboxProd.run_exports, CafHoist.run_exports]

private theorem runCore_ctors (P : Program) : (runCore P).ctors = P.ctors := by
  simp only [runCore, AlphaRename.run_ctors, NatDemand.run_ctors, Sink.run_ctors,
    DeadFunStub.run_ctors, DedupFun.run_ctors, Trmc.run_ctors, SpecInline.run_ctors,
    SpecConstCtor.run_ctors, UnboxProd.run_ctors, CafHoist.run_ctors]

private theorem runCore_known (P : Program) : (runCore P).known = P.known := by
  simp only [runCore, AlphaRename.run_known, NatDemand.run_known, Sink.run_known,
    DeadFunStub.run_known, DedupFun.run_known, Trmc.run_known, SpecInline.run_known,
    SpecConstCtor.run_known, UnboxProd.run_known, CafHoist.run_known]

private theorem run_eq_runCore (P : Program) : run P = runCore P := by
  unfold run
  have he := runCore_exports P
  have hc := runCore_ctors P
  have hk := runCore_known P
  cases hq : runCore P with
  | mk fs sz ex ct kn =>
    rw [hq] at he hc hk
    dsimp only at he hc hk ⊢
    rw [he, hc, hk]

theorem run_size_le (P : Program) : P.size ≤ (run P).size := by
  rw [run_eq_runCore P]
  exact runCore_size_le P

theorem run_exports (P : Program) : (run P).exports = P.exports := rfl

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl

theorem run_known (P : Program) : (run P).known = P.known := rfl

/-- Combined clock map for `FirOpt.run`. -/
def clockMap (P : Program) (k : Nat) : Nat :=
  let P3 := UnboxProd.run (CafHoist.run (Sink.run P))
  let P5 := SpecConstCtor.run (SpecInline.run P3)
  SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) := by
  rw [run_eq_runCore P]
  unfold runCore clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P4 := SpecInline.run P3
  let P5 := SpecConstCtor.run P4
  let P6 := SpecInline.run P5
  let P7 := Trmc.run P6
  let P8 := DeadFunStub.run P7
  let P9 := AlphaRename.run P8
  let P10 := DedupFun.run P9
  let P11 := DeadFunStub.run P10
  let P12 := Sink.run P11
  let P13 := NatDemand.run P12
  let P14 := AlphaRename.run P13
  have s12 : Sim Eq (fun k => k + 1) (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (Sink.run_sim P i) (CafHoist.run_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq (fun k => k + 1) (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12 (UnboxProd.run_sim P2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14 : Sim Eq (fun k => SpecInline.clockMap P3 k + 1) (firRun P i) (firRun P4 i) :=
    (Sim.comp (Lang.mono P4 i) s13 (SpecInline.run_sim P3 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15 : Sim Eq (fun k => SpecInline.clockMap P3 k + 1) (firRun P i) (firRun P5 i) :=
    (Sim.comp (Lang.mono P5 i) s14 (SpecConstCtor.run_sim P4 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s16 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P6 i) :=
    (Sim.comp (Lang.mono P6 i) s15 (SpecInline.run_sim P5 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s17 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P7 i) :=
    (Sim.comp (Lang.mono P7 i) s16 (Trmc.run_sim P6 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s18 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P8 i) :=
    (Sim.comp (Lang.mono P8 i) s17 (DeadFunStub.run_sim P7 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s19 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P9 i) :=
    (Sim.comp (Lang.mono P9 i) s18 (AlphaRename.run_sim P8 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s110 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P10 i) :=
    (Sim.comp (Lang.mono P10 i) s19 (DedupFun.run_sim P9 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s111 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P11 i) :=
    (Sim.comp (Lang.mono P11 i) s110 (DeadFunStub.run_sim P10 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s112 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P12 i) :=
    (Sim.comp (Lang.mono P12 i) s111 (Sink.run_sim P11 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s113 : Sim Eq (fun k => SpecInline.clockMap P3 (SpecInline.clockMap P5 k) + 1) (firRun P i) (firRun P13 i) :=
    (Sim.comp (Lang.mono P13 i) s112 (NatDemand.run_sim P12 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono P14 i) s113 (AlphaRename.run_sim P13 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.FirOpt
