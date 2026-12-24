import IxCC.Own.Plain.WordToNatFuse
import IxCC.Own.Plain.Proof.Sink

/-! # Soundness of `UInt*.toNat` comparison & narrowing fusion (`Own.Plain.WordToNatFuse`)

Proves exact-clock refinement `Sim Eq id (firRun P i) (firRun (WordToNatFuse.run P) i)` and
call-level `Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (WordToNatFuse.run P) k f vs)`,
plus metadata preservation (`run_size`, `run_exports`, `run_ctors`, `run_known`, `run_fun?`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.WordToNatFuse

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt
  EnvAgreeOn bindAll_agree arg_eval_congr evalArgs_congr evalRhs_congr)

/-! ## Metadata preservation -/

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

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

theorem run_fun? (P : Program) (f : FunId) : (run P).fun? f = (P.fun? f).map fuseFun :=
  natMap_get?_map fuseFun P.funs f

theorem evalRhs_run (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (run P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

/-! ## Semantics of `.prim (.word w .toNat) [.var u]` -/

private theorem evalRhs_wordToNat (P : Program) (ρ : Env) (w : Src.Width) (u : Var) :
    evalRhs P ρ (.prim (.word w .toNat) [.var u]) = .stuck ∨
      ∃ v, evalRhs P ρ (.prim (.word w .toNat) [.var u]) = .ok v ∧ ρ.get? u = some v := by
  simp only [evalRhs, evalArgs, Arg.eval]
  cases hu : ρ.get? u with
  | none => exact Or.inl rfl
  | some v =>
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        have hneq : (Src.WordOp.toNat == Src.WordOp.ofNat) = false := rfl
        have hprim : primResult P (.word w .toNat) [.lit (.nat n)] =
            if n < w.size then .ok (.lit (.nat n)) else .stuck := by
          simp only [primResult, natArgs, Option.map_some, Lam.Prim.sem, Lam.wordSem,
            Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval, Src.WordResult.val,
            hneq, bne_self_eq_false, Bool.false_or]
          by_cases hlt : n < w.size
          · simp [hlt]
          · simp [hlt, arrResult]
        simp only [hprim]
        by_cases hlt : n < w.size
        · simp only [hlt, ↓reduceIte]
          exact Or.inr ⟨.lit (.nat n), rfl, rfl⟩
        · simp only [hlt, ↓reduceIte]
          exact Or.inl trivial
      | str _ =>
        exact Or.inl (by simp [primResult, natArgs, arrResult])
    | ctor _ _ | erased =>
      exact Or.inl (by simp [primResult, natArgs, arrResult])

/-! ## Single-program substitution equality (`eval_substCode`) -/

/-- Environment relation for dropping `t := word .toNat u`: `ρ₁` and `ρ₂` agree on every
variable other than `t`, and `ρ₁[t] = ρ₂[u]`. -/
private def EnvSub (t u : Var) (ρ₁ ρ₂ : Env) : Prop :=
  (∀ y, y ≠ t → ρ₁.get? y = ρ₂.get? y) ∧ ρ₁.get? t = ρ₂.get? u

private theorem EnvSub.of_insert {t u : Var} {ρ : Env} {v : Val} (hu : ρ.get? u = some v) :
    EnvSub t u (ρ.insert t v) ρ :=
  ⟨fun _ hy => Src.NatMap.get?_insert_ne _ _ hy, by rw [Src.NatMap.get?_insert_self, hu]⟩

private theorem EnvSub.insert_ne {t u x : Var} {v : Val} {ρ₁ ρ₂ : Env}
    (hxt : x ≠ t) (hxu : x ≠ u) (h : EnvSub t u ρ₁ ρ₂) :
    EnvSub t u (ρ₁.insert x v) (ρ₂.insert x v) := by
  refine ⟨fun y hyt => ?_, ?_⟩
  · by_cases hyx : y = x
    · subst hyx; rw [Src.NatMap.get?_insert_self, Src.NatMap.get?_insert_self]
    · rw [Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_insert_ne _ _ hyx]
      exact h.1 y hyt
  · rw [Src.NatMap.get?_insert_ne _ _ hxt.symm, Src.NatMap.get?_insert_ne _ _ hxu.symm]
    exact h.2

private theorem EnvSub.bindAll_ne {t u : Var} :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      ps.contains t = false →
      ps.contains u = false →
      EnvSub t u ρ₁ ρ₂ →
      EnvSub t u (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | p :: ps, v :: vs, ρ₁, ρ₂, hlen, hnt, hnu, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnt hnu
    simp only [bindAll]
    exact EnvSub.bindAll_ne hlen hnt.2 hnu.2 (h.insert_ne hnt.1.symm hnu.1.symm)

private theorem substArg_eval {t u : Var} {ρ₁ ρ₂ : Env} (h : EnvSub t u ρ₁ ρ₂) (a : Arg) :
    (substArg t u a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    simp only [substArg]
    by_cases hyt : y = t
    · subst hyt; simp only [beq_self_eq_true, ↓reduceIte, Arg.eval]; exact h.2.symm
    · simp only [beq_eq_false_iff_ne.mpr hyt, Bool.false_eq_true, ↓reduceIte, Arg.eval]
      exact (h.1 y hyt).symm

private theorem substArgs_eval {t u : Var} {ρ₁ ρ₂ : Env} (h : EnvSub t u ρ₁ ρ₂) :
    ∀ (as : List Arg), evalArgs ρ₂ (substArgs t u as) = evalArgs ρ₁ as
  | [] => rfl
  | a :: as => by
    simp only [substArgs, evalArgs, substArg_eval h a, substArgs_eval h as]

private theorem evalRhs_substRhs {Q : Program} {t u : Var} {ρ₁ ρ₂ : Env}
    (h : EnvSub t u ρ₁ ρ₂) {r : Rhs} (hc : canFuseRhs t r = true) :
    evalRhs Q ρ₁ r = evalRhs Q ρ₂ (substRhs t u r) := by
  cases r with
  | prim op as =>
    simp only [canFuseRhs, substRhs] at hc ⊢
    by_cases hf : isFusePrim op as = true
    · simp only [hf, ↓reduceIte, evalRhs, substArgs_eval h as]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      have hnt : argsHas t as = false := by simpa using hc
      exact evalRhs_congr fun y hy => h.1 y (fun hyt => by
        subst hyt; simp [rhsHas, hnt] at hy)
  | arg a =>
    simp only [canFuseRhs, Bool.not_eq_true'] at hc
    simp only [substRhs]
    exact evalRhs_congr fun y hy => h.1 y (fun hyt => by
      subst hyt; simp [hc] at hy)
  | ctor ci as =>
    simp only [canFuseRhs, Bool.not_eq_true'] at hc
    simp only [substRhs]
    exact evalRhs_congr fun y hy => h.1 y (fun hyt => by
      subst hyt; simp [hc] at hy)
  | proj z ci i =>
    simp only [canFuseRhs, Bool.not_eq_true'] at hc
    simp only [substRhs]
    exact evalRhs_congr fun y hy => h.1 y (fun hyt => by
      subst hyt; simp [hc] at hy)
  | call f as =>
    simp only [substRhs]; rfl

/-- Two-mode join-point entry relation for `eval_substCode`: either the entry is in
environment-congruence mode (`body` unchanged, environments agree on non-param free vars), or
it is in substitution mode (`t`/`u` not shadowed by `params`, `body₂ = substCode t u body₁`,
`EnvSub t u e₁.env e₂.env`). -/
private def JEntrySub (t u : Var) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧ e₁.isRec = e₂.isRec ∧
  ((e₂.body = e₁.body ∧
    EnvAgreeOn (fun y => e₁.params.contains y = false ∧ freeInCode y e₁.body = true)
      e₁.env e₂.env) ∨
   (e₁.params.contains t = false ∧ e₁.params.contains u = false ∧
    canFuseCode t u e₁.body = true ∧ e₂.body = substCode t u e₁.body ∧
    EnvSub t u e₁.env e₂.env))

private theorem JEntrySub.refl (t u : Var) (e : JEntry) : JEntrySub t u e e :=
  ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, EnvAgreeOn.refl _ _⟩⟩

private theorem JEntrySub.after {t u : Var} {e₁ e₂ : JEntry} {rest₁ rest₂ : List JEntry}
    (he : JEntrySub t u e₁ e₂) (hrest : Forall2 (JEntrySub t u) rest₁ rest₂) :
    Forall2 (JEntrySub t u) (e₁.after rest₁) (e₂.after rest₂) := by
  obtain ⟨hid, _, hps, hrec, hmode⟩ := he
  unfold JEntry.after
  rw [← hrec]
  cases e₁.isRec with
  | false => simpa using hrest
  | true =>
    simp only [↓reduceIte]
    exact Forall2.cons ⟨hid, rfl, hps, rfl, hmode⟩ hrest

private theorem lookupJ_sub {t u : Var} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JEntrySub t u) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ rest₁ e₂ rest₂,
        lookupJ j J₁ = some (e₁, rest₁) ∧ lookupJ j J₂ = some (e₂, rest₂) ∧
        JEntrySub t u e₁ e₂ ∧ Forall2 (JEntrySub t u) rest₁ rest₂
  | [], [], .nil => Or.inl ⟨rfl, rfl⟩
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, ← he.1]
    split
    · exact Or.inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hr⟩
    · exact lookupJ_sub j hr

private def ModeRel (t u : Var) (c₁ c₂ : Code) (ρ₁ ρ₂ : Env) : Prop :=
  (c₂ = c₁ ∧ EnvAgreeOn (fun y => freeInCode y c₁ = true) ρ₁ ρ₂) ∨
  (canFuseCode t u c₁ = true ∧ c₂ = substCode t u c₁ ∧ EnvSub t u ρ₁ ρ₂)

private def AltsModeRel (t u : Var) (alts₁ alts₂ : List Alt) (d₁ d₂ : Option Code)
    (ρ₁ ρ₂ : Env) : Prop :=
  (alts₂ = alts₁ ∧ d₂ = d₁ ∧
    EnvAgreeOn (fun y => (freeInAlts y alts₁ || freeInOpt y d₁) = true) ρ₁ ρ₂) ∨
  (canFuseAlts t u alts₁ = true ∧ canFuseOpt t u d₁ = true ∧
    alts₂ = substAlts t u alts₁ ∧ d₂ = substOpt t u d₁ ∧ EnvSub t u ρ₁ ρ₂)

mutual
private theorem eval_subst_mode (Q : Program) (t u : Var) (k : Nat)
    {ρ₁ ρ₂ : Env} {J₁ J₂ : List JEntry} (c₁ c₂ : Code)
    (hm : ModeRel t u c₁ c₂ ρ₁ ρ₂) (hJ : Forall2 (JEntrySub t u) J₁ J₂) :
    eval Q k ρ₁ J₁ c₁ = eval Q k ρ₂ J₂ c₂ := by
  match c₁ with
  | .bind x r body =>
    rcases hm with ⟨rfl, hρ⟩ | ⟨hcf, rfl, hsub⟩
    · cases r with
      | call f as =>
        rw [eval_bindCall, eval_bindCall]
        have has : evalArgs ρ₁ as = evalArgs ρ₂ as :=
          evalArgs_congr (hρ.mono fun y hy => by simp [freeInCode, rhsHas, hy])
        rw [has]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok]
          cases evalCall Q k f vs with
          | ok v =>
            simp only [Result.bind_ok]
            refine eval_subst_mode Q t u k body body (Or.inl ⟨rfl, EnvAgreeOn.insert ?_⟩) hJ
            intro y ⟨hne, hy⟩
            exact hρ y (by simp [freeInCode, hy, Ne.symm hne])
          | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        rw [eval_bind_arg, eval_bind_arg]
        have hr : evalRhs Q ρ₁ (.arg a) = evalRhs Q ρ₂ (.arg a) :=
          evalRhs_congr (hρ.mono fun y hy => by simp [freeInCode, hy])
        rw [hr]
        cases evalRhs Q ρ₂ (.arg a) with
        | ok v =>
          simp only [Result.bind_ok]
          refine eval_subst_mode Q t u k body body (Or.inl ⟨rfl, EnvAgreeOn.insert ?_⟩) hJ
          intro y ⟨hne, hy⟩; exact hρ y (by simp [freeInCode, hy, Ne.symm hne])
        | timeout | resource _ | trap | stuck => rfl
      | ctor ci as =>
        rw [eval_bind_ctor, eval_bind_ctor]
        have hr : evalRhs Q ρ₁ (.ctor ci as) = evalRhs Q ρ₂ (.ctor ci as) :=
          evalRhs_congr (hρ.mono fun y hy => by simp [freeInCode, hy])
        rw [hr]
        cases evalRhs Q ρ₂ (.ctor ci as) with
        | ok v =>
          simp only [Result.bind_ok]
          refine eval_subst_mode Q t u k body body (Or.inl ⟨rfl, EnvAgreeOn.insert ?_⟩) hJ
          intro y ⟨hne, hy⟩; exact hρ y (by simp [freeInCode, hy, Ne.symm hne])
        | timeout | resource _ | trap | stuck => rfl
      | proj z ci i =>
        rw [eval_bind_proj, eval_bind_proj]
        have hr : evalRhs Q ρ₁ (.proj z ci i) = evalRhs Q ρ₂ (.proj z ci i) :=
          evalRhs_congr (hρ.mono fun y hy => by simp [freeInCode, hy])
        rw [hr]
        cases evalRhs Q ρ₂ (.proj z ci i) with
        | ok v =>
          simp only [Result.bind_ok]
          refine eval_subst_mode Q t u k body body (Or.inl ⟨rfl, EnvAgreeOn.insert ?_⟩) hJ
          intro y ⟨hne, hy⟩; exact hρ y (by simp [freeInCode, hy, Ne.symm hne])
        | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        rw [eval_bind_prim, eval_bind_prim]
        have hr : evalRhs Q ρ₁ (.prim op as) = evalRhs Q ρ₂ (.prim op as) :=
          evalRhs_congr (hρ.mono fun y hy => by simp [freeInCode, hy])
        rw [hr]
        cases evalRhs Q ρ₂ (.prim op as) with
        | ok v =>
          simp only [Result.bind_ok]
          refine eval_subst_mode Q t u k body body (Or.inl ⟨rfl, EnvAgreeOn.insert ?_⟩) hJ
          intro y ⟨hne, hy⟩; exact hρ y (by simp [freeInCode, hy, Ne.symm hne])
        | timeout | resource _ | trap | stuck => rfl
    · simp only [canFuseCode, Bool.and_eq_true] at hcf
      obtain ⟨hcr, hck⟩ := hcf
      have hbodyMode : ∀ (v : Val),
          ModeRel t u body (if (x == t || x == u) = true then body else substCode t u body)
            (ρ₁.insert x v) (ρ₂.insert x v) := by
        intro v
        by_cases hxt : x = t
        · subst hxt
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          refine Or.inl ⟨rfl, EnvAgreeOn.insert fun y ⟨hne, _⟩ => hsub.1 y hne⟩
        · by_cases hxu : x = u
          · subst hxu
            simp only [beq_eq_false_iff_ne.mpr hxt, beq_self_eq_true, Bool.false_or, ↓reduceIte]
            simp only [beq_eq_false_iff_ne.mpr hxt, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte, Bool.not_eq_true'] at hck
            refine Or.inl ⟨rfl, EnvAgreeOn.insert fun y ⟨_, hy⟩ => hsub.1 y (fun hyt => by
              subst hyt; rw [hck] at hy; cases hy)⟩
          · simp only [beq_eq_false_iff_ne.mpr hxt, beq_eq_false_iff_ne.mpr hxu,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            simp only [beq_eq_false_iff_ne.mpr hxt, beq_eq_false_iff_ne.mpr hxu,
              Bool.false_eq_true, ↓reduceIte] at hck
            exact Or.inr ⟨hck, rfl, hsub.insert_ne hxt hxu⟩
      cases r with
      | call f as =>
        simp only [substCode, substRhs]
        rw [eval_bindCall, eval_bindCall]
        simp only [canFuseRhs, rhsHas, Bool.not_eq_true'] at hcr
        have has : evalArgs ρ₁ as = evalArgs ρ₂ as :=
          evalArgs_congr fun y hy => hsub.1 y (fun hyt => by subst hyt; simp [hcr] at hy)
        rw [has]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok]
          cases evalCall Q k f vs with
          | ok v =>
            simp only [Result.bind_ok]
            exact eval_subst_mode Q t u k body _ (hbodyMode v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        simp only [substCode, substRhs]
        have hr := evalRhs_substRhs (Q := Q) hsub hcr
        simp only [substRhs] at hr
        rw [eval_bind_arg, eval_bind_arg, hr]
        cases evalRhs Q ρ₂ (.arg a) with
        | ok v =>
          simp only [Result.bind_ok]
          exact eval_subst_mode Q t u k body _ (hbodyMode v) hJ
        | timeout | resource _ | trap | stuck => rfl
      | ctor ci as =>
        simp only [substCode, substRhs]
        have hr := evalRhs_substRhs (Q := Q) hsub hcr
        simp only [substRhs] at hr
        rw [eval_bind_ctor, eval_bind_ctor, hr]
        cases evalRhs Q ρ₂ (.ctor ci as) with
        | ok v =>
          simp only [Result.bind_ok]
          exact eval_subst_mode Q t u k body _ (hbodyMode v) hJ
        | timeout | resource _ | trap | stuck => rfl
      | proj z ci i =>
        simp only [substCode, substRhs]
        have hr := evalRhs_substRhs (Q := Q) hsub hcr
        simp only [substRhs] at hr
        rw [eval_bind_proj, eval_bind_proj, hr]
        cases evalRhs Q ρ₂ (.proj z ci i) with
        | ok v =>
          simp only [Result.bind_ok]
          exact eval_subst_mode Q t u k body _ (hbodyMode v) hJ
        | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [substCode]
        have hr := evalRhs_substRhs (Q := Q) hsub hcr
        simp only [substRhs] at hr ⊢
        by_cases hf : isFusePrim op as = true
        · simp only [hf, ↓reduceIte] at hr ⊢
          rw [eval_bind_prim, eval_bind_prim, hr]
          cases evalRhs Q ρ₂ (.prim op (substArgs t u as)) with
          | ok v =>
            simp only [Result.bind_ok]
            exact eval_subst_mode Q t u k body _ (hbodyMode v) hJ
          | timeout | resource _ | trap | stuck => rfl
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          rw [eval_bind_prim, eval_bind_prim, hr]
          cases evalRhs Q ρ₂ (.prim op as) with
          | ok v =>
            simp only [Result.bind_ok]
            exact eval_subst_mode Q t u k body _ (hbodyMode v) hJ
          | timeout | resource _ | trap | stuck => rfl
  | .jp j ps rec b body =>
    rcases hm with ⟨rfl, hρ⟩ | ⟨hcf, rfl, hsub⟩
    · rw [eval_jp, eval_jp]
      have he : JEntrySub t u
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps, body := b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, hρ.mono fun y ⟨hnm, hb⟩ => by
          simp only [freeInCode, hnm, hb, Bool.not_false, Bool.and_self, Bool.true_or]⟩⟩
      exact eval_subst_mode Q t u k body body
        (Or.inl ⟨rfl, hρ.mono fun y hy => by simp [freeInCode, hy]⟩) (Forall2.cons he hJ)
    · simp only [canFuseCode, Bool.and_eq_true] at hcf
      obtain ⟨hcb, hck⟩ := hcf
      simp only [substCode]
      rw [eval_jp, eval_jp]
      have he : JEntrySub t u
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps,
            body := if (ps.contains t || ps.contains u) = true then b else substCode t u b,
            isRec := rec } := by
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        dsimp only
        by_cases hpt : ps.contains t = true
        · simp only [hpt, Bool.true_or, ↓reduceIte]
          exact Or.inl ⟨trivial, fun y ⟨hnm, _⟩ => hsub.1 y (fun hyt => by
            subst hyt; rw [hpt] at hnm; cases hnm)⟩
        · have hptF : ps.contains t = false := Bool.eq_false_iff.mpr hpt
          by_cases hpu : ps.contains u = true
          · simp only [hptF, hpu, Bool.false_or, ↓reduceIte]
            simp only [hptF, hpu, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hcb
            exact Or.inl ⟨trivial, fun y ⟨_, hb⟩ => hsub.1 y (fun hyt => by
              subst hyt; rw [hcb] at hb; cases hb)⟩
          · have hpuF : ps.contains u = false := Bool.eq_false_iff.mpr hpu
            simp only [hptF, hpuF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            simp only [hptF, hpuF, Bool.false_eq_true, ↓reduceIte] at hcb
            exact Or.inr ⟨trivial, trivial, hcb, trivial, hsub⟩
      exact eval_subst_mode Q t u k body (substCode t u body)
        (Or.inr ⟨hck, rfl, hsub⟩) (Forall2.cons he hJ)
  | .jmp j as =>
    have has : evalArgs ρ₁ as = evalArgs ρ₂ as ∧ c₂ = .jmp j as := by
      rcases hm with ⟨rfl, hρ⟩ | ⟨hcf, rfl, hsub⟩
      · exact ⟨evalArgs_congr (hρ.mono fun y hy => by simpa [freeInCode] using hy), rfl⟩
      · simp only [canFuseCode, Bool.not_eq_true'] at hcf
        exact ⟨evalArgs_congr fun y hy => hsub.1 y (fun hyt => by
          subst hyt; simp [hcf] at hy), rfl⟩
    obtain ⟨has, rfl⟩ := has
    rw [eval_jmp, eval_jmp]
    rcases lookupJ_sub j hJ with ⟨h1, h2⟩ | ⟨e₁, rest₁, e₂, rest₂, h1, h2, he, hrest⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2, has]
      cases evalArgs ρ₂ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo]
        have hafter := he.after hrest
        obtain ⟨_, hchg, hps, _, hbody⟩ := he
        rw [← hps, ← hchg]
        by_cases hlen : vs.length = e₁.params.length
        · simp only [hlen, ↓reduceIte]
          have hjm : ModeRel t u e₁.body e₂.body
              (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs) := by
            rcases hbody with ⟨hbEq, henv⟩ | ⟨hnt, hnu, hcf, hbEq, hsub⟩
            · exact Or.inl ⟨hbEq, bindAll_agree hlen henv⟩
            · exact Or.inr ⟨hcf, hbEq, EnvSub.bindAll_ne hlen hnt hnu hsub⟩
          cases hc : e₁.charged with
          | true =>
            simp only [↓reduceIte]
            cases k with
            | zero => rfl
            | succ k =>
              simp only [Sem.later_succ]
              exact eval_subst_mode Q t u k e₁.body e₂.body hjm hafter
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact eval_subst_mode Q t u k e₁.body e₂.body hjm hafter
        · simp [hlen]
  | .case x alts d =>
    rcases hm with ⟨rfl, hρ⟩ | ⟨hcf, rfl, hsub⟩
    · rw [eval_case, eval_case]
      rw [hρ x (by simp [freeInCode])]
      cases ρ₂.get? x with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor Q.known with
        | none => rfl
        | some p =>
          exact evalAlts_subst_mode Q t u k p.1 alts alts d d
            (Or.inl ⟨rfl, rfl, hρ.mono fun y hy => by
              rcases Bool.or_eq_true_iff.mp hy with ha | hd
              · simp [freeInCode, ha]
              · simp [freeInCode, hd]⟩) hJ
    · simp only [canFuseCode, Bool.and_eq_true, bne_iff_ne] at hcf
      obtain ⟨⟨hxt, hca⟩, hcd⟩ := hcf
      simp only [substCode]
      rw [eval_case, eval_case, hsub.1 x hxt]
      cases ρ₂.get? x with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor Q.known with
        | none => rfl
        | some p =>
          exact evalAlts_subst_mode Q t u k p.1 alts (substAlts t u alts) d (substOpt t u d)
            (Or.inr ⟨hca, hcd, rfl, rfl, hsub⟩) hJ
  | .ret a =>
    rcases hm with ⟨rfl, hρ⟩ | ⟨hcf, rfl, hsub⟩
    · rw [eval_ret, eval_ret, arg_eval_congr (hρ.mono fun y hy => by simpa [freeInCode] using hy)]
    · simp only [canFuseCode, Bool.not_eq_true'] at hcf
      simp only [substCode]
      rw [eval_ret, eval_ret, arg_eval_congr fun y hy => hsub.1 y (fun hyt => by
        subst hyt; simp [hcf] at hy)]
  | .tcall f as =>
    rcases hm with ⟨rfl, hρ⟩ | ⟨hcf, rfl, hsub⟩
    · rw [eval_tcall, eval_tcall, evalArgs_congr (hρ.mono fun y hy => by simpa [freeInCode] using hy)]
    · simp only [canFuseCode, Bool.not_eq_true'] at hcf
      simp only [substCode]
      rw [eval_tcall, eval_tcall, evalArgs_congr fun y hy => hsub.1 y (fun hyt => by
        subst hyt; simp [hcf] at hy)]
  | .trap =>
    rcases hm with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [eval_trap, eval_trap]
    · simp only [substCode]; rw [eval_trap, eval_trap]
termination_by (k, c₁.size + jweight J₁)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       try simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       try simp only [Code.size]
       omega)

private theorem evalAlts_subst_mode (Q : Program) (t u : Var) (k : Nat)
    {ρ₁ ρ₂ : Env} {J₁ J₂ : List JEntry} (key : Key.CtorKey)
    (alts₁ alts₂ : List Alt) (d₁ d₂ : Option Code) :
    AltsModeRel t u alts₁ alts₂ d₁ d₂ ρ₁ ρ₂ → Forall2 (JEntrySub t u) J₁ J₂ →
    evalAlts Q k ρ₁ J₁ key alts₁ d₁ = evalAlts Q k ρ₂ J₂ key alts₂ d₂ := by
  cases alts₁ with
  | nil =>
    cases d₁ with
    | none =>
      intro hm _
      rcases hm with ⟨h1, h2, _⟩ | ⟨_, _, h1, h2, _⟩
      · rw [h1, h2, evalAlts_nil, evalAlts_nil]
      · rw [h1, h2]; simp only [substAlts, substOpt]; rw [evalAlts_nil, evalAlts_nil]
    | some c =>
      intro hm hJ
      rcases hm with ⟨h1, h2, hρ⟩ | ⟨_, hcd, h1, h2, hsub⟩
      · rw [h1, h2, evalAlts_nil, evalAlts_nil]
        exact eval_subst_mode Q t u k c c
          (Or.inl ⟨rfl, hρ.mono fun y hy => by simp [freeInAlts, freeInOpt, hy]⟩) hJ
      · rw [h1, h2]
        simp only [canFuseOpt] at hcd
        simp only [substAlts, substOpt]
        rw [evalAlts_nil, evalAlts_nil]
        exact eval_subst_mode Q t u k c (substCode t u c) (Or.inr ⟨hcd, rfl, hsub⟩) hJ
  | cons a rest =>
    cases a with
    | mk key' body =>
      intro hm hJ
      rcases hm with ⟨h1, h2, hρ⟩ | ⟨hca, hcd, h1, h2, hsub⟩
      · rw [h1, h2, evalAlts_cons, evalAlts_cons]
        split
        · exact eval_subst_mode Q t u k body body
            (Or.inl ⟨rfl, hρ.mono fun y hy => by simp [freeInAlts, hy]⟩) hJ
        · exact evalAlts_subst_mode Q t u k key rest rest d₁ d₁
            (Or.inl ⟨rfl, rfl, hρ.mono fun y hy => by
              rcases Bool.or_eq_true_iff.mp hy with hr | hd
              · simp [freeInAlts, hr]
              · simp [freeInAlts, hd]⟩) hJ
      · rw [h1, h2]
        simp only [canFuseAlts, Bool.and_eq_true] at hca
        simp only [substAlts]
        rw [evalAlts_cons, evalAlts_cons]
        split
        · exact eval_subst_mode Q t u k body (substCode t u body)
            (Or.inr ⟨hca.1, rfl, hsub⟩) hJ
        · exact evalAlts_subst_mode Q t u k key rest (substAlts t u rest) d₁ (substOpt t u d₁)
            (Or.inr ⟨hca.2, hcd, rfl, rfl, hsub⟩) hJ
termination_by (k, Code.altsSize alts₁ + Code.optSize d₁ + jweight J₁ + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals try simp only [Code.altsSize]
  all_goals try simp only [Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)
end

private theorem eval_substCode_eq {Q : Program} {t u : Var} {k : Nat} {ρ : Env} {v : Val}
    {J : List JEntry} {c : Code} (hu : ρ.get? u = some v) (hcf : canFuseCode t u c = true) :
    eval Q k (ρ.insert t v) J c = eval Q k ρ J (substCode t u c) := by
  have hJ : Forall2 (JEntrySub t u) J J := by
    induction J with
    | nil => exact .nil
    | cons e rest ih => exact .cons (JEntrySub.refl t u e) ih
  exact eval_subst_mode Q t u k c (substCode t u c)
    (Or.inr ⟨hcf, rfl, EnvSub.of_insert hu⟩) hJ

/-! ## Program-level refinement (`eval_fuseCode_refines`) -/

private def JEntryFuse (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.env = e₂.env ∧ e₁.params = e₂.params ∧
  e₁.isRec = e₂.isRec ∧ e₂.body = fuseCode e₁.body

private theorem JEntryFuse.after {e₁ e₂ : JEntry} {rest₁ rest₂ : List JEntry}
    (he : JEntryFuse e₁ e₂) (hrest : Forall2 JEntryFuse rest₁ rest₂) :
    Forall2 JEntryFuse (e₁.after rest₁) (e₂.after rest₂) := by
  obtain ⟨hid, _, henv, hps, hrec, hbody⟩ := he
  unfold JEntry.after
  rw [← hrec]
  cases e₁.isRec with
  | false => simpa using hrest
  | true =>
    simp only [↓reduceIte]
    exact Forall2.cons ⟨hid, rfl, henv, hps, rfl, hbody⟩ hrest

private theorem lookupJ_fuse (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 JEntryFuse J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ rest₁ e₂ rest₂,
        lookupJ j J₁ = some (e₁, rest₁) ∧ lookupJ j J₂ = some (e₂, rest₂) ∧
        JEntryFuse e₁ e₂ ∧ Forall2 JEntryFuse rest₁ rest₂
  | [], [], .nil => Or.inl ⟨rfl, rfl⟩
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, ← he.1]
    split
    · exact Or.inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hr⟩
    · exact lookupJ_fuse j hr

mutual
private theorem eval_fuseCode_refines (P : Program) (k : Nat) (ρ : Env)
    {J₁ J₂ : List JEntry} (c : Code) (hJ : Forall2 JEntryFuse J₁ J₂) :
    Result.Refines Eq (eval P k ρ J₁ c) (eval (run P) k ρ J₂ (fuseCode c)) := by
  match c with
  | .bind x r body =>
    cases r with
    | call f as =>
      simp only [fuseCode]
      rw [eval_bindCall, eval_bindCall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        have hcall := evalCall_fuse_refines P k f vs
        generalize evalCall P k f vs = r1 at hcall
        generalize evalCall (run P) k f vs = r2 at hcall
        cases hcall with
        | ok hv =>
          subst hv
          simp only [Result.bind_ok]
          exact eval_fuseCode_refines P k (ρ.insert x _) body hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | stuck => exact .stuck
        | resource e => exact .resource e
    | arg a =>
      simp only [fuseCode]
      rw [eval_bind_arg, eval_bind_arg, evalRhs_run]
      cases evalRhs P ρ (.arg a) with
      | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
      | timeout => exact .timeout
      | resource e => exact .resource e
      | trap => exact .trap
      | stuck => exact .stuck
    | ctor ci as =>
      simp only [fuseCode]
      rw [eval_bind_ctor, eval_bind_ctor, evalRhs_run]
      cases evalRhs P ρ (.ctor ci as) with
      | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
      | timeout => exact .timeout
      | resource e => exact .resource e
      | trap => exact .trap
      | stuck => exact .stuck
    | proj z ci i =>
      simp only [fuseCode]
      rw [eval_bind_proj, eval_bind_proj, evalRhs_run]
      cases evalRhs P ρ (.proj z ci i) with
      | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
      | timeout => exact .timeout
      | resource e => exact .resource e
      | trap => exact .trap
      | stuck => exact .stuck
    | prim op as =>
      cases op with
      | word w wop =>
        cases wop with
        | toNat =>
          cases as with
          | cons a rest =>
            cases rest with
            | nil =>
              cases a with
              | var u =>
                simp only [fuseCode]
                by_cases hcf : canFuseCode x u (fuseCode body) = true
                · simp only [hcf, ↓reduceIte]
                  rw [eval_bind_prim]
                  rcases evalRhs_wordToNat P ρ w u with hst | ⟨v, hok, hu⟩
                  · rw [hst]; exact .stuck
                  · rw [hok, Result.bind_ok]
                    rw [← eval_substCode_eq hu hcf]
                    exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
                · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                  rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
                  cases evalRhs P ρ (.prim (.word w .toNat) [.var u]) with
                  | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
                  | timeout => exact .timeout
                  | resource e => exact .resource e
                  | trap => exact .trap
                  | stuck => exact .stuck
              | lit _ | erased =>
                simp only [fuseCode]
                rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
                cases evalRhs P ρ (.prim (.word w .toNat) [_]) with
                | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
                | timeout => exact .timeout
                | resource e => exact .resource e
                | trap => exact .trap
                | stuck => exact .stuck
            | cons _ _ =>
              simp only [fuseCode]
              rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
              cases evalRhs P ρ (.prim (.word w .toNat) _) with
              | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
              | timeout => exact .timeout
              | resource e => exact .resource e
              | trap => exact .trap
              | stuck => exact .stuck
          | nil =>
            simp only [fuseCode]
            rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
            cases evalRhs P ρ (.prim (.word w .toNat) []) with
            | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
            | timeout => exact .timeout
            | resource e => exact .resource e
            | trap => exact .trap
            | stuck => exact .stuck
        | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
        | complement | neg | decEq | decLt | decLe | ofNat | convert _
        | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
        | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
          simp only [fuseCode]
          rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
          cases evalRhs P ρ (.prim (.word w _) as) with
          | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
      | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
      | natLand | natLor | natXor | natShl | natShr | natPred | natBlt | arr _ =>
        simp only [fuseCode]
        rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
        cases evalRhs P ρ (.prim _ as) with
        | ok v => simp only [Result.bind_ok]; exact eval_fuseCode_refines P k (ρ.insert x v) body hJ
        | timeout => exact .timeout
        | resource e => exact .resource e
        | trap => exact .trap
        | stuck => exact .stuck
  | .jp j ps rec b body =>
    simp only [fuseCode]
    rw [eval_jp, eval_jp]
    exact eval_fuseCode_refines P k ρ body
      (Forall2.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hJ)
  | .jmp j as =>
    simp only [fuseCode]
    rw [eval_jmp, eval_jmp]
    rcases lookupJ_fuse j hJ with ⟨h1, h2⟩ | ⟨e₁, rest₁, e₂, rest₂, h1, h2, he, hrest⟩
    · rw [h1, h2]; exact .stuck
    · rw [h1, h2]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo]
        have hafter := he.after hrest
        obtain ⟨_, hchg, henv, hps, _, hbody⟩ := he
        rw [← hps, ← hchg, ← henv, hbody]
        by_cases hlen : vs.length = e₁.params.length
        · simp only [hlen, ↓reduceIte]
          cases hc : e₁.charged with
          | true =>
            simp only [↓reduceIte]
            cases k with
            | zero => exact .timeout
            | succ k =>
              simp only [Sem.later_succ]
              exact eval_fuseCode_refines P k (bindAll e₁.env e₁.params vs) e₁.body hafter
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact eval_fuseCode_refines P k (bindAll e₁.env e₁.params vs) e₁.body hafter
        · simp only [hlen, ↓reduceIte]; exact .stuck
  | .case x alts d =>
    simp only [fuseCode]
    rw [eval_case, eval_case, run_known]
    cases ρ.get? x with
    | none => exact .stuck
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      cases v.asCtor P.known with
      | none => exact .stuck
      | some p => exact evalAlts_fuseCode_refines P k ρ p.1 alts d hJ
  | .ret a =>
    simp only [fuseCode]
    rw [eval_ret, eval_ret]
    exact Result.Refines.refl fun _ => rfl
  | .tcall f as =>
    simp only [fuseCode]
    rw [eval_tcall, eval_tcall]
    cases evalArgs ρ as with
    | none => exact .stuck
    | some vs =>
      simp only [Result.ofOption, Result.bind_ok]
      exact evalCall_fuse_refines P k f vs
  | .trap =>
    simp only [fuseCode]
    rw [eval_trap, eval_trap]
    exact .trap
termination_by (k, c.size + jweight J₁)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       try simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       try simp only [Code.size]
       omega)

private theorem evalAlts_fuseCode_refines (P : Program) (k : Nat) (ρ : Env)
    {J₁ J₂ : List JEntry} (key : Key.CtorKey) (alts : List Alt) (d : Option Code)
    (hJ : Forall2 JEntryFuse J₁ J₂) :
    Result.Refines Eq (evalAlts P k ρ J₁ key alts d)
      (evalAlts (run P) k ρ J₂ key (fuseAlts alts) (fuseOpt d)) := by
  match alts with
  | [] =>
    simp only [fuseAlts]
    rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => exact .stuck
    | some c =>
      simp only [fuseOpt]
      exact eval_fuseCode_refines P k ρ c hJ
  | .mk key' body :: rest =>
    simp only [fuseAlts]
    rw [evalAlts_cons, evalAlts_cons]
    split
    · exact eval_fuseCode_refines P k ρ body hJ
    · exact evalAlts_fuseCode_refines P k ρ key rest d hJ
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J₁ + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals try simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

theorem evalCall_fuse_refines (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    Result.Refines Eq (evalCall P k f vs) (evalCall (run P) k f vs) := by
  rw [evalCall_eq, evalCall_eq, run_fun?]
  cases P.fun? f with
  | none => exact .stuck
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, fuseFun]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ↓reduceIte]
      cases k with
      | zero => exact .timeout
      | succ k =>
        simp only [Sem.later_succ]
        exact eval_fuseCode_refines P k (bindAll .leaf (fd.params.map (·.1)) vs) fd.body .nil
    · simp only [hlen, ↓reduceIte]; exact .stuck
termination_by (k, 0)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left; omega
end

/-! ## Clocked simulation and language refinement -/

theorem run_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) where
  forward k _ := ⟨k, evalCall_fuse_refines P k f vs⟩
  timeout k h := by
    have hr := evalCall_fuse_refines P k f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (run P) (r, ns))
  unfold firRun
  rw [run_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [run_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, fuseFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact run_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.WordToNatFuse
