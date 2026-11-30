import IxCC.Link.Rename
import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Mono
import IxCC.Sem.ValModel
import IxCC.Src.Proof.NatMap

/-! # Relabelling simulation at `Fir` (`IxCC.Link.FirSim`)

One simulation, two uses (`IxCC.Link.Fir`). A program `B` that holds a relabelled copy of
program `A`'s functions (`Code.relabel κ φ`: constructor keys mapped by an injective `κ`,
calls by `φ`) runs every function `f` of `A` at `φ f` as `A` runs it, up to a value relation `R`
the evaluator respects (`Hyp`): `evalCall_refines` concludes `Result.Refines R`, clock for clock.

* The program's own functions in the linked program: `κ = id`, `φ = id`, `R = Eq`.
* The unit's functions in the linked program: `κ` the link's key map, `φ = (base + ·)`,
  `R v w := w = v.relabel κ`.

`Result.Refines` asks nothing of a stuck source, so the hypotheses are forward only: whatever
`A` reads (a variable, a constructor, a Boolean's info), `B` reads the related thing.

Strong induction on the clock; within a clock, well-founded on the evaluator's own measure, as
`Fir.eval_mono` (`Fir/Proof/Mono.lean`). The proof reads the evaluator through its bind-form
equations (`Fir/Proof/Unfold.lean`). -/

set_option autoImplicit false

namespace IxCC.Link.FirSim

open IxCC.Fir
open IxCC.Sem (Result later Forall2)
open IxCC.Key (CtorKey GKey)

/-! ## `Result.Refines` combinators -/

theorem refines_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {r : Result α} {r' : Result β} {f : α → Result γ} {g : β → Result δ}
    (h : Result.Refines R r r') (hf : ∀ v w, R v w → Result.Refines S (f v) (g w)) :
    Result.Refines S (r.bind f) (r'.bind g) := by
  cases h with
  | ok hvw => exact hf _ _ hvw
  | timeout => exact .timeout
  | trap => exact .trap
  | stuck => exact .stuck
  | resource failure => exact .resource failure

theorem refines_ofOption {α β : Type} {R : α → β → Prop} {o : Option α} {o' : Option β}
    (h : ∀ v, o = some v → ∃ w, o' = some w ∧ R v w) :
    Result.Refines R (Result.ofOption o) (Result.ofOption o') := by
  cases o with
  | none => exact .stuck
  | some v =>
    obtain ⟨w, hw, hvw⟩ := h v rfl
    rw [hw]
    exact .ok hvw

theorem refines_ofOption_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {o : Option α} {o' : Option β} {f : α → Result γ} {g : β → Result δ}
    (h : ∀ v, o = some v → ∃ w, o' = some w ∧ R v w)
    (hf : ∀ v w, o = some v → R v w → Result.Refines S (f v) (g w)) :
    Result.Refines S ((Result.ofOption o).bind f) ((Result.ofOption o').bind g) := by
  cases o with
  | none => exact .stuck
  | some v =>
    obtain ⟨w, hw, hvw⟩ := h v rfl
    rw [hw]
    exact hf v w rfl hvw

theorem refines_later {α β : Type} {R : α → β → Prop} (k : Nat) {f : Nat → Result α}
    {g : Nat → Result β} (h : ∀ j, j + 1 = k → Result.Refines R (f j) (g j)) :
    Result.Refines R (later k f) (later k g) := by
  cases k with
  | zero => exact .timeout
  | succ j => exact h j rfl

/-! ## Related environments and join stacks -/

/-- Forward relation of environments: every variable the source binds, the target binds to a
related value. -/
def EnvRel (R : Val → Val → Prop) (ρ ρ' : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → ∃ w, ρ'.get? x = some w ∧ R v w

theorem EnvRel.leaf (R : Val → Val → Prop) : EnvRel R .leaf .leaf := by
  intro x v h
  simp [Src.NatMap.get?] at h

theorem EnvRel.insert {R : Val → Val → Prop} {ρ ρ' : Env} (h : EnvRel R ρ ρ') (x : Var)
    {v w : Val} (hvw : R v w) : EnvRel R (ρ.insert x v) (ρ'.insert x w) := by
  intro y u hy
  rw [Src.NatMap.get?_insert] at hy ⊢
  by_cases hyx : y = x
  · simp only [hyx, ↓reduceIte, Option.some.injEq] at hy ⊢
    subst hy
    exact ⟨w, rfl, hvw⟩
  · simp only [hyx, ↓reduceIte] at hy ⊢
    exact h y u hy

theorem EnvRel.bindAll {R : Val → Val → Prop} :
    ∀ {ρ ρ' : Env} (xs : List Var) {vs ws : List Val}, EnvRel R ρ ρ' → Forall2 R vs ws →
      EnvRel R (Fir.bindAll ρ xs vs) (Fir.bindAll ρ' xs ws)
  | _, _, [], vs, ws, h, _ => by
    cases vs <;> cases ws <;> exact h
  | _, _, x :: xs, _, _, h, .nil => by simpa [Fir.bindAll] using h
  | _, _, x :: xs, _, _, h, .cons hvw hrest => by
    simp only [Fir.bindAll]
    exact EnvRel.bindAll xs (h.insert x hvw) hrest

/-- Related join-stack entries: the target's body is the relabelled source body. -/
structure JRelE (R : Val → Val → Prop) (κ : CtorKey → CtorKey) (φ : FunId → FunId)
    (e e' : JEntry) : Prop where
  id : e'.id = e.id
  charged : e'.charged = e.charged
  env : EnvRel R e.env e'.env
  params : e'.params = e.params
  body : e'.body = e.body.relabel κ φ
  isRec : e'.isRec = e.isRec

abbrev JRel (R : Val → Val → Prop) (κ : CtorKey → CtorKey) (φ : FunId → FunId) :
    List JEntry → List JEntry → Prop :=
  Forall2 (JRelE R κ φ)

theorem lookupJ_rel {R : Val → Val → Prop} {κ : CtorKey → CtorKey} {φ : FunId → FunId}
    (j : JoinId) : ∀ {J J' : List JEntry}, JRel R κ φ J J' →
      ∀ {e : JEntry} {rest : List JEntry}, lookupJ j J = some (e, rest) →
        ∃ e' rest', lookupJ j J' = some (e', rest') ∧ JRelE R κ φ e e' ∧ JRel R κ φ rest rest'
  | _, _, .nil, _, _, h => by simp [lookupJ] at h
  | e0 :: J, e0' :: J', .cons he hJ, e, rest, h => by
    simp only [lookupJ] at h ⊢
    rw [he.id]
    by_cases hid : e0.id = j
    · rw [ite_eq_left hid] at h
      rw [ite_eq_left hid]
      cases h
      exact ⟨e0', J', rfl, he, hJ⟩
    · rw [ite_eq_right hid] at h
      rw [ite_eq_right hid]
      exact lookupJ_rel j hJ h

theorem JRel.after {R : Val → Val → Prop} {κ : CtorKey → CtorKey} {φ : FunId → FunId}
    {e e' : JEntry} {rest rest' : List JEntry} (he : JRelE R κ φ e e')
    (hr : JRel R κ φ rest rest') : JRel R κ φ (e.after rest) (e'.after rest') := by
  unfold JEntry.after
  by_cases hr' : e.isRec = true
  · have hr'' : e'.isRec = true := by rw [he.isRec]; exact hr'
    rw [ite_eq_left hr', ite_eq_left hr'']
    exact .cons ⟨he.id, rfl, he.env, he.params, he.body, he.isRec⟩ hr
  · have hr'' : ¬ e'.isRec = true := by rw [he.isRec]; exact hr'
    rw [ite_eq_right hr', ite_eq_right hr'']
    exact hr

/-! ## The hypotheses -/

/-- What the simulation needs of the two programs and the value relation. -/
structure Hyp (A B : Program) (R : Val → Val → Prop) (κ : CtorKey → CtorKey)
    (γ : GKey → GKey) (φ : FunId → FunId) : Prop where
  /-- The key map is injective (a `case` compares keys). -/
  inj : ∀ a b, κ a = κ b → a = b
  /-- Every function of `A` is in `B` at `φ f`, relabelled. -/
  funs : ∀ f fd, A.fun? f = some fd → B.fun? (φ f) = some (fd.relabel κ γ φ)
  lit : ∀ l, R (.lit l) (.lit l)
  erased : R .erased .erased
  ctor : ∀ c fs fs', Forall2 R fs fs' → R (.ctor c fs) (.ctor (c.relabel κ) fs')
  /-- Reading a value as a constructor (a `Nat` literal peels with `known`). -/
  asCtor : ∀ v w key fs, R v w → v.asCtor A.known = some (key, fs) →
    ∃ fs', w.asCtor B.known = some (κ key, fs') ∧ Forall2 R fs fs'
  /-- Primitives on related arguments. -/
  prim : ∀ op vs ws, Forall2 R vs ws → Result.Refines R (primResult A op vs) (primResult B op ws)

section

variable {A B : Program} {R : Val → Val → Prop} {κ : CtorKey → CtorKey} {γ : GKey → GKey}
  {φ : FunId → FunId}

theorem Hyp.arg (H : Hyp A B R κ γ φ) {ρ ρ' : Env} (hρ : EnvRel R ρ ρ') (a : Arg) :
    ∀ v, a.eval ρ = some v → ∃ w, a.eval ρ' = some w ∧ R v w := by
  intro v hv
  cases a with
  | var x => exact hρ x v hv
  | lit l =>
    simp only [Arg.eval, Option.some.injEq] at hv
    subst hv
    exact ⟨_, rfl, H.lit l⟩
  | erased =>
    simp only [Arg.eval, Option.some.injEq] at hv
    subst hv
    exact ⟨_, rfl, H.erased⟩

theorem Hyp.args (H : Hyp A B R κ γ φ) {ρ ρ' : Env} (hρ : EnvRel R ρ ρ') :
    ∀ (as : List Arg) (vs : List Val), evalArgs ρ as = some vs →
      ∃ ws, evalArgs ρ' as = some ws ∧ Forall2 R vs ws
  | [], vs, h => by
    simp only [evalArgs, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | a :: as, vs, h => by
    rw [evalArgs_cons] at h
    cases ha : a.eval ρ with
    | none => rw [ha] at h; cases h
    | some v =>
      rw [ha] at h
      cases hs : evalArgs ρ as with
      | none => rw [hs] at h; cases h
      | some us =>
        rw [hs] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨w, hw, hvw⟩ := H.arg hρ a v ha
        obtain ⟨ws, hws, hrel⟩ := H.args hρ as us hs
        refine ⟨w :: ws, ?_, .cons hvw hrel⟩
        rw [evalArgs_cons, hw, hws]
        rfl

theorem Hyp.rhs (H : Hyp A B R κ γ φ) {ρ ρ' : Env} (hρ : EnvRel R ρ ρ') (r : Rhs)
    (hr : ∀ f as, r ≠ .call f as) :
    Result.Refines R (evalRhs A ρ r) (evalRhs B ρ' (r.relabel κ φ)) := by
  cases r with
  | arg a =>
    simp only [Rhs.relabel, evalRhs_arg]
    exact refines_ofOption (H.arg hρ a)
  | ctor c as =>
    simp only [Rhs.relabel, evalRhs_ctor]
    refine refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw => ?_
    by_cases hl : vs.length = c.arity
    · have hl' : ws.length = (c.relabel κ).arity := by
        rw [CtorInfo.relabel_arity, ← hvw.length]; exact hl
      rw [ite_eq_left hl, ite_eq_left hl']
      exact .ok (H.ctor c vs ws hvw)
    · rw [ite_eq_right hl]
      exact .stuck
  | proj x c i =>
    simp only [Rhs.relabel, evalRhs_proj]
    refine refines_ofOption_bind (hρ x) fun v w _ hvw => ?_
    unfold projVal
    cases hv : v.asCtor A.known with
    | none => exact .stuck
    | some p =>
      obtain ⟨c', fs⟩ := p
      obtain ⟨fs', hw, hfs⟩ := H.asCtor v w c' fs hvw hv
      simp only [hw]
      by_cases hc : c' = c
      · subst hc
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact refines_ofOption fun u hu => hfs.get hu
      · have hc' : κ c' ≠ κ c := fun h => hc (H.inj _ _ h)
        rw [ite_eq_right hc]
        exact .stuck
  | prim op as =>
    simp only [Rhs.relabel, evalRhs_prim]
    exact refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw => H.prim op vs ws hvw
  | call f as => exact absurd rfl (hr f as)

/-! ## The simulation -/

section

set_option linter.unusedSectionVars false

variable (H : Hyp A B R κ γ φ) {k : Nat}
  (ih : ∀ j < k, ∀ ρ ρ' J J' c, EnvRel R ρ ρ' → JRel R κ φ J J' →
    Result.Refines R (eval A j ρ J c) (eval B j ρ' J' (c.relabel κ φ)))
include H ih

theorem callFun_rel (fd : Fun) {vs ws : List Val} (hvw : Forall2 R vs ws) :
    Result.Refines R (callFun A k fd vs) (callFun B k (fd.relabel κ γ φ) ws) := by
  unfold callFun
  by_cases hl : vs.length = fd.params.length
  · have hl' : ws.length = (fd.relabel κ γ φ).params.length := by
      rw [Fun.relabel_params, ← hvw.length]; exact hl
    rw [ite_eq_left hl, ite_eq_left hl']
    simp only [Fun.relabel_params, Fun.relabel_body]
    exact refines_later k fun j hj =>
      ih j (by omega) _ _ [] [] fd.body (EnvRel.bindAll _ (EnvRel.leaf R) hvw) .nil
  · rw [ite_eq_right hl]
    exact .stuck

theorem evalCall_rel (f : FunId) {vs ws : List Val} (hvw : Forall2 R vs ws) :
    Result.Refines R (evalCall A k f vs) (evalCall B k (φ f) ws) := by
  rw [evalCall_eq, evalCall_eq]
  cases hf : A.fun? f with
  | none => exact .stuck
  | some fd =>
    rw [H.funs f fd hf]
    exact callFun_rel H ih fd hvw

theorem jumpTo_rel {e e' : JEntry} {rest rest' : List JEntry} (he : JRelE R κ φ e e')
    (hr : JRel R κ φ rest rest') {vs ws : List Val} (hvw : Forall2 R vs ws)
    (hfree : e.charged = false →
      Result.Refines R (eval A k (bindAll e.env e.params vs) (e.after rest) e.body)
        (eval B k (bindAll e'.env e.params ws) (e'.after rest') (e.body.relabel κ φ))) :
    Result.Refines R (jumpTo A k e rest vs) (jumpTo B k e' rest' ws) := by
  unfold jumpTo
  rw [he.params, he.charged, he.body, ← hvw.length]
  by_cases hl : vs.length = e.params.length
  · rw [ite_eq_left hl, ite_eq_left hl]
    by_cases hc : e.charged = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact refines_later k fun j hj =>
        ih j (by omega) _ _ _ _ e.body (EnvRel.bindAll _ he.env hvw) (JRel.after he hr)
    · rw [ite_eq_right hc, ite_eq_right hc]
      have hc' : e.charged = false := by simpa using hc
      exact hfree hc'
  · rw [ite_eq_right hl]
    exact .stuck

mutual

theorem eval_rel (ρ ρ' : Env) (J J' : List JEntry) (c : Code) (hρ : EnvRel R ρ ρ')
    (hJ : JRel R κ φ J J') :
    Result.Refines R (eval A k ρ J c) (eval B k ρ' J' (c.relabel κ φ)) := by
  match c with
  | .bind x (.call f as) c' =>
    simp only [Code.relabel, Rhs.relabel]
    rw [eval_bindCall, eval_bindCall]
    exact refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw =>
      refines_bind (evalCall_rel H ih f hvw) fun v w hvw' =>
        eval_rel _ _ J J' c' (hρ.insert x hvw') hJ
  | .bind x (.arg a) c' =>
    simp only [Code.relabel, Rhs.relabel]
    rw [eval_bind_arg, eval_bind_arg]
    exact refines_bind (H.rhs hρ (.arg a) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .bind x (.ctor ci as) c' =>
    simp only [Code.relabel, Rhs.relabel]
    rw [eval_bind_ctor, eval_bind_ctor]
    exact refines_bind (H.rhs hρ (.ctor ci as) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .bind x (.proj y ci i) c' =>
    simp only [Code.relabel, Rhs.relabel]
    rw [eval_bind_proj, eval_bind_proj]
    exact refines_bind (H.rhs hρ (.proj y ci i) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .bind x (.prim op as) c' =>
    simp only [Code.relabel, Rhs.relabel]
    rw [eval_bind_prim, eval_bind_prim]
    exact refines_bind (H.rhs hρ (.prim op as) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .jp j ps r b c' =>
    simp only [Code.relabel]
    rw [eval_jp, eval_jp]
    exact eval_rel _ _ _ _ c' hρ
      (.cons ⟨rfl, rfl, hρ, rfl, rfl, rfl⟩ hJ)
  | .jmp j as =>
    simp only [Code.relabel]
    rw [eval_jmp, eval_jmp]
    cases hl : lookupJ j J with
    | none => exact .stuck
    | some p =>
      obtain ⟨e, rest⟩ := p
      obtain ⟨e', rest', hl', he, hr⟩ := lookupJ_rel j hJ hl
      rw [hl']
      simp only [Result.ofOption, Result.bind_ok]
      refine refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw => ?_
      refine jumpTo_rel H ih he hr hvw fun hc => ?_
      have := jump_measure hl hc
      exact eval_rel _ _ _ _ e.body (EnvRel.bindAll _ he.env hvw) (JRel.after he hr)
  | .case x alts d =>
    simp only [Code.relabel]
    rw [eval_case, eval_case]
    refine refines_ofOption_bind (hρ x) fun v w _ hvw => ?_
    cases hv : v.asCtor A.known with
    | none => exact .stuck
    | some p =>
      obtain ⟨key, fs⟩ := p
      obtain ⟨fs', hw, _⟩ := H.asCtor v w key fs hvw hv
      simp only [hw]
      exact evalAlts_rel ρ ρ' J J' key alts d hρ hJ
  | .ret a =>
    simp only [Code.relabel]
    rw [eval_ret, eval_ret]
    exact refines_ofOption (H.arg hρ a)
  | .tcall f as =>
    simp only [Code.relabel]
    rw [eval_tcall, eval_tcall]
    exact refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw => evalCall_rel H ih f hvw
  | .trap =>
    simp only [Code.relabel]
    rw [eval_trap, eval_trap]
    exact .trap
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts_rel (ρ ρ' : Env) (J J' : List JEntry) (key : CtorKey) (alts : List Alt)
    (d : Option Code) (hρ : EnvRel R ρ ρ') (hJ : JRel R κ φ J J') :
    Result.Refines R (evalAlts A k ρ J key alts d)
      (evalAlts B k ρ' J' (κ key) (Code.relabelAlts κ φ alts) (Code.relabelOpt κ φ d)) := by
  match alts, d with
  | [], some c =>
    simp only [Code.relabelAlts, Code.relabelOpt]
    rw [evalAlts_nil, evalAlts_nil]
    exact eval_rel ρ ρ' J J' c hρ hJ
  | [], none =>
    simp only [Code.relabelAlts, Code.relabelOpt]
    rw [evalAlts_nil, evalAlts_nil]
    exact .stuck
  | .mk key' body :: rest, d =>
    simp only [Code.relabelAlts]
    rw [evalAlts_cons, evalAlts_cons]
    by_cases hk : key' = key
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact eval_rel ρ ρ' J J' body hρ hJ
    · have hk' : κ key' ≠ κ key := fun h => hk (H.inj _ _ h)
      rw [ite_eq_right hk, ite_eq_right hk']
      exact evalAlts_rel ρ ρ' J J' key rest d hρ hJ
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

end

end

/-- **The relabelling simulation**, every clock. -/
theorem eval_refines (H : Hyp A B R κ γ φ) :
    ∀ k ρ ρ' J J' c, EnvRel R ρ ρ' → JRel R κ φ J J' →
      Result.Refines R (eval A k ρ J c) (eval B k ρ' J' (c.relabel κ φ)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun ρ ρ' J J' c hρ hJ => eval_rel H ih ρ ρ' J J' c hρ hJ

/-- **The relabelling simulation** of a call: `B` runs `φ f` as `A` runs `f`. -/
theorem evalCall_refines (H : Hyp A B R κ γ φ) (k : Nat) (f : FunId) {vs ws : List Val}
    (hvw : Forall2 R vs ws) : Result.Refines R (evalCall A k f vs) (evalCall B k (φ f) ws) :=
  evalCall_rel H (fun j _ => eval_refines H j) f hvw

theorem run_refines (H : Hyp A B R κ γ φ) (k : Nat) (f : FunId) {vs ws : List Val}
    (hvw : Forall2 R vs ws) : Result.Refines R (run A k f vs) (run B k (φ f) ws) :=
  evalCall_refines H k f hvw

end

end IxCC.Link.FirSim
