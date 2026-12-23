import IxCK.Resource.Proof.CheckSound
import IxCK.Kernel.Rules.Annot
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.Cached.KnotC
import IxCK.Kernel.Verify.Cached.MainC
import IxCK.Kernel.Verify.Abstract

/-!
# Oracle-to-Canonical Soundness Bridge (`IxCK.Resource.Proof.CanonBridge`)

Bridges the decidable, fuel-bounded class oracle (`IxCK.Resource.oracleClassifier`,
backed by `Ix.Kernel.Cached.coreKnotI`) to the kernel's relational rules
(`Ix.Kernel.Rules.Annot`, `Ix.Kernel.Rules.Red`, `Ix.Kernel.Rules.Infer`,
`Ix.Kernel.Level.eval`) and to `IxCK.Resource.Statement`'s canonical classes
(`canonClassifier`, `ReadsCanon`), composing with `IxCK.Resource.Proof.checkSound`
to yield `checkSound_canon` and strengthened mode-safety theorems (`ModeSafeExt`,
`ModeSafeCanon`, `ModeSafeCanonExt`).
-/

namespace IxCK.Resource.Proof

open IxCK.Resource Ixon
open Ix.Kernel (Env Key Expr CheckMode Level EnvWF)
open Ix.Kernel.Cached (CState CSOK coreKnotI ssimC)
open Ix.Kernel.Rules (Red Infer Annot)

/-! ## 1. Kernel Verification Bridges & `OracleM` Algebra -/

/-- Every environment accepted by the verified cached kernel fold satisfies `EnvWF`. -/
theorem checkDecls_envWF (V : Type w) [Ix.Kernel.SetTheory V]
    {ev : Ix.Kernel.Evidences .anon} {ds : Array (Ix.Kernel.Declaration .anon)}
    {cfg : Ix.Kernel.Cached.FoldConfig} {env : Env .anon}
    (h : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok env) :
    EnvWF env := by
  obtain ⟨mp⟩ := Ix.Kernel.Cached.checkDecls_sound_cfg (V := V) rfl h
  exact mp.base2.wf

/-- `annotateCore` yields a `Rules.Annot` derivation at any mode and fuel. -/
theorem annotateCore_bridge {mode : CheckMode} {env : Env .anon} :
    ∀ {fuel d : Nat} {e e' : KExpr},
      Ix.Kernel.annotateCore mode env fuel d e = .ok e' →
      Annot d e e'
  | 0, _, _, _, h => by
    rw [Ix.Kernel.annotateCore_zero] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, d, e, e', h => by
    cases e with
    | bvar i =>
      rw [Ix.Kernel.annotateCore_succ] at h
      simp only [Ix.Kernel.annotateBody, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .bvar
    | fvar idx ty =>
      rw [Ix.Kernel.annotateCore_succ] at h
      simp only [Ix.Kernel.annotateBody, pure, Except.pure] at h
      split at h
      · rename_i hlt
        simp only [Except.ok.injEq] at h
        subst h; exact .fvar hlt
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    | sort u =>
      rw [Ix.Kernel.annotateCore_succ] at h
      simp only [Ix.Kernel.annotateBody, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .sort
    | const n us =>
      rw [Ix.Kernel.annotateCore_succ] at h
      simp only [Ix.Kernel.annotateBody, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .const
    | lit l =>
      cases l with
      | natVal n =>
        rw [Ix.Kernel.annotateCore_succ] at h
        simp only [Ix.Kernel.annotateBody, pure, Except.pure] at h
        split at h
        · simp only [Except.ok.injEq] at h; subst h; exact .lit
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      | strVal s =>
        rw [Ix.Kernel.annotateCore_succ] at h
        simp only [Ix.Kernel.annotateBody, pure, Except.pure] at h
        split at h
        · simp only [Except.ok.injEq] at h; subst h; exact .lit
        · simp [throw, throwThe, MonadExceptOf.throw] at h
    | app f a =>
      obtain ⟨f', a', hf, ha, rfl, -⟩ := Ix.Kernel.annotateCore_app_inv h
      exact .app (annotateCore_bridge hf) (annotateCore_bridge ha)
    | forallE ty body mb =>
      obtain ⟨ty', body', pw, hty, hbody, rfl⟩ := Ix.Kernel.annotateCore_forallE_inv h
      exact .forallE (annotateCore_bridge hty) (annotateCore_bridge hbody)
    | lam ty body mb =>
      obtain ⟨ty', body', pw, hty, hbody, rfl⟩ := Ix.Kernel.annotateCore_lam_inv h
      exact .lam (annotateCore_bridge hty) (annotateCore_bridge hbody)
    | proj sn i pe =>
      obtain ⟨e'', _, _, he, _, _, _, _, _, _, _, _, rfl⟩ := Ix.Kernel.annotateCore_proj_inv h
      exact .proj (annotateCore_bridge he)
    | letE ty v b lm =>
      obtain ⟨_, _, _, _, hb, -⟩ := Ix.Kernel.annotateCore_letE_inv h
      exact .letE (annotateCore_bridge hb)

private theorem level_eval_one_zero_implies_simplify_zero :
    ∀ u : Level, Level.eval (fun _ => 1) u = 0 → Level.simplify u = .zero
  | .zero, _ => rfl
  | .param _, h => by simp [Level.eval] at h
  | .succ _, h => by simp [Level.eval] at h
  | .max a b, h => by
    simp only [Level.eval] at h
    have ha : Level.eval (fun _ => 1) a = 0 := by omega
    have hb : Level.eval (fun _ => 1) b = 0 := by omega
    simp [Level.simplify, level_eval_one_zero_implies_simplify_zero a ha,
      level_eval_one_zero_implies_simplify_zero b hb, Level.combining]
  | .imax a b, h => by
    simp only [Level.eval] at h
    have hb : Level.eval (fun _ => 1) b = 0 := by
      split at h
      · assumption
      · omega
    have hsb := level_eval_one_zero_implies_simplify_zero b hb
    unfold Level.simplify
    dsimp only
    rw [hsb]
    simp

/-- Completeness of `Level.isEquiv u .zero`: `some false` refutes `∀ φ, eval φ u = 0`. -/
theorem isEquiv_zero_false_not_all_zero {u : Level}
    (h : Level.isEquiv u .zero = some false) :
    ¬ (∀ φ, Level.eval φ u = 0) := by
  intro hall
  have h1 : Level.eval (fun _ => 1) u = 0 := hall (fun _ => 1)
  have hsimp : Level.simplify u = .zero := level_eval_one_zero_implies_simplify_zero u h1
  have htrue : Level.isEquiv u .zero = some true :=
    Level.isEquiv_zero_of_isZero (by simp [Level.isZero, hsimp])
  rw [htrue] at h
  cases h

/-- Annotated reduction: either syntactic identity (for already-WHNF heads skipped by
`oWhnfM`) or `Rules.Annot` followed by `Rules.Red`. -/
def RedA (env : Env .anon) (d : Nat) (e W : KExpr) : Prop :=
  W = e ∨ ∃ e', Annot d e e' ∧ Red env d e' W

/-- Annotated full-grade type inference: `Rules.Annot` followed by `Rules.Infer .full`. -/
def InferA (env : Env .anon) (d : Nat) (e T : KExpr) : Prop :=
  ∃ e', Annot d e e' ∧ Infer env .full d e' T

/-- An expression whose `Rules.Annot` image at depth `d` is itself (e.g. already annotated,
`letE`-free expressions with normalized projection names and binder `pw` metadata). -/
def AnnotFixed (d : Nat) (e : KExpr) : Prop :=
  ∀ e', Annot d e e' → e' = e

theorem RedA.toRed {env : Env .anon} {d : Nat} {e W : KExpr}
    (hfix : AnnotFixed d e) (h : RedA env d e W) : Red env d e W := by
  rcases h with rfl | ⟨e', hann, hred⟩
  · exact .refl
  · rw [← hfix e' hann]; exact hred

theorem InferA.toInfer {env : Env .anon} {d : Nat} {e T : KExpr}
    (hfix : AnnotFixed d e) (h : InferA env d e T) : Infer env .full d e T := by
  obtain ⟨e', hann, hinf⟩ := h
  rw [← hfix e' hann]; exact hinf

private theorem OracleM_pure_elim {α : Type} {a b : α} {s s' : CState .anon}
    (h : (pure a : OracleM α).run s = .ok (b, s')) : a = b ∧ s = s' := by
  change Except.ok (a, s) = Except.ok (b, s') at h
  injection h with hp
  exact Prod.mk.inj hp

private theorem OracleM_bind_elim {α β : Type} {m : OracleM α} {f : α → OracleM β}
    {s s' : CState .anon} {b : β}
    (h : (m >>= f).run s = .ok (b, s')) :
    ∃ a s₁, m.run s = .ok (a, s₁) ∧ (f a).run s₁ = .ok (b, s') := by
  change (m.run s).bind (fun p => (f p.1).run p.2) = Except.ok (b, s') at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem OracleM_throw_elim {α : Type} {w : String} {s s' : CState .anon} {a : α}
    (h : (throw w : OracleM α).run s = .ok (a, s')) : False := by
  change (Except.error w : Except String (α × CState .anon)) = Except.ok (a, s') at h
  cases h

private theorem OracleM_run'_elim {α : Type} {m : OracleM α} {s : CState .anon} {a : α}
    (h : m.run' s = .ok a) : ∃ s', m.run s = .ok (a, s') := by
  change (Prod.fst <$> m.run s) = Except.ok a at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok p =>
    rw [hm] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    exact ⟨p.2, by rw [← h]⟩

private theorem liftKernel_elim {α : Type} {m : Ix.Kernel.Cached.CheckCM .anon α}
    {st st' : CState .anon} {res : Option α}
    (h : (liftKernel m).run st = .ok (res, st')) :
    (∃ a, res = some a ∧ m.run st = .ok (a, st')) ∨
    (res = none ∧ st' = st) := by
  unfold liftKernel at h
  change (match m.run st with
    | Except.ok (a, st₁) => Except.ok (some a, st₁)
    | Except.error (.internal msg) => Except.error (internalDeclineMsg msg)
    | Except.error _ => Except.ok (none, st)) = Except.ok (res, st') at h
  cases hm : m.run st with
  | ok p =>
    rw [hm] at h
    injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact Or.inl ⟨p.1, rfl, rfl⟩
  | error e =>
    rw [hm] at h
    cases e with
    | internal _ => cases h
    | _ =>
      injection h with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Or.inr ⟨rfl, rfl⟩

/-- Soundness of `oWhnfM`: preserves `CSOK`, preserves `WScoped d`, and produces a
`RedA` (`Rules.Annot` + `Rules.Red`) witness whenever it returns `some W`. -/
theorem oWhnfM_sound {env : Env .anon} (henv : EnvWF env) (fuel d : Nat)
    {e : KExpr} {st st' : CState .anon} {res : Option KExpr}
    (hs : CSOK .verified env st) (hw : Expr.WScoped d e)
    (h : (oWhnfM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) d e).run st = .ok (res, st')) :
    CSOK .verified env st' ∧
    (∀ W, res = some W → Expr.WScoped d W ∧ RedA env d e W) := by
  have hsim := ssimC (mode := .verified) rfl env henv fuel
  have hnonWhnf : ∀ {e0 : KExpr}, Expr.WScoped d e0 →
      (do
        match ← liftKernel ((coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel).annotate d e0) with
        | none => pure none
        | some e' => liftKernel ((coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel).whnf d e') : OracleM (Option KExpr)).run st
        = .ok (res, st') →
      CSOK .verified env st' ∧
      (∀ W, res = some W → Expr.WScoped d W ∧ RedA env d e0 W) := by
    intro e0 hw0 h0
    obtain ⟨oa, st₁, ha, hrest⟩ := OracleM_bind_elim h0
    rcases liftKernel_elim ha with ⟨e', rfl, haRun⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F₁, hF₁⟩ := hsim.annotate hs rfl hw0 e' st₁ haRun
      have hann : Annot d e0 e' := annotateCore_bridge hF₁
      rcases liftKernel_elim hrest with ⟨W, rfl, hwRun⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hs₂, w, ⟨rfl, hww⟩, F₂, hF₂⟩ := hsim.whnf hs₁ rfl hwv W st' hwRun
        have hred : Red env d e' W := Ix.Kernel.Rules.whnf_bridge hF₂
        exact ⟨hs₂, fun W' hW' => by
          injection hW' with hEq; subst hEq; exact ⟨hww, Or.inr ⟨e', hann, hred⟩⟩⟩
      · exact ⟨hs₁, fun _ hW => by cases hW⟩
    · obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrest
      exact ⟨hs, fun _ hW => by cases hW⟩
  unfold oWhnfM at h
  cases e with
  | sort u | fvar idx ty | forallE A B m | lam A B m | lit l =>
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h
    exact ⟨hs, fun W hW => by injection hW with hEq; subst hEq; exact ⟨hw, Or.inl rfl⟩⟩
  | bvar _ | const _ _ | app _ _ | letE _ _ _ _ | proj _ _ _ =>
    exact hnonWhnf hw h

/-- Soundness of `oInferM`: preserves `CSOK`, produces a `WScoped d` inferred type, and
yields an `InferA` (`Rules.Annot` + `Rules.Infer .full`) derivation whenever it returns `some T`. -/
theorem oInferM_sound {env : Env .anon} (henv : EnvWF env) (fuel d : Nat)
    {e : KExpr} {st st' : CState .anon} {res : Option KExpr}
    (hs : CSOK .verified env st) (hw : Expr.WScoped d e)
    (h : (oInferM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) d e).run st = .ok (res, st')) :
    CSOK .verified env st' ∧
    (∀ T, res = some T → Expr.WScoped d T ∧ InferA env d e T) := by
  have hsim := ssimC (mode := .verified) rfl env henv fuel
  unfold oInferM at h
  obtain ⟨oa, st₁, ha, hrest⟩ := OracleM_bind_elim h
  rcases liftKernel_elim ha with ⟨e', rfl, haRun⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F₁, hF₁⟩ := hsim.annotate hs rfl hw e' st₁ haRun
    have hann : Annot d e e' := annotateCore_bridge hF₁
    rcases liftKernel_elim hrest with ⟨T, rfl, hiRun⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hs₂, w, ⟨rfl, hww⟩, F₂, hF₂⟩ := hsim.infer hs₁ rfl hwv T st' hiRun
      have hinf : Infer env .full d e' T := Ix.Kernel.Rules.inferTypeCore_bridge hF₂
      exact ⟨hs₂, fun T' hT' => by
        injection hT' with hEq; subst hEq; exact ⟨hww, ⟨e', hann, hinf⟩⟩⟩
    · exact ⟨hs₁, fun _ hT => by cases hT⟩
  · obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrest
    exact ⟨hs, fun _ hT => by cases hT⟩

theorem oWhnf_sound {env : Env .anon} (henv : EnvWF env) (lim : OracleLimits) {d : Nat}
    {e W : KExpr} (hw : Expr.WScoped d e) (h : oWhnf env lim d e = .ok (some W)) :
    Expr.WScoped d W ∧ RedA env d e W := by
  obtain ⟨st', hr⟩ := OracleM_run'_elim h
  exact (oWhnfM_sound henv lim.fuel d (CSOK.empty env) hw hr).2 W rfl

theorem oInfer_sound {env : Env .anon} (henv : EnvWF env) (lim : OracleLimits) {d : Nat}
    {e T : KExpr} (hw : Expr.WScoped d e) (h : oInfer env lim d e = .ok (some T)) :
    Expr.WScoped d T ∧ InferA env d e T := by
  obtain ⟨st', hr⟩ := OracleM_run'_elim h
  exact (oInferM_sound henv lim.fuel d (CSOK.empty env) hw hr).2 T rfl

/-! ## 2. `WScoped` Utilities & Unconditional Positive Soundness of `oracleClassifier` -/

theorem mkAppN_getAppFn_getAppArgs : ∀ e : KExpr,
    Expr.mkAppN e.getAppFn e.getAppArgs = e := by
  have hsnoc : ∀ (f : KExpr) (as : List KExpr) (a : KExpr),
      Expr.mkAppN f (as ++ [a]) = .app (Expr.mkAppN f as) a := by
    intro f as
    induction as generalizing f with
    | nil => intro a; rfl
    | cons x xs ih => intro a; simpa [Expr.mkAppN] using ih (.app f x) a
  intro e
  induction e with
  | app f a ihf _ =>
    simp only [Expr.getAppFn, Expr.getAppArgs, hsnoc, ihf]
  | _ => rfl

theorem WScoped_getAppArgs {d : Nat} : ∀ {e : KExpr},
    Expr.WScoped d e → ∀ a ∈ e.getAppArgs, Expr.WScoped d a := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hf | rfl
    · exact ihf hw.1 x hf
    · exact hw.2
  | _ => intro _ _ hx; simp [Expr.getAppArgs] at hx

theorem WScoped_instParams {d : Nat} : ∀ {t : KExpr} {args : List KExpr} {t' : KExpr},
    Expr.WScoped d t → (∀ a ∈ args, Expr.WScoped d a) →
    instParams t args = some t' → Expr.WScoped d t'
  | t, [], t', ht, _, h => by
    simp only [instParams, Option.some.injEq] at h; subst h; exact ht
  | .forallE _ b _, a :: as, t', ht, hargs, h => by
    simp only [Expr.WScoped] at ht
    simp only [instParams] at h
    have ha : Expr.WScoped d a := hargs a (List.mem_cons_self ..)
    have hinst : Expr.WScoped d (b.instantiate1 a) :=
      Expr.WScoped.instantiate1_gen ha 0 ht.2
    exact WScoped_instParams hinst (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
  | .bvar _, _ :: _, _, _, _, h | .fvar _ _, _ :: _, _, _, _, h | .sort _, _ :: _, _, _, _, h
  | .const _ _, _ :: _, _, _, _, h | .app _ _, _ :: _, _, _, _, h | .lam _ _ _, _ :: _, _, _, _, h
  | .letE _ _ _ _, _ :: _, _, _, _, h | .lit _, _ :: _, _, _, _, h | .proj _ _ _, _ :: _, _, _, _, h => by
    simp [instParams] at h

/-- Every constructor type returned by `sh` is closed w.r.t. free variables (`WScoped 0`). -/
def ShapesWScoped (sh : Key .anon → Option (List CtorShape)) : Prop :=
  ∀ I cs, sh I = some cs → ∀ c ∈ cs, Expr.WScoped 0 c.type

private theorem convExpr_hasFvar_false {e : Ix.Kernel.Reader.ECx .anon}
    {tbl : Array (Ix.Kernel.Reader.ReadM KExpr)}
    (htbl : ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
      tbl[i]? = some r → r = Except.ok k → k.hasFvar = false) :
    ∀ {ex : Ixon.Expr} {k : KExpr},
      Ix.Kernel.Reader.convExpr e tbl ex = Except.ok k → k.hasFvar = false := by
  intro ex
  induction ex with
  | var i =>
    intro k h; simp [Ix.Kernel.Reader.convExpr, pure, Except.pure] at h
    subst h; rfl
  | sort i =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hl : e.level i with
    | error _ => rw [hl] at h; cases h
    | ok u => rw [hl] at h; cases h; rfl
  | ref i us =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hk : e.keyAt i with
    | error _ => rw [hk] at h; cases h
    | ok c =>
      rw [hk] at h
      cases hus : e.levels us with
      | error _ => rw [hus] at h; cases h
      | ok ls => rw [hus] at h; cases h; rfl
  | recur i us =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hs : e.self i.toNat with
    | none => rw [hs] at h; simp [Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some rn =>
      rw [hs] at h
      cases hrn : rn with
      | error _ => rw [hrn] at h; cases h
      | ok c =>
        rw [hrn] at h
        cases hus : e.levels us with
        | error _ => rw [hus] at h; cases h
        | ok ls => rw [hus] at h; cases h; rfl
  | prj i field v ih =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hk : e.keyAt i with
    | error _ => rw [hk] at h; cases h
    | ok c =>
      rw [hk] at h; dsimp only at h
      cases hv : Ix.Kernel.Reader.convExpr e tbl v with
      | error _ => rw [hv] at h; cases h
      | ok kv =>
        rw [hv] at h; dsimp only at h
        have hkv := ih hv
        cases h; exact hkv
  | str i =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hb : e.blobAt i with
    | error _ => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h; dsimp only at h
      cases hu : String.fromUTF8? bs with
      | none => rw [hu] at h; simp [Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
      | some s => rw [hu] at h; cases h; rfl
  | nat i =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hn : e.natAt i with
    | error _ => rw [hn] at h; cases h
    | ok n => rw [hn] at h; cases h; rfl
  | app f a ihf iha =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hf : Ix.Kernel.Reader.convExpr e tbl f with
    | error _ => rw [hf] at h; cases h
    | ok kf =>
      rw [hf] at h
      cases ha : Ix.Kernel.Reader.convExpr e tbl a with
      | error _ => rw [ha] at h; cases h
      | ok ka =>
        rw [ha] at h; cases h
        simp [Expr.hasFvar, ihf hf, iha ha]
  | lam t b iht ihb =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases ht : Ix.Kernel.Reader.convExpr e tbl t with
    | error _ => rw [ht] at h; cases h
    | ok kt =>
      rw [ht] at h
      cases hb : Ix.Kernel.Reader.convExpr e tbl b with
      | error _ => rw [hb] at h; cases h
      | ok kb =>
        rw [hb] at h; cases h
        simp [Expr.hasFvar, iht ht, ihb hb]
  | all t b iht ihb =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases ht : Ix.Kernel.Reader.convExpr e tbl t with
    | error _ => rw [ht] at h; cases h
    | ok kt =>
      rw [ht] at h
      cases hb : Ix.Kernel.Reader.convExpr e tbl b with
      | error _ => rw [hb] at h; cases h
      | ok kb =>
        rw [hb] at h; cases h
        simp [Expr.hasFvar, iht ht, ihb hb]
  | letE nonDep _ t v b iht ihv ihb =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr, Bind.bind, Except.bind, pure, Except.pure] at h
    cases ht : Ix.Kernel.Reader.convExpr e tbl t with
    | error _ => rw [ht] at h; cases h
    | ok kt =>
      rw [ht] at h
      cases hv : Ix.Kernel.Reader.convExpr e tbl v with
      | error _ => rw [hv] at h; cases h
      | ok kv =>
        rw [hv] at h
        cases hb : Ix.Kernel.Reader.convExpr e tbl b with
        | error _ => rw [hb] at h; cases h
        | ok kb =>
          rw [hb] at h; cases h
          simp [Expr.hasFvar, iht ht, ihv hv, ihb hb]
  | share i =>
    intro k h
    simp only [Ix.Kernel.Reader.convExpr] at h
    cases hs : tbl[i.toNat]? with
    | none => rw [hs] at h; simp [Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some r => rw [hs] at h; exact htbl i.toNat r k hs h

private theorem memberReader_mk'_tbl_hasFvar_false
    (cx : Ix.Kernel.Reader.Ctx .anon) (src : Ixon.Constant)
    (param : Nat → Ix.Kernel.LevelParam)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM (Key .anon))) :
    ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
      (Ix.Kernel.Reader.MemberReader.mk' cx src param self).tbl[i]? = some r →
      r = Except.ok k → k.hasFvar = false := by
  let ecx : Ix.Kernel.Reader.ECx .anon :=
    ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv param), self⟩
  have hloop : ∀ (es : List Ixon.Expr) (tbl : Array (Ix.Kernel.Reader.ReadM KExpr)),
      (∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
        tbl[i]? = some r → r = Except.ok k → k.hasFvar = false) →
      ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
        (es.foldl (fun acc entry => acc.push (Ix.Kernel.Reader.convExpr ecx acc entry)) tbl)[i]? = some r →
        r = Except.ok k → k.hasFvar = false := by
    intro es
    induction es with
    | nil => intro tbl h; exact h
    | cons entry rest ih =>
      intro tbl h
      simp only [List.foldl_cons]
      apply ih
      intro i r k hget hok
      by_cases hlt : i < tbl.size
      · rw [Array.getElem?_push_lt hlt] at hget
        rw [← Array.getElem?_eq_getElem hlt] at hget
        exact h i r k hget hok
      · rw [Array.getElem?_push] at hget
        by_cases heq : i = tbl.size
        · simp only [heq, ↓reduceIte] at hget
          injection hget with hEq; subst hEq
          exact convExpr_hasFvar_false h hok
        · simp only [heq, ↓reduceIte] at hget
          exact h i r k hget hok
  have hinit : ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
      (Array.mkEmpty (α := Ix.Kernel.Reader.ReadM KExpr) src.sharing.size)[i]? = some r →
      r = Except.ok k → k.hasFvar = false := by
    intro i r k hget
    have : i < (Array.mkEmpty (α := Ix.Kernel.Reader.ReadM KExpr) src.sharing.size).size :=
      (Array.getElem?_eq_some_iff.mp hget).1
    simp at this
  have hforInFold : ∀ (l : List Ixon.Expr) (init : Array (Ix.Kernel.Reader.ReadM KExpr)),
      (forIn (m := Id) l init fun entry s =>
        ForInStep.yield (s.push (Ix.Kernel.Reader.convExpr ecx s entry))) =
      l.foldl (fun acc entry => acc.push (Ix.Kernel.Reader.convExpr ecx acc entry)) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init
      rw [List.forIn_cons]
      exact ih _
  have htblEq : (Ix.Kernel.Reader.MemberReader.mk' cx src param self).tbl =
      src.sharing.toList.foldl (fun acc entry => acc.push (Ix.Kernel.Reader.convExpr ecx acc entry))
        (Array.mkEmpty src.sharing.size) := by
    unfold Ix.Kernel.Reader.MemberReader.mk'
    simp only [Id.run, pure, Bind.bind, ← Array.forIn_toList]
    exact hforInFold src.sharing.toList (Array.mkEmpty src.sharing.size)
  rw [htblEq]
  exact hloop src.sharing.toList (Array.mkEmpty src.sharing.size) hinit

theorem memberReader_mk'_read_hasFvar_false
    {cx : Ix.Kernel.Reader.Ctx .anon} {src : Ixon.Constant}
    {param : Nat → Ix.Kernel.LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Key .anon))}
    {ex : Ixon.Expr} {k : KExpr}
    (h : (Ix.Kernel.Reader.MemberReader.mk' cx src param self).read ex = Except.ok k) :
    k.hasFvar = false :=
  convExpr_hasFvar_false (memberReader_mk'_tbl_hasFvar_false cx src param self) h

private theorem hasFvar_liftLooseBVars (amount : Nat) :
    ∀ (e : KExpr) (cutoff : Nat),
      e.hasFvar = false → (Ix.Kernel.Expr.liftLooseBVars amount cutoff e).hasFvar = false
  | .bvar i, cutoff, _ => by
    simp only [Ix.Kernel.Expr.liftLooseBVars]
    split <;> rfl
  | .fvar _ _, _, h => by simp [Expr.hasFvar] at h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, cutoff, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Expr.hasFvar,
      hasFvar_liftLooseBVars amount f cutoff h.1, hasFvar_liftLooseBVars amount a cutoff h.2]
  | .lam t b _, cutoff, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Expr.hasFvar,
      hasFvar_liftLooseBVars amount t cutoff h.1, hasFvar_liftLooseBVars amount b (cutoff + 1) h.2]
  | .forallE t b _, cutoff, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Expr.hasFvar,
      hasFvar_liftLooseBVars amount t cutoff h.1, hasFvar_liftLooseBVars amount b (cutoff + 1) h.2]
  | .letE t v b _, cutoff, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Expr.hasFvar,
      hasFvar_liftLooseBVars amount t cutoff h.1.1,
      hasFvar_liftLooseBVars amount v cutoff h.1.2,
      hasFvar_liftLooseBVars amount b (cutoff + 1) h.2]
  | .proj _ _ e, cutoff, h => by
    simp only [Expr.hasFvar] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Expr.hasFvar,
      hasFvar_liftLooseBVars amount e cutoff h]

private theorem hasFvar_instantiate1Lift :
    ∀ (e : KExpr) {v : KExpr} {d : Nat},
      e.hasFvar = false → v.hasFvar = false → (Ix.Kernel.Expr.instantiate1Lift e v d).hasFvar = false
  | .bvar i, v, d, _, hv => by
    simp only [Ix.Kernel.Expr.instantiate1Lift]
    split
    · exact hasFvar_liftLooseBVars d v 0 hv
    · split <;> rfl
  | .fvar _ _, _, _, h, _ => by simp [Expr.hasFvar] at h
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, v, d, h, hv => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift f h.1 hv, hasFvar_instantiate1Lift a h.2 hv]
  | .lam t b _, v, d, h, hv => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift t h.1 hv, hasFvar_instantiate1Lift b h.2 hv]
  | .forallE t b _, v, d, h, hv => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift t h.1 hv, hasFvar_instantiate1Lift b h.2 hv]
  | .letE t val b _, v, d, h, hv => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift t h.1.1 hv,
      hasFvar_instantiate1Lift val h.1.2 hv,
      hasFvar_instantiate1Lift b h.2 hv]
  | .proj _ _ e, v, d, h, hv => by
    simp only [Expr.hasFvar] at h
    simp [Ix.Kernel.Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift e h hv]

private theorem convExprZeta_hasFvar_false {e : Ix.Kernel.Reader.ECx .anon}
    {tbl : Array (Ix.Kernel.Reader.ReadM KExpr)}
    (htbl : ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
      tbl[i]? = some r → r = Except.ok k → k.hasFvar = false) :
    ∀ {ex : Ixon.Expr} {k : KExpr},
      convExprZeta e tbl ex = Except.ok k → k.hasFvar = false := by
  intro ex
  induction ex with
  | var i =>
    intro k h; simp [convExprZeta, pure, Except.pure] at h
    subst h; simp [Expr.hasFvar]
  | sort i =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hl : e.level i with
    | error _ => rw [hl] at h; cases h
    | ok u => rw [hl] at h; cases h; rfl
  | ref i us =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hk : e.keyAt i with
    | error _ => rw [hk] at h; cases h
    | ok key =>
      rw [hk] at h
      cases hus : e.levels us with
      | error _ => rw [hus] at h; cases h
      | ok ls => rw [hus] at h; cases h; rfl
  | recur i us =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hs : e.self i.toNat with
    | none => rw [hs] at h; simp [Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some n =>
      rw [hs] at h
      cases hn : n with
      | error _ => rw [hn] at h; cases h
      | ok key =>
        rw [hn] at h
        cases hus : e.levels us with
        | error _ => rw [hus] at h; cases h
        | ok ls => rw [hus] at h; cases h; rfl
  | prj i field v ih =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hk : e.keyAt i with
    | error _ => rw [hk] at h; cases h
    | ok key =>
      rw [hk] at h; dsimp only at h
      cases hv : convExprZeta e tbl v with
      | error _ => rw [hv] at h; cases h
      | ok kv =>
        rw [hv] at h; dsimp only at h; cases h
        simp [Expr.hasFvar, ih hv]
  | str i =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hb : e.blobAt i with
    | error _ => rw [hb] at h; cases h
    | ok bytes =>
      rw [hb] at h; dsimp only at h
      cases hs : String.fromUTF8? bytes with
      | none => rw [hs] at h; simp [Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
      | some s => rw [hs] at h; dsimp only at h; cases h; rfl
  | nat i =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hn : e.natAt i with
    | error _ => rw [hn] at h; cases h
    | ok n => rw [hn] at h; dsimp only at h; cases h; rfl
  | app f a ihf iha =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hf : convExprZeta e tbl f with
    | error _ => rw [hf] at h; cases h
    | ok kf =>
      rw [hf] at h; dsimp only at h
      cases ha : convExprZeta e tbl a with
      | error _ => rw [ha] at h; cases h
      | ok ka =>
        rw [ha] at h; dsimp only at h; cases h
        simp [Expr.hasFvar, ihf hf, iha ha]
  | lam t b iht ihb =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases ht : convExprZeta e tbl t with
    | error _ => rw [ht] at h; cases h
    | ok kt =>
      rw [ht] at h; dsimp only at h
      cases hb : convExprZeta e tbl b with
      | error _ => rw [hb] at h; cases h
      | ok kb =>
        rw [hb] at h; dsimp only at h; cases h
        simp [Expr.hasFvar, iht ht, ihb hb]
  | all t b iht ihb =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases ht : convExprZeta e tbl t with
    | error _ => rw [ht] at h; cases h
    | ok kt =>
      rw [ht] at h; dsimp only at h
      cases hb : convExprZeta e tbl b with
      | error _ => rw [hb] at h; cases h
      | ok kb =>
        rw [hb] at h; dsimp only at h; cases h
        simp [Expr.hasFvar, iht ht, ihb hb]
  | letE _ _ t v b _ ihv ihb =>
    intro k h
    simp only [convExprZeta, Bind.bind, Except.bind, pure, Except.pure] at h
    cases ht : convExprZeta e tbl t with
    | error _ => rw [ht] at h; cases h
    | ok kt =>
      rw [ht] at h; dsimp only at h
      cases hv : convExprZeta e tbl v with
      | error _ => rw [hv] at h; cases h
      | ok kv =>
        rw [hv] at h; dsimp only at h
        cases hb : convExprZeta e tbl b with
        | error _ => rw [hb] at h; cases h
        | ok kb =>
          rw [hb] at h; dsimp only at h; cases h
          exact hasFvar_instantiate1Lift kb (ihb hb) (ihv hv)
  | share i =>
    intro k h
    simp only [convExprZeta] at h
    cases hs : tbl[i.toNat]? with
    | none => rw [hs] at h; simp [Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some r => rw [hs] at h; exact htbl i.toNat r k hs h

private theorem mkMemberReaderZeta_tbl_hasFvar_false
    (cx : Ix.Kernel.Reader.Ctx .anon) (src : Ixon.Constant)
    (param : Nat → Ix.Kernel.LevelParam)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM (Key .anon))) :
    ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
      (mkMemberReaderZeta cx src param self).tbl[i]? = some r →
      r = Except.ok k → k.hasFvar = false := by
  let ecx : Ix.Kernel.Reader.ECx .anon :=
    ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv param), self⟩
  have hloop : ∀ (es : List Ixon.Expr) (tbl : Array (Ix.Kernel.Reader.ReadM KExpr)),
      (∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
        tbl[i]? = some r → r = Except.ok k → k.hasFvar = false) →
      ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
        (es.foldl (fun acc entry => acc.push (convExprZeta ecx acc entry)) tbl)[i]? = some r →
        r = Except.ok k → k.hasFvar = false := by
    intro es
    induction es with
    | nil => intro tbl h; exact h
    | cons entry rest ih =>
      intro tbl h
      simp only [List.foldl_cons]
      apply ih
      intro i r k hget hok
      by_cases hlt : i < tbl.size
      · rw [Array.getElem?_push_lt hlt] at hget
        rw [← Array.getElem?_eq_getElem hlt] at hget
        exact h i r k hget hok
      · rw [Array.getElem?_push] at hget
        by_cases heq : i = tbl.size
        · simp only [heq, ↓reduceIte] at hget
          injection hget with hEq; subst hEq
          exact convExprZeta_hasFvar_false h hok
        · simp only [heq, ↓reduceIte] at hget
          exact h i r k hget hok
  have hinit : ∀ (i : Nat) (r : Ix.Kernel.Reader.ReadM KExpr) (k : KExpr),
      (Array.mkEmpty (α := Ix.Kernel.Reader.ReadM KExpr) src.sharing.size)[i]? = some r →
      r = Except.ok k → k.hasFvar = false := by
    intro i r k hget
    have : i < (Array.mkEmpty (α := Ix.Kernel.Reader.ReadM KExpr) src.sharing.size).size :=
      (Array.getElem?_eq_some_iff.mp hget).1
    simp at this
  have hforInFold : ∀ (l : List Ixon.Expr) (init : Array (Ix.Kernel.Reader.ReadM KExpr)),
      (forIn (m := Id) l init fun entry s =>
        ForInStep.yield (s.push (convExprZeta ecx s entry))) =
      l.foldl (fun acc entry => acc.push (convExprZeta ecx acc entry)) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init
      rw [List.forIn_cons]
      exact ih _
  have htblEq : (mkMemberReaderZeta cx src param self).tbl =
      src.sharing.toList.foldl (fun acc entry => acc.push (convExprZeta ecx acc entry))
        (Array.mkEmpty src.sharing.size) := by
    unfold mkMemberReaderZeta
    simp only [Id.run, pure, Bind.bind, ← Array.forIn_toList]
    exact hforInFold src.sharing.toList (Array.mkEmpty src.sharing.size)
  rw [htblEq]
  exact hloop src.sharing.toList (Array.mkEmpty src.sharing.size) hinit

theorem mkMemberReaderZeta_read_hasFvar_false
    {cx : Ix.Kernel.Reader.Ctx .anon} {src : Ixon.Constant}
    {param : Nat → Ix.Kernel.LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Key .anon))}
    {ex : Ixon.Expr} {k : KExpr}
    (h : convExprZeta (mkMemberReaderZeta cx src param self).ecx
      (mkMemberReaderZeta cx src param self).tbl ex = Except.ok k) :
    k.hasFvar = false :=
  convExprZeta_hasFvar_false (mkMemberReaderZeta_tbl_hasFvar_false cx src param self) h

private theorem instantiateList_nil_eq (e : KExpr) : ∀ (n : Nat),
    Expr.instantiateList e [] n = e := by
  induction e <;> intro n <;> simp [Expr.instantiateList, *]

/-- Every constructor shape returned by `ctorShapes rd` has a `WScoped 0` type. -/
theorem ctorShapes_WScoped (rd : Reading) : ShapesWScoped (ctorShapes rd) := by
  intro I cs hcs c hc
  unfold ctorShapes at hcs
  simp only [Bind.bind, Option.bind] at hcs
  cases h1 : keyAddress rd.s I with
  | none => rw [h1] at hcs; cases hcs
  | some a =>
    rw [h1] at hcs; dsimp only at hcs
    cases h2 : Ix.Kernel.Reader.resolve rd.s.store a with
    | none => rw [h2] at hcs; cases hcs
    | some r =>
      rw [h2] at hcs; dsimp only at hcs
      cases h3 : inductiveAt? rd.s r with
      | none => rw [h3] at hcs; cases hcs
      | some ind =>
        rw [h3] at hcs; dsimp only at hcs
        cases h4 : (rd.rcx noClasses r).toOption with
        | none => rw [h4] at hcs; cases hcs
        | some x =>
          rw [h4] at hcs; dsimp only at hcs
          cases r with
          | ctor _ _ _ => cases hcs
          | member blk i =>
            dsimp only at hcs
            have hmem : ∀ (l : List Nat) (out : List CtorShape),
                l.mapM (m := Option) (fun ci => do
                  let ctor ← ind.ctors[ci]?
                  let type ← (x.toK [] ctor.typ).toOption
                  let ((alls, _, _), _) ← ((inBlock x.rm (rootKey (rootBase x.c i + 1 + ci))
                    (readForalls x readFuel ctor.typ (readSkel x readFuel))).run {}).toOption
                  pure { type, nParams := ind.params.toNat,
                         erased := (alls.drop ind.params.toNat).map fun (m, _, _) => m.input == .erased })
                  = some out →
                ∀ (c' : CtorShape), c' ∈ out → ∃ (ctor : Ixon.Constructor), (x.toK [] ctor.typ).toOption = some c'.type := by
              intro l
              induction l with
              | nil =>
                intro out ho c' hc'
                simp only [List.mapM_nil, pure, Option.some.injEq] at ho
                subst ho; cases hc'
              | cons ci rest ih =>
                intro out ho c' hc'
                simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at ho
                cases hct : ind.ctors[ci]? with
                | none => rw [hct] at ho; cases ho
                | some ctor =>
                  rw [hct] at ho; dsimp only at ho
                  cases hty : (x.toK [] ctor.typ).toOption with
                  | none => rw [hty] at ho; cases ho
                  | some ty =>
                    rw [hty] at ho; dsimp only at ho
                    cases ha : ((inBlock x.rm (rootKey (rootBase x.c i + 1 + ci))
                        (readForalls x readFuel ctor.typ (readSkel x readFuel))).run {}).toOption with
                    | none => rw [ha] at ho; cases ho
                    | some p =>
                      rw [ha] at ho; dsimp only at ho
                      cases hrest : rest.mapM (m := Option) _ with
                      | none => rw [hrest] at ho; cases ho
                      | some rs =>
                        rw [hrest] at ho; dsimp only at ho
                        injection ho with hEq; subst hEq
                        rcases List.mem_cons.mp hc' with rfl | hcr
                        · exact ⟨ctor, hty⟩
                        · exact ih rs hrest c' hcr
            obtain ⟨ctor, hty⟩ := hmem _ cs hcs c hc
            have hrcx : rd.rcx noClasses (.member blk i) = .ok x := by
              cases hr : rd.rcx noClasses (.member blk i) with
              | error _ => rw [hr] at h4; cases h4
              | ok x' => rw [hr] at h4; injection h4 with hEq; subst hEq; rfl
            unfold Reading.rcx at hrcx
            simp only [Bind.bind, Except.bind, pure, Except.pure, Ix.Kernel.ConstRef.block] at hrcx
            cases hst : rd.s.store blk with
            | none => rw [hst] at hrcx; simp [throw, throwThe, MonadExceptOf.throw] at hrcx
            | some c0 =>
              rw [hst] at hrcx; dsimp only at hrcx
              cases hrm : recordModes c0 with
              | error _ => rw [hrm] at hrcx; cases hrcx
              | ok rm =>
                rw [hrm] at hrcx; dsimp only at hrcx
                injection hrcx with hxEq; subst hxEq
                unfold RCx.toK at hty
                simp only [List.map_nil] at hty
                cases hread : convExprZeta
                    (mkMemberReaderZeta rd.cx c0 id
                      (fun j => (recurOf blk c0 j).map fun ref => rd.cx.memberKey ref)).ecx
                    (mkMemberReaderZeta rd.cx c0 id
                      (fun j => (recurOf blk c0 j).map fun ref => rd.cx.memberKey ref)).tbl
                    ctor.typ with
                | error _ => rw [hread] at hty; cases hty
                | ok k =>
                  rw [hread] at hty
                  simp only [Except.toOption, Option.some.injEq] at hty
                  rw [instantiateList_nil_eq] at hty
                  subst hty
                  exact Expr.WScoped.of_not_hasFvar (mkMemberReaderZeta_read_hasFvar_false hread)

/-- Annotated counterpart of `IrrType`: uses `RedA` and `InferA` (`Rules.Annot` +
`Rules.Red` / `Rules.Infer`) matching `oTypeClassM`'s annotation pass. -/
inductive IrrTypeA (env : Env .anon) : Nat → KExpr → Prop
  | sort {d : Nat} {T : KExpr} {u : Level} :
      RedA env d T (.sort u) → IrrTypeA env d T
  | former {d : Nat} {T A B : KExpr} {m : Ix.Kernel.BinderMeta} :
      RedA env d T (.forallE A B m) →
      IrrTypeA env (d + 1) (B.instantiate1 (.fvar d A)) → IrrTypeA env d T
  | prop {d : Nat} {T W S : KExpr} {u : Level} :
      RedA env d T W → InferA env d W S → RedA env d S (.sort u) →
      (∀ φ, Level.eval φ u = 0) → IrrTypeA env d T

/-- Annotated counterpart of `KeptFields`, parameterized by a keep-predicate `K` on kept
fields (`K := fun _ _ => True` for unconditional oracle soundness; `K := fun d A => ¬ IrrType env d A`
for lifting to `Statement.lean`'s `KeptFields`). -/
inductive KeptFieldsK (env : Env .anon) (K : Nat → KExpr → Prop) :
    Nat → KExpr → List Bool → List (Nat × KExpr) → Prop
  | nil {d : Nat} {T : KExpr} : KeptFieldsK env K d T [] []
  | keep {d : Nat} {A B : KExpr} {m : Ix.Kernel.BinderMeta} {er : List Bool}
      {out : List (Nat × KExpr)} :
      K d A → KeptFieldsK env K (d + 1) (B.instantiate1 (.fvar d A)) er out →
      KeptFieldsK env K d (.forallE A B m) (false :: er) ((d, A) :: out)
  | drop {d : Nat} {A B : KExpr} {m : Ix.Kernel.BinderMeta} {e : Bool} {er : List Bool}
      {out : List (Nat × KExpr)} :
      (e = true ∨ IrrTypeA env d A) → KeptFieldsK env K (d + 1) (B.instantiate1 (.fvar d A)) er out →
      KeptFieldsK env K d (.forallE A B m) (e :: er) out

/-- Unconditional annotated kept-fields predicate (`K := True`). -/
abbrev KeptFieldsA (env : Env .anon) := KeptFieldsK env (fun _ _ => True)

mutual

/-- Annotated counterpart of `ImmT` parameterized by kept-field predicate `K`. -/
inductive ImmTK (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (K : Nat → KExpr → Prop) : Nat → KExpr → Prop
  | nat {d : Nat} {T W : KExpr} {us : List Level} :
      natClass = .imm → RedA env d T W → W.getAppFn = .const (.role .nat) us → ImmTK env sh K d T
  | enum {d : Nat} {T : KExpr} {I : Key .anon} {us : List Level} {args : List KExpr}
      {cs : List CtorShape} :
      RedA env d T (Expr.mkAppN (.const I us) args) → sh I = some cs →
      (∀ c ∈ cs, ∃ T', instParams c.type (args.take c.nParams) = some T' ∧
        KeptFieldsK env K d T' c.erased []) →
      ImmTK env sh K d T
  | bitVec {d k : Nat} {T w : KExpr} {us : List Level} :
      RedA env d T (.app (.const (.role .bitVec) us) w) →
      RedA env d w (.lit (.natVal k)) → k ≤ 64 → LeafTK env sh K d T → ImmTK env sh K d T
  | wrap {d d' : Nat} {T T' F : KExpr} {I : Key .anon} {us : List Level}
      {args : List KExpr} {c : CtorShape} :
      RedA env d T (Expr.mkAppN (.const I us) args) → sh I = some [c] →
      instParams c.type (args.take c.nParams) = some T' → KeptFieldsK env K d T' c.erased [(d', F)] →
      ImmTK env sh K d' F → ImmTK env sh K d T

/-- Annotated counterpart of `LeafT` parameterized by kept-field predicate `K`. -/
inductive LeafTK (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (K : Nat → KExpr → Prop) : Nat → KExpr → Prop
  | nat {d : Nat} {T W : KExpr} {us : List Level} :
      natClass = .leaf → RedA env d T W → W.getAppFn = .const (.role .nat) us → LeafTK env sh K d T
  | wrap {d d' : Nat} {T T' F : KExpr} {I : Key .anon} {us : List Level}
      {args : List KExpr} {c : CtorShape} :
      RedA env d T (Expr.mkAppN (.const I us) args) → sh I = some [c] →
      instParams c.type (args.take c.nParams) = some T' → KeptFieldsK env K d T' c.erased [(d', F)] →
      LeafTK env sh K d' F → LeafTK env sh K d T

end

/-- Unconditional annotated immediate-type predicate (`K := True`). -/
abbrev ImmTA (env : Env .anon) (sh : Key .anon → Option (List CtorShape)) :=
  ImmTK env sh (fun _ _ => True)

/-- Unconditional annotated leaf-type predicate (`K := True`). -/
abbrev LeafTA (env : Env .anon) (sh : Key .anon → Option (List CtorShape)) :=
  LeafTK env sh (fun _ _ => True)

/-! ## The one-pass telescope walks equal their sequential specs -/

/-- Instantiating with free variables never makes a `∀` head. -/
private theorem instantiateList_fvars_ne_forallE {acc : List KExpr}
    (hacc : ∀ v ∈ acc, ∃ i A, v = .fvar i A) :
    ∀ (t : KExpr), (∀ A B bm, t ≠ .forallE A B bm) →
      ∀ A B bm, t.instantiateList acc ≠ .forallE A B bm := by
  intro t ht A B bm h
  cases t with
  | forallE A' B' bm' => exact ht A' B' bm' rfl
  | bvar j =>
    simp only [Ix.Kernel.Expr.instantiateList] at h
    split at h
    · cases h
    · split at h
      · rename_i hj
        obtain ⟨i, A'', hv⟩ := hacc _ (List.getElem_mem hj)
        rw [hv] at h
        simp [Ix.Kernel.Expr.instantiateList] at h
      · cases h
  | _ => simp [Ix.Kernel.Expr.instantiateList] at h

theorem keptFieldsGo_eq_seq (irr : Nat → KExpr → OracleM Bool) :
    ∀ (n d : Nat) (t : KExpr) (er : List Bool) (acc : List KExpr),
      (∀ v ∈ acc, ∃ i A, v = .fvar i A) →
      keptFieldsGo irr acc n d t er = keptFieldsSeqM irr n d (t.instantiateList acc) er
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, [], _, _ => rfl
  | n + 1, d, t, e :: er, acc, hacc => by
    cases t with
    | forallE A B bm =>
      have ih := keptFieldsGo_eq_seq irr n (d + 1) B er (.fvar d (A.instantiateList acc) :: acc)
        (by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨_, _, rfl⟩
          · exact hacc v hv)
      rw [Ix.Kernel.Expr.instantiateList_cons] at ih
      simp only [keptFieldsGo, keptFieldsSeqM, Ix.Kernel.Expr.instantiateList, ih] <;> rfl
    | _ =>
      simp only [keptFieldsGo]
      simp only [keptFieldsSeqM]
      split
      · rename_i A B bm h
        exact absurd h (instantiateList_fvars_ne_forallE hacc _ (fun _ _ _ h' => by cases h') A B bm)
      · rfl

theorem keptFieldsM_eq_seq (irr : Nat → KExpr → OracleM Bool) (n d : Nat) (t : KExpr)
    (er : List Bool) : keptFieldsM irr n d t er = keptFieldsSeqM irr n d t er := by
  unfold keptFieldsM
  rw [keptFieldsGo_eq_seq irr n d t er [] (fun _ h => by cases h), Ix.Kernel.Expr.instantiateList_nil]

theorem oIsIrrGo_eq_seq (k : Ix.Kernel.Cached.CoreFnsI .anon) :
    ∀ (n d : Nat) (T : KExpr) (acc : List KExpr),
      oIsIrrGo k acc n d T = oIsIrrSeqM k n d (T.instantiateList acc)
  | 0, _, _, _ => rfl
  | n + 1, d, T, acc => by
    have hstep : ∀ (A B : KExpr), oIsIrrGo k [.fvar d A] n (d + 1) B
        = oIsIrrSeqM k n (d + 1) (B.instantiate1 (.fvar d A)) := by
      intro A B
      rw [oIsIrrGo_eq_seq k n (d + 1) B, Ix.Kernel.Expr.instantiateList_cons, Ix.Kernel.Expr.instantiateList_nil]
    cases T with
    | forallE A B bm =>
      rw [oIsIrrGo, oIsIrrGo_eq_seq k n (d + 1) B, Ix.Kernel.Expr.instantiateList_cons]
      simp only [oIsIrrSeqM, Ix.Kernel.Expr.instantiateList, oWhnfM, pure_bind]
    | _ => simp only [oIsIrrGo, oIsIrrSeqM, hstep] <;> rfl

theorem oIsIrrM_eq_seq (k : Ix.Kernel.Cached.CoreFnsI .anon) (n d : Nat) (T : KExpr) :
    oIsIrrM k n d T = oIsIrrSeqM k n d T := by
  unfold oIsIrrM
  rw [oIsIrrGo_eq_seq, Ix.Kernel.Expr.instantiateList_nil]

private theorem keptFieldsM_sound {env : Env .anon} {K : Nat → KExpr → Prop}
    {irr : Nat → KExpr → OracleM Bool}
    (hirr : ∀ d A st st' b, CSOK .verified env st → Expr.WScoped d A →
      (irr d A).run st = .ok (b, st') →
      CSOK .verified env st' ∧ (b = true → IrrTypeA env d A) ∧ (b = false → K d A)) :
    ∀ (m d : Nat) (t : KExpr) (er : List Bool) (st st' : CState .anon)
      (res : Option (List (Nat × KExpr))),
      CSOK .verified env st → Expr.WScoped d t →
      (keptFieldsM irr m d t er).run st = .ok (res, st') →
      CSOK .verified env st' ∧
      (∀ out, res = some out →
        KeptFieldsK env K d t er out ∧
        ∀ p ∈ out, Expr.WScoped p.1 p.2)
  | 0, _, _, _, st, st', res, hs, _, h => by
    rw [keptFieldsM_eq_seq] at h
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h
    exact ⟨hs, fun _ ho => by cases ho⟩
  | _ + 1, d, t, [], st, st', res, hs, _, h => by
    rw [keptFieldsM_eq_seq] at h
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h
    exact ⟨hs, fun out ho => by
      injection ho with hEq; subst hEq
      exact ⟨.nil, fun _ hm => by cases hm⟩⟩
  | m + 1, d, t, e :: er, st, st', res, hs, hw, h => by
    rw [keptFieldsM_eq_seq] at h
    unfold keptFieldsSeqM at h
    cases t with
    | forallE A B bm =>
      dsimp only at h
      simp only [Expr.WScoped] at hw
      have hwA : Expr.WScoped d A := hw.1
      have hwB : Expr.WScoped (d + 1) (B.instantiate1 (.fvar d A)) :=
        Expr.WScoped.instantiate1 hwA 0 hw.2
      obtain ⟨orest, st₁, hr, hrest⟩ := OracleM_bind_elim h
      obtain ⟨hs₁, hrestSpec⟩ := keptFieldsM_sound hirr m (d + 1) (B.instantiate1 (.fvar d A)) er st st₁
        orest hs hwB (by rw [keptFieldsM_eq_seq]; exact hr)
      cases orest with
      | none =>
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrest
        exact ⟨hs₁, fun _ ho => by cases ho⟩
      | some out =>
        obtain ⟨hkf, hwout⟩ := hrestSpec out rfl
        obtain ⟨b, st₂, hi, hfin⟩ := OracleM_bind_elim hrest
        obtain ⟨hs₂, hbT, hbF⟩ := hirr d A st₁ st₂ b hs₁ hwA hi
        cases e with
        | true =>
          simp only [Bool.true_or, ↓reduceIte] at hfin
          obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hfin
          exact ⟨hs₂, fun out' ho => by
            injection ho with hEq; subst hEq
            exact ⟨.drop (Or.inl rfl) hkf, hwout⟩⟩
        | false =>
          simp only [Bool.false_or] at hfin
          cases b with
          | true =>
            simp only [↓reduceIte] at hfin
            obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hfin
            exact ⟨hs₂, fun out' ho => by
              injection ho with hEq; subst hEq
              exact ⟨.drop (Or.inr (hbT rfl)) hkf, hwout⟩⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hfin
            obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hfin
            exact ⟨hs₂, fun out' ho => by
              injection ho with hEq; subst hEq
              refine ⟨.keep (hbF rfl) hkf, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hpm
              · exact hwA
              · exact hwout p hpm⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h
      exact ⟨hs, fun _ ho => by cases ho⟩

private theorem forIn_ctorShapes_sound {env : Env .anon} {K : Nat → KExpr → Prop} {d : Nat}
    {args : List KExpr} (hargs : ∀ a ∈ args, Expr.WScoped d a)
    {irrAt : Nat → KExpr → OracleM Bool}
    (hirr : ∀ d' A st st' b, CSOK .verified env st → Expr.WScoped d' A →
      (irrAt d' A).run st = .ok (b, st') →
      CSOK .verified env st' ∧ (b = true → IrrTypeA env d' A) ∧ (b = false → K d' A)) :
    ∀ (cs : List CtorShape) (acc : List (List (Nat × KExpr)))
      (st st' : CState .anon) (res : Option Cls × List (List (Nat × KExpr))),
      CSOK .verified env st →
      (∀ c ∈ cs, Expr.WScoped 0 c.type) →
      (forIn (m := OracleM) cs ((none : Option Cls), acc) (fun c r => do
        match instParams c.type (args.take c.nParams) with
        | some T' =>
          match ← keptFieldsM irrAt (c.erased.length + 1) d T' c.erased with
          | some ks => pure (ForInStep.yield (none, r.2 ++ [ks]))
          | _ => pure (ForInStep.done (some Cls.val, r.2))
        | _ => pure (ForInStep.done (some Cls.val, r.2)))).run st = .ok (res, st') →
      CSOK .verified env st' ∧
      (∀ v, res.1 = some v → v = .val) ∧
      (res.1 = none →
        ∃ suffix, res.2 = acc ++ suffix ∧
          suffix.length = cs.length ∧
          (∀ i, (hi : i < cs.length) →
            ∃ ks T', suffix[i]? = some ks ∧
              instParams cs[i].type (args.take cs[i].nParams) = some T' ∧
              KeptFieldsK env K d T' cs[i].erased ks ∧
              ∀ p ∈ ks, Expr.WScoped p.1 p.2))
  | [], acc, st, st', res, hs, _, h => by
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h
    refine ⟨hs, (fun _ h1 => by cases h1), fun _ => ⟨[], by simp, rfl, fun i hi => by simp at hi⟩⟩
  | c :: cs, acc, st, st', res, hs, hcsW, h => by
    have hcW : Expr.WScoped d c.type :=
      Expr.WScoped.mono (Nat.zero_le d) (hcsW c (List.mem_cons_self ..))
    have hcsW' : ∀ c' ∈ cs, Expr.WScoped 0 c'.type :=
      fun c' hc' => hcsW c' (List.mem_cons_of_mem _ hc')
    rw [List.forIn_cons] at h
    obtain ⟨step, st₁, hstep, hcont⟩ := OracleM_bind_elim h
    cases hinst : instParams c.type (args.take c.nParams) with
    | none =>
      rw [hinst] at hstep
      obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hstep
      obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hcont
      exact ⟨hs, fun v hv => by injection hv with hEq; exact hEq.symm, fun h1 => by cases h1⟩
    | some T' =>
      rw [hinst] at hstep
      have hT'W : Expr.WScoped d T' :=
        WScoped_instParams hcW (fun a ha => hargs a (List.mem_of_mem_take ha)) hinst
      obtain ⟨oks, st₂, hkf, hstep2⟩ := OracleM_bind_elim hstep
      obtain ⟨hs₂, hkfSpec⟩ := keptFieldsM_sound hirr (c.erased.length + 1) d T' c.erased st st₂ oks hs hT'W hkf
      cases oks with
      | none =>
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hstep2
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hcont
        exact ⟨hs₂, fun v hv => by injection hv with hEq; exact hEq.symm, fun h1 => by cases h1⟩
      | some ks =>
        obtain ⟨hkfA, hksW⟩ := hkfSpec ks rfl
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hstep2
        obtain ⟨hs', hsome, hnone⟩ := forIn_ctorShapes_sound hargs hirr cs (acc ++ [ks]) st₂ st' res hs₂ hcsW' hcont
        refine ⟨hs', hsome, fun h1 => ?_⟩
        obtain ⟨suf, hresEq, hlen, hidx⟩ := hnone h1
        refine ⟨ks :: suf, by rw [hresEq, List.append_assoc, List.singleton_append], by simp [hlen], ?_⟩
        intro i hi
        cases i with
        | zero =>
          exact ⟨ks, T', rfl, hinst, hkfA, hksW⟩
        | succ j =>
          exact hidx j (Nat.lt_of_succ_lt_succ hi)

private theorem Cls.beq_true_imp {a b : Cls} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem Cls.beq_false_imp {a b : Cls} (h : (a == b) = false) : a ≠ b := by
  intro heq; subst heq; cases a <;> cases h

private theorem oIsIrrM_sound {env : Env .anon} (henv : EnvWF env) (fuel : Nat) :
    ∀ (n : Nat) (d : Nat) (T : KExpr) (st st' : CState .anon) (b : Bool),
      CSOK .verified env st → Expr.WScoped d T →
      (oIsIrrM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) n d T).run st = .ok (b, st') →
      CSOK .verified env st' ∧ (b = true → IrrTypeA env d T) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ h
    exact False.elim (OracleM_throw_elim h)
  | succ n ih =>
    intro d T st st' b hs hw h
    let k := coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel
    change (oIsIrrM k (n + 1) d T).run st = .ok (b, st') at h
    rw [oIsIrrM_eq_seq] at h
    unfold oIsIrrSeqM at h
    obtain ⟨oW, st1, hw1, h1⟩ := OracleM_bind_elim h
    obtain ⟨hs1, hWspec⟩ := oWhnfM_sound henv fuel d hs hw hw1
    cases oW with
    | none =>
      obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h1
      exact ⟨hs1, fun h => by cases h⟩
    | some W =>
      obtain ⟨hwW, hredW⟩ := hWspec W rfl
      have hPostSortPi : ∀ (st1' : CState .anon), CSOK .verified env st1' →
          (do
            let tyOfW ← oInferM k d W
            if let some S := tyOfW then
              let sortOfW ← oWhnfM k d S
              if let some (.sort u) := sortOfW then
                match Level.isEquiv u .zero with
                | some true => return true
                | some false => return false
                | none => throw "decline: the level comparison ran out of fuel"
            return false : OracleM Bool).run st1' = .ok (b, st') →
          CSOK .verified env st' ∧ (b = true → IrrTypeA env d T) := by
        intro st1' hs1' hrem
        obtain ⟨tyOfW, st2, hinf, hrem2⟩ := OracleM_bind_elim hrem
        obtain ⟨hs2, hinfSpec⟩ := oInferM_sound henv fuel d hs1' hwW hinf
        cases tyOfW with
        | none =>
          obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrem2
          exact ⟨hs2, fun h => by cases h⟩
        | some S =>
          obtain ⟨hwS, hinfA⟩ := hinfSpec S rfl
          dsimp only at hrem2
          obtain ⟨sortOfW, st3, hwSrun, hrem3⟩ := OracleM_bind_elim hrem2
          obtain ⟨hs3, hsortSpec⟩ := oWhnfM_sound henv fuel d hs2 hwS hwSrun
          cases sortOfW with
          | none =>
            obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrem3
            exact ⟨hs3, fun h => by cases h⟩
          | some sw =>
            cases sw with
            | sort u =>
              obtain ⟨_, hredSort⟩ := hsortSpec (.sort u) rfl
              dsimp only at hrem3
              cases heqv : Level.isEquiv u .zero with
              | none =>
                rw [heqv] at hrem3
                obtain ⟨_, _, hth, _⟩ := OracleM_bind_elim hrem3
                exact False.elim (OracleM_throw_elim hth)
              | some bv =>
                cases bv with
                | true =>
                  rw [heqv] at hrem3
                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrem3
                  exact ⟨hs3, fun _ => .prop hredW hinfA hredSort (Ix.Kernel.Rules.isEquiv_zero_sound heqv)⟩
                | false =>
                  rw [heqv] at hrem3
                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrem3
                  exact ⟨hs3, fun h => by cases h⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrem3
              exact ⟨hs3, fun h => by cases h⟩
      cases W with
      | sort u =>
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h1
        exact ⟨hs1, fun _ => .sort hredW⟩
      | forallE A B bm =>
        simp only [Expr.WScoped] at hwW
        have hwBody : Expr.WScoped (d + 1) (B.instantiate1 (.fvar d A)) :=
          Expr.WScoped.instantiate1 hwW.1 0 hwW.2
        obtain ⟨hs2, hirrB⟩ := ih (d + 1) (B.instantiate1 (.fvar d A)) st1 st' b hs1 hwBody
          (by rw [oIsIrrM_eq_seq]; exact h1)
        exact ⟨hs2, fun hb => .former hredW (hirrB hb)⟩
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact hPostSortPi st1 hs1 h1

private theorem oTypeClassM_ind_sound {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {K : Nat → KExpr → Prop} (fuel n : Nat)
    (hkeep : (∃ I cs, sh I = some cs) →
      ∀ (d : Nat) (T : KExpr) (st st' : CState .anon),
      CSOK .verified env st → Expr.WScoped d T →
      (oIsIrrM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) n d T).run st
        = .ok (false, st') → K d T)
    (ih : ∀ (path : List InstKey) (d : Nat) (T : KExpr) (st st' : CState .anon) (c : Cls),
      CSOK .verified env st → Expr.WScoped d T →
      (oTypeClassM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) sh n path d T).run st
        = .ok (c, st') →
      CSOK .verified env st' ∧
      (c = .irr → IrrTypeA env d T) ∧
      (c = .imm → ImmTK env sh K d T) ∧
      (c = .leaf → LeafTK env sh K d T))
    {path : List InstKey} {d : Nat} {T W : KExpr} {I : Key .anon} {us : List Level}
    {st3 st' : CState .anon} {c : Cls}
    (hs3 : CSOK .verified env st3) (hwW : Expr.WScoped d W)
    (hredW : RedA env d T W) (hfn : W.getAppFn = .const I us)
    (hind :
      (let k := coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel
       let args := W.getAppArgs
       do
         let some cs := sh I | return .val
         let here : InstKey := (W.getAppFn, args.take ((cs.head?.map (·.nParams)).getD 0))
         if path.contains here then return .val
         let path := here :: path
         let irrAt (d' : Nat) (A : KExpr) : OracleM Bool := oIsIrrM k n d' A
         let mut fields : List (List (Nat × KExpr)) := []
         for c in cs do
           let some T' := instParams c.type (args.take c.nParams) | return .val
           let some ks ← keptFieldsM irrAt (c.erased.length + 1) d T' c.erased | return .val
           fields := fields ++ [ks]
         if fields.all (·.isEmpty) then return .imm
         match fields with
         | [[(d', F)]] =>
           let fc ← oTypeClassM k sh n path d' F
           if fc == .leaf then
             if let .const (.role .bitVec) _ := W.getAppFn then
               if let [w] := args then
                 let width ← oWhnfM k d w
                 if let some (.lit (.natVal kv)) := width then
                   if kv ≤ 64 then return .imm
             return .leaf
           if fc == .imm then return .imm
           return .val
         | _ => return .val : OracleM Cls).run st3 = .ok (c, st')) :
    CSOK .verified env st' ∧
    (c = .irr → IrrTypeA env d T) ∧
    (c = .imm → ImmTK env sh K d T) ∧
    (c = .leaf → LeafTK env sh K d T) := by
  let k := coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel
  have hWapp : W = Expr.mkAppN (.const I us) W.getAppArgs := by
    rw [← hfn, mkAppN_getAppFn_getAppArgs]
  have hredApp : RedA env d T (Expr.mkAppN (.const I us) W.getAppArgs) := by
    rwa [← hWapp]
  cases hshI : sh I with
  | none =>
    rw [hshI] at hind
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hind
    exact ⟨hs3, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | some cs =>
    rw [hshI] at hind
    dsimp only at hind
    split at hind
    · obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hind
      exact ⟨hs3, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    · let here : InstKey := (W.getAppFn, W.getAppArgs.take ((cs.head?.map (·.nParams)).getD 0))
      let path' : List InstKey := here :: path
      let irrAt : Nat → KExpr → OracleM Bool := fun d' A => oIsIrrM k n d' A
      have hirrAt : ∀ d' A stA stB b, CSOK .verified env stA → Expr.WScoped d' A →
          (irrAt d' A).run stA = .ok (b, stB) →
          CSOK .verified env stB ∧ (b = true → IrrTypeA env d' A) ∧ (b = false → K d' A) := by
        intro d' A stA stB b hsA hwA hrun
        obtain ⟨hsB, hirrA⟩ := oIsIrrM_sound henv fuel n d' A stA stB b hsA hwA hrun
        exact ⟨hsB, hirrA, fun hfalse => hkeep ⟨I, cs, hshI⟩ d' A stA stB hsA hwA (hfalse ▸ hrun)⟩
      obtain ⟨loopRes, st4, hloop, hpost⟩ := OracleM_bind_elim hind
      obtain ⟨hs4, hsomeV, hnoneV⟩ :=
        forIn_ctorShapes_sound (K := K) (WScoped_getAppArgs hwW) hirrAt cs [] st3 st4 loopRes hs3
          (hsh I cs hshI) hloop
      cases hlr1 : loopRes.1 with
      | some early =>
        rw [hlr1] at hpost; dsimp only at hpost
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost
        have hval : early = .val := hsomeV early hlr1
        subst hval
        exact ⟨hs4, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      | none =>
        rw [hlr1] at hpost; dsimp only at hpost
        obtain ⟨fields, hfieldsEq, hlen, hidx⟩ := hnoneV hlr1
        simp only [List.nil_append] at hfieldsEq
        rw [hfieldsEq] at hpost
        cases hall : fields.all (·.isEmpty) with
        | true =>
          simp only [hall, ↓reduceIte] at hpost
          obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost
          refine ⟨hs4, (fun h => by cases h), fun _ => ?_, (fun h => by cases h)⟩
          refine .enum hredApp hshI (fun c0 hc0 => ?_)
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hc0
          obtain ⟨ks, T', hksGet, hinst, hkfA, _⟩ := hidx i hi
          have hksMem : ks ∈ fields := List.mem_of_getElem? hksGet
          have hempty : ks = [] :=
            List.isEmpty_iff.mp (List.all_eq_true.mp hall ks hksMem)
          rw [← hget]
          exact ⟨T', hinst, hempty ▸ hkfA⟩
        | false =>
          simp only [hall, Bool.false_eq_true, ↓reduceIte] at hpost
          split at hpost
          · rename_i d' F
            cases cs with
            | nil => simp at hlen
            | cons c0 csRest =>
              cases csRest with
              | cons _ _ => simp at hlen
              | nil =>
                obtain ⟨ks, T', hksGet, hinst, hkfA, hwF⟩ := hidx 0 (by simp)
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hksGet
                subst hksGet
                have hwF' : Expr.WScoped d' F := hwF (d', F) (List.mem_cons_self ..)
                obtain ⟨fc, st5, hfc, hpost2⟩ := OracleM_bind_elim hpost
                obtain ⟨hs5, _, himmF, hleafF⟩ :=
                  ih path' d' F st4 st5 fc hs4 hwF' hfc
                cases fc with
                | leaf =>
                  have hleafEq : (Cls.leaf == Cls.leaf) = true := rfl
                  simp only [hleafEq, ↓reduceIte] at hpost2
                  have hLeafT : LeafTK env sh K d T :=
                    .wrap hredApp hshI hinst hkfA (hleafF rfl)
                  cases hbv : W.getAppFn with
                  | const keyB usB =>
                    cases keyB with
                    | role rB =>
                      cases rB with
                      | bitVec =>
                        simp only [hbv] at hpost2
                        cases hargsBV : W.getAppArgs with
                        | nil =>
                          simp only [hargsBV] at hpost2
                          obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                          exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                        | cons w restW =>
                          cases restW with
                          | cons _ _ =>
                            simp only [hargsBV] at hpost2
                            obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                            exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                          | nil =>
                            simp only [hargsBV] at hpost2
                            have hwWidth : Expr.WScoped d w :=
                              WScoped_getAppArgs hwW w (by rw [hargsBV]; exact List.mem_cons_self ..)
                            obtain ⟨ow, st6, hwidth, hpost3⟩ := OracleM_bind_elim hpost2
                            obtain ⟨hs6, hwSpec⟩ := oWhnfM_sound henv fuel d hs5 hwWidth hwidth
                            cases ow with
                            | none =>
                              obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost3
                              exact ⟨hs6, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                            | some owv =>
                              cases owv with
                              | lit lv =>
                                cases lv with
                                | natVal kv =>
                                  by_cases hle : kv ≤ 64
                                  · simp only [hle, ↓reduceIte] at hpost3
                                    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost3
                                    have hWbv : W = .app (.const (.role .bitVec) usB) w := by
                                      have := mkAppN_getAppFn_getAppArgs W
                                      rw [hbv, hargsBV] at this
                                      exact this.symm
                                    have hredBV : RedA env d T (.app (.const (.role .bitVec) usB) w) := by
                                      rwa [← hWbv]
                                    have hredLit : RedA env d w (.lit (.natVal kv)) := (hwSpec _ rfl).2
                                    exact ⟨hs6, (fun h => by cases h),
                                      fun _ => .bitVec hredBV hredLit hle hLeafT,
                                      (fun h => by cases h)⟩
                                  · simp only [hle, ↓reduceIte] at hpost3
                                    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost3
                                    exact ⟨hs6, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                                | strVal _ =>
                                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost3
                                  exact ⟨hs6, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                              | _ =>
                                obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost3
                                exact ⟨hs6, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                      | _ =>
                        simp only [hbv] at hpost2
                        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                        exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                    | id _ | aux _ _ =>
                      simp only [hbv] at hpost2
                      obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                      exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                  | _ =>
                    simp only [hbv] at hpost2
                    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                    exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), fun _ => hLeafT⟩
                | imm =>
                  have hne : (Cls.imm == Cls.leaf) = false := rfl
                  have heq : (Cls.imm == Cls.imm) = true := rfl
                  simp only [hne, heq, Bool.false_eq_true, ↓reduceIte] at hpost2
                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                  exact ⟨hs5, (fun h => by cases h),
                    fun _ => .wrap hredApp hshI hinst hkfA (himmF rfl),
                    (fun h => by cases h)⟩
                | irr =>
                  have hne1 : (Cls.irr == Cls.leaf) = false := rfl
                  have hne2 : (Cls.irr == Cls.imm) = false := rfl
                  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hpost2
                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                  exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
                | val =>
                  have hne1 : (Cls.val == Cls.leaf) = false := rfl
                  have hne2 : (Cls.val == Cls.imm) = false := rfl
                  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hpost2
                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost2
                  exact ⟨hs5, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
          · obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hpost
            exact ⟨hs4, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

private theorem oTypeClassM_head_sound {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {K : Nat → KExpr → Prop} (fuel n : Nat)
    (hkeep : (∃ I cs, sh I = some cs) →
      ∀ (d : Nat) (T : KExpr) (st st' : CState .anon),
      CSOK .verified env st → Expr.WScoped d T →
      (oIsIrrM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) n d T).run st
        = .ok (false, st') → K d T)
    (ih : ∀ (path : List InstKey) (d : Nat) (T : KExpr) (st st' : CState .anon) (c : Cls),
      CSOK .verified env st → Expr.WScoped d T →
      (oTypeClassM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) sh n path d T).run st
        = .ok (c, st') →
      CSOK .verified env st' ∧
      (c = .irr → IrrTypeA env d T) ∧
      (c = .imm → ImmTK env sh K d T) ∧
      (c = .leaf → LeafTK env sh K d T))
    {path : List InstKey} {d : Nat} {T W : KExpr} {st3 st' : CState .anon} {c : Cls}
    (hs3 : CSOK .verified env st3) (hwW : Expr.WScoped d W) (hredW : RedA env d T W)
    (hhead :
      (let k := coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel
       do
         match W.getAppFn with
         | .const (.role .nat) _ => return natClass
         | .const I _ =>
           let args := W.getAppArgs
           let some cs := sh I | return .val
           let here : InstKey := (W.getAppFn, args.take ((cs.head?.map (·.nParams)).getD 0))
           if path.contains here then return .val
           let path := here :: path
           let irrAt (d' : Nat) (A : KExpr) : OracleM Bool := oIsIrrM k n d' A
           let mut fields : List (List (Nat × KExpr)) := []
           for c in cs do
             let some T' := instParams c.type (args.take c.nParams) | return .val
             let some ks ← keptFieldsM irrAt (c.erased.length + 1) d T' c.erased | return .val
             fields := fields ++ [ks]
           if fields.all (·.isEmpty) then return .imm
           match fields with
           | [[(d', F)]] =>
             let fc ← oTypeClassM k sh n path d' F
             if fc == .leaf then
               if let .const (.role .bitVec) _ := W.getAppFn then
                 if let [w] := args then
                   let width ← oWhnfM k d w
                   if let some (.lit (.natVal kv)) := width then
                     if kv ≤ 64 then return .imm
               return .leaf
             if fc == .imm then return .imm
             return .val
           | _ => return .val
         | _ => return .val : OracleM Cls).run st3 = .ok (c, st')) :
    CSOK .verified env st' ∧
    (c = .irr → IrrTypeA env d T) ∧
    (c = .imm → ImmTK env sh K d T) ∧
    (c = .leaf → LeafTK env sh K d T) := by
  cases hfn : W.getAppFn with
  | const key us =>
    cases key with
    | role rl =>
      cases rl with
      | nat =>
        rw [hfn] at hhead; dsimp only at hhead
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hhead
        exact ⟨hs3, (fun h => by cases h), (fun h => by cases h), fun _ => .nat rfl hredW hfn⟩
      | _ =>
        rw [hfn] at hhead; dsimp only at hhead
        exact oTypeClassM_ind_sound henv hsh fuel n hkeep ih hs3 hwW hredW hfn (by rw [hfn]; exact hhead)
    | id _ | aux _ _ =>
      rw [hfn] at hhead; dsimp only at hhead
      exact oTypeClassM_ind_sound henv hsh fuel n hkeep ih hs3 hwW hredW hfn (by rw [hfn]; exact hhead)
  | _ =>
    rw [hfn] at hhead; dsimp only at hhead
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hhead
    exact ⟨hs3, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

/-- Parametric oracle-to-kernel-rules soundness for `oTypeClassM` with kept-field predicate `K`. -/
theorem oTypeClassM_soundK {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {K : Nat → KExpr → Prop} (fuel : Nat)
    (hkeep : (∃ I cs, sh I = some cs) →
      ∀ (m : Nat) (d : Nat) (T : KExpr)
      (st st' : CState .anon),
      CSOK .verified env st → Expr.WScoped d T →
      (oIsIrrM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) m d T).run st
        = .ok (false, st') → K d T) :
    ∀ (n : Nat) (path : List InstKey) (d : Nat) (T : KExpr)
      (st st' : CState .anon) (c : Cls),
      CSOK .verified env st → Expr.WScoped d T →
      (oTypeClassM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) sh n path d T).run st
        = .ok (c, st') →
      CSOK .verified env st' ∧
      (c = .irr → IrrTypeA env d T) ∧
      (c = .imm → ImmTK env sh K d T) ∧
      (c = .leaf → LeafTK env sh K d T) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ h
    exact False.elim (OracleM_throw_elim h)
  | succ n ih =>
    intro path d T st st' c hs hw h
    let k := coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel
    change (oTypeClassM k sh (n + 1) path d T).run st = .ok (c, st') at h
    unfold oTypeClassM at h
    obtain ⟨oW, st1, hw1, h1⟩ := OracleM_bind_elim h
    obtain ⟨hs1, hWspec⟩ := oWhnfM_sound henv fuel d hs hw hw1
    cases oW with
    | none =>
      obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h1
      exact ⟨hs1, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | some W =>
      obtain ⟨hwW, hredW⟩ := hWspec W rfl
      have hPostSortPi : ∀ (st1' : CState .anon), CSOK .verified env st1' →
          (do
            let tyOfW ← oInferM k d W
            if let some S := tyOfW then
              let sortOfW ← oWhnfM k d S
              if let some (.sort u) := sortOfW then
                match Level.isEquiv u .zero with
                | some true => return .irr
                | some false => pure ()
                | none => throw "decline: the level comparison ran out of fuel"
            match W.getAppFn with
            | .const (.role .nat) _ => return natClass
            | .const I _ =>
              let args := W.getAppArgs
              let some cs := sh I | return .val
              let here : InstKey := (W.getAppFn, args.take ((cs.head?.map (·.nParams)).getD 0))
              if path.contains here then return .val
              let path := here :: path
              let irrAt (d' : Nat) (A : KExpr) : OracleM Bool := oIsIrrM k n d' A
              let mut fields : List (List (Nat × KExpr)) := []
              for c in cs do
                let some T' := instParams c.type (args.take c.nParams) | return .val
                let some ks ← keptFieldsM irrAt (c.erased.length + 1) d T' c.erased | return .val
                fields := fields ++ [ks]
              if fields.all (·.isEmpty) then return .imm
              match fields with
              | [[(d', F)]] =>
                let fc ← oTypeClassM k sh n path d' F
                if fc == .leaf then
                  if let .const (.role .bitVec) _ := W.getAppFn then
                    if let [w] := args then
                      let width ← oWhnfM k d w
                      if let some (.lit (.natVal kv)) := width then
                        if kv ≤ 64 then return .imm
                  return .leaf
                if fc == .imm then return .imm
                return .val
              | _ => return .val
            | _ => return .val : OracleM Cls).run st1' = .ok (c, st') →
          CSOK .verified env st' ∧
          (c = .irr → IrrTypeA env d T) ∧
          (c = .imm → ImmTK env sh K d T) ∧
          (c = .leaf → LeafTK env sh K d T) := by
        intro st1' hs1' hrem
        obtain ⟨tyOfW, st2, hinf, hrem2⟩ := OracleM_bind_elim hrem
        obtain ⟨hs2, hinfSpec⟩ := oInferM_sound henv fuel d hs1' hwW hinf
        cases tyOfW with
        | none =>
          dsimp only at hrem2
          exact oTypeClassM_head_sound henv hsh fuel n (fun hshE => hkeep hshE n) ih hs2 hwW hredW hrem2
        | some S =>
          obtain ⟨hwS, hinfA⟩ := hinfSpec S rfl
          dsimp only at hrem2
          obtain ⟨sortOfW, st3, hwSrun, hrem3⟩ := OracleM_bind_elim hrem2
          obtain ⟨hs3, hsortSpec⟩ := oWhnfM_sound henv fuel d hs2 hwS hwSrun
          cases sortOfW with
          | none =>
            dsimp only at hrem3
            exact oTypeClassM_head_sound henv hsh fuel n (fun hshE => hkeep hshE n) ih hs3 hwW hredW hrem3
          | some sw =>
            cases sw with
            | sort u =>
              obtain ⟨_, hredSort⟩ := hsortSpec (.sort u) rfl
              dsimp only at hrem3
              cases heqv : Level.isEquiv u .zero with
              | none =>
                rw [heqv] at hrem3
                obtain ⟨_, _, hth, _⟩ := OracleM_bind_elim hrem3
                exact False.elim (OracleM_throw_elim hth)
              | some b =>
                cases b with
                | true =>
                  rw [heqv] at hrem3
                  obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hrem3
                  exact ⟨hs3, fun _ => .prop hredW hinfA hredSort (Ix.Kernel.Rules.isEquiv_zero_sound heqv),
                    (fun h => by cases h), (fun h => by cases h)⟩
                | false =>
                  rw [heqv] at hrem3
                  dsimp only at hrem3
                  exact oTypeClassM_head_sound henv hsh fuel n (fun hshE => hkeep hshE n) ih hs3 hwW hredW hrem3
            | _ =>
              dsimp only at hrem3
              exact oTypeClassM_head_sound henv hsh fuel n (fun hshE => hkeep hshE n) ih hs3 hwW hredW hrem3
      cases W with
      | sort u =>
        obtain ⟨rfl, rfl⟩ := OracleM_pure_elim h1
        exact ⟨hs1, fun _ => .sort hredW, (fun h => by cases h), (fun h => by cases h)⟩
      | forallE A B bm =>
        simp only [Expr.WScoped] at hwW
        have hwBody : Expr.WScoped (d + 1) (B.instantiate1 (.fvar d A)) :=
          Expr.WScoped.instantiate1 hwW.1 0 hwW.2
        obtain ⟨b, st2, hr, hfin⟩ := OracleM_bind_elim h1
        obtain ⟨hs2, hirrB⟩ := oIsIrrM_sound henv fuel n (d + 1) _ st1 st2 b hs1 hwBody hr
        cases b with
        | true =>
          simp only [↓reduceIte] at hfin
          obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hfin
          exact ⟨hs2, fun _ => .former hredW (hirrB rfl), (fun h => by cases h), (fun h => by cases h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hfin
          obtain ⟨rfl, rfl⟩ := OracleM_pure_elim hfin
          exact ⟨hs2, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact hPostSortPi st1 hs1 h1

/-- **Unconditional oracle-to-kernel-rules soundness for `oTypeClassM`**: whenever the cached
oracle succeeds at depth `n` on a well-scoped type `T`, it preserves `CSOK` and every positive
class answer (`.irr`, `.imm`, `.leaf`) is backed by an explicit kernel derivation (`IrrTypeA`,
`ImmTA`, `LeafTA`). -/
theorem oTypeClassM_sound {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh) (fuel : Nat) :
    ∀ (n : Nat) (path : List InstKey) (d : Nat) (T : KExpr)
      (st st' : CState .anon) (c : Cls),
      CSOK .verified env st → Expr.WScoped d T →
      (oTypeClassM (coreKnotI .verified (Ix.Kernel.mkFEnv env) fuel) sh n path d T).run st
        = .ok (c, st') →
      CSOK .verified env st' ∧
      (c = .irr → IrrTypeA env d T) ∧
      (c = .imm → ImmTA env sh d T) ∧
      (c = .leaf → LeafTA env sh d T) :=
  oTypeClassM_soundK henv hsh (K := fun _ _ => True) fuel (fun _ _ _ _ _ _ _ _ _ => trivial)

/-- **Unconditional positive soundness of `oracleClassifier.type`** into annotated kernel rules. -/
theorem oTypeClass_sound {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh) (lim : OracleLimits)
    {d : Nat} {T : KExpr} {c : Cls} (hw : Expr.WScoped d T)
    (h : (oracleClassifier env sh lim).type d T = .ok c) :
    (c = .irr → IrrTypeA env d T) ∧
    (c = .imm → ImmTA env sh d T) ∧
    (c = .leaf → LeafTA env sh d T) := by
  unfold oracleClassifier at h
  dsimp only at h
  obtain ⟨st', hr⟩ := OracleM_run'_elim h
  exact (oTypeClassM_sound henv hsh lim.fuel lim.depth [] d T {} st' c (CSOK.empty env) hw hr).2

/-- **Unconditional positive soundness of `oracleClassifier.node`** into annotated kernel rules. -/
theorem oNodeClass_sound {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh) (lim : OracleLimits)
    {d : Nat} {e : KExpr} {c : Cls} (hw : Expr.WScoped d e)
    (h : (oracleClassifier env sh lim).node d e = .ok c) :
    (c = .irr → ∃ T, InferA env d e T ∧ IrrTypeA env d T) ∧
    (c = .imm → ∃ T, InferA env d e T ∧ ImmTA env sh d T) ∧
    (c = .leaf → ∃ T, InferA env d e T ∧ LeafTA env sh d T) := by
  unfold oracleClassifier at h
  dsimp only at h
  obtain ⟨st', hr⟩ := OracleM_run'_elim h
  unfold oNodeClassM at hr
  obtain ⟨oT, st1, hinf, htc⟩ := OracleM_bind_elim hr
  obtain ⟨hs1, hTspec⟩ := oInferM_sound henv lim.fuel d (CSOK.empty env) hw hinf
  cases oT with
  | none =>
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim htc
    exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | some T =>
    obtain ⟨hwT, hinfA⟩ := hTspec T rfl
    obtain ⟨_, hirr, himm, hleaf⟩ :=
      oTypeClassM_sound henv hsh lim.fuel lim.depth [] d T st1 st' c hs1 hwT htc
    exact ⟨fun h => ⟨T, hinfA, hirr h⟩, fun h => ⟨T, hinfA, himm h⟩, fun h => ⟨T, hinfA, hleaf h⟩⟩

/-! ## 3. Classifier Congruence (`readProg`), Canonical Agreement & `checkSound_canon` -/

/-- Closure of a kernel-expression domain under local `fvar` introduction and
`instantiateList`. -/
structure ClosedDom (Dom : KExpr → Prop) : Prop where
  fvar : ∀ d A, Dom A → Dom (.fvar d A)
  instList : ∀ e vs n, Dom e → (∀ v ∈ vs, Dom v) → Dom (Ix.Kernel.Expr.instantiateList e vs n)

theorem ClosedDom.univ : ClosedDom (fun _ => True) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

theorem ClosedDom.empty : ClosedDom (fun _ => False) :=
  ⟨fun _ _ h => h, fun _ _ _ h _ => h⟩

/-- Every kernel expression read by `mkMemberReaderZeta` from a record in `s.store` lies in `Dom`. -/
def SubjectDom (s : Subject) (Dom : KExpr → Prop) : Prop :=
  ∀ (r : Ref) (c : Ixon.Constant) (ex : Ixon.Expr) (k : KExpr),
    s.store r.block = some c →
    let mr := mkMemberReaderZeta (Reading.make s).cx c id
      (fun j => (recurOf r.block c j).map (Reading.make s).cx.memberKey)
    convExprZeta mr.ecx mr.tbl ex = .ok k →
    Dom k

theorem SubjectDom.univ (s : Subject) : SubjectDom s (fun _ => True) :=
  fun _ _ _ _ _ _ => trivial

/-- `cl₂` refines `cl₁` on all well-scoped queries in `Dom` where `cl₁` succeeds. -/
structure ClassifierRefinesOn (Dom : KExpr → Prop) (cl₁ cl₂ : Classifier) : Prop where
  type : ∀ d T c, Expr.WScoped d T → Dom T → cl₁.type d T = .ok c → cl₂.type d T = .ok c
  node : ∀ d e c, Expr.WScoped d e → Dom e → cl₁.node d e = .ok c → cl₂.node d e = .ok c

/-- `cl₂` refines `cl₁` on all well-scoped queries where `cl₁` succeeds. -/
abbrev ClassifierRefines (cl₁ cl₂ : Classifier) : Prop :=
  ClassifierRefinesOn (fun _ => True) cl₁ cl₂

/-- Every local in `ctx` carries a `WScoped ctx.length` free-variable expression in `Dom`. -/
def CtxOk (Dom : KExpr → Prop) (ctx : List Local) : Prop :=
  ∀ l ∈ ctx, Expr.WScoped ctx.length l.fv ∧ Dom l.fv

private theorem CtxOk.nil {Dom : KExpr → Prop} : CtxOk Dom [] := fun _ h => by cases h

private theorem CtxOk.cons {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {ctx : List Local} {k : KExpr} {c : Cls}
    (hctx : CtxOk Dom ctx) (hk : Expr.WScoped ctx.length k) (hkD : Dom k) :
    CtxOk Dom (⟨.fvar ctx.length k, c⟩ :: ctx) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hmem
  · refine ⟨?_, hDom.fvar ctx.length k hkD⟩
    simp only [List.length_cons, Expr.WScoped]
    exact ⟨Nat.lt_succ_self ctx.length, hk⟩
  · exact ⟨Expr.WScoped.mono (Nat.le_succ ctx.length) (hctx l hmem).1, (hctx l hmem).2⟩

private theorem WScoped_instantiateList {d : Nat} :
    ∀ (e : KExpr) (vs : List KExpr) (n : Nat),
      (∀ v ∈ vs, Expr.WScoped d v) → Expr.WScoped d e →
      Expr.WScoped d (Ix.Kernel.Expr.instantiateList e vs n)
  | .bvar j, vs, n, hvs, _ => by
    unfold Ix.Kernel.Expr.instantiateList
    split
    · simp only [Expr.WScoped]
    · split
      · rename_i hlt
        exact WScoped_instantiateList vs[j - n] (vs.take (j - n)) n
          (fun v hv => hvs v (List.mem_of_mem_take hv))
          (hvs vs[j - n] (List.getElem_mem hlt))
      · simp only [Expr.WScoped]
  | .fvar _ _, _, _, _, hw => by unfold Ix.Kernel.Expr.instantiateList; exact hw
  | .sort _, _, _, _, _ => by unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped]
  | .const _ _, _, _, _, _ => by unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped]
  | .lit _, _, _, _, _ => by unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped]
  | .app f a, vs, n, hvs, hw => by
    unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped] at hw ⊢
    exact ⟨WScoped_instantiateList f vs n hvs hw.1, WScoped_instantiateList a vs n hvs hw.2⟩
  | .lam t b _, vs, n, hvs, hw => by
    unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped] at hw ⊢
    exact ⟨WScoped_instantiateList t vs n hvs hw.1, WScoped_instantiateList b vs (n + 1) hvs hw.2⟩
  | .forallE t b _, vs, n, hvs, hw => by
    unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped] at hw ⊢
    exact ⟨WScoped_instantiateList t vs n hvs hw.1, WScoped_instantiateList b vs (n + 1) hvs hw.2⟩
  | .letE t v b _, vs, n, hvs, hw => by
    unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped] at hw ⊢
    exact ⟨WScoped_instantiateList t vs n hvs hw.1,
     WScoped_instantiateList v vs n hvs hw.2.1,
     WScoped_instantiateList b vs (n + 1) hvs hw.2.2⟩
  | .proj _ _ e, vs, n, hvs, hw => by
    unfold Ix.Kernel.Expr.instantiateList; simp only [Expr.WScoped] at hw ⊢
    exact WScoped_instantiateList e vs n hvs hw
termination_by e vs _ => (vs.length, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp [List.length_take]; omega)
    | (apply Prod.Lex.right; simp; omega)

/-- A `MemberReader` whose successful ζ-reduced reads contain no free variables and lie in `Dom`. -/
def MrOk (Dom : KExpr → Prop) (mr : Ix.Kernel.Reader.MemberReader .anon) : Prop :=
  ∀ ex k, convExprZeta mr.ecx mr.tbl ex = .ok k → k.hasFvar = false ∧ Dom k

private theorem toK_Ok {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {ctx : List Local} {e : Ixon.Expr} {k : KExpr}
    (hmr : MrOk Dom x.mr) (hctx : CtxOk Dom ctx) (h : x.toK ctx e = .ok k) :
    Expr.WScoped ctx.length k ∧ Dom k := by
  unfold RCx.toK at h
  cases hr : convExprZeta x.mr.ecx x.mr.tbl e with
  | error _ => rw [hr] at h; cases h
  | ok raw =>
    rw [hr] at h
    injection h with hEq; subst hEq
    obtain ⟨hnf, hrawD⟩ := hmr e raw hr
    have hraw : Expr.WScoped ctx.length raw := Expr.WScoped.of_not_hasFvar hnf
    have hvsW : ∀ v ∈ ctx.map (·.fv), Expr.WScoped ctx.length v := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      exact (hctx l hl).1
    have hvsD : ∀ v ∈ ctx.map (·.fv), Dom v := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      exact (hctx l hl).2
    exact ⟨WScoped_instantiateList raw _ 0 hvsW hraw, hDom.instList raw _ 0 hrawD hvsD⟩

private theorem rcx_withCl_eq {Dom : KExpr → Prop} {s : Subject} (hSubj : SubjectDom s Dom)
    {cl₁ cl₂ : Classifier} {r : Ref} {x : RCx}
    (h : (Reading.make s).rcx cl₁ r = .ok x) :
    (Reading.make s).rcx cl₂ r = .ok { x with cl := cl₂ } ∧ x.cl = cl₁ ∧ MrOk Dom x.mr := by
  unfold Reading.rcx at h ⊢
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h ⊢
  cases hst : (Reading.make s).s.store r.block with
  | none => rw [hst] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  | some c =>
    rw [hst] at h; dsimp only at h ⊢
    cases hrm : recordModes c with
    | error _ => rw [hrm] at h; cases h
    | ok rm =>
      rw [hrm] at h; dsimp only at h ⊢
      injection h with hEq; subst hEq
      exact ⟨rfl, rfl, fun ex k hr =>
        ⟨mkMemberReaderZeta_read_hasFvar_false hr, hSubj r c ex k hst hr⟩⟩

private theorem cb_Except_bind_elim {α β : Type} {m : Except String α} {f : α → Except String β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases hm : m with
  | error _ => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact ⟨a, rfl, h⟩

private theorem cb_Except_bind_ok {α β : Type} {m : Except String α} {f : α → Except String β}
    {a : α} {b : β} (hm : m = .ok a) (hf : f a = .ok b) :
    (m >>= f) = .ok b := by
  change m.bind f = .ok b; rw [hm]; exact hf

private theorem cb_RM_pure_elim {α : Type} {a b : α} {c c' : Cursor}
    (h : (pure a : RM α).run c = .ok (b, c')) : a = b ∧ c = c' := by
  change Except.ok (a, c) = Except.ok (b, c') at h
  injection h with hp; exact Prod.mk.inj hp

private theorem cb_RM_bind_elim {α β : Type} {m : RM α} {f : α → RM β} {c c' : Cursor} {b : β}
    (h : (m >>= f).run c = .ok (b, c')) :
    ∃ a c₁, m.run c = .ok (a, c₁) ∧ (f a).run c₁ = .ok (b, c') := by
  change (m.run c).bind (fun p => (f p.1).run p.2) = Except.ok (b, c') at h
  cases hm : m.run c with
  | error _ => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem cb_RM_bind_ok {α β : Type} {m : RM α} {f : α → RM β}
    {c c₁ c' : Cursor} {a : α} {b : β}
    (hm : m.run c = .ok (a, c₁)) (hf : (f a).run c₁ = .ok (b, c')) :
    (m >>= f).run c = .ok (b, c') := by
  change (m.run c).bind (fun p => (f p.1).run p.2) = .ok (b, c')
  rw [hm]; exact hf

private theorem cb_RM_lift_elim {α : Type} {m : Except String α} {c c' : Cursor} {a : α}
    (h : (MonadLiftT.monadLift m : RM α).run c = .ok (a, c')) : m = .ok a ∧ c' = c := by
  change m.bind (fun x => Except.ok (x, c)) = Except.ok (a, c') at h
  cases hm : m with
  | error _ => rw [hm] at h; cases h
  | ok x =>
    rw [hm] at h; injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl, rfl⟩

private theorem cb_RM_lift_ok {α : Type} {m : Except String α} {c : Cursor} {a : α}
    (h : m = .ok a) : (MonadLiftT.monadLift m : RM α).run c = .ok (a, c) := by
  change m.bind (fun x => Except.ok (x, c)) = Except.ok (a, c)
  rw [h]; rfl

private theorem forIn_except_congr {α β : Type} (I : β → Prop)
    (l : List α) (f₁ f₂ : α → β → Except String (ForInStep β))
    (hstep : ∀ a ∈ l, ∀ b step, I b → f₁ a b = .ok step →
      f₂ a b = .ok step ∧ match step with | .done b' => I b' | .yield b' => I b') :
    ∀ b out, I b → forIn (m := Except String) l b f₁ = .ok out →
      forIn (m := Except String) l b f₂ = .ok out ∧ I out := by
  induction l with
  | nil =>
    intro b out hb h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; exact ⟨rfl, hb⟩
  | cons a rest ih =>
    intro b out hb h
    rw [List.forIn_cons] at h ⊢
    obtain ⟨step, h1, hcont⟩ := cb_Except_bind_elim h
    obtain ⟨h2, hI⟩ := hstep a (List.mem_cons_self ..) b step hb h1
    cases step with
    | done b' =>
      simp only [pure, Except.pure, Except.ok.injEq] at hcont
      subst hcont
      exact ⟨cb_Except_bind_ok h2 rfl, hI⟩
    | yield b' =>
      obtain ⟨hrest, hOut⟩ := ih (fun x hx => hstep x (List.mem_cons_of_mem _ hx)) b' out hI hcont
      exact ⟨cb_Except_bind_ok h2 hrest, hOut⟩

private theorem forIn_rm_congr {α β : Type} (I : β → Prop)
    (l : List α) (f₁ f₂ : α → β → RM (ForInStep β))
    (hstep : ∀ a ∈ l, ∀ b c step c', I b → (f₁ a b).run c = .ok (step, c') →
      (f₂ a b).run c = .ok (step, c') ∧ match step with | .done b' => I b' | .yield b' => I b') :
    ∀ b c out c', I b → (forIn (m := RM) l b f₁).run c = .ok (out, c') →
      (forIn (m := RM) l b f₂).run c = .ok (out, c') ∧ I out := by
  induction l with
  | nil =>
    intro b c out c' hb h
    rw [List.forIn_nil] at h ⊢
    obtain ⟨rfl, rfl⟩ := cb_RM_pure_elim h
    exact ⟨rfl, hb⟩
  | cons a rest ih =>
    intro b c out c' hb h
    rw [List.forIn_cons] at h ⊢
    obtain ⟨step, c₁, h1, hcont⟩ := cb_RM_bind_elim h
    obtain ⟨h2, hI⟩ := hstep a (List.mem_cons_self ..) b c step c₁ hb h1
    cases step with
    | done b' =>
      obtain ⟨rfl, rfl⟩ := cb_RM_pure_elim hcont
      exact ⟨cb_RM_bind_ok h2 rfl, hI⟩
    | yield b' =>
      obtain ⟨hrest, hOut⟩ := ih (fun x hx => hstep x (List.mem_cons_of_mem _ hx)) b' c₁ out c' hI hcont
      exact ⟨cb_RM_bind_ok h2 hrest, hOut⟩

private theorem inBlock_congr_inv {α : Type} {Q : α → Prop} {rm : RecordModes} {key : BlockKey}
    {k₁ k₂ : RM α} {c c' : Cursor} {a : α}
    (hk : ∀ c₀ a₀ c₁, k₁.run c₀ = .ok (a₀, c₁) → k₂.run c₀ = .ok (a₀, c₁) ∧ Q a₀)
    (h : (inBlock rm key k₁).run c = .ok (a, c')) :
    (inBlock rm key k₂).run c = .ok (a, c') ∧ Q a := by
  unfold inBlock at h ⊢
  obtain ⟨s0, c1, hget, h1⟩ := cb_RM_bind_elim h
  obtain ⟨_, c2, hset, h2⟩ := cb_RM_bind_elim h1
  obtain ⟨r, c3, hk1, h3⟩ := cb_RM_bind_elim h2
  obtain ⟨hk2, hQr⟩ := hk c2 r c3 hk1
  have hresEq : r = a := by
    obtain ⟨cEnd, c4, _, h4⟩ := cb_RM_bind_elim h3
    by_cases hpos : (cEnd.pos == cEnd.nodes.size) = true
    · simp only [hpos, ↓reduceIte] at h4
      obtain ⟨_, c5, _, h5⟩ := cb_RM_bind_elim h4
      exact (cb_RM_pure_elim h5).1
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h4
      obtain ⟨_, _, hth, _⟩ := cb_RM_bind_elim h4
      cases hth
  subst hresEq
  exact ⟨cb_RM_bind_ok hget (cb_RM_bind_ok hset (cb_RM_bind_ok hk2 h3)), hQr⟩

private theorem inBlock_congr {α : Type} {rm : RecordModes} {key : BlockKey}
    {k₁ k₂ : RM α} {c c' : Cursor} {a : α}
    (hk : ∀ c₀ a₀ c₁, k₁.run c₀ = .ok (a₀, c₁) → k₂.run c₀ = .ok (a₀, c₁))
    (h : (inBlock rm key k₁).run c = .ok (a, c')) :
    (inBlock rm key k₂).run c = .ok (a, c') :=
  (inBlock_congr_inv (Q := fun _ => True) (fun c₀ a₀ c₁ h0 => ⟨hk c₀ a₀ c₁ h0, trivial⟩) h).1

private theorem enterShare_congr_inv {α : Type} {Q : α → Prop} {rm : RecordModes} {n : Nat}
    {k₁ k₂ : RM α} {c c' : Cursor} {a : α}
    (hk : ∀ c₀ a₀ c₁, k₁.run c₀ = .ok (a₀, c₁) → k₂.run c₀ = .ok (a₀, c₁) ∧ Q a₀)
    (h : (enterShare rm n k₁).run c = .ok (a, c')) :
    (enterShare rm n k₂).run c = .ok (a, c') ∧ Q a := by
  unfold enterShare at h ⊢
  by_cases hbf : rm.binderfulAt n = true
  · simp only [hbf, ↓reduceIte] at h ⊢
    obtain ⟨v, c1, hns, h1⟩ := cb_RM_bind_elim h
    by_cases hsom : (rm.block? { shared := true, index := n, variant := v }).isSome = true
    · simp only [hsom, ↓reduceIte] at h1 ⊢
      obtain ⟨hin, hQa⟩ := inBlock_congr_inv hk h1
      exact ⟨cb_RM_bind_ok hns (by simp only [hsom, ↓reduceIte]; exact hin), hQa⟩
    · simp only [hsom, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨_, _, hth, _⟩ := cb_RM_bind_elim h1
      cases hth
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact inBlock_congr_inv hk h

private theorem enterShare_congr {α : Type} {rm : RecordModes} {n : Nat}
    {k₁ k₂ : RM α} {c c' : Cursor} {a : α}
    (hk : ∀ c₀ a₀ c₁, k₁.run c₀ = .ok (a₀, c₁) → k₂.run c₀ = .ok (a₀, c₁))
    (h : (enterShare rm n k₁).run c = .ok (a, c')) :
    (enterShare rm n k₂).run c = .ok (a, c') :=
  (enterShare_congr_inv (Q := fun _ => True) (fun c₀ a₀ c₁ h0 => ⟨hk c₀ a₀ c₁ h0, trivial⟩) h).1

private theorem readSkel_withCl (x : RCx) (cl₂ : Classifier) :
    ∀ n e, readSkel { x with cl := cl₂ } n e = readSkel x n e
  | 0, _ => rfl
  | n + 1, e => by
    unfold readSkel
    have hisInd : ∀ y, ({ x with cl := cl₂ } : RCx).isInd y = x.isInd y := fun _ => rfl
    have hrec : readSkel { x with cl := cl₂ } n = readSkel x n := funext (readSkel_withCl x cl₂ n)
    simp only [hisInd, hrec]

private theorem readTele_withCl_inv {β : Type} {Q : β → Prop} (x : RCx) (cl₂ : Classifier) (lam : Bool)
    {k₁ k₂ : List TeleBinder → Ixon.Expr → RM β}
    (hk : ∀ bs e c b c', (k₁ bs e).run c = .ok (b, c') → (k₂ bs e).run c = .ok (b, c') ∧ Q b) :
    ∀ n acc e c b c',
      (readTele x lam k₁ n acc e).run c = .ok (b, c') →
      (readTele { x with cl := cl₂ } lam k₂ n acc e).run c = .ok (b, c') ∧ Q b
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, acc, e, c, b, c', h => by
    unfold readTele at h ⊢
    obtain ⟨v, c1, hv, h1⟩ := cb_RM_bind_elim h
    have hcont : (match v with
        | .all ty body =>
          if lam then k₂ acc.reverse e else do
            let m ← nextBinder
            let d ← readSkel { x with cl := cl₂ } n ty
            readTele { x with cl := cl₂ } lam k₂ n ((m, d, ty) :: acc) body
        | .lam ty body =>
          if lam then do
            let m ← nextBinder
            let d ← readSkel { x with cl := cl₂ } n ty
            readTele { x with cl := cl₂ } lam k₂ n ((m, d, ty) :: acc) body
          else k₂ acc.reverse e
        | .share i =>
          match x.c.sharing[i]? with
          | some ent =>
            if continuesTele x.c lam ent then
              enterShare x.rm i (readTele { x with cl := cl₂ } lam k₂ n acc ent)
            else k₂ acc.reverse e
          | none => k₂ acc.reverse e
        | _ => k₂ acc.reverse e).run c1 = .ok (b, c') ∧ Q b := by
      cases v with
      | all ty body =>
        cases lam with
        | true => exact hk acc.reverse e c1 b c' h1
        | false =>
          obtain ⟨m, c2, hm, h2⟩ := cb_RM_bind_elim h1
          obtain ⟨d, c3, hd, h3⟩ := cb_RM_bind_elim h2
          obtain ⟨h3', hQb⟩ := readTele_withCl_inv x cl₂ false hk n ((m, d, ty) :: acc) body c3 b c' h3
          exact ⟨cb_RM_bind_ok hm (cb_RM_bind_ok (by rw [readSkel_withCl]; exact hd) h3'), hQb⟩
      | lam ty body =>
        cases lam with
        | false => exact hk acc.reverse e c1 b c' h1
        | true =>
          obtain ⟨m, c2, hm, h2⟩ := cb_RM_bind_elim h1
          obtain ⟨d, c3, hd, h3⟩ := cb_RM_bind_elim h2
          obtain ⟨h3', hQb⟩ := readTele_withCl_inv x cl₂ true hk n ((m, d, ty) :: acc) body c3 b c' h3
          exact ⟨cb_RM_bind_ok hm (cb_RM_bind_ok (by rw [readSkel_withCl]; exact hd) h3'), hQb⟩
      | share i =>
        dsimp only at h1 ⊢
        cases hsh : x.c.sharing[i]? with
        | none => rw [hsh] at h1; exact hk acc.reverse e c1 b c' h1
        | some ent =>
          rw [hsh] at h1
          by_cases hc : continuesTele x.c lam ent = true
          · simp only [hc, ↓reduceIte] at h1 ⊢
            exact enterShare_congr_inv
              (fun c₀ b₀ c₁ h0 => readTele_withCl_inv x cl₂ lam hk n acc ent c₀ b₀ c₁ h0) h1
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            exact hk acc.reverse e c1 b c' h1
      | var _ | sort | ref _ | recur _ | nat _ | str _ | prj _ _ _ | app _ _ | letE _ _ _ _ =>
        exact hk acc.reverse e c1 b c' h1
    exact ⟨cb_RM_bind_ok hv hcont.1, hcont.2⟩

private theorem readTele_withCl {β : Type} (x : RCx) (cl₂ : Classifier) (lam : Bool)
    {k₁ k₂ : List TeleBinder → Ixon.Expr → RM β}
    (hk : ∀ bs e c b c', (k₁ bs e).run c = .ok (b, c') → (k₂ bs e).run c = .ok (b, c')) :
    ∀ n acc e c b c',
      (readTele x lam k₁ n acc e).run c = .ok (b, c') →
      (readTele { x with cl := cl₂ } lam k₂ n acc e).run c = .ok (b, c') :=
  fun n acc e c b c' h =>
    (readTele_withCl_inv (Q := fun _ => True) x cl₂ lam (fun bs e0 c0 b0 c1 h0 => ⟨hk bs e0 c0 b0 c1 h0, trivial⟩) n acc e c b c' h).1

private theorem readForalls_withCl_same {β : Type} (x : RCx) (cl₂ : Classifier) (fuel : Nat)
    (ty : Ixon.Expr) {k₁ k₂ : Ixon.Expr → RM β}
    (hk : ∀ e c b c', (k₁ e).run c = .ok (b, c') → (k₂ e).run c = .ok (b, c'))
    {c c' : Cursor} {res : List TeleBinder × Ixon.Expr × β}
    (h : (readForalls x fuel ty k₁).run c = .ok (res, c')) :
    (readForalls { x with cl := cl₂ } fuel ty k₂).run c = .ok (res, c') :=
  readTele_withCl x cl₂ false (fun alls cod c0 b0 c1 h0 => by
    obtain ⟨v, c2, hv, h2⟩ := cb_RM_bind_elim h0
    exact cb_RM_bind_ok (hk cod c0 v c2 hv) h2) fuel [] ty c res c' h

private theorem openParams_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier}
    (hmr : MrOk Dom x.mr) (href : ClassifierRefinesOn Dom x.cl cl₂)
    {tele : List (AllMode × Skel × Ixon.Expr)} {ctx : List Local} {ps : Array Param}
    (h : openParams x tele = .ok (ctx, ps)) :
    openParams { x with cl := cl₂ } tele = .ok (ctx, ps) ∧ CtxOk Dom ctx := by
  unfold openParams at h ⊢
  obtain ⟨⟨cRes, psRes⟩, hloop, hpure⟩ := cb_Except_bind_elim h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl⟩ := hpure
  have hloopAux :
      (forIn (m := Except String) tele (([], #[]) : List Local × Array Param) fun (m, sk, dom) (c0, ps0) => do
        let k ← ({ x with cl := cl₂ } : RCx).toK c0 dom
        let pc ← ({ x with cl := cl₂ } : RCx).cl.type c0.length k
        let ps1 := ps0.push { mode := m.input, cls := pc, skel := sk, noLeaf := ({ x with cl := cl₂ } : RCx).noLeafType dom }
        let c1 := ⟨.fvar c0.length k, pc⟩ :: c0
        pure (ForInStep.yield (c1, ps1))) = .ok (cRes, psRes) ∧ CtxOk Dom cRes :=
    forIn_except_congr (fun s : List Local × Array Param => CtxOk Dom s.1)
      tele _ _
      (fun ⟨m, sk, dom⟩ _ ⟨c0, ps0⟩ step hc0 hs0 => by
        obtain ⟨k, hk, hs1⟩ := cb_Except_bind_elim hs0
        obtain ⟨pc, hpc, hs2⟩ := cb_Except_bind_elim hs1
        simp only [pure, Except.pure, Except.ok.injEq] at hs2
        subst hs2
        obtain ⟨hwk, hwkD⟩ := toK_Ok hDom hmr hc0 hk
        have hpc2 : cl₂.type c0.length k = .ok pc := href.type c0.length k pc hwk hwkD hpc
        exact ⟨cb_Except_bind_ok hk (cb_Except_bind_ok hpc2 rfl), CtxOk.cons hDom hc0 hwk hwkD⟩)
      ([], #[]) (cRes, psRes) CtxOk.nil hloop
  exact ⟨cb_Except_bind_ok hloopAux.1 rfl, hloopAux.2⟩

private theorem readTerm_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier} (caseOf : Ref → Option CaseInfo)
    (hmr : MrOk Dom x.mr) (href : ClassifierRefinesOn Dom x.cl cl₂) :
    ∀ n ctx e c res c', CtxOk Dom ctx →
      (readTerm x caseOf n ctx e).run c = .ok (res, c') →
      (readTerm { x with cl := cl₂ } caseOf n ctx e).run c = .ok (res, c')
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, ctx, e, c, res, c', hctx, h => by
    unfold readTerm at h ⊢
    obtain ⟨v, c1, hv, h1⟩ := cb_RM_bind_elim h
    refine cb_RM_bind_ok hv ?_
    have hNonVar : ∀ (hvne : ∀ i, v ≠ .var i),
        (do
          let k ← x.toK ctx e
          let cls ← x.cl.node ctx.length k
          if cls == .irr then do skip x.rm n e; pure (.irr, .irr)
          else match v with
            | .var _ | .sort | .all .. => do skip x.rm n e; pure (.irr, .irr)
            | .ref i => return (.const (← x.refAt i) cls, cls)
            | .recur i =>
              match x.recur i with
              | some r => pure (.const r cls, cls)
              | none => throw "recursive reference outside its block"
            | .nat i => return (.natLit (Ix.Kernel.Reader.natural (← x.blobAt i)), cls)
            | .str i => do
              let some s := String.fromUTF8? (← x.blobAt i) | throw "string literal is not valid UTF-8"
              pure (.strLit s, cls)
            | .prj t f w => do
              let s ← x.refAt t
              let (vt, _) ← readTerm x caseOf n ctx w
              pure (.proj s f vt cls, cls)
            | .app .. => do
              let (hd, args) ← ixSpine n e
              let (ht, _) ← readTerm x caseOf n ctx hd
              let mut ats : Array Term := #[]
              for a in args do ats := ats.push (← readTerm x caseOf n ctx a).1
              let (h', pre) := termSpine ht
              let all := pre ++ ats
              match h' with
              | .const r _ =>
                match caseOf r with
                | some k =>
                  if all.size ≥ k.arity then return (caseApp n h' k all cls, cls)
                  else pure (foldApp h' all cls, cls)
                | none => pure (foldApp h' all cls, cls)
              | _ => pure (foldApp h' all cls, cls)
            | .lam ty b => do
              let m ← nextBinder
              let kt ← x.toK ctx ty
              let pc ← x.cl.type ctx.length kt
              let ps ← readSkel x n ty
              let (bt, bc) ← readTerm x caseOf n (⟨.fvar ctx.length kt, pc⟩ :: ctx) b
              let fvs ← freeVars n 1 bt
              pure (.lam { mode := m.input, cls := pc, skel := ps, noLeaf := x.noLeafType ty } m.result bc
                fvs.toArray bt, cls)
            | .letE m ty w b => do
              let kt ← x.toK ctx ty
              let dc ← x.cl.type ctx.length kt
              skip x.rm n ty
              let (vt, _) ← readTerm x caseOf n ctx w
              let (bt, bc) ← readTerm x caseOf n (⟨.fvar ctx.length kt, dc⟩ :: ctx) b
              pure (.letE m dc vt bt, bc)
            | .share i => do
              let some ent := x.c.sharing[i]? | throw "sharing reference out of range"
              enterShare x.rm i (readTerm x caseOf n ctx ent) : RM (Term × Cls)).run c1 = .ok (res, c') →
        (do
          let k ← ({ x with cl := cl₂ } : RCx).toK ctx e
          let cls ← ({ x with cl := cl₂ } : RCx).cl.node ctx.length k
          if cls == .irr then do skip ({ x with cl := cl₂ } : RCx).rm n e; pure (.irr, .irr)
          else match v with
            | .var _ | .sort | .all .. => do skip ({ x with cl := cl₂ } : RCx).rm n e; pure (.irr, .irr)
            | .ref i => return (.const (← ({ x with cl := cl₂ } : RCx).refAt i) cls, cls)
            | .recur i =>
              match ({ x with cl := cl₂ } : RCx).recur i with
              | some r => pure (.const r cls, cls)
              | none => throw "recursive reference outside its block"
            | .nat i => return (.natLit (Ix.Kernel.Reader.natural (← ({ x with cl := cl₂ } : RCx).blobAt i)), cls)
            | .str i => do
              let some s := String.fromUTF8? (← ({ x with cl := cl₂ } : RCx).blobAt i) | throw "string literal is not valid UTF-8"
              pure (.strLit s, cls)
            | .prj t f w => do
              let s ← ({ x with cl := cl₂ } : RCx).refAt t
              let (vt, _) ← readTerm { x with cl := cl₂ } caseOf n ctx w
              pure (.proj s f vt cls, cls)
            | .app .. => do
              let (hd, args) ← ixSpine n e
              let (ht, _) ← readTerm { x with cl := cl₂ } caseOf n ctx hd
              let mut ats : Array Term := #[]
              for a in args do ats := ats.push (← readTerm { x with cl := cl₂ } caseOf n ctx a).1
              let (h', pre) := termSpine ht
              let all := pre ++ ats
              match h' with
              | .const r _ =>
                match caseOf r with
                | some k =>
                  if all.size ≥ k.arity then return (caseApp n h' k all cls, cls)
                  else pure (foldApp h' all cls, cls)
                | none => pure (foldApp h' all cls, cls)
              | _ => pure (foldApp h' all cls, cls)
            | .lam ty b => do
              let m ← nextBinder
              let kt ← ({ x with cl := cl₂ } : RCx).toK ctx ty
              let pc ← ({ x with cl := cl₂ } : RCx).cl.type ctx.length kt
              let ps ← readSkel { x with cl := cl₂ } n ty
              let (bt, bc) ← readTerm { x with cl := cl₂ } caseOf n (⟨.fvar ctx.length kt, pc⟩ :: ctx) b
              let fvs ← freeVars n 1 bt
              pure (.lam { mode := m.input, cls := pc, skel := ps, noLeaf := ({ x with cl := cl₂ } : RCx).noLeafType ty } m.result bc
                fvs.toArray bt, cls)
            | .letE m ty w b => do
              let kt ← ({ x with cl := cl₂ } : RCx).toK ctx ty
              let dc ← ({ x with cl := cl₂ } : RCx).cl.type ctx.length kt
              skip ({ x with cl := cl₂ } : RCx).rm n ty
              let (vt, _) ← readTerm { x with cl := cl₂ } caseOf n ctx w
              let (bt, bc) ← readTerm { x with cl := cl₂ } caseOf n (⟨.fvar ctx.length kt, dc⟩ :: ctx) b
              pure (.letE m dc vt bt, bc)
            | .share i => do
              let some ent := ({ x with cl := cl₂ } : RCx).c.sharing[i]? | throw "sharing reference out of range"
              enterShare ({ x with cl := cl₂ } : RCx).rm i (readTerm { x with cl := cl₂ } caseOf n ctx ent) : RM (Term × Cls)).run c1 = .ok (res, c') := by
      intro _ hbody
      obtain ⟨k, c2, hk, h2⟩ := cb_RM_bind_elim hbody
      obtain ⟨htk, rfl⟩ := cb_RM_lift_elim hk
      obtain ⟨hwk, hwkD⟩ := toK_Ok hDom hmr hctx htk
      obtain ⟨cls, c3, hcl, h3⟩ := cb_RM_bind_elim h2
      obtain ⟨hcl1, rfl⟩ := cb_RM_lift_elim hcl
      have hcl2 : cl₂.node ctx.length k = .ok cls := href.node ctx.length k cls hwk hwkD hcl1
      refine cb_RM_bind_ok (cb_RM_lift_ok htk) (cb_RM_bind_ok (cb_RM_lift_ok hcl2) ?_)
      cases hEqIrr : (cls == .irr) with
      | true =>
        simp only [hEqIrr, ↓reduceIte] at h3 ⊢; exact h3
      | false =>
        simp only [hEqIrr, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        cases v with
        | var _ | sort | all _ _ | ref _ | recur _ | nat _ | str _ => exact h3
        | prj t f w =>
          obtain ⟨s, c4, hs, h4⟩ := cb_RM_bind_elim h3
          obtain ⟨⟨vt, vc⟩, c5, hvt, h5⟩ := cb_RM_bind_elim h4
          exact cb_RM_bind_ok hs
            (cb_RM_bind_ok (readTerm_withCl hDom caseOf hmr href n ctx w c4 (vt, vc) c5 hctx hvt) h5)
        | app _ _ =>
          obtain ⟨⟨hd, args⟩, c4, hsp, h4⟩ := cb_RM_bind_elim h3
          obtain ⟨⟨ht, hc⟩, c5, hht, h5⟩ := cb_RM_bind_elim h4
          obtain ⟨ats, c6, hats, h6⟩ := cb_RM_bind_elim h5
          have hloop2 :
              (forIn (m := RM) args #[] (fun a acc => do
                let p ← readTerm { x with cl := cl₂ } caseOf n ctx a
                pure (ForInStep.yield (acc.push p.1)))).run c5 = .ok (ats, c6) := by
            rw [← Array.forIn_toList] at hats ⊢
            exact (forIn_rm_congr (fun _ => True) args.toList _ _
              (fun a _ b cc step cc' _ hs0 => by
                obtain ⟨p, cc1, hp, hpure⟩ := cb_RM_bind_elim hs0
                exact ⟨cb_RM_bind_ok (readTerm_withCl hDom caseOf hmr href n ctx a cc p cc1 hctx hp) hpure,
                  by cases step <;> trivial⟩)
              #[] c5 ats c6 trivial hats).1
          exact cb_RM_bind_ok hsp
            (cb_RM_bind_ok (readTerm_withCl hDom caseOf hmr href n ctx hd c4 (ht, hc) c5 hctx hht)
              (cb_RM_bind_ok hloop2 h6))
        | lam ty b =>
          obtain ⟨m, c4, hm, h4⟩ := cb_RM_bind_elim h3
          obtain ⟨kt, c5, hkt, h5⟩ := cb_RM_bind_elim h4
          obtain ⟨hktEq, rfl⟩ := cb_RM_lift_elim hkt
          obtain ⟨hwkt, hwktD⟩ := toK_Ok hDom hmr hctx hktEq
          obtain ⟨pc, c6, hpc, h6⟩ := cb_RM_bind_elim h5
          obtain ⟨hpcEq, rfl⟩ := cb_RM_lift_elim hpc
          have hpc2 : cl₂.type ctx.length kt = .ok pc := href.type ctx.length kt pc hwkt hwktD hpcEq
          obtain ⟨ps, c7, hps, h7⟩ := cb_RM_bind_elim h6
          obtain ⟨⟨bt, bc⟩, c8, hbt, h8⟩ := cb_RM_bind_elim h7
          exact cb_RM_bind_ok hm
            (cb_RM_bind_ok (cb_RM_lift_ok hktEq)
              (cb_RM_bind_ok (cb_RM_lift_ok hpc2)
                (cb_RM_bind_ok (by rw [readSkel_withCl]; exact hps)
                  (cb_RM_bind_ok
                    (readTerm_withCl hDom caseOf hmr href n _ b c7 (bt, bc) c8 (CtxOk.cons hDom hctx hwkt hwktD) hbt)
                    h8))))
        | letE m ty w b =>
          obtain ⟨kt, c4, hkt, h4⟩ := cb_RM_bind_elim h3
          obtain ⟨hktEq, rfl⟩ := cb_RM_lift_elim hkt
          obtain ⟨hwkt, hwktD⟩ := toK_Ok hDom hmr hctx hktEq
          obtain ⟨dc, c5, hdc, h5⟩ := cb_RM_bind_elim h4
          obtain ⟨hdcEq, rfl⟩ := cb_RM_lift_elim hdc
          have hdc2 : cl₂.type ctx.length kt = .ok dc := href.type ctx.length kt dc hwkt hwktD hdcEq
          obtain ⟨_, c6, hsk, h6⟩ := cb_RM_bind_elim h5
          obtain ⟨⟨vt, vc⟩, c7, hvt, h7⟩ := cb_RM_bind_elim h6
          obtain ⟨⟨bt, bc⟩, c8, hbt, h8⟩ := cb_RM_bind_elim h7
          exact cb_RM_bind_ok (cb_RM_lift_ok hktEq)
            (cb_RM_bind_ok (cb_RM_lift_ok hdc2)
              (cb_RM_bind_ok hsk
                (cb_RM_bind_ok (readTerm_withCl hDom caseOf hmr href n ctx w c6 (vt, vc) c7 hctx hvt)
                  (cb_RM_bind_ok
                    (readTerm_withCl hDom caseOf hmr href n _ b c7 (bt, bc) c8 (CtxOk.cons hDom hctx hwkt hwktD) hbt)
                    h8))))
        | share i =>
          dsimp only at h3 ⊢
          cases hsh : x.c.sharing[i]? with
          | none => rw [hsh] at h3; exact h3
          | some ent =>
            rw [hsh] at h3
            exact enterShare_congr
              (fun c₀ r₀ c₁ h0 => readTerm_withCl hDom caseOf hmr href n ctx ent c₀ r₀ c₁ hctx h0) h3
    cases v with
    | var i => exact h1
    | sort | all _ _ | ref _ | recur _ | nat _ | str _ | prj _ _ _ | app _ _ | lam _ _ | letE _ _ _ _ | share _ =>
      exact hNonVar (fun i h => by cases h) h1

private theorem readIface_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier} (hmr : MrOk Dom x.mr)
    (href : ClassifierRefinesOn Dom x.cl cl₂) {fuel : Nat} {ty : Ixon.Expr}
    {c c' : Cursor} {res : Array Param × ResultMode × Cls × Skel}
    (h : (readIface x fuel ty).run c = .ok (res, c')) :
    (readIface { x with cl := cl₂ } fuel ty).run c = .ok (res, c') := by
  unfold readIface at h ⊢
  obtain ⟨⟨alls, cod, codSkel⟩, c1, hfa, h1⟩ := cb_RM_bind_elim h
  obtain ⟨⟨ctx, ps⟩, c2, hop, h2⟩ := cb_RM_bind_elim h1
  obtain ⟨hopEq, rfl⟩ := cb_RM_lift_elim hop
  obtain ⟨hop2, hctx⟩ := openParams_withCl hDom hmr href hopEq
  obtain ⟨_, c3, hfor, h3⟩ := cb_RM_bind_elim h2
  obtain ⟨k, c4, hk, h4⟩ := cb_RM_bind_elim h3
  obtain ⟨hkEq, rfl⟩ := cb_RM_lift_elim hk
  obtain ⟨hwk, hwkD⟩ := toK_Ok hDom hmr hctx hkEq
  obtain ⟨rc, c5, hrc, h5⟩ := cb_RM_bind_elim h4
  obtain ⟨hrcEq, rfl⟩ := cb_RM_lift_elim hrc
  have hrc2 : cl₂.type ctx.length k = .ok rc := href.type ctx.length k rc hwk hwkD hrcEq
  exact cb_RM_bind_ok
    (readForalls_withCl_same x cl₂ fuel ty (fun e c0 b0 c1 h0 => by rwa [readSkel_withCl x cl₂ fuel e]) hfa)
    (cb_RM_bind_ok (cb_RM_lift_ok hop2)
      (cb_RM_bind_ok hfor
        (cb_RM_bind_ok (cb_RM_lift_ok hkEq)
          (cb_RM_bind_ok (cb_RM_lift_ok hrc2) h5))))

private theorem ifaceAt_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier} (hmr : MrOk Dom x.mr)
    (href : ClassifierRefinesOn Dom x.cl cl₂) {ty : Ixon.Expr} {key : BlockKey}
    {res : Array Param × ResultMode × Cls × Skel}
    (h : ifaceAt x ty key = .ok res) :
    ifaceAt { x with cl := cl₂ } ty key = .ok res := by
  unfold ifaceAt at h ⊢
  cases hr : (inBlock x.rm key (readIface x readFuel ty)).run {} with
  | error _ => rw [hr] at h; cases h
  | ok p =>
    rw [hr] at h
    have hr2 := inBlock_congr (fun c0 r0 c1 h0 => readIface_withCl hDom hmr href h0) hr
    rw [hr2]; exact h

private theorem bodyClass_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier} (hmr : MrOk Dom x.mr)
    (href : ClassifierRefinesOn Dom x.cl cl₂) {ctx : List Local} {e : Ixon.Expr} {c : Cls}
    (hctx : CtxOk Dom ctx) (h : bodyClass x ctx e = .ok c) :
    bodyClass { x with cl := cl₂ } ctx e = .ok c := by
  unfold bodyClass at h ⊢
  obtain ⟨v, hv, h1⟩ := cb_Except_bind_elim h
  refine cb_Except_bind_ok hv ?_
  cases v with
  | var i => exact h1
  | _ =>
    obtain ⟨k, hk, h2⟩ := cb_Except_bind_elim h1
    obtain ⟨hwk, hwkD⟩ := toK_Ok hDom hmr hctx hk
    exact cb_Except_bind_ok hk (href.node ctx.length k c hwk hwkD h2)

private theorem readBody_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier} (hmr : MrOk Dom x.mr)
    (href : ClassifierRefinesOn Dom x.cl cl₂) {caseOf : Ref → Option CaseInfo} {fuel : Nat}
    {bodies : Bool} {ty val : Ixon.Expr} {tyKey valKey : BlockKey} {d : RunDef}
    (h : readBody x caseOf fuel bodies ty val tyKey valKey = .ok d) :
    readBody { x with cl := cl₂ } caseOf fuel bodies ty val tyKey valKey = .ok d := by
  unfold readBody at h ⊢
  obtain ⟨⟨⟨alls, cod, codSkel⟩, c1⟩, hfa, h1⟩ := cb_Except_bind_elim h
  obtain ⟨⟨⟨lams, body, ctx, params, bodyT, bodyC?⟩, c2⟩, hlam, h2⟩ := cb_Except_bind_elim h1
  have hfa2 : (inBlock x.rm tyKey (readForalls { x with cl := cl₂ } fuel ty (readSkel { x with cl := cl₂ } fuel))).run {} =
      .ok ((alls, cod, codSkel), c1) :=
    inBlock_congr (fun c0 r0 c' h0 => readForalls_withCl_same x cl₂ fuel ty
      (fun e cc bb cc' he => by rwa [readSkel_withCl x cl₂ fuel e]) h0) hfa
  have hlamAux :
      (inBlock x.rm valKey (readLamNodes { x with cl := cl₂ } fuel val fun lams body => do
        let (ctx, params) ← openParams { x with cl := cl₂ } lams
        if bodies then
          let (bt, bc) ← readTerm { x with cl := cl₂ } caseOf fuel ctx body
          pure (ctx, params, bt, some bc)
        else do
          skip x.rm fuel body
          pure (ctx, params, Term.irr, none))).run {} =
        .ok ((lams, body, ctx, params, bodyT, bodyC?), c2) ∧
      CtxOk Dom ctx := by
    refine inBlock_congr_inv
      (Q := fun r : List TeleBinder × Ixon.Expr × List Local × Array Param × Term × Option Cls => CtxOk Dom r.2.2.1)
      (fun c0 res0 c'0 h0 => ?_) hlam
    unfold readLamNodes at h0 ⊢
    refine readTele_withCl_inv
      (Q := fun r : List TeleBinder × Ixon.Expr × List Local × Array Param × Term × Option Cls => CtxOk Dom r.2.2.1)
      x cl₂ true
      (k₁ := fun lams body => do
        let __r ← (do
          let (ctx, params) ← openParams x lams
          if bodies then
            let (bt, bc) ← readTerm x caseOf fuel ctx body
            pure (ctx, params, bt, some bc)
          else do
            skip x.rm fuel body
            pure (ctx, params, Term.irr, none))
        pure (lams, body, __r))
      (k₂ := fun lams body => do
        let __r ← (do
          let (ctx, params) ← openParams { x with cl := cl₂ } lams
          if bodies then
            let (bt, bc) ← readTerm { x with cl := cl₂ } caseOf fuel ctx body
            pure (ctx, params, bt, some bc)
          else do
            skip x.rm fuel body
            pure (ctx, params, Term.irr, none))
        pure (lams, body, __r))
      (fun bs b0 cc rr cc' hk0 => ?_) fuel [] val c0 res0 c'0 h0
    obtain ⟨r0, cc1, hr0, hpure0⟩ := cb_RM_bind_elim hk0
    obtain ⟨rfl, rfl⟩ := cb_RM_pure_elim hpure0
    obtain ⟨⟨ctx0, ps0⟩, cc2, hop, hk1⟩ := cb_RM_bind_elim hr0
    obtain ⟨hopEq, rfl⟩ := cb_RM_lift_elim hop
    obtain ⟨hop2, hctx0⟩ := openParams_withCl hDom hmr href hopEq
    cases bodies with
    | true =>
      obtain ⟨⟨bt0, bc0⟩, cc3, hbt, hk2⟩ := cb_RM_bind_elim hk1
      obtain ⟨rfl, rfl⟩ := cb_RM_pure_elim hk2
      exact ⟨cb_RM_bind_ok
        (cb_RM_bind_ok (cb_RM_lift_ok hop2)
          (cb_RM_bind_ok (readTerm_withCl hDom caseOf hmr href fuel ctx0 b0 cc2 (bt0, bc0) cc3 hctx0 hbt) rfl))
        rfl, hctx0⟩
    | false =>
      obtain ⟨_, cc3, hsk, hk2⟩ := cb_RM_bind_elim hk1
      obtain ⟨rfl, rfl⟩ := cb_RM_pure_elim hk2
      exact ⟨cb_RM_bind_ok
        (cb_RM_bind_ok (cb_RM_lift_ok hop2) (cb_RM_bind_ok hsk rfl))
        rfl, hctx0⟩
  obtain ⟨hlam2, hctx⟩ := hlamAux
  refine cb_Except_bind_ok hfa2 (cb_Except_bind_ok hlam2 ?_)
  obtain ⟨_, hta, h3⟩ := cb_Except_bind_elim h2
  refine cb_Except_bind_ok hta ?_
  by_cases hle : lams.length ≤ alls.length
  · simp only [hle, ↓reduceIte] at h3 ⊢
    obtain ⟨rest, hdrop, h4⟩ := cb_Except_bind_elim h3
    obtain ⟨kt, hkt, h5⟩ := cb_Except_bind_elim h4
    obtain ⟨rc, hrc, h6⟩ := cb_Except_bind_elim h5
    obtain ⟨hwkt, hwktD⟩ := toK_Ok hDom hmr hctx hkt
    have hrc2 : cl₂.type ctx.length kt = .ok rc := href.type ctx.length kt rc hwkt hwktD hrc
    exact cb_Except_bind_ok hdrop (cb_Except_bind_ok hkt (cb_Except_bind_ok hrc2 h6))
  · simp only [hle, ↓reduceIte] at h3 ⊢
    cases bodyC? with
    | some bc => exact h3
    | none =>
      obtain ⟨bc, hbc, h4⟩ := cb_Except_bind_elim h3
      exact cb_Except_bind_ok (bodyClass_withCl hDom hmr href hctx hbc) h4

private theorem readCtorFields_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {x : RCx} {cl₂ : Classifier} (hmr : MrOk Dom x.mr)
    (href : ClassifierRefinesOn Dom x.cl cl₂) {member ci nP nF : Nat} {ty : Ixon.Expr}
    {key : BlockKey} {fs : Array Field}
    (h : readCtorFields x member ci nP nF ty key = .ok fs) :
    readCtorFields { x with cl := cl₂ } member ci nP nF ty key = .ok fs := by
  unfold readCtorFields at h ⊢
  obtain ⟨⟨⟨alls, cod, sk⟩, c1⟩, hfa, h1⟩ := cb_Except_bind_elim h
  have hfa2 : (inBlock x.rm key (readForalls { x with cl := cl₂ } readFuel ty (readSkel { x with cl := cl₂ } readFuel))).run {} =
      .ok ((alls, cod, sk), c1) :=
    inBlock_congr (fun c0 r0 c' h0 => readForalls_withCl_same x cl₂ readFuel ty
      (fun e cc bb cc' he => by rwa [readSkel_withCl x cl₂ readFuel e]) h0) hfa
  refine cb_Except_bind_ok hfa2 ?_
  by_cases hlen : (alls.length == nP + nF) = true
  · simp only [hlen, ↓reduceIte] at h1 ⊢
    obtain ⟨res, hloop, hpure⟩ := cb_Except_bind_elim h1
    refine cb_Except_bind_ok ?_ hpure
    exact (forIn_except_congr (fun s : List Local × Array Field => CtxOk Dom s.1)
      alls.zipIdx _ _
      (fun ⟨⟨m, sk0, dom⟩, i⟩ _ ⟨c0, out0⟩ step hc0 hs0 => by
        obtain ⟨k, hk, hs1⟩ := cb_Except_bind_elim hs0
        obtain ⟨pc, hpc, hs2⟩ := cb_Except_bind_elim hs1
        obtain ⟨hwk, hwkD⟩ := toK_Ok hDom hmr hc0 hk
        have hpc2 : cl₂.type c0.length k = .ok pc := href.type c0.length k pc hwk hwkD hpc
        refine ⟨cb_Except_bind_ok hk (cb_Except_bind_ok hpc2 hs2), ?_⟩
        by_cases hres : (m.result == .shared) = true
        · simp only [hres, ↓reduceIte] at hs2
          by_cases hlt : i < nP
          · simp only [hlt, ↓reduceIte] at hs2
            by_cases hin : (m.input == .many) = true
            · simp only [hin, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hs2
              subst hs2; exact CtxOk.cons hDom hc0 hwk hwkD
            · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hs2
              obtain ⟨_, hth, _⟩ := cb_Except_bind_elim hs2; cases hth
          · simp only [hlt, ↓reduceIte] at hs2
            by_cases hin : (m.input == .many || m.input == .erased) = true
            · simp only [hin, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hs2
              subst hs2; exact CtxOk.cons hDom hc0 hwk hwkD
            · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hs2
              obtain ⟨_, hth, _⟩ := cb_Except_bind_elim hs2; cases hth
        · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hs2
          obtain ⟨_, hth, _⟩ := cb_Except_bind_elim hs2; cases hth)
      ([], #[]) res CtxOk.nil hloop).1
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, hth, _⟩ := cb_Except_bind_elim h1; cases hth

private theorem caseModes_withCl (x : RCx) (cl₂ : Classifier) (k : CaseInfo)
    (ty val : Ixon.Expr) (tyKey valKey : BlockKey) :
    caseModes { x with cl := cl₂ } k ty val tyKey valKey = caseModes x k ty val tyKey valKey := by
  unfold caseModes
  have hteleEq : ∀ {β : Type} (lam : Bool) (kf : List TeleBinder → Ixon.Expr → RM β)
      (n : Nat) (acc : List TeleBinder) (e : Ixon.Expr),
      readTele { x with cl := cl₂ } lam kf n acc e = readTele x lam kf n acc e := by
    intro β lam kf n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro acc e
      unfold readTele
      simp only [readSkel_withCl x cl₂ n, ih]
  have h1 : readForalls { x with cl := cl₂ } readFuel ty (readSkel { x with cl := cl₂ } readFuel) =
      readForalls x readFuel ty (readSkel x readFuel) := by
    unfold readForalls
    simp only [readSkel_withCl x cl₂ readFuel]
    exact hteleEq false _ readFuel [] ty
  have h2 : readLamNodes { x with cl := cl₂ } readFuel val (fun _ body => skip x.rm readFuel body) =
      readLamNodes x readFuel val (fun _ body => skip x.rm readFuel body) := by
    unfold readLamNodes
    exact hteleEq true _ readFuel [] val
  simp only [h1, h2]

private theorem readDef_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {s : Subject} (hSubj : SubjectDom s Dom) {cl₁ cl₂ : Classifier}
    (href : ClassifierRefinesOn Dom cl₁ cl₂) {rt : Array (Ref × RunDef)} {bodies : Bool}
    {r : Ref} {d : RunDef}
    (h : (Reading.make s).readDef cl₁ rt bodies r = .ok d) :
    (Reading.make s).readDef cl₂ rt bodies r = .ok d := by
  let rd := Reading.make s
  change rd.readDef cl₁ rt bodies r = .ok d at h
  change rd.readDef cl₂ rt bodies r = .ok d
  unfold Reading.readDef at h ⊢
  have hBodyPart : ∀ (h1 :
      (do
        if let some (_, d) := rt.find? (·.1 == r) then return d
        let x ← rd.rcx cl₁ r
        let caseOf := caseShape rd.s rt 16
        match r with
        | .ctor b i ci => do
          let .muts ms := x.c.info | throw "a constructor outside a block"
          let some (.indc ind) := ms[i]? | throw "a constructor of no inductive"
          let some ctor := ind.ctors[ci]? | throw "constructor index out of range"
          let fields ← readCtorFields x i ci ind.params.toNat ctor.fields.toNat ctor.typ
            (rootKey (rootBase x.c i + 1 + ci))
          pure (.ctor (.member b i) ci ind.params.toNat fields)
        | .member _ i => do
          let base := rootBase x.c i
          if let some info := caseOf r then
            let some (_, d) := definitionAt? rd.s r | throw "a case shape that is no definition"
            caseModes x info d.typ d.value (rootKey base) (rootKey (base + 1))
            return .caseDef info
          let member : Option Ixon.MutConst := match x.c.info with
            | .muts ms => ms[i]?
            | .defn d => some (.defn d)
            | .recr rr => some (.recr rr)
            | _ => none
          match x.c.info, member with
          | .axio a, _ =>
            if isExtern rd.s r then externAt x a.typ (rootKey 0) else stuckAt x a.typ (rootKey 0)
          | .quot q, _ => stuckAt x q.typ (rootKey 0)
          | _, some (.indc ind) =>
            pure (.ind ((List.range ind.ctors.size).toArray.map fun ci => Ix.Kernel.ConstRef.ctor r.block i ci))
          | _, some (.recr rr) => stuckAt x rr.typ (rootKey base)
          | _, some (.defn d) =>
            let runnable := d.kind == .defn && d.safety == .safe
            if isExtern rd.s r then externAt x d.typ (rootKey base)
            else if runnable then readBody x (caseOrTree rd.s rt 16) readFuel bodies d.typ d.value (rootKey base) (rootKey (base + 1))
            else stuckDefAt x d (rootKey base)
          | _, _ => throw "no constant at this reference" : Except String RunDef) = .ok d),
      (do
        if let some (_, d) := rt.find? (·.1 == r) then return d
        let x ← rd.rcx cl₂ r
        let caseOf := caseShape rd.s rt 16
        match r with
        | .ctor b i ci => do
          let .muts ms := x.c.info | throw "a constructor outside a block"
          let some (.indc ind) := ms[i]? | throw "a constructor of no inductive"
          let some ctor := ind.ctors[ci]? | throw "constructor index out of range"
          let fields ← readCtorFields x i ci ind.params.toNat ctor.fields.toNat ctor.typ
            (rootKey (rootBase x.c i + 1 + ci))
          pure (.ctor (.member b i) ci ind.params.toNat fields)
        | .member _ i => do
          let base := rootBase x.c i
          if let some info := caseOf r then
            let some (_, d) := definitionAt? rd.s r | throw "a case shape that is no definition"
            caseModes x info d.typ d.value (rootKey base) (rootKey (base + 1))
            return .caseDef info
          let member : Option Ixon.MutConst := match x.c.info with
            | .muts ms => ms[i]?
            | .defn d => some (.defn d)
            | .recr rr => some (.recr rr)
            | _ => none
          match x.c.info, member with
          | .axio a, _ =>
            if isExtern rd.s r then externAt x a.typ (rootKey 0) else stuckAt x a.typ (rootKey 0)
          | .quot q, _ => stuckAt x q.typ (rootKey 0)
          | _, some (.indc ind) =>
            pure (.ind ((List.range ind.ctors.size).toArray.map fun ci => Ix.Kernel.ConstRef.ctor r.block i ci))
          | _, some (.recr rr) => stuckAt x rr.typ (rootKey base)
          | _, some (.defn d) =>
            let runnable := d.kind == .defn && d.safety == .safe
            if isExtern rd.s r then externAt x d.typ (rootKey base)
            else if runnable then readBody x (caseOrTree rd.s rt 16) readFuel bodies d.typ d.value (rootKey base) (rootKey (base + 1))
            else stuckDefAt x d (rootKey base)
          | _, _ => throw "no constant at this reference" : Except String RunDef) = .ok d := by
    intro h1
    cases hrt : rt.find? (·.1 == r) with
    | some q => rw [hrt] at h1; exact h1
    | none =>
      rw [hrt] at h1; dsimp only at h1 ⊢
      obtain ⟨x, hx, h2⟩ := cb_Except_bind_elim h1
      obtain ⟨hx2, hxcl, hmr⟩ := rcx_withCl_eq hSubj (cl₂ := cl₂) hx
      have href' : ClassifierRefinesOn Dom x.cl cl₂ := hxcl ▸ href
      refine cb_Except_bind_ok hx2 ?_
      cases r with
      | ctor b i ci =>
        cases hinfo : x.c.info with
        | muts ms =>
          rw [hinfo] at h2; dsimp only at h2 ⊢
          cases hm : ms[i]? with
          | some mc =>
            cases mc with
            | indc ind =>
              rw [hm] at h2; dsimp only at h2 ⊢
              cases hct : ind.ctors[ci]? with
              | some ctor =>
                rw [hct] at h2; dsimp only at h2 ⊢
                obtain ⟨fs, hfs, h3⟩ := cb_Except_bind_elim h2
                exact cb_Except_bind_ok (readCtorFields_withCl hDom hmr href' hfs) h3
              | none => rw [hct] at h2; cases h2
            | _ => rw [hm] at h2; cases h2
          | none => rw [hm] at h2; cases h2
        | _ => rw [hinfo] at h2; cases h2
      | member blk i =>
        cases hcs : caseShape rd.s rt 16 (.member blk i) with
        | some info =>
          rw [hcs] at h2; dsimp only at h2 ⊢
          cases hdef : definitionAt? rd.s (.member blk i) with
          | none => rw [hdef] at h2; cases h2
          | some pair =>
            rcases pair with ⟨_, dd⟩
            rw [hdef] at h2; dsimp only at h2 ⊢
            rw [caseModes_withCl x cl₂]; exact h2
        | none =>
          rw [hcs] at h2; dsimp only at h2 ⊢
          cases hinfo : x.c.info with
          | axio a =>
            rw [hinfo] at h2; dsimp only at h2 ⊢
            by_cases hex : isExtern rd.s (.member blk i) = true
            · simp only [hex, ↓reduceIte] at h2 ⊢
              unfold externAt at h2 ⊢
              obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
              exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
            · simp only [hex, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
              unfold stuckAt at h2 ⊢
              obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
              exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
          | quot q =>
            rw [hinfo] at h2; dsimp only at h2 ⊢
            unfold stuckAt at h2 ⊢
            obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
            exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
          | defn dd =>
            rw [hinfo] at h2; dsimp only at h2 ⊢
            by_cases hex : isExtern rd.s (.member blk i) = true
            · simp only [hex, ↓reduceIte] at h2 ⊢
              unfold externAt at h2 ⊢
              obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
              exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
            · simp only [hex, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
              by_cases hrun : (dd.kind == .defn && dd.safety == .safe) = true
              · simp only [hrun, ↓reduceIte] at h2 ⊢
                exact readBody_withCl hDom hmr href' h2
              · simp only [hrun, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                unfold stuckDefAt at h2 ⊢
                by_cases ha : (dd.asserts == {}) = true
                · simp only [ha, ↓reduceIte] at h2 ⊢
                  unfold stuckAt at h2 ⊢
                  obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
                  exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
                · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
          | recr rr =>
            rw [hinfo] at h2; dsimp only at h2 ⊢
            unfold stuckAt at h2 ⊢
            obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
            exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
          | muts ms =>
            rw [hinfo] at h2; dsimp only at h2 ⊢
            cases hm : ms[i]? with
            | none => rw [hm] at h2; cases h2
            | some mc =>
              rw [hm] at h2
              cases mc with
              | indc ind => exact h2
              | recr rr =>
                unfold stuckAt at h2 ⊢
                obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
                exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
              | defn dd =>
                by_cases hex : isExtern rd.s (.member blk i) = true
                · simp only [hex, ↓reduceIte] at h2 ⊢
                  unfold externAt at h2 ⊢
                  obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
                  exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
                · simp only [hex, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                  by_cases hrun : (dd.kind == .defn && dd.safety == .safe) = true
                  · simp only [hrun, ↓reduceIte] at h2 ⊢
                    exact readBody_withCl hDom hmr href' h2
                  · simp only [hrun, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                    unfold stuckDefAt at h2 ⊢
                    by_cases ha : (dd.asserts == {}) = true
                    · simp only [ha, ↓reduceIte] at h2 ⊢
                      unfold stuckAt at h2 ⊢
                      obtain ⟨ifc, hifc, h3⟩ := cb_Except_bind_elim h2
                      exact cb_Except_bind_ok (ifaceAt_withCl hDom hmr href' hifc) h3
                    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
          | _ => rw [hinfo] at h2; cases h2
  cases hrole : roleOf? rd.s r with
  | none => rw [hrole] at h; exact hBodyPart h
  | some role =>
    rw [hrole] at h
    cases hst : rd.s.store r.block with
    | none => rw [hst] at h; cases h
    | some c =>
      rw [hst] at h
      obtain ⟨b, hb, h1⟩ := cb_Except_bind_elim h
      refine cb_Except_bind_ok hb ?_
      cases b with
      | false => cases h1
      | true =>
        cases hprim : primOf rd.s role with
        | some p => rw [hprim] at h1; exact h1
        | none => rw [hprim] at h1; exact hBodyPart h1

private theorem readAndLeft_withCl {x : RCx} {cl₂ : Classifier}
    {r₁ r₂ : Ixon.Expr → RM (Array (Ref × RunDef))}
    (hr : ∀ e c a c', (r₁ e).run c = .ok (a, c') → (r₂ e).run c = .ok (a, c')) :
    ∀ n f c a c',
      (readAndLeft x r₁ n f).run c = .ok (a, c') →
      (readAndLeft { x with cl := cl₂ } r₂ n f).run c = .ok (a, c')
  | 0, _, _, _, _, h => by cases h
  | n + 1, f, c, a, c', h => by
    unfold readAndLeft at h ⊢
    obtain ⟨v, c1, hv, h1⟩ := cb_RM_bind_elim h
    refine cb_RM_bind_ok hv ?_
    cases v with
    | app _ arg => exact hr arg c1 a c' h1
    | share i =>
      dsimp only at h1 ⊢
      cases hsh : x.c.sharing[i]? with
      | none => rw [hsh] at h1; cases h1
      | some ent =>
        rw [hsh] at h1
        exact enterShare_congr (fun c0 a0 c'0 h0 => readAndLeft_withCl hr n ent c0 a0 c'0 h0) h1
    | _ => cases h1

private theorem readEquation_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {s : Subject} (hSubj : SubjectDom s Dom) {cl₁ cl₂ : Classifier} {x : RCx}
    {eqRef andRef : Option Ref} {targets : Array (Ref × RunDef)}
    (hxcl : x.cl = cl₁) (hmr : MrOk Dom x.mr) (href : ClassifierRefinesOn Dom cl₁ cl₂) :
    ∀ n ctx e c res c', CtxOk Dom ctx →
      (readEquation (Reading.make s) cl₁ x eqRef andRef targets n ctx e).run c = .ok (res, c') →
      (readEquation (Reading.make s) cl₂ { x with cl := cl₂ } eqRef andRef targets n ctx e).run c = .ok (res, c')
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, ctx, e, c, res, c', hctx, h => by
    let rd := Reading.make s
    change (readEquation rd cl₁ x eqRef andRef targets (n + 1) ctx e).run c = .ok (res, c') at h
    change (readEquation rd cl₂ { x with cl := cl₂ } eqRef andRef targets (n + 1) ctx e).run c = .ok (res, c')
    unfold readEquation at h ⊢
    obtain ⟨v, c1, hv, h1⟩ := cb_RM_bind_elim h
    refine cb_RM_bind_ok hv ?_
    cases v with
    | all ty b =>
      dsimp only at h1 ⊢
      obtain ⟨m, c2, hm, h2⟩ := cb_RM_bind_elim h1
      refine cb_RM_bind_ok hm ?_
      by_cases hdef : m.isDefault = true
      · simp only [hdef, ↓reduceIte] at h2 ⊢
        obtain ⟨k, c4, hk, h4⟩ := cb_RM_bind_elim h2
        obtain ⟨hkEq, rfl⟩ := cb_RM_lift_elim hk
        obtain ⟨hwk, hwkD⟩ := toK_Ok hDom hmr hctx hkEq
        obtain ⟨pc, c5, hpc, h5⟩ := cb_RM_bind_elim h4
        obtain ⟨hpcEq, rfl⟩ := cb_RM_lift_elim hpc
        have hpc2 : cl₂.type ctx.length k = .ok pc := href.type ctx.length k pc hwk hwkD hpcEq
        obtain ⟨_, c6, hsk, h6⟩ := cb_RM_bind_elim h5
        exact cb_RM_bind_ok (cb_RM_lift_ok hkEq)
          (cb_RM_bind_ok (cb_RM_lift_ok hpc2)
            (cb_RM_bind_ok hsk
              (readEquation_withCl hDom hSubj hxcl hmr href n _ b c6 res c' (CtxOk.cons hDom hctx hwk hwkD) h6)))
      · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨_, _, hth, _⟩ := cb_RM_bind_elim h2; cases hth
    | share i =>
      dsimp only at h1 ⊢
      cases hsh : x.c.sharing[i]? with
      | none => rw [hsh] at h1; cases h1
      | some ent =>
        rw [hsh] at h1
        exact enterShare_congr
          (fun c0 r0 c'0 h0 => readEquation_withCl hDom hSubj hxcl hmr href n ctx ent c0 r0 c'0 hctx h0) h1
    | app fArg lastArg =>
      dsimp only at h1 ⊢
      obtain ⟨⟨hd, args⟩, c2, hsp, h2⟩ := cb_RM_bind_elim h1
      refine cb_RM_bind_ok hsp ?_
      by_cases hand : (ctx.isEmpty && (headRefOf rd.s x.owner x.c hd).isSome && (headRefOf rd.s x.owner x.c hd == andRef) && (args.size == 2)) = true
      · simp only [hand, ↓reduceIte] at h2 ⊢
        obtain ⟨a, c3, ha, h3⟩ := cb_RM_bind_elim h2
        obtain ⟨b, c4, hb, h4⟩ := cb_RM_bind_elim h3
        have ha2 := readAndLeft_withCl (cl₂ := cl₂)
          (fun e0 cc aa cc' h0 => readEquation_withCl hDom hSubj hxcl hmr href n [] e0 cc aa cc' CtxOk.nil h0)
          n fArg c2 a c3 ha
        have hb2 := readEquation_withCl hDom hSubj hxcl hmr href n [] lastArg c3 b c4 CtxOk.nil hb
        exact cb_RM_bind_ok ha2 (cb_RM_bind_ok hb2 h4)
      · simp only [hand, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        by_cases heqChk : ((headRefOf rd.s x.owner x.c hd).isSome && (headRefOf rd.s x.owner x.c hd == eqRef) && (args.size == 3)) = true
        · simp only [heqChk, ↓reduceIte] at h2 ⊢
          obtain ⟨⟨lh, largs⟩, c4, hlsp, h4⟩ := cb_RM_bind_elim h2
          refine cb_RM_bind_ok hlsp ?_
          cases hhead : headRefOf rd.s x.owner x.c lh with
          | none => rw [hhead] at h4; cases h4
          | some f =>
            rw [hhead] at h4; dsimp only at h4 ⊢
            by_cases hlen : (largs.size == ctx.length) = true
            · simp only [hlen, ↓reduceIte] at h4 ⊢
              obtain ⟨_, c6, hfor, h6⟩ := cb_RM_bind_elim h4
              obtain ⟨tyK, c7, htyK, h7⟩ := cb_RM_bind_elim h6
              obtain ⟨htyKEq, rfl⟩ := cb_RM_lift_elim htyK
              obtain ⟨hwtyK, hwtyKD⟩ := toK_Ok hDom hmr hctx htyKEq
              obtain ⟨rc, c8, hrc, h8⟩ := cb_RM_bind_elim h7
              obtain ⟨hrcEq, rfl⟩ := cb_RM_lift_elim hrc
              have hrc2 : cl₂.type ctx.length tyK = .ok rc := href.type ctx.length tyK rc hwtyK hwtyKD hrcEq
              obtain ⟨_, c9, hsk, h9⟩ := cb_RM_bind_elim h8
              obtain ⟨⟨rhs, rc0⟩, c10, hrhs, h10⟩ := cb_RM_bind_elim h9
              have href' : ClassifierRefinesOn Dom x.cl cl₂ := hxcl ▸ href
              have hrhs2 := readTerm_withCl hDom (caseOrTree rd.s targets 16) hmr href' n ctx lastArg c9 (rhs, rc0) c10 hctx hrhs
              refine cb_RM_bind_ok hfor
                (cb_RM_bind_ok (cb_RM_lift_ok htyKEq)
                  (cb_RM_bind_ok (cb_RM_lift_ok hrc2)
                    (cb_RM_bind_ok hsk
                      (cb_RM_bind_ok hrhs2 ?_))))
              cases hdef : definitionAt? rd.s f with
              | none => rw [hdef] at h10; cases h10
              | some pdef =>
                rcases pdef with ⟨fc, fd⟩
                rw [hdef] at h10; dsimp only at h10 ⊢
                by_cases hsafe : (fd.kind == .defn && fd.safety == .safe) = true
                · simp only [hsafe, ↓reduceIte] at h10 ⊢
                  obtain ⟨fx, c12, hfx, h12⟩ := cb_RM_bind_elim h10
                  obtain ⟨hfxEq, rfl⟩ := cb_RM_lift_elim hfx
                  obtain ⟨hfx2, _, _⟩ := rcx_withCl_eq hSubj (cl₂ := cl₂) hfxEq
                  obtain ⟨⟨⟨alls, cod, codSkel⟩, c13⟩, c14, hfa, h14⟩ := cb_RM_bind_elim h12
                  obtain ⟨hfaEq, rfl⟩ := cb_RM_lift_elim hfa
                  have hfa2 := inBlock_congr
                    (fun c0 r0 c'0 h0 => readForalls_withCl_same fx cl₂ readFuel fd.typ
                      (k₂ := readSkel { fx with cl := cl₂ } readFuel)
                      (fun e0 cc bb cc' he => by rwa [readSkel_withCl fx cl₂ readFuel e0]) h0) hfaEq
                  exact cb_RM_bind_ok (cb_RM_lift_ok hfx2)
                    (cb_RM_bind_ok (cb_RM_lift_ok hfa2) h14)
                · simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at h10
                  obtain ⟨_, _, hth, _⟩ := cb_RM_bind_elim h10; cases hth
            · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h4
              obtain ⟨_, _, hth, _⟩ := cb_RM_bind_elim h4; cases hth
        · simp only [heqChk, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨_, _, hth, _⟩ := cb_RM_bind_elim h2; cases hth
    | _ => cases h1

private theorem runTable_withCl {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {s : Subject} (hSubj : SubjectDom s Dom) {cl₁ cl₂ : Classifier}
    (href : ClassifierRefinesOn Dom cl₁ cl₂) {rt : Array (Ref × RunDef)}
    (h : (Reading.make s).runTable cl₁ = .ok rt) :
    (Reading.make s).runTable cl₂ = .ok rt := by
  let rd := Reading.make s
  change rd.runTable cl₁ = .ok rt at h
  change rd.runTable cl₂ = .ok rt
  unfold Reading.runTable at h ⊢
  by_cases hemp : rd.s.runTable.isEmpty = true
  · simp only [hemp, ↓reduceIte] at h ⊢; exact h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨entries, hloop, hpost⟩ := cb_Except_bind_elim h
    refine cb_Except_bind_ok ?_ hpost
    exact (forIn_except_congr (fun _ => True) rd.s.runTable _ _ (fun a _ acc step _ hs0 => by
      cases hres : Ix.Kernel.Reader.resolve rd.s.store a with
      | none => rw [hres] at hs0; cases hs0
      | some r =>
        rw [hres] at hs0; dsimp only at hs0 ⊢
        cases hdef : definitionAt? rd.s r with
        | none => rw [hdef] at hs0; cases hs0
        | some pdef =>
          rcases pdef with ⟨c, d⟩
          rw [hdef] at hs0; dsimp only at hs0 ⊢
          by_cases hthm : (d.kind == .thm) = true
          · simp only [hthm, ↓reduceIte] at hs0 ⊢
            obtain ⟨x, hx, hs2⟩ := cb_Except_bind_elim hs0
            obtain ⟨hx2, hxcl, hmr⟩ := rcx_withCl_eq hSubj (cl₂ := cl₂) hx
            obtain ⟨es, hes, hs3⟩ := cb_Except_bind_elim hs2
            have hes2 : ∀ (b0 : Nat),
                ((inBlock x.rm (rootKey b0)
                  (readEquation rd cl₁ x (roleRef? rd.s .eq) (roleRef? rd.s .and)
                    (runTableTargets rd) readFuel [] d.typ)).run {}).map (·.1) = .ok es →
                ((inBlock x.rm (rootKey b0)
                  (readEquation rd cl₂ { x with cl := cl₂ } (roleRef? rd.s .eq) (roleRef? rd.s .and)
                    (runTableTargets rd) readFuel [] d.typ)).run {}).map (·.1) = .ok es := by
              intro b0 hes0
              cases hr : (inBlock x.rm (rootKey b0)
                  (readEquation rd cl₁ x (roleRef? rd.s .eq) (roleRef? rd.s .and)
                    (runTableTargets rd) readFuel [] d.typ)).run {} with
              | error _ => rw [hr] at hes0; cases hes0
              | ok p =>
                rw [hr] at hes0
                have hr2 := inBlock_congr
                  (fun c0 r0 c'0 h0 => readEquation_withCl hDom hSubj hxcl hmr href readFuel [] d.typ c0 r0 c'0 CtxOk.nil h0) hr
                rw [hr2]; exact hes0
            exact ⟨cb_Except_bind_ok hx2 (cb_Except_bind_ok (hes2 _ hes) hs3), by cases step <;> trivial⟩
          · simp only [hthm, Bool.false_eq_true, ↓reduceIte] at hs0
            obtain ⟨_, hth, _⟩ := cb_Except_bind_elim hs0; cases hth)
      #[] entries trivial hloop).1

private theorem ctorFieldModes_withCl (rd : Reading) (cl₁ cl₂ : Classifier) (ind : Ref) (ci : Nat) :
    rd.ctorFieldModes cl₂ ind ci = rd.ctorFieldModes cl₁ ind ci := by
  unfold Reading.ctorFieldModes
  cases ind with
  | ctor _ _ _ => rfl
  | member blk i =>
    dsimp only
    cases inductiveAt? rd.s (.member blk i) with
    | none => rfl
    | some indV =>
      dsimp only
      cases indV.ctors[ci]? with
      | none => rfl
      | some ctor =>
        dsimp only
        unfold Reading.rcx
        simp only [Bind.bind, Except.bind, pure, Except.pure, Ix.Kernel.ConstRef.block]
        cases rd.s.store blk with
        | none => rfl
        | some c0 =>
          dsimp only
          cases recordModes c0 with
          | error _ => rfl
          | ok rm =>
            dsimp only
            let x : RCx := {
              rd := rd, cl := cl₁, owner := blk, c := c0, rm := rm,
              mr := mkMemberReaderZeta rd.cx c0 id
                (fun j => (recurOf blk c0 j).map rd.cx.memberKey),
              recur := recurOf blk c0
            }
            have hteleEq : ∀ {β : Type} (lam : Bool) (kf : List TeleBinder → Ixon.Expr → RM β)
                (n : Nat) (acc : List TeleBinder) (e : Ixon.Expr),
                readTele { x with cl := cl₂ } lam kf n acc e = readTele x lam kf n acc e := by
              intro β lam kf n
              induction n with
              | zero => intro _ _; rfl
              | succ n ih =>
                intro acc e
                unfold readTele
                simp only [readSkel_withCl x cl₂ n, ih]
            have hfa : readForalls { x with cl := cl₂ } readFuel ctor.typ (readSkel { x with cl := cl₂ } readFuel) =
                readForalls x readFuel ctor.typ (readSkel x readFuel) := by
              unfold readForalls
              simp only [readSkel_withCl x cl₂ readFuel]
              exact hteleEq false _ readFuel [] ctor.typ
            change ((inBlock rm _ (readForalls { x with cl := cl₂ } readFuel ctor.typ (readSkel { x with cl := cl₂ } readFuel))).run {}).bind _ =
              ((inBlock rm _ (readForalls x readFuel ctor.typ (readSkel x readFuel))).run {}).bind _
            rw [hfa]

private theorem recRules_withCl (rd : Reading) (cl₁ cl₂ : Classifier) (r : Ref) :
    rd.recRules cl₂ r = rd.recRules cl₁ r := by
  unfold Reading.recRules
  cases recursorAt? rd.s r with
  | none => rfl
  | some pr =>
    rcases pr with ⟨c, rr⟩
    dsimp only
    unfold Reading.rcx
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    cases rd.s.store r.block with
    | none => rfl
    | some c0 =>
      dsimp only
      cases recordModes c0 with
      | error _ => rfl
      | ok rm =>
        dsimp only
        let x : RCx := {
          rd := rd, cl := cl₁, owner := r.block, c := c0, rm := rm,
          mr := mkMemberReaderZeta rd.cx c0 id
            (fun j => (recurOf r.block c0 j).map rd.cx.memberKey),
          recur := recurOf r.block c0
        }
        have hteleEq : ∀ {β : Type} (lam : Bool) (kf : List TeleBinder → Ixon.Expr → RM β)
            (n : Nat) (acc : List TeleBinder) (e : Ixon.Expr),
            readTele { x with cl := cl₂ } lam kf n acc e = readTele x lam kf n acc e := by
          intro β lam kf n
          induction n with
          | zero => intro _ _; rfl
          | succ n ih =>
            intro acc e
            unfold readTele
            simp only [readSkel_withCl x cl₂ n, ih]
        have hfa : readForalls { x with cl := cl₂ } readFuel rr.typ (readSkel { x with cl := cl₂ } readFuel) =
            readForalls x readFuel rr.typ (readSkel x readFuel) := by
          unfold readForalls
          simp only [readSkel_withCl x cl₂ readFuel]
          exact hteleEq false _ readFuel [] rr.typ
        have hcfm : ∀ ind j, rd.ctorFieldModes cl₂ ind j = rd.ctorFieldModes cl₁ ind j :=
          fun ind j => ctorFieldModes_withCl rd cl₁ cl₂ ind j
        change ((inBlock rm _ (readForalls { x with cl := cl₂ } readFuel rr.typ (readSkel { x with cl := cl₂ } readFuel))).run {}).bind _ =
          ((inBlock rm _ (readForalls x readFuel rr.typ (readSkel x readFuel))).run {}).bind _
        rw [hfa]
        simp only [hcfm]

private theorem rawRecursors_withCl (rd : Reading) (cl₁ cl₂ : Classifier) (defs : Array (Ref × RunDef)) :
    rd.rawRecursors cl₂ defs = rd.rawRecursors cl₁ defs := by
  unfold Reading.rawRecursors
  have hrr : ∀ r, rd.recRules cl₂ r = rd.recRules cl₁ r := fun r => recRules_withCl rd cl₁ cl₂ r
  simp only [hrr]

/-- **Domain-localized classifier congruence for `readProg`**: if every record in `s` reads into
a closed domain `Dom`, and `cl₂` agrees with `cl₁` on all well-scoped queries in `Dom` where `cl₁`
succeeds, then `readProg s cl₁ = .ok P` implies `readProg s cl₂ = .ok P`. -/
theorem readProg_classifier_congr_on {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {s : Subject} (hSubj : SubjectDom s Dom) {cl₁ cl₂ : Classifier} {P : Prog}
    (href : ClassifierRefinesOn Dom cl₁ cl₂)
    (h : readProg s cl₁ = .ok P) :
    readProg s cl₂ = .ok P := by
  unfold readProg at h ⊢
  obtain ⟨_, hcomp, h1⟩ := cb_Except_bind_elim h
  obtain ⟨rt, hrt, h2⟩ := cb_Except_bind_elim h1
  obtain ⟨defs, hdefs, h3⟩ := cb_Except_bind_elim h2
  obtain ⟨_, hraw, h4⟩ := cb_Except_bind_elim h3
  have hrt2 := runTable_withCl hDom hSubj href hrt
  refine cb_Except_bind_ok hcomp
    (cb_Except_bind_ok hrt2
      (cb_Except_bind_ok ?_
        (cb_Except_bind_ok (by rw [rawRecursors_withCl (Reading.make s) cl₁ cl₂ defs]; exact hraw) h4)))
  rw [← Array.forIn_toList] at hdefs ⊢
  exact (forIn_except_congr (fun _ => True) (Reading.make s).closure.toList _ _
    (fun a _ acc step _ hs0 => by
      cases hst : s.store a with
      | none => rw [hst] at hs0; exact ⟨hs0, by cases step <;> trivial⟩
      | some c =>
        rw [hst] at hs0; dsimp only at hs0 ⊢
        obtain ⟨acc', hin, hpure⟩ := cb_Except_bind_elim hs0
        refine ⟨cb_Except_bind_ok ?_ hpure, by cases step <;> trivial⟩
        rw [← Array.forIn_toList] at hin ⊢
        exact (forIn_except_congr (fun _ => True) (refsOf a c).toList _ _
          (fun r _ ds stp _ hinner => by
            obtain ⟨d, hd, hp⟩ := cb_Except_bind_elim hinner
            exact ⟨cb_Except_bind_ok (readDef_withCl hDom hSubj href hd) hp, by cases stp <;> trivial⟩)
          acc acc' trivial hin).1)
    #[] defs trivial hdefs).1

/-- **Classifier congruence for `readProg`**: if `cl₂` agrees with `cl₁` on every well-scoped
query where `cl₁` succeeds, then any program read with `cl₁` is identically read with `cl₂`. -/
theorem readProg_classifier_congr {s : Subject} {cl₁ cl₂ : Classifier} {P : Prog}
    (href : ClassifierRefines cl₁ cl₂)
    (h : readProg s cl₁ = .ok P) :
    readProg s cl₂ = .ok P :=
  readProg_classifier_congr_on ClosedDom.univ (SubjectDom.univ s) href h

/-! ### Annotated Canonical Classifier (`canonClassifierA`) & `checkSound_canonA` -/

/-- Canonical type class over the annotated kernel rules (`IrrTypeA`, `ImmTA`, `LeafTA`),
covering unannotated Ixon expressions (including `letE`). -/
noncomputable def typeClassA (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (d : Nat) (T : KExpr) : Cls := by
  classical
  exact if IrrTypeA env d T then .irr else if ImmTA env sh d T then .imm
    else if LeafTA env sh d T then .leaf else .val

/-- Canonical node class over the annotated kernel rules (`InferA`, `IrrTypeA`, `ImmTA`, `LeafTA`). -/
noncomputable def nodeClassA (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (d : Nat) (e : KExpr) : Cls := by
  classical
  exact if ∃ T, InferA env d e T ∧ IrrTypeA env d T then .irr
    else if ∃ T, InferA env d e T ∧ ImmTA env sh d T then .imm
    else if ∃ T, InferA env d e T ∧ LeafTA env sh d T then .leaf
    else .val

/-- Annotated canonical classifier (`Rules.Annot` + `Rules.Red` + `Rules.Infer`). -/
noncomputable def canonClassifierA (env : Env .anon) (s : Subject) : Classifier :=
  let sh := ctorShapes (Reading.make s)
  { type := fun d T => .ok (typeClassA env sh d T),
    node := fun d e => .ok (nodeClassA env sh d e) }

/-- Subject read with the annotated canonical kernel-rule classifier. -/
def ReadsCanonA (env : Env .anon) (s : Subject) (P : Prog) : Prop :=
  readProg s (canonClassifierA env s) = .ok P

/-- Mode safety stated over the annotated canonical classifier (`ReadsCanonA`). -/
def ModeSafeCanonA (env : Env .anon) (s : Subject) : Prop :=
  (∃ P, ReadsCanonA env s P) ∧
  ∀ P, ReadsCanonA env s P → ∀ a ∈ s.seeds, ∀ r, SeedRef s a r →
    ∀ params res rc rs t, P.find? r = some (.body params res rc rs t) →
    ∀ ext, ExternOk P ext → ∀ h args, InputsOk P h params args →
    ∀ fuel k, runR P ext fuel r h args ≠ .violation k

/-- Completeness of the oracle's conservative fallbacks against the annotated kernel-rule
classes (`IrrTypeA`, `ImmTA`, `LeafTA`) on a domain `Dom`. The positive direction (`.irr`,
`.imm`, `.leaf`) is proved unconditionally in `oTypeClass_sound` / `oNodeClass_sound` from
`EnvWF env` alone. -/
structure OracleCompleteAOn (Dom : KExpr → Prop) (lim : OracleLimits) (env : Env .anon)
    (sh : Key .anon → Option (List CtorShape)) : Prop where
  type_not_irr : ∀ d T c, Expr.WScoped d T → Dom T →
    (oracleClassifier env sh lim).type d T = .ok c → c ≠ .irr → ¬ IrrTypeA env d T
  type_not_imm : ∀ d T c, Expr.WScoped d T → Dom T →
    (oracleClassifier env sh lim).type d T = .ok c → c = .leaf ∨ c = .val → ¬ ImmTA env sh d T
  type_not_leaf : ∀ d T, Expr.WScoped d T → Dom T →
    (oracleClassifier env sh lim).type d T = .ok .val → ¬ LeafTA env sh d T
  node_not_irr : ∀ d e c, Expr.WScoped d e → Dom e →
    (oracleClassifier env sh lim).node d e = .ok c → c ≠ .irr →
    ¬ ∃ T, InferA env d e T ∧ IrrTypeA env d T
  node_not_imm : ∀ d e c, Expr.WScoped d e → Dom e →
    (oracleClassifier env sh lim).node d e = .ok c → c = .leaf ∨ c = .val →
    ¬ ∃ T, InferA env d e T ∧ ImmTA env sh d T
  node_not_leaf : ∀ d e, Expr.WScoped d e → Dom e →
    (oracleClassifier env sh lim).node d e = .ok .val →
    ¬ ∃ T, InferA env d e T ∧ LeafTA env sh d T

/-- Global completeness of the oracle's conservative fallbacks against `canonClassifierA`. -/
abbrev OracleCompleteA (lim : OracleLimits) (env : Env .anon)
    (sh : Key .anon → Option (List CtorShape)) : Prop :=
  OracleCompleteAOn (fun _ => True) lim env sh

/-- Pointwise oracle-to-annotated-canonical agreement on types (`typeClassA`) over `Dom`. -/
theorem oracle_type_eq_canonA_on {Dom : KExpr → Prop} {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {lim : OracleLimits} (hcomp : OracleCompleteAOn Dom lim env sh)
    {d : Nat} {T : KExpr} {c : Cls} (hw : Expr.WScoped d T) (hdom : Dom T)
    (h : (oracleClassifier env sh lim).type d T = .ok c) :
    c = typeClassA env sh d T := by
  obtain ⟨hirr, himm, hleaf⟩ := oTypeClass_sound henv hsh lim hw h
  unfold typeClassA
  cases c with
  | irr => simp [hirr rfl]
  | imm =>
    have hni : ¬ IrrTypeA env d T := hcomp.type_not_irr d T .imm hw hdom h (by decide)
    simp [hni, himm rfl]
  | leaf =>
    have hni : ¬ IrrTypeA env d T := hcomp.type_not_irr d T .leaf hw hdom h (by decide)
    have hnm : ¬ ImmTA env sh d T := hcomp.type_not_imm d T .leaf hw hdom h (Or.inl rfl)
    simp [hni, hnm, hleaf rfl]
  | val =>
    have hni : ¬ IrrTypeA env d T := hcomp.type_not_irr d T .val hw hdom h (by decide)
    have hnm : ¬ ImmTA env sh d T := hcomp.type_not_imm d T .val hw hdom h (Or.inr rfl)
    have hnl : ¬ LeafTA env sh d T := hcomp.type_not_leaf d T hw hdom h
    simp [hni, hnm, hnl]

/-- Pointwise oracle-to-annotated-canonical agreement on types (`typeClassA`). -/
theorem oracle_type_eq_canonA {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {lim : OracleLimits} (hcomp : OracleCompleteA lim env sh)
    {d : Nat} {T : KExpr} {c : Cls} (hw : Expr.WScoped d T)
    (h : (oracleClassifier env sh lim).type d T = .ok c) :
    c = typeClassA env sh d T :=
  oracle_type_eq_canonA_on henv hsh hcomp hw trivial h

/-- Pointwise oracle-to-annotated-canonical agreement on terms (`nodeClassA`) over `Dom`. -/
theorem oracle_node_eq_canonA_on {Dom : KExpr → Prop} {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {lim : OracleLimits} (hcomp : OracleCompleteAOn Dom lim env sh)
    {d : Nat} {e : KExpr} {c : Cls} (hw : Expr.WScoped d e) (hdom : Dom e)
    (h : (oracleClassifier env sh lim).node d e = .ok c) :
    c = nodeClassA env sh d e := by
  obtain ⟨hirr, himm, hleaf⟩ := oNodeClass_sound henv hsh lim hw h
  unfold nodeClassA
  cases c with
  | irr => simp [hirr rfl]
  | imm =>
    have hni : ¬ ∃ T, InferA env d e T ∧ IrrTypeA env d T :=
      hcomp.node_not_irr d e .imm hw hdom h (by decide)
    simp [hni, himm rfl]
  | leaf =>
    have hni : ¬ ∃ T, InferA env d e T ∧ IrrTypeA env d T :=
      hcomp.node_not_irr d e .leaf hw hdom h (by decide)
    have hnm : ¬ ∃ T, InferA env d e T ∧ ImmTA env sh d T :=
      hcomp.node_not_imm d e .leaf hw hdom h (Or.inl rfl)
    simp [hni, hnm, hleaf rfl]
  | val =>
    have hni : ¬ ∃ T, InferA env d e T ∧ IrrTypeA env d T :=
      hcomp.node_not_irr d e .val hw hdom h (by decide)
    have hnm : ¬ ∃ T, InferA env d e T ∧ ImmTA env sh d T :=
      hcomp.node_not_imm d e .val hw hdom h (Or.inr rfl)
    have hnl : ¬ ∃ T, InferA env d e T ∧ LeafTA env sh d T :=
      hcomp.node_not_leaf d e hw hdom h
    simp [hni, hnm, hnl]

/-- Pointwise oracle-to-annotated-canonical agreement on terms (`nodeClassA`). -/
theorem oracle_node_eq_canonA {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {lim : OracleLimits} (hcomp : OracleCompleteA lim env sh)
    {d : Nat} {e : KExpr} {c : Cls} (hw : Expr.WScoped d e)
    (h : (oracleClassifier env sh lim).node d e = .ok c) :
    c = nodeClassA env sh d e :=
  oracle_node_eq_canonA_on henv hsh hcomp hw trivial h

/-- Domain-localized reading agreement into `ReadsCanonA`. -/
theorem reads_to_readsCanonA_on {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : OracleLimits} {env : Env .anon} {s : Subject} {P : Prog}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hcomp : OracleCompleteAOn Dom lim env (ctorShapes (Reading.make s)))
    (h : Reads lim env s P) :
    ReadsCanonA env s P := by
  have hsh := ctorShapes_WScoped (Reading.make s)
  refine readProg_classifier_congr_on hDom hSubj ⟨?_, ?_⟩ h
  · intro d T c hw hdom ht
    change Except.ok (typeClassA env (ctorShapes (Reading.make s)) d T) = Except.ok c
    rw [← oracle_type_eq_canonA_on henv hsh hcomp hw hdom ht]
  · intro d e c hw hdom hn
    change Except.ok (nodeClassA env (ctorShapes (Reading.make s)) d e) = Except.ok c
    rw [← oracle_node_eq_canonA_on henv hsh hcomp hw hdom hn]

/-- Reading agreement into `ReadsCanonA`: any program read by `oracleClassifier` is identically
read by `canonClassifierA`. -/
theorem reads_to_readsCanonA {lim : OracleLimits} {env : Env .anon} {s : Subject} {P : Prog}
    (henv : EnvWF env)
    (hcomp : OracleCompleteA lim env (ctorShapes (Reading.make s)))
    (h : Reads lim env s P) :
    ReadsCanonA env s P :=
  reads_to_readsCanonA_on ClosedDom.univ henv (SubjectDom.univ s) hcomp h

/-- Domain-localized mode-checker soundness w.r.t. the annotated canonical kernel rules
(`ModeSafeCanonA`). -/
theorem checkSound_canonA_on {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hcomp : OracleCompleteAOn Dom lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ModeSafeCanonA env s := by
  have hms := checkSound (fun _ _ => True) lim env s n fp trivial hchk
  obtain ⟨⟨P, hReads⟩, hSafe⟩ := hms
  have hCanon : ReadsCanonA env s P := reads_to_readsCanonA_on hDom henv hSubj hcomp hReads
  refine ⟨⟨P, hCanon⟩, fun P' hCanon' => ?_⟩
  have hEq : P' = P := by
    unfold ReadsCanonA at hCanon hCanon'
    rw [hCanon] at hCanon'
    exact Except.ok.inj hCanon'.symm
  subst hEq
  exact hSafe P' hReads

/-- **Mode-checker soundness w.r.t. the annotated canonical kernel rules (`ModeSafeCanonA`)**:
works for all Ixon programs (including those with `letE` binders), composing `checkSound`
with `reads_to_readsCanonA`. -/
theorem checkSound_canonA {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (henv : EnvWF env)
    (hcomp : OracleCompleteA lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ModeSafeCanonA env s :=
  checkSound_canonA_on ClosedDom.univ henv (SubjectDom.univ s) hcomp hchk

/-! ### Exact Bridge to `Statement.lean`'s `canonClassifier`, `ReadsCanon` & `ModeSafeCanon` -/

/-- Mode safety stated over `IxCK.Resource.Statement`'s canonical classifier (`ReadsCanon`). -/
def ModeSafeCanon (env : Env .anon) (s : Subject) : Prop :=
  (∃ P, ReadsCanon env s P) ∧
  ∀ P, ReadsCanon env s P → ∀ a ∈ s.seeds, ∀ r, SeedRef s a r →
    ∀ params res rc rs t, P.find? r = some (.body params res rc rs t) →
    ∀ ext, ExternOk P ext → ∀ h args, InputsOk P h params args →
    ∀ fuel k, runR P ext fuel r h args ≠ .violation k

/-- Concrete `annotateCore`-fixedness: running the `.verified` annotation pass at any fuel
on `e` returns `e` unchanged (satisfied by every `letE`-free, `pwWritten`, normalized-`.proj`
expression, unlike the over-broad `Rules.Annot` relation whose `pw` is unconstrained). -/
def AnnotCoreFixed (env : Env .anon) (d : Nat) (e : KExpr) : Prop :=
  ∀ fuel e', Ix.Kernel.annotateCore .verified env fuel d e = .ok e' → e' = e

theorem AnnotCoreFixed_sort (env : Env .anon) (d : Nat) (u : Level) :
    AnnotCoreFixed env d (.sort u) := by
  intro fuel e' h
  cases fuel with
  | zero => rw [Ix.Kernel.annotateCore_zero] at h; cases h
  | succ f =>
    rw [Ix.Kernel.annotateCore_succ] at h
    simp only [Ix.Kernel.annotateBody, pure, Except.pure, Except.ok.injEq] at h
    exact h.symm

theorem AnnotCoreFixed_const (env : Env .anon) (d : Nat) (n : Key .anon) (us : List Level) :
    AnnotCoreFixed env d (.const n us) := by
  intro fuel e' h
  cases fuel with
  | zero => rw [Ix.Kernel.annotateCore_zero] at h; cases h
  | succ f =>
    rw [Ix.Kernel.annotateCore_succ] at h
    simp only [Ix.Kernel.annotateBody, pure, Except.pure, Except.ok.injEq] at h
    exact h.symm

theorem AnnotCoreFixed_app {env : Env .anon} {d : Nat} {f a : KExpr}
    (hf : AnnotCoreFixed env d f) (ha : AnnotCoreFixed env d a) :
    AnnotCoreFixed env d (.app f a) := by
  intro fuel e' h
  cases fuel with
  | zero => rw [Ix.Kernel.annotateCore_zero] at h; cases h
  | succ n =>
    obtain ⟨f', a', hfa, haa, rfl, -⟩ := Ix.Kernel.annotateCore_app_inv h
    rw [hf n f' hfa, ha n a' haa]

/-- Domain-localized bridge between `oracleClassifier` and `Statement.lean`'s unannotated
`canonClassifier`. Because `Ix.Kernel.Rules.Infer` / `Rules.Red` have no `.letE` rule and
validate binder `pw` annotations directly, this bridge is parameterized by a domain `Dom`
(e.g., `letE`-free pre-annotated expressions or the expressions read from a subject `s`),
making it genuinely non-vacuous (witnessed below by `oracleCanonBridgeOn_sort_inhabited`
and `oracleCanonBridgeOn_empty_inhabited`). -/
structure OracleCanonBridgeOn (Dom : KExpr → Prop) (lim : OracleLimits) (env : Env .anon)
    (sh : Key .anon → Option (List CtorShape)) : Prop where
  irrA_to_irr : ∀ d T, Expr.WScoped d T → Dom T → IrrTypeA env d T → IrrType env d T
  immK_to_imm : ∀ d T, Expr.WScoped d T → Dom T → ¬ IrrType env d T →
    ImmTK env sh (fun d' A => ¬ IrrType env d' A) d T → ImmT env sh d T
  leafK_to_leaf : ∀ d T, Expr.WScoped d T → Dom T → ¬ IrrType env d T →
    LeafTK env sh (fun d' A => ¬ IrrType env d' A) d T → LeafT env sh d T
  inferA_to_infer : ∀ d e T, Expr.WScoped d e → Dom e → InferA env d e T → Infer env .full d e T
  oType_not_irr : (∃ I cs, sh I = some cs) →
    ∀ m d T st st',
    CSOK .verified env st → Expr.WScoped d T →
    (oIsIrrM (coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel) m d T).run st
      = .ok (false, st') → ¬ IrrType env d T
  type_not_irr : ∀ d T c, Expr.WScoped d T → Dom T →
    (oracleClassifier env sh lim).type d T = .ok c → c ≠ .irr → ¬ IrrType env d T
  type_not_imm : ∀ d T c, Expr.WScoped d T → Dom T →
    (oracleClassifier env sh lim).type d T = .ok c → c = .leaf ∨ c = .val → ¬ ImmT env sh d T
  type_not_leaf : ∀ d T, Expr.WScoped d T → Dom T →
    (oracleClassifier env sh lim).type d T = .ok .val → ¬ LeafT env sh d T
  node_not_irr : ∀ d e c, Expr.WScoped d e → Dom e →
    (oracleClassifier env sh lim).node d e = .ok c → c ≠ .irr →
    ¬ ∃ T, Infer env .full d e T ∧ IrrType env d T
  node_not_imm : ∀ d e c, Expr.WScoped d e → Dom e →
    (oracleClassifier env sh lim).node d e = .ok c → c = .leaf ∨ c = .val →
    ¬ ∃ T, Infer env .full d e T ∧ ImmT env sh d T
  node_not_leaf : ∀ d e, Expr.WScoped d e → Dom e →
    (oracleClassifier env sh lim).node d e = .ok .val →
    ¬ ∃ T, Infer env .full d e T ∧ LeafT env sh d T
  node_ty_dom : ∀ d e T, Expr.WScoped d e → Dom e → InferA env d e T → Dom T

/-- Pointwise oracle-to-canonical agreement on types (`Statement.lean`'s `typeClass`) over `Dom`. -/
theorem oracle_type_eq_canon_on {Dom : KExpr → Prop} {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {lim : OracleLimits} (hbr : OracleCanonBridgeOn Dom lim env sh)
    {d : Nat} {T : KExpr} {c : Cls} (hw : Expr.WScoped d T) (hdom : Dom T)
    (h : (oracleClassifier env sh lim).type d T = .ok c) :
    c = typeClass env sh d T := by
  have hrun : (oTypeClassM (coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel) sh lim.depth [] d T).run' {} = .ok c := h
  obtain ⟨st', hr⟩ := OracleM_run'_elim hrun
  obtain ⟨_, hirrA, himmK, hleafK⟩ :=
    oTypeClassM_soundK henv hsh (K := fun d' A => ¬ IrrType env d' A) lim.fuel hbr.oType_not_irr
      lim.depth [] d T {} st' c (CSOK.empty env) hw hr
  unfold typeClass
  cases c with
  | irr => simp [hbr.irrA_to_irr d T hw hdom (hirrA rfl)]
  | imm =>
    have hni : ¬ IrrType env d T := hbr.type_not_irr d T .imm hw hdom h (by decide)
    simp [hni, hbr.immK_to_imm d T hw hdom hni (himmK rfl)]
  | leaf =>
    have hni : ¬ IrrType env d T := hbr.type_not_irr d T .leaf hw hdom h (by decide)
    have hnm : ¬ ImmT env sh d T := hbr.type_not_imm d T .leaf hw hdom h (Or.inl rfl)
    simp [hni, hnm, hbr.leafK_to_leaf d T hw hdom hni (hleafK rfl)]
  | val =>
    have hni : ¬ IrrType env d T := hbr.type_not_irr d T .val hw hdom h (by decide)
    have hnm : ¬ ImmT env sh d T := hbr.type_not_imm d T .val hw hdom h (Or.inr rfl)
    have hnl : ¬ LeafT env sh d T := hbr.type_not_leaf d T hw hdom h
    simp [hni, hnm, hnl]

/-- Pointwise oracle-to-canonical agreement on terms (`Statement.lean`'s `nodeClass`) over `Dom`. -/
theorem oracle_node_eq_canon_on {Dom : KExpr → Prop} {env : Env .anon} (henv : EnvWF env)
    {sh : Key .anon → Option (List CtorShape)} (hsh : ShapesWScoped sh)
    {lim : OracleLimits} (hbr : OracleCanonBridgeOn Dom lim env sh)
    {d : Nat} {e : KExpr} {c : Cls} (hw : Expr.WScoped d e) (hdom : Dom e)
    (h : (oracleClassifier env sh lim).node d e = .ok c) :
    c = nodeClass env sh d e := by
  have hrun : (oNodeClassM (coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel) sh lim.depth d e).run' {} = .ok c := h
  obtain ⟨st', hr⟩ := OracleM_run'_elim hrun
  unfold oNodeClassM at hr
  obtain ⟨oT, st1, hinf, htc⟩ := OracleM_bind_elim hr
  obtain ⟨hs1, hTspec⟩ := oInferM_sound henv lim.fuel d (CSOK.empty env) hw hinf
  unfold nodeClass
  cases oT with
  | none =>
    obtain ⟨rfl, rfl⟩ := OracleM_pure_elim htc
    have hni : ¬ ∃ T, Infer env .full d e T ∧ IrrType env d T :=
      hbr.node_not_irr d e .val hw hdom h (by decide)
    have hnm : ¬ ∃ T, Infer env .full d e T ∧ ImmT env sh d T :=
      hbr.node_not_imm d e .val hw hdom h (Or.inr rfl)
    have hnl : ¬ ∃ T, Infer env .full d e T ∧ LeafT env sh d T :=
      hbr.node_not_leaf d e hw hdom h
    simp [hni, hnm, hnl]
  | some T =>
    obtain ⟨hwT, hinfA⟩ := hTspec T rfl
    have hdomT : Dom T := hbr.node_ty_dom d e T hw hdom hinfA
    have hinfC : Infer env .full d e T := hbr.inferA_to_infer d e T hw hdom hinfA
    obtain ⟨_, hirrA, himmK, hleafK⟩ :=
      oTypeClassM_soundK henv hsh (K := fun d' A => ¬ IrrType env d' A) lim.fuel hbr.oType_not_irr
        lim.depth [] d T st1 st' c hs1 hwT htc
    cases c with
    | irr =>
      have hex : ∃ T', Infer env .full d e T' ∧ IrrType env d T' :=
        ⟨T, hinfC, hbr.irrA_to_irr d T hwT hdomT (hirrA rfl)⟩
      simp [hex]
    | imm =>
      have hni : ¬ ∃ T', Infer env .full d e T' ∧ IrrType env d T' :=
        hbr.node_not_irr d e .imm hw hdom h (by decide)
      have hniT : ¬ IrrType env d T := fun hirrT => hni ⟨T, hinfC, hirrT⟩
      have hex : ∃ T', Infer env .full d e T' ∧ ImmT env sh d T' :=
        ⟨T, hinfC, hbr.immK_to_imm d T hwT hdomT hniT (himmK rfl)⟩
      simp [hni, hex]
    | leaf =>
      have hni : ¬ ∃ T', Infer env .full d e T' ∧ IrrType env d T' :=
        hbr.node_not_irr d e .leaf hw hdom h (by decide)
      have hniT : ¬ IrrType env d T := fun hirrT => hni ⟨T, hinfC, hirrT⟩
      have hnm : ¬ ∃ T', Infer env .full d e T' ∧ ImmT env sh d T' :=
        hbr.node_not_imm d e .leaf hw hdom h (Or.inl rfl)
      have hex : ∃ T', Infer env .full d e T' ∧ LeafT env sh d T' :=
        ⟨T, hinfC, hbr.leafK_to_leaf d T hwT hdomT hniT (hleafK rfl)⟩
      simp [hni, hnm, hex]
    | val =>
      have hni : ¬ ∃ T', Infer env .full d e T' ∧ IrrType env d T' :=
        hbr.node_not_irr d e .val hw hdom h (by decide)
      have hnm : ¬ ∃ T', Infer env .full d e T' ∧ ImmT env sh d T' :=
        hbr.node_not_imm d e .val hw hdom h (Or.inr rfl)
      have hnl : ¬ ∃ T', Infer env .full d e T' ∧ LeafT env sh d T' :=
        hbr.node_not_leaf d e hw hdom h
      simp [hni, hnm, hnl]

/-- **Oracle-to-canonical reading bridge (`Reads → ReadsCanon`)**: wherever the decidable
oracle reads a run program `P` on a subject in domain `Dom`, `Statement.lean`'s canonical
classifier `canonClassifier` reads the exact same program `P`. -/
theorem reads_to_readsCanon {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : OracleLimits} {env : Env .anon} {s : Subject} {P : Prog}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hbr : OracleCanonBridgeOn Dom lim env (ctorShapes (Reading.make s)))
    (h : Reads lim env s P) :
    ReadsCanon env s P := by
  have hsh := ctorShapes_WScoped (Reading.make s)
  refine readProg_classifier_congr_on hDom hSubj ⟨?_, ?_⟩ h
  · intro d T c hw hdom ht
    change Except.ok (typeClass env (ctorShapes (Reading.make s)) d T) = Except.ok c
    rw [← oracle_type_eq_canon_on henv hsh hbr hw hdom ht]
  · intro d e c hw hdom hn
    change Except.ok (nodeClass env (ctorShapes (Reading.make s)) d e) = Except.ok c
    rw [← oracle_node_eq_canon_on henv hsh hbr hw hdom hn]

/-- **Canonical mode-checker soundness (`checkSound_canon`)**: whenever `IxCK.Resource.check`
accepts a subject over a well-formed kernel environment `env` with `OracleCanonBridgeOn`, the
subject is `ModeSafeCanon` w.r.t. the kernel's canonical classes (`ReadsCanon`). -/
theorem checkSound_canon {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hbr : OracleCanonBridgeOn Dom lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ModeSafeCanon env s := by
  have hms := checkSound (fun _ _ => True) lim env s n fp trivial hchk
  obtain ⟨⟨P, hReads⟩, hSafe⟩ := hms
  have hCanon : ReadsCanon env s P := reads_to_readsCanon hDom henv hSubj hbr hReads
  refine ⟨⟨P, hCanon⟩, fun P' hCanon' => ?_⟩
  have hEq : P' = P := by
    unfold ReadsCanon at hCanon hCanon'
    rw [hCanon] at hCanon'
    exact Except.ok.inj hCanon'.symm
  subst hEq
  exact hSafe P' hReads

/-- End-to-end composition with the verified cached kernel fold `Ix.Kernel.Cached.checkDecls`:
any environment accepted by `checkDecls .verified` automatically supplies `EnvWF env`, giving
`ModeSafeCanon env s`. -/
theorem checkSound_canon_of_checkDecls (V : Type w) [Ix.Kernel.SetTheory V]
    {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {ev : Ix.Kernel.Evidences .anon} {ds : Array (Ix.Kernel.Declaration .anon)}
    {cfg : Ix.Kernel.Cached.FoldConfig}
    {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (hacc : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok env)
    (hSubj : SubjectDom s Dom)
    (hbr : OracleCanonBridgeOn Dom lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ModeSafeCanon env s :=
  checkSound_canon hDom (checkDecls_envWF V hacc) hSubj hbr hchk

/-- Canonical erasure soundness: any program read by `canonClassifier` that agrees with an
accepted oracle reading satisfies `RespectsErasure`. -/
theorem checkSound_canon_respectsErasure {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hbr : OracleCanonBridgeOn Dom lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ∀ P, ReadsCanon env s P → RespectsErasure s P := by
  obtain ⟨P0, hReads, _⟩ := check_sound_modeOk hchk
  have hCanon0 : ReadsCanon env s P0 := reads_to_readsCanon hDom henv hSubj hbr hReads
  intro P hCanon
  have hEq : P = P0 := by
    unfold ReadsCanon at hCanon hCanon0
    rw [hCanon0] at hCanon
    exact Except.ok.inj hCanon.symm
  subst hEq
  exact readsRespectErasure lim.oracle env s P hReads

/-! ### Concrete Non-Vacuity Witnesses for `OracleCompleteAOn` and `OracleCanonBridgeOn` -/

/-- The empty subject with no stored records and no seeds (for any role table `rt`). -/
def emptySubject (rt : Ix.Kernel.RoleTable) : Subject where
  table := rt
  store := fun _ => none
  seeds := []

/-- `emptySubject` trivially satisfies `SubjectDom (emptySubject rt) (fun _ => False)`. -/
theorem subjectDom_empty (rt : Ix.Kernel.RoleTable) : SubjectDom (emptySubject rt) (fun _ => False) := by
  intro r c _ _ hst _
  cases hst

/-- Non-vacuity of `OracleCanonBridgeOn` on `emptySubject` for any well-formed `env` and limits. -/
theorem oracleCanonBridgeOn_empty (rt : Ix.Kernel.RoleTable) (lim : OracleLimits) (env : Env .anon) :
    OracleCanonBridgeOn (fun _ => False) lim env (ctorShapes (Reading.make (emptySubject rt))) := by
  have hshEmpty : ∀ I, ctorShapes (Reading.make (emptySubject rt)) I = none := by
    intro I
    unfold ctorShapes Reading.make emptySubject
    simp only [Option.bind_eq_bind, Option.bind]
    cases keyAddress { table := rt, store := fun _ => none, seeds := [] } I with
    | none => rfl
    | some a =>
      simp only [Ix.Kernel.Reader.resolve]
      rfl
  exact {
    irrA_to_irr := fun _ _ _ h => False.elim h
    immK_to_imm := fun _ _ _ h => False.elim h
    leafK_to_leaf := fun _ _ _ h => False.elim h
    inferA_to_infer := fun _ _ _ _ h => False.elim h
    oType_not_irr := fun ⟨I, cs, hI⟩ => by rw [hshEmpty I] at hI; cases hI
    type_not_irr := fun _ _ _ _ h => False.elim h
    type_not_imm := fun _ _ _ _ h => False.elim h
    type_not_leaf := fun _ _ _ h => False.elim h
    node_not_irr := fun _ _ _ _ h => False.elim h
    node_not_imm := fun _ _ _ _ h => False.elim h
    node_not_leaf := fun _ _ _ h => False.elim h
    node_ty_dom := fun _ _ _ _ h => False.elim h
  }

/-- Pointwise evaluation of `oracleClassifier.type` on any sort `.sort u` at depth ≥ 1. -/
theorem oracle_type_sort (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (f dpt d : Nat) (u : Level) :
    (oracleClassifier env sh { fuel := f, depth := dpt + 1 }).type d (.sort u) = .ok .irr := rfl

/-- Pointwise evaluation of `oracleClassifier.node` on any sort `.sort u` at fuel ≥ 1, depth ≥ 1. -/
theorem oracle_node_sort (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (f dpt d : Nat) (u : Level) :
    (oracleClassifier env sh { fuel := f + 1, depth := dpt + 1 }).node d (.sort u) = .ok .irr := by
  have hmem : ∀ (e : KExpr), (∅ : Std.HashMap KExpr KExpr)[e]? = none :=
    fun _ => Std.HashMap.getElem?_emptyWithCapacity
  unfold oracleClassifier StateT.run' oNodeClassM oInferM oTypeClassM oWhnfM liftKernel coreKnotI
  dsimp only [Ix.Kernel.Cached.memoAnnotI, Ix.Kernel.Cached.memoEI, Ix.Kernel.Cached.annotateBodyI, Ix.Kernel.Cached.inferBodyI,
    Bind.bind, StateT.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
    get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.run]
  dsimp only [Ix.Kernel.Cached.annotateBodyI, Ix.Kernel.Cached.inferBodyI,
    Bind.bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, Functor.map, Except.map,
    get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]
  rw [hmem (.sort u)]
  dsimp only [Ix.Kernel.Cached.inferBodyI,
    Bind.bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, Functor.map, Except.map,
    get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]

/-- Concrete non-vacuity of `OracleCompleteAOn` on the non-empty family of all sorts
`fun e => ∃ u, e = .sort u`, for ANY environment `env` and constructor shapes `sh`. -/
theorem oracleCompleteAOn_sort_inhabited (env : Env .anon)
    (sh : Key .anon → Option (List CtorShape)) (f dpt : Nat) :
    OracleCompleteAOn (fun e => ∃ u, e = .sort u) { fuel := f + 1, depth := dpt + 1 } env sh := by
  refine {
    type_not_irr := fun d T c _ ⟨u, hu⟩ ht hne => by
      subst hu; rw [oracle_type_sort] at ht; injection ht with hc; exact absurd hc.symm hne
    type_not_imm := fun d T c _ ⟨u, hu⟩ ht hlv => by
      subst hu; rw [oracle_type_sort] at ht; injection ht with hc
      rcases hlv with rfl | rfl <;> cases hc
    type_not_leaf := fun d T _ ⟨u, hu⟩ ht => by
      subst hu; rw [oracle_type_sort] at ht; cases ht
    node_not_irr := fun d e c _ ⟨u, hu⟩ hn hne => by
      subst hu; rw [oracle_node_sort] at hn; injection hn with hc; exact absurd hc.symm hne
    node_not_imm := fun d e c _ ⟨u, hu⟩ hn hlv => by
      subst hu; rw [oracle_node_sort] at hn; injection hn with hc
      rcases hlv with rfl | rfl <;> cases hc
    node_not_leaf := fun d e _ ⟨u, hu⟩ hn => by
      subst hu; rw [oracle_node_sort] at hn; cases hn
  }

/-- Concrete non-vacuity of `OracleCanonBridgeOn` on the non-empty family of all sorts
`fun e => ∃ u, e = .sort u` (with `sh := fun _ => none`), for ANY environment `env`. -/
theorem oracleCanonBridgeOn_sort_inhabited (env : Env .anon) (f dpt : Nat) :
    OracleCanonBridgeOn (fun e => ∃ u, e = .sort u) { fuel := f + 1, depth := dpt + 1 }
      env (fun _ => none) := by
  have hSortAnnot : ∀ d u (e' : KExpr), Ix.Kernel.Rules.Annot d (.sort u) e' → e' = .sort u := by
    intro d u e' ha; cases ha; rfl
  refine {
    irrA_to_irr := fun d T _ ⟨u, hu⟩ _ => by subst hu; exact .sort .refl
    immK_to_imm := fun d T _ ⟨u, hu⟩ hni _ => by subst hu; exact False.elim (hni (.sort .refl))
    leafK_to_leaf := fun d T _ ⟨u, hu⟩ hni _ => by subst hu; exact False.elim (hni (.sort .refl))
    inferA_to_infer := fun d e T _ ⟨u, hu⟩ ⟨e', ha, hinf⟩ => by
      subst hu; rw [hSortAnnot d u e' ha] at hinf; exact hinf
    oType_not_irr := fun ⟨_, _, h⟩ => by cases h
    type_not_irr := fun d T c _ ⟨u, hu⟩ ht hne => by
      subst hu; rw [oracle_type_sort] at ht; injection ht with hc; exact absurd hc.symm hne
    type_not_imm := fun d T c _ ⟨u, hu⟩ ht hlv => by
      subst hu; rw [oracle_type_sort] at ht; injection ht with hc
      rcases hlv with rfl | rfl <;> cases hc
    type_not_leaf := fun d T _ ⟨u, hu⟩ ht => by
      subst hu; rw [oracle_type_sort] at ht; cases ht
    node_not_irr := fun d e c _ ⟨u, hu⟩ hn hne => by
      subst hu; rw [oracle_node_sort] at hn; injection hn with hc; exact absurd hc.symm hne
    node_not_imm := fun d e c _ ⟨u, hu⟩ hn hlv => by
      subst hu; rw [oracle_node_sort] at hn; injection hn with hc
      rcases hlv with rfl | rfl <;> cases hc
    node_not_leaf := fun d e _ ⟨u, hu⟩ hn => by
      subst hu; rw [oracle_node_sort] at hn; cases hn
    node_ty_dom := fun d e T _ ⟨u, hu⟩ ⟨e', ha, hinf⟩ => by
      subst hu; rw [hSortAnnot d u e' ha] at hinf; cases hinf; exact ⟨.succ u, rfl⟩
  }

/-! ## 4. Strengthened Mode Safety: Unmatched Arrow-Skeleton Seeds & Terminating-Run Invariants -/

/-- Behavioral admissibility at skeleton `sk` in input heap `h` under extern oracle `ext`:
strictly generalizes `ClosureAt` at arrow skeletons so seeds with unmatched arrow-skeleton
parameters remain non-vacuously covered. -/
def BehavioralAt (P : Prog) (ext : ExternOracle) (h : Heap) (sk : Skel) (a : Val) : Prop :=
  ∀ B, CtorFieldsOk P ext B { heap := h } a ∧
    FunOkAt P ext B { heap := h } sk false (fun _ => False) a

/-- **Unconditional non-vacuity of `BehavioralAt`**: for EVERY skeleton `sk` (including arrow
skeletons unmatched by any constant in `P`), `.imm (.bits w)` satisfies `BehavioralAt`. -/
theorem BehavioralAt_imm_bits (P : Prog) (ext : ExternOracle) (h : Heap) (sk : Skel) (w : Nat) :
    BehavioralAt P ext h sk (.imm (.bits w)) := by
  intro B
  refine ⟨?_, ?_⟩
  · intro l o r fs w' hreach
    cases hreach
  · cases B with
    | zero => rw [FunOkAt]; trivial
    | succ b =>
      rw [FunOkAt]
      rcases arrowParts sk with ⟨m_in, dom, res, cod⟩
      dsimp only
      intro B_call fuel st f a c Frame fRegs aRegs aOnce aFoot
        _ _ _ _ hloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      cases f with
      | ref _ _ _ => cases hloc
      | imm iv =>
        cases hloc
        have hStuck : ∀ (st0 : St) (b0 : Nat),
            (applyOneConformS P ext fuel (.imm (.bits w)) a c).run (st0, b0) = .error .outOfFuel ∨
            (applyOneConformS P ext fuel (.imm (.bits w)) a c).run (st0, b0) = .error .stuck := by
          intro st0 b0
          unfold applyOneConformS
          rw [MS_bind_run]
          cases fuel with
          | zero =>
            unfold applyOneS
            rw [MS_bind_run]
            cases b0 with
            | zero => left; rfl
            | succ b' => left; rfl
          | succ n =>
            unfold applyOneS
            rw [MS_bind_run]
            cases b0 with
            | zero => left; rfl
            | succ b' => right; rfl
        refine ⟨fun k hviol => ?_, fun rv st' B' hok => ?_⟩
        · rcases hStuck st B_call with h1 | h1 <;> (rw [h1] at hviol; cases hviol)
        · rcases hStuck st B_call with h1 | h1 <;> (rw [h1] at hok; cases hok)

/-- Extended per-argument admissibility generalizing `ArgOk` at arrow skeletons via
`BehavioralAt`. -/
def ArgOkExt (P : Prog) (ext : ExternOracle) (h : Heap) (p : Param) (a : Val) : Prop :=
  ValOk h a ∧
  (p.mode = .erased → a = .imm .irr) ∧
  (p.mode ≠ .erased →
    (p.cls = .irr → a = .imm .irr) ∧
    (p.cls = .imm → ∃ i, a = .imm i) ∧
    (p.cls = .leaf → ∃ loc cap o n, a = .ref loc cap [] ∧ h.objs[loc]? = some o ∧ o.cell = .num n) ∧
    (match p.skel with
      | .arrow .. => ClosureAt P h p.skel a ∨ BehavioralAt P ext h p.skel a
      | _ => DefaultPaps P h a))

/-- Extended input-heap admissibility generalizing `InputsOk` to unmatched arrow-skeleton seeds. -/
def InputsOkExt (P : Prog) (ext : ExternOracle) (h : Heap) (params : Array Param) (args : List Val) :
    Prop :=
  args.length = params.size ∧ HeapOk P h ∧
  (∀ (i : Nat) (p : Param) (a : Val), params[i]? = some p → args[i]? = some a → ArgOkExt P ext h p a) ∧
  (∀ (i : Nat) (p : Param) (a : Val), params[i]? = some p → args[i]? = some a → p.mode.isUnique = true →
    OwnTree P h a ∧
    ∀ (j : Nat) (b : Val) (l : Nat), j ≠ i → args[j]? = some b → OwnReach P h a l → ¬ Reach h b l)

/-- `InputsOkExt` strictly generalizes `Statement.InputsOk`. -/
theorem InputsOk_to_InputsOkExt {P : Prog} {ext : ExternOracle} {h : Heap}
    {params : Array Param} {args : List Val}
    (hinp : InputsOk P h params args) :
    InputsOkExt P ext h params args := by
  obtain ⟨hlen, hheap, harg, huniq⟩ := hinp
  refine ⟨hlen, hheap, fun i p a hp ha => ?_, huniq⟩
  obtain ⟨hval, her, hner⟩ := harg i p a hp ha
  refine ⟨hval, her, fun hne => ?_⟩
  obtain ⟨hirr, himm, hleaf, hsk⟩ := hner hne
  refine ⟨hirr, himm, hleaf, ?_⟩
  cases hskEq : p.skel with
  | arrow m d r c => rw [hskEq] at hsk; exact Or.inl hsk
  | data | unknown | dataApp _ _ => rw [hskEq] at hsk; exact hsk

/-- Non-vacuity witness for `ArgOkExt`: any non-erased `.val`-class parameter (including an
unmatched arrow-skeleton parameter of any mode) is inhabited by `.imm (.bits 0)` on the empty heap. -/
theorem ArgOkExt_arrow_inhabited (P : Prog) (ext : ExternOracle) (h : Heap) (p : Param)
    (hne : p.mode ≠ .erased) (hcls : p.cls = .val) (harr : ∃ m d r c, p.skel = .arrow m d r c) :
    ArgOkExt P ext h p (.imm (.bits 0)) := by
  obtain ⟨m, d, r, c, hsk⟩ := harr
  refine ⟨trivial, fun he => False.elim (hne he), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h0; rw [hcls] at h0; cases h0
  · intro h0; rw [hcls] at h0; cases h0
  · intro h0; rw [hcls] at h0; cases h0
  · rw [hsk]; exact Or.inr (BehavioralAt_imm_bits P ext h (.arrow m d r c) 0)

/-- Post-state and return-value invariants guaranteed for every terminating `runR` call. -/
def ResultOk (P : Prog) (res : ResultMode) (rc : Cls) (h h' : Heap) (v : Val) : Prop :=
  h.objs.size ≤ h'.objs.size ∧
  CapsOk h' ∧
  DeepLive h' v ∧
  AcyclicFrom h' v ∧
  DeepLeafUntainted h' v ∧
  ClsSafe h' rc v ∧
  NoOnceCell h' v ∧
  (res.isUnique = true ∧ rc = .val → OwnTreeFull P h' v)

/-- Adequacy corollary for terminating `enter` runs: if `enter` returns `.ok (v, st')`,
then `enterS` returns the exact same value and post-state at some finite budget `B`. -/
theorem enter_ok_to_enterS {P : Prog} {ext : ExternOracle} {fuel : Nat}
    {ps : Array Param} {res : ResultMode} {rc : Cls} {body : Term} {vs : List Val}
    {st st' : St} {v : Val}
    (hok : (enter P ext fuel ps res rc body vs).run st = .ok (v, st')) :
    ∃ B B', (enterS P ext fuel ps res rc body vs).run (st, B) = .ok (v, (st', B')) := by
  obtain ⟨B, hB⟩ := (eval_matches_evalS P ext fuel).2.2.2.1 ps res rc body vs st
  unfold MatchesFrom at hB
  rw [hok] at hB
  dsimp only at hB
  obtain ⟨b₀, _, hrun⟩ := hB
  exact ⟨B, b₀, by simpa using hrun 0⟩

/-- Translates `InputsOkExt` (plus `PapsFunOk`) into `StOk` and the per-argument invariants
required by `FullIH`. -/
theorem InputsOkExt_to_StOk_and_Args {P : Prog} {ext : ExternOracle} {B : Nat}
    {h : Heap} {params : Array Param} {args : List Val}
    (hinp : InputsOkExt P ext h params args)
    (hpaps : PapsFunOk P ext B) :
    let st : St := { heap := h }
    StOk P ext B st ∧
    args.length = params.size ∧
    (∀ (i : Nat) (p : Param) (a : Val), params[i]? = some p → args[i]? = some a →
      ValBaseOk st a ∧
      DeepOpenUnder st.heap st.regions [] a ∧
      NoOnceCell st.heap a ∧
      (p.mode = .erased → a = .imm .irr) ∧
      (p.mode ≠ .erased →
        ClsSafe st.heap p.cls a ∧
        CtorFieldsOk P ext B st a ∧
        FunOkAt P ext B st p.skel false (fun _ => False) a) ∧
      (p.mode.isUnique = true →
        OwnTreeFull P st.heap a ∧
        ∀ (j : Nat) (b : Val) (l : Nat), j ≠ i → args[j]? = some b →
          OwnReach P st.heap a l → ¬ Reach st.heap b l)) := by
  obtain ⟨hlen, hheap, hargOk, huniqOk⟩ := hinp
  let st : St := { heap := h }
  have hstOk : StOk P ext B st :=
    ⟨fun l o ho => (hheap l o ho).2.1, RegsOk_init h, by simp [st], by simp [st]⟩
  refine ⟨hstOk, hlen, fun i p a hp ha => ?_⟩
  obtain ⟨hvalOk, her, hner⟩ := hargOk i p a hp ha
  obtain ⟨_, hbase, hopen, hno, hinput⟩ := HeapOk_valOk_props hheap hvalOk
  refine ⟨hbase, hopen, hno, her, fun hne => ?_, fun hu => huniqOk i p a hp ha hu⟩
  obtain ⟨hirr, himm, hleaf, hskBody⟩ := hner hne
  have hcls : ClsSafe h p.cls a := by
    cases hc : p.cls with
    | irr => rw [hirr hc]; exact ClsSafe.irr h .irr
    | imm => obtain ⟨imm, rfl⟩ := himm hc; exact ClsSafe.of_clsOk ⟨imm, rfl⟩
    | leaf =>
      obtain ⟨loc, cap, o, n, rfl, ho, hnum⟩ := hleaf hc
      obtain ⟨_, o', ho', hcap'⟩ := hvalOk
      rw [ho] at ho'; cases ho'
      exact ClsSafe.of_clsOk ⟨loc, cap, o, n, rfl, ho, hnum, hcap'⟩
    | val => exact ClsSafe.of_clsOk trivial
  have hcfFun : CtorFieldsOk P ext B st a ∧ FunOkAt P ext B st p.skel false (fun _ => False) a := by
    cases hsk : p.skel with
    | arrow m d r c =>
      rw [hsk] at hskBody
      rcases hskBody with hclo | hbeh
      · obtain ⟨hfun, _, hcf⟩ := ClosureAt_to_FunOkAt hstOk hpaps hbase hclo
        exact ⟨hcf, hfun⟩
      · exact hbeh B
    | data =>
      rw [hsk] at hskBody
      obtain ⟨_, hfun, hcf⟩ := DefaultPaps_to_FunOkAt_and_CtorFieldsOk (sk := .data)
        hstOk hpaps hbase hinput hskBody rfl
      exact ⟨hcf, hfun⟩
    | unknown =>
      rw [hsk] at hskBody
      obtain ⟨_, hfun, hcf⟩ := DefaultPaps_to_FunOkAt_and_CtorFieldsOk (sk := .unknown)
        hstOk hpaps hbase hinput hskBody rfl
      exact ⟨hcf, hfun⟩
    | dataApp f g =>
      rw [hsk] at hskBody
      obtain ⟨_, hfun, hcf⟩ := DefaultPaps_to_FunOkAt_and_CtorFieldsOk (sk := .unknown)
        hstOk hpaps hbase hinput hskBody rfl
      exact ⟨hcf, (FunOkAt_nonArrow_eq_unknown (sk := .dataApp f g) rfl).mpr hfun⟩
  exact ⟨hcls, hcfFun.1, hcfFun.2⟩

/-- Strengthened safety property for a run program `P`:
1. covers extended inputs `InputsOkExt` (including unmatched arrow-skeleton seeds),
2. guarantees no violation at any finite fuel `fuel`, and
3. guarantees `ResultOk` (heap monotonicity, `CapsOk`, `ValBaseOk`, `ClsSafe`, `NoOnceCell`,
   and `OwnTreeFull` for unique `.val` results) on every terminating run. -/
def SafeStrong (P : Prog) : Prop :=
  ∀ r params res rc rs body, P.find? r = some (.body params res rc rs body) →
  ∀ ext, ExternOk P ext →
  ∀ h args, InputsOkExt P ext h params args →
  ∀ fuel,
    (∀ k, runR P ext fuel r h args ≠ .violation k) ∧
    (∀ v h', runR P ext fuel r h args = .value v h' → ResultOk P res rc h h' v)

/-- **Strengthened F4 (`ModeOk P → SafeStrong P`)**: proves both violation-freedom over
`InputsOkExt` (including unmatched arrow-skeleton seeds) and `ResultOk` for every terminating run. -/
theorem f4_strong : ∀ P, ModeOk P → SafeStrong P := by
  intro P hmode r params res rc rs body hfind ext hext h args hinp fuel
  have hlenF : (args.length != params.size) = false := by simp [hinp.1]
  have hBodyCall : ∀ B,
      (∀ k, (enterS P ext fuel params res rc body args).run ({ heap := h }, B) ≠ .error (.violation k)) ∧
      ∀ rv st' B',
        (enterS P ext fuel params res rc body args).run ({ heap := h }, B) = .ok (rv, (st', B')) →
        ResultOk P res rc h st'.heap rv := by
    intro B
    have hih := fullIH_all hmode hext B
    obtain ⟨hstOk, hlen, hargInfo⟩ := InputsOkExt_to_StOk_and_Args hinp (hih.1 B (Nat.le_refl B))
    let st : St := { heap := h }
    have hstatEmpty : ∀ l, StaticStrLoc st l → False := by
      intro l hss
      rcases hss with ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ <;> simp [st] at hm
    have hargsBody : ∀ (i : Nat) (p : Param) (v : Val), params[i]? = some p → args[i]? = some v →
        (p.mode ≠ .erased →
          ValBaseOk st v ∧
          DeepOpenUnder st.heap st.regions [] v ∧
          CtorFieldsOk P ext B st v ∧
          (p.mode.usage = .once →
            FunOkAt P ext B st p.skel false (fun _ => False) v ∧
            (∀ l, False → Reach st.heap v l ∧ ¬ False ∧ ¬ NumLoc st.heap l)) ∧
          (p.mode.usage ≠ .once →
            NoOnceCell st.heap v ∧ false = false ∧ (∀ l : Nat, ¬ False) ∧
            FunOkAt P ext B st p.skel false (fun _ => False) v) ∧
          (p.mode.isUnique = true →
            OwnTreeFull P st.heap v ∧
            (∀ l, OwnReach P st.heap v l → ¬ False) ∧
            (p.mode.isBorrowed = false → DeepOpenUnder st.heap st.regions [] v))) := by
      intro i p v hp hv hne
      obtain ⟨hbv, hopen, hno, _, hner, huniq⟩ := hargInfo i p v hp hv
      obtain ⟨_, hcf, hfun⟩ := hner hne
      exact ⟨hbv, hopen, hcf,
        (fun _ => ⟨hfun, fun _ h => False.elim h⟩),
        (fun _ => ⟨hno, rfl, fun _ h => h, hfun⟩),
        (fun hu => ⟨(huniq hu).1, fun _ _ h => h, fun _ => hopen⟩)⟩
    have hdisjBody : ∀ (i j : Nat) (pi pj : Param) (vi vj : Val), i ≠ j →
        params[i]? = some pi → args[i]? = some vi →
        params[j]? = some pj → args[j]? = some vj →
        pj.mode ≠ .erased →
        (pi.mode.isUnique = true → ∀ l, OwnReach P st.heap vi l → ¬ Reach st.heap vj l) ∧
        (pi.mode.usage = .once → ∀ l, False → ¬ Reach st.heap vj l) ∧
        (pi.mode.usage = .once → pj.mode.usage = .once → ∀ l : Nat, False → ¬ False) := by
      intro i j pi pj vi vj hij hpi hvi hpj hvj _
      obtain ⟨_, _, _, _, _, huniq⟩ := hargInfo i pi vi hpi hvi
      exact ⟨fun hu l hor => (huniq hu).2 j vj l hij.symm hvj hor,
        (fun _ _ h => False.elim h), (fun _ _ _ h => False.elim h)⟩
    obtain ⟨hnoViol, hpost⟩ := hih.2.1 B fuel r params res rc rs body args st (fun _ => False) []
      (fun _ => false) (fun _ _ => False) (Nat.le_refl B) hfind hlen hstOk hstatEmpty
      (fun _ h => False.elim h) hargsBody hdisjBody
    refine ⟨hnoViol, fun rv st' B' hok => ?_⟩
    obtain ⟨_, hst', hsz, _, _, _, _, _, _, _, _, hbase, hcls, hno, _, _, _, _, huniq⟩ := hpost rv st' B' hok
    exact ⟨hsz, hst'.1, hbase.1, hbase.2.1, hbase.2.2.1, hcls, hno, fun hu => (huniq hu).1⟩
  refine ⟨fun k hviol => ?_, fun v h' hval => ?_⟩
  · unfold runR at hviol
    rw [hfind] at hviol
    simp only [hlenF, Bool.false_eq_true, ↓reduceIte] at hviol
    have hentViol : (enter P ext fuel params res rc body args).run { heap := h } = .error (.violation k) := by
      cases hrun : (enter P ext fuel params res rc body args).run { heap := h } with
      | ok _ => rw [hrun] at hviol; cases hviol
      | error e =>
        rw [hrun] at hviol
        cases e with
        | stuck => cases hviol
        | outOfFuel => cases hviol
        | violation k' => cases hviol; rfl
    obtain ⟨B, hB⟩ := enter_violation_to_enterS hentViol
    exact (hBodyCall B).1 k hB
  · unfold runR at hval
    rw [hfind] at hval
    simp only [hlenF, Bool.false_eq_true, ↓reduceIte] at hval
    have hentOk : ∃ st', (enter P ext fuel params res rc body args).run { heap := h } = .ok (v, st') ∧
        st'.heap = h' := by
      cases hrun : (enter P ext fuel params res rc body args).run { heap := h } with
      | error e => rw [hrun] at hval; cases e <;> cases hval
      | ok p =>
        rw [hrun] at hval; dsimp only at hval
        injection hval with hv hh
        exact ⟨p.2, hv ▸ rfl, hh⟩
    obtain ⟨st', hrun, rfl⟩ := hentOk
    obtain ⟨B, B', hB⟩ := enter_ok_to_enterS hrun
    exact (hBodyCall B).2 v st' B' hB

/-- Strengthened mode safety over the decidable oracle (`Reads`): covers `InputsOkExt`
(unmatched arrow-skeleton seeds) and `ResultOk` on every terminating run. -/
def ModeSafeStrong (lim : OracleLimits) (env : Env .anon) (s : Subject) : Prop :=
  (∃ P, Reads lim env s P) ∧
  ∀ P, Reads lim env s P → ∀ a ∈ s.seeds, ∀ r, SeedRef s a r →
    ∀ params res rc rs t, P.find? r = some (.body params res rc rs t) →
    ∀ ext, ExternOk P ext → ∀ h args, InputsOkExt P ext h params args →
    ∀ fuel,
      (∀ k, runR P ext fuel r h args ≠ .violation k) ∧
      (∀ v h', runR P ext fuel r h args = .value v h' → ResultOk P res rc h h' v)

/-- Strengthened mode safety over the annotated canonical classifier (`ReadsCanonA`). -/
def ModeSafeCanonAStrong (env : Env .anon) (s : Subject) : Prop :=
  (∃ P, ReadsCanonA env s P) ∧
  ∀ P, ReadsCanonA env s P → ∀ a ∈ s.seeds, ∀ r, SeedRef s a r →
    ∀ params res rc rs t, P.find? r = some (.body params res rc rs t) →
    ∀ ext, ExternOk P ext → ∀ h args, InputsOkExt P ext h params args →
    ∀ fuel,
      (∀ k, runR P ext fuel r h args ≠ .violation k) ∧
      (∀ v h', runR P ext fuel r h args = .value v h' → ResultOk P res rc h h' v)

/-- Strengthened mode safety over `Statement.lean`'s canonical classifier (`ReadsCanon`). -/
def ModeSafeCanonStrong (env : Env .anon) (s : Subject) : Prop :=
  (∃ P, ReadsCanon env s P) ∧
  ∀ P, ReadsCanon env s P → ∀ a ∈ s.seeds, ∀ r, SeedRef s a r →
    ∀ params res rc rs t, P.find? r = some (.body params res rc rs t) →
    ∀ ext, ExternOk P ext → ∀ h args, InputsOkExt P ext h params args →
    ∀ fuel,
      (∀ k, runR P ext fuel r h args ≠ .violation k) ∧
      (∀ v h', runR P ext fuel r h args = .value v h' → ResultOk P res rc h h' v)

/-- Strengthened checker soundness (`ModeSafeStrong`). -/
theorem checkSound_strong {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (hchk : check lim env s = .accept n fp) :
    ModeSafeStrong lim.oracle env s := by
  obtain ⟨P, hReads, hModeOk⟩ := check_sound_modeOk hchk
  refine ⟨⟨P, hReads⟩, fun P' hReads' _ _ r _ params res rc rs t hfind ext hext h args hinp fuel => ?_⟩
  have hEq : P' = P := by
    unfold Reads at hReads hReads'
    rw [hReads] at hReads'
    exact Except.ok.inj hReads'.symm
  subst hEq
  exact f4_strong P' hModeOk r params res rc rs t hfind ext hext h args hinp fuel

/-- Strengthened checker soundness w.r.t. the annotated canonical classifier (`ModeSafeCanonAStrong`). -/
theorem checkSound_canonA_strong {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hcomp : OracleCompleteAOn Dom lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ModeSafeCanonAStrong env s := by
  obtain ⟨⟨P, hReads⟩, hSafe⟩ := checkSound_strong hchk
  have hCanon : ReadsCanonA env s P := reads_to_readsCanonA_on hDom henv hSubj hcomp hReads
  refine ⟨⟨P, hCanon⟩, fun P' hCanon' => ?_⟩
  have hEq : P' = P := by
    unfold ReadsCanonA at hCanon hCanon'
    rw [hCanon] at hCanon'
    exact Except.ok.inj hCanon'.symm
  subst hEq
  exact hSafe P' hReads

/-- Strengthened checker soundness w.r.t. `Statement.lean`'s canonical classifier
(`ModeSafeCanonStrong`). -/
theorem checkSound_canon_strong {Dom : KExpr → Prop} (hDom : ClosedDom Dom)
    {lim : Limits} {env : Env .anon} {s : Subject} {n : Nat} {fp : Bool}
    (henv : EnvWF env) (hSubj : SubjectDom s Dom)
    (hbr : OracleCanonBridgeOn Dom lim.oracle env (ctorShapes (Reading.make s)))
    (hchk : check lim env s = .accept n fp) :
    ModeSafeCanonStrong env s := by
  obtain ⟨⟨P, hReads⟩, hSafe⟩ := checkSound_strong hchk
  have hCanon : ReadsCanon env s P := reads_to_readsCanon hDom henv hSubj hbr hReads
  refine ⟨⟨P, hCanon⟩, fun P' hCanon' => ?_⟩
  have hEq : P' = P := by
    unfold ReadsCanon at hCanon hCanon'
    rw [hCanon] at hCanon'
    exact Except.ok.inj hCanon'.symm
  subst hEq
  exact hSafe P' hReads

end IxCK.Resource.Proof

