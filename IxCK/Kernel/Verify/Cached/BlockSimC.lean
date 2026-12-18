module

public import IxCK.Kernel.Verify.BlockRel.Kit
public import IxCK.Kernel.Verify.Cached.SimCS
public import IxCK.Kernel.Cached.CheckerC
import IxCK.Kernel.Verify.Cached.OpsC
import IxCK.Kernel.Verify.Cached.SimCEff

public section

/-!
# The cached simulation as a relation of the uniform installer's kit (`BlockSimC`)

The uniform installer's stages are proved once against an abstract `MonadRelX`
and an operation relation at the one environment the stage checks in
(`IxCK/Kernel/Verify/BlockRel/Kit.lean`).  This file provides the cached
instance:

* `simX mode env`: a cached computation is related to a fueled family when,
  from every state satisfying the cached invariant at `env`, a successful run
  keeps the invariant and returns the value of a successful fueled run
  (`SimC` at the equality relation);
* `blockOpsC_rel`: the uniform installer's guarded operations at the index of
  a well-formed `env` are related at `env` to the fueled operations — the scope
  guard (`Expr.wscopedBC`) is what discharges the `WScoped` premise of the
  entry-point simulations unconditionally.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {mode : CheckMode}

private theorem checkCM_map_eq {α β : Type} (f : α → β) (x : (CheckCM md) α) :
    f <$> x = x >>= fun a => pure (f a) := map_eq_pure_bind f x

private theorem checkCM_seqRight_eq {α β : Type} (x : (CheckCM md) α) (y : (CheckCM md) β) :
    x *> y = x >>= fun _ => y := seqRight_eq_bind x y

private theorem fueledM_map_eq {α β : Type} (f : α → β) (x : FueledM md α) :
    f <$> x = x >>= fun a => pure (f a) := rfl

private theorem fueledM_seqRight_eq {α β : Type} (x : FueledM md α) (y : FueledM md β) :
    x *> y = x >>= fun _ => y := rfl

/-- **The cached simulation at one environment, as a kit relation.** -/
def simX (mode : CheckMode) (env : Env md) : MonadRelX (md := md) (CheckCM md) (FueledM md) where
  R c p := ∀ s, CSOK mode env s → SimC mode env s (fun a b => a = b) c p
  pure_rel := by
    intro α a s hs
    exact SimC.pure hs rfl
  bind_rel := by
    intro α β x₁ x₂ f₁ f₂ hx hf s hs
    exact SimC.bind (hx s hs) (fun s₁ b a hs₁ hab => by subst hab; exact hf b s₁ hs₁)
  throw_rel := by
    intro α e s hs
    exact SimC.throw
  map_rel := by
    intro α β f x₁ x₂ hx s hs
    rw [checkCM_map_eq, fueledM_map_eq]
    exact SimC.bind (hx s hs) (fun s₁ b a hs₁ hab => by subst hab; exact SimC.pure hs₁ rfl)
  seqRight_rel := by
    intro α β x₁ x₂ y₁ y₂ hx hy s hs
    rw [checkCM_seqRight_eq, fueledM_seqRight_eq]
    exact SimC.bind (hx s hs) (fun s₁ _ _ hs₁ _ => hy s₁ hs₁)
  throw_bind_rel := by
    intro α β e f₁ f₂ s hs
    exact SimC.throw_bind

/-- Read a relation off a successful cached run. -/
theorem simX_run {env : Env md} {α : Type} {c : (CheckCM md) α} {p : FueledM md α}
    (h : (simX mode env).R c p) {s : CState md} (hs : CSOK mode env s) {v : α} {s' : CState md}
    (hrun : c s = .ok (v, s')) : CSOK mode env s' ∧ ∃ F, p.val F = .ok v := by
  obtain ⟨hs', a, rfl, F, hF⟩ := h s hs v s' hrun
  exact ⟨hs', F, hF⟩

private theorem wscoped_of {d : Nat} {e : Expr md} (h : Expr.wscopedBC d e = true) :
    Expr.WScoped d e := Expr.WScoped.of_wscopedB (by rw [← Expr.wscopedBC_spec]; exact h)

/-- **The guarded operations at a well-formed index are related to the fueled
operations at its environment.** -/
theorem blockOpsC_rel (hμ : mode.verifiedChecks = true) {env : Env md} (henv : EnvWF env) :
    OpsRelAt (simX mode env) env (blockOpsC mode (mkFEnv env)) (fueledOpsM mode) where
  annotate d e := by
    intro s hs
    show SimC mode env s _ (if Expr.wscopedBC d e then _ else throw blockScopeErr) _
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw]
      exact SimC.mono (fun _ _ h => h.1) (opE_annotate_sim hμ henv hs (wscoped_of hw))
    · rw [if_neg hw]; exact SimC.throw
  inferType d e := by
    intro s hs
    show SimC mode env s _ (if Expr.wscopedBC d e then _ else throw blockScopeErr) _
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw]
      exact SimC.mono (fun _ _ h => h.1) (opE_infer_sim hμ henv hs (wscoped_of hw))
    · rw [if_neg hw]; exact SimC.throw
  isDefEq d a b := by
    intro s hs
    show SimC mode env s _
      (if (Expr.wscopedBC d a && Expr.wscopedBC d b) = true then _ else throw blockScopeErr) _
    by_cases hw : (Expr.wscopedBC d a && Expr.wscopedBC d b) = true
    · rw [if_pos hw]
      rw [Bool.and_eq_true] at hw
      exact SimC.mono (fun _ _ h => h) (opB_sim hμ henv hs (wscoped_of hw.1) (wscoped_of hw.2))
    · rw [if_neg hw]; exact SimC.throw
  ensureSort d e := by
    intro s hs
    show SimC mode env s _ (if Expr.wscopedBC d e then _ else throw blockScopeErr) _
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw]
      exact SimC.mono (fun _ _ h => h) (opS_sim hμ henv hs (wscoped_of hw))
    · rw [if_neg hw]; exact SimC.throw
  whnf d e := by
    intro s hs
    show SimC mode env s _ (if Expr.wscopedBC d e then _ else throw blockScopeErr) _
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw]
      exact SimC.mono (fun _ _ h => h.1) (opE_whnf_sim hμ henv hs (wscoped_of hw))
    · rw [if_neg hw]; exact SimC.throw
  leqLevel u v := by
    intro s hs v' s' hrun
    obtain ⟨hs', hle⟩ := isLeqLM_eff hs u v v' s' hrun
    exact ⟨hs', v', rfl, 0, by simp [fueledOpsM, liftFueled, hle, pure, Pure.pure, Except.pure]⟩

/-- The same at a canonical index. -/
theorem blockOpsC_rel' (hμ : mode.verifiedChecks = true) {fe : FEnv md} (hfe : fe = mkFEnv fe.env)
    (henv : EnvWF fe.env) :
    OpsRelAt (simX mode fe.env) fe.env (blockOpsC mode fe) (fueledOpsM mode) := by
  have h := blockOpsC_rel hμ henv (mode := mode)
  rw [← hfe] at h
  exact h

/-- A flush run, from the residue: the flushed state, invariant at any environment. -/
theorem flushC_simX_run {env : Env md} {s : CState md} (hs : CSOKF s) {u : Unit} {s' : CState md}
    (h : flushC s = .ok (u, s')) : s' = s.flushed ∧ CSOK mode env s' := by
  rw [flushC_run] at h
  injection h with h
  obtain rfl : s.flushed = s' := congrArg Prod.snd h
  exact ⟨rfl, flushC_csok hs⟩

end Ix.Kernel.Cached
