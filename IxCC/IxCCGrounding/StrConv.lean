import IxCC.Ground.StrLitB
import IxCCGrounding.EnvWF
import IxCK.Kernel.Verify.Cached.KnotC
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Model.Open.Sound
import IxCCGrounding.StoredEnv

/-! # `strConvB` is sound for the kernel's rules

The cached core simulates the fueled kernel over a well-formed environment (`ssimC`), and the
fueled kernel's accepting runs are derivations of `Rules.DefEq` / `Rules.Infer`
(`isDefEqCore_bridge`, `inferTypeCore_bridge`). -/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory

universe w

theorem coreDefEqB_sound {env : KEnv} (hwf : EnvWF env) {a b : KExpr}
    (ha : a.hasFvar = false) (hb : b.hasFvar = false)
    (h : coreDefEqB (litCore env) a b = true) : Rules.DefEq env 0 a b := by
  unfold coreDefEqB at h
  split at h
  · rename_i s' hrun
    obtain ⟨-, v, hv, F, hF⟩ := (Cached.ssimC rfl env hwf checkFuel).defeq
      (Cached.CSOK.empty env) (Cached.RelC.refl a) (Cached.RelC.refl b)
      (Expr.WScoped.of_not_hasFvar ha) (Expr.WScoped.of_not_hasFvar hb) true s' hrun
    cases hv
    exact Rules.isDefEqCore_bridge hF
  · cases h

theorem coreInfersB_sound {env : KEnv} (hwf : EnvWF env) {e : KExpr}
    (he : e.hasFvar = false) (h : coreInfersB (litCore env) e = true) :
    ∃ T, Rules.Infer env .full 0 e T := by
  unfold coreInfersB at h
  split at h
  · rename_i p hrun
    obtain ⟨-, v, -, F, hF⟩ := (Cached.ssimC rfl env hwf checkFuel).infer
      (Cached.CSOK.empty env) (Cached.RelC.refl e) (Expr.WScoped.of_not_hasFvar he) p.1 p.2 hrun
    exact ⟨v, Rules.inferTypeCore_bridge hF⟩
  · cases h

/-- **A checked literal form**: the literal and `t` are typed and convertible by the rules. -/
theorem strConvB_sound {env : KEnv} (hwf : EnvWF env) {s : String} {t : KExpr}
    (h : strConvB env s t = true) :
    t.hasFvar = false ∧ t.looseBVarsBounded 0 = true ∧
      (∃ T, Rules.Infer env .full 0 (.lit (.strVal s)) T) ∧
      (∃ T, Rules.Infer env .full 0 t T) ∧ Rules.DefEq env 0 (.lit (.strVal s)) t := by
  simp only [strConvB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ht, hb⟩, hl⟩, hi⟩, hd⟩ := h
  have hlit : (Expr.lit (.strVal s) : KExpr).hasFvar = false := rfl
  exact ⟨ht, hb, coreInfersB_sound hwf hlit hl, coreInfersB_sound hwf ht hi,
    coreDefEqB_sound hwf hlit ht hd⟩

/-- A closed term is framed at depth `0`. -/
theorem frame_of_closed {e : KExpr} (h1 : e.hasFvar = false) (h2 : e.looseBVarsBounded 0 = true) :
    Model.Rules.Frame 0 e := by
  refine ⟨Expr.WScoped.of_not_hasFvar h1, h2, fun l hl => ?_⟩
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hl
  cases hl

/-- Every assignment satisfies a closed term's (absent) free variables. -/
theorem ctx_of_closed {V : Type w} [SetTheory V] {env : KEnv} {M : Model V env}
    {φ : LevelParam → Nat} {σ : Nat → V} {e : KExpr} (h1 : e.hasFvar = false) :
    Open.Ctx M φ σ e := by
  intro l hl
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hl
  cases hl

/-- **A checked literal form denotes what the literal does**, in every model of a stored
environment: both sides are graded, with the same denotation. -/
theorem strConvB_den {V : Type w} [SetTheory V] {env : KEnv} (hse : Open.StoredEnv env)
    (hwf : EnvWF env) {s : String} {t : KExpr} (h : strConvB env s t = true)
    (M : Model V env) (φ : LevelParam → Nat) (σ : Nat → V) :
    ∃ v, Open.Den M φ σ (.lit (.strVal s)) v ∧ Open.Den M φ σ t v ∧ Open.Gr M φ σ t := by
  obtain ⟨ht, htb, ⟨T₁, hi₁⟩, ⟨T₂, hi₂⟩, hd⟩ := strConvB_sound hwf h
  have hlf : Model.Rules.Frame 0 (Expr.lit (.strVal s) : KExpr) := frame_of_closed rfl rfl
  have htf : Model.Rules.Frame 0 t := frame_of_closed ht htb
  obtain ⟨-, -, k₁⟩ := Open.infer_sound (M := M) hse (φ := φ) hi₁ hlf
  obtain ⟨-, -, k₂⟩ := Open.infer_sound (M := M) hse (φ := φ) hi₂ htf
  obtain ⟨v, -, hv, hgv, -⟩ := k₁ σ (ctx_of_closed rfl)
  obtain ⟨w, -, hw, hgw, -⟩ := k₂ σ (ctx_of_closed ht)
  have hvw := Open.defeq_sound (M := M) hse (φ := φ) hd hlf htf σ (ctx_of_closed rfl)
    (ctx_of_closed ht) v w hv hw hgv hgw
  subst hvw
  exact ⟨v, hv, hw, hgw⟩

end IxCC.Grounding
