module

public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.TypeChecker

public section

/-!
# The annotation bridge

An accepting run of `annotateCore`, at any mode and fuel, yields a `Rules.Annot`
derivation. Annotation does no type checking, so unlike the other bridges this one
does not depend on the mode.
-/

namespace Ix.Kernel.Rules

open Ix.Kernel (CheckMode Env Expr)

/-- **The annotation bridge**: `annotateCore` yields a `Rules.Annot` derivation at
any mode and fuel. -/
theorem annotateCore_bridge {mode : CheckMode} {env : Env md} :
    ∀ {fuel d : Nat} {e e' : Expr md},
      Ix.Kernel.annotateCore mode env fuel d e = .ok e' → Annot d e e'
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

end Ix.Kernel.Rules
