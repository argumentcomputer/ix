module

public import IxCK.Kernel.Rules.Inversion
public import IxCK.Kernel.CheckerBase

public section

/-!
# Peeling a derivation's subject

Sub-derivations read off an inference over the rules: an application spine's head
and arguments, a `∀`'s domain, and a telescope's opened body together with its
sort. They are the rules-tier forms of the fuelled peels
(`inferTypeCore_mkAppN_fn_inv`, `inferTypeCore_mkAppN_args`,
`inferTypeCore_forallE_dom'`, `inferTypeCore_openPis_body`); unlike those they keep
no fuel, so there is no monotonicity to thread.
-/

namespace Ix.Kernel.Rules

variable {md : Mode} {env : Env md}

/-- A spine's head infers. -/
theorem Infer.mkAppN_fn {d : Nat} :
    ∀ (as : List (Expr md)) {f t : Expr md},
      Infer env .full d (Expr.mkAppN f as) t → ∃ tf, Infer env .full d f tf
  | [], _, t, h => ⟨t, h⟩
  | a :: as, f, _, h => by
    obtain ⟨tfa, hfa⟩ := Infer.mkAppN_fn as (f := .app f a) h
    obtain ⟨tf, -, -, -, -, hf, -⟩ := Infer.app_inv hfa
    exact ⟨tf, hf⟩

/-- Every argument of a spine infers. -/
theorem Infer.mkAppN_args {d : Nat} :
    ∀ (as : List (Expr md)) {f t : Expr md},
      Infer env .full d (Expr.mkAppN f as) t → ∀ a ∈ as, ∃ ta, Infer env .full d a ta
  | [], _, _, _, _, ha => nomatch ha
  | b :: as, f, _, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨tfa, hfa⟩ := Infer.mkAppN_fn as (f := .app f a) h
      obtain ⟨-, -, -, -, ta, -, -, hta, -⟩ := Infer.app_inv hfa
      exact ⟨ta, hta⟩
    · exact Infer.mkAppN_args as (f := .app f b) h a ha

/-- A `∀`'s domain infers. -/
theorem Infer.forallE_dom {g : Grade} {d : Nat} {ty bd s : Expr md} {mb : BinderMeta}
    (h : Infer env g d (.forallE ty bd mb) s) : ∃ t, Infer env g d ty t := by
  obtain ⟨t, -, -, -, ht, -⟩ := Infer.forallE_inv h
  exact ⟨t, ht⟩

/-- **A telescope's inference infers its opened body**, at the opened depth, and
reduces the body's type to a sort. -/
theorem Infer.openPis_body {g : Grade} :
    ∀ (n : Nat) {d : Nat} {e s : Expr md} {fvs : List (Expr md)} {o : Expr md},
      openPisAtFvars (n + 1) e d = some (fvs, o) → Infer env g d e s →
      ∃ bt u, Infer env g (d + (n + 1)) o bt ∧ Red env (d + (n + 1)) bt (.sort u)
  | n, d, e, s, fvs, o, hop, hinf => by
    match e, hop with
    | .forallE ty bd mb, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨-, rfl⟩ := hop
        obtain ⟨-, -, bs, v, -, -, hbs, hv, -, -⟩ := Infer.forallE_inv hinf
        cases n with
        | zero =>
          simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
          obtain ⟨-, rfl⟩ := hop'
          exact ⟨bs, v, hbs, hv⟩
        | succ n =>
          obtain ⟨bt, u, hbt, hu⟩ := Infer.openPis_body n hop' hbs
          refine ⟨bt, u, ?_, ?_⟩
          · rw [show d + (n + 1 + 1) = d + 1 + (n + 1) by omega]; exact hbt
          · rw [show d + (n + 1 + 1) = d + 1 + (n + 1) by omega]; exact hu
      · exact nomatch hop
    | .bvar _, hop | .fvar _ _, hop | .sort _, hop | .const _ _, hop | .app _ _, hop
    | .lam _ _ _, hop | .letE _ _ _ _, hop | .lit _, hop | .proj _ _ _, hop =>
      simp [openPisAtFvars] at hop

end Ix.Kernel.Rules
