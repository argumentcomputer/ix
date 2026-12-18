module

public import IxCK.Kernel.Rules.Inversion
public import IxCK.Kernel.CheckerBase
import IxCK.Kernel.Verify.Subst

public section

/-!
# Peeling a derivation's subject

Sub-derivations read off an inference over the rules: an application spine's head
and arguments, a `∀`'s domain, and a telescope's opened body together with its
sort; and the type of a spine whose head's every type is a telescope ending in a sort.
They are the rules-tier forms of the fuelled peels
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

/-- **A spine over a head typed at a telescope into a sort infers that sort.** Every
type of the head is `ty`, whose first `as.length` binders end in `Sort s`; a `∀`
reduces only to itself (`Red.rigid`), so each partial application's every type is
`ty`'s body at the arguments so far, and the sort carries no bound variable. -/
theorem Infer.mkAppN_sort {d : Nat} :
    ∀ (as : List (Expr md)) {f ty : Expr md} {bs : List (Expr md × BinderMeta)}
      {s : Level} {t : Expr md},
      (∀ tf, Infer env .full d f tf → tf = ty) →
      ty.stripPis as.length = some (bs, .sort s) →
      Infer env .full d (Expr.mkAppN f as) t → t = .sort s
  | [], f, ty, bs, s, t, hf, hst, h => by
    obtain rfl := hf t h
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    exact hst.2
  | a :: as, f, ty, bs, s, t, hf, hst, h => by
    obtain ⟨dom, body, mb, rfl⟩ : ∃ dom body mb, ty = .forallE dom body mb := by
      cases ty <;> first
        | exact ⟨_, _, _, rfl⟩
        | simp [Expr.stripPis] at hst
    simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', body₀⟩, hst', heq⟩ := hst
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    have hfa : ∀ tf, Infer env .full d (.app f a) tf → tf = body.instantiate1 a := by
      intro tf htf
      obtain ⟨tf₁, ty₁, body₁, m₁, -, hf₁, hw₁, -, -, rfl⟩ := Infer.app_inv htf
      obtain rfl := hf _ hf₁
      obtain ⟨-, hB₁, -⟩ := Expr.forallE.inj (Red.rigid hw₁ rfl)
      rw [hB₁]
    have hsome := Expr.stripPis_instantiate1_isSome (v := a) as.length
      (e := body) 0 (by rw [hst']; rfl)
    obtain ⟨⟨bs'', body''⟩, hst''⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hb, -⟩ := Expr.stripPis_instantiate1_eq (v := a) as.length 0 hst' hst''
    rw [Expr.instantiate1_sort] at hb
    subst hb
    exact Infer.mkAppN_sort as hfa hst'' h

end Ix.Kernel.Rules
