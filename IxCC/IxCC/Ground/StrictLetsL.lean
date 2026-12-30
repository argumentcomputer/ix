import IxCC.Ground.StrictLets
import IxCC.Ground.LetTyped

/-!
# Strict `let`s on Route M (`IxCC.Ground.StrictLetsL`)

`strictDeads`, `strictDeadSitesL`, and `strictCloDoms` walked as `witDomsL` walks: also through
the value of a `let` of the typed shape (`letTypedSite?`), which runs against its copy like a
live `let`'s.

For a relevant dead `let` (`zcopy b e = none ∧ !r.alwaysIrr`), strict evaluation evaluates `v` and
discards the result. Either `v` is syntactically inert (`deadInertB`), or (`deadSiteOkB`) `v` is
`let`-free and translates via `deadKExpr?` to a kernel term `v'` in the `let`'s exact context
`(σ, Γ)` that unconditionally denotes and is graded (`typedGradedExprB`, with `gradedCtxB` on `Γ`)
and whose maximal spines all have graph-regime head binders (`spinesPsL` + `spineReadB`). Under
the kernel's model, `RunsS.letDeadRun` derives `RunsS` for `v` against `v'`, so `SrcEval` never
traps evaluating `v` without weakening Tier-1 soundness.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Term CId)

/-- The values of the dead `let`s that may be relevant, walked as `witDomsL` walks. -/
def strictDeadsL : Term → KExpr → List Term
  | .app f a _ _, .app f' a' => strictDeadsL f f' ++ strictDeadsL a a'
  | .lam _ _ body, .lam _ body' _ => strictDeadsL body body'
  | .proj _ _ x, .proj _ _ x' => strictDeadsL x x'
  | .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictDeadsL v v' else []
      | none => if r.alwaysIrr then [] else [v]) ++
    ((match cloSite? b e with | some (_, cp) => strictDeadsL v cp | none => []) ++
    ((match witSite? b e with | some (_, cp) => strictDeadsL v cp | none => []) ++
    ((match letTypedSite? b e with | some v' => strictDeadsL v v' | none => []) ++
      strictDeadsL b e)))
  | _, _ => []

/-- A dead `let` site collected along Route M's `TermCorrL` walk: its substitution `σ`, kernel
context `Γ`, relevance `r`, and value `v`. -/
structure DeadSite where
  sig : Sig
  ctx : List KExpr
  rel : IxCC.Src.Rel
  val : Term

/-- Walk `(σ, Γ, t, e)` along Route M's `TermCorrL` walk, collecting every relevant-possible dead
`let` site (`zcopy b e = none ∧ !r.alwaysIrr`) with its exact `(σ, Γ, r, v)`. -/
def strictDeadSitesL : Sig → List KExpr → Term → KExpr → List DeadSite
  | σ, Γ, .app f a _ _, .app f' a' => strictDeadSitesL σ Γ f f' ++ strictDeadSitesL σ Γ a a'
  | σ, Γ, .lam _ _ body, .lam d' body' _ => strictDeadSitesL (liftσ σ) (d' :: Γ) body body'
  | σ, Γ, .proj _ _ x, .proj _ _ x' => strictDeadSitesL σ Γ x x'
  | σ, Γ, .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictDeadSitesL σ Γ v v' else []
      | none => if r.alwaysIrr then [] else [⟨σ, Γ, r, v⟩]) ++
    ((match cloSite? b e with
      | some (A, cp) =>
        strictDeadSitesL (σ.map (·.map (Expr.liftLooseBVars 1 0))) (A :: Γ) v cp
      | none => []) ++
    ((match witSite? b e with
      | some (Δ, cp) =>
        strictDeadSitesL (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) (Δ.reverse ++ Γ) v cp
      | none => []) ++
    ((match letTypedSite? b e with
      | some v' => strictDeadSitesL σ Γ v v'
      | none => []) ++
      strictDeadSitesL (zcopy b e :: σ) Γ b e)))
  | _, _, _, _ => []

/-- The λ domains of the closure-capture `let`s that may be relevant, walked as `witDomsL`
walks. -/
def strictCloDomsL : Term → KExpr → List KExpr
  | .app f a _ _, .app f' a' => strictCloDomsL f f' ++ strictCloDomsL a a'
  | .lam _ _ body, .lam _ body' _ => strictCloDomsL body body'
  | .proj _ _ x, .proj _ _ x' => strictCloDomsL x x'
  | .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictCloDomsL v v' else []
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) => (if r.alwaysIrr then [] else [A]) ++ strictCloDomsL v cp
      | none => []) ++
    ((match witSite? b e with | some (_, cp) => strictCloDomsL v cp | none => []) ++
    ((match letTypedSite? b e with | some v' => strictCloDomsL v v' | none => []) ++
      strictCloDomsL b e)))
  | _, _ => []

/-- A Src term containing no `letE` node. -/
def NoLetTerm : Term → Prop
  | .var _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => True
  | .app f a _ _ => NoLetTerm f ∧ NoLetTerm a
  | .lam _ d body => NoLetTerm d ∧ NoLetTerm body
  | .pi _ d c => NoLetTerm d ∧ NoLetTerm c
  | .proj _ _ x => NoLetTerm x
  | .letE .. => False

/-- Translate a Src universe to a kernel level under `lps`. -/
def univToLevel? (lps : List Nat) : IxCC.Ixon.Univ → Option Level
  | .zero => some .zero
  | .succ u => (univToLevel? lps u).map .succ
  | .max a b => do pure (.max (← univToLevel? lps a) (← univToLevel? lps b))
  | .imax a b => do pure (.imax (← univToLevel? lps a) (← univToLevel? lps b))
  | .var i => (lps[i.toNat]?).map .param

/-- Reconstruct a `let`-free kernel expression corresponding to Src term `t` under `(κ, lps, σ)`.
Returns `none` if `t` contains a `letE`, a dead or out-of-scope variable, or an invalid
universe. -/
def deadKExpr? (κ : CId → KKey) (lps : List Nat) : Sig → Term → Option KExpr
  | σ, .var i => match σ[i]? with | some (some e) => some e | _ => none
  | _, .sort u => (univToLevel? lps u).map .sort
  | _, .const c us => (us.mapM (univToLevel? lps)).map (.const (κ c))
  | σ, .app f a _ _ => do pure (.app (← deadKExpr? κ lps σ f) (← deadKExpr? κ lps σ a))
  | σ, .lam b d body => do
    let pw ← pwNamed lps b.propWhen
    let d' ← deadKExpr? κ lps σ d
    let body' ← deadKExpr? κ lps (liftσ σ) body
    pure (.lam d' body' { pw })
  | σ, .pi b d c => do
    let pw ← pwNamed lps b.propWhen
    let d' ← deadKExpr? κ lps σ d
    let c' ← deadKExpr? κ lps (liftσ σ) c
    pure (.forallE d' c' { pw })
  | σ, .proj s i x => do pure (.proj (κ s) i (← deadKExpr? κ lps σ x))
  | _, .natLit n => some (.lit (.natVal n))
  | _, .strLit s => some (.lit (.strVal s))
  | _, .letE .. => none

/-- Decides `GradedCtx M φ Γ ρ` unconditionally over `x.profs`. -/
def gradedCtxB (x : DCtx) (strOk : Bool) : List KExpr → Bool
  | [] => true
  | A :: Γ => typedGradedExprB x strOk directFuel Γ A && gradedCtxB x strOk Γ

/-- **Decides whether a dead `let` site is safe under strict evaluation**: either its value is
syntactically inert (`deadInertB`), or `lps.length ≤ maxDirectParams` and at every profile where
the `let` may be relevant (`P'`), its value translates via `deadKExpr?` to a `let`-free kernel
term `v'` whose context is graded (`gradedCtxB`), which unconditionally denotes and is graded
(`typedGradedExprB`), and whose maximal spines all have graph-regime head binders (`spinesPsL` +
`spineReadB`). -/
def deadSiteOkB (tab : KTab) (strOk : Bool) (κ : CId → KKey) (lps : List Nat)
    (ds : DeadSite) : Bool :=
  deadInertB ds.val ||
    (decide (lps.length ≤ maxDirectParams) &&
      match deadKExpr? κ lps ds.sig ds.val with
      | none => false
      | some v' =>
        let P' := (profiles lps.length).filter fun prof => !ds.rel.irrP prof
        if P'.isEmpty then true
        else
          let x : DCtx := { tab, lps, profs := P' }
          gradedCtxB x strOk ds.ctx &&
          typedGradedExprB x strOk directFuel ds.ctx v' &&
          (spinesPsL P' ds.ctx ds.val v' []).all fun sp =>
            match spineReadB tab headFuel sp.ctx sp.head sp.args.dropLast with
            | some dws => sp.profs.all fun prof => dws.all fun pw => pwAt lps prof pw == some false
            | none => false)

theorem univToLevel?_corr {lps : List Nat} :
    ∀ {u : IxCC.Ixon.Univ} {l : Level}, univToLevel? lps u = some l → UnivCorr lps u l
  | .zero, l, h => by simp [univToLevel?] at h; subst h; exact .zero
  | .succ u, l, h => by
    simp only [univToLevel?, Option.map_eq_some_iff] at h
    obtain ⟨l', hl', rfl⟩ := h
    exact .succ (univToLevel?_corr hl')
  | .max a b, l, h => by
    simp only [univToLevel?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    exact .max (univToLevel?_corr ha) (univToLevel?_corr hb)
  | .imax a b, l, h => by
    simp only [univToLevel?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    exact .imax (univToLevel?_corr ha) (univToLevel?_corr hb)
  | .var i, l, h => by
    simp only [univToLevel?, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact .var hp

theorem mapM_univToLevel?_corr {lps : List Nat} :
    ∀ {us : List IxCC.Ixon.Univ} {ls : List Level},
      us.mapM (univToLevel? lps) = some ls →
      us.length = ls.length ∧
        ∀ (i : Nat) (u : IxCC.Ixon.Univ) (l : Level),
          us[i]? = some u → ls[i]? = some l → UnivCorr lps u l
  | [], [], _ => ⟨rfl, fun _ _ _ h _ => by simp at h⟩
  | [], _ :: _, h => by simp [List.mapM_nil] at h
  | u :: us, ls, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, ls', hls', rfl⟩ := h
    obtain ⟨hlen, hall⟩ := mapM_univToLevel?_corr hls'
    refine ⟨by simp [hlen], fun i u0 l0 hu0 hl0 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu0 hl0
      subst hu0; subst hl0
      exact univToLevel?_corr hl
    | succ i' =>
      exact hall i' u0 l0 hu0 hl0

theorem deadKExpr?_corr_noLet {κ : CId → KKey} {lps : List Nat} :
    ∀ {σ : Sig} {t : Term} {e : KExpr}, deadKExpr? κ lps σ t = some e →
      TermCorrL κ lps σ t e ∧ NoLetTerm t := by
  intro σ t
  induction t generalizing σ with
  | var i =>
    intro e h
    simp only [deadKExpr?] at h
    split at h
    · rename_i e' hget
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨.var hget, trivial⟩
    · cases h
  | sort u =>
    intro e h
    simp only [deadKExpr?, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    exact ⟨.sort (univToLevel?_corr hl), trivial⟩
  | const c us =>
    intro e h
    simp only [deadKExpr?, Option.map_eq_some_iff] at h
    obtain ⟨ls, hls, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := mapM_univToLevel?_corr hls
    exact ⟨.const hlen hall, trivial⟩
  | app f a m r ihf iha =>
    intro e h
    simp only [deadKExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f', hf, a', ha, rfl⟩ := h
    obtain ⟨hcf, hnlf⟩ := ihf hf
    obtain ⟨hca, hnla⟩ := iha ha
    exact ⟨.app hcf hca, ⟨hnlf, hnla⟩⟩
  | lam b d body ihd ihb =>
    intro e h
    simp only [deadKExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨pw, _, d', hd, body', hb, rfl⟩ := h
    obtain ⟨hcd, hnld⟩ := ihd hd
    obtain ⟨hcb, hnlb⟩ := ihb hb
    exact ⟨.lam hcd hcb, ⟨hnld, hnlb⟩⟩
  | pi b d c ihd ihc =>
    intro e h
    simp only [deadKExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨pw, _, d', hd, c', hc, rfl⟩ := h
    obtain ⟨hcd, hnld⟩ := ihd hd
    obtain ⟨hcc, hnlc⟩ := ihc hc
    exact ⟨.pi hcd hcc, ⟨hnld, hnlc⟩⟩
  | proj s i x ih =>
    intro e h
    simp only [deadKExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x', hx, rfl⟩ := h
    obtain ⟨hcx, hnlx⟩ := ih hx
    exact ⟨.proj hcx, hnlx⟩
  | natLit n =>
    intro e h
    simp only [deadKExpr?, Option.some.injEq] at h
    subst h
    exact ⟨.natLit, trivial⟩
  | strLit s =>
    intro e h
    simp only [deadKExpr?, Option.some.injEq] at h
    subst h
    exact ⟨.strLit, trivial⟩
  | letE _ _ _ _ _ _ _ _ _ =>
    intro e h
    simp [deadKExpr?] at h

theorem letTypedSitesP_of_noLet : ∀ {t : Term} {P : List IxCC.Src.Profile} {Γ : List KExpr}
    {e : KExpr}, NoLetTerm t → letTypedSitesP P Γ t e = [] := by
  intro t
  induction t with
  | app f a _ r ihf iha =>
    intro P Γ e h
    cases e with
    | app f' a' =>
      simp only [letTypedSitesP, ihf h.1, iha h.2]
      split <;> rfl
    | _ => rfl
  | lam _ _ body _ ihb =>
    intro P Γ e h
    cases e with
    | lam d' body' _ => exact ihb h.2
    | _ => rfl
  | proj _ _ x ih =>
    intro P Γ e h
    cases e with
    | proj _ _ x' => exact ih h
    | _ => rfl
  | letE _ _ _ _ _ _ _ _ _ => intro _ _ _ h; exact nomatch h
  | var _ | sort _ | const _ _ | pi _ _ _ | natLit _ | strLit _ =>
    intro _ _ e _; cases e <;> rfl

end IxCC.Grounding
