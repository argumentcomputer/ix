import IxCC.Ground.DirectCheck
import IxCC.Ground.ExtraCheck

/-!
# Route M (`LetTyped`): Decidable `Denotes`-free grounding for `let`-under-binder (`IxCC.Ground.LetTyped`)

The typed-let counterparts of `corrSB` / `evalSites` / `spinesPs` / `headRegimeSB`, and the
default family's check over them (`groundCheckWPL`).

When a Src `let x := v; b` has a kernel copy `zcopy b e = some v'` that occurs neither at depth 0
(`subAt0B`), nor in the closure-capture shape (`cloShapeB`), nor under closed inhabited λ-domains
(`witSite?`) — e.g. `v'` only appears under a dependent `dite` branch `λ (h : c = true) => … v' …`
or a dependent `match` arm over a non-closed domain — `letTypedSite? b e = some v'` fires:

* **`TermCorrL` & `corrLetSB`**: extends `corrStrSPB` with the `letTyped` fallback (`corrLetSB`
  matches `v` against `v'` in the `let`'s own context `σ`).
* **`letInfer` / `letSort` / `letCheck` / `letFits`**: extends `DirectCheck`'s `dInfer` with
  structure projections (`.proj T i e0`, sound by `Model.proj_type` in `IxCCGrounding.LetTyped`),
  reusing `DirectCheck`'s `whnfD` and `convD` directly.
* **`denotesExprB` & `typedGradedExprB`**: decides unconditionally in context `Γ` that `v'`
  denotes (`DenotesIn M φ Γ v'`) and — for relevant `let`s — has a graded reading
  (`∀ ρ, CtxSat M φ Γ ρ → GradedBy (Denotes M.cval env φ) ρ v'`).
* **`evalSitesL`, `witDomsL`, `letTypedSitesP`, `spinesPsL`, `headRegimeSBL`, `letTypedCheckB`**:
  parallel walks visiting `letTyped` values in context `Γ`.

Strictly `Denotes`-free (production `IxCC`); semantic soundness is proved in
`IxCCGrounding.LetTyped`. -/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels)

/-! ## The `letTyped` site predicate and widened correspondence (`TermCorrL`, `corrLetSB`) -/

/-- **Fallback `let` site (Route M)**: fires when `zcopy b e = some v'`, `v'` is not at depth 0,
is not closure-capture, and has no closed-constant witness path (`witSite? = none`). Mutually
exclusive with `subAt0B`, `cloSite?`, and `witSite?`, and exhaustive for `zcopy b e = some v'`. -/
def letTypedSite? (b : Term) (e : KExpr) : Option KExpr :=
  match zcopy b e with
  | some v' =>
    if subAt0B v' e || cloShapeB b e v' then none
    else
      match witSite? b e with
      | some _ => none
      | none => some v'
  | none => none

theorem letTypedSite?_spec {b : Term} {e v' : KExpr} (h : letTypedSite? b e = some v') :
    zcopy b e = some v' ∧ subAt0B v' e = false ∧ cloShapeB b e v' = false ∧
      witSite? b e = none := by
  unfold letTypedSite? at h
  cases hz : zcopy b e with
  | none => simp [hz] at h
  | some w =>
    rw [hz] at h
    dsimp only at h
    cases h1 : subAt0B w e with
    | true => simp [h1] at h
    | false =>
      cases h2 : cloShapeB b e w with
      | true => simp [h1, h2] at h
      | false =>
        simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
        cases hw : witSite? b e with
        | some _ => simp [hw] at h
        | none =>
          simp only [hw, Option.some.injEq] at h
          subst h
          exact ⟨rfl, h1, h2, rfl⟩

theorem letTypedSite?_of {b : Term} {e v' : KExpr}
    (hz : zcopy b e = some v') (hsub : subAt0B v' e = false)
    (hclo : cloShapeB b e v' = false) (hwit : witSite? b e = none) :
    letTypedSite? b e = some v' := by
  simp [letTypedSite?, hz, hsub, hclo, hwit]

/-- **Widened substitution correspondence** (`TermCorrS` plus `letTyped` fallback). -/
inductive TermCorrL (κ : CId → KKey) (lps : List Nat) : Sig → Term → KExpr → Prop
  | var {σ : Sig} {i : Nat} {e : KExpr} : σ[i]? = some (some e) → TermCorrL κ lps σ (.var i) e
  | sort {σ : Sig} {u : IxCC.Ixon.Univ} {l : Level} : UnivCorr lps u l →
      TermCorrL κ lps σ (.sort u) (.sort l)
  | const {σ : Sig} {c : CId} {us : List IxCC.Ixon.Univ} {ls : List Level} :
      us.length = ls.length →
      (∀ (i : Nat) (u : IxCC.Ixon.Univ) (l : Level), us[i]? = some u → ls[i]? = some l →
        UnivCorr lps u l) →
      TermCorrL κ lps σ (.const c us) (.const (κ c) ls)
  | app {σ : Sig} {f a : Term} {m : IxCC.Src.Mode} {r : IxCC.Src.Rel} {f' a' : KExpr} :
      TermCorrL κ lps σ f f' → TermCorrL κ lps σ a a' →
      TermCorrL κ lps σ (.app f a m r) (.app f' a')
  | lam {σ : Sig} {b : IxCC.Src.Binder} {d body : Term} {d' body' : KExpr} {mb : BinderMeta} :
      TermCorrL κ lps σ d d' → TermCorrL κ lps (liftσ σ) body body' →
      TermCorrL κ lps σ (.lam b d body) (.lam d' body' mb)
  | pi {σ : Sig} {b : IxCC.Src.Binder} {d c : Term} {d' c' : KExpr} {mb : BinderMeta} :
      TermCorrL κ lps σ d d' → TermCorrL κ lps (liftσ σ) c c' →
      TermCorrL κ lps σ (.pi b d c) (.forallE d' c' mb)
  | proj {σ : Sig} {s : CId} {i : Nat} {e : Term} {e' : KExpr} :
      TermCorrL κ lps σ e e' → TermCorrL κ lps σ (.proj s i e) (.proj (κ s) i e')
  | natLit {σ : Sig} {n : Nat} : TermCorrL κ lps σ (.natLit n) (.lit (.natVal n))
  | strLit {σ : Sig} {s : String} : TermCorrL κ lps σ (.strLit s) (.lit (.strVal s))
  | letLive {σ : Sig} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} :
      zcopy b e = some v' → subAt0B v' e = true → TermCorrL κ lps σ v v' →
      TermCorrL κ lps (some v' :: σ) b e → TermCorrL κ lps σ (.letE nonDep m r ty v b) e
  | letDead {σ : Sig} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e : KExpr} :
      zcopy b e = none → TermCorrL κ lps (none :: σ) b e →
      TermCorrL κ lps σ (.letE nonDep m r ty v b) e
  | letClo {σ : Sig} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v : Term} {bz : IxCC.Src.Binder} {d body : Term} {A b' v' : KExpr} {mb : BinderMeta} :
      zcopy (.lam bz d body) (.lam A b' mb) = some v' → subAt0B v' (.lam A b' mb) = false →
      subAt0B (v'.liftLooseBVars 1 0) b' = true →
      TermCorrL κ lps (σ.map (·.map (Expr.liftLooseBVars 1 0))) v (v'.liftLooseBVars 1 0) →
      TermCorrL κ lps (some v' :: σ) (.lam bz d body) (.lam A b' mb) →
      TermCorrL κ lps σ (.letE nonDep m r ty v (.lam bz d body)) (.lam A b' mb)
  | letWit {σ : Sig} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} {Δ : List KExpr} :
      zcopy b e = some v' → witSite? b e = some (Δ, v'.liftLooseBVars Δ.length 0) →
      TermCorrL κ lps (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) v
        (v'.liftLooseBVars Δ.length 0) →
      TermCorrL κ lps (some v' :: σ) b e → TermCorrL κ lps σ (.letE nonDep m r ty v b) e
  | letTyped {σ : Sig} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} :
      zcopy b e = some v' → subAt0B v' e = false → cloShapeB b e v' = false →
      witSite? b e = none →
      TermCorrL κ lps σ v v' →
      TermCorrL κ lps (some v' :: σ) b e → TermCorrL κ lps σ (.letE nonDep m r ty v b) e

/-- **`TermCorrL`, decided**: `corrStrSPB` widened with the `letTyped` fallback. -/
def corrLetSB (κ : CId → KKey) (lps : List Nat) : Sig → Term → KExpr → Bool
  | σ, .var i, e => match σ[i]? with | some (some e') => decide (e' = e) | _ => false
  | _, .sort u, .sort l => univCorrB lps u l
  | _, .const c us, .const k ls =>
    decide (k = κ c) && us.length == ls.length && (us.zip ls).all fun ul => univCorrB lps ul.1 ul.2
  | σ, .app f a _ _, .app f' a' => corrLetSB κ lps σ f f' && corrLetSB κ lps σ a a'
  | σ, .lam _ d b, .lam d' b' _ => corrLetSB κ lps σ d d' && corrLetSB κ lps (liftσ σ) b b'
  | σ, .pi _ d c, .forallE d' c' _ => corrLetSB κ lps σ d d' && corrLetSB κ lps (liftσ σ) c c'
  | σ, .proj s i x, .proj k j x' => decide (k = κ s) && i == j && corrLetSB κ lps σ x x'
  | _, .natLit n, .lit (.natVal m) => n == m
  | _, .strLit s, .lit (.strVal s') => s == s'
  | σ, .letE _ _ _ _ v b, e =>
    match zcopy b e with
    | some v' =>
      (if subAt0B v' e then corrLetSB κ lps σ v v'
        else if cloShapeB b e v' then
          corrLetSB κ lps (σ.map (·.map (Expr.liftLooseBVars 1 0))) v (v'.liftLooseBVars 1 0)
        else
          match witSite? b e with
          | some (Δ, cp) => corrLetSB κ lps (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) v cp
          | none => corrLetSB κ lps σ v v') &&
        corrLetSB κ lps (some v' :: σ) b e
    | none => corrLetSB κ lps (none :: σ) b e
  | _, _, _ => false

theorem termCorrL_of_check {κ : CId → KKey} {lps : List Nat} :
    ∀ (σ : Sig) (t : Term) (e : KExpr), corrLetSB κ lps σ t e = true → TermCorrL κ lps σ t e := by
  intro σ t
  induction t generalizing σ with
  | var i =>
    intro e h
    simp only [corrLetSB] at h
    split at h
    · rename_i e' he
      simp only [decide_eq_true_eq] at h
      subst h
      exact .var he
    · cases h
  | sort u =>
    intro e h; cases e <;> simp [corrLetSB] at h; exact .sort (univCorr_of_check _ _ h)
  | const c us =>
    intro e h
    cases e <;> simp only [corrLetSB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, Bool.false_eq_true] at h
    obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
    refine .const hlen fun i u l hu hl => univCorr_of_check _ _ ?_
    exact hall (u, l) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hu, hl⟩))
  | app f a m r ihf iha =>
    intro e h; cases e <;> simp [corrLetSB] at h; exact .app (ihf _ _ h.1) (iha _ _ h.2)
  | lam b d body ihd ihb =>
    intro e h; cases e <;> simp [corrLetSB] at h; exact .lam (ihd _ _ h.1) (ihb _ _ h.2)
  | pi b d c ihd ihc =>
    intro e h; cases e <;> simp [corrLetSB] at h; exact .pi (ihd _ _ h.1) (ihc _ _ h.2)
  | letE nonDep m r ty v b _ ihv ihb =>
    intro e h
    simp only [corrLetSB] at h
    split at h
    · rename_i v' hz
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, hb⟩ := h
      cases hsub : subAt0B v' e
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hv
        cases hcs : cloShapeB b e v'
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hv
          cases hws : witSite? b e with
          | none =>
            simp only [hws] at hv
            exact .letTyped hz hsub hcs hws (ihv _ _ hv) (ihb _ _ hb)
          | some p =>
            simp only [hws] at hv
            obtain ⟨Δ, cp⟩ := p
            obtain ⟨v1, hz1, _, _, hcp, _, _⟩ := witSite?_spec hws
            rw [hz] at hz1
            cases hz1
            subst hcp
            exact .letWit hz hws (ihv _ _ hv) (ihb _ _ hb)
        · simp only [hcs, ↓reduceIte] at hv
          cases b with
          | lam bz d body =>
            cases e with
            | lam A b' mb =>
              simp only [cloShapeB] at hcs
              exact .letClo hz hsub hcs (ihv _ _ hv) (ihb _ _ hb)
            | _ => simp [cloShapeB] at hcs
          | _ => simp [cloShapeB] at hcs
      · simp only [hsub, ↓reduceIte] at hv
        exact .letLive hz hsub (ihv _ _ hv) (ihb _ _ hb)
    · rename_i hz
      exact .letDead hz (ihb _ _ h)
  | proj s i x ih =>
    intro e h
    cases e <;> simp only [corrLetSB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, hx⟩ := h
    exact .proj (ih _ _ hx)
  | natLit n =>
    intro e h
    cases e with
    | lit l => cases l <;> simp [corrLetSB] at h; subst h; exact .natLit
    | _ => simp [corrLetSB] at h
  | strLit s =>
    intro e h
    cases e with
    | lit l => cases l <;> simp [corrLetSB] at h; subst h; exact .strLit
    | _ => simp [corrLetSB] at h

/-- Every term accepted by `corrStrSPB` is also accepted by `corrLetSB`. -/
theorem corrLetSB_of_corrStrSPB {κ : CId → KKey} {lps : List Nat} :
    ∀ (σ : Sig) (t : Term) (e : KExpr),
      corrStrSPB κ lps σ t e = true → corrLetSB κ lps σ t e = true := by
  intro σ t
  induction t generalizing σ with
  | var i => intro e h; exact h
  | sort u => intro e h; cases e <;> exact h
  | const c us => intro e h; cases e <;> exact h
  | app f a _ _ ihf iha =>
    intro e h
    cases e <;> simp only [corrStrSPB, corrLetSB, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ihf _ _ h.1, iha _ _ h.2⟩
  | lam _ d b ihd ihb =>
    intro e h
    cases e <;> simp only [corrStrSPB, corrLetSB, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ihd _ _ h.1, ihb _ _ h.2⟩
  | pi _ d c ihd ihc =>
    intro e h
    cases e <;> simp only [corrStrSPB, corrLetSB, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ihd _ _ h.1, ihc _ _ h.2⟩
  | proj s i x ih =>
    intro e h
    cases e <;> simp only [corrStrSPB, corrLetSB, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨h.1, ih _ _ h.2⟩
  | natLit n => intro e h; cases e with | lit l => cases l <;> exact h | _ => exact h
  | strLit s => intro e h; cases e with | lit l => cases l <;> exact h | _ => exact h
  | letE _ _ _ _ v b _ ihv ihb =>
    intro e h
    simp only [corrStrSPB, corrLetSB] at h ⊢
    cases hz : zcopy b e with
    | none => simp only [hz] at h ⊢; exact ihb _ _ h
    | some v' =>
      simp only [hz, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihb _ _ h.2⟩
      have hv := h.1
      cases h1 : subAt0B v' e with
      | true => simp only [h1, ↓reduceIte] at hv ⊢; exact ihv _ _ hv
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        cases h2 : cloShapeB b e v' with
        | true => simp only [h2, ↓reduceIte] at hv ⊢; exact ihv _ _ hv
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          cases h3 : witSite? b e with
          | none => simp [h3] at hv
          | some p => simp only [h3] at hv ⊢; exact ihv _ _ hv

/-! ## Parallel walks with `letTypedSite?` -/

/-- `evalSites` widened to also visit `letTypedSite?` values (in context `Γ`) when relevant. -/
def evalSitesL (ls : Levels) : List KExpr → Term → KExpr → List (List KExpr × KExpr × KExpr)
  | Γ, .app f a _ r, .app f' a' =>
    (Γ, f', a') :: evalSitesL ls Γ f f' ++ (if r.irrAt ls then [] else evalSitesL ls Γ a a')
  | Γ, .lam _ _ body, .lam d' body' _ => evalSitesL ls (d' :: Γ) body body'
  | Γ, .proj _ _ e, .proj _ _ e' => evalSitesL ls Γ e e'
  | Γ, .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if r.irrAt ls || !subAt0B v' e then [] else evalSitesL ls Γ v v'
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) => if r.irrAt ls then [] else evalSitesL ls (A :: Γ) v cp
      | none => []) ++
    ((match witSite? b e with
      | some (Δ, cp) => if r.irrAt ls then [] else evalSitesL ls (Δ.reverse ++ Γ) v cp
      | none => []) ++
    ((match letTypedSite? b e with
      | some v' => if r.irrAt ls then [] else evalSitesL ls Γ v v'
      | none => []) ++ evalSitesL ls Γ b e)))
  | _, _, _ => []

/-- `witDoms` widened to also collect witness domains inside `letTypedSite?` values. -/
def witDomsL : Term → KExpr → List KExpr
  | .app f a _ _, .app f' a' => witDomsL f f' ++ witDomsL a a'
  | .lam _ _ body, .lam _ body' _ => witDomsL body body'
  | .proj _ _ e, .proj _ _ e' => witDomsL e e'
  | .letE _ _ _ _ v b, e =>
    (match zcopy b e with | some v' => if subAt0B v' e then witDomsL v v' else [] | none => []) ++
    ((match cloSite? b e with | some (_, cp) => witDomsL v cp | none => []) ++
    ((match witSite? b e with | some (Δ, cp) => Δ ++ witDomsL v cp | none => []) ++
    ((match letTypedSite? b e with | some v' => witDomsL v v' | none => []) ++ witDomsL b e)))
  | _, _ => []

/-- A `letTyped` site recorded during walking a run term: its context, its kernel copy, the
profile set at which it is reached, and whether it is relevant at some profile of that set
(requiring `GradedBy` in addition to `DenotesIn`). -/
structure LetTypedSite where
  ctx : List KExpr
  expr : KExpr
  profs : List IxCC.Src.Profile
  needsGraded : Bool

/-- **All `letTyped` sites reached in a run term**, with their contexts, active profile sets,
and whether they may be evaluated as relevant `let`s. -/
def letTypedSitesP : List IxCC.Src.Profile → List KExpr → Term → KExpr → List LetTypedSite
  | P, Γ, .app f a _ r, .app f' a' =>
    letTypedSitesP P Γ f f' ++
      (let P' := P.filter fun prof => !r.irrP prof
       if P'.isEmpty then [] else letTypedSitesP P' Γ a a')
  | P, Γ, .lam _ _ body, .lam d' body' _ => letTypedSitesP P (d' :: Γ) body body'
  | P, Γ, .proj _ _ e, .proj _ _ e' => letTypedSitesP P Γ e e'
  | P, Γ, .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' =>
        if !subAt0B v' e then [] else
          let P' := P.filter fun prof => !r.irrP prof
          if P'.isEmpty then [] else letTypedSitesP P' Γ v v'
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else letTypedSitesP P' (A :: Γ) v cp
      | none => []) ++
    ((match witSite? b e with
      | some (Δ, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else letTypedSitesP P' (Δ.reverse ++ Γ) v cp
      | none => []) ++
    ((match letTypedSite? b e with
      | some v' =>
        let P' := P.filter fun prof => !r.irrP prof
        let here : LetTypedSite := ⟨Γ, v', P, !P'.isEmpty⟩
        here :: (if P'.isEmpty then [] else letTypedSitesP P' Γ v v')
      | none => []) ++ letTypedSitesP P Γ b e)))
  | _, _, _, _ => []

/-- `spinesPs` widened to also visit maximal spines inside relevant `letTypedSite?` values. -/
def spinesPsL : List IxCC.Src.Profile → List KExpr → Term → KExpr → List KExpr → List SpineAt
  | P, Γ, .app f a _ r, .app f' a', acc =>
    spinesPsL P Γ f f' (a' :: acc) ++
      (let P' := P.filter fun prof => !r.irrP prof
       if P'.isEmpty then [] else spinesPsL P' Γ a a' [])
  | P, Γ, .lam _ _ body, .lam d' body' m, acc =>
    spineHere P Γ (.lam d' body' m) acc ++ spinesPsL P (d' :: Γ) body body' []
  | P, Γ, .proj _ _ x, .proj s i x', acc =>
    spineHere P Γ (.proj s i x') acc ++ spinesPsL P Γ x x' []
  | P, Γ, .letE _ _ r _ v b, e, acc =>
    (match zcopy b e with
      | some v' =>
        if !subAt0B v' e then [] else
          let P' := P.filter fun prof => !r.irrP prof
          if P'.isEmpty then [] else spinesPsL P' Γ v v' []
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else spinesPsL P' (A :: Γ) v cp []
      | none => []) ++
    ((match witSite? b e with
      | some (Δ, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else spinesPsL P' (Δ.reverse ++ Γ) v cp []
      | none => []) ++
    ((match letTypedSite? b e with
      | some v' =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else spinesPsL P' Γ v v' []
      | none => []) ++ spinesPsL P Γ b e acc)))
  | P, Γ, _, e, acc => spineHere P Γ e acc

/-- `headRegimeSB1` over `spinesPsL`. -/
def headRegimeSBL1 (tab : KTab) (lps : List Nat) (p : Program) (env : KEnv) (κ : CId → KKey)
    (ann : IxCC.Src.Relevance.Ann) (c : CId) : Bool :=
  decide (lvlsOf p c ≤ maxDirectParams) && (runPairsB p env κ c).all fun x =>
    (spinesPsL (okProfiles p ann c) [] x.1 x.2 []).all fun sp =>
      match spineReadB tab headFuel sp.ctx sp.head sp.args.dropLast with
      | some ds => sp.profs.all fun prof => ds.all fun pw => pwAt lps prof pw == some false
      | none => false

/-- **`HeadRegimeL`, decided per maximal spine** (including `letTyped` values). -/
def headRegimeSBL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  let tab := KTab.of env
  Sl.all fun c => headRegimeSBL1 tab (lpsOf c) p env κ ann c

/-! ## Projection-extended direct type inference (`letInfer`, `letCheck`, `letSort`) -/

/-- Substitute a list of arguments `[a₀, …, a_{k-1}]` (outermost first) for bound variables
`k-1, …, 0` in `e` (`pushVals` / `pushAll` order). -/
def instMany : KExpr → List KExpr → KExpr
  | e, [] => e
  | e, a :: as => instMany (e.instantiate1Lift a as.length) as

/-- At every active profile, either `ss` is nonzero or `fs` is zero (`ProjTypeLaw`'s Prop guard). -/
def projSortOkB (x : DCtx) (ss fs : Level) : Bool :=
  x.profs.all fun prof =>
    pwAt x.lps prof (Level.zeronessOf ss) == some false ||
    pwAt x.lps prof (Level.zeronessOf fs) == some true

mutual

/-- **`dInfer` widened with structure projections (`.proj T i e0`)**, delegating `whnfD` and
`convD` directly to `DirectCheck`. -/
def letInfer (x : DCtx) : Nat → List KExpr → KExpr → Option KExpr
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i => (Γ[i]?).map (·.liftLooseBVars (i + 1) 0)
  | _ + 1, _, .const k us =>
    match x.find? k with
    | some ci =>
      if us.length == ci.toConstantVal.levelParams.length &&
          ci.toConstantVal.type.allLevelParamsDefined ci.toConstantVal.levelParams then
        some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else none
    | none => none
  | n + 1, Γ, .app f a =>
    match (Expr.app f a).getAppFn, (Expr.app f a).getAppArgs with
    | .lam D b _, a1 :: rest =>
      if letCheck x n Γ a1 D then letInfer x n Γ (Expr.mkAppN (b.instantiate1Lift a1 0) rest) else none
    | h, args =>
      match letInfer x n Γ h with
      | some T =>
        walkArgs (stepWith x.pwFalse (fun T => whnfD x n true Γ T)
          (fun a A => letCheck x n Γ a A) false) T args
      | none => none
  | n + 1, Γ, .proj T i e0 =>
    match letInfer x n Γ e0 with
    | some S =>
      match whnfD x n true Γ S, x.findProj? T i with
      | some S', some entry =>
        match S'.getAppFn with
        | .const T' us =>
          let ts := S'.getAppArgs
          if T' == T && us.length == entry.levelParams.length && ts.length == entry.numParams &&
              entry.structSort.allParamsDefined entry.levelParams &&
              entry.fieldSort.allParamsDefined entry.levelParams &&
              projSortOkB x (Level.subst entry.levelParams us entry.structSort)
                (Level.subst entry.levelParams us entry.fieldSort) then
            match x.find? T with
            | some ci =>
              if ci.toConstantVal.levelParams.length == us.length &&
                  ci.toConstantVal.type.allLevelParamsDefined ci.toConstantVal.levelParams &&
                  fitsWith (fun a A => letCheck x n Γ a A)
                    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) ts then
                some (instMany (entry.body.instantiateLevelParams entry.levelParams us) (ts ++ [e0]))
              else none
            | none => none
          else none
        | _ => none
      | _, _ => none
    | none => none
  | _ + 1, _, .lit (.natVal _) => some (.const natName [])
  | n + 1, Γ, .lit (.strVal s) => letInfer x n Γ (strLitToConstructor s)
  | _ + 1, _, .sort u => some (.sort (.succ u))
  | n + 1, Γ, .forallE A B m =>
    match letSort x n Γ A, letSort x n (A :: Γ) B with
    | some u, some v => if x.zeroAt m.pw v then some (.sort (.imax u v)) else none
    | _, _ => none
  | n + 1, Γ, .lam D b m =>
    if x.pwFalse m.pw then (letInfer x n (D :: Γ) b).map fun T => .forallE D T m else none
  | _ + 1, _, _ => none

/-- `T`'s sort using `letInfer` and `whnfD`. -/
def letSort (x : DCtx) : Nat → List KExpr → KExpr → Option Level
  | 0, _, _ => none
  | n + 1, Γ, T =>
    match letInfer x n Γ T with
    | some (.sort u) => some u
    | some S =>
      match whnfD x n true Γ S with
      | some (.sort u) => some u
      | _ => none
    | none => none

/-- **`a` checks against `A` in `Γ`** using `letInfer`, `whnfD`, and `convD`. -/
def letCheck (x : DCtx) : Nat → List KExpr → KExpr → KExpr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, .lam A1 b m1, A =>
    match headPi (fun A => whnfD x n true Γ A) A with
    | some (.forallE A2 B2 m2) =>
      convD x n Γ A1 A2 && x.pwEq m1.pw m2.pw && letCheck x n (A1 :: Γ) b B2
    | _ => false
  | n + 1, Γ, a, A =>
    match letInfer x n Γ a with
    | some T => convD x n Γ T A
    | none => false

end

/-! ## Unconditional denotation & gradedness deciders (`denotesExprB`, `typedGradedExprB`) -/

/-- **Decides `DenotesIn M φ Γ e`** unconditionally (for irrelevant `letTyped` copies, where
`GradedBy` is not needed): every constant is stored with matching level arity, every projection
is tabled or `0`/`1`, string literals require `strOk`, and every `λ`/`∀` either has nonzero
regime (`pwFalse`) or proves its body is a proof / `Prop` via `letInfer`/`letSort`/`zeroAt`. -/
def denotesExprB (x : DCtx) (strOk : Bool) (n : Nat) : List KExpr → KExpr → Bool
  | _, .bvar _ => true
  | _, .sort _ => true
  | _, .const k us =>
    match x.find? k with
    | some ci => us.length == ci.toConstantVal.levelParams.length
    | none => false
  | _, .lit (.natVal _) => true
  | _, .lit (.strVal _) => strOk
  | Γ, .proj T i e0 =>
    ((x.findProj? T i).isSome || i == 0 || i == 1) && denotesExprB x strOk n Γ e0
  | Γ, .app f a => denotesExprB x strOk n Γ f && denotesExprB x strOk n Γ a
  | Γ, .lam ty body m =>
    denotesExprB x strOk n Γ ty && denotesExprB x strOk n (ty :: Γ) body &&
    (x.pwFalse m.pw ||
      match letInfer x n (ty :: Γ) body with
      | some T =>
        match letSort x n (ty :: Γ) T with
        | some u => x.zeroAt m.pw u
        | none => false
      | none => false)
  | Γ, .forallE ty body m =>
    denotesExprB x strOk n Γ ty && denotesExprB x strOk n (ty :: Γ) body &&
    (x.pwFalse m.pw ||
      match letSort x n (ty :: Γ) body with
      | some u => x.zeroAt m.pw u
      | none => false)
  | _, .fvar _ _ => false
  | _, .letE _ _ _ _ => false

/-- **Decides the `GradedBy` side condition at one application `(.app f a)`** (given that `f`
and `a` denote): either `letInfer` infers `f`'s type as a `∀`-product (via `headPi`/`whnfD`) and
`letCheck` checks `a` against its domain, OR `f = .lam D b m` and `letCheck` checks `a` against
`D`. -/
def appGradedB (x : DCtx) (n : Nat) (Γ : List KExpr) (f a : KExpr) : Bool :=
  (match letInfer x n Γ f with
   | some T =>
     match headPi (fun T => whnfD x n true Γ T) T with
     | some (.forallE A _ _) => letCheck x n Γ a A
     | _ => false
   | none => false) ||
  (match f with
   | .lam D _ _ => letCheck x n Γ a D
   | _ => false)

/-- **Decides BOTH `DenotesIn M φ Γ e` AND `GradedIn M φ Γ e`** unconditionally (for relevant
`letTyped` copies). -/
def typedGradedExprB (x : DCtx) (strOk : Bool) (n : Nat) : List KExpr → KExpr → Bool
  | _, .bvar _ => true
  | _, .sort _ => true
  | _, .const k us =>
    match x.find? k with
    | some ci => us.length == ci.toConstantVal.levelParams.length
    | none => false
  | _, .lit (.natVal _) => true
  | _, .lit (.strVal _) => strOk
  | Γ, .proj T i e0 =>
    ((x.findProj? T i).isSome || i == 0 || i == 1) && typedGradedExprB x strOk n Γ e0
  | Γ, .app f a =>
    typedGradedExprB x strOk n Γ f && typedGradedExprB x strOk n Γ a && appGradedB x n Γ f a
  | Γ, .lam ty body m =>
    typedGradedExprB x strOk n Γ ty && typedGradedExprB x strOk n (ty :: Γ) body &&
    (x.pwFalse m.pw ||
      match letInfer x n (ty :: Γ) body with
      | some T =>
        match letSort x n (ty :: Γ) T with
        | some u => x.zeroAt m.pw u
        | none => false
      | none => false)
  | Γ, .forallE ty body m =>
    typedGradedExprB x strOk n Γ ty && typedGradedExprB x strOk n (ty :: Γ) body &&
    (x.pwFalse m.pw ||
      match letSort x n (ty :: Γ) body with
      | some u => x.zeroAt m.pw u
      | none => false)
  | _, .fvar _ _ => false
  | _, .letE _ _ _ _ => false

/-- Check every `letTyped` site reached in constant `c`'s run pairs. -/
def letTypedCheck1 (tab : KTab) (strOk : Bool) (lps : List Nat) (p : Program) (env : KEnv)
    (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann) (c : CId) : Bool :=
  let P := okProfiles p ann c
  if P.isEmpty then true
  else
    decide (lvlsOf p c ≤ maxDirectParams) &&
    (runPairsB p env κ c).all fun x =>
      (letTypedSitesP P [] x.1 x.2).all fun site =>
        let ctx : DCtx := { tab, lps, profs := site.profs }
        if site.needsGraded then typedGradedExprB ctx strOk directFuel site.ctx site.expr
        else denotesExprB ctx strOk directFuel site.ctx site.expr

/-- **Route M (`letTyped`) check across `Sl`**: vacuous (`true` in O(1) per constant) when no
`letTyped` site occurs; otherwise checks unconditional denotation (and gradedness when relevant)
for every `letTyped` copy in every run pair of `Sl`. -/
def letTypedCheckB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  let tab := KTab.of env
  let strOk := strBasisPB env
  Sl.all fun c => letTypedCheck1 tab strOk (lpsOf c) p env κ ann c

/-! ## Widened correspondence & witness conjuncts for `letTyped` -/

def eqnCorrLetB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.eqn thm body) =>
    match eqnData? env (κ c) (κ thm) with
    | some d => corrLetSB κ (lpsOf c) [] body d.body
    | none => false
  | _ => true

def valueCorrLetB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (c : CId) : Bool :=
  match p.table.resolveOf c, p.decl? c, env.find? (κ c) with
  | none, some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) =>
    corrLetSB κ (lpsOf c) [] v val
  | _, _, _ => true

def letWitLB (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.eqn thm body) =>
    match eqnData? env (κ c) (κ thm) with
    | some d => (witDomsL body d.body).all (witnessB env)
    | none => false
  | none =>
    match p.decl? c, env.find? (κ c) with
    | some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) =>
      (witDomsL v val).all (witnessB env)
    | _, _ => true
  | _ => true


/-! ## The Pc family with the typed-let correspondence (`groundCheckWPL`)

The default family's check with the `let` correspondence read by `corrLetSB`: a `let` whose copy
is at none of the three syntactic placements (depth 0, closure capture, witnessed λ path) is
related in the `let`'s own context, and `letTypedCheckB` decides that each such copy denotes there
(and, where the `let` is relevant, has a graded reading). -/

/-- **The conjuncts of the Pc family with the typed-let correspondence**: `checkPartsWP` with
`"eqnCorr"`, `"valueCorr"` and `"letWit"` read through `corrLetSB` and `witDomsL`, plus
`"letTyped"` (`letTypedCheckB`). -/
def checkPartsWPL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  ((checkPartsWP p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "eqnCorr" then ("eqnCorrLet", Sl.all (eqnCorrLetB p env κ lpsOf))
    else if nb.1 = "valueCorr" then ("valueCorrLet", Sl.all (valueCorrLetB p env κ lpsOf))
    else if nb.1 = "letWit" then ("letWitL", Sl.all (letWitLB p env κ))
    else nb) ++
  [("letTyped", letTypedCheckB p env κ lpsOf ann Sl)]

/-- **The Pc family's check with the typed-let correspondence**: `checkPartsWPL` and
`punitSortB` on `Sl`. -/
def groundCheckWPL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  (checkPartsWPL p env κ lpsOf ann Sl).all (·.2) && Sl.all (punitSortB p env κ)

/-! ## `.csimp` + `Quot` widened typed-let check -/

/-- **The typed-let conjuncts widened for `.csimp` and `Quot`**: `checkPartsWPL` with
`"noCsimp"` replaced by `"csimpOk"` (`csimpOkAllB`), `"declOk"` replaced by `"declOkQuot"`
(`declOkWithQuotB`), plus `"quotOk"` (`quotOkAllB`) and `"csimpOkClosed"` (`csimpOkClosedB`). -/
def checkPartsWPLCsimpQuot (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  ((checkPartsWPL p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "noCsimp" then ("csimpOk", csimpOkAllB p env κ lpsOf Sl)
    else if nb.1 = "declOk" then ("declOkQuot", Sl.all (declOkWithQuotB p env κ admittedClasses))
    else nb) ++
  [("quotOk", quotOkAllB p env κ lpsOf Sl),
   ("csimpOkClosed", csimpOkClosedB p ann Sl)]

/-- **The typed-let check widened for `.csimp` and `Quot`**: `checkPartsWPLCsimpQuot` and
`punitSortB` on `Sl`. -/
def groundCheckWPLCsimpQuot (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  (checkPartsWPLCsimpQuot p env κ lpsOf ann Sl).all (·.2) && Sl.all (punitSortB p env κ)

end IxCC.Grounding
