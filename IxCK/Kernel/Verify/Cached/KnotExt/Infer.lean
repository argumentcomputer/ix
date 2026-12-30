module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs

public section

/-!
# Closed-extension invariance of `coreKnotI`: inference bodies

Proves closed-extension result/state agreement and `constsResolveFP`/`StateClosed`
preservation for `inferSpineI`, `inferSpineIOI`, `inferLamsOutI`, `inferLamsLeafI`,
`inferLamsI`, `inferPisOutI`, `inferPisLeafI`, `inferPisI`, `inferBodyI`, and
`inferBodyIOI` (at `(coreKnotI mode fe F).ioView`).
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Private `CoreFnsI` extension relation and monadic combinators -/

/-- Closed-extension agreement and closure preservation for an arbitrary pair of
`CoreFnsI` records, closed under `CoreFnsI.ioView`. -/
private structure CoreFnsExt (fe₁ : FEnv md) (r₁ r₂ : CoreFnsI md) : Prop where
  whnfCore : ∀ (cheap : Bool) (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    r₁.whnfCore cheap d e s = r₂.whnfCore cheap d e s ∧
    (∀ r s', r₁.whnfCore cheap d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  whnf : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    r₁.whnf d e s = r₂.whnf d e s ∧
    (∀ r s', r₁.whnf d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  infer : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    r₁.infer d e s = r₂.infer d e s ∧
    (∀ r s', r₁.infer d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  inferIO : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    r₁.inferIO d e s = r₂.inferIO d e s ∧
    (∀ r s', r₁.inferIO d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  annotate : ∀ (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    r₁.annotate d e s = r₂.annotate d e s ∧
    (∀ r s', r₁.annotate d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  defeq : ∀ (d : Nat) (a b : Expr md) (s : CState md),
    constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
    r₁.defeq d a b s = r₂.defeq d a b s ∧
    (∀ b' s', r₁.defeq d a b s = .ok (b', s') →
      StateClosed fe₁ s')

private theorem CoreFnsExt.ofKnot {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) :
    CoreFnsExt fe₁ (coreKnotI mode fe₁ F) (coreKnotI mode fe₂ F) where
  whnfCore := ih.whnfCore
  whnf := ih.whnf
  infer := ih.infer
  inferIO := ih.inferIO
  annotate := ih.annotate
  defeq := ih.defeq

private theorem CoreFnsExt.ioView {fe₁ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) :
    CoreFnsExt fe₁ r₁.ioView r₂.ioView where
  whnfCore := hr.whnfCore
  whnf := hr.whnf
  infer := hr.inferIO
  inferIO := hr.inferIO
  annotate := hr.annotate
  defeq := hr.defeq

private theorem bind_ext {fe₁ : FEnv md} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x₁ x₂ : (CheckCM md) α} {f₁ f₂ : α → (CheckCM md) β} {st : CState md}
    (hx : x₁ st = x₂ st ∧ ∀ a st₁, x₁ st = .ok (a, st₁) → P a ∧ StateClosed fe₁ st₁)
    (hf : ∀ a st₁, P a → StateClosed fe₁ st₁ →
      f₁ a st₁ = f₂ a st₁ ∧ ∀ b st₂, f₁ a st₁ = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) :
    (x₁ >>= f₁) st = (x₂ >>= f₂) st ∧
    (∀ b st₂, (x₁ >>= f₁) st = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ st with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨a, st₁⟩ := p
    obtain ⟨ha, hst₁⟩ := hx.2 a st₁ h
    exact hf a st₁ ha hst₁

private theorem bind_ext_state {fe₁ : FEnv md} {α β : Type} {Q : β → Prop}
    {x₁ x₂ : (CheckCM md) α} {f₁ f₂ : α → (CheckCM md) β} {st : CState md}
    (hx : x₁ st = x₂ st ∧ ∀ a st₁, x₁ st = .ok (a, st₁) → StateClosed fe₁ st₁)
    (hf : ∀ a st₁, StateClosed fe₁ st₁ →
      f₁ a st₁ = f₂ a st₁ ∧ ∀ b st₂, f₁ a st₁ = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) :
    (x₁ >>= f₁) st = (x₂ >>= f₂) st ∧
    (∀ b st₂, (x₁ >>= f₁) st = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) :=
  bind_ext (P := fun _ => True) ⟨hx.1, fun a st₁ h => ⟨trivial, hx.2 a st₁ h⟩⟩
    (fun a st₁ _ hst₁ => hf a st₁ hst₁)

private theorem pure_bind_ext {fe₁ : FEnv md} {α β : Type} {Q : β → Prop}
    {a : α} {f₁ f₂ : α → (CheckCM md) β} {st : CState md}
    (hf : f₁ a st = f₂ a st ∧ ∀ b st', f₁ a st = .ok (b, st') → Q b ∧ StateClosed fe₁ st') :
    (pure a >>= f₁) st = (pure a >>= f₂) st ∧
    (∀ b st', (pure a >>= f₁) st = .ok (b, st') → Q b ∧ StateClosed fe₁ st') :=
  hf

private theorem pure_expr_ext {fe₁ : FEnv md} {a : Expr md} {st : CState md}
    (ha : constsResolveFP fe₁ a = true) (hst : StateClosed fe₁ st) :
    (pure a : (CheckCM md) (Expr md)) st = (pure a : (CheckCM md) (Expr md)) st ∧
    (∀ r st', (pure a : (CheckCM md) (Expr md)) st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  ⟨rfl, fun _ _ h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨ha, hst⟩⟩

private theorem constsResolveFP_push {fe : FEnv md} {fvs : Array (Expr md)} {fv : Expr md}
    (hfvs : ∀ x ∈ fvs.toList, constsResolveFP fe x = true)
    (hfv : constsResolveFP fe fv = true) :
    ∀ x ∈ (fvs.push fv).toList, constsResolveFP fe x = true := by
  intro x hx
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with h1 | rfl
  · exact hfvs x h1
  · exact hfv

private theorem constsResolveFP_singleton {fe : FEnv md} {fv : Expr md}
    (hfv : constsResolveFP fe fv = true) :
    ∀ x ∈ (#[fv] : Array (Expr md)).toList, constsResolveFP fe x = true := by
  intro x hx
  simp only [List.mem_singleton] at hx
  rw [hx]
  exact hfv

private theorem ensureSortI_ext_rec {fe₁ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    ensureSortI r₁ d e s = ensureSortI r₂ d e s ∧
    (∀ u s', ensureSortI r₁ d e s = .ok (u, s') → StateClosed fe₁ s') := by
  unfold ensureSortI
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  obtain ⟨hwEq, hwCl⟩ := hr.whnf d e s he hs
  rw [hwEq]
  refine ⟨rfl, fun u s' hrun => ?_⟩
  cases hw : r₂.whnf d e s with
  | error err => rw [hw] at hrun; exact nomatch hrun
  | ok p =>
    obtain ⟨w, s₁⟩ := p
    rw [hw] at hrun
    have hs₁ := (hwCl w s₁ (hwEq.trans hw)).2
    cases w with
    | sort u' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact hs₁
    | _ => exact nomatch hrun

/-! ## Spine inference: `inferSpineI` and `inferSpineIOI` -/

private theorem inferSpineI_ext_rec {fe₁ fe₂ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d : Nat} {ty : Expr md}
    {args : Array (Expr md)} {s i : Nat} {st : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hst : StateClosed fe₁ st) :
    inferSpineI r₁ fe₁ d ty args s i st = inferSpineI r₂ fe₂ d ty args s i st ∧
    (∀ r st', inferSpineI r₁ fe₁ d ty args s i st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') := by
  rw [inferSpineI, inferSpineI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    have ha : constsResolveFP fe₁ args[i] = true :=
      hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    cases ty
    case forallE dom body _mt =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty
      have hdom' : constsResolveFP fe₁ (Expr.instantiateRevRange dom args s i) = true :=
        constsResolveFP_instantiateRevRange hty.1 hargs
      dsimp only
      refine bind_ext (hr.infer d args[i] st ha hst) fun ta st₁ hta hst₁ => ?_
      refine bind_ext_state (hr.defeq d ta _ st₁ hta hdom' hst₁) fun b st₂ hst₂ => ?_
      cases b with
      | false => exact ⟨rfl, fun _ _ h => nomatch h⟩
      | true => exact inferSpineI_ext_rec hr hty.2 hargs hst₂
    all_goals
      have hty' : constsResolveFP fe₁ (Expr.instantiateRevRange _ args s i) = true :=
        constsResolveFP_instantiateRevRange hty hargs
      dsimp only
      refine bind_ext (hr.whnf d _ st hty' hst) fun w st₁ hw hst₁ => ?_
      cases w with
      | forallE dom body _mt =>
        simp only [constsResolveFP_forallE, Bool.and_eq_true] at hw
        refine bind_ext (hr.infer d args[i] st₁ ha hst₁) fun ta st₂ hta hst₂ => ?_
        refine bind_ext_state (hr.defeq d ta dom st₂ hta hw.1 hst₂) fun b st₃ hst₃ => ?_
        cases b with
        | false => exact ⟨rfl, fun _ _ h => nomatch h⟩
        | true => exact inferSpineI_ext_rec hr hw.2 hargs hst₃
      | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
  · rw [dif_neg hi, dif_neg hi]
    exact pure_expr_ext (constsResolveFP_instantiateRevRange hty hargs) hst
termination_by args.size - i

/-- `inferSpineI` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`
and `StateClosed fe₁` under `KnotExtAt`. -/
theorem inferSpineI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {ty : Expr md}
    {args : Array (Expr md)} {s i : Nat} {st : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hst : StateClosed fe₁ st) :
    inferSpineI (coreKnotI mode fe₁ F) fe₁ d ty args s i st =
      inferSpineI (coreKnotI mode fe₂ F) fe₂ d ty args s i st ∧
    (∀ r st', inferSpineI (coreKnotI mode fe₁ F) fe₁ d ty args s i st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  inferSpineI_ext_rec (CoreFnsExt.ofKnot ih) hty hargs hst

private theorem inferSpineIOI_ext_rec {mode : CheckMode} {fe₁ fe₂ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d : Nat} {ty : Expr md}
    {args : Array (Expr md)} {s i : Nat} {st : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hst : StateClosed fe₁ st) :
    inferSpineIOI mode r₁ fe₁ d ty args s i st = inferSpineIOI mode r₂ fe₂ d ty args s i st ∧
    (∀ r st', inferSpineIOI mode r₁ fe₁ d ty args s i st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') := by
  rw [inferSpineIOI, inferSpineIOI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    have ha : constsResolveFP fe₁ args[i] = true :=
      hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    cases ty
    case forallE dom body mt =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty
      dsimp only
      by_cases hskip : mode.ioSkip mt.pw = true
      · rw [if_pos hskip, if_pos hskip]
        exact inferSpineIOI_ext_rec hr hty.2 hargs hst
      · rw [if_neg hskip, if_neg hskip]
        have hdom' : constsResolveFP fe₁ (Expr.instantiateRevRange dom args s i) = true :=
          constsResolveFP_instantiateRevRange hty.1 hargs
        refine bind_ext (hr.infer d args[i] st ha hst) fun ta st₁ hta hst₁ => ?_
        refine bind_ext_state (hr.defeq d ta _ st₁ hta hdom' hst₁) fun b st₂ hst₂ => ?_
        cases b with
        | false => exact ⟨rfl, fun _ _ h => nomatch h⟩
        | true => exact inferSpineIOI_ext_rec hr hty.2 hargs hst₂
    all_goals
      have hty' : constsResolveFP fe₁ (Expr.instantiateRevRange _ args s i) = true :=
        constsResolveFP_instantiateRevRange hty hargs
      dsimp only
      refine bind_ext (hr.whnf d _ st hty' hst) fun w st₁ hw hst₁ => ?_
      cases w with
      | forallE dom body mt =>
        simp only [constsResolveFP_forallE, Bool.and_eq_true] at hw
        dsimp only
        by_cases hskip : mode.ioSkip mt.pw = true
        · rw [if_pos hskip, if_pos hskip]
          exact inferSpineIOI_ext_rec hr hw.2 hargs hst₁
        · rw [if_neg hskip, if_neg hskip]
          refine bind_ext (hr.infer d args[i] st₁ ha hst₁) fun ta st₂ hta hst₂ => ?_
          refine bind_ext_state (hr.defeq d ta dom st₂ hta hw.1 hst₂) fun b st₃ hst₃ => ?_
          cases b with
          | false => exact ⟨rfl, fun _ _ h => nomatch h⟩
          | true => exact inferSpineIOI_ext_rec hr hw.2 hargs hst₃
      | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
  · rw [dif_neg hi, dif_neg hi]
    exact pure_expr_ext (constsResolveFP_instantiateRevRange hty hargs) hst
termination_by args.size - i

/-- `inferSpineIOI` at `(coreKnotI mode fe F).ioView` agrees on `fe₁` vs `fe₂`
and preserves `constsResolveFP fe₁` and `StateClosed fe₁` under `KnotExtAt`. -/
theorem inferSpineIOI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {ty : Expr md}
    {args : Array (Expr md)} {s i : Nat} {st : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hst : StateClosed fe₁ st) :
    inferSpineIOI mode (coreKnotI mode fe₁ F).ioView fe₁ d ty args s i st =
      inferSpineIOI mode (coreKnotI mode fe₂ F).ioView fe₂ d ty args s i st ∧
    (∀ r st', inferSpineIOI mode (coreKnotI mode fe₁ F).ioView fe₁ d ty args s i st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  inferSpineIOI_ext_rec (CoreFnsExt.ofKnot ih).ioView hty hargs hst

/-! ## Lambda telescope inference: `inferLamsOutI`, `inferLamsLeafI`, `inferLamsI` -/

/-- `inferLamsOutI` preserves `constsResolveFP fe` and `StateClosed fe`.
(It takes neither `r` nor `fe`, so extension agreement is `rfl`.) -/
theorem inferLamsOutI_ext {mode : CheckMode} {fe : FEnv md} {d j : Nat}
    {stk : List (InferLamEntry md)} {cur : Expr md} {prevPw : PropWhen} {st : CState md}
    (hstk : ∀ p ∈ stk, constsResolveFP fe p.1 = true)
    (hcur : constsResolveFP fe cur = true) (hst : StateClosed fe st) :
    ∀ r st', inferLamsOutI mode d stk j cur prevPw st = .ok (r, st') →
      constsResolveFP fe r = true ∧ StateClosed fe st' := by
  induction stk generalizing j cur prevPw st with
  | nil =>
    intro r st' hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hcur, hst⟩
  | cons entry rest ih =>
    obtain ⟨tyo, mb⟩ := entry
    intro r st' hrun
    unfold inferLamsOutI at hrun
    dsimp only [abstractRangeM] at hrun
    by_cases hbad : (mode.verifiedChecks && !(mb.pw == prevPw)) = true
    · rw [if_pos hbad] at hrun
      exact nomatch hrun
    · rw [if_neg hbad] at hrun
      simp only [pure_bind] at hrun
      have htyo : constsResolveFP fe tyo = true := hstk (tyo, mb) List.mem_cons_self
      have hrest : ∀ p ∈ rest, constsResolveFP fe p.1 = true :=
        fun p hp => hstk p (List.mem_cons_of_mem _ hp)
      have hnode : constsResolveFP fe (Expr.forallE (Expr.abstractRangeC tyo d j) cur mb) = true := by
        simp only [constsResolveFP_forallE, Bool.and_eq_true]
        exact ⟨constsResolveFP_abstractRangeC htyo, hcur⟩
      exact ih hrest hnode hst r st' hrun

private theorem inferLamsLeafI_ext_rec {mode : CheckMode} {fe₁ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (InferLamEntry md)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hst : StateClosed fe₁ st) :
    inferLamsLeafI mode r₁ d t k fvs stk st = inferLamsLeafI mode r₂ d t k fvs stk st ∧
    (∀ r st', inferLamsLeafI mode r₁ d t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') := by
  unfold inferLamsLeafI
  dsimp only [instListRevM, abstractRangeM]
  apply pure_bind_ext
  have hob : constsResolveFP fe₁ (Expr.instantiateRev t fvs 0) = true :=
    constsResolveFP_instantiateRev ht hfvs
  refine bind_ext (hr.infer (d + k) _ st hob hst) fun bt st₁ hbt hst₁ => ?_
  have hcur : constsResolveFP fe₁ (Expr.abstractRangeC bt d k) = true :=
    constsResolveFP_abstractRangeC hbt
  cases t
  case lam ty body mbT =>
    refine ⟨rfl, fun r st' hrun => ?_⟩
    simp only [pure_bind] at hrun
    exact inferLamsOutI_ext hstk hcur hst₁ r st' hrun
  all_goals
    dsimp only
    by_cases hv : mode.verifiedChecks = true
    · rw [if_pos hv, if_pos hv]
      refine bind_ext (hr.inferIO (d + k) bt st₁ hbt hst₁) fun btt st₂ hbtt hst₂ => ?_
      refine bind_ext (hr.whnf (d + k) btt st₂ hbtt hst₂) fun wbtt st₃ _ hst₃ => ?_
      refine ⟨rfl, fun r st' hrun => ?_⟩
      cases wbtt with
      | sort vb =>
        cases stk with
        | nil =>
          simp only [pure_bind] at hrun
          exact inferLamsOutI_ext hstk hcur hst₃ r st' hrun
        | cons hd tl =>
          obtain ⟨ty₀, mb₀⟩ := hd
          dsimp only at hrun
          rw [pure_bind] at hrun
          by_cases hpv : (Level.zeronessOf vb == mb₀.pw) = true
          · rw [if_pos hpv] at hrun
            simp only [pure_bind] at hrun
            exact inferLamsOutI_ext hstk hcur hst₃ r st' hrun
          · rw [if_neg hpv] at hrun
            exact nomatch hrun
      | _ => exact nomatch hrun
    · rw [if_neg hv, if_neg hv]
      refine ⟨rfl, fun r st' hrun => ?_⟩
      simp only [pure_bind] at hrun
      exact inferLamsOutI_ext hstk hcur hst₁ r st' hrun

/-- `inferLamsLeafI` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`
and `StateClosed fe₁` under `KnotExtAt`. -/
theorem inferLamsLeafI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (InferLamEntry md)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hst : StateClosed fe₁ st) :
    inferLamsLeafI mode (coreKnotI mode fe₁ F) d t k fvs stk st =
      inferLamsLeafI mode (coreKnotI mode fe₂ F) d t k fvs stk st ∧
    (∀ r st', inferLamsLeafI mode (coreKnotI mode fe₁ F) d t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  inferLamsLeafI_ext_rec (CoreFnsExt.ofKnot ih) ht hfvs hstk hst

private theorem inferLamsI_ext_rec {mode : CheckMode} {fe₁ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d fuel : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (InferLamEntry md)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hst : StateClosed fe₁ st) :
    inferLamsI mode r₁ d fuel t k fvs stk st = inferLamsI mode r₂ d fuel t k fvs stk st ∧
    (∀ r st', inferLamsI mode r₁ d fuel t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') := by
  induction fuel generalizing t k fvs stk st with
  | zero =>
    unfold inferLamsI
    exact inferLamsLeafI_ext_rec hr ht hfvs hstk hst
  | succ fuel ih =>
    unfold inferLamsI
    cases t
    case lam ty body mb =>
      simp only [constsResolveFP_lam, Bool.and_eq_true] at ht
      dsimp only [instListRevM]
      apply pure_bind_ext
      have htyo : constsResolveFP fe₁ (Expr.instantiateRev ty fvs 0) = true :=
        constsResolveFP_instantiateRev ht.1 hfvs
      refine bind_ext (hr.infer (d + k) _ st htyo hst) fun tty st₁ htty hst₁ => ?_
      refine bind_ext (hr.whnf (d + k) tty st₁ htty hst₁) fun wtty st₂ _ hst₂ => ?_
      cases wtty with
      | sort _ =>
        dsimp only
        apply pure_bind_ext
        have hfvs' : ∀ fv ∈ (fvs.push (Expr.fvar (d + k) (Expr.instantiateRev ty fvs 0))).toList,
            constsResolveFP fe₁ fv = true :=
          constsResolveFP_push hfvs htyo
        have hstk' : ∀ p ∈ (Expr.instantiateRev ty fvs 0, mb) :: stk,
            constsResolveFP fe₁ p.1 = true := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact htyo
          · exact hstk p hmem
        exact ih ht.2 hfvs' hstk' hst₂
      | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
    all_goals
      exact inferLamsLeafI_ext_rec hr ht hfvs hstk hst

/-- `inferLamsI` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`
and `StateClosed fe₁` under `KnotExtAt`. -/
theorem inferLamsI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d fuel : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (InferLamEntry md)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hst : StateClosed fe₁ st) :
    inferLamsI mode (coreKnotI mode fe₁ F) d fuel t k fvs stk st =
      inferLamsI mode (coreKnotI mode fe₂ F) d fuel t k fvs stk st ∧
    (∀ r st', inferLamsI mode (coreKnotI mode fe₁ F) d fuel t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  inferLamsI_ext_rec (CoreFnsExt.ofKnot ih) ht hfvs hstk hst

/-! ## Pi telescope inference: `inferPisOutI`, `inferPisLeafI`, `inferPisI` -/

/-- `inferPisOutI` preserves `StateClosed fe`.
(It takes neither `r` nor `fe`, so extension agreement is `rfl`.) -/
theorem inferPisOutI_ext {mode : CheckMode} {fe : FEnv md}
    {stk : List (Level × PropWhen)} {v : Level} {pv : PropWhen} {st : CState md}
    (hst : StateClosed fe st) :
    ∀ u st', inferPisOutI mode stk v pv st = .ok (u, st') →
      StateClosed fe st' := by
  induction stk generalizing v st with
  | nil =>
    intro u st' hrun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact hst
  | cons entry rest ih =>
    obtain ⟨u₀, pw⟩ := entry
    intro u st' hrun
    unfold inferPisOutI at hrun
    by_cases hbad : (mode.verifiedChecks && !(pv == pw)) = true
    · rw [if_pos hbad] at hrun
      exact nomatch hrun
    · rw [if_neg hbad] at hrun
      dsimp only [bind, StateT.bind, Except.bind] at hrun
      cases hint : internLM (.imax u₀ v) st with
      | error err => rw [hint] at hrun; exact nomatch hrun
      | ok p =>
        obtain ⟨v', st₁⟩ := p
        rw [hint] at hrun
        exact ih (internLM_stateClosed hst hint) u st' hrun

private theorem inferPisLeafI_ext_rec {mode : CheckMode} {fe₁ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (Level × PropWhen)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hst : StateClosed fe₁ st) :
    inferPisLeafI mode r₁ d t k fvs stk st = inferPisLeafI mode r₂ d t k fvs stk st ∧
    (∀ r st', inferPisLeafI mode r₁ d t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') := by
  unfold inferPisLeafI
  dsimp only [instListRevM]
  apply pure_bind_ext
  have hob : constsResolveFP fe₁ (Expr.instantiateRev t fvs 0) = true :=
    constsResolveFP_instantiateRev ht hfvs
  refine bind_ext (hr.infer (d + k) _ st hob hst) fun bt st₁ hbt hst₁ => ?_
  refine bind_ext (hr.whnf (d + k) bt st₁ hbt hst₁) fun wbt st₂ _ hst₂ => ?_
  cases wbt with
  | sort v =>
    refine bind_ext_state ⟨rfl, inferPisOutI_ext hst₂⟩ fun iv st₃ hst₃ => ?_
    exact pure_expr_ext rfl hst₃
  | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩

/-- `inferPisLeafI` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`
and `StateClosed fe₁` under `KnotExtAt`. -/
theorem inferPisLeafI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (Level × PropWhen)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hst : StateClosed fe₁ st) :
    inferPisLeafI mode (coreKnotI mode fe₁ F) d t k fvs stk st =
      inferPisLeafI mode (coreKnotI mode fe₂ F) d t k fvs stk st ∧
    (∀ r st', inferPisLeafI mode (coreKnotI mode fe₁ F) d t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  inferPisLeafI_ext_rec (CoreFnsExt.ofKnot ih) ht hfvs hst

private theorem inferPisI_ext_rec {mode : CheckMode} {fe₁ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hr : CoreFnsExt fe₁ r₁ r₂) {d fuel : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (Level × PropWhen)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hst : StateClosed fe₁ st) :
    inferPisI mode r₁ d fuel t k fvs stk st = inferPisI mode r₂ d fuel t k fvs stk st ∧
    (∀ r st', inferPisI mode r₁ d fuel t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') := by
  induction fuel generalizing t k fvs stk st with
  | zero =>
    unfold inferPisI
    exact inferPisLeafI_ext_rec hr ht hfvs hst
  | succ fuel ih =>
    unfold inferPisI
    cases t
    case forallE ty body mb =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at ht
      dsimp only [instListRevM]
      apply pure_bind_ext
      have htyo : constsResolveFP fe₁ (Expr.instantiateRev ty fvs 0) = true :=
        constsResolveFP_instantiateRev ht.1 hfvs
      refine bind_ext (hr.infer (d + k) _ st htyo hst) fun tty st₁ htty hst₁ => ?_
      refine bind_ext (hr.whnf (d + k) tty st₁ htty hst₁) fun wtty st₂ _ hst₂ => ?_
      cases wtty with
      | sort u =>
        dsimp only
        apply pure_bind_ext
        have hfvs' : ∀ fv ∈ (fvs.push (Expr.fvar (d + k) (Expr.instantiateRev ty fvs 0))).toList,
            constsResolveFP fe₁ fv = true :=
          constsResolveFP_push hfvs htyo
        exact ih ht.2 hfvs' hst₂
      | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
    all_goals
      exact inferPisLeafI_ext_rec hr ht hfvs hst

/-- `inferPisI` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`
and `StateClosed fe₁` under `KnotExtAt`. -/
theorem inferPisI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d fuel : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (Level × PropWhen)} {st : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ fv ∈ fvs.toList, constsResolveFP fe₁ fv = true)
    (hst : StateClosed fe₁ st) :
    inferPisI mode (coreKnotI mode fe₁ F) d fuel t k fvs stk st =
      inferPisI mode (coreKnotI mode fe₂ F) d fuel t k fvs stk st ∧
    (∀ r st', inferPisI mode (coreKnotI mode fe₁ F) d fuel t k fvs stk st = .ok (r, st') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ st') :=
  inferPisI_ext_rec (CoreFnsExt.ofKnot ih) ht hfvs hst

/-! ## Inference bodies: `inferBodyI` and `inferBodyIOI` -/

private theorem inferBodyI_ext_rec {mode : CheckMode} {fe₁ fe₂ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hExt : ClosedExt fe₁ fe₂) (hr : CoreFnsExt fe₁ r₁ r₂)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    inferBodyI mode r₁ fe₁ d e s = inferBodyI mode r₂ fe₂ d e s ∧
    (∀ r s', inferBodyI mode r₁ fe₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  cases e with
  | sort u =>
    unfold inferBodyI
    dsimp only
    apply pure_bind_ext
    exact pure_expr_ext rfl hs
  | fvar idx ty =>
    unfold inferBodyI
    dsimp only
    by_cases hlt : idx < d
    · rw [if_pos hlt]
      exact pure_expr_ext he hs
    · rw [if_neg hlt]
      exact ⟨rfl, fun _ _ h => nomatch h⟩
  | const n us =>
    unfold inferBodyI
    dsimp only
    apply pure_bind_ext
    rw [hExt.find?_eq_of_isSome he]
    refine ⟨rfl, fun r s' hrun => ?_⟩
    cases hf : fe₁.find? n with
    | none => rw [hf] at hrun; exact nomatch hrun
    | some ci =>
      rw [hf] at hrun
      dsimp only at hrun
      by_cases ht : (!ci.isTowerEntry) = true
      · rw [if_pos ht] at hrun
        by_cases hl : us.length = ci.toConstantVal.levelParams.length
        · rw [if_pos hl] at hrun
          exact constTyAtWithM_closed hs (hExt.closed₁.find?_type hf) hrun
        · rw [if_neg hl] at hrun
          exact nomatch hrun
      · rw [if_neg ht] at hrun
        exact nomatch hrun
  | lit l =>
    cases l with
    | natVal _ =>
      unfold inferBodyI
      dsimp only
      rw [hExt.natLit]
      refine ⟨rfl, fun r s' hrun => ?_⟩
      by_cases hnat : natLitSupportedF fe₁ = true
      · rw [if_pos hnat, pure_bind] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨(natLitSupportedF_isSome hnat).1, hs⟩
      · rw [if_neg hnat] at hrun
        exact nomatch hrun
    | strVal _ =>
      unfold inferBodyI
      dsimp only
      rw [hExt.strLit]
      refine ⟨rfl, fun r s' hrun => ?_⟩
      by_cases hstr : strLitSupportedF fe₁ = true
      · rw [if_pos hstr, pure_bind] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact ⟨(strLitSupportedF_isSome hstr).2.1, hs⟩
      · rw [if_neg hstr] at hrun
        exact nomatch hrun
  | forallE ty body mb =>
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    unfold inferBodyI
    dsimp only [withChain]
    refine bind_ext (hr.infer d ty s he.1 hs) fun tty s₁ htty hs₁ => ?_
    refine bind_ext (hr.whnf d tty s₁ htty hs₁) fun wtty s₂ _ hs₂ => ?_
    cases wtty with
    | sort u =>
      dsimp only [peelFuelToM, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.bind, Except.pure]
      exact inferPisI_ext_rec hr he.2 (constsResolveFP_singleton he.1) hs₂
    | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | lam ty body mb =>
    simp only [constsResolveFP_lam, Bool.and_eq_true] at he
    unfold inferBodyI
    dsimp only [withChain]
    refine bind_ext (hr.infer d ty s he.1 hs) fun tty s₁ htty hs₁ => ?_
    refine bind_ext (hr.whnf d tty s₁ htty hs₁) fun wtty s₂ _ hs₂ => ?_
    cases wtty with
    | sort _ =>
      dsimp only [peelFuelToM, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.bind, Except.pure]
      have hstk : ∀ p ∈ [(ty, mb)], constsResolveFP fe₁ p.1 = true := by
        intro p hp
        rw [List.mem_singleton.mp hp]
        exact he.1
      exact inferLamsI_ext_rec hr he.2 (constsResolveFP_singleton he.1) hstk hs₂
    | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | app f a =>
    have hfn : constsResolveFP fe₁ (Expr.getAppFn (.app f a)) = true :=
      constsResolveFP_getAppFn he
    have hargs : ∀ x ∈ (Expr.getAppArgsArr (.app f a)).toList, constsResolveFP fe₁ x = true :=
      constsResolveFP_getAppArgsArr_mem he
    unfold inferBodyI
    dsimp only
    refine bind_ext (hr.infer d _ s hfn hs) fun tf s₁ htf hs₁ => ?_
    exact inferSpineI_ext_rec hr htf hargs hs₁
  | proj sn i pe =>
    simp only [constsResolveFP_proj, Bool.and_eq_true] at he
    unfold inferBodyI
    dsimp only
    refine bind_ext (hr.infer d pe s he.2 hs) fun tpe s₁ htpe hs₁ => ?_
    refine bind_ext (hr.whnf d tpe s₁ htpe hs₁) fun te s₂ hte hs₂ => ?_
    cases hfn : Expr.getAppFn te with
    | const T us =>
      have hT : (fe₁.find? T).isSome = true := by
        have h := constsResolveFP_getAppFn hte
        rw [hfn] at h
        exact h
      dsimp only
      apply pure_bind_ext
      rw [hExt.findProj?_eq hT i]
      refine ⟨rfl, fun r s' hrun => ?_⟩
      cases hp : fe₁.findProj? T i with
      | none => rw [hp] at hrun; exact nomatch hrun
      | some entry =>
        rw [hp] at hrun
        dsimp only at hrun
        rw [pure_bind] at hrun
        by_cases hcond : T = sn ∧ (Expr.getAppArgsC te).length = entry.numParams ∧
            us.length = entry.levelParams.length
        · rw [if_pos hcond] at hrun
          have hres : constsResolveFP fe₁ (entry.typeAtI us (Expr.getAppArgsC te) pe) = true :=
            constsResolveFP_projEntry_typeAtI
              (hExt.closed₁.findProj?_body hp) (constsResolveFP_getAppArgsC hte) he.2
          by_cases hz : Level.isZero entry.structSort = true
          · rw [if_pos hz] at hrun
            by_cases hfz : Level.isZero (Level.subst entry.levelParams us entry.fieldSort) = true
            · rw [if_pos hfz] at hrun
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
              exact ⟨hres, hs₂⟩
            · rw [if_neg hfz] at hrun
              exact nomatch hrun
          · rw [if_neg hz] at hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
            exact ⟨hres, hs₂⟩
        · rw [if_neg hcond] at hrun
          exact nomatch hrun
    | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | letE _ _ _ _ =>
    unfold inferBodyI
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | bvar _ =>
    unfold inferBodyI
    exact ⟨rfl, fun _ _ h => nomatch h⟩

/-- `inferBodyI` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`
and `StateClosed fe₁` under `ClosedExt` and `KnotExtAt`. -/
theorem inferBodyI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    inferBodyI mode (coreKnotI mode fe₁ F) fe₁ d e s =
      inferBodyI mode (coreKnotI mode fe₂ F) fe₂ d e s ∧
    (∀ r s', inferBodyI mode (coreKnotI mode fe₁ F) fe₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :=
  inferBodyI_ext_rec hExt (CoreFnsExt.ofKnot ih) he hs

private theorem inferBodyIOI_ext_rec {mode : CheckMode} {fe₁ fe₂ : FEnv md} {r₁ r₂ : CoreFnsI md}
    (hExt : ClosedExt fe₁ fe₂) (hr : CoreFnsExt fe₁ r₁ r₂)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    inferBodyIOI mode r₁ fe₁ d e s = inferBodyIOI mode r₂ fe₂ d e s ∧
    (∀ r s', inferBodyIOI mode r₁ fe₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  cases e
  case app f a =>
    have hfn : constsResolveFP fe₁ (Expr.getAppFn (.app f a)) = true :=
      constsResolveFP_getAppFn he
    have hargs : ∀ x ∈ (Expr.getAppArgsArr (.app f a)).toList, constsResolveFP fe₁ x = true :=
      constsResolveFP_getAppArgsArr_mem he
    unfold inferBodyIOI
    dsimp only
    refine bind_ext (hr.infer d _ s hfn hs) fun tf s₁ htf hs₁ => ?_
    exact inferSpineIOI_ext_rec hr htf hargs hs₁
  case forallE ty body mb =>
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    unfold inferBodyIOI
    dsimp only [withChain, inst1M]
    refine bind_ext (hr.infer d ty s he.1 hs) fun tty s₁ htty hs₁ => ?_
    refine bind_ext (hr.whnf d tty s₁ htty hs₁) fun wtty s₂ _ hs₂ => ?_
    cases wtty with
    | sort u =>
      dsimp only
      apply pure_bind_ext
      apply pure_bind_ext
      have hob : constsResolveFP fe₁ (Expr.instantiate1C body (Expr.fvar d ty) 0) = true :=
        constsResolveFP_instantiate1C he.2 he.1
      refine bind_ext (hr.infer (d + 1) _ s₂ hob hs₂) fun bt s₃ hbt hs₃ => ?_
      refine bind_ext_state (ensureSortI_ext_rec hr hbt hs₃) fun v s₄ hs₄ => ?_
      refine ⟨rfl, fun r s' hrun => ?_⟩
      have hIntern : ∀ st, StateClosed fe₁ st →
          (internLM (.imax u v) >>= fun iu => pure (Expr.sort iu)) st = .ok (r, s') →
          constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s' := by
        intro st hst h
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at h
        cases hint : internLM (.imax u v) st with
        | error err => rw [hint] at h; exact nomatch h
        | ok p =>
          obtain ⟨iu, st'⟩ := p
          rw [hint] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact ⟨rfl, internLM_stateClosed hst hint⟩
      by_cases hv : mode.verifiedChecks = true
      · rw [if_pos hv] at hrun
        by_cases hpw : (Level.zeronessOf v == mb.pw) = true
        · rw [if_pos hpw] at hrun
          exact hIntern s₄ hs₄ hrun
        · rw [if_neg hpw] at hrun
          exact nomatch hrun
      · rw [if_neg hv] at hrun
        exact hIntern s₄ hs₄ hrun
    | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
  case lam ty body mb =>
    simp only [constsResolveFP_lam, Bool.and_eq_true] at he
    unfold inferBodyIOI
    dsimp only [withChain, inst1M, abstract1M]
    apply pure_bind_ext
    apply pure_bind_ext
    have hob : constsResolveFP fe₁ (Expr.instantiate1C body (Expr.fvar d ty) 0) = true :=
      constsResolveFP_instantiate1C he.2 he.1
    refine bind_ext (hr.infer (d + 1) _ s hob hs) fun bt s₁ hbt hs₁ => ?_
    have hRes : constsResolveFP fe₁ (Expr.forallE ty (Expr.abstract1C bt d) mb) = true := by
      simp only [constsResolveFP_forallE, Bool.and_eq_true]
      exact ⟨he.1, constsResolveFP_abstract1C hbt⟩
    by_cases hv : mode.verifiedChecks = true
    · rw [if_pos hv, if_pos hv]
      cases body.lamPw with
      | some pwI =>
        dsimp only
        refine ⟨rfl, fun r s' hrun => ?_⟩
        by_cases hpw : (mb.pw == pwI) = true
        · rw [if_pos hpw, pure_bind] at hrun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
          exact ⟨hRes, hs₁⟩
        · rw [if_neg hpw] at hrun
          exact nomatch hrun
      | none =>
        dsimp only
        refine bind_ext (hr.infer (d + 1) bt s₁ hbt hs₁) fun btt s₂ hbtt hs₂ => ?_
        refine bind_ext_state (ensureSortI_ext_rec hr hbtt hs₂) fun vb s₃ hs₃ => ?_
        refine ⟨rfl, fun r s' hrun => ?_⟩
        by_cases hpw : (Level.zeronessOf vb == mb.pw) = true
        · rw [if_pos hpw, pure_bind] at hrun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
          exact ⟨hRes, hs₃⟩
        · rw [if_neg hpw] at hrun
          exact nomatch hrun
    · rw [if_neg hv, if_neg hv]
      refine ⟨rfl, fun r s' hrun => ?_⟩
      rw [pure_bind] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hRes, hs₁⟩
  all_goals
    unfold inferBodyIOI
    exact inferBodyI_ext_rec hExt hr he hs

/-- `inferBodyIOI` at `(coreKnotI mode fe F).ioView` agrees on `fe₁` vs `fe₂`
and preserves `constsResolveFP fe₁` and `StateClosed fe₁` under `ClosedExt` and
`KnotExtAt`. -/
theorem inferBodyIOI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    inferBodyIOI mode (coreKnotI mode fe₁ F).ioView fe₁ d e s =
      inferBodyIOI mode (coreKnotI mode fe₂ F).ioView fe₂ d e s ∧
    (∀ r s', inferBodyIOI mode (coreKnotI mode fe₁ F).ioView fe₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :=
  inferBodyIOI_ext_rec hExt (CoreFnsExt.ofKnot ih).ioView he hs

end Ix.Kernel.Cached
