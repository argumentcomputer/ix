module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
public import IxCK.Kernel.Cached.Installed

public section

/-!
# Closed-extension invariance of `annotateBodyI`, the memo wrappers, `coreKnotI_step`, and Phase A drivers

Proves closed-extension invariance (`ClosedExt fe₁ fe₂`) and closure
preservation (`constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s'`) for:
* the annotation telescope helpers (`annotateBindersOutI`, `annotPwPiI`,
  `annotatePisPwI`, `annotatePisLeafI`, `annotatePisI`, `annotPwLamI`,
  `annotateLamsPwI`, `annotateLamsLeafI`, `annotateLamsI`) and `annotateBodyI`;
* the five memo wrappers (`memoWhnfCoreI`, `memoWhnfI`, `memoInferI`,
  `memoDefeqI`, `memoAnnotI`);
* the per-fuel induction step combinator `coreKnotI_step`;
* the Phase A driver consequences (`annotConstantValC`, `annotValC`,
  `annotValueC`, `annotStepC`, and `annotDeclStep` on `.thmDecl`, `.defnDecl`,
  and `.opaqueDecl`), parameterized by `KnotExtAt mode fe₁ fe₂ checkFuel`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Private `CheckCM` chaining helpers -/

section BindHelpers

private theorem bind_ext_eq {α β : Type}
    {x₁ x₂ : CheckCM md α} {k₁ k₂ : α → CheckCM md β} {s : CState md}
    {P : α → CState md → Prop} {Q : β → CState md → Prop}
    (hx : x₁ s = x₂ s ∧ ∀ a s₁, x₁ s = .ok (a, s₁) → P a s₁)
    (hk : ∀ a s₁, P a s₁ → k₁ a s₁ = k₂ a s₁ ∧ ∀ b s₂, k₁ a s₁ = .ok (b, s₂) → Q b s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧ ∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → Q b s₂ := by
  simp only [bind, StateT.bind, Except.bind]
  cases h1 : x₁ s with
  | error err =>
    have h2 : x₂ s = .error err := hx.1.symm.trans h1
    rw [h2]
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    have h2 : x₂ s = .ok (a, s₁) := hx.1.symm.trans h1
    rw [h2]
    exact hk a s₁ (hx.2 a s₁ h1)

private theorem pure_ext_eq {α : Type} {a : α} {s : CState md} {Q : α → CState md → Prop}
    (hq : Q a s) :
    (pure a : CheckCM md α) s = (pure a : CheckCM md α) s ∧
    ∀ b s', (pure a : CheckCM md α) s = .ok (b, s') → Q b s' :=
  ⟨rfl, fun _ _ h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact hq⟩

private theorem throw_ext_eq {α : Type} {e : CheckError md} {s : CState md}
    {Q : α → CState md → Prop} :
    (throw e : CheckCM md α) s = (throw e : CheckCM md α) s ∧
    ∀ b s', (throw e : CheckCM md α) s = .ok (b, s') → Q b s' :=
  ⟨rfl, fun _ _ h => nomatch h⟩

private theorem pure_bind_eq {α β : Type} (a : α) (k : α → CheckCM md β) (s : CState md) :
    ((pure a : CheckCM md α) >>= k) s = k a s := rfl

private theorem throw_bind_eq {α β : Type} (e : CheckError md) (k : α → CheckCM md β)
    (s : CState md) :
    ((throw e : CheckCM md α) >>= k) s = (throw e : CheckCM md β) s := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, StateT.bind, Except.bind]

private theorem peelFuelToM_bind_eq {β : Type} (pi : Bool)
    (sel : CState md → Std.HashMap (Expr md) (Expr md)) (t : Expr md)
    (k : Nat → CheckCM md β) (s : CState md) :
    (peelFuelToM pi sel t >>= k) s = k (peelFuelTo pi (sel s) peelFuel t 0) s := rfl

private theorem bvarBoundM_bind_eq {β : Type} (e : Expr md) (k : Nat → CheckCM md β)
    (s : CState md) :
    (bvarBoundM e >>= k) s = k e.bvarB s := rfl

private theorem resetC_bind_eq {β : Type} (k : Unit → CheckCM md β) (s : CState md) :
    (resetC >>= k) s = k () s.reset := rfl

private theorem find?_isSome_false_of_ext {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) {k : Key md}
    (h₂ : (fe₂.find? k).isSome = false) :
    (fe₁.find? k).isSome = false := by
  cases hf : fe₁.find? k with
  | none => rfl
  | some ci =>
    have hf₂ := hExt.ext k ci hf
    rw [hf₂] at h₂
    exact nomatch h₂

end BindHelpers

/-! ## Annotation telescope helpers and `annotateBodyI` -/

section AnnotExt

variable {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}

theorem annotateBindersOutI_closed {fe : FEnv md}
    {mk : Expr md → Expr md → BinderMeta → Expr md}
    (hmk : ∀ ty b mb, constsResolveFP fe ty = true → constsResolveFP fe b = true →
      constsResolveFP fe (mk ty b mb) = true)
    (d : Nat) :
    ∀ (pw? : Option PropWhen) (stk : List (AnnotBinderEntry md)) (j : Nat) (cur : Expr md)
      (s : CState md),
      (∀ p ∈ stk, constsResolveFP fe p.1 = true) →
      constsResolveFP fe cur = true →
      ∃ r, annotateBindersOutI mk d pw? stk j cur s = .ok (r, s) ∧
        constsResolveFP fe r = true
  | _, [], _, cur, s, _, hcur => ⟨cur, rfl, hcur⟩
  | pw?, (ty', mb) :: rest, j, cur, s, hstk, hcur => by
    have hty' : constsResolveFP fe ty' = true := hstk (ty', mb) List.mem_cons_self
    have htyAbs : constsResolveFP fe (Expr.abstractRangeC ty' d j) = true :=
      constsResolveFP_abstractRangeC hty'
    have hnode : constsResolveFP fe (mk (Expr.abstractRangeC ty' d j) cur
        (annotBinderMetaI pw? mb)) = true :=
      hmk _ _ _ htyAbs hcur
    have hrest : ∀ p ∈ rest, constsResolveFP fe p.1 = true :=
      fun p hp => hstk p (List.mem_cons_of_mem _ hp)
    obtain ⟨r, hr, hres⟩ := annotateBindersOutI_closed hmk d
      (pw?.map fun _ => (annotBinderMetaI pw? mb).pw) rest (j - 1)
      (mk (Expr.abstractRangeC ty' d j) cur (annotBinderMetaI pw? mb)) s hrest hnode
    refine ⟨r, ?_, hres⟩
    unfold annotateBindersOutI
    dsimp only [abstractRangeM, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    exact hr

theorem annotateBindersOutI_ext
    {mk : Expr md → Expr md → BinderMeta → Expr md}
    (hmk : ∀ ty b mb, constsResolveFP fe₁ ty = true → constsResolveFP fe₁ b = true →
      constsResolveFP fe₁ (mk ty b mb) = true)
    {d : Nat} {pw? : Option PropWhen} {stk : List (AnnotBinderEntry md)} {j : Nat}
    {cur : Expr md} {s : CState md}
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hcur : constsResolveFP fe₁ cur = true)
    (hs : StateClosed fe₁ s) :
    annotateBindersOutI mk d pw? stk j cur s =
      annotateBindersOutI mk d pw? stk j cur s ∧
    (∀ r s', annotateBindersOutI mk d pw? stk j cur s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  refine ⟨rfl, fun r s' hrun => ?_⟩
  obtain ⟨r₀, hr₀, hres⟩ := annotateBindersOutI_closed hmk d pw? stk j cur s hstk hcur
  rw [hr₀] at hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
  exact ⟨hres, hs⟩

theorem annotPwPiI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {depth : Nat} {body' : Expr md} {s : CState md}
    (hbody : constsResolveFP fe₁ body' = true) (hs : StateClosed fe₁ s) :
    annotPwPiI (coreKnotI mode fe₁ F) fe₁ depth body' s =
      annotPwPiI (coreKnotI mode fe₂ F) fe₂ depth body' s ∧
    (∀ pw s', annotPwPiI (coreKnotI mode fe₁ F) fe₁ depth body' s = .ok (pw, s') →
      StateClosed fe₁ s') := by
  unfold annotPwPiI
  rw [hExt.typeSortPW_eq hbody]
  cases typeSortPW fe₁.find? body' with
  | some pw => exact pure_ext_eq hs
  | none =>
    refine bind_ext_eq (ih.inferIO depth body' s hbody hs) fun bt s₁ ⟨hbt, hs₁⟩ => ?_
    refine bind_ext_eq (ensureSortI_ext ih hbt hs₁) fun v s₂ hs₂ => ?_
    exact pure_ext_eq hs₂

theorem annotatePisPwI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d k : Nat} {leaf' : Expr md} {s : CState md}
    (hleaf : constsResolveFP fe₁ leaf' = true) (hs : StateClosed fe₁ s) :
    annotatePisPwI (coreKnotI mode fe₁ F) fe₁ d k leaf' s =
      annotatePisPwI (coreKnotI mode fe₂ F) fe₂ d k leaf' s ∧
    (∀ pw? s', annotatePisPwI (coreKnotI mode fe₁ F) fe₁ d k leaf' s = .ok (pw?, s') →
      StateClosed fe₁ s') := by
  unfold annotatePisPwI
  refine bind_ext_eq (annotPwPiI_ext hExt ih hleaf hs) fun p s₁ hs₁ => ?_
  exact pure_ext_eq hs₁

theorem annotatePisLeafI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (AnnotBinderEntry md)} {s : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ v ∈ fvs.toList, constsResolveFP fe₁ v = true)
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hs : StateClosed fe₁ s) :
    annotatePisLeafI (coreKnotI mode fe₁ F) fe₁ d t k fvs stk s =
      annotatePisLeafI (coreKnotI mode fe₂ F) fe₂ d t k fvs stk s ∧
    (∀ r s', annotatePisLeafI (coreKnotI mode fe₁ F) fe₁ d t k fvs stk s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold annotatePisLeafI
  dsimp only [instListRevM, abstractRangeM]
  rw [pure_bind_eq, pure_bind_eq]
  have hto : constsResolveFP fe₁ (Expr.instantiateRev t fvs 0) = true :=
    constsResolveFP_instantiateRev ht hfvs
  refine bind_ext_eq (ih.annotate (d + k) _ s hto hs) fun leaf' s₁ ⟨hleaf, hs₁⟩ => ?_
  refine bind_ext_eq (annotatePisPwI_ext hExt ih hleaf hs₁) fun pw? s₂ hs₂ => ?_
  rw [pure_bind_eq]
  exact annotateBindersOutI_ext (mk := fun ty b mb => .forallE ty b mb)
    (fun _ _ _ h1 h2 => by simp [h1, h2]) hstk (constsResolveFP_abstractRangeC hleaf) hs₂

theorem annotatePisI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} (fuel : Nat) :
    ∀ {t : Expr md} {k : Nat}
      {fvs : Array (Expr md)} {stk : List (AnnotBinderEntry md)} {s : CState md},
      constsResolveFP fe₁ t = true →
      (∀ v ∈ fvs.toList, constsResolveFP fe₁ v = true) →
      (∀ p ∈ stk, constsResolveFP fe₁ p.1 = true) →
      StateClosed fe₁ s →
      annotatePisI (coreKnotI mode fe₁ F) fe₁ d fuel t k fvs stk s =
        annotatePisI (coreKnotI mode fe₂ F) fe₂ d fuel t k fvs stk s ∧
      (∀ r s', annotatePisI (coreKnotI mode fe₁ F) fe₁ d fuel t k fvs stk s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  induction fuel with
  | zero =>
    intro t k fvs stk s ht hfvs hstk hs
    exact annotatePisLeafI_ext hExt ih ht hfvs hstk hs
  | succ fuel ihFuel =>
    intro t k fvs stk s ht hfvs hstk hs
    cases t with
    | forallE ty body mb =>
      unfold annotatePisI
      dsimp only [instListRevM]
      rw [pure_bind_eq, pure_bind_eq]
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at ht
      have htyo : constsResolveFP fe₁ (Expr.instantiateRev ty fvs 0) = true :=
        constsResolveFP_instantiateRev ht.1 hfvs
      refine bind_ext_eq (ih.annotate (d + k) _ s htyo hs) fun ty' s₁ ⟨hty', hs₁⟩ => ?_
      rw [pure_bind_eq, pure_bind_eq]
      have hfvs' : ∀ v ∈ (fvs.push (Expr.fvar (d + k) ty')).toList,
          constsResolveFP fe₁ v = true := by
        intro v hv
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | rfl
        · exact hfvs v h1
        · exact hty'
      have hstk' : ∀ p ∈ ((ty', mb) :: stk), constsResolveFP fe₁ p.1 = true := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h1
        · exact hty'
        · exact hstk p h1
      exact ihFuel ht.2 hfvs' hstk' hs₁
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact annotatePisLeafI_ext hExt ih ht hfvs hstk hs

theorem annotPwLamI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {depth : Nat} {body' : Expr md} {s : CState md}
    (hbody : constsResolveFP fe₁ body' = true) (hs : StateClosed fe₁ s) :
    annotPwLamI (coreKnotI mode fe₁ F) fe₁ depth body' s =
      annotPwLamI (coreKnotI mode fe₂ F) fe₂ depth body' s ∧
    (∀ pw s', annotPwLamI (coreKnotI mode fe₁ F) fe₁ depth body' s = .ok (pw, s') →
      StateClosed fe₁ s') := by
  unfold annotPwLamI
  rw [hExt.proofPW_eq hbody]
  cases proofPW fe₁.find? body' with
  | some pw => exact pure_ext_eq hs
  | none =>
    refine bind_ext_eq (ih.inferIO depth body' s hbody hs) fun bt s₁ ⟨hbt, hs₁⟩ => ?_
    refine bind_ext_eq (ih.inferIO depth bt s₁ hbt hs₁) fun btt s₂ ⟨hbtt, hs₂⟩ => ?_
    refine bind_ext_eq (ensureSortI_ext ih hbtt hs₂) fun vb s₃ hs₃ => ?_
    exact pure_ext_eq hs₃

theorem annotateLamsPwI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d k : Nat} {leaf' : Expr md} {s : CState md}
    (hleaf : constsResolveFP fe₁ leaf' = true) (hs : StateClosed fe₁ s) :
    annotateLamsPwI (coreKnotI mode fe₁ F) fe₁ d k leaf' s =
      annotateLamsPwI (coreKnotI mode fe₂ F) fe₂ d k leaf' s ∧
    (∀ pw? s', annotateLamsPwI (coreKnotI mode fe₁ F) fe₁ d k leaf' s = .ok (pw?, s') →
      StateClosed fe₁ s') := by
  unfold annotateLamsPwI
  refine bind_ext_eq (annotPwLamI_ext hExt ih hleaf hs) fun p s₁ hs₁ => ?_
  exact pure_ext_eq hs₁

theorem annotateLamsLeafI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {t : Expr md} {k : Nat}
    {fvs : Array (Expr md)} {stk : List (AnnotBinderEntry md)} {s : CState md}
    (ht : constsResolveFP fe₁ t = true)
    (hfvs : ∀ v ∈ fvs.toList, constsResolveFP fe₁ v = true)
    (hstk : ∀ p ∈ stk, constsResolveFP fe₁ p.1 = true)
    (hs : StateClosed fe₁ s) :
    annotateLamsLeafI (coreKnotI mode fe₁ F) fe₁ d t k fvs stk s =
      annotateLamsLeafI (coreKnotI mode fe₂ F) fe₂ d t k fvs stk s ∧
    (∀ r s', annotateLamsLeafI (coreKnotI mode fe₁ F) fe₁ d t k fvs stk s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold annotateLamsLeafI
  dsimp only [instListRevM, abstractRangeM]
  rw [pure_bind_eq, pure_bind_eq]
  have hto : constsResolveFP fe₁ (Expr.instantiateRev t fvs 0) = true :=
    constsResolveFP_instantiateRev ht hfvs
  refine bind_ext_eq (ih.annotate (d + k) _ s hto hs) fun leaf' s₁ ⟨hleaf, hs₁⟩ => ?_
  refine bind_ext_eq (annotateLamsPwI_ext hExt ih hleaf hs₁) fun pw? s₂ hs₂ => ?_
  rw [pure_bind_eq]
  exact annotateBindersOutI_ext (mk := fun ty b mb => .lam ty b mb)
    (fun _ _ _ h1 h2 => by simp [h1, h2]) hstk (constsResolveFP_abstractRangeC hleaf) hs₂

theorem annotateLamsI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} (fuel : Nat) :
    ∀ {t : Expr md} {k : Nat}
      {fvs : Array (Expr md)} {stk : List (AnnotBinderEntry md)} {s : CState md},
      constsResolveFP fe₁ t = true →
      (∀ v ∈ fvs.toList, constsResolveFP fe₁ v = true) →
      (∀ p ∈ stk, constsResolveFP fe₁ p.1 = true) →
      StateClosed fe₁ s →
      annotateLamsI (coreKnotI mode fe₁ F) fe₁ d fuel t k fvs stk s =
        annotateLamsI (coreKnotI mode fe₂ F) fe₂ d fuel t k fvs stk s ∧
      (∀ r s', annotateLamsI (coreKnotI mode fe₁ F) fe₁ d fuel t k fvs stk s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  induction fuel with
  | zero =>
    intro t k fvs stk s ht hfvs hstk hs
    exact annotateLamsLeafI_ext hExt ih ht hfvs hstk hs
  | succ fuel ihFuel =>
    intro t k fvs stk s ht hfvs hstk hs
    cases t with
    | lam ty body mb =>
      unfold annotateLamsI
      dsimp only [instListRevM]
      rw [pure_bind_eq, pure_bind_eq]
      simp only [constsResolveFP_lam, Bool.and_eq_true] at ht
      have htyo : constsResolveFP fe₁ (Expr.instantiateRev ty fvs 0) = true :=
        constsResolveFP_instantiateRev ht.1 hfvs
      refine bind_ext_eq (ih.annotate (d + k) _ s htyo hs) fun ty' s₁ ⟨hty', hs₁⟩ => ?_
      rw [pure_bind_eq, pure_bind_eq]
      have hfvs' : ∀ v ∈ (fvs.push (Expr.fvar (d + k) ty')).toList,
          constsResolveFP fe₁ v = true := by
        intro v hv
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | rfl
        · exact hfvs v h1
        · exact hty'
      have hstk' : ∀ p ∈ ((ty', mb) :: stk), constsResolveFP fe₁ p.1 = true := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h1
        · exact hty'
        · exact hstk p h1
      exact ihFuel ht.2 hfvs' hstk' hs₁
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact annotateLamsLeafI_ext hExt ih ht hfvs hstk hs

theorem annotateBodyI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {depth : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    annotateBodyI (coreKnotI mode fe₁ F) fe₁ depth e s =
      annotateBodyI (coreKnotI mode fe₂ F) fe₂ depth e s ∧
    (∀ r s', annotateBodyI (coreKnotI mode fe₁ F) fe₁ depth e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold annotateBodyI
  cases e with
  | bvar _ | sort _ | const _ _ =>
    exact pure_ext_eq ⟨he, hs⟩
  | fvar idx ty =>
    dsimp only
    by_cases hlt : idx < depth
    · rw [if_pos hlt]
      exact pure_ext_eq ⟨he, hs⟩
    · rw [if_neg hlt]
      exact throw_ext_eq
  | lit l =>
    cases l with
    | natVal n =>
      dsimp only
      rw [hExt.natLit]
      by_cases hnat : natLitSupportedF fe₁ = true
      · rw [if_pos hnat]
        exact pure_ext_eq ⟨he, hs⟩
      · rw [if_neg hnat]
        exact throw_ext_eq
    | strVal str =>
      dsimp only
      rw [hExt.strLit]
      by_cases hstr : strLitSupportedF fe₁ = true
      · rw [if_pos hstr]
        exact pure_ext_eq ⟨he, hs⟩
      · rw [if_neg hstr]
        exact throw_ext_eq
  | app f a =>
    dsimp only
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    refine bind_ext_eq (ih.annotate depth f s he.1 hs) fun f' s₁ ⟨hf', hs₁⟩ => ?_
    refine bind_ext_eq (ih.annotate depth a s₁ he.2 hs₁) fun a' s₂ ⟨ha', hs₂⟩ => ?_
    exact pure_ext_eq ⟨by simp [hf', ha'], hs₂⟩
  | forallE ty body mb =>
    dsimp only [withChain]
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    refine bind_ext_eq (ih.annotate depth ty s he.1 hs) fun ty' s₁ ⟨hty', hs₁⟩ => ?_
    rw [pure_bind_eq, pure_bind_eq, peelFuelToM_bind_eq, peelFuelToM_bind_eq]
    refine annotatePisI_ext hExt ih _ he.2 ?_ ?_ hs₁
    · intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact hty'
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact hty'
  | lam ty body mb =>
    dsimp only [withChain]
    rw [bvarBoundM_bind_eq, bvarBoundM_bind_eq]
    simp only [constsResolveFP_lam, Bool.and_eq_true] at he
    by_cases hbv : (Expr.lam ty body mb).bvarB = 0
    · rw [if_pos hbv, if_pos hbv]
      refine bind_ext_eq (ih.annotate depth ty s he.1 hs) fun ty' s₁ ⟨hty', hs₁⟩ => ?_
      rw [pure_bind_eq, pure_bind_eq, peelFuelToM_bind_eq, peelFuelToM_bind_eq]
      refine annotateLamsI_ext hExt ih _ he.2 ?_ ?_ hs₁
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst hv
        exact hty'
      · intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        exact hty'
    · rw [if_neg hbv, if_neg hbv]
      refine bind_ext_eq (ih.annotate depth ty s he.1 hs) fun ty' s₁ ⟨hty', hs₁⟩ => ?_
      dsimp only [inst1M, abstract1M]
      rw [pure_bind_eq, pure_bind_eq, pure_bind_eq, pure_bind_eq]
      have hob : constsResolveFP fe₁ (Expr.instantiate1C body (Expr.fvar depth ty') 0) = true :=
        constsResolveFP_instantiate1C he.2 hty'
      refine bind_ext_eq (ih.annotate (depth + 1) _ s₁ hob hs₁) fun body' s₂ ⟨hbody', hs₂⟩ => ?_
      rw [pure_bind_eq, pure_bind_eq]
      have hbAbs : constsResolveFP fe₁ (Expr.abstract1C body' depth 0) = true :=
        constsResolveFP_abstract1C hbody'
      by_cases hpw : (!pwWritten mb.pw) = true
      · rw [if_pos hpw, if_pos hpw]
        refine bind_ext_eq (annotPwLamI_ext hExt ih hbody' hs₂) fun pw s₃ hs₃ => ?_
        exact pure_ext_eq ⟨by simp [hty', hbAbs], hs₃⟩
      · rw [if_neg hpw, if_neg hpw, pure_bind_eq]
        exact pure_ext_eq ⟨by simp [hty', hbAbs], hs₂⟩
  | letE ty v b l =>
    dsimp only
    simp only [constsResolveFP_letE, Bool.and_eq_true] at he
    refine bind_ext_eq (ih.annotate depth ty s he.1.1 hs) fun ty' s₁ ⟨hty', hs₁⟩ => ?_
    refine bind_ext_eq (ih.infer depth ty' s₁ hty' hs₁) fun tty s₂ ⟨htty, hs₂⟩ => ?_
    refine bind_ext_eq (ensureSortI_ext ih htty hs₂) fun _ s₃ hs₃ => ?_
    refine bind_ext_eq (ih.annotate depth v s₃ he.1.2 hs₃) fun v' s₄ ⟨hv', hs₄⟩ => ?_
    refine bind_ext_eq (ih.infer depth v' s₄ hv' hs₄) fun tv s₅ ⟨htv, hs₅⟩ => ?_
    refine bind_ext_eq (ih.defeq depth tv ty' s₅ htv hty' hs₅) fun ok s₆ hs₆ => ?_
    cases ok with
    | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, throw_bind_eq]
      exact throw_ext_eq
    | true =>
      dsimp only [inst1M]
      rw [if_pos rfl, if_pos rfl, pure_bind_eq, pure_bind_eq]
      have hob : constsResolveFP fe₁ (Expr.instantiate1C b v 0) = true :=
        constsResolveFP_instantiate1C he.2 he.1.2
      exact ih.annotate depth _ s₆ hob hs₆
  | proj sn i pe =>
    dsimp only
    simp only [constsResolveFP_proj, Bool.and_eq_true] at he
    refine bind_ext_eq (ih.annotate depth pe s he.2 hs) fun e' s₁ ⟨he', hs₁⟩ => ?_
    refine bind_ext_eq (ih.inferIO depth e' s₁ he' hs₁) fun tpe s₂ ⟨htpe, hs₂⟩ => ?_
    refine bind_ext_eq (ih.whnf depth tpe s₂ htpe hs₂) fun te s₃ ⟨hte, hs₃⟩ => ?_
    have hfn := constsResolveFP_getAppFn hte
    cases hgf : Expr.getAppFn te with
    | const T us =>
      dsimp only
      rw [hgf] at hfn
      simp only [constsResolveFP_const] at hfn
      rw [pure_bind_eq, pure_bind_eq]
      rw [hExt.findProj?_eq hfn i, hExt.findProj?_eq hfn 0]
      cases fe₁.findProj? T i with
      | none => exact throw_ext_eq
      | some entry =>
        dsimp only
        rw [pure_bind_eq]
        by_cases hTsn : T = sn
        · rw [if_pos hTsn]
          by_cases hlen : (Expr.getAppArgsC te).length = entry.numParams
          · rw [if_pos hlen]
            exact pure_ext_eq ⟨by simp [hfn, he'], hs₃⟩
          · rw [if_neg hlen, throw_bind_eq]
            exact throw_ext_eq
        · rw [if_neg hTsn, throw_bind_eq]
          exact throw_ext_eq
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact throw_ext_eq

end AnnotExt

/-! ## The five memo-wrapper extension lemmas -/

section MemoWrapperExt

variable {fe₁ fe₂ : FEnv md}

theorem memoWhnfCoreI_ext (hExt : ClosedExt fe₁ fe₂)
    {get' : CState md → Std.HashMap (Expr md) (Expr md)}
    {set' : CState md → Std.HashMap (Expr md) (Expr md) → CState md}
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    (hget : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → (get' s)[k]? = some r → constsResolveFP fe₁ r = true)
    (hset : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → constsResolveFP fe₁ r = true →
      StateClosed fe₁ (set' (set' s ∅) ((get' s).insert k r)))
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoWhnfCoreI fe₁ get' set' f₁ d e s = memoWhnfCoreI fe₂ get' set' f₂ d e s ∧
    (∀ r s', memoWhnfCoreI fe₁ get' set' f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoWhnfCoreI
  rw [hExt.isWhnfCoreStuck_eq he]
  by_cases hst : isWhnfCoreStuck fe₁ e = true
  · rw [if_pos hst, if_pos hst]
    exact pure_ext_eq ⟨he, hs⟩
  · rw [if_neg hst, if_neg hst]
    exact memoRedEI_ext hget hset hs hf

theorem memoWhnfCoreCheapI_ext
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoWhnfCoreCheapI f₁ d e s = memoWhnfCoreCheapI f₂ d e s ∧
    (∀ r s', memoWhnfCoreCheapI f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoWhnfCoreCheapI
  cases e with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    exact pure_ext_eq ⟨he, hs⟩
  | app g a =>
    dsimp only
    cases Expr.getAppFn g with
    | sort _ | fvar _ _ | forallE _ _ _ | lit _ => exact pure_ext_eq ⟨he, hs⟩
    | _ => exact hf
  | _ => exact hf

theorem memoWhnfCoreFullI_ext
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoWhnfCoreFullI f₁ d e s = memoWhnfCoreFullI f₂ d e s ∧
    (∀ r s', memoWhnfCoreFullI f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  have hmem := memoEI_ext (get' := (·.whnfCoreC))
    (set' := fun st mp => { st with whnfCoreC := mp })
    (fun _ _ _ hs' h => hs'.whnfCoreC _ _ h)
    (fun _ k _ hs' hr => hs'.insert_whnfCoreC k hr) hs hf
  unfold memoWhnfCoreFullI
  cases e with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    exact pure_ext_eq ⟨he, hs⟩
  | app g a =>
    dsimp only
    cases Expr.getAppFn g with
    | sort _ | fvar _ _ | forallE _ _ _ | lit _ => exact pure_ext_eq ⟨he, hs⟩
    | const _ _ => exact hf
    | _ => exact hmem
  | proj _ _ _ => exact hmem
  | _ => exact hf

theorem memoWhnfI_ext (hExt : ClosedExt fe₁ fe₂)
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoWhnfI fe₁ f₁ d e s = memoWhnfI fe₂ f₂ d e s ∧
    (∀ r s', memoWhnfI fe₁ f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoWhnfI
  rw [hExt.isWhnfStuck_eq he]
  by_cases hst : isWhnfStuck fe₁ e = true
  · rw [if_pos hst, if_pos hst]
    exact pure_ext_eq ⟨he, hs⟩
  · rw [if_neg hst, if_neg hst]
    exact memoEI_ext (get' := (·.whnfC)) (set' := fun st mp => { st with whnfC := mp })
      (fun _ _ _ hs' h => hs'.whnfC _ _ h)
      (fun _ k _ hs' hr => hs'.insert_whnfC k hr) hs hf

theorem memoInferI_ext
    {get' : CState md → Std.HashMap (Expr md) (Expr md)}
    {set' : CState md → Std.HashMap (Expr md) (Expr md) → CState md}
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    (hget : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → (get' s)[k]? = some r → constsResolveFP fe₁ r = true)
    (hset : ∀ (s : CState md) (k : Expr md) (r : Expr md),
      StateClosed fe₁ s → constsResolveFP fe₁ r = true →
      StateClosed fe₁ (set' (set' s ∅) ((get' s).insert k r)))
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoInferI get' set' f₁ d e s = memoInferI get' set' f₂ d e s ∧
    (∀ r s', memoInferI get' set' f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoInferI
  cases e with
  | sort u =>
    exact pure_ext_eq ⟨rfl, hs⟩
  | fvar idx ty =>
    dsimp only
    by_cases hlt : idx < d
    · rw [if_pos hlt]
      exact pure_ext_eq ⟨he, hs⟩
    · rw [if_neg hlt]
      exact throw_ext_eq
  | bvar _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact memoEI_ext hget hset hs hf

theorem memoDefeqI_ext
    {f₁ f₂ : Nat → Expr md → Expr md → (CheckCM md) Bool}
    {d : Nat} {a b : Expr md} {s : CState md}
    (hs : StateClosed fe₁ s)
    (hf : f₁ d a b s = f₂ d a b s ∧
      ∀ r s', f₁ d a b s = .ok (r, s') → StateClosed fe₁ s') :
    memoDefeqI f₁ d a b s = memoDefeqI f₂ d a b s ∧
    (∀ r s', memoDefeqI f₁ d a b s = .ok (r, s') → StateClosed fe₁ s') := by
  unfold memoDefeqI
  by_cases hab : (a == b) = true
  · rw [if_pos hab, if_pos hab]
    exact pure_ext_eq hs
  · rw [if_neg hab, if_neg hab]
    exact memoBI_ext hs hf

theorem memoAnnotI_ext (hExt : ClosedExt fe₁ fe₂)
    {f₁ f₂ : Nat → Expr md → (CheckCM md) (Expr md)}
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hf : f₁ d e s = f₂ d e s ∧
      ∀ r s', f₁ d e s = .ok (r, s') → constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :
    memoAnnotI fe₁ f₁ d e s = memoAnnotI fe₂ f₂ d e s ∧
    (∀ r s', memoAnnotI fe₁ f₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold memoAnnotI
  cases e with
  | bvar _ | sort _ | const _ _ =>
    exact pure_ext_eq ⟨he, hs⟩
  | fvar idx ty =>
    dsimp only
    by_cases hlt : idx < d
    · rw [if_pos hlt]
      exact pure_ext_eq ⟨he, hs⟩
    · rw [if_neg hlt]
      exact throw_ext_eq
  | lit l =>
    cases l with
    | natVal n =>
      dsimp only
      rw [hExt.natLit]
      by_cases hnat : natLitSupportedF fe₁ = true
      · rw [if_pos hnat]
        exact pure_ext_eq ⟨he, hs⟩
      · rw [if_neg hnat]
        exact throw_ext_eq
    | strVal str =>
      dsimp only
      rw [hExt.strLit]
      by_cases hstr : strLitSupportedF fe₁ = true
      · rw [if_pos hstr]
        exact pure_ext_eq ⟨he, hs⟩
      · rw [if_neg hstr]
        exact throw_ext_eq
  | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    exact memoEI_ext (get' := (·.annotC)) (set' := fun st mp => { st with annotC := mp })
      (fun _ _ _ hs' h => hs'.annotC _ _ h)
      (fun _ k _ hs' hr => hs'.insert_annotC k hr) hs hf

end MemoWrapperExt

/-! ## Per-fuel knot step combinator -/

/-- One fuel step of closed-extension invariance for `coreKnotI`: combines the
six body extension lemmas at fuel `F` through the five memo wrappers to obtain
`KnotExtAt mode fe₁ fe₂ (F + 1)`. -/
theorem coreKnotI_step {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (_ih : KnotExtAt mode fe₁ fe₂ F)
    (hWhnfCore : ∀ (cheap : Bool) (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      whnfCoreBodyI mode (coreKnotI mode fe₁ F) fe₁ cheap d e s =
        whnfCoreBodyI mode (coreKnotI mode fe₂ F) fe₂ cheap d e s ∧
      (∀ r s', whnfCoreBodyI mode (coreKnotI mode fe₁ F) fe₁ cheap d e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s'))
    (hWhnf : ∀ (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      whnfBodyI (coreKnotI mode fe₁ F) fe₁ d e s =
        whnfBodyI (coreKnotI mode fe₂ F) fe₂ d e s ∧
      (∀ r s', whnfBodyI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s'))
    (hInfer : ∀ (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      inferBodyI mode (coreKnotI mode fe₁ F) fe₁ d e s =
        inferBodyI mode (coreKnotI mode fe₂ F) fe₂ d e s ∧
      (∀ r s', inferBodyI mode (coreKnotI mode fe₁ F) fe₁ d e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s'))
    (hInferIO : ∀ (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      inferBodyIOI mode (coreKnotI mode fe₁ F).ioView fe₁ d e s =
        inferBodyIOI mode (coreKnotI mode fe₂ F).ioView fe₂ d e s ∧
      (∀ r s', inferBodyIOI mode (coreKnotI mode fe₁ F).ioView fe₁ d e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s'))
    (hDefeq : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defeqBodyI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
        defeqBodyI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
      (∀ b' s', defeqBodyI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    (hAnnot : ∀ (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      annotateBodyI (coreKnotI mode fe₁ F) fe₁ d e s =
        annotateBodyI (coreKnotI mode fe₂ F) fe₂ d e s ∧
      (∀ r s', annotateBodyI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')) :
    KnotExtAt mode fe₁ fe₂ (F + 1) where
  whnfCore cheap d e s he hs := by
    cases cheap with
    | true => exact memoWhnfCoreCheapI_ext he hs (hWhnfCore true d e s he hs)
    | false => exact memoWhnfCoreFullI_ext he hs (hWhnfCore false d e s he hs)
  whnf d e s he hs :=
    memoWhnfI_ext hExt he hs (hWhnf d e s he hs)
  infer d e s he hs :=
    memoInferI_ext
      (get' := (·.inferC))
      (set' := fun st mp => { st with inferC := mp })
      (fun _ _ _ hs' h => hs'.inferC _ _ h)
      (fun _ k _ hs' hr => hs'.insert_inferC k hr)
      he hs (hInfer d e s he hs)
  inferIO d e s he hs := by
    cases mode <;>
      exact memoInferI_ext
        (get' := (·.inferIOC))
        (set' := fun st mp => { st with inferIOC := mp })
        (fun _ _ _ hs' h => hs'.inferIOC _ _ h)
        (fun _ k _ hs' hr => hs'.insert_inferIOC k hr)
        he hs (hInferIO d e s he hs)
  annotate d e s he hs :=
    memoAnnotI_ext hExt he hs (hAnnot d e s he hs)
  defeq d a b s ha hb hs :=
    memoDefeqI_ext hs (hDefeq d a b s ha hb hs)

/-! ## Top-level Phase A driver consequences -/

section DriverExt

variable {mode : CheckMode} {fe₁ fe₂ : FEnv md}

theorem constsResolveFC_eq_constsResolveFP (fe : FEnv md) (e : Expr md) :
    constsResolveFC fe e = constsResolveFP fe e := by
  unfold constsResolveFC
  rw [Expr.resBool_eq]

private theorem annotConstantValC_ext_pair (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cv : ConstantVal md} {s : CState md}
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hs : StateClosed fe₁ s) :
    annotConstantValC mode fe₁ cv s = annotConstantValC mode fe₂ cv s ∧
    (∀ p s', annotConstantValC mode fe₁ cv s = .ok (p, s') →
      p.1 = ⟨cv.name, cv.levelParams, p.2⟩ ∧
      constsResolveFP fe₁ p.2 = true ∧ StateClosed fe₁ s') := by
  have hFresh₁ := find?_isSome_false_of_ext hExt hFresh
  unfold annotConstantValC
  rw [hFresh₁, hFresh, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
  dsimp only
  by_cases h1 : reservedBasisNames.contains cv.name = true
  · rw [if_pos h1, if_pos h1, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_neg h1, if_neg h1]
  by_cases h2 : cv.name.isProjFnShape = true
  · rw [if_pos h2, if_pos h2, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_neg h2, if_neg h2]
  by_cases h3 : LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg h3, if_neg h3, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_pos h3, if_pos h3]
  by_cases h4 : Expr.looseBVarsBounded 0 cv.type = true
  case neg => rw [if_neg h4, if_neg h4, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_pos h4, if_pos h4]
  by_cases h5 : Expr.hasFvar cv.type = true
  · rw [if_pos h5, if_pos h5, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_neg h5, if_neg h5]
  refine bind_ext_eq (hKnot.annotate 0 cv.type s hty hs) fun jty s₁ ⟨hjty, hs₁⟩ => ?_
  by_cases h6 : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
      Expr.allLevelParamsDefinedC cv.levelParams jty) = true
  case neg => rw [if_neg h6, if_neg h6, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_pos h6, if_pos h6]
  have hcr₁ : constsResolveFC fe₁ jty = true := by
    rw [constsResolveFC_eq_constsResolveFP]; exact hjty
  have hcr₂ : constsResolveFC fe₂ jty = true := by
    rw [constsResolveFC_eq_constsResolveFP]; exact hExt.constsResolveFP_mono hjty
  rw [if_pos hcr₁, if_pos hcr₂]
  exact pure_ext_eq ⟨rfl, hjty, hs₁⟩

theorem annotConstantValC_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cv : ConstantVal md} {s : CState md}
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hs : StateClosed fe₁ s) :
    annotConstantValC mode fe₁ cv s = annotConstantValC mode fe₂ cv s ∧
    (∀ cvA jty s', annotConstantValC mode fe₁ cv s = .ok ((cvA, jty), s') →
      cvA = ⟨cv.name, cv.levelParams, jty⟩ ∧
      constsResolveFP fe₁ jty = true ∧ StateClosed fe₁ s') := by
  have h := annotConstantValC_ext_pair hExt hKnot hFresh hty hs
  exact ⟨h.1, fun cvA jty s' hr => h.2 (cvA, jty) s' hr⟩

theorem annotValC_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cvA : ConstantVal md} {value : Expr md} {s : CState md}
    (hval : constsResolveFP fe₁ value = true)
    (hs : StateClosed fe₁ s) :
    annotValC mode fe₁ cvA value s = annotValC mode fe₂ cvA value s ∧
    (∀ jv s', annotValC mode fe₁ cvA value s = .ok (jv, s') →
      constsResolveFP fe₁ jv = true ∧ StateClosed fe₁ s') := by
  unfold annotValC
  by_cases h1 : Expr.looseBVarsBounded 0 value = true
  case neg => rw [if_neg h1, if_neg h1, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_pos h1, if_pos h1]; dsimp only
  by_cases h2 : value.hasFvar = true
  · rw [if_pos h2, if_pos h2, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_neg h2, if_neg h2]
  by_cases h3a : Expr.allLevelParamsDefinedC cvA.levelParams value = true
  case neg => rw [if_neg h3a, if_neg h3a, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_pos h3a, if_pos h3a]
  refine bind_ext_eq (hKnot.annotate 0 value s hval hs) fun jv s₁ ⟨hjv, hs₁⟩ => ?_
  have hclear : StateClosed fe₁ { s₁ with annotC := {} } :=
    { hs₁ with annotC := fun _ _ h => by simp at h }
  refine bind_ext_eq (P := fun _ s₂ => StateClosed fe₁ s₂)
    ⟨rfl, fun _ s₂ hr => by
      dsimp only [modify, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hr
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hr); exact hclear⟩
    fun _ s₂ hs₂ => ?_
  by_cases h3b : Expr.allLevelParamsDefinedC cvA.levelParams jv = true
  case neg => rw [if_neg h3b, if_neg h3b, throw_bind_eq, throw_bind_eq]; exact throw_ext_eq
  rw [if_pos h3b, if_pos h3b]
  have hcr₁ : constsResolveFC fe₁ jv = true := by
    rw [constsResolveFC_eq_constsResolveFP]; exact hjv
  have hcr₂ : constsResolveFC fe₂ jv = true := by
    rw [constsResolveFC_eq_constsResolveFP]; exact hExt.constsResolveFP_mono hjv
  rw [if_pos hcr₁, if_pos hcr₂]
  exact pure_ext_eq ⟨hjv, hs₂⟩

theorem annotValueC_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cv : ConstantVal md} {value : Expr md} (s : CState md)
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hval : constsResolveFP fe₁ value = true) :
    annotValueC mode fe₁ cv value s = annotValueC mode fe₂ cv value s ∧
    (∀ cvA jty jv s', annotValueC mode fe₁ cv value s = .ok ((cvA, jty, jv), s') →
      cvA = ⟨cv.name, cv.levelParams, jty⟩ ∧
      constsResolveFP fe₁ jty = true ∧ constsResolveFP fe₁ jv = true ∧ StateClosed fe₁ s') := by
  have h :
      annotValueC mode fe₁ cv value s = annotValueC mode fe₂ cv value s ∧
      (∀ r s', annotValueC mode fe₁ cv value s = .ok (r, s') →
        r.1 = ⟨cv.name, cv.levelParams, r.2.1⟩ ∧
        constsResolveFP fe₁ r.2.1 = true ∧ constsResolveFP fe₁ r.2.2 = true ∧
        StateClosed fe₁ s') := by
    unfold annotValueC
    rw [resetC_bind_eq, resetC_bind_eq]
    have hsr : StateClosed fe₁ s.reset := StateClosed.empty_core fe₁ s.core
    refine bind_ext_eq (annotConstantValC_ext_pair hExt hKnot hFresh hty hsr)
      fun p s₁ ⟨hcvA, hjty, hs₁⟩ => ?_
    obtain ⟨cvA, jty⟩ := p
    refine bind_ext_eq (annotValC_ext hExt hKnot hval hs₁) fun jv s₂ ⟨hjv, hs₂⟩ => ?_
    exact pure_ext_eq ⟨hcvA, hjty, hjv, hs₂⟩
  exact ⟨h.1, fun cvA jty jv s' hr => h.2 (cvA, jty, jv) s' hr⟩

theorem annotStepC_thm_of_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (ev : Evidences md) (i : Nat) (pend : Array (PendingCheck md))
    {cv cvA : ConstantVal md} {value jty : Expr md} {core : CoreConfig} {s s₁ : CState md}
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hRun : annotConstantValC mode fe₁ cv { core } = .ok ((cvA, jty), s₁))
    (hCore : s.core = core) :
    annotStepC mode ev i fe₂ pend (.thmDecl cv value) s =
      .ok ((fe₂.push (.thmInfo cvA value),
            pend.push ⟨⟨.thm, cvA, value⟩, i, fe₂.visibleBelow⟩), s₁) := by
  unfold annotStepC
  dsimp only
  rw [resetC_bind_eq]
  have hsr : s.reset = { core } := by unfold CState.reset; rw [hCore]
  rw [hsr]
  have heq := (annotConstantValC_ext hExt hKnot hFresh hty (StateClosed.empty_core fe₁ core)).1
  simp only [bind, StateT.bind, Except.bind, ← heq, hRun]
  rfl

theorem annotStepC_defn_of_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (ev : Evidences md) (i : Nat) (pend : Array (PendingCheck md))
    {cv cvA : ConstantVal md} {value jty jv : Expr md} {hint : ReducibilityHint}
    {core : CoreConfig} {s s₁ : CState md}
    (hNat : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false)
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hval : constsResolveFP fe₁ value = true)
    (hRun : annotValueC mode fe₁ cv value { core } = .ok ((cvA, jty, jv), s₁))
    (hCore : s.core = core) :
    annotStepC mode ev i fe₂ pend (.defnDecl cv value hint) s =
      .ok ((fe₂.push (.defnInfo cvA jv hint),
            pend.push ⟨⟨.defn, cvA, jv⟩, i, fe₂.visibleBelow⟩), s₁) := by
  rw [annotStepC_state_irrel]
  have hsr : s.reset = { core } := by unfold CState.reset; rw [hCore]
  rw [hsr]
  unfold annotStepC
  dsimp only
  rw [hNat, if_neg Bool.false_ne_true]
  have heq := (annotValueC_ext hExt hKnot { core } hFresh hty hval).1
  simp only [bind, StateT.bind, Except.bind, ← heq, hRun]
  rfl

theorem annotStepC_opaque_of_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (ev : Evidences md) (i : Nat) (pend : Array (PendingCheck md))
    {cv cvA : ConstantVal md} {value jty jv : Expr md}
    {core : CoreConfig} {s s₁ : CState md}
    (hTrust : cv.name.isCompilerTrustOpaque = false)
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hval : constsResolveFP fe₁ value = true)
    (hRun : annotValueC mode fe₁ cv value { core } = .ok ((cvA, jty, jv), s₁))
    (hCore : s.core = core) :
    annotStepC mode ev i fe₂ pend (.opaqueDecl cv value) s =
      .ok ((fe₂.push (.axiomInfo cvA),
            pend.push ⟨⟨.opaque, cvA, jv⟩, i, fe₂.visibleBelow⟩), s₁) := by
  rw [annotStepC_state_irrel]
  have hsr : s.reset = { core } := by unfold CState.reset; rw [hCore]
  rw [hsr]
  unfold annotStepC
  dsimp only
  rw [hTrust, if_neg Bool.false_ne_true]
  have heq := (annotValueC_ext hExt hKnot { core } hFresh hty hval).1
  simp only [bind, StateT.bind, Except.bind, ← heq, hRun]
  rfl

theorem annotDeclStep_thm_of_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (ev : Evidences md) (pos : Nat) (pend : Array (PendingCheck md))
    {cv cvA : ConstantVal md} {value jty : Expr md} {core : CoreConfig} {s s₁ : CState md}
    (hAnc : (Declaration.thmDecl cv value).anchorMismatch? = none)
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hRun : annotConstantValC mode fe₁ cv { core } = .ok ((cvA, jty), s₁))
    (hCore : s.core = core) :
    annotDeclStep mode ev (pos, fe₂, pend) (.thmDecl cv value) s =
      .ok ((pos + 1, fe₂.push (.thmInfo cvA value),
            pend.push ⟨⟨.thm, cvA, value⟩, pos, fe₂.visibleBelow⟩), s₁) := by
  unfold annotDeclStep
  rw [hAnc]
  dsimp only
  rw [annotStepC_thm_of_ext hExt hKnot ev pos pend hFresh hty hRun hCore]

theorem annotDeclStep_defn_of_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (ev : Evidences md) (pos : Nat) (pend : Array (PendingCheck md))
    {cv cvA : ConstantVal md} {value jty jv : Expr md} {hint : ReducibilityHint}
    {core : CoreConfig} {s s₁ : CState md}
    (hAnc : (Declaration.defnDecl cv value hint).anchorMismatch? = none)
    (hNat : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false)
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hval : constsResolveFP fe₁ value = true)
    (hRun : annotValueC mode fe₁ cv value { core } = .ok ((cvA, jty, jv), s₁))
    (hCore : s.core = core) :
    annotDeclStep mode ev (pos, fe₂, pend) (.defnDecl cv value hint) s =
      .ok ((pos + 1, fe₂.push (.defnInfo cvA jv hint),
            pend.push ⟨⟨.defn, cvA, jv⟩, pos, fe₂.visibleBelow⟩), s₁) := by
  unfold annotDeclStep
  rw [hAnc]
  dsimp only
  rw [annotStepC_defn_of_ext hExt hKnot ev pos pend hNat hFresh hty hval hRun hCore]

theorem annotDeclStep_opaque_of_ext (hExt : ClosedExt fe₁ fe₂)
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (ev : Evidences md) (pos : Nat) (pend : Array (PendingCheck md))
    {cv cvA : ConstantVal md} {value jty jv : Expr md}
    {core : CoreConfig} {s s₁ : CState md}
    (hAnc : (Declaration.opaqueDecl cv value).anchorMismatch? = none)
    (hTrust : cv.name.isCompilerTrustOpaque = false)
    (hFresh : (fe₂.find? cv.name).isSome = false)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hval : constsResolveFP fe₁ value = true)
    (hRun : annotValueC mode fe₁ cv value { core } = .ok ((cvA, jty, jv), s₁))
    (hCore : s.core = core) :
    annotDeclStep mode ev (pos, fe₂, pend) (.opaqueDecl cv value) s =
      .ok ((pos + 1, fe₂.push (.axiomInfo cvA),
            pend.push ⟨⟨.opaque, cvA, jv⟩, pos, fe₂.visibleBelow⟩), s₁) := by
  unfold annotDeclStep
  rw [hAnc]
  dsimp only
  rw [annotStepC_opaque_of_ext hExt hKnot ev pos pend hTrust hFresh hty hval hRun hCore]

end DriverExt

end Ix.Kernel.Cached
