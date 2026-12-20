import IxVM_A_Refinement.Ordinary.RecsGeneratorEq

/-! # Builder-to-`ClassGen` equality theorems for Stage 4 (`RecsBuilderEq`)

Closes the #1 narrow residual from `RecsGeneratorEq.lean`: proves that the heap terms constructed
by IxVM-A's recursor-generation functions in `KernelCheck.lean` are `TmExact` representations of
terms `Expr.resetMeta`-equal to `IxCK`'s `ClassGen` (`IxCK/Kernel/Inductives/GenRec.lean`):

1. `KernelCheck::build_motive_type_flat` / `build_all_motives` / `build_minor_at_depth` /
   `build_all_minors` ↔ `ClassGen.motiveTy` / `ClassGen.minorTy`
2. `KernelCheck::build_rec_type` (`build_rec_type_from`) ↔ `ClassGen.classGenRecTy g c`
   (up to `Expr.resetMeta`)
3. `KernelCheck::build_rule_rhs` (`apply_ihs_full`) ↔ `ClassGen.classGenRule g recOf rlvls c x`'s
   opened body (up to `Expr.resetMeta`)
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  kexprEnum kexprListEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 120000

/-! ## Section 1: `abstractPrefix`, `wrapForalls`, `wrapLams`, and pure `ClassGen` bridges -/

/-- Abstract free variables `k - 1, k - 2, ..., 0` into bound variables `cut, cut + 1, ..., cut + k - 1`,
converting fvar-based `ClassGen` terms at depth `k` into de Bruijn-based `KernelCheck` terms. -/
def abstractPrefix : Nat → Nat → Expr .anon → Expr .anon
  | 0, _, e => e
  | k + 1, cut, e => abstractPrefix k (cut + 1) (e.abstract1 k cut)

/-- Wrap `doms` as nested `∀` binders around `body`, outermost first. -/
def wrapForalls (body : Expr .anon) : List (Expr .anon) → BinderMeta → Expr .anon
  | [], _ => body
  | d :: ds, bm => .forallE d (wrapForalls body ds bm) bm

/-- Wrap `doms` as nested `λ` binders around `body`, outermost first. -/
def wrapLams (body : Expr .anon) : List (Expr .anon) → BinderMeta → Expr .anon
  | [], _ => body
  | d :: ds, bm => .lam d (wrapLams body ds bm) bm

/-- Structural predicate: every free variable occurring in `e` has id `< n`. -/
def FvarsLt (n : Nat) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar j _ => j < n
  | .app f a => FvarsLt n f ∧ FvarsLt n a
  | .lam t b _ => FvarsLt n t ∧ FvarsLt n b
  | .forallE t b _ => FvarsLt n t ∧ FvarsLt n b
  | .letE t v b _ => FvarsLt n t ∧ FvarsLt n v ∧ FvarsLt n b
  | .proj _ _ e => FvarsLt n e

theorem abstractPrefix_bvar : ∀ (k cut i : Nat), abstractPrefix k cut (.bvar i) = .bvar i
  | 0, _, _ => rfl
  | k + 1, cut, i => by simp only [abstractPrefix, Expr.abstract1, abstractPrefix_bvar]

theorem abstractPrefix_fvar_lt :
    ∀ (k cut j : Nat) (t : Expr .anon),
      j < k → abstractPrefix k cut (.fvar j t) = .bvar (cut + (k - 1 - j))
  | 0, _, _, _, h => by omega
  | k + 1, cut, j, t, h => by
    simp only [abstractPrefix, Expr.abstract1]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, abstractPrefix_bvar]
      congr 1; omega
    · rw [ite_eq_right hjk]
      rw [abstractPrefix_fvar_lt k (cut + 1) j t (by omega)]
      congr 1; omega

theorem abstractPrefix_fvar_ge :
    ∀ (k cut j : Nat) (t : Expr .anon),
      k ≤ j → abstractPrefix k cut (.fvar j t) = .fvar j t
  | 0, _, _, _, _ => rfl
  | k + 1, cut, j, t, h => by
    simp only [abstractPrefix, Expr.abstract1]
    rw [ite_eq_right (by omega : j ≠ k)]
    exact abstractPrefix_fvar_ge k (cut + 1) j t (by omega)

theorem abstractPrefix_sort : ∀ (k cut : Nat) (l : Level),
    abstractPrefix k cut (.sort l) = .sort l
  | 0, _, _ => rfl
  | k + 1, cut, l => by simp only [abstractPrefix, Expr.abstract1, abstractPrefix_sort]

theorem abstractPrefix_const : ∀ (k cut : Nat) (n : Key .anon) (ls : List Level),
    abstractPrefix k cut (.const n ls) = .const n ls
  | 0, _, _, _ => rfl
  | k + 1, cut, n, ls => by simp only [abstractPrefix, Expr.abstract1, abstractPrefix_const]

theorem abstractPrefix_app : ∀ (k cut : Nat) (f a : Expr .anon),
    abstractPrefix k cut (.app f a) = .app (abstractPrefix k cut f) (abstractPrefix k cut a)
  | 0, _, _, _ => rfl
  | k + 1, cut, f, a => by simp only [abstractPrefix, Expr.abstract1, abstractPrefix_app]

theorem abstractPrefix_mkAppN (k cut : Nat) :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      abstractPrefix k cut (Expr.mkAppN f args) =
        Expr.mkAppN (abstractPrefix k cut f) (args.map (abstractPrefix k cut))
  | f, [] => rfl
  | f, a :: as => by
    simp only [Expr.mkAppN, List.map_cons, abstractPrefix_mkAppN, abstractPrefix_app]

theorem abstractPrefix_lam : ∀ (k cut : Nat) (t b : Expr .anon) (bm : BinderMeta),
    abstractPrefix k cut (.lam t b bm) =
      .lam (abstractPrefix k cut t) (abstractPrefix k (cut + 1) b) bm
  | 0, _, _, _, _ => rfl
  | k + 1, cut, t, b, bm => by simp only [abstractPrefix, Expr.abstract1, abstractPrefix_lam]

theorem abstractPrefix_forallE : ∀ (k cut : Nat) (t b : Expr .anon) (bm : BinderMeta),
    abstractPrefix k cut (.forallE t b bm) =
      .forallE (abstractPrefix k cut t) (abstractPrefix k (cut + 1) b) bm
  | 0, _, _, _, _ => rfl
  | k + 1, cut, t, b, bm => by simp only [abstractPrefix, Expr.abstract1, abstractPrefix_forallE]

private theorem abstract1_resetMeta (id : Nat) :
    ∀ (e : Expr .anon) (cut : Nat),
      (e.abstract1 id cut).resetMeta = e.resetMeta.abstract1 id cut
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar j t, cut => by
    simp only [Expr.abstract1, Expr.resetMeta]
    split <;> rfl
  | .app f a, cut => by
    simp [Expr.abstract1, Expr.resetMeta, abstract1_resetMeta id f cut,
      abstract1_resetMeta id a cut]
  | .lam t b _, cut => by
    simp [Expr.abstract1, Expr.resetMeta, abstract1_resetMeta id t cut,
      abstract1_resetMeta id b (cut + 1)]
  | .forallE t b _, cut => by
    simp [Expr.abstract1, Expr.resetMeta, abstract1_resetMeta id t cut,
      abstract1_resetMeta id b (cut + 1)]
  | .letE t v b _, cut => by
    simp [Expr.abstract1, Expr.resetMeta, abstract1_resetMeta id t cut,
      abstract1_resetMeta id v cut, abstract1_resetMeta id b (cut + 1)]
  | .proj _ _ e, cut => by
    simp [Expr.abstract1, Expr.resetMeta, abstract1_resetMeta id e cut]

theorem abstractPrefix_resetMeta :
    ∀ (k cut : Nat) (e : Expr .anon),
      (abstractPrefix k cut e).resetMeta = abstractPrefix k cut e.resetMeta
  | 0, _, _ => rfl
  | k + 1, cut, e => by
    simp only [abstractPrefix, abstractPrefix_resetMeta, abstract1_resetMeta]

theorem wrapForalls_append (body : Expr .anon) (bm : BinderMeta) :
    ∀ (ds₁ ds₂ : List (Expr .anon)),
      wrapForalls body (ds₁ ++ ds₂) bm = wrapForalls (wrapForalls body ds₂ bm) ds₁ bm
  | [], _ => rfl
  | d :: ds₁, ds₂ => by simp only [List.cons_append, wrapForalls, wrapForalls_append]

theorem wrapLams_append (body : Expr .anon) (bm : BinderMeta) :
    ∀ (ds₁ ds₂ : List (Expr .anon)),
      wrapLams body (ds₁ ++ ds₂) bm = wrapLams (wrapLams body ds₂ bm) ds₁ bm
  | [], _ => rfl
  | d :: ds₁, ds₂ => by simp only [List.cons_append, wrapLams, wrapLams_append]

theorem wrapForalls_resetMeta_congr {b₁ b₂ : Expr .anon} {bm₁ bm₂ : BinderMeta}
    (hdisp : bm₁.display = bm₂.display) :
    ∀ {ds₁ ds₂ : List (Expr .anon)},
      ds₁.map Expr.resetMeta = ds₂.map Expr.resetMeta →
      b₁.resetMeta = b₂.resetMeta →
      (wrapForalls b₁ ds₁ bm₁).resetMeta = (wrapForalls b₂ ds₂ bm₂).resetMeta
  | [], [], _, hb => hb
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | d₁ :: ds₁, d₂ :: ds₂, h, hb => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := wrapForalls_resetMeta_congr hdisp h.2 hb
    simp only [wrapForalls, Expr.resetMeta, h.1, ih, hdisp]

theorem wrapLams_resetMeta_congr {b₁ b₂ : Expr .anon} {bm₁ bm₂ : BinderMeta}
    (hdisp : bm₁.display = bm₂.display) :
    ∀ {ds₁ ds₂ : List (Expr .anon)},
      ds₁.map Expr.resetMeta = ds₂.map Expr.resetMeta →
      b₁.resetMeta = b₂.resetMeta →
      (wrapLams b₁ ds₁ bm₁).resetMeta = (wrapLams b₂ ds₂ bm₂).resetMeta
  | [], [], _, hb => hb
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | d₁ :: ds₁, d₂ :: ds₂, h, hb => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := wrapLams_resetMeta_congr hdisp h.2 hb
    simp only [wrapLams, Expr.resetMeta, h.1, ih, hdisp]

theorem mkAppN_append :
    ∀ (f : Expr .anon) (as bs : List (Expr .anon)),
      Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs
  | _, [], _ => rfl
  | f, a :: as, bs => by simp only [List.cons_append, Expr.mkAppN, mkAppN_append]

theorem mkAppN_resetMeta_congr :
    ∀ {as₁ as₂ : List (Expr .anon)} {f₁ f₂ : Expr .anon},
      f₁.resetMeta = f₂.resetMeta →
      as₁.map Expr.resetMeta = as₂.map Expr.resetMeta →
      (Expr.mkAppN f₁ as₁).resetMeta = (Expr.mkAppN f₂ as₂).resetMeta
  | [], [], _, _, hf, _ => hf
  | _ :: _, [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, h => by simp at h
  | a₁ :: as₁, a₂ :: as₂, f₁, f₂, hf, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact mkAppN_resetMeta_congr (f₁ := .app f₁ a₁) (f₂ := .app f₂ a₂)
      (by simp [Expr.resetMeta, hf, h.1]) h.2

/-- Closing a telescope of Pis with `closeTelescope` and abstracting the enclosing prefix `0..i-1`
is `Expr.resetMeta`-equal to `wrapForalls` over the abstracted domains and abstracted body,
provided every binder in `bs` has the same `display` as `bm`. -/
theorem abstractPrefix_closeTelescope_resetMeta (bm : BinderMeta) :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      (∀ b ∈ bs, b.2.display = bm.display) →
      (abstractPrefix i 0 (closeTelescope bs i body)).resetMeta =
        (wrapForalls (abstractPrefix (i + bs.length) 0 body)
          (bs.mapIdx fun j b => abstractPrefix (i + j) 0 b.1) bm).resetMeta
  | [], i, body, _ => by simp [closeTelescope, wrapForalls]
  | (dom, bbm) :: bs, i, body, hdisp => by
    have hdisp0 : bbm.display = bm.display := hdisp (dom, bbm) List.mem_cons_self
    have ih := abstractPrefix_closeTelescope_resetMeta bm bs (i + 1) body
      (fun b hb => hdisp b (List.mem_cons_of_mem _ hb))
    simp only [closeTelescope, abstractPrefix_forallE, Expr.resetMeta, List.mapIdx_cons,
      Nat.add_zero, wrapForalls, Expr.forallE.injEq, true_and]
    refine ⟨?_, by simp [hdisp0]⟩
    have hstep : abstractPrefix i 1 ((closeTelescope bs (i + 1) body).abstract1 i 0) =
        abstractPrefix (i + 1) 0 (closeTelescope bs (i + 1) body) := rfl
    rw [hstep, ih]
    apply wrapForalls_resetMeta_congr rfl
    · apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_mapIdx]
      rw [show i + 1 + j = i + (j + 1) by omega]
    · rw [show i + 1 + bs.length = i + (bs.length + 1) by omega]; rfl

/-- Closing a telescope of lambdas with `closeLams` and abstracting the enclosing prefix `0..i-1`
is `Expr.resetMeta`-equal to `wrapLams` over the abstracted domains and abstracted body,
provided every binder in `bs` has the same `display` as `bm`. -/
theorem abstractPrefix_closeLams_resetMeta (bm : BinderMeta) :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      (∀ b ∈ bs, b.2.display = bm.display) →
      (abstractPrefix i 0 (closeLams bs i body)).resetMeta =
        (wrapLams (abstractPrefix (i + bs.length) 0 body)
          (bs.mapIdx fun j b => abstractPrefix (i + j) 0 b.1) bm).resetMeta
  | [], i, body, _ => by simp [closeLams, wrapLams]
  | (dom, bbm) :: bs, i, body, hdisp => by
    have hdisp0 : bbm.display = bm.display := hdisp (dom, bbm) List.mem_cons_self
    have ih := abstractPrefix_closeLams_resetMeta bm bs (i + 1) body
      (fun b hb => hdisp b (List.mem_cons_of_mem _ hb))
    simp only [closeLams, abstractPrefix_lam, Expr.resetMeta, List.mapIdx_cons,
      Nat.add_zero, wrapLams, Expr.lam.injEq, true_and]
    refine ⟨?_, by simp [hdisp0]⟩
    have hstep : abstractPrefix i 1 ((closeLams bs (i + 1) body).abstract1 i 0) =
        abstractPrefix (i + 1) 0 (closeLams bs (i + 1) body) := rfl
    rw [hstep, ih]
    apply wrapLams_resetMeta_congr rfl
    · apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_mapIdx]
      rw [show i + 1 + j = i + (j + 1) by omega]
    · rw [show i + 1 + bs.length = i + (bs.length + 1) by omega]; rfl

/-- Stripping `bs.length` lambdas from `closeLams bs 0 body` yields `abstractPrefix bs.length 0 body`
as the opened body. -/
theorem closeLams_stripLams_body :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      ∃ rbs,
        (abstractPrefix i 0 (closeLams bs i body)).stripLams bs.length =
          some (rbs, abstractPrefix (i + bs.length) 0 body)
  | [], i, body => ⟨[], by simp [closeLams, Expr.stripLams]⟩
  | (dom, bm) :: bs, i, body => by
    obtain ⟨rbs, hst⟩ := closeLams_stripLams_body bs (i + 1) body
    have hstep : abstractPrefix i 1 ((closeLams bs (i + 1) body).abstract1 i 0) =
        abstractPrefix (i + 1) 0 (closeLams bs (i + 1) body) := rfl
    refine ⟨(abstractPrefix i 0 dom, bm) :: rbs, ?_⟩
    simp only [closeLams, abstractPrefix_lam, List.length_cons, Expr.stripLams, hstep, hst,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [show i + 1 + bs.length = i + (bs.length + 1) by omega]

/-- Lifting `abstractPrefix n cut e` by `shift` at `cut` is equal to `abstractPrefix (n + shift) cut e`
whenever `e` has no loose bvars `≥ cut` and all its fvars are `< n`. -/
theorem abstractPrefix_lift_of_bounds (shift : Nat) :
    ∀ (e : Expr .anon) (n cut : Nat),
      e.looseBVarsBounded cut = true →
      FvarsLt n e →
      (abstractPrefix n cut e).liftLooseBVars shift cut = abstractPrefix (n + shift) cut e
  | .bvar i, n, cut, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [abstractPrefix_bvar, Expr.liftLooseBVars, ite_eq_right (by omega : ¬ cut ≤ i)]
  | .fvar j t, n, cut, _, hf => by
    simp only [FvarsLt] at hf
    rw [abstractPrefix_fvar_lt n cut j t hf,
      abstractPrefix_fvar_lt (n + shift) cut j t (by omega)]
    simp only [Expr.liftLooseBVars, ite_eq_left (by omega : cut ≤ cut + (n - 1 - j))]
    congr 1; omega
  | .sort _, _, _, _, _ => by simp [abstractPrefix_sort, Expr.liftLooseBVars]
  | .const _ _, _, _, _, _ => by simp [abstractPrefix_const, Expr.liftLooseBVars]
  | .lit l, n, cut, _, _ => by
    have hlit : ∀ k c, abstractPrefix k c (.lit l) = .lit l := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro c; exact ih (c + 1)
    rw [hlit, hlit]; rfl
  | .app f a, n, cut, hlb, hf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [FvarsLt] at hf
    simp only [abstractPrefix_app, Expr.liftLooseBVars,
      abstractPrefix_lift_of_bounds shift f n cut hlb.1 hf.1,
      abstractPrefix_lift_of_bounds shift a n cut hlb.2 hf.2]
  | .lam t b bm, n, cut, hlb, hf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [FvarsLt] at hf
    simp only [abstractPrefix_lam, Expr.liftLooseBVars,
      abstractPrefix_lift_of_bounds shift t n cut hlb.1 hf.1,
      abstractPrefix_lift_of_bounds shift b n (cut + 1) hlb.2 hf.2]
  | .forallE t b bm, n, cut, hlb, hf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [FvarsLt] at hf
    simp only [abstractPrefix_forallE, Expr.liftLooseBVars,
      abstractPrefix_lift_of_bounds shift t n cut hlb.1 hf.1,
      abstractPrefix_lift_of_bounds shift b n (cut + 1) hlb.2 hf.2]
  | .letE t v b bm, n, cut, hlb, hf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [FvarsLt] at hf
    have hlet : ∀ (k c : Nat) (t v b : Expr .anon),
        abstractPrefix k c (.letE t v b bm) =
          .letE (abstractPrefix k c t) (abstractPrefix k c v) (abstractPrefix k (c + 1) b) bm := by
      intro k; induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ih => intro c t v b; exact ih (c + 1) _ _ _
    rw [hlet, hlet]
    simp only [Expr.liftLooseBVars,
      abstractPrefix_lift_of_bounds shift t n cut hlb.1.1 hf.1,
      abstractPrefix_lift_of_bounds shift v n cut hlb.1.2 hf.2.1,
      abstractPrefix_lift_of_bounds shift b n (cut + 1) hlb.2 hf.2.2]
  | .proj s idx e, n, cut, hlb, hf => by
    simp only [Expr.looseBVarsBounded] at hlb
    simp only [FvarsLt] at hf
    have hproj : ∀ (k c : Nat) (e : Expr .anon),
        abstractPrefix k c (.proj s idx e) = .proj s idx (abstractPrefix k c e) := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih => intro c e; exact ih (c + 1) _
    rw [hproj, hproj]
    simp only [Expr.liftLooseBVars, abstractPrefix_lift_of_bounds shift e n cut hlb hf]

/-- Every free variable produced by `openPisAtFvars n e d` has id `d + j` at position `j`. -/
theorem openPisAtFvars_fvar_ids :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) →
      fvs.length = n ∧ ∀ (j : Nat) (fv : Expr .anon), fvs[j]? = some fv →
        ∃ dom, fv = .fvar (d + j) dom
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, fun _ _ hj => by simp at hj⟩
  | n + 1, .forallE dom b _, d, fvs, rest, h => by
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      obtain ⟨hlen, hids⟩ := openPisAtFvars_fvar_ids n hrec
      refine ⟨by simp [hlen], fun j fv hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact ⟨dom, by simp⟩
      | succ j =>
        obtain ⟨dom', hfv⟩ := hids j fv (by simpa using hj)
        exact ⟨dom', by rw [hfv, show d + 1 + j = d + (j + 1) by omega]⟩
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

/-- Abstracting a list of fvars opened at `d .. d + n - 1` at depth `d + n + extra` yields
the decreasing de Bruijn variable list `BVar (n + extra - 1), ..., BVar extra`. -/
theorem abstractPrefix_openFvars_map {fvs : List (Expr .anon)} {d extra : Nat}
    (hids : ∀ (j : Nat) (fv : Expr .anon), fvs[j]? = some fv → ∃ dom, fv = .fvar (d + j) dom) :
    fvs.map (abstractPrefix (d + fvs.length + extra) 0) =
      (List.range fvs.length).map fun j => .bvar (fvs.length + extra - 1 - j) := by
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  have hj : j < fvs.length := by simpa using hj1
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨dom, hfv⟩ := hids j (fvs[j]'hj) (List.getElem?_eq_getElem hj)
  rw [hfv, abstractPrefix_fvar_lt (d + fvs.length + extra) 0 (d + j) dom (by omega)]
  congr 1; omega

/-- Pure `ClassGen.motiveTy` bridge: abstracting `g.motiveTy c d = some mty` at depth `d`
produces `wrapForalls (.forallE majAbs (.sort g.elim) bm) idxDomsAbs bm` up to `Expr.resetMeta`,
where `majAbs` applies the abstracted class parameters and decreasing index `BVar`s to
`Expr.const ci.ind ci.lvls`. -/
theorem abstractPrefix_motiveTy_resetMeta {g : ClassGen .anon} {c d : Nat} {mty : Expr .anon}
    {bm : BinderMeta} (hdisp : bm.display = default)
    (hmty : g.motiveTy c d = some mty) :
    let ci := g.cls.getD c default
    ∃ (ifs : List (Expr .anon)) (maj : Expr .anon),
      g.major c d = some (ifs, maj) ∧
      ifs.length = ci.nIdx ∧
      (abstractPrefix d 0 mty).resetMeta =
        (wrapForalls
          (.forallE
            (Expr.mkAppN (.const ci.ind ci.lvls)
              (ci.ds.map (abstractPrefix (d + ci.nIdx) 0) ++
                (List.range ci.nIdx).map fun j => .bvar (ci.nIdx - 1 - j)))
            (.sort g.elim) bm)
          (ifs.mapIdx fun j fv => abstractPrefix (d + j) 0 fv.fvarTypeD) bm).resetMeta := by
  unfold ClassGen.motiveTy at hmty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmty
  obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hmty
  have hmaj' := hmaj
  unfold ClassGen.major at hmaj'
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hmaj'
  obtain ⟨ty, _, ⟨ifs', _⟩, hopen, rfl, rfl⟩ := hmaj'
  obtain ⟨hlen, hids⟩ := openPisAtFvars_fvar_ids _ hopen
  refine ⟨ifs', _, hmaj, hlen, ?_⟩
  rw [abstractPrefix_closeTelescope_resetMeta bm (ifs'.map classBinder) d _
    (fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact hdisp.symm)]
  apply wrapForalls_resetMeta_congr rfl
  · apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp [classBinder]
  · simp only [List.length_map, hlen, abstractPrefix_forallE, abstractPrefix_sort,
      abstractPrefix_mkAppN, abstractPrefix_const, List.map_append, Expr.resetMeta, hdisp]
    have hifsMap := abstractPrefix_openFvars_map (extra := 0) hids
    simp only [Nat.add_zero, hlen] at hifsMap
    rw [hifsMap]
    rfl

/-- Pure `classGenRecTy` bridge: `classGenRecTy g c = some gty` is `Expr.resetMeta`-equal to
`wrapForalls` over `g.pre`, the index domains, and the major domain, concluding in
`Expr.mkAppN (.bvar (rP + nIdx - (g.nP + motSlot))) (idxVars ++ [.bvar 0])`. -/
theorem classGenRecTy_resetMeta_eq {g : ClassGen .anon} {c motSlot : Nat} {gty : Expr .anon}
    {bm : BinderMeta} (hdisp : bm.display = default)
    (hpreDisp : ∀ b ∈ g.pre, b.2.display = default)
    (hmotSlot : (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = motSlot)
    (hmotLt : g.nP + motSlot < g.pre.length)
    (hgty : classGenRecTy g c = some gty) :
    let ci := g.cls.getD c default
    let rP := g.pre.length
    ∃ (ifs : List (Expr .anon)) (maj : Expr .anon),
      g.major c rP = some (ifs, maj) ∧
      ifs.length = ci.nIdx ∧
      gty.resetMeta =
        (wrapForalls
          (wrapForalls
            (.forallE
              (Expr.mkAppN (.const ci.ind ci.lvls)
                (ci.ds.map (abstractPrefix (rP + ci.nIdx) 0) ++
                  (List.range ci.nIdx).map fun j => .bvar (ci.nIdx - 1 - j)))
              (Expr.mkAppN (.bvar (rP + ci.nIdx - (g.nP + motSlot)))
                ((List.range ci.nIdx).map (fun j => .bvar (ci.nIdx - j)) ++ [.bvar 0]))
              bm)
            (ifs.mapIdx fun j fv => abstractPrefix (rP + j) 0 fv.fvarTypeD) bm)
          (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1) bm).resetMeta := by
  unfold classGenRecTy at hgty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hgty
  obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hgty
  have hmaj' := hmaj
  unfold ClassGen.major at hmaj'
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hmaj'
  obtain ⟨ty, _, ⟨ifs', _⟩, hopen, rfl, rfl⟩ := hmaj'
  obtain ⟨hlen, hids⟩ := openPisAtFvars_fvar_ids _ hopen
  refine ⟨ifs', _, hmaj, hlen, ?_⟩
  have hclose := abstractPrefix_closeTelescope_resetMeta bm
    (g.pre ++ ifs'.map g.binder ++ [(Expr.mkAppN (.const (g.cls.getD c default).ind
      (g.cls.getD c default).lvls) ((g.cls.getD c default).ds ++ ifs'), g.bm)]) 0
    (Expr.mkAppN (g.motVar c)
      (ifs' ++ [.fvar (g.pre.length + ifs'.length)
        (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
          ((g.cls.getD c default).ds ++ ifs'))]))
    (fun b hb => by
      rcases List.mem_append.mp hb with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact (hpreDisp b h1a).trans hdisp.symm
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1b; exact hdisp.symm
      · simp only [List.mem_singleton] at h2; subst h2; exact hdisp.symm)
  simp only [abstractPrefix, Nat.zero_add] at hclose
  rw [hclose]
  -- Split `wrapForalls` across `pre ++ ifs ++ [maj]`
  have hmapSplit :
      ((g.pre ++ ifs'.map g.binder ++ [(Expr.mkAppN (.const (g.cls.getD c default).ind
        (g.cls.getD c default).lvls) ((g.cls.getD c default).ds ++ ifs'), g.bm)]).mapIdx
        fun j b => abstractPrefix j 0 b.1) =
      (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1) ++
      ((ifs'.mapIdx fun j fv => abstractPrefix (g.pre.length + j) 0 fv.fvarTypeD) ++
        [abstractPrefix (g.pre.length + ifs'.length) 0
          (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
            ((g.cls.getD c default).ds ++ ifs'))]) := by
    rw [List.append_assoc, List.mapIdx_append, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil]
    simp only [List.length_map]
    refine congrArg (List.mapIdx _ g.pre ++ ·) ?_
    refine congrArg₂ (· ++ ·) ?_ ?_
    · apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_mapIdx, List.getElem_map, ClassGen.binder, Nat.add_comm j]
    · simp only [List.cons.injEq, and_true]
      rw [Nat.zero_add, Nat.add_comm ifs'.length]
  rw [hmapSplit, wrapForalls_append, wrapForalls_append]
  simp only [wrapForalls]
  apply wrapForalls_resetMeta_congr rfl rfl
  apply wrapForalls_resetMeta_congr rfl rfl
  -- Compare the `Forall` node (major_ty and conclusion)
  have hlenTot : (g.pre ++ ifs'.map g.binder ++
      [(Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
        ((g.cls.getD c default).ds ++ ifs'), g.bm)]).length = g.pre.length + ifs'.length + 1 := by
    simp; omega
  rw [hlenTot]
  simp only [abstractPrefix_mkAppN, abstractPrefix_const, List.map_append, List.map_singleton,
    Expr.resetMeta]
  have hifs0 := abstractPrefix_openFvars_map (extra := 0) hids
  simp only [Nat.add_zero] at hifs0
  have hifs1 := abstractPrefix_openFvars_map (extra := 1) hids
  have hifs1' : (List.range ifs'.length).map
      (fun j => (Expr.bvar (ifs'.length + 1 - 1 - j) : Expr .anon)) =
      (List.range ifs'.length).map fun j => .bvar (ifs'.length - j) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
  have hmotVar : abstractPrefix (g.pre.length + ifs'.length + 1) 0 (g.motVar c) =
      .bvar (g.pre.length + ifs'.length - (g.nP + motSlot)) := by
    unfold ClassGen.motVar ClassGen.slotVar
    rw [hmotSlot, abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
    congr 1; omega
  have htVar : abstractPrefix (g.pre.length + ifs'.length + 1) 0
      (.fvar (g.pre.length + ifs'.length)
        (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
          ((g.cls.getD c default).ds ++ ifs'))) = .bvar 0 := by
    rw [abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
    congr 1; omega
  rw [hifs0, hifs1, hifs1', hmotVar, htVar, hlen]

/-- Pure `ClassGen.minorTy` bridge: abstracting `g.minorTy c x d = some mty` at depth `d`
produces the nested `wrapForalls` of field domains, IH domains, and conclusion up to
`Expr.resetMeta`. -/
theorem abstractPrefix_minorTy_resetMeta {g : ClassGen .anon} {c d : Nat} {x : ClassCtor .anon}
    {mty : Expr .anon} {bm : BinderMeta} (hdisp : bm.display = default)
    (hmotSlotLt : ∀ t, g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0 < d)
    (hmty : g.minorTy c x d = some mty) :
    let ci := g.cls.getD c default
    ∃ (fvs : List (Expr .anon)) (res : Expr .anon) (ws : List (Expr .anon))
      (ihAbs : List (Expr .anon)),
      openPisAtFvars x.nF x.tyD d = some (fvs, res) ∧
      targetPiDomsWith fvs x.tyN = some ws ∧
      let recs := (List.range x.nF).filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      ihAbs.length = recs.length ∧
      (∀ (l : Nat) (ih : Expr .anon), ihAbs[l]? = some ih →
        let (i, t, tele) := recs.getD l default
        let e := d + x.nF + l
        let motSlot := (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0
        ∃ xs idx,
          g.ihParts t tele (ws.getD i default) e = some (xs, idx) ∧
          xs.length = tele ∧
          ih.resetMeta =
            (wrapForalls
              (.app
                (Expr.mkAppN (.bvar (e + tele - 1 - (g.nP + motSlot)))
                  (idx.map (abstractPrefix (e + tele) 0)))
                (Expr.mkAppN (.bvar (e + tele - 1 - (d + i)))
                  ((List.range tele).map fun j => .bvar (tele - 1 - j))))
              (xs.mapIdx fun j fv => abstractPrefix (e + j) 0 fv.fvarTypeD) bm).resetMeta) ∧
      (abstractPrefix d 0 mty).resetMeta =
        (wrapForalls
          (wrapForalls
            (Expr.mkAppN (.bvar (d + x.nF + recs.length - 1 -
                (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0)))
              ((res.getAppArgs.drop ci.nPc).map (abstractPrefix (d + x.nF + recs.length) 0) ++
                [Expr.mkAppN (.const x.cv.name ci.lvls)
                  (ci.ds.map (abstractPrefix (d + x.nF + recs.length) 0) ++
                    (List.range x.nF).map fun j => .bvar (x.nF + recs.length - 1 - j))]))
            ihAbs bm)
          (fvs.mapIdx fun j fv => abstractPrefix (d + j) 0 fv.fvarTypeD) bm).resetMeta := by
  unfold ClassGen.minorTy at hmty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmty
  obtain ⟨⟨fvs, res⟩, hopen, ws, hws, ihs, hihs, rfl⟩ := hmty
  obtain ⟨hfvsLen, hfvsIds⟩ := openPisAtFvars_fvar_ids x.nF hopen
  set recs := (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  have hmapM : ∀ {α β : Type} (xs' : List α) (ys' : List β) (f : α → Option β),
      xs'.mapM f = some ys' →
      ys'.length = xs'.length ∧
      ∀ (idx : Nat) a b, xs'[idx]? = some a → ys'[idx]? = some b → f a = some b := by
    intro α β xs'
    induction xs' with
    | nil =>
      intro ys' f hm
      have hnil : ys' = [] := by simpa [List.mapM_nil] using hm.symm
      subst hnil
      exact ⟨rfl, fun _ _ _ ha _ => by simp at ha⟩
    | cons hd tl ihL =>
      intro ys' f hm
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
      obtain ⟨y0, hy0, yrest, hyrest, rfl⟩ := hm
      obtain ⟨hlen', hall'⟩ := ihL yrest f hyrest
      refine ⟨by simp [hlen'], fun idx a b ha hb => ?_⟩
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
        subst ha hb; exact hy0
      | succ idx =>
        exact hall' idx a b (by simpa using ha) (by simpa using hb)
  have hihsMap := hmapM (List.range recs.length) ihs _ hihs
  have hihsLen : ihs.length = recs.length := by simpa using hihsMap.1
  have hihAt : ∀ (l : Nat) (ih : Expr .anon × BinderMeta), ihs[l]? = some ih →
      l < recs.length ∧
      let (i, t, tele) := recs.getD l default
      let e := d + x.nF + l
      ∃ xs idx,
        g.ihParts t tele (ws.getD i default) e = some (xs, idx) ∧
        ih = (closeTelescope (xs.map g.binder) e
          (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm) := by
    intro l ih hl
    have hlLt : l < recs.length := by
      have := (List.getElem?_eq_some_iff.mp hl).1; omega
    have hfl := hihsMap.2 l l ih (by simp [List.getElem?_range hlLt]) hl
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfl
    obtain ⟨⟨xs, idx⟩, hparts, rfl⟩ := hfl
    exact ⟨hlLt, xs, idx, hparts, rfl⟩
  let ihAbs := ihs.mapIdx fun l ih => abstractPrefix (d + x.nF + l) 0 ih.1
  refine ⟨fvs, res, ws, ihAbs, hopen, hws, by simp [ihAbs, hihsLen], ?_, ?_⟩
  · intro l ih hget
    simp only [ihAbs, List.getElem?_mapIdx] at hget
    cases hihL : ihs[l]? with
    | none => rw [hihL] at hget; cases hget
    | some ih0 =>
      rw [hihL] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      subst ih
      obtain ⟨hlLt, xs, idx, hparts, hihEq⟩ := hihAt l ih0 hihL
      have hparts' := hparts
      unfold ClassGen.ihParts at hparts'
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hparts'
      obtain ⟨⟨xs', leaf⟩, hopenX, rfl, rfl⟩ := hparts'
      obtain ⟨hxsLen, hxsIds⟩ := openPisAtFvars_fvar_ids _ hopenX
      refine ⟨xs', _, hparts, hxsLen, ?_⟩
      rw [hihEq]
      simp only
      set p := recs.getD l default
      set e := d + x.nF + l
      rw [abstractPrefix_closeTelescope_resetMeta bm (xs'.map g.binder) e _
        (fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact hdisp.symm)]
      apply wrapForalls_resetMeta_congr rfl
      · apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp [ClassGen.binder]
      · simp only [List.length_map, hxsLen, mkAppN_append, Expr.mkAppN, abstractPrefix_app,
          abstractPrefix_mkAppN, Expr.resetMeta]
        have hxsMap := abstractPrefix_openFvars_map (extra := 0) hxsIds
        simp only [Nat.add_zero, hxsLen] at hxsMap
        have hmot : abstractPrefix (e + p.2.2) 0 (g.motVar p.2.1) =
            .bvar (e + p.2.2 - 1 - (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ p.2.1).getD 0)) := by
          unfold ClassGen.motVar ClassGen.slotVar
          have := hmotSlotLt p.2.1
          rw [abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
          congr 1; omega
        have hpMem : p ∈ recs := by
          have : recs[l]? = some p := by
            simp [p, List.getD_eq_getElem?_getD, hlLt]
          exact List.mem_of_getElem? this
        have hpLt : p.1 < x.nF := by
          simp only [recs, List.mem_filterMap, List.mem_range] at hpMem
          obtain ⟨i0, hi0, hmatch⟩ := hpMem
          split at hmatch
          · injection hmatch with hEq; rw [← hEq]; exact hi0
          · cases hmatch
        have hfvI : fvs.getD p.1 default = fvs[p.1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show p.1 < fvs.length by omega]
        obtain ⟨domI, hdomI⟩ := hfvsIds p.1 (fvs[p.1]'(by omega))
          (List.getElem?_eq_getElem (by omega : p.1 < fvs.length))
        have hfvarAbs : abstractPrefix (e + p.2.2) 0 (fvs.getD p.1 default) =
            .bvar (e + p.2.2 - 1 - (d + p.1)) := by
          rw [hfvI, hdomI, abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
          congr 1; omega
        simp only [p, List.getD_eq_getElem?_getD, Option.getD] at hmot hfvarAbs hxsMap ⊢
        rw [hmot, hfvarAbs, hxsMap]
  · -- Full `minorTy` equation
    have hclose := abstractPrefix_closeTelescope_resetMeta bm (fvs.map g.binder ++ ihs) d
      (Expr.mkAppN (g.motVar c)
        (res.getAppArgs.drop (g.cls.getD c default).nPc ++
          [Expr.mkAppN (.const x.cv.name (g.cls.getD c default).lvls)
            ((g.cls.getD c default).ds ++ fvs)]))
      (fun b hb => by
        rcases List.mem_append.mp hb with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact hdisp.symm
        · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp h2
          obtain ⟨_, _, _, _, hihEq⟩ := hihAt l b hl
          rw [hihEq]; exact hdisp.symm)
    rw [hclose]
    have hmapSplit :
        ((fvs.map g.binder ++ ihs).mapIdx fun j b => abstractPrefix (d + j) 0 b.1) =
        (fvs.mapIdx fun j fv => abstractPrefix (d + j) 0 fv.fvarTypeD) ++ ihAbs := by
      rw [List.mapIdx_append]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp [ClassGen.binder]
      · apply List.ext_getElem (by simp [ihAbs])
        intro j hj1 hj2
        simp only [ihAbs, List.getElem_mapIdx, List.length_map, hfvsLen]
        rw [show d + (j + x.nF) = d + x.nF + j by omega]
    rw [hmapSplit, wrapForalls_append]
    apply wrapForalls_resetMeta_congr rfl rfl
    apply wrapForalls_resetMeta_congr rfl rfl
    have hlenTot : d + (fvs.map g.binder ++ ihs).length = d + x.nF + recs.length := by
      simp [hfvsLen, hihsLen, Nat.add_assoc]
    rw [hlenTot]
    simp only [abstractPrefix_mkAppN, abstractPrefix_const, List.map_append, List.map_singleton]
    have hmot : abstractPrefix (d + x.nF + recs.length) 0 (g.motVar c) =
        .bvar (d + x.nF + recs.length - 1 -
          (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0)) := by
      unfold ClassGen.motVar ClassGen.slotVar
      have := hmotSlotLt c
      rw [abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
      congr 1; omega
    have hfvsMap := abstractPrefix_openFvars_map (extra := recs.length) hfvsIds
    rw [hfvsLen] at hfvsMap
    rw [hmot, hfvsMap]

private theorem option_filterMapM_loop_spec {α β γ : Type}
    (f : α → Option (Option β)) (g : α → Option γ) (P : γ → β → Prop)
    (hstep : ∀ a mo, f a = some mo →
      (mo = none ∧ g a = none) ∨ (∃ b c, mo = some b ∧ g a = some c ∧ P c b)) :
    ∀ (is : List α) (accG : List γ) (accB out : List β),
      accB.reverse.length = accG.length →
      (∀ (l : Nat) c b, accG[l]? = some c → accB.reverse[l]? = some b → P c b) →
      List.filterMapM.loop f is accB = some out →
      out.length = (accG ++ is.filterMap g).length ∧
      ∀ (l : Nat) c b, (accG ++ is.filterMap g)[l]? = some c → out[l]? = some b → P c b
  | [], accG, accB, out, hlen, hall, h => by
    unfold List.filterMapM.loop at h
    simp only [pure, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hlen, by simpa using hall⟩
  | a :: rest, accG, accB, out, hlen, hall, h => by
    unfold List.filterMapM.loop at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨mo, hmo, hrest⟩ := h
    rcases hstep a mo hmo with ⟨rfl, hga⟩ | ⟨b0, c0, rfl, hga, hp0⟩
    · simpa [List.filterMap_cons, hga] using
        option_filterMapM_loop_spec f g P hstep rest accG accB out hlen hall hrest
    · have hlen' : (b0 :: accB).reverse.length = (accG ++ [c0]).length := by
        simp [hlen]
      have hall' : ∀ (l : Nat) c b, (accG ++ [c0])[l]? = some c →
          (b0 :: accB).reverse[l]? = some b → P c b := by
        intro l c b hc hb
        rw [List.reverse_cons] at hb
        by_cases hlt : l < accG.length
        · rw [List.getElem?_append_left hlt] at hc
          rw [List.getElem?_append_left (by omega)] at hb
          exact hall l c b hc hb
        · have heq : l = accG.length := by
            have := (List.getElem?_eq_some_iff.mp hc).1
            simp at this; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hc
          rw [List.getElem?_append_right (by omega), show accG.length - accB.reverse.length = 0 by omega] at hb
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hb
          subst hc hb; exact hp0
      have hrec := option_filterMapM_loop_spec f g P hstep rest (accG ++ [c0]) (b0 :: accB) out
        hlen' hall' hrest
      simpa [List.filterMap_cons, hga, List.append_assoc] using hrec

private theorem option_filterMapM_spec {α β γ : Type}
    {f : α → Option (Option β)} (g : α → Option γ) (P : γ → β → Prop)
    {is : List α} {out : List β} (h : is.filterMapM f = some out)
    (hstep : ∀ a mo, f a = some mo →
      (mo = none ∧ g a = none) ∨ (∃ b c, mo = some b ∧ g a = some c ∧ P c b)) :
    out.length = (is.filterMap g).length ∧
    ∀ (l : Nat) c b, (is.filterMap g)[l]? = some c → out[l]? = some b → P c b := by
  simpa using option_filterMapM_loop_spec f g P hstep is [] [] out rfl
    (fun _ _ _ hc _ => by simp at hc) h

/-- Pure `classGenRule` opened-body bridge: stripping `g.pre.length + x.nF` lambdas from
`classGenRule g recOf rlvls c x = some gen` yields an opened body `rbody` whose `Expr.resetMeta`
is `Expr.mkAppN (.bvar (bodyDepth - 1 - (g.nP + s))) (fieldBvars ++ ihAbs)`. -/
theorem classGenRule_opened_body_resetMeta {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {rlvls : List Level} {c : Nat} {x : ClassCtor .anon} {gen : Expr .anon}
    {bm : BinderMeta} (hdisp : bm.display = default)
    (hparamsIds : ∀ (j : Nat) (p : Expr .anon), j < g.nP → g.params[j]? = some p →
      ∃ dom, p = .fvar j dom)
    (hparamsLen : g.params.length = g.nP)
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hgen : classGenRule g recOf rlvls c x = some gen) :
    let rP := g.pre.length
    let bodyDepth := rP + x.nF
    ∃ (s : Nat) (fvs : List (Expr .anon)) (res : Expr .anon) (ws : List (Expr .anon))
      (rbs : List (Expr .anon × BinderMeta)) (rbody : Expr .anon) (ihAbs : List (Expr .anon)),
      s < g.slots.length ∧
      (match g.slots.getD s default with
        | .minor c' C _ => c' = c ∧ C = x.cv.name
        | _ => False) ∧
      openPisAtFvars x.nF x.tyD rP = some (fvs, res) ∧
      targetPiDomsWith fvs x.tyN = some ws ∧
      gen.stripLams bodyDepth = some (rbs, rbody) ∧
      let recs := (List.range x.nF).filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      ihAbs.length = recs.length ∧
      (∀ (l : Nat) (ih : Expr .anon), ihAbs[l]? = some ih →
        let (i, t, tele) := recs.getD l default
        let innerDepth := bodyDepth + tele
        ∃ xs idx rKey,
          g.ihParts t tele (ws.getD i default) bodyDepth = some (xs, idx) ∧
          recOf t = some rKey ∧
          xs.length = tele ∧
          ih.resetMeta =
            (wrapLams
              (.app
                (Expr.mkAppN (.const rKey rlvls)
                  (((List.range rP).map fun j => .bvar (innerDepth - 1 - j)) ++
                    idx.map (abstractPrefix innerDepth 0)))
                (Expr.mkAppN (.bvar ((x.nF - 1 - i) + tele))
                  ((List.range tele).map fun j => .bvar (tele - 1 - j))))
              (xs.mapIdx fun j fv => abstractPrefix (bodyDepth + j) 0 fv.fvarTypeD) bm).resetMeta) ∧
      rbody.resetMeta =
        (Expr.mkAppN (.bvar (bodyDepth - 1 - (g.nP + s)))
          (((List.range x.nF).map fun j => .bvar (x.nF - 1 - j)) ++ ihAbs)).resetMeta := by
  unfold classGenRule at hgen
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hgen
  obtain ⟨⟨s, sl⟩, hfind, ⟨fvs, res⟩, hopen, ws, hws, ihs, hihs, rfl⟩ := hgen
  obtain ⟨hfvsLen, hfvsIds⟩ := openPisAtFvars_fvar_ids x.nF hopen
  have hmemFind := List.mem_of_find?_eq_some hfind
  have hpredFind := List.find?_some hfind
  have hsLt : s < g.slots.length ∧ g.slots[s]? = some sl := by
    rw [List.mem_iff_getElem?] at hmemFind
    obtain ⟨idx, hidx⟩ := hmemFind
    obtain ⟨hltZip, hvalZip⟩ := List.getElem?_eq_some_iff.mp hidx
    simp only [List.length_zip, List.length_range, Nat.min_self] at hltZip
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hvalZip
    obtain ⟨rfl, rfl⟩ := hvalZip
    exact ⟨hltZip, List.getElem?_eq_getElem hltZip⟩
  have hslMatch : match g.slots.getD s default with
      | .minor c' C _ => c' = c ∧ C = x.cv.name
      | _ => False := by
    rw [List.getD_eq_getElem?_getD, hsLt.2]
    cases sl with
    | motive _ => simp at hpredFind
    | minor c' C _ =>
      simp only [Option.getD_some]
      exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp hpredFind).1,
        eq_of_beq (Bool.and_eq_true_iff.mp hpredFind).2⟩
  obtain ⟨rbs, hst⟩ := closeLams_stripLams_body (g.pre ++ fvs.map g.binder) 0
    (Expr.mkAppN (g.slotVar s) (fvs ++ ihs))
  simp only [abstractPrefix, Nat.zero_add, List.length_append, List.length_map, hfvsLen] at hst
  -- Characterize `ihs` from `List.filterMapM`
  set pvars := (List.range g.pre.length).map fun i =>
    if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)
  have hpvarsAbs : ∀ (k : Nat), g.pre.length ≤ k →
      pvars.map (abstractPrefix k 0) = (List.range g.pre.length).map fun j => .bvar (k - 1 - j) := by
    intro k hk
    apply List.ext_getElem (by simp [pvars])
    intro j hj1 hj2
    simp only [pvars, List.getElem_map, List.getElem_range]
    have hjLt : j < g.pre.length := by simp [pvars] at hj1; exact hj1
    by_cases hjn : j < g.nP
    · rw [ite_eq_left hjn]
      have hget : g.params.getD j default = g.params[j]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < g.params.length)]
      obtain ⟨dom, hdom⟩ := hparamsIds j (g.params[j]'(by omega)) hjn
        (List.getElem?_eq_getElem (by omega : j < g.params.length))
      rw [hget, hdom, abstractPrefix_fvar_lt k 0 j dom (by omega)]
      congr 1; omega
    · rw [ite_eq_right hjn]
      unfold ClassGen.slotVar
      rw [abstractPrefix_fvar_lt k 0 (g.nP + (j - g.nP)) _ (by omega)]
      congr 1; omega
  -- Relate `filterMapM` to `recs` via `option_filterMapM_spec`
  set recs := (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  obtain ⟨hihsLen, hihsAt⟩ := option_filterMapM_spec
    (g := fun i => match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none)
    (P := fun p ih =>
      ∃ xs idx rKey,
        g.ihParts p.2.1 p.2.2 (ws.getD p.1 default) (g.pre.length + x.nF) = some (xs, idx) ∧
        recOf p.2.1 = some rKey ∧
        ih = closeLams (xs.map g.binder) (g.pre.length + x.nF)
          (Expr.mkAppN (.const rKey rlvls) (pvars ++ idx ++ [Expr.mkAppN (fvs.getD p.1 default) xs])))
    hihs
    (fun i mo hmo => by
      cases hk : x.kinds.getD i .ordinary with
      | ordinary =>
        rw [hk] at hmo; injection hmo with hmo; subst hmo
        exact Or.inl ⟨rfl, rfl⟩
      | recursive t tele =>
        rw [hk] at hmo
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hmo
        obtain ⟨⟨xs, idx⟩, hparts, rKey, hrec, rfl⟩ := hmo
        exact Or.inr ⟨_, (i, t, tele), rfl, rfl, xs, idx, rKey, hparts, hrec, rfl⟩)
  change ihs.length = recs.length at hihsLen
  let ihAbs := ihs.map (abstractPrefix (g.pre.length + x.nF) 0)
  refine ⟨s, fvs, res, ws, rbs, abstractPrefix (g.pre.length + x.nF) 0
    (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)), ihAbs,
    hsLt.1, hslMatch, hopen, hws, hst, by rw [List.length_map]; exact hihsLen, ?_, ?_⟩
  · intro l ih hget
    simp only [ihAbs, List.getElem?_map] at hget
    cases hihL : ihs[l]? with
    | none => rw [hihL] at hget; cases hget
    | some ih0 =>
      rw [hihL] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      subst ih
      have hlLt : l < recs.length := by
        have := (List.getElem?_eq_some_iff.mp hihL).1; omega
      set p := recs.getD l default
      have hpGet : recs[l]? = some p := by
        rw [List.getElem?_eq_getElem hlLt]
        dsimp only [p]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlLt]
        rfl
      obtain ⟨xs, idx, rKey, hparts, hrecKey, hihEq⟩ := hihsAt l p ih0 hpGet hihL
      have hparts' := hparts
      unfold ClassGen.ihParts at hparts'
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hparts'
      obtain ⟨⟨xs', leaf⟩, hopenX, rfl, rfl⟩ := hparts'
      obtain ⟨hxsLen, hxsIds⟩ := openPisAtFvars_fvar_ids _ hopenX
      refine ⟨xs', _, rKey, hparts, hrecKey, hxsLen, ?_⟩
      rw [hihEq]
      rw [abstractPrefix_closeLams_resetMeta bm (xs'.map g.binder) (g.pre.length + x.nF) _
        (fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact hdisp.symm)]
      apply wrapLams_resetMeta_congr rfl
      · apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp [ClassGen.binder]
      · simp only [List.length_map, hxsLen, mkAppN_append, Expr.mkAppN, abstractPrefix_app,
          abstractPrefix_mkAppN, abstractPrefix_const]
        have hpv := hpvarsAbs (g.pre.length + x.nF + p.2.2) (by omega)
        have hxsMap := abstractPrefix_openFvars_map (extra := 0) hxsIds
        simp only [Nat.add_zero, hxsLen] at hxsMap
        have hpMem : p ∈ recs := List.mem_of_getElem? hpGet
        have hpLt : p.1 < x.nF := by
          simp only [recs, List.mem_filterMap, List.mem_range] at hpMem
          obtain ⟨i0, hi0, hmatch⟩ := hpMem
          split at hmatch
          · injection hmatch with hEq; rw [← hEq]; exact hi0
          · cases hmatch
        have hfvI : fvs.getD p.1 default = fvs[p.1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show p.1 < fvs.length by omega]
        obtain ⟨domI, hdomI⟩ := hfvsIds p.1 (fvs[p.1]'(by omega))
          (List.getElem?_eq_getElem (by omega : p.1 < fvs.length))
        have hfvarAbs : abstractPrefix (g.pre.length + x.nF + p.2.2) 0 (fvs.getD p.1 default) =
            .bvar (x.nF - 1 - p.1 + p.2.2) := by
          rw [hfvI, hdomI, abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
          congr 1; omega
        simp only [p, recs, List.getD_eq_getElem?_getD, Option.getD] at hpv hfvarAbs hxsMap ⊢
        rw [hpv, hfvarAbs, hxsMap]
  · -- Opened body equality
    simp only [abstractPrefix_mkAppN, List.map_append]
    have hslot : abstractPrefix (g.pre.length + x.nF) 0 (g.slotVar s) =
        .bvar (g.pre.length + x.nF - 1 - (g.nP + s)) := by
      unfold ClassGen.slotVar
      rw [abstractPrefix_fvar_lt _ 0 _ _ (by omega)]
      congr 1; omega
    have hfvsMap := abstractPrefix_openFvars_map (extra := 0) hfvsIds
    simp only [Nat.add_zero, hfvsLen] at hfvsMap
    rw [hslot, hfvsMap]

/-! ## Section 2: `RepTele` and `TmExact` specifications for low-level builder helpers -/

/-- Depth-indexed telescope representation on the heap: the `j`-th domain in `doms` is `TmExact`
at binder depth `k + j`. -/
inductive RepTele (κ : _root_.Address → KKey) (Γ : Nat → KExpr) (h : Heap F) :
    Nat → List KExpr → SV → Prop
  | nil {k p} :
      loadValue h p = .ok (.construct kexprListEnum "Nil" []) →
      RepTele κ Γ h k [] p
  | cons {k d ds pd pds p} :
      loadValue h p = .ok (.construct kexprListEnum "Cons" [pd, pds]) →
      Decl.TmExact κ 0 Γ h k d pd →
      RepTele κ Γ h (k + 1) ds pds →
      RepTele κ Γ h k (d :: ds) p

private theorem loadValue_mono {h h' : Heap F} {p v : SV}
    (ext : Heap.Extends h h') (hld : loadValue h p = .ok v) :
    loadValue h' p = .ok v := by
  cases p with
  | ptr t i =>
    simp only [loadValue] at hld ⊢
    cases hget : h[i]? with
    | none => rw [hget] at hld; cases hld
    | some val =>
      rw [hget] at hld
      rw [ext.getElem?_eq hget]
      exact hld
  | _ => simp [loadValue] at hld

theorem RepTele.mono {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h h' : Heap F}
    {k : Nat} {doms : List KExpr} {p : SV}
    (ext : Heap.Extends h h') (hr : RepTele κ Γ h k doms p) :
    RepTele κ Γ h' k doms p := by
  induction hr with
  | nil hld => exact .nil (loadValue_mono ext hld)
  | cons hld hd _ ih => exact .cons (loadValue_mono ext hld) (hd.mono ext) ih

private abbrev kexprTyG : Generic.Ty :=
  .ptr (.named "KernelTypes::KExprNode" [])

private abbrev fieldTyG : Generic.Ty := .field

private abbrev addrTyG : Generic.Ty := .ptr (.array .field 32)

private theorem getElem?_of_loadValue_construct {h : Heap F} {p : SV} {en tag : String}
    {args : List SV} (hld : loadValue h p = .ok (.construct en tag args)) :
    ∃ addr, p = .ptr (.enum en) addr ∧ h[addr]? = some (.construct en tag args) := by
  cases p with
  | ptr t addr =>
    simp only [loadValue] at hld
    cases hget : h[addr]? with
    | none => rw [hget] at hld; cases hld
    | some v =>
      rw [hget] at hld
      by_cases hty : v.type = t
      · simp only [hty, ne_eq, not_true_eq_false, ↓reduceIte, bind, pure, Except.pure,
          Except.bind, Except.ok.injEq] at hld
        subst hld
        simp only [Value.type] at hty
        subst hty
        exact ⟨addr, rfl, hget⟩
      · simp [hty] at hld
  | _ => simp [loadValue] at hld

private theorem loadValue_of_getElem?_construct {h : Heap F} {addr : Nat} {en tag : String}
    {args : List SV} (hget : h[addr]? = some (.construct en tag args)) :
    loadValue h (.ptr (.enum en) addr) = .ok (.construct en tag args) := by
  simp [loadValue, hget]

/-- Convert `RepTele` to a `RepList` of `(depth, expr)` pairs so `Lib.Lists.*_spec` applies directly. -/
theorem RepTele.toRepList {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {k : Nat} {doms : List KExpr} {p : SV},
      RepTele κ Γ h k doms p →
      RepList kexprListEnum (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
        h (doms.mapIdx fun j d => (k + j, d)) p
  | _, [], _, .nil hld => by
    obtain ⟨addr, rfl, hget⟩ := getElem?_of_loadValue_construct hld
    exact .nil hget
  | k, d :: ds, _, .cons hld hd hds => by
    obtain ⟨addr, rfl, hget⟩ := getElem?_of_loadValue_construct hld
    simp only [List.mapIdx_cons, Nat.add_zero]
    have hrec := hds.toRepList
    have heq : (ds.mapIdx fun j d' => (k + 1 + j, d')) =
        (ds.mapIdx fun j d' => (k + (j + 1), d')) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_mapIdx, Prod.mk.injEq, and_true]; omega
    rw [heq] at hrec
    exact .cons hget (x := (k, d)) hd hrec

/-- Convert a `RepList` of `(depth, expr)` pairs back into `RepTele`. -/
theorem RepTele.ofRepList {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F} :
    ∀ {doms : List KExpr} {k : Nat} {p : SV},
      RepList kexprListEnum (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
        h (doms.mapIdx fun j d => (k + j, d)) p →
      RepTele κ Γ h k doms p
  | [], _, _, hr => by
    cases hr with | nil hget => exact .nil (loadValue_of_getElem?_construct hget)
  | d :: ds, k, _, hr => by
    simp only [List.mapIdx_cons, Nat.add_zero] at hr
    cases hr with
    | cons hget hd hds =>
      have heq : (ds.mapIdx fun j d' => (k + (j + 1), d')) =
          (ds.mapIdx fun j d' => (k + 1 + j, d')) := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp only [List.getElem_mapIdx, Prod.mk.injEq, and_true]; omega
      rw [heq] at hds
      exact .cons (loadValue_of_getElem?_construct hget) hd (RepTele.ofRepList hds)

private theorem tmExact_bvar_snoc {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k i : Nat} (hlt : i < k) (hsmall : i < 9223372036854775808) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "BVar" [.field (i : F)]]) k (.bvar i)
      (.ptr (.enum kexprEnum) h.length) := by
  have hmod : i < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  have hv : ZMod.val (i : F) = i := ZMod.val_natCast_of_lt hmod
  have hcell : (h ++ [.construct kexprEnum "BVar" [.field (i : F)]])[h.length]? =
      some (.construct kexprEnum "BVar" [.field (i : F)]) := by simp
  simpa [hv] using Decl.TmExact.bvarLocal (κ := κ) (d := 0) (Γ := Γ) hcell (by omega) (by omega)

private theorem tmExact_app_snoc {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {F' A : KExpr} {pf pa : SV}
    (hf : Decl.TmExact κ 0 Γ h k F' pf) (ha : Decl.TmExact κ 0 Γ h k A pa) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "App" [pf, pa]]) k (.app F' A)
      (.ptr (.enum kexprEnum) h.length) :=
  .app (by simp) (hf.mono (Heap.Extends.snoc _ _)) (ha.mono (Heap.Extends.snoc _ _))

private theorem tmExact_forall_snoc {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {T B : KExpr} {ℓ : KLevel} {pt pb pℓ : SV}
    (ht : Decl.TmExact κ 0 Γ h k T pt) (hb : Decl.TmExact κ 0 Γ h (k + 1) B pb)
    (hℓ : RepKLevel h ℓ pℓ) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "Forall" [pt, pb, pℓ]]) k
      (.forallE T B (Core.bmeta ℓ)) (.ptr (.enum kexprEnum) h.length) :=
  .forallE (by simp) (ht.mono (Heap.Extends.snoc _ _)) (hb.mono (Heap.Extends.snoc _ _))
    (hℓ.mono (Heap.Extends.snoc _ _))

private theorem tmExact_lam_snoc {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {T B : KExpr} {ℓ : KLevel} {pt pb pℓ : SV}
    (ht : Decl.TmExact κ 0 Γ h k T pt) (hb : Decl.TmExact κ 0 Γ h (k + 1) B pb)
    (hℓ : RepKLevel h ℓ pℓ) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "Lam" [pt, pb, pℓ]]) k
      (.lam T B (Core.bmeta ℓ)) (.ptr (.enum kexprEnum) h.length) :=
  .lam (by simp) (ht.mono (Heap.Extends.snoc _ _)) (hb.mono (Heap.Extends.snoc _ _))
    (hℓ.mono (Heap.Extends.snoc _ _))

/-- `KernelCheck::wrap_foralls` wraps a `RepTele` of domains around a `TmExact` body. -/
theorem wrap_foralls_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {doms : List KExpr} {k : Nat} {body : KExpr} {ℓ : KLevel} {pbody pdoms pℓ r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      RepTele κ Γ h k doms pdoms →
      Decl.TmExact κ 0 Γ h (k + doms.length) body pbody →
      RepKLevel h ℓ pℓ →
      ObsFn Obs.W "KernelCheck::wrap_foralls" [pbody, pdoms, pℓ] h r h' cs →
      Decl.TmExact κ 0 Γ h' k (wrapForalls body doms (Core.bmeta ℓ)) r
  | [], k, body, ℓ, pbody, pdoms, pℓ, r, h, h', cs, hdoms, hbody, _, ev => by
    match Obs.«KernelCheck::wrap_foralls».obs ev with
    | .Nil (he21 := hr) (he22 := hh) .. =>
      subst hr hh; simpa [wrapForalls] using hbody
    | .Cons (ld12 := ld) .. =>
      cases hdoms with | nil hld => simp [hld] at ld
  | d :: ds, k, body, ℓ, pbody, pdoms, pℓ, r, h, h', cs, hdoms, hbody, hℓ, ev => by
    cases hdoms with
    | cons hld hd hds =>
      match Obs.«KernelCheck::wrap_foralls».obs ev with
      | .Nil (ld12 := ld) .. => simp [hld] at ld
      | .Cons (ld12 := ld) (he45 := hr) (hm44 := hh) (ev70 := evRec) .. =>
        subst hr hh
        rw [hld] at ld
        injection ld with hval
        injection hval with _ _ hargs
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl⟩ := hargs
        have hbody' : Decl.TmExact κ 0 Γ h (k + 1 + ds.length) body pbody := by
          rw [show k + 1 + ds.length = k + (d :: ds).length by simp; omega]; exact hbody
        have hrec := wrap_foralls_tmExact hds hbody' hℓ evRec
        exact tmExact_forall_snoc (hd.mono evRec.heap_extends) hrec (hℓ.mono evRec.heap_extends)

/-- `KernelCheck::wrap_lams` wraps a `RepTele` of domains around a `TmExact` body. -/
theorem wrap_lams_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {doms : List KExpr} {k : Nat} {body : KExpr} {ℓ : KLevel} {pbody pdoms pℓ r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      RepTele κ Γ h k doms pdoms →
      Decl.TmExact κ 0 Γ h (k + doms.length) body pbody →
      RepKLevel h ℓ pℓ →
      ObsFn Obs.W "KernelCheck::wrap_lams" [pbody, pdoms, pℓ] h r h' cs →
      Decl.TmExact κ 0 Γ h' k (wrapLams body doms (Core.bmeta ℓ)) r
  | [], k, body, ℓ, pbody, pdoms, pℓ, r, h, h', cs, hdoms, hbody, _, ev => by
    match Obs.«KernelCheck::wrap_lams».obs ev with
    | .Nil (he21 := hr) (he22 := hh) .. =>
      subst hr hh; simpa [wrapLams] using hbody
    | .Cons (ld12 := ld) .. =>
      cases hdoms with | nil hld => simp [hld] at ld
  | d :: ds, k, body, ℓ, pbody, pdoms, pℓ, r, h, h', cs, hdoms, hbody, hℓ, ev => by
    cases hdoms with
    | cons hld hd hds =>
      match Obs.«KernelCheck::wrap_lams».obs ev with
      | .Nil (ld12 := ld) .. => simp [hld] at ld
      | .Cons (ld12 := ld) (he45 := hr) (hm44 := hh) (ev70 := evRec) .. =>
        subst hr hh
        rw [hld] at ld
        injection ld with hval
        injection hval with _ _ hargs
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl⟩ := hargs
        have hbody' : Decl.TmExact κ 0 Γ h (k + 1 + ds.length) body pbody := by
          rw [show k + 1 + ds.length = k + (d :: ds).length by simp; omega]; exact hbody
        have hrec := wrap_lams_tmExact hds hbody' hℓ evRec
        exact tmExact_lam_snoc (hd.mono evRec.heap_extends) hrec (hℓ.mono evRec.heap_extends)

/-- `KernelCheck::list_lift_indices` lifts each `j`-th domain in a `RepTele` by `shift` at cutoff
`i + j`. -/
theorem list_lift_indices_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {doms : List KExpr} {k shift i : Nat} {pdoms r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      shift < 4611686018427387904 →
      i + doms.length < 4294967296 →
      RepTele κ Γ h (k + i) doms pdoms →
      ObsFn Obs.W "KernelCheck::list_lift_indices" [pdoms, .field (shift : F), .field (i : F)] h r h' cs →
      RepTele κ Γ h' (k + shift + i) (doms.mapIdx fun j d => d.liftLooseBVars shift (i + j)) r
  | [], k, shift, i, pdoms, r, h, h', cs, _, _, _, hdoms, ev => by
    match Obs.«KernelCheck::list_lift_indices».obs ev with
    | .Nil (he24 := hr) (hm23 := hh) .. =>
      subst hr hh
      exact .nil (by simp [loadValue])
    | .Cons (ld12 := ld) .. =>
      cases hdoms with | nil hld => simp [hld] at ld
  | d :: ds, k, shift, i, pdoms, r, h, h', cs, bd, hsh, hibnd, hdoms, ev => by
    cases hdoms with
    | @cons _ _ _ _ pds _ hld hd hds =>
      match Obs.«KernelCheck::list_lift_indices».obs ev with
      | .Nil (ld12 := ld) .. => simp [hld] at ld
      | .Cons (v54 := v54) (v55 := v55) (m57 := m57) (m93 := m93)
          (cs65 := csL) (cs101 := csR)
          (ld12 := ld) (ev67 := evLift) (op134 := opInc)
          (ev103 := evRec) (he50 := hr) (hm49 := hh) (hc136 := hcalls) .. =>
        subst hr hh
        rw [hld] at ld
        injection ld with hval
        injection hval with _ _ hargs
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl⟩ := hargs
        have bdL : Bounded csL := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        have bdR : Bounded csR := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        have hlift := expr_lift_tmExact bdL hsh (by simp at hibnd; omega) hd evLift
        rw [show k + i + shift = k + shift + i by omega] at hlift
        rw [Decl.evalBinOp_add_one i opInc] at evRec
        have hds' : RepTele κ Γ m57 (k + (i + 1)) ds pds := by
          rw [show k + (i + 1) = k + i + 1 by omega]
          exact hds.mono evLift.heap_extends
        have hrec := list_lift_indices_tmExact bdR hsh (by simp at hibnd; omega) hds' evRec
        have hsnoc : Heap.Extends m93 (m93 ++ [.construct kexprListEnum "Cons" [v54, v55]]) :=
          Heap.Extends.snoc _ _
        simp only [List.mapIdx_cons, Nat.add_zero]
        have hmapEq : (ds.mapIdx fun j d' => d'.liftLooseBVars shift (i + 1 + j)) =
            (ds.mapIdx fun j d' => d'.liftLooseBVars shift (i + (j + 1))) := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_mapIdx]
          rw [show i + 1 + j = i + (j + 1) by omega]
        rw [hmapEq] at hrec
        rw [show k + shift + (i + 1) = k + shift + i + 1 by omega] at hrec
        exact .cons (by simp [loadValue])
          (hlift.mono (evRec.heap_extends.trans hsnoc)) (hrec.mono hsnoc)

/-- `KernelCheck::list_lift_each` lifts every expression in a `RepList` by `shift` at `cut`. -/
theorem list_lift_each_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {es : List KExpr} {k shift cut : Nat} {pes r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      shift < 4611686018427387904 →
      cut < 4294967296 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' k E p) h es pes →
      ObsFn Obs.W "KernelCheck::list_lift_each" [pes, .field (shift : F), .field (cut : F)] h r h' cs →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' (k + shift) E p) h'
        (es.map fun e => e.liftLooseBVars shift cut) r
  | [], k, shift, cut, pes, r, h, h', cs, _, _, _, hes, ev => by
    match Obs.«KernelCheck::list_lift_each».obs ev with
    | .Nil (he24 := hr) (hm23 := hh) .. =>
      subst hr hh
      exact .nil (by simp)
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hes ld; cases hnil
  | e :: es, k, shift, cut, pes, r, h, h', cs, bd, hsh, hcut, hes, ev => by
    match Obs.«KernelCheck::list_lift_each».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hes ld
    | .Cons (v54 := v54) (v55 := v55) (m93 := m93) (cs65 := csL) (cs101 := csR)
        (ld12 := ld) (ev67 := evLift) (ev103 := evRec)
        (he50 := hr) (hm49 := hh) (hc128 := hcalls) .. =>
      subst hr hh
      obtain ⟨pe, pes', hcons, he, hes'⟩ := Lib.rep_cons_of_load hes ld
      injection hcons with h1 h2; subst h1 h2
      have bdL : Bounded csL := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      have bdR : Bounded csR := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      have hlift := expr_lift_tmExact bdL hsh hcut he evLift
      have hesL := repList_heapMono₂ kexprListEnum
        (fun {_ _} _ _ ext htm => htm.mono ext) evLift.heap_extends hes'
      have hrec := list_lift_each_tmExact bdR hsh hcut hesL evRec
      have hsnoc : Heap.Extends m93 (m93 ++ [.construct kexprListEnum "Cons" [v54, v55]]) :=
        Heap.Extends.snoc _ _
      exact .cons (by simp)
        (hlift.mono (evRec.heap_extends.trans hsnoc))
        (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext) hsnoc hrec)

/-- `KernelCheck::apply_spine_expr` builds `Expr.mkAppN` on `TmExact` arguments. -/
theorem apply_spine_expr_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {args : List KExpr} {k : Nat} {H : KExpr} {ph pargs r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      Decl.TmExact κ 0 Γ h k H ph →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' k E p) h args pargs →
      ObsFn Obs.W "KernelCheck::apply_spine_expr" [ph, pargs] h r h' cs →
      Decl.TmExact κ 0 Γ h' k (Expr.mkAppN H args) r
  | [], k, H, ph, pargs, r, h, h', cs, hH, hargs, ev => by
    match Obs.«KernelCheck::apply_spine_expr».obs ev with
    | .Nil (he21 := hr) (he22 := hh) .. => subst hr hh; exact hH
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hargs ld; cases hnil
  | a :: args, k, H, ph, pargs, r, h, h', cs, hH, hargs, ev => by
    match Obs.«KernelCheck::apply_spine_expr».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hargs ld
    | .Cons (x_a := xa) (ld12 := ld) (hm58 := hsnocEq) (ev46 := evRec) .. =>
      subst hsnocEq
      obtain ⟨pa, pargs', hcons, ha, hargs'⟩ := Lib.rep_cons_of_load hargs ld
      injection hcons with h1 h2; subst h1 h2
      have hsnoc : Heap.Extends h (h ++ [.construct kexprEnum "App" [ph, xa]]) :=
        Heap.Extends.snoc _ _
      exact apply_spine_expr_tmExact (args := args) (H := .app H a) (tmExact_app_snoc hH ha)
        (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext) hsnoc hargs')
        evRec

/-- `KernelCheck::apply_spec_params_lifted` applies each expression in `spec_params` lifted by
`depth` at cutoff `0`. -/
theorem apply_spec_params_lifted_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {sps : List KExpr} {k depth : Nat} {H : KExpr} {ph psps r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      depth < 4611686018427387904 →
      Decl.TmExact κ 0 Γ h (k + depth) H ph →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' k E p) h sps psps →
      ObsFn Obs.W "KernelCheck::apply_spec_params_lifted" [ph, psps, .field (depth : F)] h r h' cs →
      Decl.TmExact κ 0 Γ h' (k + depth)
        (Expr.mkAppN H (sps.map fun sp => sp.liftLooseBVars depth 0)) r
  | [], k, depth, H, ph, psps, r, h, h', cs, _, _, hH, hsps, ev => by
    match Obs.«KernelCheck::apply_spec_params_lifted».obs ev with
    | .Nil (he21 := hr) (he22 := hh) .. => subst hr hh; exact hH
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hsps ld; cases hnil
  | sp :: sps, k, depth, H, ph, psps, r, h, h', cs, bd, hdep, hH, hsps, ev => by
    match Obs.«KernelCheck::apply_spec_params_lifted».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hsps ld
    | .Cons (v41 := v41) (m42 := m42) (cs52 := csL) (cs81 := csR) (ld12 := ld)
        (ev54 := evLift) (hm96 := hsnocEq) (ev83 := evRec) (hc130 := hcalls) .. =>
      subst hsnocEq
      obtain ⟨psp, psps', hcons, hsp, hsps'⟩ := Lib.rep_cons_of_load hsps ld
      injection hcons with h1 h2; subst h1 h2
      have bdL : Bounded csL := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      have bdR : Bounded csR := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      have hlift := expr_lift_tmExact (cut := 0) bdL hdep (by decide) hsp evLift
      have hsnoc : Heap.Extends m42 (m42 ++ [.construct kexprEnum "App" [ph, v41]]) :=
        Heap.Extends.snoc _ _
      exact apply_spec_params_lifted_tmExact (sps := sps) (H := .app H (sp.liftLooseBVars depth 0))
        bdR hdep
        (tmExact_app_snoc (hH.mono evLift.heap_extends) hlift)
        (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext)
          (evLift.heap_extends.trans hsnoc) hsps')
        evRec

private theorem binop_sub_zero_of_eq {n : Nat} :
    evalBinOp .sub (.field (n : F) : SV) (.field (n : F)) = .ok (.field 0) := by
  simp [evalBinOp]

/-- `KernelCheck::build_apply_bvars_decreasing` applies `BVar (start - j), ..., BVar (start - (n - 1))`. -/
theorem build_apply_bvars_decreasing_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {n start k : Nat} (hn : n < 72057594037927936) (hstart : start < k)
    (hk : k < 9223372036854775808) :
    ∀ (rem j : Nat), j + rem = n → n ≤ start + 1 →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_apply_bvars_decreasing"
          [ph, .field (n : F), .field (start : F), .field (j : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (start - (j + t)))) r
  | 0, j, hsum, _, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_apply_bvars_decreasing».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. =>
      subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : j = n := by omega
      subst this
      exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, j, hsum, hle, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_apply_bvars_decreasing».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op61 := opSub) (hm83 := hm2) (op130 := opInc) (ev69 := evRec) .. =>
      subst hm1 hm2
      have hjLe : j ≤ start := by omega
      have hsub := Decl.evalBinOp_sub_nat hjLe opSub
      subst hsub
      rw [Decl.evalBinOp_add_one j opInc] at evRec
      have hbvar : Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "BVar" [.field ((start - j : Nat) : F)]]) k
          (.bvar (start - j)) (.ptr (.enum kexprEnum) h.length) :=
        tmExact_bvar_snoc (by omega) (by omega)
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (start - j))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) hbvar
      have hrec := build_apply_bvars_decreasing_tmExact hn hstart hk rem (j + 1) (by omega) (by omega)
        happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (start - (j + t)) : KExpr)) =
          .bvar (start - j) :: ((List.range rem).map fun t => .bvar (start - (j + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_motive_apps` applies `BVar (start - i), ..., BVar (start - (n - 1))`. -/
theorem build_motive_apps_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {n start k : Nat} (hn : n < 72057594037927936) (hstart : start < k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = n → n ≤ start + 1 →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_motive_apps"
          [ph, .field (n : F), .field (start : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (start - (i + t)))) r
  | 0, i, hsum, _, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_motive_apps».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = n := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, hle, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_motive_apps».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op61 := opSub) (hm83 := hm2) (op130 := opInc) (ev69 := evRec) .. =>
      subst hm1 hm2
      have hsub := Decl.evalBinOp_sub_nat (by omega : i ≤ start) opSub
      subst hsub
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (start - i))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := build_motive_apps_tmExact hn hstart hk rem (i + 1) (by omega) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (start - (i + t)) : KExpr)) =
          .bvar (start - i) :: ((List.range rem).map fun t => .bvar (start - (i + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_minor_apps` applies `BVar (start - i), ..., BVar (start - (n - 1))`. -/
theorem build_minor_apps_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {n start k : Nat} (hn : n < 72057594037927936) (hstart : start < k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = n → n ≤ start + 1 →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_minor_apps"
          [ph, .field (n : F), .field (start : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (start - (i + t)))) r
  | 0, i, hsum, _, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_minor_apps».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = n := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, hle, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_minor_apps».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op61 := opSub) (hm83 := hm2) (op130 := opInc) (ev69 := evRec) .. =>
      subst hm1 hm2
      have hsub := Decl.evalBinOp_sub_nat (by omega : i ≤ start) opSub
      subst hsub
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (start - i))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := build_minor_apps_tmExact hn hstart hk rem (i + 1) (by omega) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (start - (i + t)) : KExpr)) =
          .bvar (start - i) :: ((List.range rem).map fun t => .bvar (start - (i + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_major_indices` applies `BVar (n - 1 - i), ..., BVar 0`. -/
theorem build_major_indices_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {n k : Nat} (hn : n < 72057594037927936) (hnk : n ≤ k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = n →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_major_indices"
          [ph, .field (n : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (n - 1 - (i + t)))) r
  | 0, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_major_indices».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = n := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_major_indices».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op69 := opSub1) (op61 := opSub2) (hm90 := hm2) (op130 := opInc) (ev77 := evRec) .. =>
      subst hm1 hm2
      have h1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ n) opSub1
      rw [h1] at opSub2
      have h2 := Decl.evalBinOp_sub_nat (by omega : i ≤ n - 1) opSub2
      subst h2
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (n - 1 - i))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := build_major_indices_tmExact hn hnk hk rem (i + 1) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (n - 1 - (i + t)) : KExpr)) =
          .bvar (n - 1 - i) :: ((List.range rem).map fun t => .bvar (n - 1 - (i + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_apply_xs` applies `BVar (n - 1 - i), ..., BVar 0`. -/
theorem build_apply_xs_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {n k : Nat} (hn : n < 72057594037927936) (hnk : n ≤ k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = n →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_apply_xs"
          [ph, .field (n : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (n - 1 - (i + t)))) r
  | 0, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_apply_xs».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = n := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_apply_xs».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op69 := opSub1) (op61 := opSub2) (hm90 := hm2) (op130 := opInc) (ev77 := evRec) .. =>
      subst hm1 hm2
      have h1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ n) opSub1
      rw [h1] at opSub2
      have h2 := Decl.evalBinOp_sub_nat (by omega : i ≤ n - 1) opSub2
      subst h2
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (n - 1 - i))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := build_apply_xs_tmExact hn hnk hk rem (i + 1) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (n - 1 - (i + t)) : KExpr)) =
          .bvar (n - 1 - i) :: ((List.range rem).map fun t => .bvar (n - 1 - (i + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::apply_indices_in_conclusion` applies `BVar (n - i), ..., BVar 1`. -/
theorem apply_indices_in_conclusion_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {n k : Nat} (hn : n < 72057594037927936) (hnk : n + 1 ≤ k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = n →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::apply_indices_in_conclusion"
          [ph, .field (n : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (n - (i + t)))) r
  | 0, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::apply_indices_in_conclusion».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = n := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::apply_indices_in_conclusion».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op61 := opSub) (hm82 := hm2) (op122 := opInc) (ev69 := evRec) .. =>
      subst hm1 hm2
      have hsub := Decl.evalBinOp_sub_nat (by omega : i ≤ n) opSub
      subst hsub
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (n - i))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := apply_indices_in_conclusion_tmExact hn hnk hk rem (i + 1) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (n - (i + t)) : KExpr)) =
          .bvar (n - i) :: ((List.range rem).map fun t => .bvar (n - (i + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_apply_field_bvars` applies `BVar (n_binders - 1 - i), ..., BVar (n_binders - n_fields)`. -/
theorem build_apply_field_bvars_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {nf nb k : Nat} (hnf : nf < 72057594037927936) (hnfLe : nf ≤ nb) (hnbk : nb ≤ k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = nf →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_apply_field_bvars"
          [ph, .field (nf : F), .field (nb : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (nb - 1 - (i + t)))) r
  | 0, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_apply_field_bvars».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = nf := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_apply_field_bvars».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op69 := opSub1) (op61 := opSub2) (hm91 := hm2) (op138 := opInc) (ev77 := evRec) .. =>
      subst hm1 hm2
      have h1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ nb) opSub1
      rw [h1] at opSub2
      have h2 := Decl.evalBinOp_sub_nat (by omega : i ≤ nb - 1) opSub2
      subst h2
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (nb - 1 - i))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := build_apply_field_bvars_tmExact hnf hnfLe hnbk hk rem (i + 1) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (nb - 1 - (i + t)) : KExpr)) =
          .bvar (nb - 1 - i) :: ((List.range rem).map fun t => .bvar (nb - 1 - (i + 1 + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_major_params` applies `BVar ((n_rec_params - 1 - i) + depth)`. -/
theorem build_major_params_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {np depth k : Nat} (hnp : np < 72057594037927936) (hnpk : np + depth ≤ k)
    (hk : k < 9223372036854775808) :
    ∀ (rem i : Nat), i + rem = np →
      ∀ {H : KExpr} {ph r : SV} {h h' : Heap F} {cs : List (Call F)},
        Decl.TmExact κ 0 Γ h k H ph →
        ObsFn Obs.W "KernelCheck::build_major_params"
          [ph, .field (np : F), .field (depth : F), .field (i : F)] h r h' cs →
        Decl.TmExact κ 0 Γ h' k
          (Expr.mkAppN H ((List.range rem).map fun t => .bvar (np - 1 - (i + t) + depth))) r
  | 0, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_major_params».obs ev with
    | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
    | .other (op17 := op) (hne28 := hne) .. =>
      have : i = np := by omega
      subst this; exact absurd (Except.ok.inj (op.symm.trans binop_sub_zero_of_eq)) hne
  | rem + 1, i, hsum, H, ph, r, h, h', cs, hH, ev => by
    match Obs.«KernelCheck::build_major_params».obs ev with
    | .n0 (op17 := op) .. => have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (hm43 := hm1) (op77 := opSub1) (op69 := opSub2) (op61 := opAdd) (hm100 := hm2) (op147 := opInc) (ev86 := evRec) .. =>
      subst hm1 hm2
      have h1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ np) opSub1
      rw [h1] at opSub2
      have h2 := Decl.evalBinOp_sub_nat (by omega : i ≤ np - 1) opSub2
      rw [h2] at opAdd
      have h3 := Decl.evalBinOp_add_nat (np - 1 - i) depth opAdd
      subst h3
      rw [Decl.evalBinOp_add_one i opInc] at evRec
      have happ : Decl.TmExact κ 0 Γ _ k (.app H (.bvar (np - 1 - i + depth))) _ :=
        tmExact_app_snoc (hH.mono (Heap.Extends.snoc _ _)) (tmExact_bvar_snoc (by omega) (by omega))
      have hrec := build_major_params_tmExact hnp hnpk hk rem (i + 1) (by omega) happ evRec
      have hmap : ((List.range (rem + 1)).map fun t => (Expr.bvar (np - 1 - (i + t) + depth) : KExpr)) =
          .bvar (np - 1 - i + depth) :: ((List.range rem).map fun t => .bvar (np - 1 - (i + 1 + t) + depth)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_def, List.getElem_range]
        congr 1; omega
      rw [hmap]; exact hrec

/-- `KernelCheck::build_ctor_app_params` applies either decreasing parameter `BVar`s (`isAux = 0`)
or lifted `spec_params` (`isAux ≠ 0`). -/
theorem build_ctor_app_params_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {np depthNow : Nat} {H : KExpr} {ph nOwn isAux psps r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hnp : np < 72057594037927936)
    (hnpLe : np ≤ depthNow)
    (hdepBnd : depthNow < 4611686018427387904)
    (hH : Decl.TmExact κ 0 Γ h depthNow H ph)
    (ev : ObsFn Obs.W "KernelCheck::build_ctor_app_params"
      [ph, nOwn, .field (np : F), .field (depthNow : F), isAux, psps] h r h' cs) :
    (isAux = .field 0 →
      Decl.TmExact κ 0 Γ h' depthNow
        (Expr.mkAppN H ((List.range np).map fun j => .bvar (depthNow - 1 - j))) r) ∧
    (∀ (sps : List KExpr), isAux ≠ .field 0 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps psps →
      Decl.TmExact κ 0 Γ h' depthNow
        (Expr.mkAppN H (sps.map fun sp => sp.liftLooseBVars (depthNow - np) 0)) r) := by
  match Obs.«KernelCheck::build_ctor_app_params».obs ev with
  | .n0 _ _ h0 opSub evBvars _ =>
    subst h0
    refine ⟨fun _ => ?_, fun _ hne => absurd rfl hne⟩
    cases np with
    | zero =>
      match Obs.«KernelCheck::build_apply_bvars_decreasing».obs evBvars with
      | .n0 (he25 := hr) (he26 := hh) .. => subst hr hh; simpa [Expr.mkAppN] using hH
      | .other (op17 := op0) (hne28 := hne) .. =>
        exact absurd (Except.ok.inj (op0.symm.trans binop_sub_zero_of_eq)) hne
    | succ np' =>
      have hsub := Decl.evalBinOp_sub_nat (by omega : 1 ≤ depthNow) opSub
      rw [hsub] at evBvars
      simpa only [Nat.zero_add] using
        build_apply_bvars_decreasing_tmExact (n := np' + 1) (start := depthNow - 1) (k := depthNow)
          hnp (by omega) (by omega) (np' + 1) 0 (Nat.zero_add _) (by omega) hH evBvars
  | .other csS _ hne opSub evSps hcalls =>
    refine ⟨fun h0 => absurd h0 hne, fun sps _ hsps => ?_⟩
    have hsub := Decl.evalBinOp_sub_nat hnpLe opSub
    rw [hsub] at evSps
    have bdS : Bounded csS := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hH' : Decl.TmExact κ 0 Γ h (np + (depthNow - np)) H ph := by
      rw [show np + (depthNow - np) = depthNow by omega]; exact hH
    have hres := apply_spec_params_lifted_tmExact bdS (by omega) hH' hsps evSps
    rwa [show np + (depthNow - np) = depthNow by omega] at hres

/-- `ExprInst1TmExact κ Γ`: `KernelSubst::expr_inst1` at index `0` preserves `TmExact` as
`Core.instShift`. (Vacuously satisfied when no `Let` nodes are encountered.) -/
def ExprInst1TmExact (κ : _root_.Address → KKey) (Γ : Nat → KExpr) : Prop :=
  ∀ pb pv r m m' csI k B V,
    Decl.TmExact κ 0 Γ m (k + 1) B pb →
    Decl.TmExact κ 0 Γ m k V pv →
    ObsFn Obs.W "KernelSubst::expr_inst1" [pb, pv, .field 0] m r m' csI →
    Decl.TmExact κ 0 Γ m' k (Core.instShift V 0 B) r

/-- `KernelCheck::collect_spine_zeta_acc` and `collect_spine_zeta` decompose a `TmExact`
expression `E` into a non-application head `H` and argument list `spineArgs` such that
`Expr.mkAppN H spineArgs = E` (hence `spineArgs = E.getAppArgs`). -/
theorem collect_spine_zeta_acc_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ) :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F) (cs : List (Call F)),
      ObsFn Obs.W fname args h r h' cs →
      (fname = "KernelCheck::collect_spine_zeta_acc" →
        ∀ {k : Nat} {E : KExpr} {accEs : List KExpr} {pe pacc : SV},
          args = [pe, pacc] →
          Decl.TmExact κ 0 Γ h k E pe →
          RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h accEs pacc →
          ∃ ph pargs H spineArgs,
            r = .tuple [ph, pargs] ∧
            Decl.TmExact κ 0 Γ h' k H ph ∧
            RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h' (spineArgs ++ accEs) pargs ∧
            Expr.mkAppN H spineArgs = E ∧
            (∀ f a, H ≠ .app f a)) ∧
      (fname = "KernelCheck::collect_spine_zeta" →
        ∀ {k : Nat} {E : KExpr} {pe : SV},
          args = [pe] →
          Decl.TmExact κ 0 Γ h k E pe →
          ∃ ph pargs H spineArgs,
            r = .tuple [ph, pargs] ∧
            Decl.TmExact κ 0 Γ h' k H ph ∧
            RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h' spineArgs pargs ∧
            Expr.mkAppN H spineArgs = E ∧
            (∀ f a, H ≠ .app f a)) :=
  ObsFn.strong_induction (world := Obs.W)
    (fun fname args h r h' cs =>
      (fname = "KernelCheck::collect_spine_zeta_acc" →
        ∀ {k : Nat} {E : KExpr} {accEs : List KExpr} {pe pacc : SV},
          args = [pe, pacc] →
          Decl.TmExact κ 0 Γ h k E pe →
          RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h accEs pacc →
          ∃ ph pargs H spineArgs,
            r = .tuple [ph, pargs] ∧
            Decl.TmExact κ 0 Γ h' k H ph ∧
            RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h' (spineArgs ++ accEs) pargs ∧
            Expr.mkAppN H spineArgs = E ∧
            (∀ f a, H ≠ .app f a)) ∧
      (fname = "KernelCheck::collect_spine_zeta" →
        ∀ {k : Nat} {E : KExpr} {pe : SV},
          args = [pe] →
          Decl.TmExact κ 0 Γ h k E pe →
          ∃ ph pargs H spineArgs,
            r = .tuple [ph, pargs] ∧
            Decl.TmExact κ 0 Γ h' k H ph ∧
            RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h' spineArgs pargs ∧
            Expr.mkAppN H spineArgs = E ∧
            (∀ f a, H ≠ .app f a)))
    (fun fname args h r h' cs ev ih => by
      constructor
      · intro hfn k E accEs pe pacc hargs hE hacc
        subst hfn hargs
        match Obs.«KernelCheck::collect_spine_zeta_acc».obs ev with
        | .App _ xa _ _ ld hsnocEq evRec hcalls =>
          subst hsnocEq hcalls
          obtain ⟨F', A, rfl, hF, hA⟩ := hE.app_of_load ld
          have hsnoc : Heap.Extends h (h ++ [.construct kexprListEnum "Cons" [xa, pacc]]) :=
            Heap.Extends.snoc _ _
          have hacc' : RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p)
              (h ++ [.construct kexprListEnum "Cons" [xa, pacc]]) (A :: accEs)
              (.ptr (.enum kexprListEnum) h.length) :=
            .cons (by simp) (hA.mono hsnoc)
              (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext) hsnoc hacc)
          obtain ⟨ph, pargs, H, spineArgs, hr, hH, hsp, heq, hna⟩ :=
            (ih _ _ _ _ _ _ (by simp) evRec).1 rfl rfl (hF.mono hsnoc) hacc'
          refine ⟨ph, pargs, H, spineArgs ++ [A], hr, hH, ?_, ?_, hna⟩
          · simpa [List.append_assoc] using hsp
          · rw [mkAppN_append, heq]; rfl
        | .Let _ _ _ _ _ _ _ ld evInst evRec hcalls =>
          subst hcalls
          obtain ⟨T, V, B, rfl, _, hV, hB⟩ := hE.letE_of_load ld
          have hinstTm := hinst _ _ _ _ _ _ k B V hB hV evInst
          have hacc' := repList_heapMono₂ kexprListEnum
            (fun {_ _} _ _ ext htm => htm.mono ext) evInst.heap_extends hacc
          exact (ih _ _ _ _ _ _ (by simp; omega) evRec).1 rfl rfl hinstTm hacc'
        | .other _ ld hna hnlet hr hh _ =>
          subst hr hh
          refine ⟨pe, pacc, E, [], rfl, hE, hacc, rfl, fun f a heq => ?_⟩
          cases hE with
          | app cell _ _ =>
            simp [loadValue, cell] at ld
            exact absurd ld.symm (hna [_, _] rfl)
          | letE cell _ _ _ =>
            simp [loadValue, cell] at ld
            exact absurd ld.symm (hnlet [_, _, _] rfl)
          | _ => cases heq
      · intro hfn k E pe hargs hE
        subst hfn hargs
        match Obs.«KernelCheck::collect_spine_zeta».obs ev with
        | .App _ xa _ _ _ ld hsnoc2 hsnoc1 evAcc hcalls =>
          subst hsnoc1 hsnoc2 hcalls
          obtain ⟨F', A, rfl, hF, hA⟩ := hE.app_of_load ld
          have hsnoc1' : Heap.Extends h (h ++ [.construct kexprListEnum "Nil" []]) :=
            Heap.Extends.snoc _ _
          have hsnoc2' : Heap.Extends (h ++ [.construct kexprListEnum "Nil" []])
              ((h ++ [.construct kexprListEnum "Nil" []]) ++
                [.construct kexprListEnum "Cons" [xa, .ptr (.enum kexprListEnum) h.length]]) :=
            Heap.Extends.snoc _ _
          have hnilCell : (h ++ [Value.construct kexprListEnum "Nil" []])[h.length]? =
              some (Value.construct kexprListEnum "Nil" []) := by simp
          have hacc : RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p)
              ((h ++ [Value.construct kexprListEnum "Nil" []]) ++
                [Value.construct kexprListEnum "Cons" [xa, .ptr (.enum kexprListEnum) h.length]])
              [A] (.ptr (.enum kexprListEnum) (h ++ [Value.construct kexprListEnum "Nil" []]).length) :=
            .cons (by simp) (hA.mono (hsnoc1'.trans hsnoc2'))
              (.nil (hsnoc2'.getElem?_eq hnilCell))
          obtain ⟨ph, pargs, H, spineArgs, hr, hH, hsp, heq, hna⟩ :=
            (ih _ _ _ _ _ _ (by simp) evAcc).1 rfl rfl (hF.mono (hsnoc1'.trans hsnoc2')) hacc
          exact ⟨ph, pargs, H, spineArgs ++ [A], hr, hH, by simpa using hsp,
            by rw [mkAppN_append, heq]; rfl, hna⟩
        | .Let _ _ _ _ _ _ _ ld evInst evRec hcalls =>
          subst hcalls
          obtain ⟨T, V, B, rfl, _, hV, hB⟩ := hE.letE_of_load ld
          have hinstTm := hinst _ _ _ _ _ _ k B V hB hV evInst
          exact (ih _ _ _ _ _ _ (by simp; omega) evRec).2 rfl rfl hinstTm
        | .other _ _ ld hna hnlet hr hsnocEq hh _ =>
          subst hr hsnocEq hh
          have hsnoc : Heap.Extends h (h ++ [.construct kexprListEnum "Nil" []]) :=
            Heap.Extends.snoc _ _
          refine ⟨pe, _, E, [], rfl, hE.mono hsnoc, .nil (by simp), rfl, fun f a heq => ?_⟩
          cases hE with
          | app cell _ _ =>
            simp [loadValue, cell] at ld
            exact absurd ld.symm (hna [_, _] rfl)
          | letE cell _ _ _ =>
            simp [loadValue, cell] at ld
            exact absurd ld.symm (hnlet [_, _, _] rfl)
          | _ => cases heq)

private theorem getAppArgs_mkAppN_of_not_app {H : KExpr} (hna : ∀ f a, H ≠ .app f a) :
    ∀ (args : List KExpr), (Expr.mkAppN H args).getAppArgs = args := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    cases H with
    | app f a => exact absurd rfl (hna f a)
    | _ => rfl
  | append_singleton as a ih =>
    rw [mkAppN_append]
    change (Expr.app (Expr.mkAppN H as) a).getAppArgs = as ++ [a]
    simp only [Expr.getAppArgs, ih]

/-- `KernelCheck::collect_spine_zeta` returns `E.getAppArgs` as a `RepList` of `TmExact` terms. -/
theorem collect_spine_zeta_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {k : Nat} {E : KExpr} {pe r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hE : Decl.TmExact κ 0 Γ h k E pe)
    (ev : ObsFn Obs.W "KernelCheck::collect_spine_zeta" [pe] h r h' cs) :
    ∃ ph pargs H,
      r = .tuple [ph, pargs] ∧
      Decl.TmExact κ 0 Γ h' k H ph ∧
      RepList kexprListEnum (fun h' A p => Decl.TmExact κ 0 Γ h' k A p) h' E.getAppArgs pargs ∧
      Expr.mkAppN H E.getAppArgs = E := by
  obtain ⟨ph, pargs, H, spineArgs, hr, hH, hsp, heq, hna⟩ :=
    (collect_spine_zeta_acc_tmExact hinst _ _ _ _ _ _ ev).2 rfl rfl hE
  have hargs : E.getAppArgs = spineArgs := by
    rw [← heq, getAppArgs_mkAppN_of_not_app hna]
  rw [hargs]
  exact ⟨ph, pargs, H, hr, hH, hsp, heq⟩

/-- `KernelCheck::peel_leading_foralls_acc` peels all leading `Forall` binders (modulo zeta)
into a reversed `RepList` of `(depth, dom)` pairs and the non-`Forall` body. -/
private theorem peel_leading_foralls_acc_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ) :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F) (cs : List (Call F)),
      ObsFn Obs.W fname args h r h' cs →
      fname = "KernelCheck::peel_leading_foralls_acc" →
      ∀ {k : Nat} {E : KExpr} {accDs : List (Nat × KExpr)} {pty pacc : SV},
        args = [pty, pacc] →
        Decl.TmExact κ 0 Γ h k E pty →
        RepList kexprListEnum (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
          h accDs pacc →
        ∃ prev pbody bs body,
          r = .tuple [prev, pbody] ∧
          E.stripPis bs.length = some (bs, body) ∧
          (∀ t b bm, body ≠ .forallE t b bm) ∧
          Decl.TmExact κ 0 Γ h' (k + bs.length) body pbody ∧
          RepList kexprListEnum (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
            h' ((bs.mapIdx fun j b => (k + j, b.1)).reverse ++ accDs) prev :=
  ObsFn.strong_induction (world := Obs.W)
    (fun fname args h r h' cs =>
      fname = "KernelCheck::peel_leading_foralls_acc" →
      ∀ {k : Nat} {E : KExpr} {accDs : List (Nat × KExpr)} {pty pacc : SV},
        args = [pty, pacc] →
        Decl.TmExact κ 0 Γ h k E pty →
        RepList kexprListEnum (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
          h accDs pacc →
        ∃ prev pbody bs body,
          r = .tuple [prev, pbody] ∧
          E.stripPis bs.length = some (bs, body) ∧
          (∀ t b bm, body ≠ .forallE t b bm) ∧
          Decl.TmExact κ 0 Γ h' (k + bs.length) body pbody ∧
          RepList kexprListEnum (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
            h' ((bs.mapIdx fun j b => (k + j, b.1)).reverse ++ accDs) prev)
    (fun fname args h r h' cs ev ih hfn k E accDs pty pacc hargs hE hacc => by
      subst hfn hargs
      match Obs.«KernelCheck::peel_leading_foralls_acc».obs ev with
      | .Forall xdom _ _ _ _ ld hsnocEq evRec hcalls =>
        subst hsnocEq hcalls
        obtain ⟨T, B, ℓ, rfl, hT, hB, _⟩ := hE.forallE_of_load ld
        have hsnoc : Heap.Extends h (h ++ [.construct kexprListEnum "Cons" [xdom, pacc]]) :=
          Heap.Extends.snoc _ _
        have hacc' : RepList kexprListEnum
            (fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
            (h ++ [.construct kexprListEnum "Cons" [xdom, pacc]]) ((k, T) :: accDs)
            (.ptr (.enum kexprListEnum) h.length) :=
          .cons (by simp) (hT.mono hsnoc)
            (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext) hsnoc hacc)
        obtain ⟨prev, pbody, bs, body, hr, hst, hnf, hbody, hrev⟩ :=
          ih _ _ _ _ _ _ (by simp) evRec rfl rfl (hB.mono hsnoc) hacc'
        refine ⟨prev, pbody, (T, Core.bmeta ℓ) :: bs, body, hr,
          by simp [Expr.stripPis, hst], hnf,
          by rwa [show k + ((T, Core.bmeta ℓ) :: bs).length = k + 1 + bs.length by simp; omega], ?_⟩
        simp only [List.mapIdx_cons, Nat.add_zero, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        have heq : (bs.mapIdx fun j b => (k + (j + 1), b.1)) =
            (bs.mapIdx fun j b => (k + 1 + j, b.1)) := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_mapIdx, Prod.mk.injEq, and_true]; omega
        rw [heq]; exact hrev
      | .Let _ _ _ _ _ _ _ ld evInst evRec hcalls =>
        subst hcalls
        obtain ⟨T, V, B, rfl, _, hV, hB⟩ := hE.letE_of_load ld
        have hinstTm := hinst _ _ _ _ _ _ k B V hB hV evInst
        have hacc' := repList_heapMono₂ kexprListEnum
          (fun {_ _} _ _ ext htm => htm.mono ext) evInst.heap_extends hacc
        exact ih _ _ _ _ _ _ (by simp; omega) evRec rfl rfl hinstTm hacc'
      | .other _ ld hnf hnlet hr hh _ =>
        subst hr hh
        refine ⟨pacc, pty, [], E, rfl, rfl, fun t b bm heq => ?_, by simpa using hE, by simpa using hacc⟩
        cases hE with
        | forallE cell _ _ _ =>
          simp [loadValue, cell] at ld
          exact absurd ld.symm (hnf [_, _, _] rfl)
        | letE cell _ _ _ =>
          simp [loadValue, cell] at ld
          exact absurd ld.symm (hnlet [_, _, _] rfl)
        | _ => cases heq)

/-- `KernelCheck::peel_leading_foralls` returns a `RepTele` of all leading Pi domains and a
`TmExact` non-`Forall` body. -/
theorem peel_leading_foralls_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {k : Nat} {E : KExpr} {pty r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hE : Decl.TmExact κ 0 Γ h k E pty)
    (ev : ObsFn Obs.W "KernelCheck::peel_leading_foralls" [pty] h r h' cs) :
    ∃ pdoms pbody bs body,
      r = .tuple [pdoms, pbody] ∧
      E.stripPis bs.length = some (bs, body) ∧
      (∀ t b bm, body ≠ .forallE t b bm) ∧
      RepTele κ Γ h' k (bs.map Prod.fst) pdoms ∧
      Decl.TmExact κ 0 Γ h' (k + bs.length) body pbody := by
  match Obs.«KernelCheck::peel_leading_foralls».obs ev with
  | .run _ _ _ _ _ _ _ _ hsnocEq evAcc hr evRev hh _ =>
    subst hsnocEq hr hh
    have hsnoc : Heap.Extends h (h ++ [.construct kexprListEnum "Nil" []]) :=
      Heap.Extends.snoc _ _
    obtain ⟨prev, pbody, bs, body, htu, hst, hnf, hbody, hrev⟩ :=
      peel_leading_foralls_acc_tmExact hinst _ _ _ _ _ _ evAcc rfl rfl (hE.mono hsnoc)
        (.nil (by simp))
    injection htu with hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl⟩ := hargs
    simp only [List.append_nil] at hrev
    rw [← Obs.Names.«Lists::reverse<&KernelTypes::KExprNode>».symbol] at evRev
    change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hrev
    rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hrev
    have hfwd := Lib.Lists.reverse_spec
      (t := kexprTyG)
      (R := fun h' (x : Nat × KExpr) v => Decl.TmExact κ 0 Γ h' x.1 x.2 v)
      (fun _ _ _ _ ext htm => htm.mono ext) evRev hrev
    rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, List.reverse_reverse] at hfwd
    have hmapEq : (bs.mapIdx fun j b => (k + j, b.1)) =
        ((bs.map Prod.fst).mapIdx fun j d => (k + j, d)) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp
    rw [hmapEq] at hfwd
    exact ⟨_, _, bs, body, rfl, hst, hnf, RepTele.ofRepList hfwd, hbody.mono evRev.heap_extends⟩

/-! ## Section 3: Target 1 — `build_motive_type_flat`, `build_all_motives`, `build_minor_at_depth`,
and `build_all_minors` ↔ `ClassGen.motiveTy` / `ClassGen.minorTy` -/

/-- `KernelCheck::build_major_args_for_member` applies either parameter `BVar`s (`isAux = 0`)
or lifted `spec_params` (`isAux ≠ 0`). -/
theorem build_major_args_for_member_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {np depth : Nat} {H : KExpr} {ph isAux psps r : SV} {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hnp : np < 72057594037927936)
    (hdep : depth < 4611686018427387904)
    (htot : np + depth < 9223372036854775808)
    (hH : Decl.TmExact κ 0 Γ h (np + depth) H ph)
    (ev : ObsFn Obs.W "KernelCheck::build_major_args_for_member"
      [ph, .field (np : F), .field (depth : F), isAux, psps] h r h' cs) :
    (isAux = .field 0 →
      Decl.TmExact κ 0 Γ h' (np + depth)
        (Expr.mkAppN H ((List.range np).map fun j => .bvar (np - 1 - j + depth))) r) ∧
    (∀ (sps : List KExpr), isAux ≠ .field 0 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps psps →
      Decl.TmExact κ 0 Γ h' (np + depth)
        (Expr.mkAppN H (sps.map fun sp => sp.liftLooseBVars depth 0)) r) := by
  match Obs.«KernelCheck::build_major_args_for_member».obs ev with
  | .n0 _ h0 evP _ =>
    subst h0
    refine ⟨fun _ => ?_, fun _ hne => absurd rfl hne⟩
    simpa only [Nat.zero_add] using
      build_major_params_tmExact hnp (Nat.le_refl _) htot np 0 (Nat.zero_add _) hH evP
  | .other csS hne evS hcalls =>
    refine ⟨fun h0 => absurd h0 hne, fun sps _ hsps => ?_⟩
    have bdS : Bounded csS := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    exact apply_spec_params_lifted_tmExact bdS hdep hH hsps evS

/-- `KernelCheck::build_major_args_for_self` applies either lifted `spec_params` (`isAux = 1`)
or decreasing parameter `BVar`s (`isAux ≠ 1`). -/
theorem build_major_args_for_self_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {np topBvar specLift k : Nat} {H : KExpr} {ph isAux psps r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hnp : np < 72057594037927936)
    (hspec : specLift < 4611686018427387904)
    (hk : k < 9223372036854775808)
    (hH : Decl.TmExact κ 0 Γ h k H ph)
    (ev : ObsFn Obs.W "KernelCheck::build_major_args_for_self"
      [ph, .field (np : F), .field (topBvar : F), .field (specLift : F), isAux, psps] h r h' cs) :
    (∀ (sps : List KExpr), isAux = .field 1 → k = np + specLift →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps psps →
      Decl.TmExact κ 0 Γ h' k
        (Expr.mkAppN H (sps.map fun sp => sp.liftLooseBVars specLift 0)) r) ∧
    (isAux ≠ .field 1 → topBvar < k → np ≤ topBvar + 1 →
      Decl.TmExact κ 0 Γ h' k
        (Expr.mkAppN H ((List.range np).map fun j => .bvar (topBvar - j))) r) := by
  match Obs.«KernelCheck::build_major_args_for_self».obs ev with
  | .n1 csS h1 evS hcalls =>
    subst h1
    refine ⟨fun sps _ hkEq hsps => ?_, fun hne => absurd rfl hne⟩
    subst hkEq
    have bdS : Bounded csS := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    exact apply_spec_params_lifted_tmExact bdS hspec hH hsps evS
  | .other _ hne evB _ =>
    refine ⟨fun _ h1 => absurd h1 hne, fun _ htop hnpLe => ?_⟩
    simpa only [Nat.zero_add] using
      build_apply_bvars_decreasing_tmExact hnp htop hk np 0 (Nat.zero_add _) hnpLe hH evB

/-- `KernelCheck::build_motive_type_flat` constructs a `TmExact` representation of the motive type
`∀ (idxDoms), (I ds idxVars) → Sort ℓ_elim` at depth `np`. -/
theorem build_motive_type_flat_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {memAddr : ByteAddr} {lvls : List KLevel} {ℓ_elim : KLevel} {np nIdx : Nat}
    {rc memberAddr indTy nOwn occUs elimLevel isAux specParams ptypes r : SV}
    {h h' : Heap F} {cs : List (Call F)} {P : List KExpr → Prop} {sps : List KExpr}
    [Core.Resolved (κ (ixAddr memAddr))]
    (bd : Bounded cs)
    (hnp : np < 72057594037927936)
    (hnIdx : nIdx < 72057594037927936)
    (hmem : AddressRef h memAddr memberAddr)
    (hlvls : RepKLevelList h lvls occUs)
    (hℓ : RepKLevel h ℓ_elim elimLevel)
    (ev : ObsFn Obs.W "KernelCheck::build_motive_type_flat"
      [rc, memberAddr, indTy, nOwn, .field (nIdx : F), occUs, elimLevel,
        .field (np : F), isAux, specParams, ptypes] h r h' cs)
    (hdoms : ∀ v1 m2 cs12 v31 m32 cs42 v92 m93 cs103,
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [indTy, occUs] h v1 m2 cs12 →
      ObsFn Obs.W "KernelCheck::peel_motive_params_subst"
        [v1, nOwn, .field (np : F), isAux, specParams, .field 0] m2 v31 m32 cs42 →
      ObsFn Obs.W "KernelCheck::collect_index_doms" [rc, v31, .field (nIdx : F), ptypes] m32 v92 m93 cs103 →
      ∃ idxDoms, idxDoms.length = nIdx ∧ RepTele κ Γ m93 np idxDoms v92 ∧ P idxDoms)
    (hsps : isAux ≠ .field 0 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps specParams) :
    ∃ (idxDoms ds : List KExpr),
      idxDoms.length = nIdx ∧
      P idxDoms ∧
      (isAux = .field 0 → ds = (List.range np).map fun j => .bvar (np - 1 - j + nIdx)) ∧
      (isAux ≠ .field 0 → ds = sps.map fun sp => sp.liftLooseBVars nIdx 0) ∧
      Decl.TmExact κ 0 Γ h' np
        (wrapForalls
          (.forallE
            (Expr.mkAppN (.const (κ (ixAddr memAddr)) lvls)
              (ds ++ (List.range nIdx).map fun j => .bvar (nIdx - 1 - j)))
            (.sort ℓ_elim) (Core.bmeta (.succ .zero)))
          idxDoms (Core.bmeta (.succ .zero))) r := by
  match Obs.«KernelCheck::build_motive_type_flat».obs ev with
  | .run v1 m2 cs12 v31 m32 cs42 v92 m93 cs103 m139 v169 m170 cs180 v223 m224 cs234
      m261 m284 m300 m313 cs354
      evInst evPeel evIdx hm139 evArgs evMajIdx hm261 hm284 hm300 hm313 evWrap hcalls =>
    subst hm139 hm261 hm300 hm284 hm313
    obtain ⟨idxDoms, hidxLen, hidxTele, hP⟩ := hdoms v1 m2 cs12 v31 m32 cs42 v92 m93 cs103 evInst evPeel evIdx
    have ext93 : Heap.Extends h m93 :=
      evInst.heap_extends.trans (evPeel.heap_extends.trans evIdx.heap_extends)
    have hsnocConst : Heap.Extends m93 (m93 ++ [.construct kexprEnum "Const" [memberAddr, occUs]]) :=
      Heap.Extends.snoc _ _
    have hconst : Decl.TmExact κ 0 Γ (m93 ++ [.construct kexprEnum "Const" [memberAddr, occUs]])
        (np + nIdx) (.const (κ (ixAddr memAddr)) lvls) (.ptr (.enum kexprEnum) m93.length) :=
      .const (by simp)
        (Bytes.repAddressRef_heapMono₂ addrTy (ext93.trans hsnocConst) hmem)
        (hlvls.mono (ext93.trans hsnocConst))
    have bdArgs : Bounded cs180 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hmajArgs := build_major_args_for_member_tmExact bdArgs hnp (by omega) (by omega) hconst evArgs
    by_cases haux : isAux = .field 0
    · have hwithArgs := hmajArgs.1 haux
      have hmajTy := build_major_indices_tmExact (k := np + nIdx) hnIdx (by omega) (by omega)
        nIdx 0 (Nat.zero_add _) hwithArgs evMajIdx
      simp only [Nat.zero_add, ← mkAppN_append] at hmajTy
      have ext224 : Heap.Extends h m224 :=
        ext93.trans (hsnocConst.trans (evArgs.heap_extends.trans evMajIdx.heap_extends))
      let mSrt := m224 ++ [Value.construct kexprEnum "Srt" [elimLevel]]
      let mZero := mSrt ++ [Value.construct "KernelTypes::KLevelNode" "Zero" []]
      let mSucc := mZero ++ [Value.construct "KernelTypes::KLevelNode" "Succ"
        [.ptr (.enum "KernelTypes::KLevelNode") mSrt.length]]
      have hsnocSrt : Heap.Extends m224 mSrt := Heap.Extends.snoc _ _
      have hsnocZero : Heap.Extends mSrt mZero := Heap.Extends.snoc _ _
      have hsnocSucc : Heap.Extends mZero mSucc := Heap.Extends.snoc _ _
      let mForall := mSucc ++ [Value.construct kexprEnum "Forall"
        [v223, .ptr (.enum kexprEnum) m224.length, .ptr (.enum "KernelTypes::KLevelNode") mZero.length]]
      have hsnocForall : Heap.Extends mSucc mForall := Heap.Extends.snoc _ _
      have hzeroCell : mZero[mSrt.length]? = some (Value.construct "KernelTypes::KLevelNode" "Zero" []) := by
        simp [mZero]
      have hnever : RepKLevel mSucc (.succ .zero) (.ptr (.enum "KernelTypes::KLevelNode") mZero.length) :=
        .succ (by simp [mSucc]) (.zero (hsnocSucc.getElem?_eq hzeroCell))
      have hsrtCell : mSrt[m224.length]? = some (Value.construct kexprEnum "Srt" [elimLevel]) := by
        simp [mSrt]
      have hsrt : Decl.TmExact κ 0 Γ mSucc (np + nIdx + 1) (.sort ℓ_elim)
          (.ptr (.enum kexprEnum) m224.length) :=
        .sort ((hsnocZero.trans hsnocSucc).getElem?_eq hsrtCell)
          (hℓ.mono (ext224.trans (hsnocSrt.trans (hsnocZero.trans hsnocSucc))))
      have hwithMaj : Decl.TmExact κ 0 Γ mForall (np + idxDoms.length)
          (.forallE (Expr.mkAppN (.const (κ (ixAddr memAddr)) lvls)
            (((List.range np).map fun j => .bvar (np - 1 - j + nIdx)) ++
              (List.range nIdx).map fun j => .bvar (nIdx - 1 - j)))
            (.sort ℓ_elim) (Core.bmeta (.succ .zero))) (.ptr (.enum kexprEnum) mSucc.length) := by
        rw [hidxLen]
        exact tmExact_forall_snoc
          (hmajTy.mono (hsnocSrt.trans (hsnocZero.trans hsnocSucc))) hsrt hnever
      have ext313 : Heap.Extends m93 mForall :=
        hsnocConst.trans (evArgs.heap_extends.trans (evMajIdx.heap_extends.trans
          (hsnocSrt.trans (hsnocZero.trans (hsnocSucc.trans hsnocForall)))))
      have hwrap := wrap_foralls_tmExact (hidxTele.mono ext313) hwithMaj
        (hnever.mono hsnocForall) evWrap
      exact ⟨idxDoms, _, hidxLen, hP, fun _ => rfl, fun hne => absurd haux hne, hwrap⟩
    · have hwithArgs := hmajArgs.2 sps haux
        (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext)
          (ext93.trans hsnocConst) (hsps haux))
      have hmajTy := build_major_indices_tmExact (k := np + nIdx) hnIdx (by omega) (by omega)
        nIdx 0 (Nat.zero_add _) hwithArgs evMajIdx
      simp only [Nat.zero_add, ← mkAppN_append] at hmajTy
      have ext224 : Heap.Extends h m224 :=
        ext93.trans (hsnocConst.trans (evArgs.heap_extends.trans evMajIdx.heap_extends))
      let mSrt := m224 ++ [Value.construct kexprEnum "Srt" [elimLevel]]
      let mZero := mSrt ++ [Value.construct "KernelTypes::KLevelNode" "Zero" []]
      let mSucc := mZero ++ [Value.construct "KernelTypes::KLevelNode" "Succ"
        [.ptr (.enum "KernelTypes::KLevelNode") mSrt.length]]
      let mForall := mSucc ++ [Value.construct kexprEnum "Forall"
        [v223, .ptr (.enum kexprEnum) m224.length, .ptr (.enum "KernelTypes::KLevelNode") mZero.length]]
      have hsnocSrt : Heap.Extends m224 mSrt := Heap.Extends.snoc _ _
      have hsnocZero : Heap.Extends mSrt mZero := Heap.Extends.snoc _ _
      have hsnocSucc : Heap.Extends mZero mSucc := Heap.Extends.snoc _ _
      have hsnocForall : Heap.Extends mSucc mForall := Heap.Extends.snoc _ _
      have hzeroCell : mZero[mSrt.length]? = some (Value.construct "KernelTypes::KLevelNode" "Zero" []) := by
        simp [mZero]
      have hnever : RepKLevel mSucc (.succ .zero) (.ptr (.enum "KernelTypes::KLevelNode") mZero.length) :=
        .succ (by simp [mSucc]) (.zero (hsnocSucc.getElem?_eq hzeroCell))
      have hsrtCell : mSrt[m224.length]? = some (Value.construct kexprEnum "Srt" [elimLevel]) := by
        simp [mSrt]
      have hsrt : Decl.TmExact κ 0 Γ mSucc (np + nIdx + 1) (.sort ℓ_elim)
          (.ptr (.enum kexprEnum) m224.length) :=
        .sort ((hsnocZero.trans hsnocSucc).getElem?_eq hsrtCell)
          (hℓ.mono (ext224.trans (hsnocSrt.trans (hsnocZero.trans hsnocSucc))))
      have hwithMaj : Decl.TmExact κ 0 Γ mForall (np + idxDoms.length)
          (.forallE (Expr.mkAppN (.const (κ (ixAddr memAddr)) lvls)
            ((sps.map fun sp => sp.liftLooseBVars nIdx 0) ++
              (List.range nIdx).map fun j => .bvar (nIdx - 1 - j)))
            (.sort ℓ_elim) (Core.bmeta (.succ .zero))) (.ptr (.enum kexprEnum) mSucc.length) := by
        rw [hidxLen]
        exact tmExact_forall_snoc
          (hmajTy.mono (hsnocSrt.trans (hsnocZero.trans hsnocSucc))) hsrt hnever
      have ext313 : Heap.Extends m93 mForall :=
        hsnocConst.trans (evArgs.heap_extends.trans (evMajIdx.heap_extends.trans
          (hsnocSrt.trans (hsnocZero.trans (hsnocSucc.trans hsnocForall)))))
      have hwrap := wrap_foralls_tmExact (hidxTele.mono ext313) hwithMaj
        (hnever.mono hsnocForall) evWrap
      exact ⟨idxDoms, sps.map fun sp => sp.liftLooseBVars nIdx 0, hidxLen, hP,
        fun h0 => absurd h0 haux, fun _ => rfl, hwrap⟩

/-- **Target 1a (`build_motive_type_flat` ↔ `ClassGen.motiveTy`)**:
The heap term built by `KernelCheck::build_motive_type_flat` is a `TmExact` representation of a
term `Expr.resetMeta`-equal to `abstractPrefix np 0 mty` where `g.motiveTy c np = some mty`. -/
theorem build_motive_type_flat_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {g : ClassGen .anon} {c : Nat} {mty : Expr .anon}
    {memAddr : ByteAddr} {lvls : List KLevel} {ℓ_elim : KLevel} {np nIdx : Nat}
    {rc memberAddr indTy nOwn occUs elimLevel isAux specParams ptypes r : SV}
    {h h' : Heap F} {cs : List (Call F)} {sps : List KExpr}
    [Core.Resolved (κ (ixAddr memAddr))]
    (bd : Bounded cs)
    (hnp : np < 72057594037927936)
    (hnIdx : nIdx < 72057594037927936)
    (hmem : AddressRef h memAddr memberAddr)
    (hlvls : RepKLevelList h lvls occUs)
    (hℓ : RepKLevel h ℓ_elim elimLevel)
    (hmty : g.motiveTy c np = some mty)
    (hInd : κ (ixAddr memAddr) = (g.cls.getD c default).ind)
    (hLvlsEq : lvls = (g.cls.getD c default).lvls)
    (hElimEq : ℓ_elim = g.elim)
    (hIdxEq : nIdx = (g.cls.getD c default).nIdx)
    (ev : ObsFn Obs.W "KernelCheck::build_motive_type_flat"
      [rc, memberAddr, indTy, nOwn, .field (nIdx : F), occUs, elimLevel,
        .field (np : F), isAux, specParams, ptypes] h r h' cs)
    (hdoms : ∀ v1 m2 cs12 v31 m32 cs42 v92 m93 cs103,
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [indTy, occUs] h v1 m2 cs12 →
      ObsFn Obs.W "KernelCheck::peel_motive_params_subst"
        [v1, nOwn, .field (np : F), isAux, specParams, .field 0] m2 v31 m32 cs42 →
      ObsFn Obs.W "KernelCheck::collect_index_doms" [rc, v31, .field (nIdx : F), ptypes] m32 v92 m93 cs103 →
      ∃ idxDoms, idxDoms.length = nIdx ∧ RepTele κ Γ m93 np idxDoms v92 ∧
        ∀ ifs maj, g.major c np = some (ifs, maj) →
          idxDoms.map Expr.resetMeta =
            (ifs.mapIdx fun j fv => abstractPrefix (np + j) 0 fv.fvarTypeD).map Expr.resetMeta)
    (hsps : isAux ≠ .field 0 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps specParams)
    (hdsMatch :
      (isAux = .field 0 →
        ((List.range np).map fun j => (Expr.bvar (np - 1 - j + nIdx) : Expr .anon)).map Expr.resetMeta =
          ((g.cls.getD c default).ds.map (abstractPrefix (np + nIdx) 0)).map Expr.resetMeta) ∧
      (isAux ≠ .field 0 →
        (sps.map fun sp => sp.liftLooseBVars nIdx 0).map Expr.resetMeta =
          ((g.cls.getD c default).ds.map (abstractPrefix (np + nIdx) 0)).map Expr.resetMeta)) :
    ∃ motTerm,
      Decl.TmExact κ 0 Γ h' np motTerm r ∧
      (abstractPrefix np 0 mty).resetMeta = motTerm.resetMeta := by
  obtain ⟨ifs, maj, hmaj, _, hmtyEq⟩ :=
    abstractPrefix_motiveTy_resetMeta (bm := Core.bmeta (.succ .zero)) rfl hmty
  obtain ⟨idxDoms, ds, _, hP, hds0, hdsAux, htm⟩ :=
    build_motive_type_flat_tmExact (sps := sps)
      (P := fun ds => ∀ ifs maj, g.major c np = some (ifs, maj) →
        ds.map Expr.resetMeta =
          (ifs.mapIdx fun j fv => abstractPrefix (np + j) 0 fv.fvarTypeD).map Expr.resetMeta)
      bd hnp hnIdx hmem hlvls hℓ ev hdoms hsps
  have hidxRm := hP ifs maj hmaj
  refine ⟨_, htm, ?_⟩
  rw [hmtyEq]
  apply wrapForalls_resetMeta_congr rfl hidxRm.symm
  rw [hInd, hLvlsEq, hElimEq, hIdxEq]
  simp only [Expr.resetMeta, Expr.forallE.injEq, and_true]
  apply mkAppN_resetMeta_congr rfl
  rw [List.map_append, List.map_append]
  congr 1
  by_cases haux : isAux = .field 0
  · rw [hds0 haux, ← hIdxEq]; exact (hdsMatch.1 haux).symm
  · rw [hdsAux haux, ← hIdxEq]; exact (hdsMatch.2 haux).symm

/-- **Target 1b (`build_all_motives_walk` ↔ `ClassGen.motiveTy` across all classes)**:
When each `Induct` entry of `flat` builds a `TmExact` motive term `m_j` at depth `np`,
`KernelCheck::build_all_motives_walk` lifts each `m_j` by `j` at cutoff `0` and returns a
`RepTele` at depth `np` of all lifted motive terms. -/
theorem build_all_motives_walk_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc elimLevel ptypes : SV} {np : Nat} :
    ∀ (entries : List (SV × SV × SV × SV)) (j : Nat) {flat r : SV} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      j + entries.length < 4611686018427387904 →
      RepList Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
        h entries flat →
      (∀ (idx : Nat) (e : SV × SV × SV × SV) (m0 m1 m2 : Heap F) (pCi v168 : SV)
          (csCi csM : List (Call F)) (w123 indTy ownP nIdx w124 w125 w126 w127 : SV),
        entries[idx]? = some e →
        Heap.Extends h m0 →
        ObsFn Obs.W "Ingress::get_ci" [e.1] m0 pCi m1 csCi →
        loadValue m1 pCi = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
          [w123, indTy, ownP, nIdx, w124, w125, w126, w127]) →
        ObsFn Obs.W "KernelCheck::build_motive_type_flat"
          [rc, e.1, indTy, ownP, nIdx, e.2.2.2, elimLevel, .field (np : F), e.2.1, e.2.2.1, ptypes]
          m1 v168 m2 csM →
        ∃ motTerm, Decl.TmExact κ 0 Γ m2 np motTerm v168) →
      (∀ (idx : Nat) (e : SV × SV × SV × SV) (m0 m1 : Heap F) (pCi v : SV) (csCi : List (Call F)),
        entries[idx]? = some e →
        Heap.Extends h m0 →
        ObsFn Obs.W "Ingress::get_ci" [e.1] m0 pCi m1 csCi →
        loadValue m1 pCi = .ok v →
        ∃ vs, vs.length = 8 ∧ v = .construct "KernelTypes::KConstantInfo" "Induct" vs) →
      ObsFn Obs.W "KernelCheck::build_all_motives_walk"
        [rc, flat, elimLevel, .field (np : F), .field (j : F), ptypes] h r h' cs →
      ∃ motTerms : List KExpr,
        motTerms.length = entries.length ∧
        RepTele κ Γ h' (np + j) (motTerms.mapIdx fun idx m => m.liftLooseBVars (j + idx) 0) r
  | [], j, flat, r, h, h', cs, _, _, hrep, _, _, ev => by
    match Obs.«KernelCheck::build_all_motives_walk».obs ev with
    | .Nil _ hr hh _ =>
      subst hr hh
      exact ⟨[], rfl, .nil (by simp [loadValue])⟩
    | .Cons_Induct (ld12 := ld) .. | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrep ld; cases hnil
  | e :: rest, j, flat, r, h, h', cs, bd, hjbnd, hrep, hbuild, hind, ev => by
    match Obs.«KernelCheck::build_all_motives_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hrep ld
    | .Cons_other _ _ _ _ _ _ _ _ _ _ ld evCi ldCi hnotInd _ _ =>
      obtain ⟨_, _, hcons, heEq, _⟩ := Lib.rep_cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      injection heEq with htuple
      simp only [List.cons.injEq, and_true] at htuple
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htuple
      obtain ⟨vs, hlen, hv⟩ := hind 0 e h _ _ _ _ rfl (Heap.Extends.refl _) evCi ldCi
      exact absurd hv (hnotInd vs hlen)
    | .Cons_Induct x_rest x_ma x_aux x_sp x_us m83 p90 cs96 w123 x_ity x_own x_ni
        w124 w125 w126 w127 v168 m169 cs179 v270 m271 cs281 v316 m325 cs333 v340
        ld evCi ldCi evMot evLift hr hh opInc evRec hcalls =>
      subst hr hh
      obtain ⟨_, _, hcons, heEq, hrestRep⟩ := Lib.rep_cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      injection heEq with htuple
      simp only [List.cons.injEq, and_true] at htuple
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htuple
      obtain ⟨m0, hm0⟩ := hbuild 0 e h m83 m169 p90 v168 cs96 cs179
        w123 x_ity x_own x_ni w124 w125 w126 w127 rfl (Heap.Extends.refl _) evCi ldCi evMot
      have bdLift : Bounded cs281 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      have bdRec : Bounded cs333 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      have hlift := expr_lift_tmExact (cut := 0) bdLift (by simp at hjbnd; omega) (by decide) hm0 evLift
      rw [Decl.evalBinOp_add_one j opInc] at evRec
      have ext271 : Heap.Extends h m271 :=
        evCi.heap_extends.trans (evMot.heap_extends.trans evLift.heap_extends)
      have hrestRep' := repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext271 hrestRep
      obtain ⟨restMs, hrestLen, hrestTele⟩ :=
        build_all_motives_walk_tmExact rest (j + 1) bdRec (by simp at hjbnd; omega) hrestRep'
          (fun idx e' m0' m1' m2' pCi' v168' csCi' csM' w1 it ow ni w2 w3 w4 w5 he' ext' eCi' lCi' eM' =>
            hbuild (idx + 1) e' m0' m1' m2' pCi' v168' csCi' csM' w1 it ow ni w2 w3 w4 w5
              (by simpa using he') (ext271.trans ext') eCi' lCi' eM')
          (fun idx e' m0' m1' pCi' v' csCi' he' ext' eCi' lCi' =>
            hind (idx + 1) e' m0' m1' pCi' v' csCi' (by simpa using he') (ext271.trans ext') eCi' lCi')
          evRec
      have hsnoc : Heap.Extends m325 (m325 ++ [.construct kexprListEnum "Cons" [v270, v316]]) :=
        Heap.Extends.snoc _ _
      refine ⟨m0 :: restMs, by simp [hrestLen], ?_⟩
      simp only [List.mapIdx_cons, Nat.add_zero]
      have hmapEq : (restMs.mapIdx fun idx m => m.liftLooseBVars (j + 1 + idx) 0) =
          (restMs.mapIdx fun idx m => m.liftLooseBVars (j + (idx + 1)) 0) := by
        apply List.ext_getElem (by simp)
        intro idx h1 h2
        simp only [List.getElem_mapIdx]
        rw [show j + 1 + idx = j + (idx + 1) by omega]
      rw [hmapEq] at hrestTele
      rw [show np + (j + 1) = np + j + 1 by omega] at hrestTele
      exact .cons (by simp [loadValue])
        (hlift.mono (evRec.heap_extends.trans hsnoc)) (hrestTele.mono hsnoc)

/-- `KernelCheck::build_ih_doms` builds a `RepTele` of inductive-hypothesis Pi domains for the
recursive fields listed in `rec_indices`. -/
theorem build_ih_doms_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {recMemIdxs flatOwnParams : List Nat} {normDoms : List KExpr}
    {motiveBase nf minorSaved : Nat} {ℓ_elim : KLevel}
    {pRecMem pNormDoms pFlatOwn pelim : SV}
    (hmb : motiveBase + flatOwnParams.length ≤ minorSaved)
    (hflatBnd : ∀ p ∈ flatOwnParams, p < 18446744069414584321)
    (hteleBnd : ∀ d ∈ normDoms, ∀ s bs l,
      (d.liftLooseBVars s 0).stripPis bs.length = some (bs, l) → bs.length < 72057594037927936) :
    ∀ (recIdxs : List Nat) (k : Nat) {pRecIdxs r : SV} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      k + recIdxs.length = recMemIdxs.length →
      minorSaved + nf + k + recIdxs.length < 72057594037927936 →
      (∀ fidx ∈ recIdxs, fidx < nf) →
      (∀ m ∈ recMemIdxs, m < flatOwnParams.length) →
      RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
        h recIdxs pRecIdxs →
      RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
        h recMemIdxs pRecMem →
      RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
        h flatOwnParams pFlatOwn →
      RepTele κ Γ h minorSaved normDoms pNormDoms →
      RepKLevel h ℓ_elim pelim →
      ObsFn Obs.W "KernelCheck::build_ih_doms"
        [pRecIdxs, pRecMem, pNormDoms, pFlatOwn, .field (motiveBase : F),
          .field (nf : F), .field (minorSaved : F), .field (k : F), pelim] h r h' cs →
      ∃ ihDoms : List KExpr,
        ihDoms.length = recIdxs.length ∧
        RepTele κ Γ h' (minorSaved + nf + k) ihDoms r ∧
        ∀ (l : Nat) (ih : KExpr), ihDoms[l]? = some ih →
          ∃ fidx memIdx nOwn dom bs leaf,
            recIdxs[l]? = some fidx ∧
            recMemIdxs[k + l]? = some memIdx ∧
            flatOwnParams[memIdx]? = some nOwn ∧
            normDoms[fidx]? = some dom ∧
            (dom.liftLooseBVars (nf - fidx + (k + l)) 0).stripPis bs.length = some (bs, leaf) ∧
            (∀ t b bm, leaf ≠ .forallE t b bm) ∧
            let innerDepth := minorSaved + nf + (k + l) + bs.length
            ih = wrapForalls
              (.app
                (Expr.mkAppN (.bvar (innerDepth - 1 - (motiveBase + memIdx)))
                  (leaf.getAppArgs.drop nOwn))
                (Expr.mkAppN (.bvar (innerDepth - 1 - (minorSaved + fidx)))
                  ((List.range bs.length).map fun j => .bvar (bs.length - 1 - j))))
              (bs.map Prod.fst) (Core.bmeta ℓ_elim)
  | [], k, pRecIdxs, r, h, h', cs, _, _, _, _, _, hrepR, _, _, _, _, ev => by
    match Obs.«KernelCheck::build_ih_doms».obs ev with
    | .Nil _ hr hh _ =>
      subst hr hh
      exact ⟨[], rfl, .nil (by simp [loadValue]), fun _ _ hget => by simp at hget⟩
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrepR ld; cases hnil
  | fidx :: rest, k, pRecIdxs, r, h, h', cs, bd, hkLen, hdepthBnd, hfidxLt, hmemLt,
      hrepR, hrepM, hrepOwn, hnormTele, hℓ, ev => by
    cases Obs.«KernelCheck::build_ih_doms».obs ev with
    | Nil ld _ _ _ => cases Lib.rep_nil_of_load hrepR ld
    | Cons x_fidx x_rest v46 m47 cs57 v83 m84 cs94 v120 x128 v147 m148 cs158
        v177 m178 cs188 v192 x207 m233 cs244 x_fdoms x_ibody v271 m272 cs282
        v293 v311 x319 y320 v346 x354 y355 m382 cs_sp x__h x_dargs v420 m421 cs431
        m451 v473 m474 cs484 m504 v526 m527 cs537 m564 v594 m595 cs605
        v641 m650 cs658 v668
        ld evMem evOwn opD1 opD2 evLook opSubF opAddK evLift evPeel evLenF opInDep
        opM1 opM2 opM3 opF1 opF2 opF3 evSpine evDrop hm451 evAppSp hm504 evAppXs
        hm564 evWrap hr hh opIncK evRec hcalls =>
      subst hr hh hm451 hm504 hm564
      obtain ⟨_, _, hcons, hfEq, hrestR⟩ := Lib.rep_cons_of_load hrepR ld
      injection hcons with h1 h2; subst h1 h2
      subst hfEq
      have hfidx0 : fidx < nf := hfidxLt fidx List.mem_cons_self
      -- 1. `lookup_or_default` on `rec_member_idxs` at `k`
      have hrepM' := hrepM
      rw [← Obs.Names.«Lists::Node<Field>».symbol] at hrepM'
      rw [← Obs.Names.«Lists::lookup_or_default<Field>».symbol] at evMem
      obtain ⟨heq47, hmemCase⟩ := Lib.Lists.lookup_or_default_spec (t := fieldTyG) evMem hrepM'
      subst heq47
      have hkVal : ZMod.val (k : F) = k :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      rw [hkVal] at hmemCase
      obtain ⟨memIdx, hmemGet, rfl⟩ : ∃ memIdx, recMemIdxs[k]? = some memIdx ∧ v46 = .field (memIdx : F) := by
        rcases hmemCase with ⟨m, hm, hv⟩ | ⟨heq, _⟩
        · exact ⟨m, hm, hv⟩
        · simp at hkLen; omega
      have hmemIdxLt : memIdx < flatOwnParams.length :=
        hmemLt memIdx (List.mem_of_getElem? hmemGet)
      -- 2. `lookup_or_default` on `flat_own_params` at `memIdx`
      have hrepOwn' := hrepOwn
      rw [← Obs.Names.«Lists::Node<Field>».symbol] at hrepOwn'
      rw [← Obs.Names.«Lists::lookup_or_default<Field>».symbol] at evOwn
      obtain ⟨heq84, hownCase⟩ := Lib.Lists.lookup_or_default_spec (t := fieldTyG) evOwn hrepOwn'
      subst heq84
      have hmemVal : ZMod.val (memIdx : F) = memIdx :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      rw [hmemVal] at hownCase
      obtain ⟨nOwn, hownGet, rfl⟩ : ∃ nOwn, flatOwnParams[memIdx]? = some nOwn ∧ v83 = .field (nOwn : F) := by
        rcases hownCase with ⟨o, ho, hv⟩ | ⟨heq, _⟩
        · exact ⟨o, ho, hv⟩
        · omega
      -- 3. `depth = minor_saved + n_fields + k`
      rw [Decl.evalBinOp_add_nat minorSaved nf opD1] at opD2
      have hdepEq := Decl.evalBinOp_add_nat (minorSaved + nf) k opD2
      subst hdepEq
      -- 4. `lookup` on `norm_doms` at `fidx`
      have hnormRL := hnormTele.toRepList
      change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hnormRL
      rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hnormRL
      rw [← Obs.Names.«Lists::lookup<&KernelTypes::KExprNode>».symbol] at evLook
      obtain ⟨⟨⟨dDom, dom⟩, hdomGet, hdomTm⟩, rfl⟩ :=
        Lib.Lists.lookup_spec (t := kexprTyG) evLook hnormRL
      have hfidxVal : ZMod.val (fidx : F) = fidx :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      rw [hfidxVal, List.getElem?_mapIdx] at hdomGet
      cases hnormAt : normDoms[fidx]? with
      | none => rw [hnormAt] at hdomGet; cases hdomGet
      | some dom0 =>
        rw [hnormAt] at hdomGet
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdomGet
        obtain ⟨rfl, rfl⟩ := hdomGet
        -- 5. `expr_lift(dom, (nf - fidx) + k, 0)`
        rw [Decl.evalBinOp_sub_nat (by omega : fidx ≤ nf) opSubF] at opAddK
        rw [Decl.evalBinOp_add_nat (nf - fidx) k opAddK] at evLift
        have bdLift : Bounded cs188 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        have hdomLifted := expr_lift_tmExact (cut := 0) bdLift (by omega) (by decide) hdomTm evLift
        rw [show minorSaved + fidx + (nf - fidx + k) = minorSaved + nf + k by omega] at hdomLifted
        -- 6. `peel_leading_foralls(dom_lifted)`
        obtain ⟨pdoms, pbody, bs, leaf, htuP, hstP, hnfP, hdomsTele, hleafTm⟩ :=
          peel_leading_foralls_tmExact hinst hdomLifted evPeel
        injection htuP with htuP; simp only [List.cons.injEq, and_true] at htuP
        obtain ⟨rfl, rfl⟩ := htuP
        -- 7. `Lists::length(forall_doms)` -> `n_xs = bs.length`
        have hdomsRL := hdomsTele.toRepList
        change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hdomsRL
        rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hdomsRL
        rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at evLenF
        obtain ⟨hnxsEq, rfl⟩ := Lib.Lists.length_spec (t := kexprTyG) evLenF hdomsRL
        simp only [List.length_mapIdx, List.length_map] at hnxsEq
        subst hnxsEq
        -- 8. `inner_depth`, `motive_bvar`, `field_bvar`
        have hbsBnd : bs.length < 72057594037927936 :=
          hteleBnd dom0 (List.mem_of_getElem? hnormAt) (nf - fidx + k) bs leaf hstP
        have hInDep := Decl.evalBinOp_add_nat (minorSaved + nf + k) bs.length opInDep
        subst hInDep
        have hM1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ minorSaved + nf + k + bs.length) opM1
        have hM2 := Decl.evalBinOp_add_nat motiveBase memIdx opM2
        rw [hM1, hM2] at opM3
        have hM3 := Decl.evalBinOp_sub_nat (by omega : motiveBase + memIdx ≤ minorSaved + nf + k + bs.length - 1) opM3
        subst hM3
        have hF1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ minorSaved + nf + k + bs.length) opF1
        have hF2 := Decl.evalBinOp_add_nat minorSaved fidx opF2
        rw [hF1, hF2] at opF3
        have hF3 := Decl.evalBinOp_sub_nat (by omega : minorSaved + fidx ≤ minorSaved + nf + k + bs.length - 1) opF3
        subst hF3
        -- 9. `collect_spine_zeta(inner_body)` & `Lists::drop(dom_args, nOwn)`
        obtain ⟨ph, pargs, H, htuS, _, hargsRep, _⟩ :=
          collect_spine_zeta_tmExact hinst hleafTm evSpine
        injection htuS with htuS; simp only [List.cons.injEq, and_true] at htuS
        obtain ⟨rfl, rfl⟩ := htuS
        change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hargsRep
        rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hargsRep
        rw [← Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol] at evDrop
        have hownVal : ZMod.val (nOwn : F) = nOwn :=
          ZMod.val_natCast_of_lt (by
            have := hflatBnd nOwn (List.mem_of_getElem? hownGet)
            unfold Aiur.Library.U32.Goldilocks.modulus; omega)
        obtain ⟨_, hdropRep, heq421⟩ := Lib.Lists.drop_spec (t := kexprTyG) nOwn hownVal evDrop hargsRep
        subst heq421
        rw [hownVal, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hdropRep
        -- 10. `apply_spine_expr(BVar motive_bvar, idx_args)` & `build_apply_xs(BVar field_bvar, n_xs, 0)`
        have hsnocM : Heap.Extends m421
            (m421 ++ [.construct kexprEnum "BVar"
              [.field ((minorSaved + nf + k + bs.length - 1 - (motiveBase + memIdx) : Nat) : F)]]) :=
          Heap.Extends.snoc _ _
        have hmotBvar := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m421)
          (k := minorSaved + nf + k + bs.length)
          (i := minorSaved + nf + k + bs.length - 1 - (motiveBase + memIdx))
          (by omega) (by omega)
        have hwithIdx := apply_spine_expr_tmExact hmotBvar
          (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext) hsnocM hdropRep)
          evAppSp
        have hsnocF : Heap.Extends m474
            (m474 ++ [.construct kexprEnum "BVar"
              [.field ((minorSaved + nf + k + bs.length - 1 - (minorSaved + fidx) : Nat) : F)]]) :=
          Heap.Extends.snoc _ _
        have hfldBvar := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m474)
          (k := minorSaved + nf + k + bs.length)
          (i := minorSaved + nf + k + bs.length - 1 - (minorSaved + fidx))
          (by omega) (by omega)
        have hfldApp := build_apply_xs_tmExact (n := bs.length) (k := minorSaved + nf + k + bs.length)
          (by omega) (by omega) (by omega) bs.length 0 (Nat.zero_add _) hfldBvar evAppXs
        simp only [Nat.zero_add] at hfldApp
        have hihBody := tmExact_app_snoc
          (hwithIdx.mono (hsnocF.trans evAppXs.heap_extends)) hfldApp
        -- 11. `wrap_foralls(ih_body, forall_doms, elim)`
        have extWrap : Heap.Extends m272 (m527 ++ [.construct kexprEnum "App" [v473, v526]]) :=
          evSpine.heap_extends.trans (hsnocM.trans (evAppSp.heap_extends.trans
            (hsnocF.trans (evAppXs.heap_extends.trans (Heap.Extends.snoc _ _)))))
        have hihDom := wrap_foralls_tmExact (hdomsTele.mono extWrap)
          (by simpa [List.length_map] using hihBody)
          (hℓ.mono (evLift.heap_extends.trans (evPeel.heap_extends.trans extWrap))) evWrap
        -- 12. Recurse on `rest` at `k + 1`
        rw [Decl.evalBinOp_add_one k opIncK] at evRec
        have extRec : Heap.Extends m148 m595 :=
          evLift.heap_extends.trans (evPeel.heap_extends.trans (extWrap.trans evWrap.heap_extends))
        have bdRec : Bounded cs658 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        obtain ⟨restIhs, hrestLen, hrestTele, hrestSpec⟩ :=
          build_ih_doms_tmExact hinst hmb hflatBnd hteleBnd rest (k + 1) bdRec (by simp at hkLen; omega)
            (by simp at hdepthBnd; omega)
            (fun x hx => hfidxLt x (List.mem_cons_of_mem _ hx)) hmemLt
            (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) extRec hrestR)
            (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) extRec hrepM)
            (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) extRec hrepOwn)
            (hnormTele.mono extRec) (hℓ.mono extRec) evRec
        have hsnocCons : Heap.Extends m650 (m650 ++ [.construct kexprListEnum "Cons" [v594, v641]]) :=
          Heap.Extends.snoc _ _
        refine ⟨_ :: restIhs, by simp [hrestLen],
          RepTele.cons (pd := v594) (pds := v641) (by simp [loadValue])
            (hihDom.mono (evRec.heap_extends.trans hsnocCons))
            (by rw [show minorSaved + nf + k + 1 = minorSaved + nf + (k + 1) by omega]; exact hrestTele.mono hsnocCons),
          fun l ih hl => ?_⟩
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
          subst hl
          exact ⟨fidx, memIdx, nOwn, dom0, bs, leaf, rfl, by simpa using hmemGet, hownGet, hnormAt,
            by simpa using hstP, hnfP, by simp⟩
        | succ l =>
          obtain ⟨fi, mi, no, dm, bs', lf', h1, h2, h3, h4, h5, h6, h7⟩ :=
            hrestSpec l ih (by simpa using hl)
          refine ⟨fi, mi, no, dm, bs', lf', by simpa using h1,
            by rwa [show k + (l + 1) = k + 1 + l by omega], h3, h4,
            by rwa [show k + (l + 1) = k + 1 + l by omega], h6,
            by rwa [show k + (l + 1) = k + 1 + l by omega]⟩

/-- `KernelCheck::build_minor_at_depth` builds a `TmExact` representation of the minor premise
type `∀ (fieldDoms), ∀ (ihDoms), (BVar motive_var retIndicesLifted) (Ctor ctorParams fieldVars)`
at depth `minorSaved = np + nMot + prevMinors`. -/
theorem build_minor_at_depth_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {ctorAddr : ByteAddr} {lvls : List KLevel} {ℓ_elim : KLevel}
    {nOwn np nMot prevMinors motiveBase selfMemIdx : Nat}
    {flatOwnParams : List Nat} {sps : List KExpr}
    {rc pCtorAddr ctorTy isAux specParams occUs flat pFlatOwn pelim r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    {P : List KExpr → List Nat → List Nat → KExpr → List KExpr → Prop}
    [Core.Resolved (κ (ixAddr ctorAddr))]
    (bd : Bounded cs)
    (hnOwn : nOwn < 18446744069414584321)
    (hnp : np < 72057594037927936)
    (hmb : motiveBase + flatOwnParams.length ≤ np + nMot + prevMinors)
    (hselfLt : motiveBase + selfMemIdx < np + nMot + prevMinors)
    (hflatBnd : ∀ p ∈ flatOwnParams, p < 18446744069414584321)
    (hctorMem : AddressRef h ctorAddr pCtorAddr)
    (hlvls : RepKLevelList h lvls occUs)
    (hℓ : RepKLevel h ℓ_elim pelim)
    (hrepOwn : RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
      h flatOwnParams pFlatOwn)
    (hsps : isAux ≠ .field 0 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps specParams)
    (ev : ObsFn Obs.W "KernelCheck::build_minor_at_depth"
      [rc, pCtorAddr, ctorTy, .field (nOwn : F), isAux, specParams, occUs, flat, pFlatOwn,
        .field (np : F), .field (nMot : F), .field (prevMinors : F), .field (motiveBase : F),
        .field (selfMemIdx : F), pelim] h r h' cs)
    (hwalk : ∀ v1 m2 cs12 v76 m77 cs87 v114 m115 cs125 m199 cs210
        x_pf_doms x_rec_indices x_rec_member_idxs x_pf_ret x_pf_norm,
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [ctorTy, occUs] h v1 m2 cs12 →
      ObsFn Obs.W "KernelCheck::rec_param_ctx" [rc, flat, .field (np : F)] m2 v76 m77 cs87 →
      ObsFn Obs.W "KernelCheck::peel_ctor_params_subst"
        [rc, v1, .field (nOwn : F), .field (np : F), .field 0, isAux, specParams, .field 0, v76]
        m77 v114 m115 cs125 →
      ObsFn Obs.W "KernelCheck::walk_fields_classify"
        [rc, v114, flat,
          .ptr (.enum kexprListEnum) m115.length,
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m115.length + 1),
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m115.length + 2),
          .ptr (.enum kexprListEnum) (m115.length + 3),
          .field 0, .field 0, v76]
        (m115 ++ [.construct kexprListEnum "Nil" []] ++
          [.construct Obs.Names.«Lists::Node<Field>» "Nil" []] ++
          [.construct Obs.Names.«Lists::Node<Field>» "Nil" []] ++
          [.construct kexprListEnum "Nil" []])
        (.tuple [x_pf_doms, x_rec_indices, x_rec_member_idxs, x_pf_ret, x_pf_norm]) m199 cs210 →
      ∃ (pfDoms pfNorm : List KExpr) (recIdxs recMemIdxs : List Nat) (pfRet : KExpr),
        pfDoms.length < 4294967296 ∧
        pfNorm.length < 4294967296 ∧
        np + nMot + prevMinors + pfDoms.length + recIdxs.length < 72057594037927936 ∧
        recIdxs.length = recMemIdxs.length ∧
        (∀ fidx ∈ recIdxs, fidx < pfDoms.length) ∧
        (∀ m ∈ recMemIdxs, m < flatOwnParams.length) ∧
        (∀ d ∈ pfNorm.mapIdx (fun j d => d.liftLooseBVars (nMot + prevMinors) j),
          ∀ s bs l, (d.liftLooseBVars s 0).stripPis bs.length = some (bs, l) →
            bs.length < 72057594037927936) ∧
        RepTele κ Γ m199 np pfDoms x_pf_doms ∧
        RepTele κ Γ m199 np pfNorm x_pf_norm ∧
        Decl.TmExact κ 0 Γ m199 (np + pfDoms.length) pfRet x_pf_ret ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m199 recIdxs x_rec_indices ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m199 recMemIdxs x_rec_member_idxs ∧
        P pfDoms recIdxs recMemIdxs pfRet pfNorm) :
    let minorSaved := np + nMot + prevMinors
    let belowParams := nMot + prevMinors
    ∃ (pfDoms pfNorm ihDoms ctorParamArgs : List KExpr) (recIdxs recMemIdxs : List Nat) (pfRet : KExpr),
      let nf := pfDoms.length
      let nIhs := recIdxs.length
      let depthNow := minorSaved + (nf + nIhs)
      let fieldDoms := pfDoms.mapIdx fun j d => d.liftLooseBVars belowParams j
      let normDoms := pfNorm.mapIdx fun j d => d.liftLooseBVars belowParams j
      let retTy := pfRet.liftLooseBVars belowParams nf
      P pfDoms recIdxs recMemIdxs pfRet pfNorm ∧
      ihDoms.length = nIhs ∧
      (∀ (l : Nat) (ih : KExpr), ihDoms[l]? = some ih →
        ∃ fidx memIdx nOwnT dom bs leaf,
          recIdxs[l]? = some fidx ∧
          recMemIdxs[l]? = some memIdx ∧
          flatOwnParams[memIdx]? = some nOwnT ∧
          normDoms[fidx]? = some dom ∧
          (dom.liftLooseBVars (nf - fidx + l) 0).stripPis bs.length = some (bs, leaf) ∧
          (∀ t b bm, leaf ≠ .forallE t b bm) ∧
          let innerDepth := minorSaved + nf + l + bs.length
          ih = wrapForalls
            (.app
              (Expr.mkAppN (.bvar (innerDepth - 1 - (motiveBase + memIdx)))
                (leaf.getAppArgs.drop nOwnT))
              (Expr.mkAppN (.bvar (innerDepth - 1 - (minorSaved + fidx)))
                ((List.range bs.length).map fun j => .bvar (bs.length - 1 - j))))
            (bs.map Prod.fst) (Core.bmeta ℓ_elim)) ∧
      (isAux = .field 0 →
        ctorParamArgs = (List.range np).map fun j => .bvar (depthNow - 1 - j)) ∧
      (isAux ≠ .field 0 →
        ctorParamArgs = sps.map fun sp => sp.liftLooseBVars (depthNow - np) 0) ∧
      Decl.TmExact κ 0 Γ h' minorSaved
        (wrapForalls
          (wrapForalls
            (.app
              (Expr.mkAppN (.bvar (depthNow - 1 - (motiveBase + selfMemIdx)))
                ((retTy.getAppArgs.drop nOwn).map fun e => e.liftLooseBVars nIhs 0))
              (Expr.mkAppN (.const (κ (ixAddr ctorAddr)) lvls)
                (ctorParamArgs ++
                  (List.range nf).map fun j => .bvar (nf + nIhs - 1 - j))))
            ihDoms (Core.bmeta ℓ_elim))
          fieldDoms (Core.bmeta ℓ_elim)) r := by
  match Obs.«KernelCheck::build_minor_at_depth».obs ev with
  | .run (v1 := v1) (m2 := m2) (cs12 := cs12) (v76 := v76) (m77 := m77) (cs87 := cs87)
      (v114 := v114) (m115 := m115) (cs125 := cs125) (m199 := m199) (cs210 := cs210)
      (m245 := m245) (m258 := m258) (m271 := m271) (m284 := m284)
      (x_pf_doms := x_pf_doms) (x_rec_indices := x_rec_indices)
      (x_rec_member_idxs := x_rec_member_idxs) (x_pf_ret := x_pf_ret) (x_pf_norm := x_pf_norm)
      (m347 := m347) (m369 := m369) (cs379 := cs379) (m406 := m406) (cs416 := cs416)
      (m443 := m443) (cs453 := cs453) (m481 := m481) (m539 := m539) (m578 := m578)
      (m608 := m608) (cs618 := cs618) (m680 := m680) (m703 := m703) (m733 := m733)
      (m764 := m764) (cs774 := cs774) (v702 := v702) (v825 := v825) (m826 := m826) (m871 := m871)
      (m902 := m902) (cs912 := cs912) (m987 := m987)
      (ev14 := evInst) (op54 := opMS1) (op46 := opMS2) (op73 := opBP)
      (ev89 := evCtx) (ev127 := evPeel)
      (hm253 := hm245) (hm266 := hm258) (hm279 := hm271) (hm292 := hm284)
      (ev212 := evWalk) (ev359 := evLenF) (ev381 := evLiftF) (ev418 := evLiftN)
      (ev455 := evLiftR) (ev493 := evLenI) (op517 := opNB) (op535 := opDN)
      (ev_vhmrnmut := evSp) (ev590 := evDrop) (ev620 := evLiftIdx)
      (op667 := opM1) (op676 := opM2) (op659 := opM3) (hm690 := hm680)
      (ev715 := evAppSp) (hm743 := hm733) (ev776 := evCtorP) (ev838 := evAppF)
      (hm881 := hm871) (ev914 := evIhs) (ev999 := evWrapI) (ev1029 := evWrapF)
      (hc1054 := hcalls) .. =>
    subst hm245 hm258 hm271 hm284 hm680 hm733 hm871
    simp only [List.length_append, List.length_singleton, Nat.add_assoc] at evWalk
    obtain ⟨pfDoms, pfNorm, recIdxs, recMemIdxs, pfRet,
      hnf32, hnn32, hdepthBnd, hrecLen, hfidxLt, hmemLt, hteleBnd,
      hpfDomsT, hpfNormT, hpfRetTm, hrecR, hrecM, hP⟩ :=
      hwalk v1 m2 cs12 v76 m77 cs87 v114 m115 cs125 m199 cs210
        x_pf_doms x_rec_indices x_rec_member_idxs x_pf_ret x_pf_norm
        evInst evCtx evPeel evWalk
    set minorSaved := np + nMot + prevMinors
    set belowParams := nMot + prevMinors
    set nf := pfDoms.length
    set nIhs := recIdxs.length
    -- Arithmetic ops
    rw [Decl.evalBinOp_add_nat np nMot opMS1] at opMS2
    have hmsEq := Decl.evalBinOp_add_nat (np + nMot) prevMinors opMS2
    subst hmsEq
    have hbpEq := Decl.evalBinOp_add_nat nMot prevMinors opBP
    subst hbpEq
    -- `Lists::length(pf_doms)` -> `nf`
    have hpfDomsRL := hpfDomsT.toRepList
    change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hpfDomsRL
    rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hpfDomsRL
    rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at evLenF
    obtain ⟨hnfEq, heq347⟩ := Lib.Lists.length_spec (t := kexprTyG) evLenF hpfDomsRL
    simp only [List.length_mapIdx] at hnfEq
    subst hnfEq heq347
    -- `list_lift_indices` on `pf_doms` and `pf_norm`
    have bdLF : Bounded cs379 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have bdLN : Bounded cs416 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have bdLR : Bounded cs453 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hfieldDomsT := list_lift_indices_tmExact (doms := pfDoms) (k := np) (shift := belowParams) (i := 0)
      bdLF (by omega) (by omega) (by simpa using hpfDomsT) evLiftF
    simp only [Nat.add_zero, Nat.zero_add] at hfieldDomsT
    rw [show np + belowParams = minorSaved by omega] at hfieldDomsT
    have hnormDomsT := list_lift_indices_tmExact (doms := pfNorm) (k := np) (shift := belowParams) (i := 0)
      bdLN (by omega) (by omega) (by simpa using hpfNormT.mono evLiftF.heap_extends) evLiftN
    simp only [Nat.add_zero, Nat.zero_add] at hnormDomsT
    rw [show np + belowParams = minorSaved by omega] at hnormDomsT
    -- `expr_lift` on `pf_ret`
    have hretTyTm := expr_lift_tmExact (shift := belowParams) (cut := nf)
      bdLR (by omega) (by omega)
      (hpfRetTm.mono (evLiftF.heap_extends.trans evLiftN.heap_extends)) evLiftR
    rw [show np + nf + belowParams = minorSaved + nf by omega] at hretTyTm
    -- `Lists::length(rec_indices)` -> `nIhs`
    have ext443 : Heap.Extends m347 m443 :=
      evLiftF.heap_extends.trans (evLiftN.heap_extends.trans evLiftR.heap_extends)
    have hrecR443 := repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext443 hrecR
    have hrecR443' := hrecR443
    rw [← Obs.Names.«Lists::Node<Field>».symbol] at hrecR443'
    rw [← Obs.Names.«Lists::length<Field>».symbol] at evLenI
    obtain ⟨hniEq, heq481⟩ := Lib.Lists.length_spec (t := fieldTyG) evLenI hrecR443'
    subst hniEq heq481
    -- `n_binders = nf + nIhs`, `depth_now = minorSaved + (nf + nIhs)`
    have hnbEq := Decl.evalBinOp_add_nat nf nIhs opNB
    subst hnbEq
    have hdnEq := Decl.evalBinOp_add_nat minorSaved (nf + nIhs) opDN
    subst hdnEq
    -- `collect_spine_zeta(ret_ty)` & `Lists::drop(ret_args, nOwn)` & `list_lift_each(..., nIhs, 0)`
    obtain ⟨_, _, _, htuS, _, hretArgsRep, _⟩ :=
      collect_spine_zeta_tmExact hinst hretTyTm evSp
    injection htuS with htuS; simp only [List.cons.injEq, and_true] at htuS
    obtain ⟨rfl, rfl⟩ := htuS
    change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hretArgsRep
    rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hretArgsRep
    rw [← Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol] at evDrop
    have hownVal : ZMod.val (nOwn : F) = nOwn :=
      ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    obtain ⟨_, hdropRep, heq578⟩ := Lib.Lists.drop_spec (t := kexprTyG) nOwn hownVal evDrop hretArgsRep
    subst heq578
    rw [hownVal, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hdropRep
    have bdLI : Bounded cs618 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hretIdxLifted := list_lift_each_tmExact (shift := nIhs) (cut := 0)
      bdLI (by omega) (by decide) hdropRep evLiftIdx
    rw [show minorSaved + nf + nIhs = minorSaved + (nf + nIhs) by omega] at hretIdxLifted
    -- `motive_var` & `apply_spine_expr(BVar motive_var, ret_indices_lifted)`
    have hM1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ minorSaved + (nf + nIhs)) opM1
    have hM2 := Decl.evalBinOp_add_nat motiveBase selfMemIdx opM2
    rw [hM1, hM2] at opM3
    have hM3 := Decl.evalBinOp_sub_nat (by omega : motiveBase + selfMemIdx ≤ minorSaved + (nf + nIhs) - 1) opM3
    subst hM3
    have hsnocM : Heap.Extends m608
        (m608 ++ [.construct kexprEnum "BVar"
          [.field ((minorSaved + (nf + nIhs) - 1 - (motiveBase + selfMemIdx) : Nat) : F)]]) :=
      Heap.Extends.snoc _ _
    have hmotBvar := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m608)
      (k := minorSaved + (nf + nIhs))
      (i := minorSaved + (nf + nIhs) - 1 - (motiveBase + selfMemIdx))
      (by omega) (by omega)
    have hwithIndices := apply_spine_expr_tmExact hmotBvar
      (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext) hsnocM hretIdxLifted)
      evAppSp
    -- `ctor_head = Const(ctor_addr, occ_us)` & `build_ctor_app_params` & `build_apply_field_bvars`
    have ext703 : Heap.Extends h m703 :=
      evInst.heap_extends.trans (evCtx.heap_extends.trans (evPeel.heap_extends.trans
        ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
          ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
            (evWalk.heap_extends.trans (ext443.trans (evSp.heap_extends.trans
              (evLiftIdx.heap_extends.trans (hsnocM.trans evAppSp.heap_extends)))))))))))
    have hsnocCtor : Heap.Extends m703 (m703 ++ [.construct kexprEnum "Const" [pCtorAddr, occUs]]) :=
      Heap.Extends.snoc _ _
    have hctorHead : Decl.TmExact κ 0 Γ (m703 ++ [.construct kexprEnum "Const" [pCtorAddr, occUs]])
        (minorSaved + (nf + nIhs)) (.const (κ (ixAddr ctorAddr)) lvls)
        (.ptr (.enum kexprEnum) m703.length) :=
      .const (by simp)
        (Bytes.repAddressRef_heapMono₂ addrTy (ext703.trans hsnocCtor) hctorMem)
        (hlvls.mono (ext703.trans hsnocCtor))
    have bdCP : Bounded cs774 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hctorP := build_ctor_app_params_tmExact bdCP hnp (by omega) (by omega) hctorHead evCtorP
    -- `build_ih_doms`
    have ext871 : Heap.Extends m481 (m826 ++ [.construct kexprEnum "App" [v702, v825]]) :=
      evSp.heap_extends.trans (evLiftIdx.heap_extends.trans (hsnocM.trans
        (evAppSp.heap_extends.trans (hsnocCtor.trans (evCtorP.heap_extends.trans
          (evAppF.heap_extends.trans (Heap.Extends.snoc _ _)))))))
    have extH871 : Heap.Extends h (m826 ++ [.construct kexprEnum "App" [v702, v825]]) :=
      ext703.trans (hsnocCtor.trans (evCtorP.heap_extends.trans
        (evAppF.heap_extends.trans (Heap.Extends.snoc _ _))))
    have bdIhs : Bounded cs912 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    obtain ⟨ihDoms, hihLen, hihTele, hihSpec⟩ :=
      build_ih_doms_tmExact hinst hmb hflatBnd hteleBnd recIdxs 0 bdIhs (by simpa using hrecLen)
        (by omega) hfidxLt hmemLt
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext871 hrecR443)
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) (ext443.trans ext871) hrecM)
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) extH871 hrepOwn)
        (hnormDomsT.mono (evLiftR.heap_extends.trans ext871))
        (hℓ.mono extH871) evIhs
    simp only [Nat.add_zero] at hihTele
    -- Finish by splitting on `isAux = 0` vs `≠ 0`
    by_cases haux : isAux = .field 0
    · have hwithP := hctorP.1 haux
      have hctorApp := build_apply_field_bvars_tmExact (nf := nf) (nb := nf + nIhs)
        (k := minorSaved + (nf + nIhs)) (by omega) (by omega) (by omega) (by omega)
        nf 0 (Nat.zero_add _) hwithP evAppF
      simp only [Nat.zero_add, ← mkAppN_append] at hctorApp
      have hconcl := tmExact_app_snoc
        (hwithIndices.mono (hsnocCtor.trans (evCtorP.heap_extends.trans evAppF.heap_extends)))
        hctorApp
      have hwrapI := wrap_foralls_tmExact hihTele
        (by rw [hihLen, show minorSaved + nf + nIhs = minorSaved + (nf + nIhs) by omega]; exact hconcl.mono evIhs.heap_extends)
        (hℓ.mono (extH871.trans evIhs.heap_extends)) evWrapI
      have ext987 : Heap.Extends m369 m987 :=
        evLiftN.heap_extends.trans (evLiftR.heap_extends.trans (ext871.trans
          (evIhs.heap_extends.trans evWrapI.heap_extends)))
      have hwrapF := wrap_foralls_tmExact (hfieldDomsT.mono ext987)
        (by simpa [nf] using hwrapI)
        (hℓ.mono (extH871.trans (evIhs.heap_extends.trans evWrapI.heap_extends))) evWrapF
      exact ⟨pfDoms, pfNorm, ihDoms, _, recIdxs, recMemIdxs, pfRet, hP, hihLen,
        fun l ih hl => by simpa only [Nat.zero_add] using hihSpec l ih hl,
        fun _ => rfl, fun hne => absurd haux hne, by simpa [List.map_drop] using hwrapF⟩
    · have hwithP := hctorP.2 sps haux
        (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext)
          (ext703.trans hsnocCtor) (hsps haux))
      have hctorApp := build_apply_field_bvars_tmExact (nf := nf) (nb := nf + nIhs)
        (k := minorSaved + (nf + nIhs)) (by omega) (by omega) (by omega) (by omega)
        nf 0 (Nat.zero_add _) hwithP evAppF
      simp only [Nat.zero_add, ← mkAppN_append] at hctorApp
      have hconcl := tmExact_app_snoc
        (hwithIndices.mono (hsnocCtor.trans (evCtorP.heap_extends.trans evAppF.heap_extends)))
        hctorApp
      have hwrapI := wrap_foralls_tmExact hihTele
        (by rw [hihLen, show minorSaved + nf + nIhs = minorSaved + (nf + nIhs) by omega]; exact hconcl.mono evIhs.heap_extends)
        (hℓ.mono (extH871.trans evIhs.heap_extends)) evWrapI
      have ext987 : Heap.Extends m369 m987 :=
        evLiftN.heap_extends.trans (evLiftR.heap_extends.trans (ext871.trans
          (evIhs.heap_extends.trans evWrapI.heap_extends)))
      have hwrapF := wrap_foralls_tmExact (hfieldDomsT.mono ext987)
        (by simpa [nf] using hwrapI)
        (hℓ.mono (extH871.trans (evIhs.heap_extends.trans evWrapI.heap_extends))) evWrapF
      exact ⟨pfDoms, pfNorm, ihDoms, _, recIdxs, recMemIdxs, pfRet, hP, hihLen,
        fun l ih hl => by simpa only [Nat.zero_add] using hihSpec l ih hl,
        fun h0 => absurd h0 haux, fun _ => rfl, by simpa [List.map_drop] using hwrapF⟩

/-- **Target 1c (`build_all_motives` ↔ `ClassGen.motiveTy` across all classes)**:
Composes `KernelCheck::build_all_motives` (`rec_param_ctx` + `build_all_motives_walk`) to
produce a `RepTele` at depth `np` of all lifted motive terms. -/
theorem build_all_motives_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc flat elimLevel r : SV} {np : Nat} {entries : List (SV × SV × SV × SV)}
    {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hbound : entries.length < 4611686018427387904)
    (hrep : RepList
      Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
      h entries flat)
    (ev : ObsFn Obs.W "KernelCheck::build_all_motives"
      [rc, flat, elimLevel, .field (np : F)] h r h' cs)
    (hind : ∀ v12 m48 cs56,
      ObsFn Obs.W "KernelCheck::rec_param_ctx" [rc, flat, .field (np : F)] h v12 m48 cs56 →
      (∀ (idx : Nat) (e : SV × SV × SV × SV) (m0 m1 m2 : Heap F) (pCi v168 : SV)
          (csCi csM : List (Call F)) (w123 indTy ownP nIdx w124 w125 w126 w127 : SV),
        entries[idx]? = some e →
        Heap.Extends m48 m0 →
        ObsFn Obs.W "Ingress::get_ci" [e.1] m0 pCi m1 csCi →
        loadValue m1 pCi = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
          [w123, indTy, ownP, nIdx, w124, w125, w126, w127]) →
        ObsFn Obs.W "KernelCheck::build_motive_type_flat"
          [rc, e.1, indTy, ownP, nIdx, e.2.2.2, elimLevel, .field (np : F), e.2.1, e.2.2.1, v12]
          m1 v168 m2 csM →
        ∃ motTerm, Decl.TmExact κ 0 Γ m2 np motTerm v168) ∧
      (∀ (idx : Nat) (e : SV × SV × SV × SV) (m0 m1 : Heap F) (pCi v : SV) (csCi : List (Call F)),
        entries[idx]? = some e →
        Heap.Extends m48 m0 →
        ObsFn Obs.W "Ingress::get_ci" [e.1] m0 pCi m1 csCi →
        loadValue m1 pCi = .ok v →
        ∃ vs, vs.length = 8 ∧ v = .construct "KernelTypes::KConstantInfo" "Induct" vs)) :
    ∃ motTerms : List KExpr,
      motTerms.length = entries.length ∧
      RepTele κ Γ h' np (motTerms.mapIdx fun idx m => m.liftLooseBVars idx 0) r := by
  match Obs.«KernelCheck::build_all_motives».obs ev with
  | .run (v12 := v12) (m48 := m48) (cs56 := cs56) (cs4 := cs4) evCtx evWalk hcalls =>
    have bdW : Bounded cs4 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hrepW := repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) evCtx.heap_extends hrep
    obtain ⟨hbuild, hci⟩ := hind v12 m48 cs56 evCtx
    obtain ⟨mots, hlen, htele⟩ := build_all_motives_walk_tmExact entries 0 bdW (by simpa using hbound)
      hrepW hbuild hci evWalk
    exact ⟨mots, hlen, by simpa using htele⟩

/-- **Target 1d (`build_minor_at_depth` ↔ `ClassGen.minorTy`)**:
Combines `build_minor_at_depth_tmExact` with `abstractPrefix_minorTy_resetMeta` to prove that
`KernelCheck::build_minor_at_depth` returns a `TmExact` term at depth
`d = np + nMot + prevMinors` equal to `abstractPrefix d 0 mty` up to `Expr.resetMeta`. -/
theorem build_minor_at_depth_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {g : ClassGen .anon} {c : Nat} {x : ClassCtor .anon} {mty : Expr .anon}
    {rc ctorAddrV ctorTy isAux specParams occUs flat flatOwn elimLevel r : SV}
    {ctorAddr : ByteAddr} {lvls : List KLevel} {ℓ_elim : KLevel}
    {flatOwnParams : List Nat} {sps : List KExpr}
    {np nMot prevMinors motiveBase selfMemIdx nOwn : Nat}
    {h h' : Heap F} {cs : List (Call F)}
    [Core.Resolved (κ (ixAddr ctorAddr))]
    (bd : Bounded cs)
    (hmty : g.minorTy c x (np + nMot + prevMinors) = some mty)
    (hmotSlotLt : ∀ t, g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0 < np + nMot + prevMinors)
    (hnpEq : g.nP = np)
    (hmotBaseEq : motiveBase = np)
    (hselfSlotEq : selfMemIdx = (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0)
    (hctorName : κ (ixAddr ctorAddr) = x.cv.name)
    (hlvlsEq : lvls = (g.cls.getD c default).lvls)
    (hnOwnEq : nOwn = (g.cls.getD c default).nPc)
    (hnpBnd : np < 72057594037927936)
    (hmb : motiveBase + flatOwnParams.length ≤ np + nMot + prevMinors)
    (hselfLt : motiveBase + selfMemIdx < np + nMot + prevMinors)
    (hnOwnBnd : nOwn < 18446744069414584321)
    (hflatBnd : ∀ p ∈ flatOwnParams, p < 18446744069414584321)
    (hctorMem : AddressRef h ctorAddr ctorAddrV)
    (hlvls : RepKLevelList h lvls occUs)
    (hrepOwn : RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
      h flatOwnParams flatOwn)
    (hℓ : RepKLevel h ℓ_elim elimLevel)
    (ev : ObsFn Obs.W "KernelCheck::build_minor_at_depth"
      [rc, ctorAddrV, ctorTy, .field (nOwn : F), isAux, specParams, occUs, flat, flatOwn,
        .field (np : F), .field (nMot : F), .field (prevMinors : F),
        .field (motiveBase : F), .field (selfMemIdx : F), elimLevel] h r h' cs)
    (hwalk : ∀ v1 m2 cs12 v76 m77 cs87 v114 m115 cs125
        m199 cs210 pfDomsV recIdxsV recMemV pfRetV pfNormV,
      let mInit := (((m115 ++ [.construct kexprListEnum "Nil" []]) ++
        [.construct Obs.Names.«Lists::Node<Field>» "Nil" []]) ++
        [.construct Obs.Names.«Lists::Node<Field>» "Nil" []]) ++
        [.construct kexprListEnum "Nil" []]
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [ctorTy, occUs] h v1 m2 cs12 →
      ObsFn Obs.W "KernelCheck::rec_param_ctx" [rc, flat, .field (np : F)] m2 v76 m77 cs87 →
      ObsFn Obs.W "KernelCheck::peel_ctor_params_subst"
        [rc, v1, .field (nOwn : F), .field (np : F), .field 0,
          isAux, specParams, .field 0, v76] m77 v114 m115 cs125 →
      ObsFn Obs.W "KernelCheck::walk_fields_classify"
        [rc, v114, flat,
          .ptr (.enum kexprListEnum) m115.length,
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m115.length + 1),
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m115.length + 2),
          .ptr (.enum kexprListEnum) (m115.length + 3),
          .field 0, .field 0, v76]
        mInit (.tuple [pfDomsV, recIdxsV, recMemV, pfRetV, pfNormV]) m199 cs210 →
      ∃ (pfDoms pfNorm : List KExpr) (recIdxs recMemIdxs : List Nat) (pfRet : KExpr),
        let recs := (List.range x.nF).filterMap fun i =>
          match x.kinds.getD i .ordinary with
          | .recursive t tele => some (i, t, tele)
          | .ordinary => none
        pfDoms.length = x.nF ∧
        recIdxs.length = recs.length ∧
        pfDoms.length < 4294967296 ∧
        pfNorm.length < 4294967296 ∧
        np + nMot + prevMinors + pfDoms.length + recIdxs.length < 72057594037927936 ∧
        recIdxs.length = recMemIdxs.length ∧
        (∀ fi ∈ recIdxs, fi < pfDoms.length) ∧
        (∀ mi ∈ recMemIdxs, mi < flatOwnParams.length) ∧
        (∀ d ∈ pfNorm.mapIdx (fun j d => d.liftLooseBVars (nMot + prevMinors) j),
          ∀ s bs l, (d.liftLooseBVars s 0).stripPis bs.length = some (bs, l) →
            bs.length < 72057594037927936) ∧
        RepTele κ Γ m199 np pfDoms pfDomsV ∧
        RepTele κ Γ m199 np pfNorm pfNormV ∧
        Decl.TmExact κ 0 Γ m199 (np + pfDoms.length) pfRet pfRetV ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m199 recIdxs recIdxsV ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m199 recMemIdxs recMemV ∧
        -- Semantic agreement between `walk_fields_classify` outputs and `ClassGen.minorTy`
        (∀ fvs res ws,
          openPisAtFvars x.nF x.tyD (np + nMot + prevMinors) = some (fvs, res) →
          targetPiDomsWith fvs x.tyN = some ws →
          let d := np + nMot + prevMinors
          let fieldDoms := pfDoms.mapIdx fun j dom => dom.liftLooseBVars (nMot + prevMinors) j
          let normDoms := pfNorm.mapIdx fun j dom => dom.liftLooseBVars (nMot + prevMinors) j
          let retTy := pfRet.liftLooseBVars (nMot + prevMinors) x.nF
          fieldDoms.map Expr.resetMeta =
            (fvs.mapIdx fun j fv => abstractPrefix (d + j) 0 fv.fvarTypeD).map Expr.resetMeta ∧
          ((retTy.getAppArgs.drop nOwn).map fun e => (e.liftLooseBVars recs.length 0).resetMeta) =
            ((res.getAppArgs.drop nOwn).map fun e => (abstractPrefix (d + x.nF + recs.length) 0 e).resetMeta) ∧
          ∀ (l : Nat) (fidx memIdx nOwnI : Nat) (dom : KExpr)
            (bs : List (KExpr × BinderMeta)) (leaf : KExpr)
            (xs idx : List (Expr .anon)),
            recIdxs[l]? = some fidx →
            recMemIdxs[l]? = some memIdx →
            flatOwnParams[memIdx]? = some nOwnI →
            normDoms[fidx]? = some dom →
            (dom.liftLooseBVars (x.nF - fidx + l) 0).stripPis bs.length = some (bs, leaf) →
            (∀ t b bm, leaf ≠ .forallE t b bm) →
            let p := recs.getD l default
            g.ihParts p.2.1 p.2.2 (ws.getD p.1 default) (d + x.nF + l) = some (xs, idx) →
            xs.length = p.2.2 →
            fidx = p.1 ∧
            memIdx = (ClassRead.motiveSlot ⟨g.slots, []⟩ p.2.1).getD 0 ∧
            bs.length = p.2.2 ∧
            (bs.map fun b => b.1.resetMeta) =
              (xs.mapIdx fun j fv => abstractPrefix (d + x.nF + l + j) 0 fv.fvarTypeD).map Expr.resetMeta ∧
            (leaf.getAppArgs.drop nOwnI).map Expr.resetMeta =
              (idx.map (abstractPrefix (d + x.nF + l + p.2.2) 0)).map Expr.resetMeta))
    (hsps : isAux ≠ .field 0 →
      RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p) h sps specParams)
    (hdsMatch :
      let recs := (List.range x.nF).filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      let d := np + nMot + prevMinors
      (isAux = .field 0 →
        ((List.range np).map fun j =>
          (Expr.bvar (d + x.nF + recs.length - 1 - j) : Expr .anon)).map Expr.resetMeta =
          ((g.cls.getD c default).ds.map (abstractPrefix (d + x.nF + recs.length) 0)).map Expr.resetMeta) ∧
      (isAux ≠ .field 0 →
        (sps.map fun sp => sp.liftLooseBVars (nMot + prevMinors + (x.nF + recs.length)) 0).map Expr.resetMeta =
          ((g.cls.getD c default).ds.map (abstractPrefix (d + x.nF + recs.length) 0)).map Expr.resetMeta)) :
    ∃ minorTerm,
      Decl.TmExact κ 0 Γ h' (np + nMot + prevMinors) minorTerm r ∧
      (abstractPrefix (np + nMot + prevMinors) 0 mty).resetMeta = minorTerm.resetMeta := by
  set d := np + nMot + prevMinors
  set recs := (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  obtain ⟨fvs, res, ws, ihAbs, hopen, hws, hihAbsLen, hihAbsSpec, hmtyEq⟩ :=
    abstractPrefix_minorTy_resetMeta (bm := Core.bmeta ℓ_elim) rfl hmotSlotLt hmty
  obtain ⟨pfDoms, pfNorm, ihDoms, ctorParamArgs, recIdxs, recMemIdxs, pfRet,
      hP, hihLen, hihSpec, hcp0, hcpAux, htm⟩ :=
    build_minor_at_depth_tmExact hinst (sps := sps)
      (P := fun pfDoms recIdxs recMemIdxs pfRet pfNorm =>
        pfDoms.length = x.nF ∧
        recIdxs.length = recs.length ∧
        let fieldDoms := pfDoms.mapIdx fun j dom => dom.liftLooseBVars (nMot + prevMinors) j
        let normDoms := pfNorm.mapIdx fun j dom => dom.liftLooseBVars (nMot + prevMinors) j
        let retTy := pfRet.liftLooseBVars (nMot + prevMinors) x.nF
        fieldDoms.map Expr.resetMeta =
          (fvs.mapIdx fun j fv => abstractPrefix (d + j) 0 fv.fvarTypeD).map Expr.resetMeta ∧
        ((retTy.getAppArgs.drop nOwn).map fun e => (e.liftLooseBVars recs.length 0).resetMeta) =
          ((res.getAppArgs.drop nOwn).map fun e => (abstractPrefix (d + x.nF + recs.length) 0 e).resetMeta) ∧
        ∀ (l : Nat) (fidx memIdx nOwnI : Nat) (dom : KExpr)
          (bs : List (KExpr × BinderMeta)) (leaf : KExpr)
          (xs idx : List (Expr .anon)),
          recIdxs[l]? = some fidx →
          recMemIdxs[l]? = some memIdx →
          flatOwnParams[memIdx]? = some nOwnI →
          normDoms[fidx]? = some dom →
          (dom.liftLooseBVars (x.nF - fidx + l) 0).stripPis bs.length = some (bs, leaf) →
          (∀ t b bm, leaf ≠ .forallE t b bm) →
          let p := recs.getD l default
          g.ihParts p.2.1 p.2.2 (ws.getD p.1 default) (d + x.nF + l) = some (xs, idx) →
          xs.length = p.2.2 →
          fidx = p.1 ∧
          memIdx = (ClassRead.motiveSlot ⟨g.slots, []⟩ p.2.1).getD 0 ∧
          bs.length = p.2.2 ∧
          (bs.map fun b => b.1.resetMeta) =
            (xs.mapIdx fun j fv => abstractPrefix (d + x.nF + l + j) 0 fv.fvarTypeD).map Expr.resetMeta ∧
          (leaf.getAppArgs.drop nOwnI).map Expr.resetMeta =
            (idx.map (abstractPrefix (d + x.nF + l + p.2.2) 0)).map Expr.resetMeta)
      bd hnOwnBnd hnpBnd hmb hselfLt hflatBnd hctorMem hlvls hℓ hrepOwn hsps ev
      (fun v1 m2 cs12 v76 m77 cs87 v114 m115 cs125 m199 cs210
          pfDomsV recIdxsV recMemV pfRetV pfNormV e1 e2 e3 e4 => by
        obtain ⟨pfDoms, pfNorm, recIdxs, recMemIdxs, pfRet,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsem⟩ :=
          hwalk v1 m2 cs12 v76 m77 cs87 v114 m115 cs125 m199 cs210
            pfDomsV recIdxsV recMemV pfRetV pfNormV e1 e2 e3 e4
        have hsem' := hsem fvs res ws hopen hws
        exact ⟨pfDoms, pfNorm, recIdxs, recMemIdxs, pfRet,
          h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h1, h2, hsem'⟩)
  obtain ⟨hnfEq, hrecLenEq, hfieldRm, hretRm, hihMatch⟩ := hP
  refine ⟨_, htm, ?_⟩
  rw [hmtyEq]
  -- Match outer `wrapForalls` (field domains)
  apply wrapForalls_resetMeta_congr rfl hfieldRm.symm
  -- Match inner `wrapForalls` (IH domains)
  have hihDomsRm : ihAbs.map Expr.resetMeta = ihDoms.map Expr.resetMeta := by
    apply List.ext_getElem (by simp only [List.length_map, hihAbsLen, hihLen, hrecLenEq]; rfl)
    intro l hl1 hl2
    simp only [List.getElem_map]
    have hgetAbs : ihAbs[l]? = some (ihAbs[l]'(by simp at hl1; exact hl1)) :=
      List.getElem?_eq_getElem (by simp at hl1; exact hl1)
    have hgetDom : ihDoms[l]? = some (ihDoms[l]'(by simp at hl2; exact hl2)) :=
      List.getElem?_eq_getElem (by simp at hl2; exact hl2)
    obtain ⟨xs, idx, hparts, hxsLen, hihAbsEq⟩ := hihAbsSpec l _ hgetAbs
    obtain ⟨fidx, memIdx, nOwnI, dom, bs, leaf, hfi, hmi, hni, hdom, hst, hnfLeaf, hihDomEq⟩ :=
      hihSpec l _ hgetDom
    rw [hnfEq] at hst
    obtain ⟨rfl, hmemEq, hbsLen, hbsRm, hleafRm⟩ :=
      hihMatch l fidx memIdx nOwnI dom bs leaf xs idx hfi hmi hni hdom hst hnfLeaf hparts hxsLen
    rw [hihAbsEq, hihDomEq]
    apply wrapForalls_resetMeta_congr rfl
    · simpa [List.map_map, Function.comp_def] using hbsRm.symm
    · simp only [Expr.resetMeta, Expr.app.injEq]
      constructor
      · apply mkAppN_resetMeta_congr
        · simp only [Expr.resetMeta, Expr.bvar.injEq]
          rw [hnpEq, hmotBaseEq, hmemEq, hbsLen, hnfEq]
          rfl
        · exact hleafRm.symm
      · apply mkAppN_resetMeta_congr
        · simp only [Expr.resetMeta, Expr.bvar.injEq]
          rw [hbsLen, hnfEq]
          rfl
        · rw [hbsLen]; rfl
  apply wrapForalls_resetMeta_congr rfl hihDomsRm
  -- Match conclusion
  rw [mkAppN_append, Expr.mkAppN, Expr.mkAppN]
  simp only [Expr.resetMeta, Expr.app.injEq]
  constructor
  · apply mkAppN_resetMeta_congr
    · simp only [Expr.resetMeta, Expr.bvar.injEq]
      rw [hnpEq, hmotBaseEq, hselfSlotEq, hnfEq, hrecLenEq]
      dsimp only [d, recs]; omega
    · rw [← hnOwnEq, hnfEq, hrecLenEq]
      simpa [d, recs, List.map_map, Function.comp_def] using hretRm.symm
  · apply mkAppN_resetMeta_congr
    · simp only [Expr.resetMeta, Expr.const.injEq]
      exact ⟨hctorName.symm, hlvlsEq.symm⟩
    · rw [List.map_append, List.map_append]
      congr 1
      · by_cases haux : isAux = .field 0
        · rw [hcp0 haux, hnfEq, hrecLenEq]
          simpa [d, recs, Nat.add_assoc] using (hdsMatch.1 haux).symm
        · rw [hcpAux haux, hnfEq, hrecLenEq]
          simpa [d, recs, Nat.add_assoc] using (hdsMatch.2 haux).symm
      · rw [hnfEq, hrecLenEq]

/-- Helper: `RepTele` is preserved by `Lists::concat` when the second telescope's depth continues
from `d + xs.length`. -/
theorem repTele_concat {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {d : Nat} {xs ys : List KExpr} {px py r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hx : RepTele κ Γ h d xs px)
    (hy : RepTele κ Γ h (d + xs.length) ys py)
    (ev : ObsFn Obs.W Obs.Names.«Lists::concat<&KernelTypes::KExprNode>» [px, py] h r h' cs) :
    RepTele κ Γ h' d (xs ++ ys) r := by
  have hxL := hx.toRepList
  have hyL := hy.toRepList
  change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hxL hyL
  rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hxL hyL
  rw [← Obs.Names.«Lists::concat<&KernelTypes::KExprNode>».symbol] at ev
  have hcat := Lib.Lists.concat_spec (t := kexprTyG)
    (fun {_ _} _ _ ext htm => htm.mono ext) ev hxL hyL
  rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hcat
  have hmapApp :
      (xs.mapIdx (fun j d_i => (d + j, d_i)) ++ ys.mapIdx (fun j d_i => (d + xs.length + j, d_i))) =
      (xs ++ ys).mapIdx fun j d_i => (d + j, d_i) := by
    rw [List.mapIdx_append]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp; omega
  rw [hmapApp] at hcat
  exact RepTele.ofRepList hcat

/-- `KernelCheck::build_minor_doms` builds a `RepTele` of minor premise domains for constructors
`cidx, cidx + 1, ..., numCtors - 1` of a single inductive member. -/
theorem build_minor_doms_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc memberAddr isAux specParams occUs flat flatOwn blockAddr elimLevel : SV}
    {np nMot motiveBase selfMemIdx indIdx numCtors : Nat} :
    ∀ (rem : Nat) (prevMinors cidx : Nat) {r : SV} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      cidx + rem = numCtors →
      numCtors < 18446744069414584321 →
      prevMinors + rem < 4611686018427387904 →
      ObsFn Obs.W "KernelCheck::build_minor_doms"
        [rc, memberAddr, isAux, specParams, occUs, flat, flatOwn,
          .field (np : F), .field (nMot : F), .field (motiveBase : F),
          .field (selfMemIdx : F), blockAddr, .field (indIdx : F),
          .field (numCtors : F), .field (prevMinors : F), .field (cidx : F), elimLevel]
        h r h' cs →
      (∀ (off : Nat) (m0 m1 m2 m3 : Heap F) (pCi ctorTyV npV pCtorAddr vMin : SV)
          (w94 w95 w96 w97 wnf w98 : SV) (csCi csPrj csMin : List (Call F)),
        off < rem →
        Heap.Extends h m0 →
        ObsFn Obs.W "Ingress::get_ci_cprj" [blockAddr, .field (indIdx : F), .field ((cidx + off : Nat) : F)]
          m0 pCi m1 csCi →
        loadValue m1 pCi = .ok (.construct "KernelTypes::KConstantInfo" "Ctor"
          [w94, ctorTyV, w95, w96, w97, npV, wnf, w98]) →
        ObsFn Obs.W "KernelCheck::projection_addr_ctor"
          [.field (indIdx : F), .field ((cidx + off : Nat) : F), blockAddr] m1 pCtorAddr m2 csPrj →
        ObsFn Obs.W "KernelCheck::build_minor_at_depth"
          [rc, pCtorAddr, ctorTyV, npV, isAux, specParams, occUs, flat, flatOwn,
            .field (np : F), .field (nMot : F), .field ((prevMinors + off : Nat) : F),
            .field (motiveBase : F), .field (selfMemIdx : F), elimLevel]
          m2 vMin m3 csMin →
        ∃ mTerm : KExpr, Decl.TmExact κ 0 Γ m3 (np + nMot + (prevMinors + off)) mTerm vMin) →
      ∃ minorTerms : List KExpr,
        minorTerms.length = rem ∧
        RepTele κ Γ h' (np + nMot + prevMinors) minorTerms r
  | 0, prevMinors, cidx, r, h, h', cs, _, hsum, _, _, ev, _ => by
    match Obs.«KernelCheck::build_minor_doms».obs ev with
    | .n0 _ hr hh _ =>
      subst hr hh
      exact ⟨[], rfl, .nil (by simp [loadValue])⟩
    | .other (v1 := v1) (op17 := opSub) (hne33 := hne) .. =>
      have hsub := Decl.evalBinOp_sub_nat (by omega : cidx ≤ numCtors) opSub
      rw [show numCtors - cidx = 0 by omega] at hsub
      exact absurd (by simpa using hsub) hne
  | rem + 1, prevMinors, cidx, r, h, h', cs, bd, hsum, hnumBnd, hprevBnd, ev, hstep => by
    match Obs.«KernelCheck::build_minor_doms».obs ev with
    | .n0 opSub .. =>
      have hsub := Decl.evalBinOp_sub_nat (by omega : cidx ≤ numCtors) opSub
      have : ((numCtors - cidx : Nat) : F) = (0 : F) := by injection hsub with hsub; exact hsub.symm
      have hval := congrArg ZMod.val this
      rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega), ZMod.val_zero] at hval
      omega
    | .other _ m38 p45 cs51 _ ctorTyV _ _ _ npV _ _ pCtorAddr m140 cs150
        v177 m178 cs188 v320 m329 cs337 v354 v355
        _ _ evCi ldCi evPrj evMin hr hh opPM opCI evRec hcalls =>
      subst hr hh
      obtain ⟨m0, hm0⟩ := hstep 0 h m38 m140 m178 p45 ctorTyV npV pCtorAddr v177
        _ _ _ _ _ _ cs51 cs150 cs188 (Nat.zero_lt_succ _) (Heap.Extends.refl h)
        (by simpa using evCi) ldCi (by simpa using evPrj) (by simpa using evMin)
      simp only [Nat.add_zero] at hm0
      rw [Decl.evalBinOp_add_one prevMinors opPM, Decl.evalBinOp_add_one cidx opCI] at evRec
      have ext178 : Heap.Extends h m178 :=
        evCi.heap_extends.trans (evPrj.heap_extends.trans evMin.heap_extends)
      have bdRec : Bounded cs337 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      obtain ⟨restMs, hrestLen, hrestTele⟩ :=
        build_minor_doms_tmExact rem (prevMinors + 1) (cidx + 1) bdRec (by omega) hnumBnd (by omega)
          evRec
          (fun off m0 m1 m2 m3 pCi' cTy' np' pC' vM' w1 w2 w3 w4 w5 w6 c1 c2 c3 hoff ext' e1 l1 e2 e3 => by
            have := hstep (off + 1) m0 m1 m2 m3 pCi' cTy' np' pC' vM' w1 w2 w3 w4 w5 w6 c1 c2 c3
              (by omega) (ext178.trans ext')
              (by rw [show cidx + (off + 1) = cidx + 1 + off by omega]; exact e1) l1
              (by rw [show cidx + (off + 1) = cidx + 1 + off by omega]; exact e2)
              (by rw [show prevMinors + (off + 1) = prevMinors + 1 + off by omega]; exact e3)
            obtain ⟨mt, hmt⟩ := this
            exact ⟨mt, by rw [show np + nMot + (prevMinors + 1 + off) = np + nMot + (prevMinors + (off + 1)) by omega]; exact hmt⟩)
      have hsnoc : Heap.Extends m329 (m329 ++ [.construct kexprListEnum "Cons" [v177, v320]]) :=
        Heap.Extends.snoc _ _
      exact ⟨m0 :: restMs, by simp [hrestLen],
        RepTele.cons (pd := v177) (pds := v320) (by simp [loadValue])
          (hm0.mono (evRec.heap_extends.trans hsnoc))
          (by rw [show np + nMot + prevMinors + 1 = np + nMot + (prevMinors + 1) by omega]; exact hrestTele.mono hsnoc)⟩

/-- `KernelCheck::build_all_minors_walk` concatenates the per-member minor premise telescopes
across all `Induct` entries in `flat`. -/
theorem build_all_minors_walk_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc fullFlat flatOwn elimLevel : SV} {np nMot motiveBase : Nat} :
    ∀ (entries : List (SV × SV × SV × SV)) (prevMinors memPos : Nat)
      {flat r : SV} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      memPos + entries.length < 4611686018427387904 →
      RepList Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
        h entries flat →
      (∀ (idx : Nat) (e : SV × SV × SV × SV) (pm : Nat) (m0 m1 : Heap F) (pCi v : SV) (csCi : List (Call F)),
        entries[idx]? = some e →
        Heap.Extends h m0 →
        ObsFn Obs.W "Ingress::get_ci" [e.1] m0 pCi m1 csCi →
        loadValue m1 pCi = .ok v →
        ∃ w123 w124 w125 w126 numCtors w127 blkAddr indIdx,
          v = .construct "KernelTypes::KConstantInfo" "Induct"
            [w123, w124, w125, w126, numCtors, w127, blkAddr, indIdx] ∧
          ∀ (vMin : SV) (mMin : Heap F) (csMin : List (Call F)),
            ObsFn Obs.W "KernelCheck::build_minor_doms"
              [rc, e.1, e.2.1, e.2.2.1, e.2.2.2, fullFlat, flatOwn,
                .field (np : F), .field (nMot : F), .field (motiveBase : F),
                .field ((memPos + idx : Nat) : F), blkAddr, indIdx, numCtors,
                .field (pm : F), .field 0, elimLevel] m1 vMin mMin csMin →
            ∃ ms : List KExpr,
              pm + ms.length < 4611686018427387904 ∧
              RepTele κ Γ mMin (np + nMot + pm) ms vMin) →
      ObsFn Obs.W "KernelCheck::build_all_minors_walk"
        [rc, flat, fullFlat, flatOwn, .field (np : F), .field (nMot : F),
          .field (motiveBase : F), .field (prevMinors : F), .field (memPos : F), elimLevel]
        h r h' cs →
      ∃ minorTerms : List KExpr,
        RepTele κ Γ h' (np + nMot + prevMinors) minorTerms r
  | [], prevMinors, memPos, flat, r, h, h', cs, _, _, hrep, _, ev => by
    match Obs.«KernelCheck::build_all_minors_walk».obs ev with
    | .Nil _ hr hh _ =>
      subst hr hh
      exact ⟨[], .nil (by simp [loadValue])⟩
    | .Cons_Induct (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrep ld; cases hnil
    | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrep ld; cases hnil
  | e :: rest, prevMinors, memPos, flat, r, h, h', cs, bd, hmemBnd, hrep, hstep, ev => by
    match Obs.«KernelCheck::build_all_minors_walk».obs ev with
    | .Nil ld _ _ _ => cases Lib.rep_nil_of_load hrep ld
    | .Cons_other x_rest x_ma x_ia x_sp x_ou v82 m83 p90 cs96 _ _ ld evCi ldCi hnotInd .. =>
      obtain ⟨_, _, hcons, hpair, _⟩ := Lib.rep_cons_of_load hrep ld
      injection hcons with hhd _; subst hhd
      simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      obtain ⟨w1, w2, w3, w4, nc, w5, ba, ii, hv, _⟩ :=
        hstep 0 e prevMinors h m83 p90 v82 cs96 rfl (Heap.Extends.refl h) evCi ldCi
      exact absurd hv (hnotInd [w1, w2, w3, w4, nc, w5, ba, ii] rfl)
    | .Cons_Induct x_rest x_ma x_ia x_sp x_ou m83 p90 cs96
        w123 w124 w125 w126 x_nc w127 x_ba x_ii v168 m169 cs179
        v317 m318 cs328 v339 m340 cs350 v360 v361 cs453
        ld evCi ldCi evMin evLen opPM opMP evRec evCat hcalls =>
      obtain ⟨_, _, hcons, hpair, hrestR⟩ := Lib.rep_cons_of_load hrep ld
      injection hcons with hhd htl; subst hhd htl
      simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair
      obtain ⟨w1, w2, w3, w4, nc, w5, ba, ii, hv, hminSpec⟩ :=
        hstep 0 e prevMinors h m83 p90 _ cs96 rfl (Heap.Extends.refl h) evCi ldCi
      simp only [Aiur.Value.construct.injEq, true_and, List.cons.injEq, and_true] at hv
      obtain ⟨_, _, _, _, rfl, _, rfl, rfl⟩ := hv
      obtain ⟨ms0, hpmBnd, hms0Tele⟩ := hminSpec v168 m169 cs179 (by simpa using evMin)
      have hms0RL := hms0Tele.toRepList
      change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hms0RL
      rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hms0RL
      rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at evLen
      obtain ⟨hlenEq, heq318⟩ := Lib.Lists.length_spec (t := kexprTyG) evLen hms0RL
      simp only [List.length_mapIdx] at hlenEq
      subst hlenEq heq318
      have hpmEq := Decl.evalBinOp_add_nat prevMinors ms0.length opPM
      subst hpmEq
      rw [Decl.evalBinOp_add_one memPos opMP] at evRec
      have ext169 : Heap.Extends h m318 := evCi.heap_extends.trans evMin.heap_extends
      have bdRec : Bounded cs350 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
      obtain ⟨restMs, hrestTele⟩ :=
        build_all_minors_walk_tmExact rest (prevMinors + ms0.length) (memPos + 1) bdRec
          (by simp at hmemBnd; omega)
          (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext169 hrestR)
          (fun idx e' pm m0 m1 pCi' v' csCi' he' ext' eCi' lCi' => by
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, hv', hm'⟩ :=
              hstep (idx + 1) e' pm m0 m1 pCi' v' csCi' (by simpa using he') (ext169.trans ext') eCi' lCi'
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, hv', fun vM mM csM evM =>
              hm' vM mM csM (by rw [show memPos + (idx + 1) = memPos + 1 + idx by omega]; exact evM)⟩)
          evRec
      refine ⟨ms0 ++ restMs, ?_⟩
      exact repTele_concat (hms0Tele.mono evRec.heap_extends)
        (by rw [show np + nMot + prevMinors + ms0.length = np + nMot + (prevMinors + ms0.length) by omega]; exact hrestTele)
        evCat

/-- **Target 1e (`build_all_minors` ↔ `ClassGen.minorTy` across all classes and constructors)**:
Wraps `build_all_minors_walk_tmExact` via `KernelCheck::build_all_minors` to produce a `RepTele`
at depth `np + nMot` of all minor premise domains. -/
theorem build_all_minors_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc flat flatOwn elimLevel r : SV} {np nMot motiveBase : Nat}
    {entries : List (SV × SV × SV × SV)} {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hmemBnd : entries.length < 4611686018427387904)
    (hrep : RepList Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
      h entries flat)
    (hstep : ∀ (idx : Nat) (e : SV × SV × SV × SV) (pm : Nat) (m0 m1 : Heap F) (pCi v : SV) (csCi : List (Call F)),
      entries[idx]? = some e →
      Heap.Extends h m0 →
      ObsFn Obs.W "Ingress::get_ci" [e.1] m0 pCi m1 csCi →
      loadValue m1 pCi = .ok v →
      ∃ w123 w124 w125 w126 numCtors w127 blkAddr indIdx,
        v = .construct "KernelTypes::KConstantInfo" "Induct"
          [w123, w124, w125, w126, numCtors, w127, blkAddr, indIdx] ∧
        ∀ (vMin : SV) (mMin : Heap F) (csMin : List (Call F)),
          ObsFn Obs.W "KernelCheck::build_minor_doms"
            [rc, e.1, e.2.1, e.2.2.1, e.2.2.2, flat, flatOwn,
              .field (np : F), .field (nMot : F), .field (motiveBase : F),
              .field (idx : F), blkAddr, indIdx, numCtors,
              .field (pm : F), .field 0, elimLevel] m1 vMin mMin csMin →
          ∃ ms : List KExpr,
            pm + ms.length < 4611686018427387904 ∧
            RepTele κ Γ mMin (np + nMot + pm) ms vMin)
    (ev : ObsFn Obs.W "KernelCheck::build_all_minors"
      [rc, flat, flatOwn, .field (np : F), .field (nMot : F), .field (motiveBase : F), elimLevel]
      h r h' cs) :
    ∃ minorTerms : List KExpr,
      RepTele κ Γ h' (np + nMot) minorTerms r := by
  match Obs.«KernelCheck::build_all_minors».obs ev with
  | .run cs4 evWalk hcalls =>
    have bdW : Bounded cs4 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    obtain ⟨ms, htele⟩ := build_all_minors_walk_tmExact entries 0 0 bdW (by simpa using hmemBnd)
      hrep (by simpa using hstep) evWalk
    exact ⟨ms, by simpa using htele⟩

/-! ## Section 4: Target 2 — `build_rec_type_from` & `build_rec_type` ↔ `ClassGen.classGenRecTy` -/

/-- `KernelCheck::build_rec_type_from` constructs a `TmExact` representation of the closed recursor
type at depth `0`, wrapping `paramDoms`, `motiveDoms`, `minorDoms`, `idxDoms`, and the major
premise `∀ (I ds idxVars), motive_self idxVars (bvar 0)`. -/
theorem build_rec_type_from_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc primTy primNlvls indTy indNlvls elimLevel univOffset flat flatOwn r : SV}
    {np nIdx selfPos : Nat} {ℓ_elim : KLevel}
    {entries : List (SV × SV × SV × SV)}
    {selfAddr : ByteAddr} {selfLvls : List KLevel} {selfSps : List KExpr}
    {h h' : Heap F} {cs : List (Call F)}
    {P : List KExpr → List KExpr → List KExpr → List KExpr → SV → Prop}
    [Core.Resolved (κ (ixAddr selfAddr))]
    (bd : Bounded cs)
    (hrepFlat : RepList
      Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
      h entries flat)
    (hℓ : RepKLevel h ℓ_elim elimLevel)
    (ev : ObsFn Obs.W "KernelCheck::build_rec_type_from"
      [rc, primTy, primNlvls, indTy, indNlvls, .field (np : F), .field (nIdx : F),
        elimLevel, univOffset, flat, flatOwn, .field (selfPos : F)] h r h' cs)
    (hparts : ∀ v32 m33 cs43 v85 m96 cs104 m70 cs81 x_param_doms x_after_params
        v159 m160 cs170 v205 m206 cs216 v275 m276 cs286
        m298 cs308 x_self_addr x_self_is_aux x_self_spec_params x_self_occ_us
        m351 p358 cs364 w378 x_self_ind_ty x_self_own_params w379 w380 w381 w382 w383
        v424 m425 cs435 v454 m455 cs465 v532 m555 cs563 v515 m516 cs526,
      ObsFn Obs.W "KernelCheck::build_param_lvls_range" [univOffset, primNlvls, .field 0] h v32 m33 cs43 →
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [primTy, v32] m33 v85 m96 cs104 →
      ObsFn Obs.W "KernelCheck::collect_n_doms_whnf"
        [rc, v85, .field (np : F), .ptr (.enum kexprListEnum) m96.length]
        (m96 ++ [.construct kexprListEnum "Nil" []]) (.tuple [x_param_doms, x_after_params]) m70 cs81 →
      ObsFn Obs.W "KernelCheck::build_all_motives"
        [rc, flat, elimLevel, .field (np : F)] m70 v159 m160 cs170 →
      ObsFn Obs.W "KernelCheck::build_all_minors"
        [rc, flat, flatOwn, .field (np : F), .field (entries.length : F), .field (np : F), elimLevel]
        m160 v205 m206 cs216 →
      ObsFn Obs.W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [v205] m206 v275 m276 cs286 →
      ObsFn Obs.W "KernelCheck::flat_member_at" [flat, .field (selfPos : F)]
        m276 (.tuple [x_self_addr, x_self_is_aux, x_self_spec_params, x_self_occ_us]) m298 cs308 →
      ObsFn Obs.W "Ingress::get_ci" [x_self_addr] m298 p358 m351 cs364 →
      loadValue m351 p358 = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [w378, x_self_ind_ty, x_self_own_params, w379, w380, w381, w382, w383]) →
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [x_self_ind_ty, x_self_occ_us] m351 v424 m425 cs435 →
      ObsFn Obs.W "KernelCheck::peel_motive_params_subst"
        [v424, x_self_own_params, .field (np : F), x_self_is_aux, x_self_spec_params, .field 0]
        m425 v454 m455 cs465 →
      ObsFn Obs.W Obs.Names.«Lists::reverse<&KernelTypes::KExprNode>» [x_param_doms] m455 v532 m555 cs563 →
      ObsFn Obs.W "KernelCheck::collect_index_doms" [rc, v454, .field (nIdx : F), v532] m555 v515 m516 cs526 →
      ∃ (paramDoms motiveDoms minorDoms idxDomsRaw : List KExpr),
        paramDoms.length = np ∧
        motiveDoms.length = entries.length ∧
        idxDomsRaw.length = nIdx ∧
        np + entries.length + minorDoms.length + nIdx + 1 < 4294967296 ∧
        selfPos < entries.length + minorDoms.length ∧
        RepTele κ Γ m70 0 paramDoms x_param_doms ∧
        RepTele κ Γ m160 np motiveDoms v159 ∧
        RepTele κ Γ m206 (np + entries.length) minorDoms v205 ∧
        RepTele κ Γ m516 np idxDomsRaw v515 ∧
        AddressRef m516 selfAddr x_self_addr ∧
        RepKLevelList m516 selfLvls x_self_occ_us ∧
        (x_self_is_aux = .field 1 →
          RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p)
            m516 selfSps x_self_spec_params) ∧
        P paramDoms motiveDoms minorDoms idxDomsRaw x_self_is_aux) :
    ∃ (paramDoms motiveDoms minorDoms idxDomsRaw selfArgs : List KExpr) (selfIsAux : SV),
      let nMot := entries.length
      let nMin := minorDoms.length
      let preMaj := np + nMot + nMin + nIdx
      let idxDoms := idxDomsRaw.mapIdx fun j dom => dom.liftLooseBVars (nMot + nMin) j
      P paramDoms motiveDoms minorDoms idxDomsRaw selfIsAux ∧
      paramDoms.length = np ∧
      motiveDoms.length = nMot ∧
      idxDomsRaw.length = nIdx ∧
      selfPos < nMot + nMin ∧
      (selfIsAux = .field 1 →
        selfArgs = selfSps.map fun sp => sp.liftLooseBVars (nMot + nMin + nIdx) 0) ∧
      (selfIsAux ≠ .field 1 →
        selfArgs = (List.range np).map fun j => .bvar (preMaj - 1 - j)) ∧
      Decl.TmExact κ 0 Γ h' 0
        (wrapForalls
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (.forallE
                  (Expr.mkAppN (.const (κ (ixAddr selfAddr)) selfLvls)
                    (selfArgs ++ (List.range nIdx).map fun j => .bvar (nIdx - 1 - j)))
                  (.app
                    (Expr.mkAppN (.bvar (preMaj - (np + selfPos)))
                      ((List.range nIdx).map fun j => .bvar (nIdx - j)))
                    (.bvar 0))
                  (Core.bmeta ℓ_elim))
                idxDoms (Core.bmeta ℓ_elim))
              minorDoms (Core.bmeta ℓ_elim))
            motiveDoms (Core.bmeta ℓ_elim))
          paramDoms (Core.bmeta ℓ_elim)) r := by
  match Obs.«KernelCheck::build_rec_type_from».obs ev with
  | .run (v1 := v1) (m2 := m2) (v32 := v32) (m33 := m33) (cs43 := cs43)
      (m70 := m70) (cs81 := cs81) (v85 := v85) (m96 := m96) (cs104 := cs104)
      (m131 := m131) (x_param_doms := x_param_doms) (x_after_params := x_after_params)
      (v159 := v159) (m160 := m160) (cs170 := cs170)
      (v205 := v205) (m206 := m206) (cs216 := cs216)
      (v275 := v275) (m276 := m276) (cs286 := cs286) (m298 := m298) (cs308 := cs308)
      (x_self_addr := x_self_addr) (x_self_is_aux := x_self_is_aux)
      (x_self_spec_params := x_self_spec_params) (x_self_occ_us := x_self_occ_us)
      (m351 := m351) (p358 := p358) (cs364 := cs364)
      (w378 := w378) (x_self_ind_ty := x_self_ind_ty) (x_self_own_params := x_self_own_params)
      (w379 := w379) (w380 := w380) (w381 := w381) (w382 := w382) (w383 := w383)
      (v424 := v424) (m425 := m425) (cs435 := cs435)
      (v454 := v454) (m455 := m455) (cs465 := cs465)
      (v515 := v515) (m516 := m516) (cs526 := cs526)
      (v532 := v532) (m555 := m555) (cs563 := cs563)
      (v574 := v574) (m575 := m575) (cs585 := cs585) (v589 := v589) (m621 := m621)
      (v651 := v651) (x659 := x659) (x667 := x667) (v687 := v687) (m688 := m688) (cs698 := cs698)
      (v703 := v703) (v704 := v704) (x742 := x742)
      (v775 := v775) (m776 := m776) (v812 := v812) (v829 := v829)
      (x837 := x837) (y838 := y838) (m865 := m865) (v887 := v887) (m888 := m888)
      (m925 := m925) (m949 := m949) (m969 := m969)
      (v1007 := v1007) (m1008 := m1008) (v1045 := v1045) (m1046 := m1046)
      (v1083 := v1083) (m1084 := m1084)
      (ev14 := evLenFlat) (ev45 := evLvls) (ev106 := evInstP) (hm139 := hm131) (ev83 := evColP)
      (ev172 := evMot) (ev218 := evMin) (ev288 := evLenMin) (ev310 := evFlatAt)
      (ev366 := evCi) (ld360 := ldCi) (ev437 := evInstS) (ev467 := evPeelS)
      (ev565 := evRevP) (ev528 := evColI) (op611 := opShift) (ev587 := evLiftI)
      (hm631 := hm621) (op682 := opD1) (op674 := opD2) (op666 := opD3) (op734 := opTop)
      (op757 := opSL1) (op749 := opSL2) (ev700 := evMajArgs) (ev788 := evMajIdx)
      (op827 := opDA) (op852 := opM1) (op861 := opM2) (op844 := opM3) (hm875 := hm865)
      (ev900 := evAppConcl) (hm935 := hm925) (hm957 := hm949) (hm979 := hm969)
      (ev1020 := evWrapI) (ev1058 := evWrapMin) (ev1096 := evWrapMot) (ev1126 := evWrapP)
      (hc1151 := hcalls) .. =>
    subst hm131 hm621 hm865 hm949 hm925 hm969
    -- 1. `Lists::length(flat)` -> `nMot = entries.length`
    let flatEntryTyG : Aiur.Generic.Ty := .tuple
      [.ptr (.array .field 32), .field,
        .ptr (.named "Lists::Node" [.ptr (.named "KernelTypes::KExprNode" [])]),
        .ptr (.named "Lists::Node" [.ptr (.named "KernelTypes::KLevelNode" [])])]
    rw [← Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at hrepFlat
    rw [← Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at evLenFlat
    obtain ⟨hnmotEq, heqM2⟩ := Lib.Lists.length_spec (t := flatEntryTyG) evLenFlat hrepFlat
    subst hnmotEq heqM2
    -- 2. Extract semantic parts from `hparts`
    obtain ⟨paramDoms, motiveDoms, minorDoms, idxDomsRaw, hplen, hmlen, hilen,
        hbnd, hselfLt, hparamT, hmotT, hminT, hidxRawT, hselfAddr, hselfLvls, hselfSps, hP⟩ :=
      hparts v32 m33 cs43 v85 m96 cs104 m70 cs81 x_param_doms x_after_params
        v159 m160 cs170 v205 m206 cs216 v275 m276 cs286 m298 cs308
        x_self_addr x_self_is_aux x_self_spec_params x_self_occ_us
        m351 p358 cs364 w378 x_self_ind_ty x_self_own_params w379 w380 w381 w382 w383
        v424 m425 cs435 v454 m455 cs465 v532 m555 cs563 v515 m516 cs526
        evLvls evInstP evColP evMot evMin evLenMin evFlatAt evCi ldCi evInstS evPeelS evRevP evColI
    -- 3. `Lists::length(minor_doms)` -> `nMin = minorDoms.length`
    set nMot := entries.length
    set nMin := minorDoms.length
    have hminRL := hminT.toRepList
    change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hminRL
    rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hminRL
    rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at evLenMin
    obtain ⟨hnminEq, heq276⟩ := Lib.Lists.length_spec (t := kexprTyG) evLenMin hminRL
    simp only [List.length_mapIdx] at hnminEq
    subst hnminEq heq276
    -- 4. `list_lift_indices` on `idxDomsRaw`
    have hshEq := Decl.evalBinOp_add_nat nMot nMin opShift
    subst hshEq
    have bdLI : Bounded cs585 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hidxT := list_lift_indices_tmExact (doms := idxDomsRaw) (k := np) (shift := nMot + nMin) (i := 0)
      bdLI (by omega) (by omega) (by simpa using hidxRawT) evLiftI
    simp only [Nat.add_zero, Nat.zero_add] at hidxT
    -- 5. Major premise arithmetic & `Const(self_addr, self_occ_us)`
    have hd1 := Decl.evalBinOp_add_nat np nMot opD1; subst hd1
    have hd2 := Decl.evalBinOp_add_nat (np + nMot) nMin opD2; subst hd2
    have hd3 := Decl.evalBinOp_add_nat (np + nMot + nMin) nIdx opD3; subst hd3
    have htop := Decl.evalBinOp_sub_nat (by omega : 1 ≤ np + nMot + nMin + nIdx) opTop; subst htop
    have hsl1 := Decl.evalBinOp_add_nat nMot nMin opSL1; subst hsl1
    have hsl2 := Decl.evalBinOp_add_nat (nMot + nMin) nIdx opSL2; subst hsl2
    have hsnocConst : Heap.Extends m575 (m575 ++ [.construct kexprEnum "Const" [x_self_addr, x_self_occ_us]]) :=
      Heap.Extends.snoc _ _
    have hselfConst : Decl.TmExact κ 0 Γ (m575 ++ [.construct kexprEnum "Const" [x_self_addr, x_self_occ_us]])
        (np + nMot + nMin + nIdx) (.const (κ (ixAddr selfAddr)) selfLvls)
        (.ptr (.enum kexprEnum) m575.length) :=
      .const (by simp)
        (Bytes.repAddressRef_heapMono₂ addrTy (evLiftI.heap_extends.trans hsnocConst) hselfAddr)
        (hselfLvls.mono (evLiftI.heap_extends.trans hsnocConst))
    -- 6. `build_major_args_for_self` & `build_major_indices`
    have bdMA : Bounded cs698 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    have hmajArgs := build_major_args_for_self_tmExact (np := np) (k := np + nMot + nMin + nIdx)
      (topBvar := np + nMot + nMin + nIdx - 1) (specLift := nMot + nMin + nIdx)
      bdMA (by omega) (by omega) (by omega) hselfConst evMajArgs
    -- 7. Conclusion: `BVar(motive_var)`, `apply_indices_in_conclusion`, `App(_, BVar 0)`
    have hda := Decl.evalBinOp_add_nat (np + nMot + nMin + nIdx) 1 opDA; subst hda
    have hm1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ np + nMot + nMin + nIdx + 1) opM1; subst hm1
    have hm2 := Decl.evalBinOp_add_nat np selfPos opM2; subst hm2
    have hm3 := Decl.evalBinOp_sub_nat
      (by omega : np + selfPos ≤ np + nMot + nMin + nIdx + 1 - 1) opM3; subst hm3
    have hmvEq : np + nMot + nMin + nIdx + 1 - 1 - (np + selfPos) =
        np + nMot + nMin + nIdx - (np + selfPos) := by omega
    rw [hmvEq] at evAppConcl
    have hsnocMot : Heap.Extends m776
        (m776 ++ [.construct kexprEnum "BVar" [.field ((np + nMot + nMin + nIdx - (np + selfPos) : Nat) : F)]]) :=
      Heap.Extends.snoc _ _
    have hmotRef := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m776)
      (k := np + nMot + nMin + nIdx + 1) (i := np + nMot + nMin + nIdx - (np + selfPos))
      (by omega) (by omega)
    have hwithIdx := apply_indices_in_conclusion_tmExact (n := nIdx) (k := np + nMot + nMin + nIdx + 1)
      (by omega) (by omega) (by omega) nIdx 0 (Nat.zero_add _) hmotRef evAppConcl
    simp only [Nat.zero_add] at hwithIdx
    have hsnocB0 : Heap.Extends m888 (m888 ++ [.construct kexprEnum "BVar" [.field 0]]) :=
      Heap.Extends.snoc _ _
    have hb0 := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m888)
      (k := np + nMot + nMin + nIdx + 1) (i := 0) (by omega) (by omega)
    have hconcl := tmExact_app_snoc (hwithIdx.mono hsnocB0) hb0
    -- Heap extensions for `elimLevel` and the 4 `wrap_foralls` telescopes
    have ext516 : Heap.Extends m276 m516 :=
      evFlatAt.heap_extends.trans (evCi.heap_extends.trans (evInstS.heap_extends.trans
        (evPeelS.heap_extends.trans (evRevP.heap_extends.trans evColI.heap_extends))))
    have extH70 : Heap.Extends m2 m70 :=
      evLvls.heap_extends.trans (evInstP.heap_extends.trans ((Heap.Extends.snoc _ _).trans evColP.heap_extends))
    let m969' : Heap F :=
      ((m888 ++ [.construct kexprEnum "BVar" [.field 0]]) ++
        [.construct kexprEnum "App" [v887, .ptr (.enum kexprEnum) m888.length]]) ++
        [.construct kexprEnum "Forall"
          [v775, .ptr (.enum kexprEnum) (m888 ++ [Aiur.Value.construct kexprEnum "BVar" [.field 0]]).length, elimLevel]]
    have ext575_969 : Heap.Extends m575 m969' :=
      hsnocConst.trans (evMajArgs.heap_extends.trans (evMajIdx.heap_extends.trans
        (hsnocMot.trans (evAppConcl.heap_extends.trans (hsnocB0.trans
          ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))))))
    have extH969 : Heap.Extends m2 m969' :=
      extH70.trans (evMot.heap_extends.trans (evMin.heap_extends.trans
        (ext516.trans (evLiftI.heap_extends.trans ext575_969))))
    have ext776_925 : Heap.Extends m776
        ((m888 ++ [.construct kexprEnum "BVar" [.field 0]]) ++
          [.construct kexprEnum "App" [v887, .ptr (.enum kexprEnum) m888.length]]) :=
      hsnocMot.trans (evAppConcl.heap_extends.trans (hsnocB0.trans (Heap.Extends.snoc _ _)))
    -- Split on `self_is_aux = 1` vs `≠ 1`
    by_cases haux : x_self_is_aux = .field 1
    · have hwithA := hmajArgs.1 selfSps haux (by omega)
        (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext htm => htm.mono ext)
          (evLiftI.heap_extends.trans hsnocConst) (hselfSps haux))
      have hmajTy := build_major_indices_tmExact (n := nIdx) (k := np + nMot + nMin + nIdx)
        (by omega) (by omega) (by omega) nIdx 0 (Nat.zero_add _) hwithA evMajIdx
      simp only [Nat.zero_add, ← mkAppN_append] at hmajTy
      have hwithMaj := tmExact_forall_snoc (hmajTy.mono ext776_925) hconcl
        (hℓ.mono (extH70.trans (evMot.heap_extends.trans (evMin.heap_extends.trans
          (ext516.trans (evLiftI.heap_extends.trans (hsnocConst.trans
            (evMajArgs.heap_extends.trans (evMajIdx.heap_extends.trans ext776_925)))))))))
      have hwI := wrap_foralls_tmExact (hidxT.mono ext575_969)
        (by rw [List.length_mapIdx, hilen, show np + (nMot + nMin) + nIdx = np + nMot + nMin + nIdx by omega]; exact hwithMaj)
        (hℓ.mono extH969) evWrapI
      have hwMin := wrap_foralls_tmExact
        (hminT.mono (ext516.trans (evLiftI.heap_extends.trans (ext575_969.trans evWrapI.heap_extends))))
        (by rw [show np + nMot + nMin = np + (nMot + nMin) by omega]; exact hwI)
        (hℓ.mono (extH969.trans evWrapI.heap_extends)) evWrapMin
      have hwMot := wrap_foralls_tmExact
        (hmotT.mono (evMin.heap_extends.trans (ext516.trans (evLiftI.heap_extends.trans
          (ext575_969.trans (evWrapI.heap_extends.trans evWrapMin.heap_extends))))))
        (by rw [hmlen]; exact hwMin)
        (hℓ.mono (extH969.trans (evWrapI.heap_extends.trans evWrapMin.heap_extends))) evWrapMot
      have hwP := wrap_foralls_tmExact
        (hparamT.mono (evMot.heap_extends.trans (evMin.heap_extends.trans (ext516.trans
          (evLiftI.heap_extends.trans (ext575_969.trans
            (evWrapI.heap_extends.trans (evWrapMin.heap_extends.trans evWrapMot.heap_extends))))))))
        (by rw [Nat.zero_add, hplen]; exact hwMot)
        (hℓ.mono (extH969.trans (evWrapI.heap_extends.trans (evWrapMin.heap_extends.trans evWrapMot.heap_extends))))
        evWrapP
      exact ⟨paramDoms, motiveDoms, minorDoms, idxDomsRaw, _, x_self_is_aux,
        hP, hplen, hmlen, hilen, hselfLt, fun _ => rfl, fun hne => absurd haux hne, hwP⟩
    · have hwithA := hmajArgs.2 haux (by omega) (by omega)
      have hmajTy := build_major_indices_tmExact (n := nIdx) (k := np + nMot + nMin + nIdx)
        (by omega) (by omega) (by omega) nIdx 0 (Nat.zero_add _) hwithA evMajIdx
      simp only [Nat.zero_add, ← mkAppN_append] at hmajTy
      have hwithMaj := tmExact_forall_snoc (hmajTy.mono ext776_925) hconcl
        (hℓ.mono (extH70.trans (evMot.heap_extends.trans (evMin.heap_extends.trans
          (ext516.trans (evLiftI.heap_extends.trans (hsnocConst.trans
            (evMajArgs.heap_extends.trans (evMajIdx.heap_extends.trans ext776_925)))))))))
      have hwI := wrap_foralls_tmExact (hidxT.mono ext575_969)
        (by rw [List.length_mapIdx, hilen, show np + (nMot + nMin) + nIdx = np + nMot + nMin + nIdx by omega]; exact hwithMaj)
        (hℓ.mono extH969) evWrapI
      have hwMin := wrap_foralls_tmExact
        (hminT.mono (ext516.trans (evLiftI.heap_extends.trans (ext575_969.trans evWrapI.heap_extends))))
        (by rw [show np + nMot + nMin = np + (nMot + nMin) by omega]; exact hwI)
        (hℓ.mono (extH969.trans evWrapI.heap_extends)) evWrapMin
      have hwMot := wrap_foralls_tmExact
        (hmotT.mono (evMin.heap_extends.trans (ext516.trans (evLiftI.heap_extends.trans
          (ext575_969.trans (evWrapI.heap_extends.trans evWrapMin.heap_extends))))))
        (by rw [hmlen]; exact hwMin)
        (hℓ.mono (extH969.trans (evWrapI.heap_extends.trans evWrapMin.heap_extends))) evWrapMot
      have hwP := wrap_foralls_tmExact
        (hparamT.mono (evMot.heap_extends.trans (evMin.heap_extends.trans (ext516.trans
          (evLiftI.heap_extends.trans (ext575_969.trans
            (evWrapI.heap_extends.trans (evWrapMin.heap_extends.trans evWrapMot.heap_extends))))))))
        (by rw [Nat.zero_add, hplen]; exact hwMot)
        (hℓ.mono (extH969.trans (evWrapI.heap_extends.trans (evWrapMin.heap_extends.trans evWrapMot.heap_extends))))
        evWrapP
      exact ⟨paramDoms, motiveDoms, minorDoms, idxDomsRaw, _, x_self_is_aux,
        hP, hplen, hmlen, hilen, hselfLt, fun h1 => absurd h1 haux, fun _ => rfl, hwP⟩

/-- **Target 2a (`build_rec_type` ↔ `ClassGen.classGenRecTy`)**:
The heap term constructed by `KernelCheck::build_rec_type` is a `TmExact` representation of a
closed term `canonTerm` equal to `ClassGen.classGenRecTy g c` up to `Expr.resetMeta`. -/
theorem build_rec_type_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {g : ClassGen .anon} {c : Nat} {gTy : Expr .anon}
    {rc indTy indNlvls elimLevel univOffset flat flatOwn r : SV}
    {np nIdx selfPos : Nat} {ℓ_elim : KLevel}
    {entries : List (SV × SV × SV × SV)}
    {selfAddr : ByteAddr} {selfLvls : List KLevel} {selfSps : List KExpr}
    {h h' : Heap F} {cs : List (Call F)}
    [Core.Resolved (κ (ixAddr selfAddr))]
    (bd : Bounded cs)
    (hgTy : classGenRecTy g c = some gTy)
    (hpreDisp : ∀ b ∈ g.pre, b.2.display = default)
    (hnpEq : g.nP = np)
    (hmotSlot : (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = selfPos)
    (hselfName : κ (ixAddr selfAddr) = (g.cls.getD c default).ind)
    (hselfLvlsEq : selfLvls = (g.cls.getD c default).lvls)
    (hnIdxEq : nIdx = (g.cls.getD c default).nIdx)
    (hrepFlat : RepList
      Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
      h entries flat)
    (hℓ : RepKLevel h ℓ_elim elimLevel)
    (ev : ObsFn Obs.W "KernelCheck::build_rec_type"
      [rc, indTy, indNlvls, .field (np : F), .field (nIdx : F),
        elimLevel, univOffset, flat, flatOwn, .field (selfPos : F)] h r h' cs)
    (hparts : ∀ (m58 : Heap F) (primTy primNlvls : SV)
        v32 m33 cs43 v85 m96 cs104 m70 cs81 x_param_doms x_after_params
        v159 m160 cs170 v205 m206 cs216 v275 m276 cs286
        m298 cs308 x_self_addr x_self_is_aux x_self_spec_params x_self_occ_us
        m351 p358 cs364 w378 x_self_ind_ty x_self_own_params w379 w380 w381 w382 w383
        v424 m425 cs435 v454 m455 cs465 v532 m555 cs563 v515 m516 cs526,
      Heap.Extends h m58 →
      ObsFn Obs.W "KernelCheck::build_param_lvls_range" [univOffset, primNlvls, .field 0] m58 v32 m33 cs43 →
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [primTy, v32] m33 v85 m96 cs104 →
      ObsFn Obs.W "KernelCheck::collect_n_doms_whnf"
        [rc, v85, .field (np : F), .ptr (.enum kexprListEnum) m96.length]
        (m96 ++ [.construct kexprListEnum "Nil" []]) (.tuple [x_param_doms, x_after_params]) m70 cs81 →
      ObsFn Obs.W "KernelCheck::build_all_motives"
        [rc, flat, elimLevel, .field (np : F)] m70 v159 m160 cs170 →
      ObsFn Obs.W "KernelCheck::build_all_minors"
        [rc, flat, flatOwn, .field (np : F), .field (entries.length : F), .field (np : F), elimLevel]
        m160 v205 m206 cs216 →
      ObsFn Obs.W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [v205] m206 v275 m276 cs286 →
      ObsFn Obs.W "KernelCheck::flat_member_at" [flat, .field (selfPos : F)]
        m276 (.tuple [x_self_addr, x_self_is_aux, x_self_spec_params, x_self_occ_us]) m298 cs308 →
      ObsFn Obs.W "Ingress::get_ci" [x_self_addr] m298 p358 m351 cs364 →
      loadValue m351 p358 = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [w378, x_self_ind_ty, x_self_own_params, w379, w380, w381, w382, w383]) →
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [x_self_ind_ty, x_self_occ_us] m351 v424 m425 cs435 →
      ObsFn Obs.W "KernelCheck::peel_motive_params_subst"
        [v424, x_self_own_params, .field (np : F), x_self_is_aux, x_self_spec_params, .field 0]
        m425 v454 m455 cs465 →
      ObsFn Obs.W Obs.Names.«Lists::reverse<&KernelTypes::KExprNode>» [x_param_doms] m455 v532 m555 cs563 →
      ObsFn Obs.W "KernelCheck::collect_index_doms" [rc, v454, .field (nIdx : F), v532] m555 v515 m516 cs526 →
      ∃ (paramDoms motiveDoms minorDoms idxDomsRaw : List KExpr),
        paramDoms.length = np ∧
        motiveDoms.length = entries.length ∧
        idxDomsRaw.length = nIdx ∧
        np + entries.length + minorDoms.length + nIdx + 1 < 4294967296 ∧
        selfPos < entries.length + minorDoms.length ∧
        RepTele κ Γ m70 0 paramDoms x_param_doms ∧
        RepTele κ Γ m160 np motiveDoms v159 ∧
        RepTele κ Γ m206 (np + entries.length) minorDoms v205 ∧
        RepTele κ Γ m516 np idxDomsRaw v515 ∧
        AddressRef m516 selfAddr x_self_addr ∧
        RepKLevelList m516 selfLvls x_self_occ_us ∧
        (x_self_is_aux = .field 1 →
          RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p)
            m516 selfSps x_self_spec_params) ∧
        -- Semantic agreement of prefix, index domains, and major args with `ClassGen`
        (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1).map Expr.resetMeta =
          (paramDoms ++ motiveDoms ++ minorDoms).map Expr.resetMeta ∧
        (∀ ifs maj, g.major c g.pre.length = some (ifs, maj) →
          (ifs.mapIdx fun j fv => abstractPrefix (g.pre.length + j) 0 fv.fvarTypeD).map Expr.resetMeta =
            (idxDomsRaw.mapIdx fun j dom => dom.liftLooseBVars (entries.length + minorDoms.length) j).map Expr.resetMeta) ∧
        (x_self_is_aux = .field 1 →
          ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + nIdx) 0)).map Expr.resetMeta =
            (selfSps.map fun sp => sp.liftLooseBVars (entries.length + minorDoms.length + nIdx) 0).map Expr.resetMeta) ∧
        (x_self_is_aux ≠ .field 1 →
          ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + nIdx) 0)).map Expr.resetMeta =
            ((List.range np).map fun j =>
              (Expr.bvar (np + entries.length + minorDoms.length + nIdx - 1 - j) : Expr .anon)).map Expr.resetMeta)) :
    ∃ canonTerm : KExpr,
      Decl.TmExact κ 0 Γ h' 0 canonTerm r ∧
      gTy.resetMeta = canonTerm.resetMeta := by
  have hrun : ∀ {m58 : Heap F} {primTy primNlvls : SV} {csF : List (Call F)},
      Heap.Extends h m58 →
      Bounded csF →
      ObsFn Obs.W "KernelCheck::build_rec_type_from"
        [rc, primTy, primNlvls, indTy, indNlvls, .field (np : F), .field (nIdx : F),
          elimLevel, univOffset, flat, flatOwn, .field (selfPos : F)] m58 r h' csF →
      ∃ canonTerm : KExpr,
        Decl.TmExact κ 0 Γ h' 0 canonTerm r ∧
        gTy.resetMeta = canonTerm.resetMeta := by
    intro m58 primTy primNlvls csF ext58 bdF evF
    obtain ⟨paramDoms, motiveDoms, minorDoms, idxDomsRaw, selfArgs, selfIsAux,
        hP, hplen, hmlen, hilen, hselfLt, haux1, haux0, htm⟩ :=
      build_rec_type_from_tmExact (selfAddr := selfAddr) (selfLvls := selfLvls) (selfSps := selfSps)
        (P := fun paramDoms motiveDoms minorDoms idxDomsRaw x_self_is_aux =>
          (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1).map Expr.resetMeta =
            (paramDoms ++ motiveDoms ++ minorDoms).map Expr.resetMeta ∧
          (∀ ifs maj, g.major c g.pre.length = some (ifs, maj) →
            (ifs.mapIdx fun j fv => abstractPrefix (g.pre.length + j) 0 fv.fvarTypeD).map Expr.resetMeta =
              (idxDomsRaw.mapIdx fun j dom => dom.liftLooseBVars (entries.length + minorDoms.length) j).map Expr.resetMeta) ∧
          (x_self_is_aux = .field 1 →
            ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + nIdx) 0)).map Expr.resetMeta =
              (selfSps.map fun sp => sp.liftLooseBVars (entries.length + minorDoms.length + nIdx) 0).map Expr.resetMeta) ∧
          (x_self_is_aux ≠ .field 1 →
            ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + nIdx) 0)).map Expr.resetMeta =
              ((List.range np).map fun j =>
                (Expr.bvar (np + entries.length + minorDoms.length + nIdx - 1 - j) : Expr .anon)).map Expr.resetMeta))
        bdF
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext58 hrepFlat)
        (hℓ.mono ext58) evF
        (fun v32 m33 cs43 v85 m96 cs104 m70 cs81 x_param_doms x_after_params
            v159 m160 cs170 v205 m206 cs216 v275 m276 cs286 m298 cs308
            x_self_addr x_self_is_aux x_self_spec_params x_self_occ_us
            m351 p358 cs364 w378 x_self_ind_ty x_self_own_params w379 w380 w381 w382 w383
            v424 m425 cs435 v454 m455 cs465 v532 m555 cs563 v515 m516 cs526
            e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 =>
          hparts m58 primTy primNlvls v32 m33 cs43 v85 m96 cs104 m70 cs81 x_param_doms x_after_params
            v159 m160 cs170 v205 m206 cs216 v275 m276 cs286 m298 cs308
            x_self_addr x_self_is_aux x_self_spec_params x_self_occ_us
            m351 p358 cs364 w378 x_self_ind_ty x_self_own_params w379 w380 w381 w382 w383
            v424 m425 cs435 v454 m455 cs465 v532 m555 cs563 v515 m516 cs526
            ext58 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13)
    obtain ⟨hpreRm, hidxRm, hds1, hds0⟩ := hP
    have hpreLenEq : g.pre.length = np + entries.length + minorDoms.length := by
      have hlen := congrArg List.length hpreRm
      simp only [List.length_map, List.length_mapIdx, List.length_append, hplen, hmlen] at hlen
      exact hlen
    have hmotLt : g.nP + selfPos < g.pre.length := by omega
    obtain ⟨ifs, maj, hmaj, _, hgTyEq⟩ :=
      classGenRecTy_resetMeta_eq (bm := Core.bmeta ℓ_elim) rfl hpreDisp hmotSlot hmotLt hgTy
    refine ⟨_, htm, ?_⟩
    rw [hgTyEq]
    have hpreWrap :
        (wrapForalls
          (wrapForalls
            (.forallE
              (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
                ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + (g.cls.getD c default).nIdx) 0) ++
                  (List.range (g.cls.getD c default).nIdx).map fun j => .bvar ((g.cls.getD c default).nIdx - 1 - j)))
              (Expr.mkAppN (.bvar (g.pre.length + (g.cls.getD c default).nIdx - (g.nP + selfPos)))
                ((List.range (g.cls.getD c default).nIdx).map (fun j => .bvar ((g.cls.getD c default).nIdx - j)) ++ [.bvar 0]))
              (Core.bmeta ℓ_elim))
            (ifs.mapIdx fun j fv => abstractPrefix (g.pre.length + j) 0 fv.fvarTypeD) (Core.bmeta ℓ_elim))
          (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1) (Core.bmeta ℓ_elim)).resetMeta =
        (wrapForalls
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (.forallE
                  (Expr.mkAppN (.const (κ (ixAddr selfAddr)) selfLvls)
                    (selfArgs ++ (List.range nIdx).map fun j => .bvar (nIdx - 1 - j)))
                  (.app
                    (Expr.mkAppN (.bvar (np + entries.length + minorDoms.length + nIdx - (np + selfPos)))
                      ((List.range nIdx).map fun j => .bvar (nIdx - j)))
                    (.bvar 0))
                  (Core.bmeta ℓ_elim))
                (idxDomsRaw.mapIdx fun j dom => dom.liftLooseBVars (entries.length + minorDoms.length) j)
                (Core.bmeta ℓ_elim))
              minorDoms (Core.bmeta ℓ_elim))
            motiveDoms (Core.bmeta ℓ_elim))
          paramDoms (Core.bmeta ℓ_elim)).resetMeta := by
      rw [← wrapForalls_append (ds₁ := paramDoms), ← wrapForalls_append (ds₁ := paramDoms ++ motiveDoms)]
      apply wrapForalls_resetMeta_congr rfl hpreRm
      apply wrapForalls_resetMeta_congr rfl (hidxRm ifs maj hmaj)
      rw [← hnIdxEq, hpreLenEq, hnpEq, ← hselfName, ← hselfLvlsEq]
      simp only [Expr.resetMeta, Expr.forallE.injEq, and_true]
      constructor
      · apply mkAppN_resetMeta_congr rfl
        rw [List.map_append, List.map_append]
        congr 1
        by_cases haux : selfIsAux = .field 1
        · rw [haux1 haux, ← hpreLenEq]; exact hds1 haux
        · rw [haux0 haux]; simpa [← hpreLenEq] using hds0 haux
      · rw [mkAppN_append, Expr.mkAppN, Expr.mkAppN]; rfl
    exact hpreWrap
  match Obs.«KernelCheck::build_rec_type».obs ev with
  | .Induct _ _ _ _ _ _ m58 _ _ _ _ _ _ _ _ _ _ cs138 evFlat0 evCi0 _ evF hcalls =>
    exact hrun (evFlat0.heap_extends.trans evCi0.heap_extends)
      (RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])) evF
  | .other _ _ _ _ _ _ _ m58 _ _ cs245 evFlat0 evCi0 _ _ evF hcalls =>
    exact hrun (evFlat0.heap_extends.trans evCi0.heap_extends)
      (RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])) evF

/-- **Target 2b (`build_rec_type` + `kexpr_struct_eq` ⇒ `gTy.resetMeta = dTy.resetMeta`)**:
Composes `build_rec_type_eq_classGen` with `recTy_eq_of_canonical_struct_eq` from
`RecsGeneratorEq.lean` to close the recursor-type equality against the stored declaration `dTy`. -/
theorem build_rec_type_struct_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {g : ClassGen .anon} {c : Nat} {gTy dTy : Expr .anon}
    {rc indTy indNlvls elimLevel univOffset flat flatOwn canonTyV tyV : SV}
    {np nIdx selfPos : Nat} {ℓ_elim : KLevel}
    {entries : List (SV × SV × SV × SV)}
    {selfAddr : ByteAddr} {selfLvls : List KLevel} {selfSps : List KExpr}
    {h h' mEq : Heap F} {cs csEq : List (Call F)}
    [Core.Resolved (κ (ixAddr selfAddr))]
    (bd : Bounded cs)
    (hgTy : classGenRecTy g c = some gTy)
    (hpreDisp : ∀ b ∈ g.pre, b.2.display = default)
    (hnpEq : g.nP = np)
    (hmotSlot : (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = selfPos)
    (hselfName : κ (ixAddr selfAddr) = (g.cls.getD c default).ind)
    (hselfLvlsEq : selfLvls = (g.cls.getD c default).lvls)
    (hnIdxEq : nIdx = (g.cls.getD c default).nIdx)
    (hrepFlat : RepList
      Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      (fun _ (e : SV × SV × SV × SV) v => v = .tuple [e.1, e.2.1, e.2.2.1, e.2.2.2])
      h entries flat)
    (hℓ : RepKLevel h ℓ_elim elimLevel)
    (evBuild : ObsFn Obs.W "KernelCheck::build_rec_type"
      [rc, indTy, indNlvls, .field (np : F), .field (nIdx : F),
        elimLevel, univOffset, flat, flatOwn, .field (selfPos : F)] h canonTyV h' cs)
    (hparts : ∀ (m58 : Heap F) (primTy primNlvls : SV)
        v32 m33 cs43 v85 m96 cs104 m70 cs81 x_param_doms x_after_params
        v159 m160 cs170 v205 m206 cs216 v275 m276 cs286
        m298 cs308 x_self_addr x_self_is_aux x_self_spec_params x_self_occ_us
        m351 p358 cs364 w378 x_self_ind_ty x_self_own_params w379 w380 w381 w382 w383
        v424 m425 cs435 v454 m455 cs465 v532 m555 cs563 v515 m516 cs526,
      Heap.Extends h m58 →
      ObsFn Obs.W "KernelCheck::build_param_lvls_range" [univOffset, primNlvls, .field 0] m58 v32 m33 cs43 →
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [primTy, v32] m33 v85 m96 cs104 →
      ObsFn Obs.W "KernelCheck::collect_n_doms_whnf"
        [rc, v85, .field (np : F), .ptr (.enum kexprListEnum) m96.length]
        (m96 ++ [.construct kexprListEnum "Nil" []]) (.tuple [x_param_doms, x_after_params]) m70 cs81 →
      ObsFn Obs.W "KernelCheck::build_all_motives"
        [rc, flat, elimLevel, .field (np : F)] m70 v159 m160 cs170 →
      ObsFn Obs.W "KernelCheck::build_all_minors"
        [rc, flat, flatOwn, .field (np : F), .field (entries.length : F), .field (np : F), elimLevel]
        m160 v205 m206 cs216 →
      ObsFn Obs.W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [v205] m206 v275 m276 cs286 →
      ObsFn Obs.W "KernelCheck::flat_member_at" [flat, .field (selfPos : F)]
        m276 (.tuple [x_self_addr, x_self_is_aux, x_self_spec_params, x_self_occ_us]) m298 cs308 →
      ObsFn Obs.W "Ingress::get_ci" [x_self_addr] m298 p358 m351 cs364 →
      loadValue m351 p358 = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [w378, x_self_ind_ty, x_self_own_params, w379, w380, w381, w382, w383]) →
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [x_self_ind_ty, x_self_occ_us] m351 v424 m425 cs435 →
      ObsFn Obs.W "KernelCheck::peel_motive_params_subst"
        [v424, x_self_own_params, .field (np : F), x_self_is_aux, x_self_spec_params, .field 0]
        m425 v454 m455 cs465 →
      ObsFn Obs.W Obs.Names.«Lists::reverse<&KernelTypes::KExprNode>» [x_param_doms] m455 v532 m555 cs563 →
      ObsFn Obs.W "KernelCheck::collect_index_doms" [rc, v454, .field (nIdx : F), v532] m555 v515 m516 cs526 →
      ∃ (paramDoms motiveDoms minorDoms idxDomsRaw : List KExpr),
        paramDoms.length = np ∧
        motiveDoms.length = entries.length ∧
        idxDomsRaw.length = nIdx ∧
        np + entries.length + minorDoms.length + nIdx + 1 < 4294967296 ∧
        selfPos < entries.length + minorDoms.length ∧
        RepTele κ Γ m70 0 paramDoms x_param_doms ∧
        RepTele κ Γ m160 np motiveDoms v159 ∧
        RepTele κ Γ m206 (np + entries.length) minorDoms v205 ∧
        RepTele κ Γ m516 np idxDomsRaw v515 ∧
        AddressRef m516 selfAddr x_self_addr ∧
        RepKLevelList m516 selfLvls x_self_occ_us ∧
        (x_self_is_aux = .field 1 →
          RepList kexprListEnum (fun h' E p => Decl.TmExact κ 0 Γ h' np E p)
            m516 selfSps x_self_spec_params) ∧
        (g.pre.mapIdx fun j b => abstractPrefix j 0 b.1).map Expr.resetMeta =
          (paramDoms ++ motiveDoms ++ minorDoms).map Expr.resetMeta ∧
        (∀ ifs maj, g.major c g.pre.length = some (ifs, maj) →
          (ifs.mapIdx fun j fv => abstractPrefix (g.pre.length + j) 0 fv.fvarTypeD).map Expr.resetMeta =
            (idxDomsRaw.mapIdx fun j dom => dom.liftLooseBVars (entries.length + minorDoms.length) j).map Expr.resetMeta) ∧
        (x_self_is_aux = .field 1 →
          ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + nIdx) 0)).map Expr.resetMeta =
            (selfSps.map fun sp => sp.liftLooseBVars (entries.length + minorDoms.length + nIdx) 0).map Expr.resetMeta) ∧
        (x_self_is_aux ≠ .field 1 →
          ((g.cls.getD c default).ds.map (abstractPrefix (g.pre.length + nIdx) 0)).map Expr.resetMeta =
            ((List.range np).map fun j =>
              (Expr.bvar (np + entries.length + minorDoms.length + nIdx - 1 - j) : Expr .anon)).map Expr.resetMeta))
    (hD : Decl.TmExact κ 0 Γ h' 0 dTy tyV)
    (evEq : ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, tyV] h' (.field 1) mEq csEq) :
    gTy.resetMeta = dTy.resetMeta := by
  obtain ⟨canonTerm, hCan, hGen⟩ :=
    build_rec_type_eq_classGen bd hgTy hpreDisp hnpEq hmotSlot hselfName hselfLvlsEq hnIdxEq
      hrepFlat hℓ evBuild hparts
  exact (recTy_eq_of_canonical_struct_eq hCan hD evEq hGen).2

/-! ## Section 5: Target 3 — `apply_ihs_full` & `build_rule_rhs` ↔ `ClassGen.classGenRule` -/

/-- `KernelCheck::apply_ihs_full` applies one recursive-call lambda IH per entry in `rec_indices`
to `head` at depth `bodyDepth = np + nMot + nMin + nf`. -/
theorem apply_ihs_full_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {recMemIdxs flatOwnParams : List Nat} {normDoms : List KExpr}
    {peerRecAddrs : List ByteAddr} {rlvls : List KLevel} {ℓ_elim : KLevel}
    {np nMot nMin nf : Nat}
    {pRecMem pNormDoms pPeerRecs pFlatOwn pRecLvls pelim : SV}
    (hresPeers : ∀ a ∈ peerRecAddrs, Core.Resolved (κ (ixAddr a)))
    (hrecMemBnd : recMemIdxs.length < 18446744069414584321)
    (hflatLenBnd : flatOwnParams.length < 18446744069414584321)
    (hflatBnd : ∀ p ∈ flatOwnParams, p < 18446744069414584321)
    (hdepthBnd : np + nMot + nMin + nf < 4294967296)
    (hteleBnd : ∀ (fidx : Nat) (d : KExpr), normDoms[fidx]? = some d →
      ∀ bs leaf,
        ((d.liftLooseBVars (nf - fidx) 0).liftLooseBVars (nMot + nMin) nf).stripPis bs.length =
          some (bs, leaf) →
        bs.length < 72057594037927936) :
    ∀ (recIdxs : List Nat) (k : Nat) {H : KExpr} {pHead pRecIdxs r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      k + recIdxs.length = recMemIdxs.length →
      (∀ fidx ∈ recIdxs, fidx < nf) →
      (∀ m ∈ recMemIdxs, m < flatOwnParams.length) →
      (∀ m ∈ recMemIdxs, m < peerRecAddrs.length) →
      Decl.TmExact κ 0 Γ h (np + nMot + nMin + nf) H pHead →
      RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
        h recIdxs pRecIdxs →
      RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
        h recMemIdxs pRecMem →
      RepTele κ Γ h np normDoms pNormDoms →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>»
        (fun h' (a : Option ByteAddr) p => ∀ ba, a = some ba → AddressRef h' ba p)
        h (peerRecAddrs.map some) pPeerRecs →
      RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
        h flatOwnParams pFlatOwn →
      RepKLevelList h rlvls pRecLvls →
      RepKLevel h ℓ_elim pelim →
      ObsFn Obs.W "KernelCheck::apply_ihs_full"
        [pHead, pRecIdxs, pRecMem, pNormDoms, pPeerRecs, pFlatOwn,
          .field (np : F), .field (nMot : F), .field (nMin : F), .field (nf : F),
          pRecLvls, .field (k : F), pelim] h r h' cs →
      ∃ ihTerms : List KExpr,
        ihTerms.length = recIdxs.length ∧
        Decl.TmExact κ 0 Γ h' (np + nMot + nMin + nf) (Expr.mkAppN H ihTerms) r ∧
        ∀ (l : Nat) (ih : KExpr), ihTerms[l]? = some ih →
          ∃ fidx memIdx recAddr nOwn dom bs leaf,
            recIdxs[l]? = some fidx ∧
            recMemIdxs[k + l]? = some memIdx ∧
            peerRecAddrs[memIdx]? = some recAddr ∧
            flatOwnParams[memIdx]? = some nOwn ∧
            normDoms[fidx]? = some dom ∧
            ((dom.liftLooseBVars (nf - fidx) 0).liftLooseBVars (nMot + nMin) nf).stripPis bs.length =
              some (bs, leaf) ∧
            (∀ t b bm, leaf ≠ .forallE t b bm) ∧
            let rP := np + nMot + nMin
            let innerDepth := rP + nf + bs.length
            ih = wrapLams
              (.app
                (Expr.mkAppN (.const (κ (ixAddr recAddr)) rlvls)
                  (((List.range rP).map fun j => .bvar (innerDepth - 1 - j)) ++
                    leaf.getAppArgs.drop nOwn))
                (Expr.mkAppN (.bvar ((nf - 1 - fidx) + bs.length))
                  ((List.range bs.length).map fun j => .bvar (bs.length - 1 - j))))
              (bs.map Prod.fst) (Core.bmeta ℓ_elim)
  | [], k, H, pHead, pRecIdxs, r, h, h', cs, _, _, _, _, _, hH, hrepR, _, _, _, _, _, _, ev => by
    match Obs.«KernelCheck::apply_ihs_full».obs ev with
    | .Nil _ hr hh _ =>
      subst hr hh
      exact ⟨[], rfl, by simpa [Expr.mkAppN] using hH, fun _ _ hget => by simp at hget⟩
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrepR ld; cases hnil
  | fidx :: rest, k, H, pHead, pRecIdxs, r, h, h', cs, bd, hkLen, hfidxLt, hmemOwnLt, hmemPeerLt,
      hH, hrepR, hrepM, hnormTele, hrepPeers, hrepOwn, hrlvls, hℓ, ev => by
    match Obs.«KernelCheck::apply_ihs_full».obs ev with
    | .Nil ld _ _ _ => cases Lib.rep_nil_of_load hrepR ld
    | .Cons (x_field_idx := x_fidx) (x_rest := x_rest)
        (v41 := v41) (m42 := m42)
        (v78 := v78) (m79 := m79) (m110 := m110)
        (v121 := v121) (m122 := m122)
        (v158 := v158) (x166 := x166) (x174 := x174)
        (v194 := v194) (m195 := m195)
        (v224 := v224) (m225 := m225) (cs235 := cs235) (v239 := v239)
        (v270 := v270) (m271 := m271) (cs281 := cs281) (v285 := v285)
        (m318 := m318) (x_forall_doms := x_fdoms) (x_inner_body := x_ibody)
        (v356 := v356) (m357 := m357) (v378 := v378) (m397 := m397)
        (v427 := v427) (m428 := m428) (v443 := v443)
        (v480 := v480) (m481 := m481) (v496 := v496) (x518 := x518)
        (v542 := v542) (m543 := m543) (v558 := v558) (x580 := x580) (x588 := x588)
        (m614 := m614) (x__dh := x__dh) (x_dargs := x_dargs)
        (v652 := v652) (m653 := m653) (v682 := v682) (m683 := m683)
        (v712 := v712) (x720 := x720) (x728 := x728) (m748 := m748)
        (v770 := v770) (m771 := m771) (m808 := m808)
        (v838 := v838) (m839 := m839) (m877 := m877) (cs910 := cs910) (v924 := v924)
        (ld12 := ld) (ev54 := evMem) (hm118 := hm110) (ev91 := evPeer) (ev134 := evOwn)
        (op189 := opD1) (op181 := opD2) (op173 := opD3) (ev207 := evLook)
        (op261 := opSubF) (ev237 := evLift1) (op307 := opAddMM) (ev283 := evLift2)
        (ev331 := evPeel) (ev369 := evLenX) (op393 := opID) (hm407 := hm397)
        (op472 := opPTop) (ev440 := evAppP)
        (op533 := opMot1) (op525 := opMot2) (ev493 := evAppMot)
        (op603 := opMin1) (op595 := opMin2) (op587 := opMin3) (ev555 := evAppMin)
        (ev_dbxiljsh := evSpine) (ev665 := evDrop) (ev695 := evAppSp)
        (op743 := opF1) (op735 := opF2) (op727 := opF3) (hm758 := hm748)
        (ev783 := evAppXs) (hm818 := hm808) (ev851 := evWrap) (hm887 := hm877)
        (op1016 := opIncK) (ev912 := evRec) (hc1025 := hcalls) .. =>
      subst hm110 hm397 hm748 hm808 hm877
      obtain ⟨_, _, hcons, hfEq, hrestR⟩ := Lib.rep_cons_of_load hrepR ld
      injection hcons with hhd htl; subst hhd htl; subst hfEq
      have hfidx0 : fidx < nf := hfidxLt fidx (List.mem_cons_self ..)
      have hkLt : k < recMemIdxs.length := by simp at hkLen; omega
      have hkVal : ZMod.val (k : F) = k :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      -- 1. `Lists::lookup_or_default(rec_member_idxs, k, 0)` -> `memIdx`
      have hrepM' := hrepM
      rw [← Obs.Names.«Lists::Node<Field>».symbol] at hrepM'
      rw [← Obs.Names.«Lists::lookup_or_default<Field>».symbol] at evMem
      obtain ⟨heq42, hmemCase⟩ := Lib.Lists.lookup_or_default_spec (t := fieldTyG) evMem hrepM'
      subst heq42
      rw [hkVal] at hmemCase
      obtain ⟨memIdx, hmemGet, rfl⟩ : ∃ memIdx, recMemIdxs[k]? = some memIdx ∧ v41 = .field (memIdx : F) := by
        rcases hmemCase with ⟨m', hm', hv⟩ | ⟨hkeq, _⟩
        · exact ⟨m', hm', hv⟩
        · omega
      have hmemOwn : memIdx < flatOwnParams.length := hmemOwnLt memIdx (List.mem_of_getElem? hmemGet)
      have hmemPeer : memIdx < peerRecAddrs.length := hmemPeerLt memIdx (List.mem_of_getElem? hmemGet)
      have hmemVal : ZMod.val (memIdx : F) = memIdx :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      -- 2. `Lists::lookup_or_default(peer_recs, memIdx, [0;32])` -> `recAddr`
      have hsnocZero : Heap.Extends m42 (m42 ++ [.tuple (List.replicate 32 (.field 0))]) :=
        Heap.Extends.snoc _ _
      have hrepPeers' := repList_heapMono₂
        (R := fun h' (a : Option ByteAddr) p => ∀ ba, a = some ba → AddressRef h' ba p)
        _ (fun {_ _} _ _ ext hA ba hba => Bytes.repAddressRef_heapMono₂ addrTy ext (hA ba hba))
        hsnocZero hrepPeers
      rw [← Obs.Names.«Lists::Node<&[Field; 32]>».symbol] at hrepPeers'
      rw [← Obs.Names.«Lists::lookup_or_default<&[Field; 32]>».symbol] at evPeer
      obtain ⟨heq79, hpeerCase⟩ := Lib.Lists.lookup_or_default_spec (t := addrTyG) evPeer hrepPeers'
      subst heq79
      rw [hmemVal] at hpeerCase
      obtain ⟨recAddr, hrecAddrGet⟩ : ∃ a, peerRecAddrs[memIdx]? = some a :=
        ⟨peerRecAddrs[memIdx]'hmemPeer, List.getElem?_eq_getElem hmemPeer⟩
      have hrecAddrRef : AddressRef (m42 ++ [.tuple (List.replicate 32 (.field 0))]) recAddr v78 := by
        rcases hpeerCase with ⟨x, hx, hA⟩ | ⟨heqLen, _⟩
        · rw [List.getElem?_map, hrecAddrGet] at hx
          injection hx with hx; subst hx
          exact hA recAddr rfl
        · simp at heqLen; omega
      have : Core.Resolved (κ (ixAddr recAddr)) := hresPeers recAddr (List.mem_of_getElem? hrecAddrGet)
      -- 3. `Lists::lookup_or_default(flat_own_params, memIdx, 0)` -> `nOwn`
      have hrepOwn' := repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) hsnocZero hrepOwn
      rw [← Obs.Names.«Lists::Node<Field>».symbol] at hrepOwn'
      rw [← Obs.Names.«Lists::lookup_or_default<Field>».symbol] at evOwn
      obtain ⟨heq122, hownCase⟩ := Lib.Lists.lookup_or_default_spec (t := fieldTyG) evOwn hrepOwn'
      subst heq122
      rw [hmemVal] at hownCase
      obtain ⟨nOwn, hownGet, rfl⟩ : ∃ n, flatOwnParams[memIdx]? = some n ∧ v121 = .field (n : F) := by
        rcases hownCase with ⟨n', hn', hv⟩ | ⟨heqLen, _⟩
        · exact ⟨n', hn', hv⟩
        · omega
      have hnOwnBnd : nOwn < 18446744069414584321 := hflatBnd nOwn (List.mem_of_getElem? hownGet)
      -- 4. `body_depth = np + nMot + nMin + nf`
      have hd1 := Decl.evalBinOp_add_nat np nMot opD1; subst hd1
      have hd2 := Decl.evalBinOp_add_nat (np + nMot) nMin opD2; subst hd2
      have hd3 := Decl.evalBinOp_add_nat (np + nMot + nMin) nf opD3; subst hd3
      -- 5. `Lists::lookup(norm_doms, fidx)` -> `dom` at depth `np + fidx`
      have hnormRL := (hnormTele.mono hsnocZero).toRepList
      change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hnormRL
      rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hnormRL
      rw [← Obs.Names.«Lists::lookup<&KernelTypes::KExprNode>».symbol] at evLook
      have hfidxVal : ZMod.val (fidx : F) = fidx :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      obtain ⟨⟨⟨dIdx, dom0⟩, hlookGet, hdomTm⟩, heq195⟩ :=
        Lib.Lists.lookup_spec (t := kexprTyG) evLook hnormRL
      subst heq195
      rw [hfidxVal, List.getElem?_mapIdx] at hlookGet
      cases hnormAt : normDoms[fidx]? with
      | none => rw [hnormAt] at hlookGet; cases hlookGet
      | some dom =>
        rw [hnormAt] at hlookGet
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlookGet
        obtain ⟨rfl, rfl⟩ := hlookGet
        -- 6. Two `expr_lift` calls
        have hsubF := Decl.evalBinOp_sub_nat (by omega : fidx ≤ nf) opSubF; subst hsubF
        have bdL1 : Bounded cs235 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        have hdomS1 := expr_lift_tmExact (shift := nf - fidx) (cut := 0) bdL1 (by omega) (by decide)
          hdomTm evLift1
        rw [show np + fidx + (nf - fidx) = np + nf by omega] at hdomS1
        have haddMM := Decl.evalBinOp_add_nat nMot nMin opAddMM; subst haddMM
        have bdL2 : Bounded cs281 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        have hdomLifted := expr_lift_tmExact (shift := nMot + nMin) (cut := nf) bdL2 (by omega) (by omega)
          hdomS1 evLift2
        rw [show np + nf + (nMot + nMin) = np + nMot + nMin + nf by omega] at hdomLifted
        -- 7. `peel_leading_foralls(dom_lifted)` & `Lists::length(forall_doms)` -> `bs.length`
        obtain ⟨_, _, bs, leaf, htuP, hstP, hnfP, hdomsTele, hleafTm⟩ :=
          peel_leading_foralls_tmExact hinst hdomLifted evPeel
        injection htuP with htuP; simp only [List.cons.injEq, and_true] at htuP
        obtain ⟨rfl, rfl⟩ := htuP
        have hbsBnd : bs.length < 72057594037927936 := hteleBnd fidx dom hnormAt bs leaf hstP
        have hdomsRL := hdomsTele.toRepList
        change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hdomsRL
        rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hdomsRL
        rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at evLenX
        obtain ⟨hlenX, heq357⟩ := Lib.Lists.length_spec (t := kexprTyG) evLenX hdomsRL
        simp only [List.length_mapIdx, List.length_map] at hlenX
        subst hlenX heq357
        have hidEq := Decl.evalBinOp_add_nat (np + nMot + nMin + nf) bs.length opID; subst hidEq
        set rP := np + nMot + nMin
        set innerDepth := rP + nf + bs.length
        -- 8. `Const(target_rec, rec_lvls_list)` + params + motives + minors
        have ext357 : Heap.Extends (m42 ++ [.tuple (List.replicate 32 (.field 0))]) m357 :=
          evLift1.heap_extends.trans (evLift2.heap_extends.trans evPeel.heap_extends)
        have hsnocRec : Heap.Extends m357 (m357 ++ [.construct kexprEnum "Const" [v78, pRecLvls]]) :=
          Heap.Extends.snoc _ _
        have hrecConst : Decl.TmExact κ 0 Γ (m357 ++ [.construct kexprEnum "Const" [v78, pRecLvls]])
            innerDepth (.const (κ (ixAddr recAddr)) rlvls) (.ptr (.enum kexprEnum) m357.length) :=
          .const (by simp)
            (Bytes.repAddressRef_heapMono₂ addrTy (ext357.trans hsnocRec) hrecAddrRef)
            (hrlvls.mono (hsnocZero.trans (ext357.trans hsnocRec)))
        have hpTop := Decl.evalBinOp_sub_nat (by omega : 1 ≤ innerDepth) opPTop; subst hpTop
        have hwithP := build_apply_bvars_decreasing_tmExact (n := np) (start := innerDepth - 1) (k := innerDepth)
          (by omega) (by omega) (by omega) np 0 (Nat.zero_add _) (by omega) hrecConst evAppP
        simp only [Nat.zero_add] at hwithP
        have hmot1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ innerDepth) opMot1; subst hmot1
        have hmot2 := Decl.evalBinOp_sub_nat (by omega : np ≤ innerDepth - 1) opMot2; subst hmot2
        have hwithMot := build_motive_apps_tmExact (n := nMot) (start := innerDepth - 1 - np) (k := innerDepth)
          (by omega) (by omega) (by omega) nMot 0 (Nat.zero_add _) (by omega) hwithP evAppMot
        simp only [Nat.zero_add] at hwithMot
        have hmin1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ innerDepth) opMin1; subst hmin1
        have hmin2 := Decl.evalBinOp_sub_nat (by omega : np ≤ innerDepth - 1) opMin2; subst hmin2
        have hmin3 := Decl.evalBinOp_sub_nat (by omega : nMot ≤ innerDepth - 1 - np) opMin3; subst hmin3
        have hwithMin := build_minor_apps_tmExact (n := nMin) (start := innerDepth - 1 - np - nMot) (k := innerDepth)
          (by omega) (by omega) (by omega) nMin 0 (Nat.zero_add _) (by omega) hwithMot evAppMin
        simp only [Nat.zero_add, ← mkAppN_append] at hwithMin
        have hpvarsEq :
            (((List.range np).map fun t => (Expr.bvar (innerDepth - 1 - t) : KExpr)) ++
              ((List.range nMot).map fun t => .bvar (innerDepth - 1 - np - t))) ++
              ((List.range nMin).map fun t => .bvar (innerDepth - 1 - np - nMot - t)) =
            (List.range rP).map fun j => .bvar (innerDepth - 1 - j) := by
          apply List.ext_getElem (by simp [rP]; omega)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range]
          by_cases h1 : j < np
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp
          · by_cases h2 : j < np + nMot
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
              congr 1; omega
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
              congr 1; omega
        rw [hpvarsEq] at hwithMin
        -- 9. `collect_spine_zeta(inner_body)` & `Lists::drop(dargs, nOwn)` & `apply_spine_expr`
        have ext543 : Heap.Extends m357 m543 :=
          hsnocRec.trans (evAppP.heap_extends.trans (evAppMot.heap_extends.trans evAppMin.heap_extends))
        obtain ⟨_, _, _, htuS, _, hargsRep, _⟩ :=
          collect_spine_zeta_tmExact hinst (hleafTm.mono ext543) evSpine
        injection htuS with htuS; simp only [List.cons.injEq, and_true] at htuS
        obtain ⟨rfl, rfl⟩ := htuS
        change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hargsRep
        rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hargsRep
        rw [← Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol] at evDrop
        have hownVal : ZMod.val (nOwn : F) = nOwn :=
          ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
        obtain ⟨_, hdropRep, heq653⟩ := Lib.Lists.drop_spec (t := kexprTyG) nOwn hownVal evDrop hargsRep
        subst heq653
        rw [hownVal, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hdropRep
        have hwithIdx := apply_spine_expr_tmExact (hwithMin.mono evSpine.heap_extends) hdropRep evAppSp
        rw [← mkAppN_append] at hwithIdx
        -- 10. `field_ref = BVar((nf - 1 - fidx) + bs.length)` & `build_apply_xs` & `App`
        have hf1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ nf) opF1; subst hf1
        have hf2 := Decl.evalBinOp_sub_nat (by omega : fidx ≤ nf - 1) opF2; subst hf2
        have hf3 := Decl.evalBinOp_add_nat (nf - 1 - fidx) bs.length opF3; subst hf3
        have hsnocF : Heap.Extends m683
            (m683 ++ [.construct kexprEnum "BVar" [.field (((nf - 1 - fidx) + bs.length : Nat) : F)]]) :=
          Heap.Extends.snoc _ _
        have hfldBvar := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m683) (k := innerDepth)
          (i := (nf - 1 - fidx) + bs.length) (by omega) (by omega)
        have hfldApp := build_apply_xs_tmExact (n := bs.length) (k := innerDepth)
          (by omega) (by omega) (by omega) bs.length 0 (Nat.zero_add _) hfldBvar evAppXs
        simp only [Nat.zero_add] at hfldApp
        have hihInner := tmExact_app_snoc
          (hwithIdx.mono (hsnocF.trans evAppXs.heap_extends)) hfldApp
        -- 11. `wrap_lams(ih_inner, forall_doms, elim)` & `App(head, ih)`
        have extWrap : Heap.Extends m357 (m771 ++ [.construct kexprEnum "App" [v682, v770]]) :=
          ext543.trans (evSpine.heap_extends.trans (evAppSp.heap_extends.trans
            (hsnocF.trans (evAppXs.heap_extends.trans (Heap.Extends.snoc _ _)))))
        have hihLam := wrap_lams_tmExact (hdomsTele.mono extWrap)
          (by simpa [List.length_map] using hihInner)
          (hℓ.mono (hsnocZero.trans (ext357.trans extWrap))) evWrap
        have ext839 : Heap.Extends m42 m839 :=
          hsnocZero.trans (ext357.trans (extWrap.trans evWrap.heap_extends))
        have hnewHead := tmExact_app_snoc (hH.mono ext839) hihLam
        -- 12. Recurse on `rest` at `k + 1`
        rw [Decl.evalBinOp_add_one k opIncK] at evRec
        have ext877 : Heap.Extends m42 (m839 ++ [.construct kexprEnum "App" [pHead, v838]]) :=
          ext839.trans (Heap.Extends.snoc _ _)
        have bdRec : Bounded cs910 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        obtain ⟨restIhs, hrestLen, hrestTm, hrestSpec⟩ :=
          apply_ihs_full_tmExact hinst hresPeers hrecMemBnd hflatLenBnd hflatBnd hdepthBnd hteleBnd rest (k + 1)
            bdRec (by simp at hkLen; omega)
            (fun x hx => hfidxLt x (List.mem_cons_of_mem _ hx)) hmemOwnLt hmemPeerLt
            hnewHead
            (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext877 hrestR)
            (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext877 hrepM)
            (hnormTele.mono ext877)
            (repList_heapMono₂
              (R := fun h' (a : Option ByteAddr) p => ∀ ba, a = some ba → AddressRef h' ba p)
              _ (fun {_ _} _ _ ext hA ba hba => Bytes.repAddressRef_heapMono₂ addrTy ext (hA ba hba))
              ext877 hrepPeers)
            (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext877 hrepOwn)
            (hrlvls.mono ext877) (hℓ.mono ext877) evRec
        refine ⟨_ :: restIhs, by simp [hrestLen], by simpa [Expr.mkAppN] using hrestTm, fun l ih hl => ?_⟩
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
          subst hl
          exact ⟨fidx, memIdx, recAddr, nOwn, dom, bs, leaf, rfl, by simpa using hmemGet,
            hrecAddrGet, hownGet, hnormAt, hstP, hnfP, rfl⟩
        | succ l =>
          obtain ⟨fi, mi, ra, no, dm, bs', lf', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            hrestSpec l ih (by simpa using hl)
          exact ⟨fi, mi, ra, no, dm, bs', lf', by simpa using h1,
            by rwa [show k + (l + 1) = k + 1 + l by omega], h3, h4, h5, h6, h7, h8⟩

/-- `KernelCheck::build_rule_rhs` constructs a `TmExact` representation of the opened rule body
`Expr.mkAppN (.bvar (bodyDepth - 1 - (np + nMot + ctorMinorIdx))) (fieldBvars ++ ihTerms)`
at depth `bodyDepth = np + nMot + nMin + nf`. -/
theorem build_rule_rhs_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {rc ctorTy occUs recLvls flat pPeerRecs pFlatOwn isAux specParams pelim r : SV}
    {ctorMinorIdx np nMot nMin nOwn : Nat}
    {peerRecAddrs : List ByteAddr} {flatOwnParams : List Nat}
    {rlvls : List KLevel} {ℓ_elim : KLevel}
    {h h' : Heap F} {cs : List (Call F)}
    {P : List KExpr → List Nat → List Nat → List KExpr → Prop}
    (bd : Bounded cs)
    (hresPeers : ∀ a ∈ peerRecAddrs, Core.Resolved (κ (ixAddr a)))
    (hflatLenBnd : flatOwnParams.length < 18446744069414584321)
    (hflatBnd : ∀ p ∈ flatOwnParams, p < 18446744069414584321)
    (hminorLt : ctorMinorIdx < nMin)
    (hrepPeers : RepList Obs.Names.«Lists::Node<&[Field; 32]>»
      (fun h' (a : Option ByteAddr) p => ∀ ba, a = some ba → AddressRef h' ba p)
      h (peerRecAddrs.map some) pPeerRecs)
    (hrepOwn : RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
      h flatOwnParams pFlatOwn)
    (hrlvls : RepKLevelList h rlvls recLvls)
    (hℓ : RepKLevel h ℓ_elim pelim)
    (ev : ObsFn Obs.W "KernelCheck::build_rule_rhs"
      [rc, ctorTy, .field (ctorMinorIdx : F), .field (np : F), .field (nMot : F), .field (nMin : F),
        .field (nOwn : F), occUs, recLvls, flat, pPeerRecs, pFlatOwn, isAux, specParams, pelim]
      h r h' cs)
    (hwalk : ∀ v1 m2 cs12 v31 m32 cs_p v61 m62 cs72 v126 m127 cs137 v164 m165 cs175
        m249 cs260 x_field_doms x_rec_indices x_rec_member_idxs x__ret_ty x_norm_doms,
      let mInit := (((m165 ++ [.construct kexprListEnum "Nil" []]) ++
        [.construct Obs.Names.«Lists::Node<Field>» "Nil" []]) ++
        [.construct Obs.Names.«Lists::Node<Field>» "Nil" []]) ++
        [.construct kexprListEnum "Nil" []]
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [ctorTy, occUs] h v1 m2 cs12 →
      ObsFn Obs.W "KernelCheck::peel_n_foralls_zeta" [v1, .field (nOwn : F)] m2 v31 m32 cs_p →
      ObsFn Obs.W "KernelCheck::count_foralls_body" [v31, .field 0] m32 v61 m62 cs72 →
      ObsFn Obs.W "KernelCheck::rec_param_ctx" [rc, flat, .field (np : F)] m62 v126 m127 cs137 →
      ObsFn Obs.W "KernelCheck::peel_ctor_params_subst"
        [rc, v1, .field (nOwn : F), .field (nOwn : F), .field 0, isAux, specParams, .field 0, v126]
        m127 v164 m165 cs175 →
      ObsFn Obs.W "KernelCheck::walk_fields_classify"
        [rc, v164, flat,
          .ptr (.enum kexprListEnum) m165.length,
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m165.length + 1),
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m165.length + 2),
          .ptr (.enum kexprListEnum) (m165.length + 3),
          .field 0, .field 0, v126]
        mInit (.tuple [x_field_doms, x_rec_indices, x_rec_member_idxs, x__ret_ty, x_norm_doms]) m249 cs260 →
      ∃ (fieldDoms normDoms : List KExpr) (recIdxs recMemIdxs : List Nat),
        np + nMot + nMin + fieldDoms.length < 4294967296 ∧
        recMemIdxs.length < 18446744069414584321 ∧
        recIdxs.length = recMemIdxs.length ∧
        (∀ fidx ∈ recIdxs, fidx < fieldDoms.length) ∧
        (∀ m ∈ recMemIdxs, m < flatOwnParams.length) ∧
        (∀ m ∈ recMemIdxs, m < peerRecAddrs.length) ∧
        (∀ (fidx : Nat) (d : KExpr), normDoms[fidx]? = some d →
          ∀ bs leaf,
            ((d.liftLooseBVars (fieldDoms.length - fidx) 0).liftLooseBVars (nMot + nMin) fieldDoms.length).stripPis bs.length =
              some (bs, leaf) →
            bs.length < 72057594037927936) ∧
        RepTele κ Γ m249 np fieldDoms x_field_doms ∧
        RepTele κ Γ m249 np normDoms x_norm_doms ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m249 recIdxs x_rec_indices ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m249 recMemIdxs x_rec_member_idxs ∧
        P fieldDoms recIdxs recMemIdxs normDoms) :
    ∃ (fieldDoms normDoms ihTerms : List KExpr) (recIdxs recMemIdxs : List Nat),
      let nf := fieldDoms.length
      let rP := np + nMot + nMin
      let bodyDepth := rP + nf
      P fieldDoms recIdxs recMemIdxs normDoms ∧
      ihTerms.length = recIdxs.length ∧
      (∀ (l : Nat) (ih : KExpr), ihTerms[l]? = some ih →
        ∃ fidx memIdx recAddr nOwnI dom bs leaf,
          recIdxs[l]? = some fidx ∧
          recMemIdxs[l]? = some memIdx ∧
          peerRecAddrs[memIdx]? = some recAddr ∧
          flatOwnParams[memIdx]? = some nOwnI ∧
          normDoms[fidx]? = some dom ∧
          ((dom.liftLooseBVars (nf - fidx) 0).liftLooseBVars (nMot + nMin) nf).stripPis bs.length =
            some (bs, leaf) ∧
          (∀ t b bm, leaf ≠ .forallE t b bm) ∧
          let innerDepth := bodyDepth + bs.length
          ih = wrapLams
            (.app
              (Expr.mkAppN (.const (κ (ixAddr recAddr)) rlvls)
                (((List.range rP).map fun j => .bvar (innerDepth - 1 - j)) ++
                  leaf.getAppArgs.drop nOwnI))
              (Expr.mkAppN (.bvar ((nf - 1 - fidx) + bs.length))
                ((List.range bs.length).map fun j => .bvar (bs.length - 1 - j))))
            (bs.map Prod.fst) (Core.bmeta ℓ_elim)) ∧
      Decl.TmExact κ 0 Γ h' bodyDepth
        (Expr.mkAppN (.bvar (bodyDepth - 1 - (np + nMot + ctorMinorIdx)))
          (((List.range nf).map fun j => .bvar (nf - 1 - j)) ++ ihTerms)) r := by
  match Obs.«KernelCheck::build_rule_rhs».obs ev with
  | .run (v1 := v1) (m2 := m2) (cs12 := cs12) (v31 := v31) (m32 := m32) (cs_mdzbjznf := cs_p)
      (v61 := v61) (m62 := m62) (cs72 := cs72)
      (v90 := v90) (x98 := x98) (x106 := x106)
      (v126 := v126) (m127 := m127) (cs137 := cs137)
      (v164 := v164) (m165 := m165) (cs175 := cs175)
      (m249 := m249) (cs260 := cs260) (m295 := m295) (m308 := m308) (m321 := m321) (m334 := m334)
      (x_field_doms := x_field_doms) (x_rec_indices := x_rec_indices)
      (x_rec_member_idxs := x_rec_member_idxs) (x__ret_ty := x__ret_ty) (x_norm_doms := x_norm_doms)
      (v407 := v407) (m410 := m410) (v437 := v437) (x445 := x445) (y446 := y446) (x462 := x462)
      (m482 := m482) (v504 := v504) (m505 := m505) (cs552 := cs552)
      (ev14 := evInst) (ev_voldfhzh := evPeelRaw) (ev74 := evCount)
      (op121 := opD1) (op113 := opD2) (op105 := opD3)
      (ev139 := evCtx) (ev177 := evPeel)
      (hm303 := hm295) (hm316 := hm308) (hm329 := hm321) (hm342 := hm334)
      (ev262 := evWalk) (ev420 := evLenF) (heq436 := heqF)
      (op460 := opM1) (op477 := opM2) (op469 := opM3) (op452 := opM4)
      (hm492 := hm482) (ev517 := evAppF) (ev554 := evIhs) (hc658 := hcalls) .. =>
    subst hm295 hm308 hm321 hm334 hm482
    obtain ⟨fieldDoms, normDoms, recIdxs, recMemIdxs,
        hdepthBnd, hrecMemBnd, hrecLen, hfidxLt, hmemOwnLt, hmemPeerLt, hteleBnd,
        hfieldT, hnormT, hrecR, hrecM, hP⟩ :=
      hwalk v1 m2 cs12 v31 m32 cs_p v61 m62 cs72 v126 m127 cs137 v164 m165 cs175
        m249 cs260 x_field_doms x_rec_indices x_rec_member_idxs x__ret_ty x_norm_doms
        evInst evPeelRaw evCount evCtx evPeel (by simpa [List.length_append] using evWalk)
    -- `Lists::length(field_doms)` -> `nf = fieldDoms.length`
    set nf := fieldDoms.length
    have hfieldRL := hfieldT.toRepList
    change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ _ _ _ at hfieldRL
    rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hfieldRL
    rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at evLenF
    obtain ⟨hnfEq, heq410⟩ := Lib.Lists.length_spec (t := kexprTyG) evLenF hfieldRL
    simp only [List.length_mapIdx] at hnfEq
    subst hnfEq heq410
    subst heqF
    -- Arithmetic: `body_depth = np + nMot + nMin + nf`, `minor_var = body_depth - 1 - (np + nMot + ctorMinorIdx)`
    have hd1 := Decl.evalBinOp_add_nat np nMot opD1; subst hd1
    have hd2 := Decl.evalBinOp_add_nat (np + nMot) nMin opD2; subst hd2
    have hd3 := Decl.evalBinOp_add_nat (np + nMot + nMin) nf opD3; subst hd3
    have hm1 := Decl.evalBinOp_sub_nat (by omega : 1 ≤ np + nMot + nMin + nf) opM1; subst hm1
    have hm2 := Decl.evalBinOp_add_nat np nMot opM2; subst hm2
    have hm3 := Decl.evalBinOp_add_nat (np + nMot) ctorMinorIdx opM3; subst hm3
    have hm4 := Decl.evalBinOp_sub_nat
      (by omega : np + nMot + ctorMinorIdx ≤ np + nMot + nMin + nf - 1) opM4; subst hm4
    -- `BVar(minor_var)` & `build_apply_field_bvars`
    have hsnocBase : Heap.Extends m410
        (m410 ++ [.construct kexprEnum "BVar"
          [.field ((np + nMot + nMin + nf - 1 - (np + nMot + ctorMinorIdx) : Nat) : F)]]) :=
      Heap.Extends.snoc _ _
    have hbase := tmExact_bvar_snoc (κ := κ) (Γ := Γ) (h := m410)
      (k := np + nMot + nMin + nf)
      (i := np + nMot + nMin + nf - 1 - (np + nMot + ctorMinorIdx)) (by omega) (by omega)
    have hwithF := build_apply_field_bvars_tmExact (nf := nf) (nb := nf)
      (k := np + nMot + nMin + nf) (by omega) (Nat.le_refl _) (by omega) (by omega)
      nf 0 (Nat.zero_add _) hbase evAppF
    simp only [Nat.zero_add] at hwithF
    -- `apply_ihs_full`
    have ext505 : Heap.Extends m410 m505 := hsnocBase.trans evAppF.heap_extends
    have extH505 : Heap.Extends h m505 :=
      evInst.heap_extends.trans (evPeelRaw.heap_extends.trans (evCount.heap_extends.trans
        (evCtx.heap_extends.trans (evPeel.heap_extends.trans
          ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
            ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
              (evWalk.heap_extends.trans ext505)))))))))
    have bdIhs : Bounded cs552 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
    obtain ⟨ihTerms, hihLen, hihTm, hihSpec⟩ :=
      apply_ihs_full_tmExact hinst hresPeers hrecMemBnd hflatLenBnd hflatBnd hdepthBnd hteleBnd recIdxs 0
        bdIhs (by simpa using hrecLen) hfidxLt hmemOwnLt hmemPeerLt
        hwithF
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext505 hrecR)
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) ext505 hrecM)
        (hnormT.mono ext505)
        (repList_heapMono₂
          (R := fun h' (a : Option ByteAddr) p => ∀ ba, a = some ba → AddressRef h' ba p)
          _ (fun {_ _} _ _ ext hA ba hba => Bytes.repAddressRef_heapMono₂ addrTy ext (hA ba hba))
          extH505 hrepPeers)
        (repList_heapMono₂ _ (fun {_ _} _ _ _ heq => heq) extH505 hrepOwn)
        (hrlvls.mono extH505) (hℓ.mono extH505) evIhs
    rw [← mkAppN_append] at hihTm
    exact ⟨fieldDoms, normDoms, ihTerms, recIdxs, recMemIdxs, hP, hihLen,
      fun l ih hl => by simpa only [Nat.zero_add] using hihSpec l ih hl, hihTm⟩

/-- **Target 3a (`build_rule_rhs` ↔ `ClassGen.classGenRule` opened body)**:
Combines `build_rule_rhs_tmExact` with `classGenRule_opened_body_resetMeta` to prove that
`KernelCheck::build_rule_rhs` produces a `TmExact` term `cBody` at depth `rP + x.nF` equal
up to `Expr.resetMeta` to the opened body `gBody` of `classGenRule g recOf rlvls c x`. -/
theorem build_rule_rhs_eq_classGen {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hinst : ExprInst1TmExact κ Γ)
    {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {rlvls : List KLevel}
    {c : Nat} {x : ClassCtor .anon} {gRhs : Expr .anon}
    {rc ctorTy occUs recLvls flat pPeerRecs pFlatOwn isAux specParams pelim r : SV}
    {ctorMinorIdx np nMot nMin nOwn : Nat}
    {peerRecAddrs : List ByteAddr} {flatOwnParams : List Nat} {ℓ_elim : KLevel}
    {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hresPeers : ∀ a ∈ peerRecAddrs, Core.Resolved (κ (ixAddr a)))
    (hflatLenBnd : flatOwnParams.length < 18446744069414584321)
    (hflatBnd : ∀ p ∈ flatOwnParams, p < 18446744069414584321)
    (hminorLt : ctorMinorIdx < nMin)
    (hparamsIds : ∀ (j : Nat) (p : Expr .anon), j < g.nP → g.params[j]? = some p →
      ∃ dom, p = .fvar j dom)
    (hparamsLen : g.params.length = g.nP)
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hnpEq : g.nP = np)
    (hrPEq : g.pre.length = np + nMot + nMin)
    (hgen : classGenRule g recOf rlvls c x = some gRhs)
    (hslotMatch : ∀ s, s < g.slots.length →
      (match g.slots.getD s default with | .minor c' C _ => c' = c ∧ C = x.cv.name | _ => False) →
      s = nMot + ctorMinorIdx)
    (hrepPeers : RepList Obs.Names.«Lists::Node<&[Field; 32]>»
      (fun h' (a : Option ByteAddr) p => ∀ ba, a = some ba → AddressRef h' ba p)
      h (peerRecAddrs.map some) pPeerRecs)
    (hrepOwn : RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
      h flatOwnParams pFlatOwn)
    (hrlvls : RepKLevelList h rlvls recLvls)
    (hℓ : RepKLevel h ℓ_elim pelim)
    (ev : ObsFn Obs.W "KernelCheck::build_rule_rhs"
      [rc, ctorTy, .field (ctorMinorIdx : F), .field (np : F), .field (nMot : F), .field (nMin : F),
        .field (nOwn : F), occUs, recLvls, flat, pPeerRecs, pFlatOwn, isAux, specParams, pelim]
      h r h' cs)
    (hwalk : ∀ v1 m2 cs12 v31 m32 cs_p v61 m62 cs72 v126 m127 cs137 v164 m165 cs175
        m249 cs260 x_field_doms x_rec_indices x_rec_member_idxs x__ret_ty x_norm_doms,
      let mInit := (((m165 ++ [.construct kexprListEnum "Nil" []]) ++
        [.construct Obs.Names.«Lists::Node<Field>» "Nil" []]) ++
        [.construct Obs.Names.«Lists::Node<Field>» "Nil" []]) ++
        [.construct kexprListEnum "Nil" []]
      ObsFn Obs.W "KernelLevels::expr_inst_levels" [ctorTy, occUs] h v1 m2 cs12 →
      ObsFn Obs.W "KernelCheck::peel_n_foralls_zeta" [v1, .field (nOwn : F)] m2 v31 m32 cs_p →
      ObsFn Obs.W "KernelCheck::count_foralls_body" [v31, .field 0] m32 v61 m62 cs72 →
      ObsFn Obs.W "KernelCheck::rec_param_ctx" [rc, flat, .field (np : F)] m62 v126 m127 cs137 →
      ObsFn Obs.W "KernelCheck::peel_ctor_params_subst"
        [rc, v1, .field (nOwn : F), .field (nOwn : F), .field 0, isAux, specParams, .field 0, v126]
        m127 v164 m165 cs175 →
      ObsFn Obs.W "KernelCheck::walk_fields_classify"
        [rc, v164, flat,
          .ptr (.enum kexprListEnum) m165.length,
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m165.length + 1),
          .ptr (.enum Obs.Names.«Lists::Node<Field>») (m165.length + 2),
          .ptr (.enum kexprListEnum) (m165.length + 3),
          .field 0, .field 0, v126]
        mInit (.tuple [x_field_doms, x_rec_indices, x_rec_member_idxs, x__ret_ty, x_norm_doms]) m249 cs260 →
      ∃ (fieldDoms normDoms : List KExpr) (recIdxs recMemIdxs : List Nat),
        let recs := (List.range x.nF).filterMap fun i =>
          match x.kinds.getD i .ordinary with
          | .recursive t tele => some (i, t, tele)
          | .ordinary => none
        fieldDoms.length = x.nF ∧
        recIdxs.length = recs.length ∧
        np + nMot + nMin + fieldDoms.length < 4294967296 ∧
        recIdxs.length = recMemIdxs.length ∧
        (∀ fidx ∈ recIdxs, fidx < fieldDoms.length) ∧
        (∀ m ∈ recMemIdxs, m < flatOwnParams.length) ∧
        (∀ m ∈ recMemIdxs, m < peerRecAddrs.length) ∧
        (∀ (fidx : Nat) (d : KExpr), normDoms[fidx]? = some d →
          ∀ bs leaf,
            ((d.liftLooseBVars (fieldDoms.length - fidx) 0).liftLooseBVars (nMot + nMin) fieldDoms.length).stripPis bs.length =
              some (bs, leaf) →
            bs.length < 72057594037927936) ∧
        RepTele κ Γ m249 np fieldDoms x_field_doms ∧
        RepTele κ Γ m249 np normDoms x_norm_doms ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m249 recIdxs x_rec_indices ∧
        RepList Obs.Names.«Lists::Node<Field>» (fun _ (n : Nat) v => v = .field (n : F))
          m249 recMemIdxs x_rec_member_idxs ∧
        (∀ fvs res ws,
          openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
          targetPiDomsWith fvs x.tyN = some ws →
          ∀ (l : Nat) (fidx memIdx nOwnI : Nat) (recAddr : ByteAddr) (dom : KExpr)
            (bs : List (KExpr × BinderMeta)) (leaf : KExpr)
            (xs idx : List (Expr .anon)) (rKey : Key .anon),
            recIdxs[l]? = some fidx →
            recMemIdxs[l]? = some memIdx →
            peerRecAddrs[memIdx]? = some recAddr →
            flatOwnParams[memIdx]? = some nOwnI →
            normDoms[fidx]? = some dom →
            ((dom.liftLooseBVars (x.nF - fidx) 0).liftLooseBVars (nMot + nMin) x.nF).stripPis bs.length =
              some (bs, leaf) →
            (∀ t b bm, leaf ≠ .forallE t b bm) →
            let p := recs.getD l default
            g.ihParts p.2.1 p.2.2 (ws.getD p.1 default) (g.pre.length + x.nF) = some (xs, idx) →
            recOf p.2.1 = some rKey →
            xs.length = p.2.2 →
            fidx = p.1 ∧
            κ (ixAddr recAddr) = rKey ∧
            bs.length = p.2.2 ∧
            (bs.map fun b => b.1.resetMeta) =
              (xs.mapIdx fun j fv => abstractPrefix (g.pre.length + x.nF + j) 0 fv.fvarTypeD).map Expr.resetMeta ∧
            (leaf.getAppArgs.drop nOwnI).map Expr.resetMeta =
              (idx.map (abstractPrefix (g.pre.length + x.nF + p.2.2) 0)).map Expr.resetMeta)) :
    ∃ (rbs : List (KExpr × BinderMeta)) (gBody cBody : KExpr),
      gRhs.stripLams (np + nMot + nMin + x.nF) = some (rbs, gBody) ∧
      Decl.TmExact κ 0 Γ h' (np + nMot + nMin + x.nF) cBody r ∧
      gBody.resetMeta = cBody.resetMeta := by
  set recs := (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  obtain ⟨s, fvs, res, ws, rbs, gBody, ihAbs, hsLt, hslMatch, hopen, hws, hst,
      hihAbsLen, hihAbsSpec, hgBodyEq⟩ :=
    classGenRule_opened_body_resetMeta (bm := Core.bmeta ℓ_elim) rfl hparamsIds hparamsLen hpreLen hgen
  have hsEq : s = nMot + ctorMinorIdx := hslotMatch s hsLt hslMatch
  obtain ⟨fieldDoms, normDoms, ihTerms, recIdxs, recMemIdxs, hP, hihLen, hihSpec, htm⟩ :=
    build_rule_rhs_tmExact hinst
      (P := fun fieldDoms recIdxs recMemIdxs normDoms =>
        fieldDoms.length = x.nF ∧
        recIdxs.length = recs.length ∧
        ∀ (l : Nat) (fidx memIdx nOwnI : Nat) (recAddr : ByteAddr) (dom : KExpr)
          (bs : List (KExpr × BinderMeta)) (leaf : KExpr)
          (xs idx : List (Expr .anon)) (rKey : Key .anon),
          recIdxs[l]? = some fidx →
          recMemIdxs[l]? = some memIdx →
          peerRecAddrs[memIdx]? = some recAddr →
          flatOwnParams[memIdx]? = some nOwnI →
          normDoms[fidx]? = some dom →
          ((dom.liftLooseBVars (x.nF - fidx) 0).liftLooseBVars (nMot + nMin) x.nF).stripPis bs.length =
            some (bs, leaf) →
          (∀ t b bm, leaf ≠ .forallE t b bm) →
          let p := recs.getD l default
          g.ihParts p.2.1 p.2.2 (ws.getD p.1 default) (g.pre.length + x.nF) = some (xs, idx) →
          recOf p.2.1 = some rKey →
          xs.length = p.2.2 →
          fidx = p.1 ∧
          κ (ixAddr recAddr) = rKey ∧
          bs.length = p.2.2 ∧
          (bs.map fun b => b.1.resetMeta) =
            (xs.mapIdx fun j fv => abstractPrefix (g.pre.length + x.nF + j) 0 fv.fvarTypeD).map Expr.resetMeta ∧
          (leaf.getAppArgs.drop nOwnI).map Expr.resetMeta =
            (idx.map (abstractPrefix (g.pre.length + x.nF + p.2.2) 0)).map Expr.resetMeta)
      bd hresPeers hflatLenBnd hflatBnd hminorLt hrepPeers hrepOwn hrlvls hℓ ev
      (fun v1 m2 cs12 v31 m32 cs_p v61 m62 cs72 v126 m127 cs137 v164 m165 cs175
          m249 cs260 x_fd x_ri x_rm x_rt x_nd e1 e2 e3 e4 e5 e6 => by
        obtain ⟨fd, nd, ri, rm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hsem⟩ :=
          hwalk v1 m2 cs12 v31 m32 cs_p v61 m62 cs72 v126 m127 cs137 v164 m165 cs175
            m249 cs260 x_fd x_ri x_rm x_rt x_nd e1 e2 e3 e4 e5 e6
        exact ⟨fd, nd, ri, rm, h3, by
          have : ri.length ≤ x.nF := by
            rw [h2]
            exact (List.length_filterMap_le _ _).trans (by simp)
          omega, h4, h5, h6, h7, h8, h9, h10, h11, h12, h1, h2, hsem fvs res ws hopen hws⟩)
  obtain ⟨hnfEq, hrecLenEq, hihMatch⟩ := hP
  rw [hrPEq] at hst
  rw [hnfEq] at htm
  refine ⟨rbs, gBody, _, hst, htm, ?_⟩
  rw [hgBodyEq]
  apply mkAppN_resetMeta_congr
  · simp only [Expr.resetMeta, Expr.bvar.injEq]
    rw [hrPEq, hnpEq, hsEq]; omega
  · rw [List.map_append, List.map_append]
    congr 1
    apply List.ext_getElem (by simp only [List.length_map, hihAbsLen, hihLen, hrecLenEq]; rfl)
    intro l hl1 hl2
    simp only [List.getElem_map]
    have hgetAbs : ihAbs[l]? = some (ihAbs[l]'(by simp at hl1; exact hl1)) :=
      List.getElem?_eq_getElem (by simp at hl1; exact hl1)
    have hgetTm : ihTerms[l]? = some (ihTerms[l]'(by simp at hl2; exact hl2)) :=
      List.getElem?_eq_getElem (by simp at hl2; exact hl2)
    obtain ⟨xs, idx, rKey, hparts, hrecKey, hxsLen, hihAbsEq⟩ := hihAbsSpec l _ hgetAbs
    obtain ⟨fidx, memIdx, recAddr, nOwnI, dom, bs, leaf, hfi, hmi, hri, hni, hdom, hstI, hnfI, hihTmEq⟩ :=
      hihSpec l _ hgetTm
    rw [hnfEq] at hstI hihTmEq
    obtain ⟨rfl, hkeyEq, hbsLen, hbsRm, hleafRm⟩ :=
      hihMatch l fidx memIdx nOwnI recAddr dom bs leaf xs idx rKey
        hfi hmi hri hni hdom hstI hnfI hparts hrecKey hxsLen
    rw [hihAbsEq, hihTmEq]
    apply wrapLams_resetMeta_congr rfl
    · simpa [List.map_map, Function.comp_def] using hbsRm.symm
    · simp only [Expr.resetMeta, Expr.app.injEq]
      constructor
      · apply mkAppN_resetMeta_congr
        · simp only [Expr.resetMeta, Expr.const.injEq]
          exact ⟨hkeyEq.symm, trivial⟩
        · rw [List.map_append, List.map_append]
          congr 1
          · rw [hrPEq, hbsLen]; rfl
          · exact hleafRm.symm
      · apply mkAppN_resetMeta_congr
        · simp only [Expr.resetMeta, Expr.bvar.injEq]; rw [hbsLen]; rfl
        · rw [hbsLen]; rfl

/-- **Target 3b (`build_rule_rhs` + `compare_rules` ⇒ `gRhs.resetMeta = dRhs.resetMeta`)**:
Composes `build_rule_rhs_eq_classGen` with `classGenRule_resetMeta_of_compare_rules` from
`RecsGeneratorEq.lean` to close the full rule RHS equality against the stored rule `dRhs`. -/
theorem classGenRule_resetMeta_of_build_rule_rhs
    {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {rlvls : List KLevel}
    {c np nmot nmin moff pos nc cidx : Nat} {x : ClassCtor .anon} {ℓ_elim : KLevel}
    {gTy dTy gRhs dRhs cBody : KExpr}
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hrP : g.nP + g.slots.length = np + nmot + nmin)
    (hgenTy : classGenRecTy g c = some gTy)
    (hgenRule : classGenRule g recOf rlvls c x = some gRhs)
    (hcert : CompareRuleCert np nmot nmin moff pos nc ℓ_elim dTy (cidx, x.nF, dRhs) cBody)
    (htyRm : gTy.resetMeta = dTy.resetMeta)
    (hbodyRm : ∀ rbs gBody,
      gRhs.stripLams (np + nmot + nmin + x.nF) = some (rbs, gBody) →
      gBody.resetMeta = cBody.resetMeta)
    (hfieldDoms : ∀ gPreLbs gAfterPre,
      gRhs.stripLams (np + nmot + nmin) = some (gPreLbs, gAfterPre) →
      ∃ gMbs gMdom gMcod gMbm gFLbs gFPbs gFPbody gBody,
        gTy.stripPis (np + nmot + (moff + pos)) = some (gMbs, .forallE gMdom gMcod gMbm) ∧
        gAfterPre.stripLams x.nF = some (gFLbs, gBody) ∧
        (gMdom.liftLooseBVars (nmin - (moff + pos)) 0).stripPis x.nF = some (gFPbs, gFPbody) ∧
        gFLbs.map (fun b => b.1.resetMeta) = gFPbs.map (fun b => b.1.resetMeta)) :
    gRhs.resetMeta = dRhs.resetMeta := by
  refine classGenRule_resetMeta_of_compare_rules hpreLen hrP hgenTy hgenRule hcert htyRm ?_
  intro gPreLbs gAfterPre hstPre
  obtain ⟨gMbs, gMdom, gMcod, gMbm, gFLbs, gFPbs, gFPbody, gBody, hstM, hstFL, hstFP, hdoms⟩ :=
    hfieldDoms gPreLbs gAfterPre hstPre
  have htot := stripLams_add (np + nmot + nmin) x.nF hstPre hstFL
  exact ⟨gMbs, gMdom, gMcod, gMbm, gFLbs, gFPbs, gFPbody, gBody, hstM, hstFL, hstFP, hdoms,
    hbodyRm (gPreLbs ++ gFLbs) gBody htot⟩

#guard_kernel_axioms IxVM_A.Ordinary.abstractPrefix_motiveTy_resetMeta [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRecTy_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.abstractPrefix_minorTy_resetMeta [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRule_opened_body_resetMeta [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_motive_type_flat_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_motive_type_flat_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_all_motives_walk_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_all_motives_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_ih_doms_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_minor_at_depth_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_minor_at_depth_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_minor_doms_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_all_minors_walk_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_all_minors_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_rec_type_from_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_rec_type_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_rec_type_struct_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.apply_ihs_full_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_rule_rhs_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.build_rule_rhs_eq_classGen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRule_resetMeta_of_build_rule_rhs [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
