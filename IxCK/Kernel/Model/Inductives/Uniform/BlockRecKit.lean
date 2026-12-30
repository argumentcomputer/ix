module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecBase
public import IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Model.Inductives.FixLeafOk
import IxCK.Kernel.Model.Inductives.WrapModel
import IxCK.Kernel.Model.Inductives.StructData

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w

section BlockRecKit
variable {V : Type w} [SetTheory V] {md : Mode}

/-! ### 5.1.1: Unconditional `univ w ≠ piSet A B` and length-free `mkPisAV_sort_eq_inv_gen` -/

/-- No universe `univ w` equals a `piSet A B`: if `A` is inhabited then `empty ∉ˢ piSet A B`
while `empty ∈ˢ univ w`; if `A` is empty then `unitSet ∉ˢ piSet A B` while `unitSet ∈ˢ univ w`. -/
theorem univ_ne_piSet {w : Nat} {A : V} {B : V → V} : (univ w : V) ≠ piSet A B := by
  intro heq
  by_cases hne : ∃ a : V, a ∈ˢ A
  · obtain ⟨a, ha⟩ := hne
    have hem : (empty : V) ∈ˢ (univ w : V) := empty_mem_univ w
    rw [heq] at hem
    obtain ⟨y, hy, -⟩ := (mem_piSet.mp hem).2 a ha
    exact not_mem_empty _ hy
  · have hu : (unitSet : V) ∈ˢ (univ w : V) := unitSet_mem_univ w
    rw [heq] at hu
    have hsub := (mem_piSet.mp hu).1
    have hpt : (pt : V) ∈ˢ (unitSet : V) := pt_mem_unitSet
    obtain ⟨a, ha, _, _, _⟩ := mem_sigmaPairs.mp (hsub _ hpt)
    exact hne ⟨a, ha⟩

/-- Length-free inversion of `interp (mkPisAV ab₁ (.sort w₁)) = interp (mkPisAV ab₂ (.sort w₂))`:
gives `SpineFit` equivalence unconditionally, and whenever a fitting spine exists, proves
both `ab₁.length = ab₂.length` and `w₁ = w₂`. -/
theorem mkPisAV_sort_eq_inv_gen :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {w₁ w₂ : Nat} {ρ : Nat → V},
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV ab₁ (.sort w₁)) = interp V ρ (mkPisAV ab₂ (.sort w₂)) →
      (∀ xs : List V, SpineFit ρ (ab₁.map (·.2.2)) xs ↔ SpineFit ρ (ab₂.map (·.2.2)) xs) ∧
      (∀ xs : List V, SpineFit ρ (ab₁.map (·.2.2)) xs →
        ab₁.length = ab₂.length ∧ w₁ = w₂)
  | [], [], w₁, w₂, _, _, _, h => by
    refine ⟨fun xs => ?_, fun xs hxs => ?_⟩
    · cases xs with
      | nil => exact Iff.rfl
      | cons _ _ => exact Iff.rfl
    · exact ⟨rfl, univ_inj (by simpa [mkPisAV] using h)⟩
  | [], (_, v₂, A₂) :: rest₂, w₁, w₂, ρ, _, hv₂, h => by
    have hv : v₂ ≠ 0 := hv₂ _ (.head _)
    simp only [mkPisAV, interp_sort, interp_pi, piR_pos hv] at h
    exact False.elim (univ_ne_piSet h)
  | (_, v₁, A₁) :: rest₁, [], w₁, w₂, ρ, hv₁, _, h => by
    have hv : v₁ ≠ 0 := hv₁ _ (.head _)
    simp only [mkPisAV, interp_sort, interp_pi, piR_pos hv] at h
    exact False.elim (univ_ne_piSet h.symm)
  | (b₁, v₁, A₁) :: rest₁, (_, v₂, A₂) :: rest₂, w₁, w₂, ρ, hv₁, hv₂, h => by
    have h1 : v₁ ≠ 0 := hv₁ _ (.head _)
    have h2 : v₂ ≠ 0 := hv₂ _ (.head _)
    simp only [mkPisAV, interp_pi, piR_pos h1, piR_pos h2] at h
    have hne : ∃ f, f ∈ˢ piSet (interp V ρ A₁)
        (fun x => interp V (cons x ρ) (mkPisAV rest₁ (.sort w₁))) := by
      simpa [mkPisAV, interp_pi, piR_pos h1] using
        mkPisAV_sort_inhabited ((b₁, v₁, A₁) :: rest₁) w₁ ρ hv₁
    obtain ⟨hA, hB⟩ := piSet_eq_inv h hne
    have hih : ∀ x, x ∈ˢ interp V ρ A₁ →
        (∀ xs, SpineFit (cons x ρ) (rest₁.map (·.2.2)) xs ↔
          SpineFit (cons x ρ) (rest₂.map (·.2.2)) xs) ∧
        (∀ xs, SpineFit (cons x ρ) (rest₁.map (·.2.2)) xs →
          rest₁.length = rest₂.length ∧ w₁ = w₂) := fun x hx =>
      mkPisAV_sort_eq_inv_gen (fun d hd => hv₁ d (.tail _ hd))
        (fun d hd => hv₂ d (.tail _ hd)) (hB x hx)
    refine ⟨fun xs => ?_, fun xs hxs => ?_⟩
    · cases xs with
      | nil => exact Iff.rfl
      | cons x xs =>
        simp only [List.map_cons, SpineFit]
        constructor
        · rintro ⟨hx, hrest⟩
          exact ⟨hA ▸ hx, (hih x hx).1 xs |>.mp hrest⟩
        · rintro ⟨hx, hrest⟩
          have hx' : x ∈ˢ interp V ρ A₁ := hA.symm ▸ hx
          exact ⟨hx', (hih x hx').1 xs |>.mpr hrest⟩
    · cases xs with
      | nil => exact hxs.elim
      | cons x xs =>
        obtain ⟨hx, hrest⟩ := hxs
        obtain ⟨hlen, hw⟩ := (hih x hx).2 xs hrest
        exact ⟨congrArg Nat.succ hlen, hw⟩

/-- Peeling `n` leading binders off `interp (mkPisAV ab₁ (.sort w₁)) = interp (mkPisAV ab₂ (.sort w₂))`:
gives `SpineFit` equivalence on the first `n` binders AND equality of the remaining `mkPisAV`
at every fitting prefix `ps` of length `n`. -/
theorem mkPisAV_sort_eq_inv_take :
    ∀ {n : Nat} {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {w₁ w₂ : Nat} {ρ : Nat → V},
      n ≤ ab₁.length → n ≤ ab₂.length →
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV ab₁ (.sort w₁)) = interp V ρ (mkPisAV ab₂ (.sort w₂)) →
      (∀ ps : List V,
        SpineFit ρ ((ab₁.take n).map (·.2.2)) ps ↔ SpineFit ρ ((ab₂.take n).map (·.2.2)) ps) ∧
      ∀ ps : List V, SpineFit ρ ((ab₁.take n).map (·.2.2)) ps →
        interp V (consList ps ρ) (mkPisAV (ab₁.drop n) (.sort w₁)) =
          interp V (consList ps ρ) (mkPisAV (ab₂.drop n) (.sort w₂))
  | 0, ab₁, ab₂, w₁, w₂, ρ, _, _, _, _, h => by
    refine ⟨fun ps => by cases ps <;> exact Iff.rfl, fun ps hps => ?_⟩
    cases ps with
    | nil => simpa [consList] using h
    | cons _ _ => exact hps.elim
  | n + 1, [], _, _, _, _, hle₁, _, _, _, _ => by simp at hle₁
  | n + 1, _ :: _, [], _, _, _, _, hle₂, _, _, _ => by simp at hle₂
  | n + 1, (b₁, v₁, A₁) :: rest₁, (_, v₂, A₂) :: rest₂, w₁, w₂, ρ, hle₁, hle₂, hv₁, hv₂, h => by
    have h1 : v₁ ≠ 0 := hv₁ _ (.head _)
    have h2 : v₂ ≠ 0 := hv₂ _ (.head _)
    simp only [mkPisAV, interp_pi, piR_pos h1, piR_pos h2] at h
    have hne : ∃ f, f ∈ˢ piSet (interp V ρ A₁)
        (fun x => interp V (cons x ρ) (mkPisAV rest₁ (.sort w₁))) := by
      simpa [mkPisAV, interp_pi, piR_pos h1] using
        mkPisAV_sort_inhabited ((b₁, v₁, A₁) :: rest₁) w₁ ρ hv₁
    obtain ⟨hA, hB⟩ := piSet_eq_inv h hne
    have hih : ∀ x, x ∈ˢ interp V ρ A₁ →
        (∀ ps, SpineFit (cons x ρ) ((rest₁.take n).map (·.2.2)) ps ↔
          SpineFit (cons x ρ) ((rest₂.take n).map (·.2.2)) ps) ∧
        ∀ ps, SpineFit (cons x ρ) ((rest₁.take n).map (·.2.2)) ps →
          interp V (consList ps (cons x ρ)) (mkPisAV (rest₁.drop n) (.sort w₁)) =
            interp V (consList ps (cons x ρ)) (mkPisAV (rest₂.drop n) (.sort w₂)) := fun x hx =>
      mkPisAV_sort_eq_inv_take (by simpa using hle₁) (by simpa using hle₂)
        (fun d hd => hv₁ d (.tail _ hd)) (fun d hd => hv₂ d (.tail _ hd)) (hB x hx)
    refine ⟨fun ps => ?_, fun ps hps => ?_⟩
    · cases ps with
      | nil => exact Iff.rfl
      | cons x ps =>
        simp only [List.take_succ_cons, List.map_cons, SpineFit]
        constructor
        · rintro ⟨hx, hrest⟩
          exact ⟨hA ▸ hx, (hih x hx).1 ps |>.mp hrest⟩
        · rintro ⟨hx, hrest⟩
          have hx' : x ∈ˢ interp V ρ A₁ := hA.symm ▸ hx
          exact ⟨hx', (hih x hx').1 ps |>.mpr hrest⟩
    · cases ps with
      | nil => exact hps.elim
      | cons x ps =>
        obtain ⟨hx, hrest⟩ := hps
        simpa [consList] using (hih x hx).2 ps hrest

/-! ### 5.1.2: `FvarLeavesMatch` framing & `CtxOkPrefix` toolkit -/

omit [SetTheory V] in
theorem fvarLeavesMatch_of_hasFvar_false {fvs : List (Expr md)} {e : Expr md}
    (h : e.hasFvar = false) : FvarLeavesMatch fvs e := by
  intro l hl
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at hl
  exact nomatch hl

omit [SetTheory V] in
theorem fvarLeavesMatch_mono_append {fvs extra : List (Expr md)} {e : Expr md}
    (h : FvarLeavesMatch fvs e) : FvarLeavesMatch (fvs ++ extra) e := by
  intro l hl
  obtain ⟨fv, hget, hty⟩ := h l hl
  have hlt : l.1 < fvs.length := (List.getElem?_eq_some_iff.mp hget).1
  exact ⟨fv, by rw [List.getElem?_append_left hlt]; exact hget, hty⟩

omit [SetTheory V] in
theorem fvarLeavesMatch_wscoped {fvs : List (Expr md)}
    (hfvs : ∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv → Expr.WScoped i fv.fvarTypeD) :
    ∀ {e : Expr md}, FvarLeavesMatch fvs e → Expr.WScoped fvs.length e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; simp [Expr.WScoped]
  | fvar j ty _ =>
    intro h
    obtain ⟨fv, hget, hty⟩ := h (j, ty) (by simp [Expr.fvarLeaves])
    have hlt : j < fvs.length := (List.getElem?_eq_some_iff.mp hget).1
    dsimp only at hty
    simp only [Expr.WScoped]
    exact ⟨hlt, hty ▸ hfvs j fv hget⟩
  | app f a ihf iha =>
    intro h
    simp only [Expr.WScoped]
    exact ⟨ihf (fun l hl => h l (by simp [Expr.fvarLeaves, hl])),
           iha (fun l hl => h l (by simp [Expr.fvarLeaves, hl]))⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro h
    simp only [Expr.WScoped]
    exact ⟨iht (fun l hl => h l (by simp [Expr.fvarLeaves, hl])),
           ihb (fun l hl => h l (by simp [Expr.fvarLeaves, hl]))⟩
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Expr.WScoped]
    exact ⟨iht (fun l hl => h l (by simp [Expr.fvarLeaves, hl])),
           ihv (fun l hl => h l (by simp [Expr.fvarLeaves, hl])),
           ihb (fun l hl => h l (by simp [Expr.fvarLeaves, hl]))⟩
  | proj _ _ e ihe =>
    intro h
    simp only [Expr.WScoped]
    exact ihe (fun l hl => h l (by simp [Expr.fvarLeaves, hl]))

omit [SetTheory V] in
theorem fvarLeavesMatch_leavesBounded {fvs : List (Expr md)}
    (hfvs : ∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv → fv.fvarTypeD.looseBVarsBounded 0 = true)
    {e : Expr md} (h : FvarLeavesMatch fvs e) : Expr.LeavesBounded e := by
  intro l hl
  obtain ⟨fv, hget, hty⟩ := h l hl
  exact hty ▸ hfvs l.1 fv hget

omit [SetTheory V] in
theorem fvarLeavesMatch_frame {fvs : List (Expr md)}
    (hfvs : ∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv →
      Expr.WScoped i fv.fvarTypeD ∧ fv.fvarTypeD.looseBVarsBounded 0 = true)
    {e : Expr md} (h : FvarLeavesMatch fvs e) (hlb : e.looseBVarsBounded 0 = true) :
    Rules.Frame fvs.length e :=
  ⟨fvarLeavesMatch_wscoped (fun i fv hf => (hfvs i fv hf).1) h,
   hlb,
   fvarLeavesMatch_leavesBounded (fun i fv hf => (hfvs i fv hf).2) h⟩

theorem fvarLeavesMatch_ctxOkPrefix {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {fvs : List (Expr md)} {As : List AnnotTerm}
    (hlen : As.length = fvs.length)
    (hfvs : ∀ (i : Nat) (fv : Expr md) (A : AnnotTerm),
      fvs[i]? = some fv → As[i]? = some A →
      Expr.WScoped i fv.fvarTypeD ∧
      denoteMeta m.acval env φ i fv.fvarTypeD = some A ∧
      ∀ σ : Nat → V, Sat V (As.take i).reverse σ → WellDenotedV V σ A)
    {e : Expr md} (h : FvarLeavesMatch fvs e) :
    CtxOkPrefix m φ fvs.length As.reverse e := by
  refine ⟨by simp [hlen], fun l hl => ?_⟩
  obtain ⟨fv, hget, hty⟩ := h l hl
  have hlt : l.1 < fvs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hAget : As[l.1]? = some As[l.1] := List.getElem?_eq_getElem (by omega)
  obtain ⟨hws, hden, hwd⟩ := hfvs l.1 fv As[l.1] hget hAget
  refine ⟨hlt, hty ▸ hws, As[l.1], hty ▸ hden, ?_, ?_⟩
  · rw [List.getElem?_reverse (by omega)]
    rw [show As.length - 1 - (fvs.length - 1 - l.1) = l.1 by omega]
    exact hAget
  · intro σ hsat
    have hdrop : As.reverse.drop (fvs.length - l.1) = (As.take l.1).reverse := by
      rw [show fvs.length - l.1 = As.length - l.1 by omega, ← List.reverse_take]
    rw [hdrop] at hsat
    exact hwd σ hsat

omit [SetTheory V] in
theorem fvarLeavesMatch_instantiate1 {fvs : List (Expr md)} {a : Expr md}
    (ha : FvarLeavesMatch fvs a) :
    ∀ {e : Expr md} {k : Nat}, FvarLeavesMatch fvs e →
      FvarLeavesMatch fvs (e.instantiate1 a k) := by
  intro e
  induction e with
  | bvar j =>
    intro k _
    unfold Expr.instantiate1
    split
    · exact ha
    · split <;> (intro l hl; simp [Expr.fvarLeaves] at hl)
  | fvar _ _ _ => intro _ he; exact he
  | sort _ | const _ _ | lit _ => intro _ _ l hl; simp [Expr.instantiate1, Expr.fvarLeaves] at hl
  | app f x ihf ihx =>
    intro k he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihx (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro k he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihb (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | letE t v b _ iht ihv ihb =>
    intro k he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihv (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihb (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | proj _ _ s ihs =>
    intro k he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves] at hl
    exact ihs (fun l' hl' => he l' (by simp [Expr.fvarLeaves, hl'])) l hl

omit [SetTheory V] in
theorem fvarLeavesMatch_uInstPisWith {fvs : List (Expr md)} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, FvarLeavesMatch fvs a) →
      FvarLeavesMatch fvs e →
      uInstPisWith args e = some res →
      FvarLeavesMatch fvs res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ body _, res, ha, he, h =>
    fvarLeavesMatch_uInstPisWith (fun x hx => ha x (.tail _ hx))
      (fvarLeavesMatch_instantiate1 (ha a (.head _))
        (fun l hl => he l (by simp [Expr.fvarLeaves, hl]))) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by simp [uInstPisWith] at h

omit [SetTheory V] in
theorem fvarLeavesMatch_openPisAtFvars :
    ∀ {n : Nat} {base : List (Expr md)} {e : Expr md} {fvs : List (Expr md)} {rest : Expr md},
      openPisAtFvars n e base.length = some (fvs, rest) →
      FvarLeavesMatch base e →
      (∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv →
        FvarLeavesMatch (base ++ fvs.take i) fv.fvarTypeD) ∧
      FvarLeavesMatch (base ++ fvs) rest
  | 0, base, e, fvs, rest, ho, he => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨(fun _ _ h => nomatch h), by simpa using he⟩
  | n + 1, base, .forallE dom body _, fvs, rest, ho, he => by
    simp only [openPisAtFvars] at ho
    cases ho0 : openPisAtFvars n (body.instantiate1 (.fvar base.length dom)) (base.length + 1) with
    | none => rw [ho0] at ho; exact nomatch ho
    | some p =>
      obtain ⟨fvs0, rest0⟩ := p
      rw [ho0] at ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
      have hdomM : FvarLeavesMatch base dom := fun l hl => he l (by simp [Expr.fvarLeaves, hl])
      have hfvM : FvarLeavesMatch (base ++ [.fvar base.length dom]) (.fvar base.length dom) := by
        intro l hl
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨Expr.fvar base.length dom, by simp, rfl⟩
        · exact fvarLeavesMatch_mono_append hdomM l hl
      have hbodyM : FvarLeavesMatch (base ++ [Expr.fvar base.length dom])
          (body.instantiate1 (.fvar base.length dom)) :=
        fvarLeavesMatch_instantiate1 hfvM
          (fvarLeavesMatch_mono_append (fun l hl => he l (by simp [Expr.fvarLeaves, hl])))
      have ho0' : openPisAtFvars n (body.instantiate1 (.fvar base.length dom))
          (base ++ [Expr.fvar base.length dom]).length = some (fvs0, rest0) := by
        simpa using ho0
      obtain ⟨ihF, ihR⟩ := fvarLeavesMatch_openPisAtFvars ho0' hbodyM
      refine ⟨fun i fv hi => ?_, by simpa [List.append_assoc] using ihR⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; simpa [Expr.fvarTypeD] using hdomM
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hi
        have h1 := ihF i' fv hi
        simpa [List.take_succ_cons, List.append_assoc] using h1
  | _ + 1, _, .bvar _, _, _, ho, _ | _ + 1, _, .fvar _ _, _, _, ho, _
  | _ + 1, _, .sort _, _, _, ho, _ | _ + 1, _, .const _ _, _, _, ho, _
  | _ + 1, _, .app _ _, _, _, ho, _ | _ + 1, _, .lam _ _ _, _, _, ho, _
  | _ + 1, _, .letE _ _ _ _, _, _, ho, _ | _ + 1, _, .lit _, _, _, ho, _
  | _ + 1, _, .proj _ _ _, _, _, ho, _ => by simp [openPisAtFvars] at ho

omit [SetTheory V] in
theorem fvarLeavesMatch_targetAbs {params memberSynTys : List (Expr md)}
    {names : List (Key md)} {lvls : List Level}
    (hsyn : ∀ s ∈ memberSynTys, s.hasFvar = false)
    (hlen : names.length = memberSynTys.length) :
    ∀ {e : Expr md}, FvarLeavesMatch params e →
      FvarLeavesMatch (params ++ Ix.Kernel.targetHoles memberSynTys params.length)
        (Ix.Kernel.targetAbs names lvls (Ix.Kernel.targetHoles memberSynTys params.length) e) := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _ l hl; simp [Ix.Kernel.targetAbs, Expr.fvarLeaves] at hl
  | fvar _ _ _ => intro h; exact fvarLeavesMatch_mono_append h
  | const n us =>
    intro _
    unfold Ix.Kernel.targetAbs
    split
    · cases hf : names.findIdx? (· == n) with
      | none => intro l hl; simp [Expr.fvarLeaves] at hl
      | some t =>
        dsimp only
        have htLt : t < names.length := (findIdx?_eq_some_getElem hf).1
        have htSyn : t < memberSynTys.length := hlen ▸ htLt
        have hget : (Ix.Kernel.targetHoles memberSynTys params.length).getD t (.const n us) =
            .fvar (params.length + t) (memberSynTys.getD t default) := by
          unfold Ix.Kernel.targetHoles
          simp [List.getD_eq_getElem?_getD, htSyn]
        rw [hget]
        intro l hl
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · refine ⟨.fvar (params.length + t) (memberSynTys.getD t default), ?_, rfl⟩
          rw [List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, Ix.Kernel.targetHoles, List.getElem?_map,
            List.getElem?_range htSyn, Option.map_some]
        · have hmem : memberSynTys.getD t default ∈ memberSynTys := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htSyn, Option.getD_some]
            exact List.getElem_mem htSyn
          rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar (hsyn _ hmem)] at hl
          exact nomatch hl
    · intro l hl; simp [Expr.fvarLeaves] at hl
  | app f a ihf iha =>
    intro h l hl
    simp only [Ix.Kernel.targetAbs, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact iha (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro h l hl
    simp only [Ix.Kernel.targetAbs, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihb (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | letE t v b _ iht ihv ihb =>
    intro h l hl
    simp only [Ix.Kernel.targetAbs, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihv (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact ihb (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | proj _ _ s ihs =>
    intro h l hl
    simp only [Ix.Kernel.targetAbs, Expr.fvarLeaves] at hl
    exact ihs (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl

omit [SetTheory V] in
theorem looseBVarsBounded_targetAbs {names : List (Key md)} {lvls : List Level}
    {holes : List (Expr md)} (hholes : ∀ h ∈ holes, h.looseBVarsBounded 0 = true) :
    ∀ {e : Expr md} {k : Nat}, e.looseBVarsBounded k = true →
      (Ix.Kernel.targetAbs names lvls holes e).looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar _ => intro _ h; exact h
  | fvar _ _ _ | sort _ | lit _ => intro _ _; rfl
  | const n us =>
    intro k _
    unfold Ix.Kernel.targetAbs
    split
    · cases hf : names.findIdx? (· == n) with
      | none => rfl
      | some t =>
        dsimp only
        by_cases ht : t < holes.length
        · have hmem : holes.getD t (.const n us) ∈ holes := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
            exact List.getElem_mem ht
          exact Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le k) (hholes _ hmem)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht),
            Expr.looseBVarsBounded]
    · rfl
  | app f a ihf iha =>
    intro k h
    simp only [Ix.Kernel.targetAbs, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro k h
    simp only [Ix.Kernel.targetAbs, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro k h
    simp only [Ix.Kernel.targetAbs, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ s ihs =>
    intro k h
    simp only [Ix.Kernel.targetAbs, Expr.looseBVarsBounded] at h ⊢
    exact ihs h

/-- Structural relation between `e₁` (at fvar depth `nP + b`, bvar depth `c`) and `e₂`
(at fvar depth `nP + k + b`, bvar depth `c`) for `targetAbs`: parameters `< nP` stay fixed,
member constants `names[t]` at `lvls` map to hole `nP + t`, and opened binder fvars `nP + r`
(`r < b`) map to `nP + k + r`. -/
private inductive TargetAbsRel (names : List (Key md)) (lvls : List Level) (nP k : Nat) :
    Nat → Nat → Expr md → Expr md → Prop where
  | bvar {b c j : Nat} : j < c → TargetAbsRel names lvls nP k b c (.bvar j) (.bvar j)
  | sort {b c : Nat} {u : Level} : TargetAbsRel names lvls nP k b c (.sort u) (.sort u)
  | lit {b c : Nat} {l : Ix.Kernel.Literal} : TargetAbsRel names lvls nP k b c (.lit l) (.lit l)
  | fvarParam {b c idx : Nat} {ty₁ ty₂ : Expr md} :
      idx < nP → TargetAbsRel names lvls nP k b c (.fvar idx ty₁) (.fvar idx ty₂)
  | fvarBound {b c r : Nat} {ty₁ ty₂ : Expr md} :
      r < b → TargetAbsRel names lvls nP k b c (.fvar (nP + r) ty₁) (.fvar (nP + k + r) ty₂)
  | constHole {b c t : Nat} {n : Key md} {ty : Expr md} :
      t < names.length → names.getD t default = n →
      TargetAbsRel names lvls nP k b c (.const n lvls) (.fvar (nP + t) ty)
  | constSame {b c : Nat} {n : Key md} {us : List Level} :
      TargetAbsRel names lvls nP k b c (.const n us) (.const n us)
  | app {b c : Nat} {f₁ a₁ f₂ a₂ : Expr md} :
      TargetAbsRel names lvls nP k b c f₁ f₂ → TargetAbsRel names lvls nP k b c a₁ a₂ →
      TargetAbsRel names lvls nP k b c (.app f₁ a₁) (.app f₂ a₂)
  | lam {b c : Nat} {t₁ b₁ t₂ b₂ : Expr md} {m₁ m₂ : BinderMeta} :
      m₁.pw = m₂.pw →
      TargetAbsRel names lvls nP k b c t₁ t₂ →
      TargetAbsRel names lvls nP k b (c + 1) b₁ b₂ →
      TargetAbsRel names lvls nP k b c (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂)
  | forallE {b c : Nat} {t₁ b₁ t₂ b₂ : Expr md} {m₁ m₂ : BinderMeta} :
      m₁.pw = m₂.pw →
      TargetAbsRel names lvls nP k b c t₁ t₂ →
      TargetAbsRel names lvls nP k b (c + 1) b₁ b₂ →
      TargetAbsRel names lvls nP k b c (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂)
  | proj {b c i : Nat} {sn : Key md} {e₁ e₂ : Expr md} :
      TargetAbsRel names lvls nP k b c e₁ e₂ →
      TargetAbsRel names lvls nP k b c (.proj sn i e₁) (.proj sn i e₂)

omit [SetTheory V] in
private theorem targetAbsRel_mono_b {names : List (Key md)} {lvls : List Level} {nP k : Nat} :
    ∀ {b b' c : Nat} {e₁ e₂ : Expr md}, b ≤ b' →
      TargetAbsRel names lvls nP k b c e₁ e₂ → TargetAbsRel names lvls nP k b' c e₁ e₂
  | _, _, _, _, _, _, .bvar hj => .bvar hj
  | _, _, _, _, _, _, .sort => .sort
  | _, _, _, _, _, _, .lit => .lit
  | _, _, _, _, _, _, .fvarParam h => .fvarParam h
  | _, _, _, _, _, hle, .fvarBound hr => .fvarBound (Nat.lt_of_lt_of_le hr hle)
  | _, _, _, _, _, _, .constHole ht hn => .constHole ht hn
  | _, _, _, _, _, _, .constSame => .constSame
  | _, _, _, _, _, hle, .app hf ha => .app (targetAbsRel_mono_b hle hf) (targetAbsRel_mono_b hle ha)
  | _, _, _, _, _, hle, .lam hp ht hb => .lam hp (targetAbsRel_mono_b hle ht) (targetAbsRel_mono_b hle hb)
  | _, _, _, _, _, hle, .forallE hp ht hb =>
      .forallE hp (targetAbsRel_mono_b hle ht) (targetAbsRel_mono_b hle hb)
  | _, _, _, _, _, hle, .proj he => .proj (targetAbsRel_mono_b hle he)

omit [SetTheory V] in
private theorem targetAbsRel_instantiate1 {names : List (Key md)} {lvls : List Level}
    {nP k b : Nat} {ty₁ ty₂ : Expr md} :
    ∀ {c idx : Nat} {e₁ e₂ : Expr md}, idx ≤ c →
      TargetAbsRel names lvls nP k b (c + 1) e₁ e₂ →
      TargetAbsRel names lvls nP k (b + 1) c
        (e₁.instantiate1 (.fvar (nP + b) ty₁) idx)
        (e₂.instantiate1 (.fvar (nP + k + b) ty₂) idx)
  | c, idx, _, _, hle, .bvar hj => by
    unfold Expr.instantiate1
    split
    · exact .fvarBound (Nat.lt_succ_self b)
    · rename_i hne
      split
      · rename_i hgt
        exact .bvar (by omega)
      · rename_i hnotgt
        exact .bvar (by omega)
  | _, _, _, _, _, .sort => .sort
  | _, _, _, _, _, .lit => .lit
  | _, _, _, _, _, .fvarParam h => .fvarParam h
  | _, _, _, _, _, .fvarBound hr => .fvarBound (Nat.lt_succ_of_lt hr)
  | _, _, _, _, _, .constHole ht hn => .constHole ht hn
  | _, _, _, _, _, .constSame => .constSame
  | _, _, _, _, hle, .app hf ha =>
      .app (targetAbsRel_instantiate1 hle hf) (targetAbsRel_instantiate1 hle ha)
  | _, _, _, _, hle, .lam hp ht hb =>
      .lam hp (targetAbsRel_instantiate1 hle ht) (targetAbsRel_instantiate1 (Nat.succ_le_succ hle) hb)
  | _, _, _, _, hle, .forallE hp ht hb =>
      .forallE hp (targetAbsRel_instantiate1 hle ht) (targetAbsRel_instantiate1 (Nat.succ_le_succ hle) hb)
  | _, _, _, _, hle, .proj he => .proj (targetAbsRel_instantiate1 hle he)

omit [SetTheory V] in
private theorem letFree_of_denoteMeta {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} (e : Expr md) {ea : AnnotTerm}
    (h : denoteMeta acval env φ d e = some ea) : Ix.Kernel.Semantics.letFree e = true := by
  match e with
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .letE _ _ _ _ => rw [denoteMeta.eq_def] at h; exact nomatch h
  | .app f a =>
    simp only [denoteMeta, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨fa, hfa, aa, haa, _⟩ := h
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true]
    exact ⟨letFree_of_denoteMeta f hfa, letFree_of_denoteMeta a haa⟩
  | .lam ty body _ | .forallE ty body _ =>
    simp only [denoteMeta, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ta, hta, ba, hba, _⟩ := h
    have hlfT := letFree_of_denoteMeta ty hta
    have hlfB := letFree_of_denoteMeta (body.instantiate1 (.fvar d ty)) hba
    have hlfB' : Ix.Kernel.Semantics.letFree body = true := by
      have go : ∀ (x : Expr md) (c : Nat),
          Ix.Kernel.Semantics.letFree (x.instantiate1 (.fvar d ty) c) = true →
          Ix.Kernel.Semantics.letFree x = true := by
        intro x
        induction x with
        | bvar _ | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
        | letE _ _ _ _ => intro _ h0; simp [Expr.instantiate1, Ix.Kernel.Semantics.letFree] at h0
        | app f a ihf iha =>
          intro c h0
          simp only [Expr.instantiate1, Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at h0 ⊢
          exact ⟨ihf c h0.1, iha c h0.2⟩
        | lam t b _ iht ihb | forallE t b _ iht ihb =>
          intro c h0
          simp only [Expr.instantiate1, Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at h0 ⊢
          exact ⟨iht c h0.1, ihb (c + 1) h0.2⟩
        | proj _ _ s ihs =>
          intro c h0
          simp only [Expr.instantiate1, Ix.Kernel.Semantics.letFree] at h0 ⊢
          exact ihs c h0
      exact go body 0 hlfB
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true]
    exact ⟨hlfT, hlfB'⟩
  | .proj _ _ s =>
    obtain ⟨sa, hsa, _⟩ := denoteMeta_proj_inv h
    simp only [Ix.Kernel.Semantics.letFree]
    exact letFree_of_denoteMeta s hsa
termination_by e.sizeB
decreasing_by all_goals (simp [Expr.sizeB, Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]; try omega)

omit [SetTheory V] in
private theorem targetAbsRel_of_targetAbs {names : List (Key md)} {lvls : List Level}
    {holes : List (Expr md)} {nP : Nat}
    (hhl : holes.length = names.length)
    (hholes : ∀ t, t < names.length → ∃ ty, holes[t]? = some (.fvar (nP + t) ty)) :
    ∀ {e : Expr md} {c : Nat},
      e.fvarsBelow nP → e.looseBVarsBounded c = true →
      Ix.Kernel.Semantics.letFree e = true →
      TargetAbsRel names lvls nP names.length 0 c e (Ix.Kernel.targetAbs names lvls holes e)
  | .bvar j, c, _, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    exact .bvar hlb
  | .fvar idx _, _, hfb, _, _ => .fvarParam hfb
  | .sort _, _, _, _, _ => .sort
  | .lit _, _, _, _, _ => .lit
  | .const n us, _, _, _, _ => by
    unfold Ix.Kernel.targetAbs
    split
    · rename_i heq
      have hus : us = lvls := eq_of_beq heq
      subst hus
      cases hf : names.findIdx? (· == n) with
      | none => exact .constSame
      | some t =>
        dsimp only
        obtain ⟨htLt, htGet⟩ := findIdx?_eq_some_getElem hf
        obtain ⟨ty, hty⟩ := hholes t htLt
        have hget : holes.getD t (.const n us) = .fvar (nP + t) ty := by
          simp [List.getD_eq_getElem?_getD, hty]
        rw [hget]
        refine .constHole htLt ?_
        simp [List.getD_eq_getElem?_getD, htGet]
    · exact .constSame
  | .app f a, _, hfb, hlb, hlf => by
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlf
    exact .app (targetAbsRel_of_targetAbs hhl hholes hfb.1 hlb.1 hlf.1)
      (targetAbsRel_of_targetAbs hhl hholes hfb.2 hlb.2 hlf.2)
  | .lam t b _, _, hfb, hlb, hlf => by
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlf
    exact .lam rfl (targetAbsRel_of_targetAbs hhl hholes hfb.1 hlb.1 hlf.1)
      (targetAbsRel_of_targetAbs hhl hholes hfb.2 hlb.2 hlf.2)
  | .forallE t b _, _, hfb, hlb, hlf => by
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlf
    exact .forallE rfl (targetAbsRel_of_targetAbs hhl hholes hfb.1 hlb.1 hlf.1)
      (targetAbsRel_of_targetAbs hhl hholes hfb.2 hlb.2 hlf.2)
  | .letE _ _ _ _, _, _, _, hlf => by simp [Ix.Kernel.Semantics.letFree] at hlf
  | .proj _ _ e, _, hfb, hlb, hlf => .proj (targetAbsRel_of_targetAbs hhl hholes hfb hlb hlf)

theorem projAV_wd_interp {k : Nat} {x y : AnnotTerm} {ρ₁ ρ₂ : Nat → V}
    (hwd : WellDenotedV V ρ₂ y ↔ WellDenotedV V ρ₁ x)
    (heq : interp V ρ₂ y = interp V ρ₁ x) :
    (WellDenotedV V ρ₂ (projAV k y) ↔ WellDenotedV V ρ₁ (projAV k x)) ∧
    interp V ρ₂ (projAV k y) = interp V ρ₁ (projAV k x) := by
  induction k generalizing x y with
  | zero =>
    simp only [projAV, WellDenotedV, WellDenoted_fst, AnnotValid_fst, interp_fst, heq]
    exact ⟨⟨fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hwd.mp ⟨hw, hv⟩).1, hsig⟩, (hwd.mp ⟨hw, hv⟩).2⟩,
            fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hwd.mpr ⟨hw, hv⟩).1, hsig⟩, (hwd.mpr ⟨hw, hv⟩).2⟩⟩, trivial⟩
  | succ k ih =>
    simp only [projAV]
    refine ih (x := .snd x) (y := .snd y) ?_ (by simp only [interp_snd, heq])
    simp only [WellDenotedV, WellDenoted_snd, AnnotValid_snd, heq]
    exact ⟨fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hwd.mp ⟨hw, hv⟩).1, hsig⟩, (hwd.mp ⟨hw, hv⟩).2⟩,
           fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hwd.mpr ⟨hw, hv⟩).1, hsig⟩, (hwd.mpr ⟨hw, hv⟩).2⟩⟩

/-- Reading, `WellDenotedV`, and `interp` agreement across `TargetAbsRel` at `c = 0`. -/
private theorem denoteMeta_targetAbsRel_wd_interp {μ : CheckMode} {env : Env md}
    (mp : EnvModelM V μ env) {φ : LevelParam → Nat}
    {names : List (Key md)} {lps : List LevelParam} {nP : Nat} {σ : Nat → V}
    (hfind : ∀ t, t < names.length → ∃ cv caps,
      env.find? (names.getD t default) = some (.indInfo cv caps) ∧ cv.levelParams = lps)
    (hσ : ∀ t, t < names.length →
      σ (nP + t) = interp V (fun _ => empty) (mp.base2.acval (names.getD t default) φ))
    {b : Nat} (e₁ : Expr md) {e₂ : Expr md} {ea₁ : AnnotTerm}
    (hrel : TargetAbsRel names (lps.map .param) nP names.length b 0 e₁ e₂)
    (hden : denoteMeta mp.base2.acval env φ (nP + b) e₁ = some ea₁) :
    ∃ ea₂ : AnnotTerm,
      denoteMeta mp.base2.acval env φ (nP + names.length + b) e₂ = some ea₂ ∧
      ∀ (vs : List V), vs.length = b →
        (WellDenotedV V (consList vs (fun i => σ (nP + names.length - 1 - i))) ea₂ ↔
          WellDenotedV V (consList vs (fun i => σ (nP - 1 - i))) ea₁) ∧
        interp V (consList vs (fun i => σ (nP + names.length - 1 - i))) ea₂ =
          interp V (consList vs (fun i => σ (nP - 1 - i))) ea₁ := by
  match hrel with
  | .bvar hj => exact absurd hj (Nat.not_lt_zero _)
  | .sort =>
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden
    exact ⟨.sort _, rfl, fun _ _ => ⟨Iff.rfl, rfl⟩⟩
  | .lit (l := l) =>
    have hden' : denoteMeta mp.base2.acval env φ (nP + names.length + b) (.lit l) = some ea₁ := by
      cases l <;> simpa [denoteMeta] using hden
    have h0 : denoteMeta mp.base2.acval env φ 0 (.lit l) = some ea₁ := by
      cases l <;> simpa [denoteMeta] using hden
    refine ⟨ea₁, hden', fun vs _ => ?_⟩
    have hcl : Term.Closed ea₁.erase :=
      denoteMeta_bvarsBelow mp.base2 (by simp [Expr.WScoped]) rfl h0
    have hnb : NoBVar (fun _ => True) ea₁ :=
      NoBVar_of_bvarsBelow hcl (fun _ _ => Nat.zero_le _)
    refine ⟨?_, interp_eq_of_closed hcl _ _⟩
    unfold WellDenotedV
    rw [WellDenoted_congr_noBVar ea₁ hnb (fun _ h => absurd trivial h),
        AnnotValid_congr_noBVar ea₁ hnb (fun _ h => absurd trivial h)]
  | .fvarParam (idx := idx) hidx =>
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden
    refine ⟨.bvar (nP + names.length + b - 1 - idx), rfl, fun vs hlen => ?_⟩
    refine ⟨by unfold WellDenotedV; simp, ?_⟩
    rw [interp_bvar, interp_bvar,
      consList_get_ge vs _ _ (by omega), consList_get_ge vs _ _ (by omega)]
    congr 1; omega
  | .fvarBound (r := r) hr =>
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden
    refine ⟨.bvar (nP + names.length + b - 1 - (nP + names.length + r)), rfl, fun vs hlen => ?_⟩
    refine ⟨by unfold WellDenotedV; simp, ?_⟩
    have hsub1 : nP + names.length + b - 1 - (nP + names.length + r) = b - 1 - r := by omega
    have hsub2 : nP + b - 1 - (nP + r) = b - 1 - r := by omega
    rw [interp_bvar, interp_bvar, hsub1, hsub2]
    exact consList_get_lt vs _ _ _ (by omega)
  | .constHole (t := t) (n := n) ht hn =>
    obtain ⟨cv, caps, hf, hlps⟩ := hfind t ht
    rw [hn] at hf
    simp only [denoteMeta, hf, ConstantInfo.toConstantVal, hlps, List.length_map,
      ↓reduceIte, Option.some.injEq] at hden ⊢
    subst hden
    refine ⟨.bvar (nP + names.length + b - 1 - (nP + t)), rfl, fun vs hlen => ?_⟩
    have hwdC : WellDenotedV V (consList vs (fun i => σ (nP - 1 - i)))
        (mp.base2.acval n (Level.substFn φ lps (lps.map Level.param))) :=
      ⟨mp.base2.acval_wellDenoted _ _ _, mp.acval_validV _ _ _⟩
    refine ⟨⟨fun _ => hwdC, fun _ => by unfold WellDenotedV; simp⟩, ?_⟩
    rw [interp_bvar, consList_get_ge vs _ _ (by omega)]
    rw [show nP + names.length - 1 - (nP + names.length + b - 1 - (nP + t) - vs.length) = nP + t by omega]
    rw [hσ t ht, hn, Ix.Kernel.Level.substFn_param_self]
    exact interp_eq_of_closed (mp.base2.cval_closed _ _) _ _
  | .constSame (n := n) (us := us) =>
    have hden' : denoteMeta mp.base2.acval env φ (nP + names.length + b) (.const n us) = some ea₁ := by
      simpa [denoteMeta] using hden
    have h0 : denoteMeta mp.base2.acval env φ 0 (.const n us) = some ea₁ := by
      simpa [denoteMeta] using hden
    refine ⟨ea₁, hden', fun vs _ => ?_⟩
    have hcl : Term.Closed ea₁.erase :=
      denoteMeta_bvarsBelow mp.base2 (by simp [Expr.WScoped]) rfl h0
    have hnb : NoBVar (fun _ => True) ea₁ :=
      NoBVar_of_bvarsBelow hcl (fun _ _ => Nat.zero_le _)
    refine ⟨?_, interp_eq_of_closed hcl _ _⟩
    unfold WellDenotedV
    rw [WellDenoted_congr_noBVar ea₁ hnb (fun _ h => absurd trivial h),
        AnnotValid_congr_noBVar ea₁ hnb (fun _ h => absurd trivial h)]
  | .app hf ha =>
    simp only [denoteMeta, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hden
    obtain ⟨fa₁, hfa₁, aa₁, haa₁, rfl⟩ := hden
    obtain ⟨fa₂, hfa₂, ihf⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ hf hfa₁
    obtain ⟨aa₂, haa₂, iha⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ ha haa₁
    refine ⟨.app fa₂ aa₂, by simp only [denoteMeta, hfa₂, haa₂]; rfl, fun vs hlen => ?_⟩
    obtain ⟨hwf, heqf⟩ := ihf vs hlen
    obtain ⟨hwa, heqa⟩ := iha vs hlen
    refine ⟨?_, by simp only [interp_app, heqf, heqa]⟩
    simp only [WellDenotedV, WellDenoted_app, AnnotValid_app, heqf, heqa]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨⟨(hwf.mp ⟨h1, h4⟩).1, (hwa.mp ⟨h2, h5⟩).1, h3⟩,
            (hwf.mp ⟨h1, h4⟩).2, (hwa.mp ⟨h2, h5⟩).2⟩,
           fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨⟨(hwf.mpr ⟨h1, h4⟩).1, (hwa.mpr ⟨h2, h5⟩).1, h3⟩,
            (hwf.mpr ⟨h1, h4⟩).2, (hwa.mpr ⟨h2, h5⟩).2⟩⟩
  | .lam (t₁ := t₁) (t₂ := t₂) (m₂ := m₂) hpw ht hb =>
    simp only [denoteMeta, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hden
    obtain ⟨ta₁, hta₁, ba₁, hba₁, rfl⟩ := hden
    obtain ⟨ta₂, hta₂, iht⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ ht hta₁
    have hbInst := targetAbsRel_instantiate1 (ty₁ := t₁) (ty₂ := t₂) (Nat.le_refl 0) hb
    obtain ⟨ba₂, hba₂, ihb⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ hbInst
      (by rwa [Nat.add_assoc] at hba₁)
    refine ⟨.lam (pwBit φ m₂.pw) ta₂ ba₂,
      by simp only [denoteMeta, Bind.bind, hta₂, Option.bind_some]; rw [Nat.add_assoc, hba₂]; rfl,
      fun vs hlen => ?_⟩
    obtain ⟨hwt, heqt⟩ := iht vs hlen
    have ihb' : ∀ x : V,
        (WellDenotedV V (cons x (consList vs (fun i => σ (nP + names.length - 1 - i)))) ba₂ ↔
          WellDenotedV V (cons x (consList vs (fun i => σ (nP - 1 - i)))) ba₁) ∧
        interp V (cons x (consList vs (fun i => σ (nP + names.length - 1 - i)))) ba₂ =
          interp V (cons x (consList vs (fun i => σ (nP - 1 - i)))) ba₁ := by
      intro x
      have h1 := ihb (vs ++ [x]) (by simp [hlen])
      rwa [consList_append, consList_append] at h1
    refine ⟨?_, ?_⟩
    · simp only [WellDenotedV, WellDenoted_lam, AnnotValid_lam, hpw, heqt]
      constructor
      · rintro ⟨⟨htw, hbw, B, hB, hz⟩, htv, hbv⟩
        refine ⟨⟨(hwt.mp ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).1,
          B, fun x hx => by rw [← (ihb' x).2]; exact hB x hx, hz⟩,
          (hwt.mp ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).2⟩
      · rintro ⟨⟨htw, hbw, B, hB, hz⟩, htv, hbv⟩
        refine ⟨⟨(hwt.mpr ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).1,
          B, fun x hx => by rw [(ihb' x).2]; exact hB x hx, hz⟩,
          (hwt.mpr ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).2⟩
    · simp only [interp_lam, hpw, heqt]
      exact lamR_congr fun x _ => (ihb' x).2
  | .forallE (t₁ := t₁) (t₂ := t₂) (m₂ := m₂) hpw ht hb =>
    simp only [denoteMeta, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hden
    obtain ⟨ta₁, hta₁, ba₁, hba₁, rfl⟩ := hden
    obtain ⟨ta₂, hta₂, iht⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ ht hta₁
    have hbInst := targetAbsRel_instantiate1 (ty₁ := t₁) (ty₂ := t₂) (Nat.le_refl 0) hb
    obtain ⟨ba₂, hba₂, ihb⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ hbInst
      (by rwa [Nat.add_assoc] at hba₁)
    refine ⟨.pi 0 (pwBit φ m₂.pw) ta₂ ba₂,
      by simp only [denoteMeta, Bind.bind, hta₂, Option.bind_some]; rw [Nat.add_assoc, hba₂]; rfl,
      fun vs hlen => ?_⟩
    obtain ⟨hwt, heqt⟩ := iht vs hlen
    have ihb' : ∀ x : V,
        (WellDenotedV V (cons x (consList vs (fun i => σ (nP + names.length - 1 - i)))) ba₂ ↔
          WellDenotedV V (cons x (consList vs (fun i => σ (nP - 1 - i)))) ba₁) ∧
        interp V (cons x (consList vs (fun i => σ (nP + names.length - 1 - i)))) ba₂ =
          interp V (cons x (consList vs (fun i => σ (nP - 1 - i)))) ba₁ := by
      intro x
      have h1 := ihb (vs ++ [x]) (by simp [hlen])
      rwa [consList_append, consList_append] at h1
    refine ⟨?_, ?_⟩
    · simp only [WellDenotedV, WellDenoted_pi, AnnotValid_pi, hpw, heqt]
      constructor
      · rintro ⟨⟨htw, hbw⟩, htv, hbv, h0⟩
        refine ⟨⟨(hwt.mp ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).1⟩,
          (hwt.mp ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).2,
          fun hz x hx => by rw [← (ihb' x).2]; exact h0 hz x hx⟩
      · rintro ⟨⟨htw, hbw⟩, htv, hbv, h0⟩
        refine ⟨⟨(hwt.mpr ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).1⟩,
          (hwt.mpr ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).2,
          fun hz x hx => by rw [(ihb' x).2]; exact h0 hz x hx⟩
    · simp only [interp_pi, hpw, heqt]
      exact piR_congr fun x _ => (ihb' x).2
  | @TargetAbsRel.proj _ _ _ _ _ _ _ i sn _ _ he =>
    obtain ⟨sa₁, hsa₁, hcase⟩ := denoteMeta_proj_inv hden
    obtain ⟨sa₂, hsa₂, ihe⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ _ he hsa₁
    rcases hcase with ⟨entry, hfp, hproj⟩ | ⟨hfp, hproj⟩
    · simp only [projNodeAV?] at hproj
      split at hproj
      · rename_i hle
        simp only [Option.some.injEq] at hproj
        subst hproj
        refine ⟨projAV (i + entry.off) sa₂, ?_, fun vs hlen => ?_⟩
        · simp only [denoteMeta, hsa₂, hfp, projNodeAV?, hle, ↓reduceIte]; rfl
        · exact projAV_wd_interp (ihe vs hlen).1 (ihe vs hlen).2
      · rename_i hgt
        split at hproj
        · rename_i hsome
          simp only [Option.some.injEq] at hproj
          subst hproj
          refine ⟨AnnotTerm.chain (fun n => mp.base2.acval (Ix.Kernel.projChainKey sn i) (fun _ => n)) sa₂,
            ?_, fun vs hlen => ?_⟩
          · simp only [denoteMeta, hsa₂, hfp, projNodeAV?, hgt, hsome, ↓reduceIte]; rfl
          · obtain ⟨hws, heqs⟩ := ihe vs hlen
            refine ⟨?_, ?_⟩
            · simp only [WellDenotedV, WellDenoted_chain, AnnotValid_chain]
              have hcm : ∀ ρ n, WellDenotedV V ρ
                  (mp.base2.acval (Ix.Kernel.projChainKey sn i) (fun _ => n)) :=
                fun ρ n => ⟨mp.base2.acval_wellDenoted _ _ _, mp.acval_validV _ _ _⟩
              exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ => ⟨⟨fun n => (hcm _ n).1, (hws.mp ⟨h1, h2⟩).1⟩,
                      fun n => (hcm _ n).2, (hws.mp ⟨h1, h2⟩).2⟩,
                     fun ⟨⟨_, h1⟩, _, h2⟩ => ⟨⟨fun n => (hcm _ n).1, (hws.mpr ⟨h1, h2⟩).1⟩,
                      fun n => (hcm _ n).2, (hws.mpr ⟨h1, h2⟩).2⟩⟩
            · simp only [interp_chain, heqs]
              congr 1; funext n
              exact interp_eq_of_closed (mp.base2.cval_closed _ _) _ _
        · exact nomatch hproj
    · rcases i with _ | _ | _
      · simp only [AnnotTerm.projPair?, Option.some.injEq] at hproj
        subst hproj
        refine ⟨.fst sa₂, by simp only [denoteMeta, hsa₂, hfp, AnnotTerm.projPair?]; rfl,
          fun vs hlen => projAV_wd_interp (k := 0) (ihe vs hlen).1 (ihe vs hlen).2⟩
      · simp only [AnnotTerm.projPair?, Option.some.injEq] at hproj
        subst hproj
        refine ⟨.snd sa₂, by simp only [denoteMeta, hsa₂, hfp, AnnotTerm.projPair?]; rfl,
          fun vs hlen => ?_⟩
        obtain ⟨hws, heqs⟩ := ihe vs hlen
        simp only [WellDenotedV, WellDenoted_snd, AnnotValid_snd, interp_snd, heqs]
        exact ⟨⟨fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hws.mp ⟨hw, hv⟩).1, hsig⟩, (hws.mp ⟨hw, hv⟩).2⟩,
                fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hws.mpr ⟨hw, hv⟩).1, hsig⟩, (hws.mpr ⟨hw, hv⟩).2⟩⟩, trivial⟩
      · simp [AnnotTerm.projPair?] at hproj
termination_by e₁.sizeB
decreasing_by all_goals (simp [Expr.sizeB, Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]; try omega)

/-- Clean top-level bridge for `targetAbs`: if `d` is `fvarsBelow nP`, `looseBVarsBounded 0`,
and reads at depth `nP` to `dA`, then `targetAbs names (lps.map .param) holes d` reads at depth
`nP + names.length` to `dAbsA` with identical `WellDenotedV` and `interp` whenever hole `nP + t`
holds the true member former `interp (acval (names[t]) φ)`. -/
theorem denoteMeta_targetAbs_wd_interp {μ : CheckMode} {env : Env md}
    (mp : EnvModelM V μ env) {φ : LevelParam → Nat}
    {names : List (Key md)} {lps : List LevelParam} {holes : List (Expr md)}
    {nP : Nat} {σ : Nat → V} {d : Expr md} {dA : AnnotTerm}
    (hhl : holes.length = names.length)
    (hholes : ∀ t, t < names.length → ∃ ty, holes[t]? = some (.fvar (nP + t) ty))
    (hfind : ∀ t, t < names.length → ∃ cv caps,
      env.find? (names.getD t default) = some (.indInfo cv caps) ∧ cv.levelParams = lps)
    (hσ : ∀ t, t < names.length →
      σ (nP + t) = interp V (fun _ => empty) (mp.base2.acval (names.getD t default) φ))
    (hfb : d.fvarsBelow nP) (hlb : d.looseBVarsBounded 0 = true)
    (hden : denoteMeta mp.base2.acval env φ nP d = some dA) :
    ∃ dAbsA : AnnotTerm,
      denoteMeta mp.base2.acval env φ (nP + names.length)
        (Ix.Kernel.targetAbs names (lps.map .param) holes d) = some dAbsA ∧
      (WellDenotedV V (fun i => σ (nP + names.length - 1 - i)) dAbsA ↔
        WellDenotedV V (fun i => σ (nP - 1 - i)) dA) ∧
      interp V (fun i => σ (nP + names.length - 1 - i)) dAbsA =
        interp V (fun i => σ (nP - 1 - i)) dA := by
  have hrel := targetAbsRel_of_targetAbs (lvls := lps.map .param) hhl hholes hfb hlb
    (letFree_of_denoteMeta d hden)
  obtain ⟨dAbsA, hdenA, hwi⟩ := denoteMeta_targetAbsRel_wd_interp mp hfind hσ d hrel hden
  exact ⟨dAbsA, hdenA, by simpa [consList] using hwi [] rfl⟩

/-! ### 5.1.3: Helper `openPisAtFvars_of_stripPis_sort` & local `#1700` hygiene bundle -/

omit [SetTheory V] in
theorem openPisAtFvars_of_stripPis_sort :
    ∀ {n d : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ os : List (Expr md), openPisAtFvars n e d = some (os, .sort s)
  | 0, _, .sort _, _, _, h => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hs⟩ := h
    obtain rfl := Expr.sort.inj hs
    exact ⟨[], rfl⟩
  | 0, _, .bvar _, _, _, h | 0, _, .fvar _ _, _, _, h | 0, _, .const _ _, _, _, h
  | 0, _, .app _ _, _, _, h | 0, _, .lam _ _ _, _, _, h | 0, _, .forallE _ _ _, _, _, h
  | 0, _, .letE _ _ _ _, _, _, h | 0, _, .lit _, _, _, h | 0, _, .proj _ _ _, _, _, h => by
    simp [Ix.Kernel.Expr.stripPis] at h
  | n + 1, d, .forallE dom body _, _, s, h => by
    simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs0, bd0⟩, h0, heq⟩ := h
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    have hinst := stripPis_instantiate1_exact (k := 0) (v := .fvar d dom) h0
    simp only [Expr.instantiate1] at hinst
    obtain ⟨os0, hos0⟩ := openPisAtFvars_of_stripPis_sort (d := d + 1) hinst
    exact ⟨.fvar d dom :: os0, by simp [openPisAtFvars, hos0]⟩
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Ix.Kernel.Expr.stripPis] at h

/-! ### 5.1.4: Root block `D₀` extraction & alias-aware former reading -/


omit [SetTheory V] in
theorem ExprEqPW.looseBVarsBounded :
    ∀ {e₁ e₂ : Expr md}, ExprEqPW e₁ e₂ → ∀ k, e₁.looseBVarsBounded k = e₂.looseBVarsBounded k
  | .bvar _, .bvar _, h, _ => by cases h; rfl
  | .fvar _ _, .fvar _ _, _, _ => rfl
  | .sort _, .sort _, _, _ => rfl
  | .const _ _, .const _ _, _, _ => rfl
  | .lit _, .lit _, _, _ => rfl
  | .app _ _, .app _ _, h, k => by
    simp only [Expr.looseBVarsBounded, ExprEqPW.looseBVarsBounded h.1 k, ExprEqPW.looseBVarsBounded h.2 k]
  | .lam _ _ _, .lam _ _ _, h, k => by
    simp only [Expr.looseBVarsBounded, ExprEqPW.looseBVarsBounded h.1 k, ExprEqPW.looseBVarsBounded h.2.1 (k + 1)]
  | .forallE _ _ _, .forallE _ _ _, h, k => by
    simp only [Expr.looseBVarsBounded, ExprEqPW.looseBVarsBounded h.1 k, ExprEqPW.looseBVarsBounded h.2.1 (k + 1)]
  | .letE _ _ _ _, .letE _ _ _ _, h, k => by
    simp only [Expr.looseBVarsBounded, ExprEqPW.looseBVarsBounded h.1 k,
      ExprEqPW.looseBVarsBounded h.2.1 k, ExprEqPW.looseBVarsBounded h.2.2 (k + 1)]
  | .proj _ _ _, .proj _ _ _, h, k => ExprEqPW.looseBVarsBounded h.2.2 k
  | .bvar _, .fvar _ _, h, _ | .bvar _, .sort _, h, _ | .bvar _, .const _ _, h, _ | .bvar _, .app _ _, h, _
  | .bvar _, .lam _ _ _, h, _ | .bvar _, .forallE _ _ _, h, _ | .bvar _, .letE _ _ _ _, h, _ | .bvar _, .lit _, h, _ | .bvar _, .proj _ _ _, h, _
  | .fvar _ _, .bvar _, h, _ | .fvar _ _, .sort _, h, _ | .fvar _ _, .const _ _, h, _ | .fvar _ _, .app _ _, h, _
  | .fvar _ _, .lam _ _ _, h, _ | .fvar _ _, .forallE _ _ _, h, _ | .fvar _ _, .letE _ _ _ _, h, _ | .fvar _ _, .lit _, h, _ | .fvar _ _, .proj _ _ _, h, _
  | .sort _, .bvar _, h, _ | .sort _, .fvar _ _, h, _ | .sort _, .const _ _, h, _ | .sort _, .app _ _, h, _
  | .sort _, .lam _ _ _, h, _ | .sort _, .forallE _ _ _, h, _ | .sort _, .letE _ _ _ _, h, _ | .sort _, .lit _, h, _ | .sort _, .proj _ _ _, h, _
  | .const _ _, .bvar _, h, _ | .const _ _, .fvar _ _, h, _ | .const _ _, .sort _, h, _ | .const _ _, .app _ _, h, _
  | .const _ _, .lam _ _ _, h, _ | .const _ _, .forallE _ _ _, h, _ | .const _ _, .letE _ _ _ _, h, _ | .const _ _, .lit _, h, _ | .const _ _, .proj _ _ _, h, _
  | .app _ _, .bvar _, h, _ | .app _ _, .fvar _ _, h, _ | .app _ _, .sort _, h, _ | .app _ _, .const _ _, h, _
  | .app _ _, .lam _ _ _, h, _ | .app _ _, .forallE _ _ _, h, _ | .app _ _, .letE _ _ _ _, h, _ | .app _ _, .lit _, h, _ | .app _ _, .proj _ _ _, h, _
  | .lam _ _ _, .bvar _, h, _ | .lam _ _ _, .fvar _ _, h, _ | .lam _ _ _, .sort _, h, _ | .lam _ _ _, .const _ _, h, _
  | .lam _ _ _, .app _ _, h, _ | .lam _ _ _, .forallE _ _ _, h, _ | .lam _ _ _, .letE _ _ _ _, h, _ | .lam _ _ _, .lit _, h, _ | .lam _ _ _, .proj _ _ _, h, _
  | .forallE _ _ _, .bvar _, h, _ | .forallE _ _ _, .fvar _ _, h, _ | .forallE _ _ _, .sort _, h, _ | .forallE _ _ _, .const _ _, h, _
  | .forallE _ _ _, .app _ _, h, _ | .forallE _ _ _, .lam _ _ _, h, _ | .forallE _ _ _, .letE _ _ _ _, h, _ | .forallE _ _ _, .lit _, h, _ | .forallE _ _ _, .proj _ _ _, h, _
  | .letE _ _ _ _, .bvar _, h, _ | .letE _ _ _ _, .fvar _ _, h, _ | .letE _ _ _ _, .sort _, h, _ | .letE _ _ _ _, .const _ _, h, _
  | .letE _ _ _ _, .app _ _, h, _ | .letE _ _ _ _, .lam _ _ _, h, _ | .letE _ _ _ _, .forallE _ _ _, h, _ | .letE _ _ _ _, .lit _, h, _ | .letE _ _ _ _, .proj _ _ _, h, _
  | .lit _, .bvar _, h, _ | .lit _, .fvar _ _, h, _ | .lit _, .sort _, h, _ | .lit _, .const _ _, h, _
  | .lit _, .app _ _, h, _ | .lit _, .lam _ _ _, h, _ | .lit _, .forallE _ _ _, h, _ | .lit _, .letE _ _ _ _, h, _ | .lit _, .proj _ _ _, h, _
  | .proj _ _ _, .bvar _, h, _ | .proj _ _ _, .fvar _ _, h, _ | .proj _ _ _, .sort _, h, _ | .proj _ _ _, .const _ _, h, _
  | .proj _ _ _, .app _ _, h, _ | .proj _ _ _, .lam _ _ _, h, _ | .proj _ _ _, .forallE _ _ _, h, _ | .proj _ _ _, .letE _ _ _ _, h, _ | .proj _ _ _, .lit _, h, _ =>
    False.elim h

omit [SetTheory V] in
theorem ExprEqPW.openPis :
    ∀ {n d : Nat} {e₁ e₂ : Expr md} {xs₁ : List (Expr md)} {leaf₁ : Expr md},
      ExprEqPW e₁ e₂ →
      openPisAtFvars n e₁ d = some (xs₁, leaf₁) →
      ∃ xs₂ leaf₂,
        openPisAtFvars n e₂ d = some (xs₂, leaf₂) ∧
        (∀ (q : Nat) fv₁ fv₂, xs₁[q]? = some fv₁ → xs₂[q]? = some fv₂ →
          ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD) ∧
        ExprEqPW leaf₁ leaf₂
  | 0, _, _, _, _, _, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨[], _, rfl, (fun _ _ _ h _ => nomatch h), he⟩
  | n + 1, d, e₁, e₂, xs₁, leaf₁, he, hop => by
    cases e₁ with
    | forallE t₁ b₁ m₁ =>
      cases e₂ with
      | forallE t₂ b₂ m₂ =>
        obtain ⟨ht, hb, _⟩ := he
        unfold openPisAtFvars at hop
        cases h1 : openPisAtFvars n (b₁.instantiate1 (.fvar d t₁)) (d + 1) with
        | none => simp [h1] at hop
        | some p₁ =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          have hinst : ExprEqPW (b₁.instantiate1 (.fvar d t₁)) (b₂.instantiate1 (.fvar d t₂)) :=
            hb.instantiate1 (show ExprEqPW (.fvar d t₁) (.fvar d t₂) from rfl) 0
          obtain ⟨xs₂, leaf₂, hop₂, hxs, hleaf⟩ := ExprEqPW.openPis hinst h1
          refine ⟨.fvar d t₂ :: xs₂, leaf₂, by unfold openPisAtFvars; simp [hop₂], fun q fv₁ fv₂ hfv₁ hfv₂ => ?_, hleaf⟩
          cases q with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hfv₁ hfv₂
            subst hfv₁; subst hfv₂; exact ht
          | succ q' =>
            simp only [List.getElem?_cons_succ] at hfv₁ hfv₂
            exact hxs q' fv₁ fv₂ hfv₁ hfv₂
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact False.elim he
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [openPisAtFvars] at hop

omit [SetTheory V] in
theorem ExprEqPW.uInstPis :
    ∀ {as₁ as₂ : List (Expr md)} {e₁ e₂ r₁ r₂ : Expr md},
      as₁.length = as₂.length →
      (∀ (i : Nat) a₁ a₂, as₁[i]? = some a₁ → as₂[i]? = some a₂ → ExprEqPW a₁ a₂) →
      ExprEqPW e₁ e₂ →
      uInstPisWith as₁ e₁ = some r₁ →
      uInstPisWith as₂ e₂ = some r₂ →
      ExprEqPW r₁ r₂
  | [], [], _, _, _, _, _, _, he, h1, h2 => by
    simp only [uInstPisWith, Option.some.injEq] at h1 h2; subst h1; subst h2; exact he
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | a₁ :: as₁, a₂ :: as₂, e₁, e₂, r₁, r₂, hlen, has, he, h1, h2 => by
    cases e₁ with
    | forallE t₁ b₁ m₁ =>
      cases e₂ with
      | forallE t₂ b₂ m₂ =>
        simp only [uInstPisWith] at h1 h2
        exact ExprEqPW.uInstPis (by simpa using hlen)
          (fun i x₁ x₂ hx₁ hx₂ => has (i + 1) x₁ x₂ hx₁ hx₂)
          (he.2.1.instantiate1 (has 0 a₁ a₂ rfl rfl) 0) h1 h2
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact False.elim he
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [uInstPisWith] at h1

omit [SetTheory V] in
/-- Successively instantiate `bvar (vs.length - 1)` down to `bvar 0` by `vs`. -/
def instList : List (Expr md) → Expr md → Expr md
  | [], e => e
  | v :: vs, e => instList vs (e.instantiate1 v vs.length)

omit [SetTheory V] in
theorem instList_exprEqPW :
    ∀ {vs₁ vs₂ : List (Expr md)} {e₁ e₂ : Expr md},
      vs₁.length = vs₂.length →
      (∀ (q : Nat) v₁ v₂, vs₁[q]? = some v₁ → vs₂[q]? = some v₂ → ExprEqPW v₁ v₂) →
      ExprEqPW e₁ e₂ →
      ExprEqPW (instList vs₁ e₁) (instList vs₂ e₂)
  | [], [], _, _, _, _, he => he
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | v₁ :: vs₁, v₂ :: vs₂, e₁, e₂, hlen, hvs, he => by
    have hlen' : vs₁.length = vs₂.length := by simpa using hlen
    simp only [instList, hlen']
    exact instList_exprEqPW hlen' (fun q a₁ a₂ ha₁ ha₂ => hvs (q + 1) a₁ a₂ ha₁ ha₂)
      (he.instantiate1 (hvs 0 v₁ v₂ rfl rfl) vs₂.length)

omit [SetTheory V] in
private theorem instantiate1_of_lb0 :
    ∀ (e v : Expr md) (k : Nat), e.looseBVarsBounded k = true → e.instantiate1 v k = e
  | .bvar j, v, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    split
    · omega
    · split
      · omega
      · rfl
  | .fvar _ _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .lit _, _, _, _ => rfl
  | .app f a, v, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_lb0 f v k h.1, instantiate1_of_lb0 a v k h.2]
  | .lam t b _, v, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_lb0 t v k h.1, instantiate1_of_lb0 b v (k + 1) h.2]
  | .forallE t b _, v, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_lb0 t v k h.1, instantiate1_of_lb0 b v (k + 1) h.2]
  | .letE t val b _, v, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_lb0 t v k h.1.1,
      instantiate1_of_lb0 val v k h.1.2, instantiate1_of_lb0 b v (k + 1) h.2]
  | .proj _ _ a, v, k, h => by
    simp only [Expr.instantiate1, instantiate1_of_lb0 a v k h]

omit [SetTheory V] in
private theorem lb_mono :
    ∀ (e : Expr md) {k₁ k₂ : Nat}, k₁ ≤ k₂ → e.looseBVarsBounded k₁ = true → e.looseBVarsBounded k₂ = true
  | .bvar j, k₁, k₂, hle, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢; omega
  | .fvar _ _, _, _, _, _ => rfl
  | .sort _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ => rfl
  | .lit _, _, _, _, _ => rfl
  | .app f a, k₁, k₂, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨lb_mono f hle h.1, lb_mono a hle h.2⟩
  | .lam t b _, k₁, k₂, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨lb_mono t hle h.1, lb_mono b (Nat.succ_le_succ hle) h.2⟩
  | .forallE t b _, k₁, k₂, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨lb_mono t hle h.1, lb_mono b (Nat.succ_le_succ hle) h.2⟩
  | .letE t val b _, k₁, k₂, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨lb_mono t hle h.1.1, lb_mono val hle h.1.2⟩,
      lb_mono b (Nat.succ_le_succ hle) h.2⟩
  | .proj _ _ a, k₁, k₂, hle, h => lb_mono a hle h

omit [SetTheory V] in
theorem instList_of_lb0 :
    ∀ (vs : List (Expr md)) {e : Expr md}, e.looseBVarsBounded 0 = true → instList vs e = e
  | [], _, _ => rfl
  | v :: vs, e, h => by
    simp only [instList, instantiate1_of_lb0 e v vs.length (lb_mono e (Nat.zero_le _) h)]
    exact instList_of_lb0 vs h

omit [SetTheory V] in
private theorem instList_app :
    ∀ (vs : List (Expr md)) (f a : Expr md),
      instList vs (.app f a) = .app (instList vs f) (instList vs a)
  | [], _, _ => rfl
  | v :: vs, f, a => by
    simp only [instList, Expr.instantiate1]
    exact instList_app vs _ _

omit [SetTheory V] in
theorem instList_mkAppN :
    ∀ (vs : List (Expr md)) (f : Expr md) (args : List (Expr md)),
      instList vs (Expr.mkAppN f args) = Expr.mkAppN (instList vs f) (args.map (instList vs))
  | _, _, [] => rfl
  | vs, f, a :: args => by
    simp only [Expr.mkAppN, List.map_cons]
    rw [instList_mkAppN vs (.app f a) args, instList_app]

omit [SetTheory V] in
theorem instList_const :
    ∀ (vs : List (Expr md)) (n : Key md) (us : List Level),
      instList vs (.const n us) = .const n us
  | [], _, _ => rfl
  | _ :: vs, n, us => instList_const vs n us

omit [SetTheory V] in
theorem instList_fvar_of_fvars {vs : List (Expr md)}
    (hfv : ∀ v ∈ vs, ∃ j dom, v = .fvar j dom) :
    ∀ (k : Nat), (∃ j dom, instList vs (.bvar k) = .fvar j dom) ∨ (∃ k', instList vs (.bvar k) = .bvar k') := by
  induction vs with
  | nil => intro k; exact Or.inr ⟨k, rfl⟩
  | cons v vs ih =>
    intro k
    simp only [instList, Expr.instantiate1]
    split
    · obtain ⟨j, dom, rfl⟩ := hfv v (.head _)
      exact Or.inl ⟨j, dom, instList_of_lb0 vs rfl⟩
    · split
      · exact ih (fun x hx => hfv x (.tail _ hx)) (k - 1)
      · exact ih (fun x hx => hfv x (.tail _ hx)) k

omit [SetTheory V] in
theorem getAppFn_ne_app : ∀ (e : Expr md), ∀ f a, e.getAppFn ≠ .app f a
  | .app fn _, f, a => getAppFn_ne_app fn f a
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lam _ _ _, _, _ | .forallE _ _ _, _, _ | .letE _ _ _ _, _, _
  | .lit _, _, _ | .proj _ _ _, _, _ => fun h => nomatch h

omit [SetTheory V] in
theorem getAppArgs_mkAppN_of_ne_app {fn : Expr md} (hne : ∀ f a, fn ≠ .app f a) :
    ∀ (args : List (Expr md)), (Expr.mkAppN fn args).getAppArgs = args := by
  have go : ∀ (args : List (Expr md)) (hd : Expr md),
      (Expr.mkAppN hd args).getAppArgs = hd.getAppArgs ++ args := by
    intro args
    induction args with
    | nil => intro hd; simp [Expr.mkAppN]
    | cons a args ih =>
      intro hd
      simp only [Expr.mkAppN]
      rw [ih (.app hd a)]
      simp [Expr.getAppArgs, List.append_assoc]
  intro args
  rw [go args fn]
  have hfnNil : fn.getAppArgs = [] := by
    cases fn with
    | app f a => exact absurd rfl (hne f a)
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  simp [hfnNil]

omit [SetTheory V] in
theorem getAppFn_mkAppN_of_ne_app {fn : Expr md} (hne : ∀ f a, fn ≠ .app f a) :
    ∀ (args : List (Expr md)), (Expr.mkAppN fn args).getAppFn = fn := by
  have go : ∀ (args : List (Expr md)) (hd : Expr md),
      (Expr.mkAppN hd args).getAppFn = hd.getAppFn := by
    intro args
    induction args with
    | nil => intro _; rfl
    | cons a args ih => intro hd; exact ih (.app hd a)
  intro args
  rw [go args fn]
  cases fn with
  | app f a => exact absurd rfl (hne f a)
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

omit [SetTheory V] in
/-- Exact link between `stripPis` and `openPisAtFvars` via `instList`. -/
theorem openPisAtFvars_stripPis_instList :
    ∀ {n d : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {leaf : Expr md}
      {xs : List (Expr md)} {body : Expr md},
      e.stripPis n = some (bs, leaf) →
      openPisAtFvars n e d = some (xs, body) →
      (∀ (q : Nat) fv b, xs[q]? = some fv → bs[q]? = some b →
        fv.fvarTypeD = instList (xs.take q) b.1) ∧
      body = instList xs leaf
  | 0, _, _, _, _, _, _, hs, hop => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨(fun _ _ _ h _ => nomatch h), rfl⟩
  | n + 1, d, e, bs, leaf, xs, body, hs, hop => by
    cases e with
    | forallE dom bd mb =>
      simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
      obtain ⟨⟨bs0, leaf0⟩, hs0, heq⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      unfold openPisAtFvars at hop
      cases h1 : openPisAtFvars n (bd.instantiate1 (.fvar d dom)) (d + 1) with
      | none => simp [h1] at hop
      | some p =>
        obtain ⟨xs0, body0⟩ := p
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have hsI := stripPis_instantiate1_exact (k := 0) (v := .fvar d dom) hs0
        obtain ⟨hdoms, hbody⟩ := openPisAtFvars_stripPis_instList hsI h1
        have hxs0Len : xs0.length = n := openPisAtFvars_length h1
        refine ⟨fun q fv b hfv hb => ?_, ?_⟩
        · cases q with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hfv hb
            subst hfv; subst hb; rfl
          | succ q' =>
            simp only [List.getElem?_cons_succ] at hfv hb
            have hqLt : q' < xs0.length := (List.getElem?_eq_some_iff.mp hfv).1
            have hbI : ((bs0.zipIdx 0).map fun (p, j) => (p.1.instantiate1 (.fvar d dom) j, p.2))[q']? =
                some (b.1.instantiate1 (.fvar d dom) q', b.2) := by
              simp [List.getElem?_map, List.getElem?_zipIdx, hb]
            have hstep := hdoms q' fv _ hfv hbI
            simp only [List.take_succ_cons, instList, List.length_take, Nat.min_eq_left (Nat.le_of_lt hqLt)]
            exact hstep
        · simpa [instList, hxs0Len] using hbody
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [openPisAtFvars] at hop

omit [SetTheory V] in
theorem openPisAtFvars_exists_of_stripPis :
    ∀ {n d : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {leaf : Expr md},
      e.stripPis n = some (bs, leaf) →
      ∃ xs body, openPisAtFvars n e d = some (xs, body)
  | 0, _, e, _, _, _ => ⟨[], e, rfl⟩
  | n + 1, d, e, bs, leaf, hs => by
    cases e with
    | forallE dom bd mb =>
      simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
      obtain ⟨⟨bs0, leaf0⟩, hs0, _⟩ := hs
      obtain ⟨xs0, body0, h1⟩ := openPisAtFvars_exists_of_stripPis
        (d := d + 1) (stripPis_instantiate1_exact (k := 0) (v := .fvar d dom) hs0)
      exact ⟨.fvar d dom :: xs0, body0, by unfold openPisAtFvars; simp [h1]⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Ix.Kernel.Expr.stripPis] at hs

omit [SetTheory V] in
theorem uReplaceFVars_compose (g f : Nat → Option (Expr md)) :
    ∀ e : Expr md,
      uReplaceFVars g (uReplaceFVars f e) =
        uReplaceFVars (fun i => match f i with | some r => some (uReplaceFVars g r) | none => g i) e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .fvar i ty => by
    simp only [uReplaceFVars]
    cases hfi : f i with
    | none => simp [uReplaceFVars]
    | some r => simp
  | .app a b => by simp only [uReplaceFVars, uReplaceFVars_compose g f a, uReplaceFVars_compose g f b]
  | .lam t b _ => by simp only [uReplaceFVars, uReplaceFVars_compose g f t, uReplaceFVars_compose g f b]
  | .forallE t b _ => by simp only [uReplaceFVars, uReplaceFVars_compose g f t, uReplaceFVars_compose g f b]
  | .letE t v b _ => by
    simp only [uReplaceFVars, uReplaceFVars_compose g f t, uReplaceFVars_compose g f v, uReplaceFVars_compose g f b]
  | .proj _ _ a => by simp only [uReplaceFVars, uReplaceFVars_compose g f a]

omit [SetTheory V] in
theorem uReplaceFVars_uReplaceApps_cancel_raw
    {names : List (Key md)} {us : List Level} {ds : List (Expr md)} :
    let holes := names.map fun gN => Expr.mkAppN (.const gN us) ds
    ∀ (e : Expr md),
      (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < ds.length) →
      uReplaceFVars (uNestKeyMap ds holes)
        (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e) =
      uReplaceFVars (uNestKeyMap ds []) e := by
  intro holes e
  have hcancel : ∀ {k b : Nat} {a : Expr md} {c : Key md} {vs : List Level}
      {f : Nat → Option (Expr md)} {ys : List (Expr md)},
      uPhApp? b a k = some (c, vs) →
      (∀ j, j < k → f (b + j) = ys[j]?) →
      ys.length = k →
      uReplaceFVars f a = Expr.mkAppN (.const c vs) ys := by
    intro k
    induction k with
    | zero =>
      intro b a c vs f ys hph _ hlen
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      cases a with
      | const c' vs' =>
        simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hph
        obtain ⟨rfl, rfl⟩ := hph; rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp [uPhApp?] at hph
    | succ k ih =>
      intro b a c vs f ys hph hfy hlen
      cases a with
      | app fn arg =>
        cases arg with
        | fvar j _ =>
          simp only [uPhApp?] at hph
          split at hph
          · rename_i hj; subst hj
            have hne : ys ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
            have hsp := list_eq_dropLast_append_getLast hne
            have hdlLen : ys.dropLast.length = k := by simp [hlen]
            have hih := ih (f := f) (ys := ys.dropLast) hph (fun j hj => by
              rw [hfy j (by omega)]
              have h1 := List.getElem?_append_left (l₁ := ys.dropLast) (l₂ := [ys.getLast hne]) (i := j) (by omega)
              rwa [← hsp] at h1) hdlLen
            have hlast : f (b + k) = some (ys.getLast hne) := by
              have h1 := List.getElem?_append_right (l₁ := ys.dropLast) (l₂ := [ys.getLast hne]) (i := k) (by omega)
              rw [← hsp, hdlLen, Nat.sub_self] at h1
              rw [hfy k (by omega), h1]; rfl
            simp only [uReplaceFVars, hlast, Option.getD_some]
            rw [hih, ← expr_mkAppN_snoc, ← hsp]
          · exact nomatch hph
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          simp [uPhApp?] at hph
      | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp [uPhApp?] at hph
  induction e with
  | bvar _ => intro _; rfl
  | sort _ => intro _; rfl
  | lit _ => intro _; rfl
  | fvar i ty _ =>
    intro hfv
    have hi : i < ds.length := hfv i ty (by simp [Expr.fvarLeaves])
    simp [uReplaceApps, uReplaceFVars, uNestKeyMap, hi]
  | const c vs =>
    intro _
    simp only [uReplaceApps]
    cases h1 : uAppHole? (uNestCanonSub names us ds.length) 0 ds.length (.const c vs) with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨c', vs'⟩, hph, hsub⟩ := h1
      simp only [uNestCanonSub] at hsub
      split at hsub
      · rename_i hvsEq
        have hvs' : vs' = us := eq_of_beq hvsEq
        rw [hvs'] at hph
        simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m, hmIdx, rfl⟩ := hsub
        obtain ⟨hmLt, hmName⟩ := findIdx?_eq_some_getElem hmIdx
        have hkey : uNestKeyMap ds holes (ds.length + m) = some (Expr.mkAppN (.const c' us) ds) := by
          simp [uNestKeyMap, holes, List.getElem?_map, hmName]
        simp only [uReplaceFVars, hkey, Option.getD_some]
        exact (hcancel (f := uNestKeyMap ds []) (ys := ds) hph
          (fun j hj => by simp [uNestKeyMap, hj]) rfl).symm
      · exact nomatch hsub
  | app fn arg ihf iha =>
    intro hfv
    simp only [uReplaceApps]
    cases h1 : uAppHole? (uNestCanonSub names us ds.length) 0 ds.length (.app fn arg) with
    | none =>
      simp only [Option.getD_none, uReplaceFVars]
      rw [ihf (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])),
          iha (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))]
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨c', vs'⟩, hph, hsub⟩ := h1
      simp only [uNestCanonSub] at hsub
      split at hsub
      · rename_i hvsEq
        have hvs' : vs' = us := eq_of_beq hvsEq
        rw [hvs'] at hph
        simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m, hmIdx, rfl⟩ := hsub
        obtain ⟨hmLt, hmName⟩ := findIdx?_eq_some_getElem hmIdx
        have hkey : uNestKeyMap ds holes (ds.length + m) = some (Expr.mkAppN (.const c' us) ds) := by
          simp [uNestKeyMap, holes, List.getElem?_map, hmName]
        simp only [uReplaceFVars, hkey, Option.getD_some]
        exact (hcancel (f := uNestKeyMap ds []) (ys := ds) hph
          (fun j hj => by simp [uNestKeyMap, hj]) rfl).symm
      · exact nomatch hsub
  | lam t b _ iht ihb =>
    intro hfv
    simp only [uReplaceApps, uReplaceFVars]
    rw [iht (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihb (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]
  | forallE t b _ iht ihb =>
    intro hfv
    simp only [uReplaceApps, uReplaceFVars]
    rw [iht (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihb (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]
  | letE t v b _ iht ihv ihb =>
    intro hfv
    simp only [uReplaceApps, uReplaceFVars]
    rw [iht (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihv (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihb (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]
  | proj _ _ s ihs =>
    intro hfv
    simp only [uReplaceApps, uReplaceFVars]
    rw [ihs (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]

omit [SetTheory V] in
theorem level_substFn_eq_of_map_eval (φ : LevelParam → Nat) :
    ∀ (lps : List LevelParam) {us₁ us₂ : List Level},
      us₁.map (Level.eval φ) = us₂.map (Level.eval φ) →
      Level.substFn φ lps us₁ = Level.substFn φ lps us₂ := by
  intro lps us₁ us₂ hmap
  funext lp
  induction lps generalizing us₁ us₂ with
  | nil => rfl
  | cons p lps ih =>
    cases us₁ with
    | nil =>
      cases us₂ with
      | nil => rfl
      | cons _ _ => simp at hmap
    | cons u₁ us₁ =>
      cases us₂ with
      | nil => simp at hmap
      | cons u₂ us₂ =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        simp only [Level.substFn]
        split
        · exact hmap.1
        · exact ih hmap.2

theorem wellDenotedV_liftN_consList (xs : List V) (ρ : Nat → V) (a : AnnotTerm) :
    WellDenotedV V (consList xs ρ) (a.liftN xs.length 0) ↔ WellDenotedV V ρ a := by
  simp [WellDenotedV, WellDenoted_liftN, AnnotValid_liftN, shiftE_consList]


omit [SetTheory V] in
theorem ExprEqPW.fvarsBelow :
    ∀ {e₁ e₂ : Expr md}, ExprEqPW e₁ e₂ → ∀ k, e₁.fvarsBelow k ↔ e₂.fvarsBelow k
  | .bvar _, .bvar _, _, _ => Iff.rfl
  | .fvar _ _, .fvar _ _, h, _ => by cases h; exact Iff.rfl
  | .sort _, .sort _, _, _ => Iff.rfl
  | .const _ _, .const _ _, _, _ => Iff.rfl
  | .lit _, .lit _, _, _ => Iff.rfl
  | .app _ _, .app _ _, h, k => by
    simp only [Expr.fvarsBelow, ExprEqPW.fvarsBelow h.1 k, ExprEqPW.fvarsBelow h.2 k]
  | .lam _ _ _, .lam _ _ _, h, k => by
    simp only [Expr.fvarsBelow, ExprEqPW.fvarsBelow h.1 k, ExprEqPW.fvarsBelow h.2.1 k]
  | .forallE _ _ _, .forallE _ _ _, h, k => by
    simp only [Expr.fvarsBelow, ExprEqPW.fvarsBelow h.1 k, ExprEqPW.fvarsBelow h.2.1 k]
  | .letE _ _ _ _, .letE _ _ _ _, h, k => by
    simp only [Expr.fvarsBelow, ExprEqPW.fvarsBelow h.1 k, ExprEqPW.fvarsBelow h.2.1 k, ExprEqPW.fvarsBelow h.2.2 k]
  | .proj _ _ _, .proj _ _ _, h, k => ExprEqPW.fvarsBelow h.2.2 k
  | .bvar _, .fvar _ _, h, _ | .bvar _, .sort _, h, _ | .bvar _, .const _ _, h, _ | .bvar _, .app _ _, h, _
  | .bvar _, .lam _ _ _, h, _ | .bvar _, .forallE _ _ _, h, _ | .bvar _, .letE _ _ _ _, h, _ | .bvar _, .lit _, h, _ | .bvar _, .proj _ _ _, h, _
  | .fvar _ _, .bvar _, h, _ | .fvar _ _, .sort _, h, _ | .fvar _ _, .const _ _, h, _ | .fvar _ _, .app _ _, h, _
  | .fvar _ _, .lam _ _ _, h, _ | .fvar _ _, .forallE _ _ _, h, _ | .fvar _ _, .letE _ _ _ _, h, _ | .fvar _ _, .lit _, h, _ | .fvar _ _, .proj _ _ _, h, _
  | .sort _, .bvar _, h, _ | .sort _, .fvar _ _, h, _ | .sort _, .const _ _, h, _ | .sort _, .app _ _, h, _
  | .sort _, .lam _ _ _, h, _ | .sort _, .forallE _ _ _, h, _ | .sort _, .letE _ _ _ _, h, _ | .sort _, .lit _, h, _ | .sort _, .proj _ _ _, h, _
  | .const _ _, .bvar _, h, _ | .const _ _, .fvar _ _, h, _ | .const _ _, .sort _, h, _ | .const _ _, .app _ _, h, _
  | .const _ _, .lam _ _ _, h, _ | .const _ _, .forallE _ _ _, h, _ | .const _ _, .letE _ _ _ _, h, _ | .const _ _, .lit _, h, _ | .const _ _, .proj _ _ _, h, _
  | .app _ _, .bvar _, h, _ | .app _ _, .fvar _ _, h, _ | .app _ _, .sort _, h, _ | .app _ _, .const _ _, h, _
  | .app _ _, .lam _ _ _, h, _ | .app _ _, .forallE _ _ _, h, _ | .app _ _, .letE _ _ _ _, h, _ | .app _ _, .lit _, h, _ | .app _ _, .proj _ _ _, h, _
  | .lam _ _ _, .bvar _, h, _ | .lam _ _ _, .fvar _ _, h, _ | .lam _ _ _, .sort _, h, _ | .lam _ _ _, .const _ _, h, _
  | .lam _ _ _, .app _ _, h, _ | .lam _ _ _, .forallE _ _ _, h, _ | .lam _ _ _, .letE _ _ _ _, h, _ | .lam _ _ _, .lit _, h, _ | .lam _ _ _, .proj _ _ _, h, _
  | .forallE _ _ _, .bvar _, h, _ | .forallE _ _ _, .fvar _ _, h, _ | .forallE _ _ _, .sort _, h, _ | .forallE _ _ _, .const _ _, h, _
  | .forallE _ _ _, .app _ _, h, _ | .forallE _ _ _, .lam _ _ _, h, _ | .forallE _ _ _, .letE _ _ _ _, h, _ | .forallE _ _ _, .lit _, h, _ | .forallE _ _ _, .proj _ _ _, h, _
  | .letE _ _ _ _, .bvar _, h, _ | .letE _ _ _ _, .fvar _ _, h, _ | .letE _ _ _ _, .sort _, h, _ | .letE _ _ _ _, .const _ _, h, _
  | .letE _ _ _ _, .app _ _, h, _ | .letE _ _ _ _, .lam _ _ _, h, _ | .letE _ _ _ _, .forallE _ _ _, h, _ | .letE _ _ _ _, .lit _, h, _ | .letE _ _ _ _, .proj _ _ _, h, _
  | .lit _, .bvar _, h, _ | .lit _, .fvar _ _, h, _ | .lit _, .sort _, h, _ | .lit _, .const _ _, h, _
  | .lit _, .app _ _, h, _ | .lit _, .lam _ _ _, h, _ | .lit _, .forallE _ _ _, h, _ | .lit _, .letE _ _ _ _, h, _ | .lit _, .proj _ _ _, h, _
  | .proj _ _ _, .bvar _, h, _ | .proj _ _ _, .fvar _ _, h, _ | .proj _ _ _, .sort _, h, _ | .proj _ _ _, .const _ _, h, _
  | .proj _ _ _, .app _ _, h, _ | .proj _ _ _, .lam _ _ _, h, _ | .proj _ _ _, .forallE _ _ _, h, _ | .proj _ _ _, .letE _ _ _ _, h, _ | .proj _ _ _, .lit _, h, _ =>
    False.elim h

omit [SetTheory V] in
/-- If `FvarLeavesMatch fvs e` and every `fvs[i].fvarTypeD` has `fvarsBelow i`, then `Expr.WScoped k e`
whenever `e.fvarsBelow k` (in particular for `k = fvs.length`). -/
theorem fvarLeavesMatch_wscoped_of_fvarsBelow {fvs : List (Expr md)}
    (hfvs : ∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv → fv.fvarTypeD.fvarsBelow i) :
    ∀ (k : Nat) {e : Expr md}, e.fvarsBelow k → FvarLeavesMatch fvs e → Expr.WScoped k e := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro e
    induction e with
    | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp [Expr.WScoped]
    | fvar j ty _ =>
      intro hfb hfm
      obtain ⟨fv, hget, hty⟩ := hfm (j, ty) (by simp [Expr.fvarLeaves])
      have hjLt : j < k := hfb
      dsimp only at hget hty
      have htyFb : ty.fvarsBelow j := by rw [hty]; exact hfvs j fv hget
      have htyFm : FvarLeavesMatch fvs ty := fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])
      simp only [Expr.WScoped]
      exact ⟨hjLt, ihk j hjLt htyFb htyFm⟩
    | app a b iha ihb =>
      intro hfb hfm
      simp only [Expr.WScoped]
      exact ⟨iha hfb.1 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
             ihb hfb.2 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl]))⟩
    | lam t b _ iht ihb | forallE t b _ iht ihb =>
      intro hfb hfm
      simp only [Expr.WScoped]
      exact ⟨iht hfb.1 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
             ihb hfb.2 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl]))⟩
    | letE t v b _ iht ihv ihb =>
      intro hfb hfm
      simp only [Expr.WScoped]
      exact ⟨iht hfb.1 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
             ihv hfb.2.1 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
             ihb hfb.2.2 (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl]))⟩
    | proj _ _ s ihs =>
      intro hfb hfm
      simp only [Expr.WScoped]
      exact ihs hfb (fun l hl => hfm l (by simpa [Expr.fvarLeaves] using hl))

omit [SetTheory V] in
theorem fvarLeavesMatch_fvarsBelow {fvs : List (Expr md)} :
    ∀ {e : Expr md}, FvarLeavesMatch fvs e → e.fvarsBelow fvs.length := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar j ty _ =>
    intro hfm
    obtain ⟨_, hget, _⟩ := hfm (j, ty) (by simp [Expr.fvarLeaves])
    exact (List.getElem?_eq_some_iff.mp hget).1
  | app a b iha ihb =>
    intro hfm
    exact ⟨iha (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
           ihb (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl]))⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro hfm
    exact ⟨iht (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
           ihb (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl]))⟩
  | letE t v b _ iht ihv ihb =>
    intro hfm
    exact ⟨iht (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
           ihv (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl])),
           ihb (fun l hl => hfm l (by simp [Expr.fvarLeaves, hl]))⟩
  | proj _ _ s ihs =>
    intro hfm
    exact ihs (fun l hl => hfm l (by simpa [Expr.fvarLeaves] using hl))

/-- Elementwise membership from `SpineFit`. -/
theorem spineFit_getElem_mem {ρ : Nat → V} :
    ∀ {Fs : List AnnotTerm} {as : List V}, SpineFit ρ Fs as →
      ∀ (r : Nat) (hrF : r < Fs.length) (hrA : r < as.length),
        as[r]'hrA ∈ˢ interp V (consList (as.take r) ρ) (Fs[r]'hrF)
  | [], [], _, _, hrF, _ => nomatch hrF
  | _ :: _, [], h, _, _, _ => absurd h id
  | [], _ :: _, h, _, _, _ => absurd h id
  | _ :: _, _ :: _, ⟨ha, _⟩, 0, _, _ => ha
  | _ :: _, _ :: _, ⟨_, hrest⟩, r + 1, hrF, hrA =>
    spineFit_getElem_mem hrest r (Nat.lt_of_succ_lt_succ hrF) (Nat.lt_of_succ_lt_succ hrA)


omit [SetTheory V] in
theorem uReplaceFVars_exprEqPW_of_agree {M : Nat} {f₁ f₂ : Nat → Option (Expr md)}
    (hag : ∀ i, i < M →
      (f₁ i = none ∧ ∃ dom, f₂ i = some (.fvar i dom)) ∨
      (f₂ i = none ∧ ∃ dom, f₁ i = some (.fvar i dom)) ∨
      (f₁ i = none ∧ f₂ i = none) ∨
      (∃ r₁ r₂, f₁ i = some r₁ ∧ f₂ i = some r₂ ∧ ExprEqPW r₁ r₂)) :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M) →
      ExprEqPW (uReplaceFVars f₁ e) (uReplaceFVars f₂ e) := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; exact ExprEqPW.refl _
  | fvar i ty _ =>
    intro hfv
    have hi : i < M := hfv i ty (by simp [Expr.fvarLeaves])
    rcases hag i hi with ⟨h1, dom, h2⟩ | ⟨h2, dom, h1⟩ | ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, heq⟩
    · simp only [uReplaceFVars, h1, h2, Option.getD_none, Option.getD_some]; exact rfl
    · simp only [uReplaceFVars, h1, h2, Option.getD_none, Option.getD_some]; exact rfl
    · simp only [uReplaceFVars, h1, h2, Option.getD_none]; exact rfl
    · simp only [uReplaceFVars, h1, h2, Option.getD_some]; exact heq
  | app a b iha ihb =>
    intro hfv
    exact ⟨iha fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])⟩
  | lam t b _ iht ihb =>
    intro hfv
    exact ⟨iht fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]), fun _ => rfl⟩
  | forallE t b _ iht ihb =>
    intro hfv
    exact ⟨iht fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]), fun _ => rfl⟩
  | letE t v b _ iht ihv ihb =>
    intro hfv
    exact ⟨iht fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
           ihv fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])⟩
  | proj _ _ s ihs =>
    intro hfv
    exact ⟨rfl, rfl, ihs fun i t hm => hfv i t (by simpa [Expr.fvarLeaves] using hm)⟩

omit [SetTheory V] in
theorem uReplaceFVars_none_self : ∀ e : Expr md, uReplaceFVars (fun _ => none) e = e
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .fvar _ _ => rfl
  | .app a b => by simp only [uReplaceFVars, uReplaceFVars_none_self a, uReplaceFVars_none_self b]
  | .lam t b _ => by simp only [uReplaceFVars, uReplaceFVars_none_self t, uReplaceFVars_none_self b]
  | .forallE t b _ => by simp only [uReplaceFVars, uReplaceFVars_none_self t, uReplaceFVars_none_self b]
  | .letE t v b _ => by
    simp only [uReplaceFVars, uReplaceFVars_none_self t, uReplaceFVars_none_self v, uReplaceFVars_none_self b]
  | .proj _ _ s => by simp only [uReplaceFVars, uReplaceFVars_none_self s]

omit [SetTheory V] in
theorem uReplaceFVars_eq_of_eq_on {M : Nat} {f₁ f₂ : Nat → Option (Expr md)}
    (hag : ∀ i, i < M → f₁ i = f₂ i) :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M) →
      uReplaceFVars f₁ e = uReplaceFVars f₂ e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar i ty _ =>
    intro hfv
    simp only [uReplaceFVars, hag i (hfv i ty (by simp [Expr.fvarLeaves]))]
  | app a b iha ihb =>
    intro hfv
    simp only [uReplaceFVars,
      iha fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
      ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])]
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro hfv
    simp only [uReplaceFVars,
      iht fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
      ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])]
  | letE t v b _ iht ihv ihb =>
    intro hfv
    simp only [uReplaceFVars,
      iht fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
      ihv fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]),
      ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])]
  | proj _ _ s ihs =>
    intro hfv
    simp only [uReplaceFVars, ihs fun i t hm => hfv i t (by simpa [Expr.fvarLeaves] using hm)]

omit [SetTheory V] in
theorem instList_ne_app_of_fvars {vs : List (Expr md)}
    (hfvs : ∀ v ∈ vs, ∃ j dom, v = .fvar j dom) :
    ∀ {e : Expr md}, (∀ f a, e ≠ .app f a) → ∀ f a, instList vs e ≠ .app f a := by
  induction vs with
  | nil => intro e hne f a; exact hne f a
  | cons v vs ih =>
    intro e hne f a
    simp only [instList]
    have hinst : ∀ f' a', e.instantiate1 v vs.length ≠ .app f' a' := by
      cases e with
      | app f' a' => exact absurd rfl (hne f' a')
      | bvar idx =>
        intro f' a'
        simp only [Expr.instantiate1]
        split
        · obtain ⟨j, dom, hv⟩ := hfvs v (.head _)
          rw [hv]; intro h0; exact nomatch h0
        · split
          · intro h0; exact nomatch h0
          · intro h0; exact nomatch h0
      | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        intro f' a' h0; simp [Expr.instantiate1] at h0
    exact ih (fun x hx => hfvs x (.tail _ hx)) hinst f a

omit [SetTheory V] in
theorem liftN_mkPisAV :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (bd : AnnotTerm) (δ c : Nat),
      (mkPisAV ab bd).liftN δ c =
        mkPisAV ((ab.zipIdx c).map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN δ p.2))
          (bd.liftN δ (c + ab.length))
  | [], _, _, _ => by simp [mkPisAV]
  | a :: ab, bd, δ, c => by
    simp only [mkPisAV, AnnotTerm.liftN_pi, List.zipIdx_cons, List.map_cons, List.length_cons]
    rw [liftN_mkPisAV ab bd δ (c + 1), show c + 1 + ab.length = c + (ab.length + 1) by omega]

omit [SetTheory V] in
theorem shiftE_consList_skip (as bs : List V) (ρ : Nat → V) :
    shiftE bs.length as.length (consList as (consList bs ρ)) = consList as ρ := by
  funext n
  simp only [shiftE]
  split
  · rename_i hlt
    have h1 := consList_getElem as (consList bs ρ) (as.length - 1 - n) (by omega)
    have h2 := consList_getElem as ρ (as.length - 1 - n) (by omega)
    rw [show as.length - 1 - (as.length - 1 - n) = n by omega] at h1 h2
    exact h1.trans h2.symm
  · rename_i hge
    rw [consList_get_ge as (consList bs ρ) (n + bs.length) (by omega),
      consList_get_ge as ρ n (by omega),
      show n + bs.length - as.length = (n - as.length) + bs.length by omega,
      consList_get_ge bs ρ _ (by omega), Nat.add_sub_cancel]

theorem interp_liftN_consList_skip (as bs : List V) (ρ : Nat → V) (e : AnnotTerm) :
    interp V (consList as (consList bs ρ)) (e.liftN bs.length as.length) =
      interp V (consList as ρ) e := by
  rw [interp_liftN, shiftE_consList_skip]

theorem wellDenotedV_liftN_consList_skip (as bs : List V) (ρ : Nat → V) (e : AnnotTerm) :
    WellDenotedV V (consList as (consList bs ρ)) (e.liftN bs.length as.length) ↔
      WellDenotedV V (consList as ρ) e := by
  simp only [WellDenotedV, WellDenoted_liftN, AnnotValid_liftN, shiftE_consList_skip]

theorem interp_congr_bvarsBelow {pre : List V} {ρ₁ ρ₂ : Nat → V} {a : AnnotTerm}
    (hb : Term.bvarsBelow pre.length a.erase) :
    interp V (consList pre ρ₁) a = interp V (consList pre ρ₂) a := by
  refine interp_congr_noBVar a (NoBVar_of_bvarsBelow hb (fun _ hi => hi)) fun i hi => ?_
  have hlt : i < pre.length := by omega
  have h1 := consList_getElem pre ρ₁ (pre.length - 1 - i) (by omega)
  have h2 := consList_getElem pre ρ₂ (pre.length - 1 - i) (by omega)
  rw [show pre.length - 1 - (pre.length - 1 - i) = i by omega] at h1 h2
  exact h1.trans h2.symm

theorem wellDenotedV_congr_bvarsBelow {pre : List V} {ρ₁ ρ₂ : Nat → V} {a : AnnotTerm}
    (hb : Term.bvarsBelow pre.length a.erase) :
    WellDenotedV V (consList pre ρ₁) a ↔ WellDenotedV V (consList pre ρ₂) a := by
  have hnb := NoBVar_of_bvarsBelow hb (fun _ hi => hi)
  have hag : AgreeOff (fun i => i ≥ pre.length) (consList pre ρ₁) (consList pre ρ₂) := fun i hi => by
    have hlt : i < pre.length := by omega
    have h1 := consList_getElem pre ρ₁ (pre.length - 1 - i) (by omega)
    have h2 := consList_getElem pre ρ₂ (pre.length - 1 - i) (by omega)
    rw [show pre.length - 1 - (pre.length - 1 - i) = i by omega] at h1 h2
    exact h1.trans h2.symm
  exact ⟨fun h => ⟨(WellDenoted_congr_noBVar a hnb hag).mp h.1, (AnnotValid_congr_noBVar a hnb hag).mp h.2⟩,
    fun h => ⟨(WellDenoted_congr_noBVar a hnb hag).mpr h.1, (AnnotValid_congr_noBVar a hnb hag).mpr h.2⟩⟩

theorem spineFit_congr_bvarsBelow :
    ∀ {ds : List AnnotTerm} {vs pre : List V} {ρ₁ ρ₂ : Nat → V},
      (∀ i d, ds[i]? = some d → Term.bvarsBelow (pre.length + i) d.erase) →
      (SpineFit (consList pre ρ₁) ds vs ↔ SpineFit (consList pre ρ₂) ds vs)
  | [], vs, _, _, _, _ => by cases vs <;> exact Iff.rfl
  | d :: ds, [], _, _, _, _ => Iff.rfl
  | d :: ds, v :: vs, pre, ρ₁, ρ₂, hb => by
    have hd : Term.bvarsBelow pre.length d.erase := by
      have := hb 0 d rfl; simpa using this
    have heq : interp V (consList pre ρ₁) d = interp V (consList pre ρ₂) d :=
      interp_congr_bvarsBelow hd
    simp only [SpineFit, heq]
    refine and_congr_right fun _ => ?_
    have hrest := spineFit_congr_bvarsBelow (ds := ds) (vs := vs) (pre := pre ++ [v])
      (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun i d' hd' => by
        have h1 := hb (i + 1) d' hd'
        simp only [List.length_append, List.length_singleton]
        rwa [show pre.length + 1 + i = pre.length + (i + 1) by omega])
    simpa [consList_append, consList] using hrest

omit [SetTheory V] in
theorem bvarsBelow_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {d : Nat},
      Term.bvarsBelow d (mkPisAV ab B).erase →
      (∀ i p, ab[i]? = some p → Term.bvarsBelow (d + i) p.2.2.erase) ∧
      Term.bvarsBelow (d + ab.length) B.erase
  | [], _, _, h => ⟨(fun _ _ hp => nomatch hp), by simpa [mkPisAV] using h⟩
  | (_, _, A) :: ab, B, d, h => by
    simp only [mkPisAV, AnnotTerm.erase, Term.bvarsBelow] at h
    obtain ⟨h1, h2⟩ := bvarsBelow_mkPisAV h.2
    refine ⟨fun i p hp => ?_, ?_⟩
    · cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; simpa using h.1
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp
        have := h1 i p hp
        rwa [show d + 1 + i = d + (i + 1) by omega] at this
    · simp only [List.length_cons]
      rwa [show d + 1 + ab.length = d + (ab.length + 1) by omega] at h2

theorem spineFit_append_iff :
    ∀ {ds₁ ds₂ : List AnnotTerm} {ρ : Nat → V} {xs ys : List V},
      xs.length = ds₁.length →
      (SpineFit ρ (ds₁ ++ ds₂) (xs ++ ys) ↔
        SpineFit ρ ds₁ xs ∧ SpineFit (consList xs ρ) ds₂ ys)
  | [], _, _, [], _, _ => by simp [SpineFit, consList]
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | d :: ds₁, ds₂, ρ, x :: xs, ys, h => by
    simp only [List.cons_append, SpineFit, consList_cons]
    rw [spineFit_append_iff (by simpa using h)]
    exact and_assoc.symm

theorem wellDenotedV_mkPisAV_of :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {ρ : Nat → V},
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p →
        ∀ pre : List V, SpineFit ρ ((ab.take i).map (·.2.2)) pre →
          WellDenotedV V (consList pre ρ) p.2.2) →
      (∀ xs : List V, SpineFit ρ (ab.map (·.2.2)) xs → WellDenotedV V (consList xs ρ) B) →
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p → p.2.1 = 0 →
        ∀ pre : List V, SpineFit ρ ((ab.take (i + 1)).map (·.2.2)) pre →
          interp V (consList pre ρ) (mkPisAV (ab.drop (i + 1)) B) ∈ˢ (univZero : V)) →
      WellDenotedV V ρ (mkPisAV ab B)
  | [], B, ρ, _, hB, _ => by simpa [mkPisAV, consList] using hB [] trivial
  | (u, v, A) :: ab, B, ρ, hdom, hB, hzero => by
    have hA : WellDenotedV V ρ A := by simpa [consList] using hdom 0 (u, v, A) rfl [] trivial
    have hrest : ∀ x, x ∈ˢ interp V ρ A → WellDenotedV V (cons x ρ) (mkPisAV ab B) := fun x hx =>
      wellDenotedV_mkPisAV_of
        (fun i p hp pre hsp => by
          have := hdom (i + 1) p hp (x :: pre) ⟨hx, hsp⟩
          simpa [consList_cons] using this)
        (fun xs hxs => by simpa [consList_cons] using hB (x :: xs) ⟨hx, hxs⟩)
        (fun i p hp hp0 pre hsp => by
          have := hzero (i + 1) p hp hp0 (x :: pre) ⟨hx, hsp⟩
          simpa [consList_cons] using this)
    refine ⟨?_, ?_⟩
    · simp only [mkPisAV, WellDenoted_pi]
      exact ⟨hA.1, fun x hx => (hrest x hx).1⟩
    · simp only [mkPisAV, AnnotValid_pi]
      refine ⟨hA.2, fun x hx => (hrest x hx).2, fun hv0 x hx => ?_⟩
      have := hzero 0 (u, v, A) rfl hv0 [x] ⟨hx, trivial⟩
      simpa [consList_cons, consList] using this

theorem wellDenotedV_mkPisAV_elim :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {ρ : Nat → V},
      WellDenotedV V ρ (mkPisAV ab B) →
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p →
        ∀ pre : List V, SpineFit ρ ((ab.take i).map (·.2.2)) pre →
          WellDenotedV V (consList pre ρ) p.2.2) ∧
      (∀ xs : List V, SpineFit ρ (ab.map (·.2.2)) xs → WellDenotedV V (consList xs ρ) B) ∧
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p → p.2.1 = 0 →
        ∀ pre : List V, SpineFit ρ ((ab.take (i + 1)).map (·.2.2)) pre →
          interp V (consList pre ρ) (mkPisAV (ab.drop (i + 1)) B) ∈ˢ (univZero : V))
  | [], _, _, h => ⟨(fun _ _ hp => nomatch hp),
      (fun xs hxs => by cases xs with | nil => exact h | cons _ _ => exact hxs.elim),
      (fun _ _ hp => nomatch hp)⟩
  | (u, v, A) :: ab, B, ρ, h => by
    obtain ⟨hwd, hav⟩ := h
    simp only [mkPisAV, WellDenoted_pi] at hwd
    simp only [mkPisAV, AnnotValid_pi] at hav
    refine ⟨?_, ?_, ?_⟩
    · intro i p hp pre hsp
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
        cases pre with | nil => exact ⟨hwd.1, hav.1⟩ | cons _ _ => exact hsp.elim
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp
        cases pre with
        | nil => exact hsp.elim
        | cons x pre =>
          have ih := wellDenotedV_mkPisAV_elim (ab := ab) (B := B) (ρ := cons x ρ)
            ⟨hwd.2 x hsp.1, hav.2.1 x hsp.1⟩
          simpa [consList_cons] using ih.1 i p hp pre hsp.2
    · intro xs hxs
      cases xs with
      | nil => exact hxs.elim
      | cons x xs =>
        have ih := wellDenotedV_mkPisAV_elim (ab := ab) (B := B) (ρ := cons x ρ)
          ⟨hwd.2 x hxs.1, hav.2.1 x hxs.1⟩
        simpa [consList_cons] using ih.2.1 xs hxs.2
    · intro i p hp hp0 pre hsp
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
        cases pre with
        | nil => exact hsp.elim
        | cons x pre =>
          cases pre with
          | nil => simpa [consList_cons, consList] using hav.2.2 hp0 x hsp.1
          | cons _ _ => exact hsp.2.elim
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp
        cases pre with
        | nil => exact hsp.elim
        | cons x pre =>
          have ih := wellDenotedV_mkPisAV_elim (ab := ab) (B := B) (ρ := cons x ρ)
            ⟨hwd.2 x hsp.1, hav.2.1 x hsp.1⟩
          simpa [consList_cons] using ih.2.2 i p hp hp0 pre hsp.2

theorem wellDenotedV_mkPisAV_uniform_bit {bit ℓ : Nat} (hbit : bit = 0 ↔ ℓ = 0)
    {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {ρ : Nat → V}
    (hallBit : ∀ p ∈ ab, p.2.1 = bit)
    (hdom : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p →
      ∀ pre : List V, SpineFit ρ ((ab.take i).map (·.2.2)) pre →
        WellDenotedV V (consList pre ρ) p.2.2)
    (hB : ∀ xs : List V, SpineFit ρ (ab.map (·.2.2)) xs → WellDenotedV V (consList xs ρ) B)
    (hBz : ℓ = 0 → ∀ xs : List V, SpineFit ρ (ab.map (·.2.2)) xs →
      interp V (consList xs ρ) B ∈ˢ (univZero : V)) :
    WellDenotedV V ρ (mkPisAV ab B) := by
  refine wellDenotedV_mkPisAV_of hdom hB fun i p hp hp0 pre hsp => ?_
  have hbit0 : bit = 0 := (hallBit p (List.mem_of_getElem? hp)).symm.trans hp0
  have hℓ0 : ℓ = 0 := hbit.mp hbit0
  have hiLt : i < ab.length := (List.getElem?_eq_some_iff.mp hp).1
  by_cases hlast : i + 1 = ab.length
  · rw [List.drop_eq_nil_of_le (by omega), mkPisAV]
    rw [List.take_of_length_le (by omega)] at hsp
    exact hBz hℓ0 pre hsp
  · have hlt : i + 1 < ab.length := by omega
    have hdrop : ab.drop (i + 1) = ab[i + 1]'hlt :: ab.drop (i + 2) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop, mkPisAV, interp_pi]
    have hq0 : (ab[i + 1]'hlt).2.1 = 0 :=
      (hallBit _ (List.getElem_mem hlt)).trans hbit0
    rw [hq0]
    exact piR_zero_mem_univZero

theorem wellDenotedV_mkAppN_of_mkPisAV_wd {ab : List (Nat × Nat × AnnotTerm)}
    {B f : AnnotTerm} {args : List AnnotTerm} {ρ : Nat → V}
    (hTyWd : WellDenotedV V ρ (mkPisAV ab B))
    (hlen : args.length = ab.length)
    (hwf : WellDenotedV V ρ f)
    (hmf : interp V ρ f ∈ˢ interp V ρ (mkPisAV ab B))
    (hwa : ∀ a ∈ args, WellDenotedV V ρ a)
    (hsp : SpineFit ρ (ab.map (·.2.2)) (args.map (interp V ρ))) :
    WellDenotedV V ρ (AnnotTerm.mkAppN f args) ∧
      interp V ρ (AnnotTerm.mkAppN f args) ∈ˢ interp V (consList (args.map (interp V ρ)) ρ) B :=
  wellDenotedV_mkAppN_of_mkPisAV hlen hwf hmf hwa hsp (wellDenotedV_mkPisAV_elim hTyWd).2.2

/-- Separate-frame version of `wellDenotedV_mkAppN_of_mkPisAV_wd` (`f` and `args` evaluated at `τ`,
while the Π-tower type `mkPisAV ab B` is evaluated at `ρ`). -/
theorem wellDenotedV_mkAppN_of_mkPisAV_gen :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {τ ρ : Nat → V}
      {f : AnnotTerm} {args : List AnnotTerm},
      args.length = ab.length →
      WellDenotedV V ρ (mkPisAV ab B) →
      WellDenotedV V τ f →
      interp V τ f ∈ˢ interp V ρ (mkPisAV ab B) →
      (∀ a ∈ args, WellDenotedV V τ a) →
      SpineFit ρ (ab.map (·.2.2)) (args.map (interp V τ)) →
      WellDenotedV V τ (AnnotTerm.mkAppN f args) ∧
      interp V τ (AnnotTerm.mkAppN f args) ∈ˢ
        interp V (consList (args.map (interp V τ)) ρ) B
  | [], _, _, _, _, [], _, _, hwf, hmf, _, _ => ⟨hwf, hmf⟩
  | [], _, _, _, _, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, _, [], hlen, _, _, _, _, _ => by simp at hlen
  | (u, v, A) :: ab, B, τ, ρ, f, a :: args, hlen, hTyWd, hwf, hmf, hwa, hsp => by
    have ha_wd : WellDenotedV V τ a := hwa a (.head _)
    have hsp0 : interp V τ a ∈ˢ interp V ρ A := hsp.1
    obtain ⟨hTy1, hTy2⟩ := hTyWd
    simp only [mkPisAV, WellDenoted_pi] at hTy1
    simp only [mkPisAV, AnnotValid_pi] at hTy2
    have hfa_wd : WellDenotedV V τ (.app f a) := by
      refine ⟨?_, ?_⟩
      · rw [WellDenoted_app]
        exact ⟨hwf.1, ha_wd.1, v, interp V ρ A, fun x => interp V (cons x ρ) (mkPisAV ab B),
          hmf, hsp0, hTy2.2.2⟩
      · rw [AnnotValid_app]; exact ⟨hwf.2, ha_wd.2⟩
    have hfa_mem : interp V τ (.app f a) ∈ˢ interp V (cons (interp V τ a) ρ) (mkPisAV ab B) := by
      rw [interp_app]
      by_cases hv0 : v = 0
      · subst hv0
        have hcodZ : interp V (cons (interp V τ a) ρ) (mkPisAV ab B) ∈ˢ (univZero : V) :=
          hTy2.2.2 rfl (interp V τ a) hsp0
        have hfpt : interp V τ f = pt := eq_pt_of_mem_univZero piR_zero_mem_univZero hmf
        rw [hfpt, app_pt]
        obtain ⟨y, hy⟩ := piR_zero_elim hmf hsp0
        rwa [eq_pt_of_mem_univZero hcodZ hy] at hy
      · rw [mkPisAV, interp_pi, piR_pos hv0] at hmf
        exact app_mem_of_mem_piSet hmf hsp0
    exact wellDenotedV_mkAppN_of_mkPisAV_gen (ab := ab) (B := B)
      (τ := τ) (ρ := cons (interp V τ a) ρ) (f := .app f a) (args := args)
      (by simpa using hlen) ⟨hTy1.2 _ hsp0, hTy2.2.1 _ hsp0⟩ hfa_wd hfa_mem
      (fun b hb => hwa b (.tail _ hb)) hsp.2

theorem wellDenotedV_mkAppN_args {ρ : Nat → V} :
    ∀ {f : AnnotTerm} {args : List AnnotTerm},
      WellDenotedV V ρ (AnnotTerm.mkAppN f args) → ∀ a ∈ args, WellDenotedV V ρ a
  | _, [], _, _, h => nomatch h
  | f, a :: args, h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · have hhead : WellDenotedV V ρ (.app f b) :=
        ⟨wellDenoted_mkAppN_head (as := args) h.1, annotValid_mkAppN_head (as := args) h.2⟩
      exact ⟨(WellDenoted_app V ρ f b ▸ hhead.1).2.1, (AnnotValid_app V ρ f b ▸ hhead.2).2⟩
    · exact wellDenotedV_mkAppN_args (f := .app f a) h b hb'

/-- Distribute `AnnotTerm.instSeq ws (ws.length - 1)` through `mkPisAV ab (.sort w)`. -/
theorem mkPisAV_instSeq_sort (ws : List AnnotTerm) (ab : List (Nat × Nat × AnnotTerm)) (w : Nat) :
    let idxBs : List (Nat × Nat × AnnotTerm) :=
      ab.zipIdx.map fun p =>
        (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + p.2) p.1.2.2)
    idxBs.length = ab.length ∧
    Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1) (mkPisAV ab (.sort w)) =
      mkPisAV idxBs (.sort w) ∧
    (∀ (ρ : Nat → V) (is : List V),
      SpineFit ρ (idxBs.map (·.2.2)) is ↔
        SpineFit (consList (ws.map (interp V ρ)) ρ) (ab.map (·.2.2)) is) := by
  dsimp only
  refine ⟨by simp, ?_, fun ρ is => ?_⟩
  · have hgo : ∀ (xs : List (Nat × Nat × AnnotTerm)) (off : Nat),
        ws.length ≤ off + 1 →
        Ix.Kernel.Model.AnnotTerm.instSeq ws off (mkPisAV xs (.sort w)) =
          mkPisAV (xs.zipIdx.map fun p =>
            (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq ws (off + p.2) p.1.2.2)) (.sort w) := by
      intro xs
      induction xs with
      | nil =>
        intro off _
        exact Ix.Kernel.Model.instSeqAV_eq_self_of_closed (X := .sort w) (fun _ => rfl) ws off
      | cons e es ihes =>
        obtain ⟨ue, ve, Ae⟩ := e
        intro off hoff
        rw [mkPisAV, Ix.Kernel.Model.instSeqAV_pi ws off ue ve Ae (mkPisAV es (.sort w)) hoff,
          ihes (off + 1) (by omega)]
        simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero, mkPisAV, AnnotTerm.pi.injEq,
          true_and]
        congr 1
        rw [List.zipIdx_succ, List.map_map]
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1]
    exact hgo ab (ws.length - 1) (by omega)
  · have hgoSp : ∀ (xs0 : List (Nat × Nat × AnnotTerm)) (ys : List V) (pre0 : List V),
        SpineFit (consList pre0 ρ)
          ((xs0.zipIdx.map fun p =>
            (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + pre0.length + p.2) p.1.2.2)).map (·.2.2)) ys ↔
        SpineFit (consList pre0 (consList (ws.map (interp V ρ)) ρ)) (xs0.map (·.2.2)) ys := by
      intro xs0
      induction xs0 with
      | nil => intro ys pre0; cases ys <;> exact Iff.rfl
      | cons e es ihes =>
        intro ys pre0
        cases ys with
        | nil => exact Iff.rfl
        | cons y ys =>
          simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero, SpineFit]
          rw [interp_instSeq_consList ws e.2.2 pre0 ρ]
          refine and_congr_right fun _ => ?_
          have hnext := ihes ys (pre0 ++ [y])
          rw [consList_append, consList_append] at hnext
          simp only [consList, List.length_append, List.length_singleton] at hnext
          have hmapEq : (es.zipIdx 1).map (fun p => (p.1.1, p.1.2.1,
              Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + pre0.length + p.2) p.1.2.2)) =
              es.zipIdx.map (fun p => (p.1.1, p.1.2.1,
                Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + (pre0.length + 1) + p.2) p.1.2.2)) := by
            rw [List.zipIdx_succ, List.map_map]
            apply List.map_congr_left
            intro p _
            simp only [Function.comp_apply, Prod.mk.injEq, true_and]
            congr 1; omega
          rw [hmapEq]; exact hnext
    simpa [consList] using hgoSp ab is []

/-- Characterization of `t = tupW u is` via componentwise `projS` for any `t ∈ˢ idxSet u ρp Ids`. -/
theorem t_eq_tupW_iff_projS {u : Nat} {ρp : Nat → V} {Ids : List AnnotTerm} {is : List V}
    {t : V} (hIdx : IdxOk u ρp Ids) (hsp : SpineFit ρp Ids is) (ht : t ∈ˢ idxSet u ρp Ids) :
    (∀ l, l < Ids.length → is[l]? = some (projS l t)) ↔ t = tupW u is := by
  have hlen : is.length = Ids.length := SpineFit.length_eq hsp
  by_cases hu : u = 0
  · subst hu
    have hidxZ : idxSet 0 ρp Ids ∈ˢ (univZero : V) := by
      rw [← univ_zero]; exact (idxTyAV_facts hIdx).2.1
    have htPt : t = pt := eq_pt_of_mem_univZero hidxZ ht
    have hIsPt : ∀ (l : Nat) (hl : l < Ids.length), is[l]'(by omega) = pt := by
      intro l hl
      have hbd : ∀ {Fs : List AnnotTerm} {ρ : Nat → V} {xs : List V},
          FieldsBound 0 ρ Fs → (hS : SpineFit ρ Fs xs) → ∀ (i : Nat) (hi : i < Fs.length),
            xs[i]'(SpineFit.length_eq hS ▸ hi) = pt := by
        intro Fs
        induction Fs with
        | nil => intro _ _ _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
        | cons F Fs ih =>
          intro ρ xs hB hS i hi
          cases xs with
          | nil => exact hS.elim
          | cons x xs =>
            cases i with
            | zero =>
              have hFu : interp V ρ F ∈ˢ (univZero : V) := by
                rw [← univ_zero]; exact hB.1
              exact eq_pt_of_mem_univZero hFu hS.1
            | succ i' =>
              exact ih (hB.2 x hS.1) hS.2 i' (by simpa using hi)
      exact hbd hIdx.2 hsp l hl
    constructor
    · intro _; rw [htPt, tupW_zero]
    · intro _ l hl
      rw [htPt, projS_pt, List.getElem?_eq_getElem (by omega), hIsPt l hl]
  · rw [tupW_pos hu]
    obtain ⟨_, htEq⟩ := towerSet_elim hu (teleOfFields ρp Ids) ht
    have hplLen : (projList Ids.length t).length = Ids.length := projList_length _ _
    constructor
    · intro hproj
      have hlistEq : is = projList Ids.length t := by
        refine List.ext_getElem (by omega) fun l hl1 hl2 => ?_
        have h1 := hproj l (by omega)
        rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at h1
        rw [h1]
        simp [projList_eq_map_range]
      rw [hlistEq]; exact htEq
    · intro hteq l hl
      subst hteq
      rw [projS_mkTower l is (by omega), List.getElem?_eq_getElem (by omega)]

/-- Generalization of `mkPisAV_instSeq_sort` to an arbitrary body `body`. -/
theorem mkPisAV_instSeq (ws : List AnnotTerm) (ab : List (Nat × Nat × AnnotTerm))
    (body : AnnotTerm) :
    let fBs : List (Nat × Nat × AnnotTerm) :=
      ab.zipIdx.map fun p =>
        (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + p.2) p.1.2.2)
    fBs.length = ab.length ∧
    Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1) (mkPisAV ab body) =
      mkPisAV fBs (Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + ab.length) body) ∧
    (∀ (ρ : Nat → V) (is : List V),
      SpineFit ρ (fBs.map (·.2.2)) is ↔
        SpineFit (consList (ws.map (interp V ρ)) ρ) (ab.map (·.2.2)) is) := by
  dsimp only
  refine ⟨by simp, ?_, fun ρ is => ?_⟩
  · have hgo : ∀ (xs : List (Nat × Nat × AnnotTerm)) (off : Nat),
        ws.length ≤ off + 1 →
        Ix.Kernel.Model.AnnotTerm.instSeq ws off (mkPisAV xs body) =
          mkPisAV (xs.zipIdx.map fun p =>
            (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq ws (off + p.2) p.1.2.2))
            (Ix.Kernel.Model.AnnotTerm.instSeq ws (off + xs.length) body) := by
      intro xs
      induction xs with
      | nil => intro off _; simp [mkPisAV]
      | cons e es ihes =>
        obtain ⟨ue, ve, Ae⟩ := e
        intro off hoff
        rw [mkPisAV, Ix.Kernel.Model.instSeqAV_pi ws off ue ve Ae (mkPisAV es body) hoff,
          ihes (off + 1) (by omega)]
        simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero, List.length_cons, mkPisAV,
          AnnotTerm.pi.injEq, true_and]
        congr 1
        · rw [List.zipIdx_succ, List.map_map]
          apply List.map_congr_left
          intro p _
          simp only [Function.comp_apply, Prod.mk.injEq, true_and]
          congr 1; omega
        · congr 1; omega
    exact hgo ab (ws.length - 1) (by omega)
  · exact (mkPisAV_instSeq_sort (V := V) ws ab 0).2.2 ρ is

omit [SetTheory V] in
theorem mkPisAV_eq_inv :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {B₁ B₂ : AnnotTerm},
      ab₁.length = ab₂.length →
      mkPisAV ab₁ B₁ = mkPisAV ab₂ B₂ →
      ab₁ = ab₂ ∧ B₁ = B₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | (u1, v1, A1) :: ab₁, (u2, v2, A2) :: ab₂, B₁, B₂, hl, h => by
    simp only [mkPisAV, AnnotTerm.pi.injEq] at h
    obtain ⟨rfl, rfl, rfl, hB⟩ := h
    obtain ⟨hab, hB'⟩ := mkPisAV_eq_inv (by simpa using hl) hB
    exact ⟨congrArg _ hab, hB'⟩

omit [SetTheory V] in
theorem list_mapM_option_eq_some {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      xs.mapM f = some ys →
      ys.length = xs.length ∧
      ∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y → f x = some y
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ _ _ hx _ => nomatch hx⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hlen, hall⟩ := list_mapM_option_eq_some hys'
    refine ⟨by simp [hlen], fun i a b ha hb => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha; subst hb; exact hy
    | succ i =>
      simp only [List.getElem?_cons_succ] at ha hb
      exact hall i a b ha hb

omit [SetTheory V] in
theorem filter_range_getElem?_eq_filter_len {α : Type _} (l : List α) (p : α → Bool) :
    ((List.range l.length).filter (fun i => match l[i]? with | some x => p x | none => false)).length =
      (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.getElem?_cons_zero, List.filter_map]
    have hcomp : ((fun i => match (a :: l)[i]? with | some x => p x | none => false) ∘ Nat.succ) =
        (fun i => match l[i]? with | some x => p x | none => false) := by
      funext i; rfl
    rw [hcomp]
    cases hpa : p a <;> simp [List.length_map, ih]

omit [SetTheory V] in
theorem filter_range_getElem?_self {p : Nat → Bool} :
    ∀ (n s : Nat), s < n → p s = true →
      ((List.range n).filter p)[((List.range s).filter p).length]? = some s
  | 0, _, hs, _ => nomatch hs
  | n + 1, s, hs, hps => by
    rw [List.range_succ, List.filter_append]
    by_cases hlt : s < n
    · have ih := filter_range_getElem?_self n s hlt hps
      have hlen : ((List.range s).filter p).length < ((List.range n).filter p).length :=
        (List.getElem?_eq_some_iff.mp ih).1
      rw [List.getElem?_append_left hlen]
      exact ih
    · have heq : s = n := by omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp [hps]

omit [SetTheory V] in
theorem motiveSlot_of_prefix_count (slots : List (ClassSlot md)) (s : Nat)
    (hs : s < slots.length) (k : Ix.Kernel.ClassKey md)
    (hsl : slots[s]? = some (ClassSlot.motive k)) :
    let c := ((List.range s).filter fun s' =>
      match slots.getD s' default with | .motive _ => true | _ => false).length
    Ix.Kernel.ClassRead.motiveSlot ⟨slots, []⟩ c = some s ∧
    c < (slots.filter fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false).length := by
  intro c
  let p : Nat → Bool := fun s' => match slots[s']? with | some (.motive _) => true | _ => false
  have hcEq : c = ((List.range s).filter p).length := by
    dsimp only [c]
    congr 1
    refine List.filter_congr fun s' hs' => ?_
    have hs'Lt : s' < slots.length := Nat.lt_trans (List.mem_range.mp hs') hs
    simp only [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs'Lt, Option.getD_some]
    cases slots[s'] <;> rfl
  have hps : p s = true := by simp [p, hsl]
  have hget : ((List.range slots.length).filter p)[c]? = some s := by
    rw [hcEq]
    exact filter_range_getElem?_self slots.length s hs hps
  have hms : Ix.Kernel.ClassRead.motiveSlot ⟨slots, []⟩ c = some s := hget
  have hcLt : c < ((List.range slots.length).filter p).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hlenEq : ((List.range slots.length).filter p).length =
      (slots.filter fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false).length := by
    let f : ClassSlot md → Bool := fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false
    have h1 := filter_range_getElem?_eq_filter_len slots f
    refine Eq.trans (congrArg List.length (List.filter_congr fun i _ => ?_))
      (h1.trans (congrArg List.length (List.filter_congr fun x _ => ?_)))
    · dsimp only [p, f]; cases slots[i]? with | none => rfl | some sl => cases sl <;> rfl
    · cases x <;> rfl
  exact ⟨hms, hlenEq ▸ hcLt⟩

omit [SetTheory V] in
private theorem nodup_subset_length_le :
    ∀ {B L : List Nat}, B.Nodup → (∀ b ∈ B, b ∈ L) → B.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | b :: B', L, hnd, hsub => by
    obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
    have hbL : b ∈ L := hsub b (.head _)
    have hsub' : ∀ x ∈ B', x ∈ L.erase b := fun x hx =>
      (List.mem_erase_of_ne (fun h => hni (by rw [← h]; exact hx))).mpr (hsub x (.tail _ hx))
    have ih := nodup_subset_length_le hnd' hsub'
    have her : (L.erase b).length + 1 = L.length := by
      rw [List.length_erase_of_mem hbL]
      have hpos : 0 < L.length := List.length_pos_of_mem hbL
      omega
    simp only [List.length_cons]
    omega

omit [SetTheory V] in
theorem nodup_of_surj_eq_len :
    ∀ {B L : List Nat}, B.Nodup → (∀ b ∈ B, b ∈ L) → L.length = B.length → L.Nodup
  | [], L, _, _, hlen => by
    cases L with
    | nil => exact List.nodup_nil
    | cons _ _ => simp at hlen
  | b :: B', L, hnd, hsub, hlen => by
    obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
    have hbL : b ∈ L := hsub b (.head _)
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hbL
    have hlen' : (L₁ ++ L₂).length = B'.length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hsub' : ∀ x ∈ B', x ∈ L₁ ++ L₂ := by
      intro x hx
      have hxL := hsub x (.tail _ hx)
      simp only [List.mem_append, List.mem_cons] at hxL ⊢
      rcases hxL with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hni
      · exact Or.inr h2
    have hbNot : b ∉ L₁ ++ L₂ := by
      intro hbIn
      have hall : ∀ x ∈ b :: B', x ∈ L₁ ++ L₂ := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hbIn
        · exact hsub' x hx'
      have hle := nodup_subset_length_le hnd hall
      simp only [List.length_cons] at hle
      omega
    have hndRest : (L₁ ++ L₂).Nodup := nodup_of_surj_eq_len hnd' hsub' hlen'
    rw [List.nodup_append] at hndRest ⊢
    obtain ⟨hnd1, hnd2, hdisj⟩ := hndRest
    refine ⟨hnd1, List.nodup_cons.mpr ⟨fun h => hbNot (List.mem_append_right _ h), hnd2⟩, ?_⟩
    intro x hx1 y hy2
    rcases List.mem_cons.mp hy2 with rfl | hy2'
    · intro rfl; exact hbNot (List.mem_append_left _ hx1)
    · exact hdisj x hx1 y hy2'

omit [SetTheory V] in
theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {a b : Nat} (ha : a < l.length) (hb : b < l.length),
      l[a]'ha = l[b]'hb → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, hnd, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, b + 1, _, hb, heq => by
    obtain ⟨hni, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem := List.getElem_mem (Nat.lt_of_succ_lt_succ hb)
    rw [← heq] at hmem; exact absurd hmem hni
  | _ :: _, hnd, a + 1, 0, ha, _, heq => by
    obtain ⟨hni, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem := List.getElem_mem (Nat.lt_of_succ_lt_succ ha)
    rw [heq] at hmem; exact absurd hmem hni
  | _ :: _, hnd, a + 1, b + 1, ha, hb, heq => by
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq)

/-- Pure semantic application of a `piTeleR` function to a fitting list of arguments. -/
theorem appList_mem_piTeleR {ℓ : Nat} :
    ∀ {n : Nat} {T : TeleS V n} {B : List V → V} {f : V} {xs : List V},
      f ∈ˢ piTeleR ℓ T B →
      FitsS T xs →
      (ℓ = 0 → ∀ ys, FitsS T ys → B ys ∈ˢ (univZero : V)) →
      appList f xs ∈ˢ B xs
  | _, .nil, _, _, [], hf, _, _ => hf
  | _, .nil, _, _, _ :: _, _, hfit, _ => False.elim hfit
  | _, .cons _ _, _, _, [], _, hfit, _ => False.elim hfit
  | _, .cons A T, B, f, x :: xs, hf, hfit, hz => by
    obtain ⟨hx, hxs⟩ := hfit
    rw [piTeleR_cons] at hf
    rw [appList_cons]
    by_cases hℓ : ℓ = 0
    · subst hℓ
      have hfpt : f = pt := eq_pt_of_mem_univZero piR_zero_mem_univZero hf
      rw [hfpt, app_pt]
      have hcodZ : piTeleR 0 (T x) (fun ys => B (x :: ys)) ∈ˢ (univZero : V) := by
        cases hT : T x with
        | nil =>
          have h1 := hz rfl [x] ⟨hx, by rw [hT]; trivial⟩
          simpa [piTeleR] using h1
        | cons _ _ => rw [piTeleR_cons]; exact piR_zero_mem_univZero
      obtain ⟨y, hy⟩ := piR_zero_elim hf hx
      have hpt : (pt : V) ∈ˢ piTeleR 0 (T x) (fun ys => B (x :: ys)) :=
        eq_pt_of_mem_univZero hcodZ hy ▸ hy
      exact appList_mem_piTeleR hpt hxs (fun _ ys hys => hz rfl (x :: ys) ⟨hx, hys⟩)
    · rw [piR_pos hℓ] at hf
      exact appList_mem_piTeleR (app_mem_of_mem_piSet hf hx) hxs
        (fun h0 => absurd h0 hℓ)

/-- Pure semantic application of a `List.foldr (piR ℓ · fun _ => ·)` function to arguments. -/
theorem appList_mem_foldr_piR {ℓ : Nat} :
    ∀ {As : List V} {C f : V} {xs : List V},
      f ∈ˢ As.foldr (fun A acc => piR ℓ A fun _ => acc) C →
      xs.length = As.length →
      (∀ (i : Nat) A x, As[i]? = some A → xs[i]? = some x → x ∈ˢ A) →
      (ℓ = 0 → C ∈ˢ (univZero : V)) →
      appList f xs ∈ˢ C
  | [], _, _, [], hf, _, _, _ => hf
  | [], _, _, _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, _, _, [], _, hl, _, _ => by simp at hl
  | A :: As, C, f, x :: xs, hf, hl, hmem, hz => by
    simp only [List.foldr_cons] at hf
    rw [appList_cons]
    have hx : x ∈ˢ A := hmem 0 A x rfl rfl
    have hrest : ∀ i A' x', As[i]? = some A' → xs[i]? = some x' → x' ∈ˢ A' :=
      fun i A' x' hA hx' => hmem (i + 1) A' x' hA hx'
    by_cases hℓ : ℓ = 0
    · subst hℓ
      have hfpt : f = pt := eq_pt_of_mem_univZero piR_zero_mem_univZero hf
      rw [hfpt, app_pt]
      have hcodZ : As.foldr (fun A acc => piR 0 A fun _ => acc) C ∈ˢ (univZero : V) := by
        cases As with
        | nil => exact hz rfl
        | cons _ _ => simp only [List.foldr_cons]; exact piR_zero_mem_univZero
      obtain ⟨y, hy⟩ := piR_zero_elim hf hx
      have hpt : (pt : V) ∈ˢ As.foldr (fun A acc => piR 0 A fun _ => acc) C :=
        eq_pt_of_mem_univZero hcodZ hy ▸ hy
      exact appList_mem_foldr_piR hpt (by simpa using hl) hrest hz
    · rw [piR_pos hℓ] at hf
      exact appList_mem_foldr_piR (app_mem_of_mem_piSet hf hx) (by simpa using hl) hrest
        (fun h0 => absurd h0 hℓ)


/-- `tupW` is injective on fitting index spines. -/
theorem tupW_eq_iff_of_spineFit {u : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {is₁ is₂ : List V} (hIdx : IdxOk u ρp Ids)
    (hsp₁ : SpineFit ρp Ids is₁) (hsp₂ : SpineFit ρp Ids is₂) :
    tupW u is₁ = tupW u is₂ ↔ is₁ = is₂ := by
  constructor
  · intro heq
    have ht : tupW u is₂ ∈ˢ idxSet u ρp Ids := tupW_mem hsp₂
    have hp₁ := (t_eq_tupW_iff_projS hIdx hsp₁ ht).mpr heq.symm
    have hp₂ := (t_eq_tupW_iff_projS hIdx hsp₂ ht).mpr rfl
    refine List.ext_getElem (hsp₁.length_eq.trans hsp₂.length_eq.symm) fun l hl₁ hl₂ => ?_
    have hl : l < Ids.length := hsp₁.length_eq ▸ hl₁
    have h1 := hp₁ l hl
    have h2 := hp₂ l hl
    rw [List.getElem?_eq_getElem hl₁] at h1
    rw [List.getElem?_eq_getElem hl₂] at h2
    exact Option.some.inj (h1.trans h2.symm)
  · intro heq; subst heq; rfl

omit [SetTheory V] in
theorem uNestOcc_zero_eq_not_memberFree (names : List (Key md)) :
    ∀ e : Expr md, uNestOcc names 0 0 e = !exprMemberFree names e
  | .bvar _ | .sort _ | .lit _ => rfl
  | .fvar _ _ => by simp [uNestOcc, exprMemberFree]
  | .const n _ => by simp [uNestOcc, exprMemberFree]
  | .app f a => by
    simp [uNestOcc, exprMemberFree, uNestOcc_zero_eq_not_memberFree names f,
      uNestOcc_zero_eq_not_memberFree names a]
  | .lam t b _ | .forallE t b _ => by
    simp [uNestOcc, exprMemberFree, uNestOcc_zero_eq_not_memberFree names t,
      uNestOcc_zero_eq_not_memberFree names b]
  | .letE t v b _ => by
    simp [uNestOcc, exprMemberFree, uNestOcc_zero_eq_not_memberFree names t,
      uNestOcc_zero_eq_not_memberFree names v, uNestOcc_zero_eq_not_memberFree names b]
  | .proj s _ e => by
    simp [uNestOcc, exprMemberFree, uNestOcc_zero_eq_not_memberFree names e]

omit [SetTheory V] in
theorem exprMemberFree_mkAppN (names : List (Key md)) :
    ∀ (f : Expr md) (args : List (Expr md)),
      exprMemberFree names (Expr.mkAppN f args) = true ↔
        exprMemberFree names f = true ∧ ∀ a ∈ args, exprMemberFree names a = true
  | f, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    rw [Expr.mkAppN, exprMemberFree_mkAppN names (.app f a) as]
    simp only [exprMemberFree, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

omit [SetTheory V] in
theorem exprNoFvarIn_of_uReplaceFVars_memberFree (names : List (Key md))
    {lo hi : Nat} {f : Nat → Option (Expr md)}
    (hf : ∀ m, lo ≤ m → m < hi → ∃ r, f m = some r ∧ exprMemberFree names r = false) :
    ∀ e : Expr md, exprMemberFree names (uReplaceFVars f e) = true →
      exprNoFvarIn lo hi e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar i ty, h => by
    simp only [exprNoFvarIn]
    by_cases hlo : lo ≤ i
    · by_cases hhi : i < hi
      · obtain ⟨r, hr, hmf⟩ := hf i hlo hhi
        simp only [uReplaceFVars, hr, Option.getD_some] at h
        rw [hmf] at h; exact nomatch h
      · simp [hlo, hhi]
    · simp [hlo]
  | .app g a, h => by
    simp only [uReplaceFVars, exprMemberFree, Bool.and_eq_true] at h
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨exprNoFvarIn_of_uReplaceFVars_memberFree names hf g h.1,
           exprNoFvarIn_of_uReplaceFVars_memberFree names hf a h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [uReplaceFVars, exprMemberFree, Bool.and_eq_true] at h
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨exprNoFvarIn_of_uReplaceFVars_memberFree names hf t h.1,
           exprNoFvarIn_of_uReplaceFVars_memberFree names hf b h.2⟩
  | .letE t v b _, h => by
    simp only [uReplaceFVars, exprMemberFree, Bool.and_eq_true] at h
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨⟨exprNoFvarIn_of_uReplaceFVars_memberFree names hf t h.1.1,
            exprNoFvarIn_of_uReplaceFVars_memberFree names hf v h.1.2⟩,
           exprNoFvarIn_of_uReplaceFVars_memberFree names hf b h.2⟩
  | .proj s _ e, h => by
    simp only [uReplaceFVars, exprMemberFree, Bool.and_eq_true] at h
    exact exprNoFvarIn_of_uReplaceFVars_memberFree names hf e h.2

omit [SetTheory V] in
theorem uReplaceFVars_mkAppN (f : Nat → Option (Expr md)) :
    ∀ (g : Expr md) (args : List (Expr md)),
      uReplaceFVars f (Expr.mkAppN g args) =
        Expr.mkAppN (uReplaceFVars f g) (args.map (uReplaceFVars f))
  | _, [] => rfl
  | g, a :: as => by
    simp only [Expr.mkAppN, List.map_cons]
    exact uReplaceFVars_mkAppN f (.app g a) as

omit [SetTheory V] in
theorem expr_eq_mkAppN_getAppFn_getAppArgs :
    ∀ e : Expr md, e = Expr.mkAppN e.getAppFn e.getAppArgs
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl
  | .app f a => by
    have ih := expr_eq_mkAppN_getAppFn_getAppArgs f
    rw [Expr.getAppFn, Expr.getAppArgs]
    have hsnoc : ∀ (g : Expr md) (xs : List (Expr md)) (x : Expr md),
        Expr.mkAppN g (xs ++ [x]) = .app (Expr.mkAppN g xs) x := by
      intro g xs x; induction xs generalizing g with
      | nil => rfl
      | cons y ys ih2 => exact ih2 (.app g y)
    rw [hsnoc, ← ih]

omit [SetTheory V] in
theorem getAppFn_not_app :
    ∀ e : Expr md, ∀ f a, e.getAppFn ≠ .app f a
  | .app g _, f, a => getAppFn_not_app g f a
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lam _ _ _, _, _ | .forallE _ _ _, _, _ | .letE _ _ _ _, _, _
  | .lit _, _, _ | .proj _ _ _, _, _ => fun h => nomatch h

omit [SetTheory V] in
theorem fvarLeaves_lt_of_wscoped {d : Nat} {e : Expr md}
    (hw : Expr.WScoped d e) : ∀ i ty, (i, ty) ∈ e.fvarLeaves → i < d := by
  induction e generalizing d with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ h; simp [Expr.fvarLeaves] at h
  | fvar idx ty0 ih =>
    intro i ty h
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hw.1
    · exact Nat.lt_trans (ih hw.2 i ty h) hw.1
  | app _ _ iha ihb =>
    intro i ty h
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at h
    exact h.elim (iha hw.1 i ty) (ihb hw.2 i ty)
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro i ty h
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at h
    exact h.elim (iht hw.1 i ty) (ihb hw.2 i ty)
  | letE _ _ _ _ iht ihv ihb =>
    intro i ty h
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at h
    rcases h with (h | h) | h
    · exact iht hw.1 i ty h
    · exact ihv hw.2.1 i ty h
    · exact ihb hw.2.2 i ty h
  | proj _ _ _ ihe =>
    intro i ty h
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves] at h
    exact ihe hw i ty h

omit [SetTheory V] in
theorem uInstPisWith_wscoped {n : Nat} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, Expr.WScoped n a) → Expr.WScoped n e →
      uInstPisWith args e = some res → Expr.WScoped n res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE dom b _, _, ha, he, h => by
    have he' : Expr.WScoped n dom ∧ Expr.WScoped n b := by simpa only [Expr.WScoped] using he
    exact uInstPisWith_wscoped (fun x hx => ha x (.tail _ hx))
      ((ha a (.head _)).instantiate1_gen 0 he'.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

omit [SetTheory V] in
theorem uReplaceApps_wscoped {n b m : Nat} {f : Key md → List Level → Option (Expr md)}
    (hf : ∀ c us r, f c us = some r → Expr.WScoped n r) :
    ∀ {e : Expr md}, Expr.WScoped n e → Expr.WScoped n (uReplaceApps f b m e) := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _; simp [uReplaceApps, Expr.WScoped]
  | fvar _ _ _ => intro hw; exact hw
  | const c vs =>
    intro _
    simp only [uReplaceApps]
    cases h : uAppHole? f b m (.const c vs) with
    | none => simp [Expr.WScoped]
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', vs'⟩, _, hfr⟩ := h
      exact hf c' vs' r hfr
  | app a x iha ihx =>
    intro hw
    simp only [Expr.WScoped] at hw
    simp only [uReplaceApps]
    cases h : uAppHole? f b m (.app a x) with
    | none =>
      simp only [Option.getD_none, Expr.WScoped]
      exact ⟨iha hw.1, ihx hw.2⟩
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', vs'⟩, _, hfr⟩ := h
      exact hf c' vs' r hfr
  | lam t bd _ iht ihb | forallE t bd _ iht ihb =>
    intro hw; simp only [Expr.WScoped] at hw; simp only [uReplaceApps, Expr.WScoped]
    exact ⟨iht hw.1, ihb hw.2⟩
  | letE t v bd _ iht ihv ihb =>
    intro hw; simp only [Expr.WScoped] at hw; simp only [uReplaceApps, Expr.WScoped]
    exact ⟨iht hw.1, ihv hw.2.1, ihb hw.2.2⟩
  | proj _ _ s ihs =>
    intro hw; simp only [Expr.WScoped] at hw; simp only [uReplaceApps, Expr.WScoped]
    exact ihs hw

omit [SetTheory V] in
theorem mkPisAV_inj_of_length_eq :
    ∀ {as bs : List (Nat × Nat × AnnotTerm)} {ra rb : AnnotTerm},
      as.length = bs.length → mkPisAV as ra = mkPisAV bs rb → as = bs ∧ ra = rb
  | [], [], _, _, _, heq => ⟨rfl, heq⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, ra, rb, hlen, heq => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    simp only [mkPisAV, AnnotTerm.pi.injEq] at heq
    obtain ⟨rfl, rfl, rfl, hrest⟩ := heq
    obtain ⟨rfl, rfl⟩ := mkPisAV_inj_of_length_eq (by simpa using hlen) hrest
    exact ⟨rfl, rfl⟩

omit [SetTheory V] in
theorem uReplaceFVars_exprEqPW_of_getD {M : Nat} {f₁ f₂ : Nat → Option (Expr md)}
    (hfv : ∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M)
    (hag : ∀ i, i < M →
      ExprEqPW ((f₁ i).getD (.fvar i (.sort .zero))) ((f₂ i).getD (.fvar i (.sort .zero)))) :
    ExprEqPW (uReplaceFVars f₁ e) (uReplaceFVars f₂ e) := by
  refine uReplaceFVars_exprEqPW_of_agree (M := M) (fun i hi => ?_) hfv
  have h := hag i hi
  cases h1 : f₁ i with
  | none =>
    cases h2 : f₂ i with
    | none => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | some r₂ =>
      simp only [h1, h2, Option.getD_none, Option.getD_some] at h
      cases r₂ with
      | fvar j dom =>
        have hij : i = j := h
        subst hij
        exact Or.inl ⟨rfl, dom, rfl⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact h.elim
  | some r₁ =>
    cases h2 : f₂ i with
    | none =>
      simp only [h1, h2, Option.getD_none, Option.getD_some] at h
      cases r₁ with
      | fvar j dom =>
        have hji : j = i := h
        subst hji
        exact Or.inr (Or.inl ⟨rfl, dom, rfl⟩)
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact h.elim
    | some r₂ =>
      simp only [h1, h2, Option.getD_some] at h
      exact Or.inr (Or.inr (Or.inr ⟨r₁, r₂, rfl, rfl, h⟩))

omit [SetTheory V] in
theorem openPisAtFvars_uReplaceFVars_exprEqPW :
    ∀ (n : Nat) {dA dB : Nat} {eA eB : Expr md} {fvsB : List (Expr md)} {resB : Expr md}
      {f : Nat → Option (Expr md)},
      (∀ i r, f i = some r → r.looseBVarsBounded 0 = true ∧
        ∀ dom body bm, r ≠ .forallE dom body bm) →
      Expr.WScoped dA eA →
      ExprEqPW (uReplaceFVars f eA) eB →
      openPisAtFvars n eB dB = some (fvsB, resB) →
      ∃ (fvsA : List (Expr md)) (resA : Expr md),
        openPisAtFvars n eA dA = some (fvsA, resA) ∧
        fvsA.length = n ∧
        (let f' : Nat → Option (Expr md) := fun idx =>
          if idx < dA then f idx else fvsB[idx - dA]?
         ExprEqPW (uReplaceFVars f' resA) resB ∧
         ∀ q, q < n →
           let f_q : Nat → Option (Expr md) := fun idx =>
             if idx < dA then f idx else (fvsB.take q)[idx - dA]?
           ExprEqPW (uReplaceFVars f_q (fvsA.getD q default).fvarTypeD)
             (fvsB.getD q default).fvarTypeD)
  | 0, dA, dB, eA, eB, fvsB, resB, f, _, hws, heq, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    refine ⟨[], eA, rfl, rfl, ?_, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
    have hEqF : uReplaceFVars (fun idx => if idx < dA then f idx else ([] : List (Expr md))[idx - dA]?) eA =
        uReplaceFVars f eA :=
      uReplaceFVars_eq_of_eq_on (M := dA) (fun i hi => by simp [hi]) (fvarLeaves_lt_of_wscoped hws)
    rwa [hEqF]
  | n + 1, dA, dB, eA, eB, fvsB, resB, f, hfProp, hws, heq, hop => by
    cases eB with
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [openPisAtFvars] at hop
    | forallE domB bodyB bmB =>
      simp only [openPisAtFvars] at hop
      cases hrestB : openPisAtFvars n (bodyB.instantiate1 (.fvar dB domB) 0) (dB + 1) with
      | none => simp [hrestB] at hop
      | some pB =>
        rcases pB with ⟨restB, resB'⟩
        simp only [hrestB, Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        cases eA with
        | fvar idx ty =>
          simp only [uReplaceFVars] at heq
          cases hfi : f idx with
          | none => rw [hfi] at heq; exact heq.elim
          | some r =>
            rw [hfi] at heq
            cases r with
            | forallE d b m => exact absurd rfl ((hfProp idx _ hfi).2 d b m)
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              exact heq.elim
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact heq.elim
        | forallE domA bodyA bmA =>
          obtain ⟨hdomEq, hbodyEq, _⟩ := heq
          simp only [Expr.WScoped] at hws
          let fv0B : Expr md := .fvar dB domB
          let f1 : Nat → Option (Expr md) := fun idx =>
            if idx < dA then f idx else if idx = dA then some fv0B else none
          have hwsInst : Expr.WScoped (dA + 1) (bodyA.instantiate1 (.fvar dA domA) 0) :=
            hws.1.instantiate1 0 hws.2
          have hf1Prop : ∀ i r, f1 i = some r → r.looseBVarsBounded 0 = true ∧
              ∀ dom body bm, r ≠ .forallE dom body bm := by
            intro i r hfi
            dsimp only [f1] at hfi
            split at hfi
            · exact hfProp i r hfi
            · split at hfi
              · cases hfi; exact ⟨rfl, fun _ _ _ h => nomatch h⟩
              · exact nomatch hfi
          have hInstEq : ExprEqPW (uReplaceFVars f1 (bodyA.instantiate1 (.fvar dA domA) 0))
              (bodyB.instantiate1 fv0B 0) := by
            rw [← uReplaceFVars_instantiate1 (fun i r hr => (hf1Prop i r hr).1)]
            have h1 : uReplaceFVars f1 bodyA = uReplaceFVars f bodyA :=
              uReplaceFVars_eq_of_eq_on (M := dA) (fun i hi => by simp [f1, hi]) (fvarLeaves_lt_of_wscoped hws.2)
            have h2 : uReplaceFVars f1 (.fvar dA domA) = fv0B := by
              simp [uReplaceFVars, f1]
            rw [h1, h2]
            exact hbodyEq.instantiate1 (ExprEqPW.refl fv0B) 0
          obtain ⟨restA, resA, hrestA, hrestALen, hresEq, hdomsEq⟩ :=
            openPisAtFvars_uReplaceFVars_exprEqPW n hf1Prop hwsInst hInstEq hrestB
          refine ⟨.fvar dA domA :: restA, resA, ?_, by simp [hrestALen], ?_, ?_⟩
          · simp [openPisAtFvars, hrestA]
          · have hwsResA : Expr.WScoped (dA + 1 + n) resA := (openPisAtFvars_WScoped hrestA hwsInst).2
            have hEqEnd : uReplaceFVars (fun idx => if idx < dA then f idx else (fv0B :: restB)[idx - dA]?) resA =
                uReplaceFVars (fun idx => if idx < dA + 1 then f1 idx else restB[idx - (dA + 1)]?) resA := by
              refine uReplaceFVars_eq_of_eq_on (M := dA + 1 + n) (fun i _ => ?_) (fvarLeaves_lt_of_wscoped hwsResA)
              by_cases h1 : i < dA
              · simp [h1, show i < dA + 1 by omega, f1]
              · by_cases h2 : i = dA
                · subst h2; simp [f1]
                · have hsub : i - dA = (i - (dA + 1)) + 1 := by omega
                  simp [h1, show ¬ i < dA + 1 by omega, hsub]
            rw [hEqEnd]; exact hresEq
          · intro q hq
            cases q with
            | zero =>
              simp only [List.getD_cons_zero, Expr.fvarTypeD, List.take_zero]
              have hEq0 : uReplaceFVars (fun idx => if idx < dA then f idx else ([] : List (Expr md))[idx - dA]?) domA =
                  uReplaceFVars f domA :=
                uReplaceFVars_eq_of_eq_on (M := dA) (fun i hi => by simp [hi]) (fvarLeaves_lt_of_wscoped hws.1)
              rw [hEq0]; exact hdomEq
            | succ q' =>
              have hq' : q' < n := by omega
              have hdomQ := hdomsEq q' hq'
              simp only [List.getD_cons_succ, List.take_succ_cons]
              have hgetA : restA[q']? = some (restA.getD q' default) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              have hwsQ := (openPisAtFvars_WScoped hrestA hwsInst).1 q' _ hgetA
              have hEqQ : uReplaceFVars (fun idx => if idx < dA then f idx else (fv0B :: restB.take q')[idx - dA]?)
                    (restA.getD q' default).fvarTypeD =
                  uReplaceFVars (fun idx => if idx < dA + 1 then f1 idx else (restB.take q')[idx - (dA + 1)]?)
                    (restA.getD q' default).fvarTypeD := by
                refine uReplaceFVars_eq_of_eq_on (M := dA + 1 + q') (fun i _ => ?_) (fvarLeaves_lt_of_wscoped hwsQ)
                by_cases h1 : i < dA
                · simp [h1, show i < dA + 1 by omega, f1]
                · by_cases h2 : i = dA
                  · subst h2; simp [f1]
                  · have hsub : i - dA = (i - (dA + 1)) + 1 := by omega
                    simp [h1, show ¬ i < dA + 1 by omega, hsub]
              rw [hEqQ]; exact hdomQ

/-- Monotonicity of `mkPisAV` under identical domains/bits and subset-ordered leaves. -/
private theorem mkPisAV_subset_of_leaf_subset :
    ∀ {xBsA xBs0 : List (Nat × Nat × AnnotTerm)} {leafA leaf0 : AnnotTerm} {σA σ0 : Nat → V},
      xBsA.length = xBs0.length →
      (∀ q pA p0, xBsA[q]? = some pA → xBs0[q]? = some p0 →
        pA.2.1 = p0.2.1 ∧
        ∀ pre : List V, pre.length = q →
          interp V (consList pre σA) pA.2.2 = interp V (consList pre σ0) p0.2.2) →
      (∀ ys : List V, SpineFit σ0 (xBs0.map (·.2.2)) ys →
        interp V (consList ys σA) leafA ⊆ˢ interp V (consList ys σ0) leaf0) →
      interp V σA (mkPisAV xBsA leafA) ⊆ˢ interp V σ0 (mkPisAV xBs0 leaf0)
  | [], [], leafA, leaf0, σA, σ0, _, _, hLeaf => by
    simpa [mkPisAV, consList] using hLeaf [] trivial
  | [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | pA :: restA, p0 :: rest0, leafA, leaf0, σA, σ0, hlen, hDoms, hLeaf => by
    have h0 := hDoms 0 pA p0 rfl rfl
    have hDom0 : interp V σA pA.2.2 = interp V σ0 p0.2.2 := by simpa [consList] using h0.2 [] rfl
    have hSubRest : ∀ x, x ∈ˢ interp V σ0 p0.2.2 →
        interp V (cons x σA) (mkPisAV restA leafA) ⊆ˢ interp V (cons x σ0) (mkPisAV rest0 leaf0) := by
      intro x hx
      refine mkPisAV_subset_of_leaf_subset (by simpa using hlen) (fun q qA q0 hqA hq0 => ?_)
        (fun ys hys => ?_)
      · have hq := hDoms (q + 1) qA q0 (by simpa using hqA) (by simpa using hq0)
        exact ⟨hq.1, fun pre hpre => by simpa [consList] using hq.2 (x :: pre) (by simp [hpre])⟩
      · simpa [consList] using hLeaf (x :: ys) ⟨hx, hys⟩
    show piR pA.2.1 (interp V σA pA.2.2) (fun x => interp V (cons x σA) (mkPisAV restA leafA)) ⊆ˢ
      piR p0.2.1 (interp V σ0 p0.2.2) (fun x => interp V (cons x σ0) (mkPisAV rest0 leaf0))
    rw [h0.1, hDom0]
    by_cases hv : p0.2.1 = 0
    · rw [hv, piR_zero, piR_zero]
      intro z hz
      rw [eq_pt_of_mem_truthVal hz]
      exact pt_mem_truthVal fun x hx => by
        obtain ⟨y, hy⟩ := of_mem_truthVal hz x hx
        exact ⟨y, hSubRest x hx y hy⟩
    · intro f hf
      rw [piR_pos hv] at hf ⊢
      rw [← eq_graph_app_of_mem_piSet hf]
      exact graph_mem_piSet fun x hx =>
        hSubRest x hx _ (app_mem_of_mem_piSet hf hx)

/-- Eliminating `f ∈ˢ interp V σA (mkPisAV xBsA leafA)` along a fitting spine `xs` in BOTH
positive (`v ≠ 0`) and `Prop` (`v = 0`) binder regimes when `mkPisAV xBsA leafA ⊆ mkPisAV xBs0 leaf0`
and `mkPisAV xBs0 leaf0` is `AnnotValid`. -/
theorem mem_mkPisAV_appList_of_sub :
    ∀ {xBsA xBs0 : List (Nat × Nat × AnnotTerm)} {leafA leaf0 : AnnotTerm} {σA σ0 : Nat → V}
      {f : V} {xs : List V},
      xBsA.length = xBs0.length →
      (∀ q pA p0, xBsA[q]? = some pA → xBs0[q]? = some p0 →
        pA.2.1 = p0.2.1 ∧
        ∀ pre : List V, pre.length = q →
          interp V (consList pre σA) pA.2.2 = interp V (consList pre σ0) p0.2.2) →
      (∀ ys : List V, SpineFit σ0 (xBs0.map (·.2.2)) ys →
        interp V (consList ys σA) leafA ⊆ˢ interp V (consList ys σ0) leaf0) →
      AnnotValid V σ0 (mkPisAV xBs0 leaf0) →
      f ∈ˢ interp V σA (mkPisAV xBsA leafA) →
      SpineFit σ0 (xBs0.map (·.2.2)) xs →
      appList f xs ∈ˢ interp V (consList xs σA) leafA
  | [], [], _, _, _, _, _, [], _, _, _, _, hf, _ => hf
  | [], [], _, _, _, _, _, _ :: _, _, _, _, _, _, hsp => hsp.elim
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, _, _, _, [], _, _, _, _, _, hsp => hsp.elim
  | pA :: restA, p0 :: rest0, leafA, leaf0, σA, σ0, f, x :: xs, hlen, hDoms, hLeaf, hav, hf, hsp => by
    have h0 := hDoms 0 pA p0 rfl rfl
    have hDom0 : interp V σA pA.2.2 = interp V σ0 p0.2.2 := by simpa [consList] using h0.2 [] rfl
    have hxA : x ∈ˢ interp V σA pA.2.2 := hDom0.symm ▸ hsp.1
    simp only [mkPisAV, AnnotValid_pi] at hav
    have hSubRest : interp V (cons x σA) (mkPisAV restA leafA) ⊆ˢ
        interp V (cons x σ0) (mkPisAV rest0 leaf0) :=
      mkPisAV_subset_of_leaf_subset (by simpa using hlen)
        (fun q qA q0 hqA hq0 =>
          let hq := hDoms (q + 1) qA q0 (by simpa using hqA) (by simpa using hq0)
          ⟨hq.1, fun pre hpre => by simpa [consList] using hq.2 (x :: pre) (by simp [hpre])⟩)
        (fun ys hys => by simpa [consList] using hLeaf (x :: ys) ⟨hsp.1, hys⟩)
    have hAppMem : app f x ∈ˢ interp V (cons x σA) (mkPisAV restA leafA) := by
      have hf' : f ∈ˢ piR p0.2.1 (interp V σA pA.2.2)
          (fun y => interp V (cons y σA) (mkPisAV restA leafA)) := by
        rw [← h0.1]; exact hf
      by_cases hv : p0.2.1 = 0
      · rw [hv] at hf'
        have hfPt : f = pt := eq_pt_of_mem_univZero piR_zero_mem_univZero hf'
        obtain ⟨y, hy⟩ := piR_zero_elim hf' hxA
        have hUz0 : interp V (cons x σ0) (mkPisAV rest0 leaf0) ∈ˢ (univZero : V) :=
          hav.2.2 hv x hsp.1
        have hUzA : interp V (cons x σA) (mkPisAV restA leafA) ∈ˢ (univZero : V) :=
          mem_univZero.mpr fun z hz => mem_univZero.mp hUz0 z (hSubRest z hz)
        have hyPt : y = pt := eq_pt_of_mem_univZero hUzA hy
        rw [hfPt, app_pt, ← hyPt]; exact hy
      · exact app_mem_piR_pos hv hf' hxA
    rw [appList_cons, consList_cons]
    exact mem_mkPisAV_appList_of_sub (by simpa using hlen)
      (fun q qA q0 hqA hq0 =>
        let hq := hDoms (q + 1) qA q0 (by simpa using hqA) (by simpa using hq0)
        ⟨hq.1, fun pre hpre => by simpa [consList] using hq.2 (x :: pre) (by simp [hpre])⟩)
      (fun ys hys => by simpa [consList] using hLeaf (x :: ys) ⟨hsp.1, hys⟩)
      (hav.2.1 x hsp.1) hAppMem hsp.2

/-- Applying a member of `mkPisAV xBs leafA` (which is `AnnotValid`) along a fitting spine `xs`
lands in `interp V (consList xs σ) leafA`. -/
theorem appList_mem_of_mem_mkPisAV {xBs : List (Nat × Nat × AnnotTerm)} {leafA : AnnotTerm}
    {σ : Nat → V} {f : V} {xs : List V}
    (hf : f ∈ˢ interp V σ (mkPisAV xBs leafA))
    (hav : AnnotValid V σ (mkPisAV xBs leafA))
    (hxs : SpineFit σ (xBs.map (·.2.2)) xs) :
    appList f xs ∈ˢ interp V (consList xs σ) leafA :=
  mem_mkPisAV_appList_of_sub rfl
    (fun _ pA p0 h1 h2 => by
      obtain rfl := Option.some.inj (h1.symm.trans h2)
      exact ⟨rfl, fun _ _ => rfl⟩)
    (fun _ _ _ h => h) hav hf hxs

omit [SetTheory V] in
/-- Invert `denoteMeta` on `Expr.mkAppN f args`. -/
theorem denoteMeta_mkAppN_inv {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {args : List (Expr md)} {f : Expr md} {a : AnnotTerm},
      denoteMeta acval env φ d (Expr.mkAppN f args) = some a →
      ∃ (fa : AnnotTerm) (argAs : List AnnotTerm),
        denoteMeta acval env φ d f = some fa ∧
        DenoteMetaSpine acval env φ d args argAs ∧
        a = AnnotTerm.mkAppN fa argAs
  | [], _, a, h => ⟨a, [], h, .nil, rfl⟩
  | x :: xs, f, a, h => by
    obtain ⟨fxA, xsA, hfx, hxs, rfl⟩ := denoteMeta_mkAppN_inv (f := .app f x) h
    rw [denoteMeta_app] at hfx
    cases hf : denoteMeta acval env φ d f with
    | none => rw [hf] at hfx; exact nomatch hfx
    | some fA =>
      cases hx : denoteMeta acval env φ d x with
      | none => rw [hf, hx] at hfx; exact nomatch hfx
      | some xA =>
        rw [hf, hx] at hfx; cases hfx
        exact ⟨fA, xA :: xsA, rfl, .cons hx hxs, rfl⟩

/-! ### 5.2B.2: Ambient root bundle `NestAmb`, positivity frame `PosFrame`, and container group extension -/


omit [SetTheory V] in
/-- Transport `openPisAtFvars` across `ExprEqPW`. -/
theorem openPisAtFvars_exprEqPW :
    ∀ (n : Nat) {e₁ e₂ : Expr md} {d : Nat} {xs₂ : List (Expr md)} {leaf₂ : Expr md},
      ExprEqPW e₁ e₂ →
      openPisAtFvars n e₂ d = some (xs₂, leaf₂) →
      ∃ xs₁ leaf₁, openPisAtFvars n e₁ d = some (xs₁, leaf₁) ∧
        xs₁.length = n ∧
        (∀ (q : Nat) (fv₁ fv₂ : Expr md), xs₁[q]? = some fv₁ → xs₂[q]? = some fv₂ →
          ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD) ∧
        ExprEqPW leaf₁ leaf₂
  | 0, e₁, e₂, _, _, _, heq, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨[], e₁, rfl, rfl, (fun _ _ _ h => nomatch h), heq⟩
  | n + 1, e₁, e₂, d, xs₂, leaf₂, heq, hop => by
    cases e₂ with
    | forallE dom₂ body₂ mb₂ =>
      cases e₁ with
      | forallE dom₁ body₁ mb₁ =>
        obtain ⟨hdom, hbody, _⟩ := heq
        simp only [openPisAtFvars] at hop
        cases hop' : openPisAtFvars n (body₂.instantiate1 (.fvar d dom₂)) (d + 1) with
        | none => rw [hop'] at hop; exact nomatch hop
        | some p =>
          rcases p with ⟨xs₂', leaf₂'⟩
          rw [hop'] at hop
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hop)
          have hinst : ExprEqPW (body₁.instantiate1 (.fvar d dom₁)) (body₂.instantiate1 (.fvar d dom₂)) :=
            ExprEqPW.instantiate1 hbody (by change d = d; rfl) 0
          obtain ⟨xs₁', leaf₁, hop₁, hlen₁, hdoms₁, hleaf₁⟩ := openPisAtFvars_exprEqPW n hinst hop'
          refine ⟨.fvar d dom₁ :: xs₁', leaf₁, by simp [openPisAtFvars, hop₁], by simp [hlen₁],
            fun q fv₁ fv₂ h1 h2 => ?_, hleaf₁⟩
          cases q with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2; exact hdom
          | succ q =>
            exact hdoms₁ q fv₁ fv₂ (by simpa using h1) (by simpa using h2)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact heq.elim
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [openPisAtFvars] at hop


theorem piTeleR_zero_mem_univZero :
    ∀ {n : Nat} {T : TeleS V n} {B : List V → V},
      (∀ bs, FitsS T bs → B bs ∈ˢ (univZero : V)) →
      piTeleR 0 T B ∈ˢ (univZero : V)
  | _, .nil, _, hB => hB [] trivial
  | _, .cons _ _, _, _ => piR_zero_mem_univZero

theorem foldr_piR_zero_mem_univZero :
    ∀ {As : List V} {B : V}, B ∈ˢ (univZero : V) →
      As.foldr (fun A acc => piR 0 A fun _ => acc) B ∈ˢ (univZero : V)
  | [], _, hB => hB
  | _ :: _, _, _ => piR_zero_mem_univZero

theorem wellDenotedV_mkAppN_of_piTeleR {ℓ : Nat} :
    ∀ {n : Nat} {T : TeleS V n} {B : List V → V} {ρ : Nat → V}
      {f : AnnotTerm} {args : List AnnotTerm},
      WellDenotedV V ρ f →
      interp V ρ f ∈ˢ piTeleR ℓ T B →
      (∀ a ∈ args, WellDenotedV V ρ a) →
      FitsS T (args.map (interp V ρ)) →
      (ℓ = 0 → ∀ bs, FitsS T bs → B bs ∈ˢ (univZero : V)) →
      WellDenotedV V ρ (AnnotTerm.mkAppN f args) ∧
      interp V ρ (AnnotTerm.mkAppN f args) ∈ˢ B (args.map (interp V ρ))
  | _, .nil, _, _, _, [], hwf, hmf, _, _, _ => ⟨hwf, hmf⟩
  | _, .nil, _, _, _, _ :: _, _, _, _, hfit, _ => False.elim hfit
  | _, .cons _ _, _, _, _, [], _, _, _, hfit, _ => False.elim hfit
  | _, .cons A T, B, ρ, f, a :: args, hwf, hmf, hwa, hfit, hB0 => by
    rw [piTeleR_cons] at hmf
    have haWd : WellDenotedV V ρ a := hwa a (.head _)
    have hzero : ℓ = 0 → ∀ x, x ∈ˢ A → piTeleR ℓ (T x) (fun bs => B (x :: bs)) ∈ˢ (univZero : V) := by
      intro h0 x hx
      subst h0
      exact piTeleR_zero_mem_univZero fun bs hbs => hB0 rfl (x :: bs) ⟨hx, hbs⟩
    have hfaWd : WellDenotedV V ρ (.app f a) := by
      refine ⟨?_, ?_⟩
      · rw [WellDenoted_app]
        exact ⟨hwf.1, haWd.1, ℓ, A, fun x => piTeleR ℓ (T x) (fun bs => B (x :: bs)),
          hmf, hfit.1, hzero⟩
      · rw [AnnotValid_app]; exact ⟨hwf.2, haWd.2⟩
    have hfaMem : interp V ρ (.app f a) ∈ˢ piTeleR ℓ (T (interp V ρ a)) (fun bs => B (interp V ρ a :: bs)) :=
      app_mem_piR hmf hfit.1 hzero
    exact wellDenotedV_mkAppN_of_piTeleR (T := T (interp V ρ a)) (B := fun bs => B (interp V ρ a :: bs))
      (f := .app f a) (args := args) hfaWd hfaMem
      (fun x hx => hwa x (.tail _ hx)) hfit.2
      fun h0 bs hbs => hB0 h0 (interp V ρ a :: bs) ⟨hfit.1, hbs⟩

theorem wellDenotedV_mkAppN_of_foldr_piR {ℓ : Nat} :
    ∀ {As : List V} {B : V} {ρ : Nat → V} {f : AnnotTerm} {args : List AnnotTerm},
      args.length = As.length →
      WellDenotedV V ρ f →
      interp V ρ f ∈ˢ As.foldr (fun A acc => piR ℓ A fun _ => acc) B →
      (∀ a ∈ args, WellDenotedV V ρ a) →
      (∀ (i : Nat) (h1 : i < args.length) (h2 : i < As.length), interp V ρ args[i] ∈ˢ As[i]) →
      (ℓ = 0 → B ∈ˢ (univZero : V)) →
      WellDenotedV V ρ (AnnotTerm.mkAppN f args) ∧
      interp V ρ (AnnotTerm.mkAppN f args) ∈ˢ B
  | [], _, _, _, [], _, hwf, hmf, _, _, _ => ⟨hwf, hmf⟩
  | [], _, _, _, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, [], hlen, _, _, _, _, _ => by simp at hlen
  | A :: As, B, ρ, f, a :: args, hlen, hwf, hmf, hwa, hmem, hB0 => by
    have haWd : WellDenotedV V ρ a := hwa a (.head _)
    have h0 : interp V ρ a ∈ˢ A := hmem 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hzero : ℓ = 0 → ∀ x, x ∈ˢ A → As.foldr (fun X acc => piR ℓ X fun _ => acc) B ∈ˢ (univZero : V) := by
      intro hℓ0 _ _
      subst hℓ0
      exact foldr_piR_zero_mem_univZero (hB0 rfl)
    have hfaWd : WellDenotedV V ρ (.app f a) := by
      refine ⟨?_, ?_⟩
      · rw [WellDenoted_app]
        exact ⟨hwf.1, haWd.1, ℓ, A, fun _ => As.foldr (fun X acc => piR ℓ X fun _ => acc) B,
          hmf, h0, hzero⟩
      · rw [AnnotValid_app]; exact ⟨hwf.2, haWd.2⟩
    have hfaMem : interp V ρ (.app f a) ∈ˢ As.foldr (fun X acc => piR ℓ X fun _ => acc) B :=
      app_mem_piR hmf h0 hzero
    exact wellDenotedV_mkAppN_of_foldr_piR (As := As) (B := B) (f := .app f a) (args := args)
      (by simpa [List.length_cons] using hlen) hfaWd hfaMem
      (fun x hx => hwa x (.tail _ hx))
      (fun i h1 h2 => hmem (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) hB0

theorem interp_mkLamsAV_eq_lamTeleR {ℓ : Nat} :
    ∀ {ds : List (Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V},
      (∀ d ∈ ds, d.1 = 0 ↔ ℓ = 0) →
      interp V ρ (mkLamsAV ds body) =
        lamTeleR ℓ (teleOfFields ρ (ds.map (·.2))) fun xs => interp V (consList xs ρ) body
  | [], _, _, _ => rfl
  | (v, A) :: ds, body, ρ, hbits => by
    have hv := hbits (v, A) (.head _)
    have hbits' : ∀ d ∈ ds, d.1 = 0 ↔ ℓ = 0 := fun d hd => hbits d (.tail _ hd)
    show lamR v (interp V ρ A) (fun x => interp V (cons x ρ) (mkLamsAV ds body)) =
      lamR ℓ (interp V ρ A) (fun x => lamTeleR ℓ (teleOfFields (cons x ρ) (ds.map (·.2)))
        (fun xs => interp V (consList (x :: xs) ρ) body))
    exact lamR_zero_agree hv fun x _ => by
      simpa only [consList_cons] using interp_mkLamsAV_eq_lamTeleR hbits' (body := body) (ρ := cons x ρ)

theorem piRTele_eq_piTeleR {ℓ : Nat} :
    ∀ {ds : List (Nat × AnnotTerm)} {B : List V → V} {ρ : Nat → V},
      (∀ d ∈ ds, d.1 = 0 ↔ ℓ = 0) →
      piRTele ρ ds B = piTeleR ℓ (teleOfFields ρ (ds.map (·.2))) B
  | [], _, _, _ => rfl
  | (v, A) :: ds, B, ρ, hbits => by
    have hv := hbits (v, A) (.head _)
    have hbits' : ∀ d ∈ ds, d.1 = 0 ↔ ℓ = 0 := fun d hd => hbits d (.tail _ hd)
    show piR v (interp V ρ A) (fun x => piRTele (cons x ρ) ds (fun xs => B (x :: xs))) =
      piR ℓ (interp V ρ A) (fun x => piTeleR ℓ (teleOfFields (cons x ρ) (ds.map (·.2)))
        (fun xs => B (x :: xs)))
    exact piR_zero_agree hv fun x _ => piRTele_eq_piTeleR hbits'

theorem spineFit_getElem {ρ : Nat → V} :
    ∀ {Fs : List AnnotTerm} {xs : List V},
      SpineFit ρ Fs xs →
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < Fs.length),
        xs[i] ∈ˢ interp V (consList (xs.take i) ρ) Fs[i]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | [], _ :: _, hsp, _, _, _ => False.elim hsp
  | _ :: _, [], hsp, _, _, _ => False.elim hsp
  | F :: Fs, x :: xs, hsp, 0, _, _ => by simpa [consList] using hsp.1
  | F :: Fs, x :: xs, hsp, i + 1, h1, h2 => by
    have h := spineFit_getElem hsp.2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    simpa [consList_cons] using h

theorem exprEqPW_openPisAtFvars_uInstPisWith :
    ∀ {n d : Nat} {e₁ e₂ rest₁ rest₂ : Expr md} {fvs₁ args : List (Expr md)},
      ExprEqPW e₁ e₂ →
      args.length = n →
      (∀ i a, args[i]? = some a → ∃ dom, a = Expr.fvar (d + i) dom) →
      openPisAtFvars n e₁ d = some (fvs₁, rest₁) →
      uInstPisWith args e₂ = some rest₂ →
      ExprEqPW rest₁ rest₂
  | 0, _, _, _, _, _, _, [], he, _, _, ho, hu => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    simp only [uInstPisWith, Option.some.injEq] at hu
    obtain ⟨_, rfl⟩ := ho; subst hu; exact he
  | 0, _, _, _, _, _, _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ + 1, _, _, _, _, _, _, [], _, hlen, _, _, _ => by simp at hlen
  | n + 1, d, e₁, e₂, rest₁, rest₂, fvs₁, a :: args, he, hlen, hargs, ho, hu => by
    cases e₁ with
    | forallE dom₁ body₁ bm₁ =>
      cases e₂ with
      | forallE dom₂ body₂ bm₂ =>
        simp only [openPisAtFvars] at ho
        cases ho' : openPisAtFvars n (body₁.instantiate1 (.fvar d dom₁) 0) (d + 1) with
        | none => rw [ho'] at ho; exact nomatch ho
        | some p =>
          rw [ho'] at ho
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
          obtain ⟨domA, rfl⟩ := hargs 0 a rfl
          have hfvEq : ExprEqPW (.fvar d dom₁ : Expr md) (.fvar (d + 0) domA) := by
            change d = d + 0; omega
          have hbodyEq : ExprEqPW (body₁.instantiate1 (.fvar d dom₁) 0)
              (body₂.instantiate1 (.fvar (d + 0) domA) 0) :=
            ExprEqPW.instantiate1 he.2.1 hfvEq 0
          exact exprEqPW_openPisAtFvars_uInstPisWith hbodyEq (by simpa using hlen)
            (fun i a' ha' => by
              obtain ⟨dom', rfl⟩ := hargs (i + 1) a' (by simpa using ha')
              exact ⟨dom', by congr 1; omega⟩)
            ho' hu
      | _ => exact False.elim he
    | _ => simp [openPisAtFvars] at ho

theorem openPisAtFvars_join :
    ∀ {m n d : Nat} {e mid rest : Expr md} {fvs₁ fvs₂ : List (Expr md)},
      openPisAtFvars m e d = some (fvs₁, mid) →
      openPisAtFvars n mid (d + m) = some (fvs₂, rest) →
      openPisAtFvars (m + n) e d = some (fvs₁ ++ fvs₂, rest)
  | 0, _, _, _, _, _, _, _, h1, h2 => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa only [Nat.zero_add, Nat.add_zero, List.nil_append] using h2
  | m + 1, n, d, .forallE dom body _, mid, rest, fvs₁, fvs₂, h1, h2 => by
    simp only [openPisAtFvars] at h1
    cases ho : openPisAtFvars m (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h1; exact nomatch h1
    | some p =>
      rw [ho] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      have ih := openPisAtFvars_join ho (by rwa [show d + 1 + m = d + (m + 1) by omega])
      rw [show m + 1 + n = (m + n) + 1 by omega]
      simp only [openPisAtFvars, ih, List.cons_append]
  | _ + 1, _, _, .bvar _, _, _, _, _, h1, _ | _ + 1, _, _, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .sort _, _, _, _, _, h1, _ | _ + 1, _, _, .const _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .app _ _, _, _, _, _, h1, _ | _ + 1, _, _, .lam _ _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _, _, .lit _, _, _, _, _, h1, _
  | _ + 1, _, _, .proj _ _ _, _, _, _, _, h1, _ => by simp [openPisAtFvars] at h1


/-- Canonical recursor level parameter list determined by `(spec, w)`. -/
def recLevelParams (spec : UniformBlockSpec md) (w : UniformRecsWitness md) :
    List LevelParam :=
  if spec.largeElim then
    match w.elimLp with
    | some lp => lp :: spec.lps
    | none => spec.lps
  else spec.lps

omit [SetTheory V] in
theorem recLevelParams_eq {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformRecsWitness md}
    (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    {r : UniformRecSpec md} (hr : r ∈ spec.recs) :
    r.cv.levelParams = recLevelParams spec w := by
  rcases h.elim_ok with ⟨hL, _, hR⟩ | ⟨hL, lp, hlp, _, _, hR, _⟩
  · simp only [recLevelParams, hL, Bool.false_eq_true, ↓reduceIte]; exact hR r hr
  · simp only [recLevelParams, hL, ↓reduceIte, hlp]; exact hR r hr

/-- Canonical level valuation projecting `ψ` onto `recLevelParams spec w`. -/
def canonLvl (spec : UniformBlockSpec md) (w : UniformRecsWitness md)
    (ψ : LevelParam → Nat) : LevelParam → Nat :=
  fun lp => if lp ∈ recLevelParams spec w then ψ lp else 0

omit [SetTheory V] in
theorem canonLvl_eq_of_agree {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformRecsWitness md}
    (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    {r : UniformRecSpec md} (hr : r ∈ spec.recs)
    {ψ₁ ψ₂ : LevelParam → Nat} (hag : ∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) :
    canonLvl spec w ψ₁ = canonLvl spec w ψ₂ := by
  funext lp
  simp only [canonLvl]
  split
  · next hmem => rw [← recLevelParams_eq h hr] at hmem; exact hag lp hmem
  · rfl


theorem bvarsBelow_mkLamsAV_of {d : Nat} :
    ∀ {ds : List (Nat × AnnotTerm)} {body : AnnotTerm},
      (∀ (i : Nat) (p : Nat × AnnotTerm), ds[i]? = some p → Term.bvarsBelow (d + i) p.2.erase) →
      Term.bvarsBelow (d + ds.length) body.erase →
      Term.bvarsBelow d (mkLamsAV ds body).erase
  | [], _, _, hb => by simpa only [mkLamsAV, List.length_nil, Nat.add_zero] using hb
  | (_, A) :: ds, body, hds, hb => by
    refine ⟨by simpa only [Nat.add_zero] using hds 0 _ rfl, ?_⟩
    exact bvarsBelow_mkLamsAV_of (d := d + 1)
      (fun i p hp => by
        have h1 := hds (i + 1) p (by simpa using hp)
        rwa [show d + (i + 1) = d + 1 + i by omega] at h1)
      (by rwa [show d + 1 + ds.length = d + (ds.length + 1) by omega])

theorem bvarsBelow_mkPisAV_of {d : Nat} :
    ∀ {ds : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm},
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ds[i]? = some p → Term.bvarsBelow (d + i) p.2.2.erase) →
      Term.bvarsBelow (d + ds.length) body.erase →
      Term.bvarsBelow d (mkPisAV ds body).erase
  | [], _, _, hb => by simpa only [mkPisAV, List.length_nil, Nat.add_zero] using hb
  | (_, _, A) :: ds, body, hds, hb => by
    refine ⟨by simpa only [Nat.add_zero] using hds 0 _ rfl, ?_⟩
    exact bvarsBelow_mkPisAV_of (d := d + 1)
      (fun i p hp => by
        have h1 := hds (i + 1) p (by simpa using hp)
        rwa [show d + (i + 1) = d + 1 + i by omega] at h1)
      (by rwa [show d + 1 + ds.length = d + (ds.length + 1) by omega])

theorem bvarsBelow_mkAppN_of {d : Nat} :
    ∀ {f : AnnotTerm} {args : List AnnotTerm},
      Term.bvarsBelow d f.erase →
      (∀ a ∈ args, Term.bvarsBelow d a.erase) →
      Term.bvarsBelow d (AnnotTerm.mkAppN f args).erase
  | _, [], hf, _ => hf
  | f, a :: args, hf, ha =>
    bvarsBelow_mkAppN_of (f := .app f a) (args := args) ⟨hf, ha a (.head _)⟩ fun x hx => ha x (.tail _ hx)

theorem bvarsBelow_mkAppN_inv {d : Nat} :
    ∀ {f : AnnotTerm} {args : List AnnotTerm},
      Term.bvarsBelow d (AnnotTerm.mkAppN f args).erase →
      Term.bvarsBelow d f.erase ∧ ∀ a ∈ args, Term.bvarsBelow d a.erase
  | _, [], h => ⟨h, fun _ ha => nomatch ha⟩
  | f, a :: args, h => by
    obtain ⟨⟨hf, ha⟩, hargs⟩ := bvarsBelow_mkAppN_inv (f := .app f a) (args := args) h
    exact ⟨hf, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hargs x hx'⟩

theorem bvarsBelow_liftN_le {d δ c : Nat} {e : AnnotTerm}
    (hbv : Term.bvarsBelow d e.erase) :
    Term.bvarsBelow (d + δ) (e.liftN δ c).erase := by
  rw [AnnotTerm.erase_liftN]
  exact VExprAux.bvarsBelow_liftN δ e.erase d c hbv

/-- Strip types inside `.fvar` leaves so `fvarsBelow d` implies `WScoped d` without changing
`denoteMeta` or `looseBVarsBounded`. -/
def stripFvarTys : Expr md → Expr md
  | .fvar idx _ => .fvar idx (.sort .zero)
  | .app f a => .app (stripFvarTys f) (stripFvarTys a)
  | .lam t b m => .lam (stripFvarTys t) (stripFvarTys b) m
  | .forallE t b m => .forallE (stripFvarTys t) (stripFvarTys b) m
  | .letE t v b n => .letE (stripFvarTys t) (stripFvarTys v) (stripFvarTys b) n
  | .proj s i e => .proj s i (stripFvarTys e)
  | e => e

omit [SetTheory V] in
theorem exprEqPW_stripFvarTys : ∀ e : Expr md, ExprEqPW e (stripFvarTys e)
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => fun _ => rfl
  | .const _ _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .app f a => ⟨exprEqPW_stripFvarTys f, exprEqPW_stripFvarTys a⟩
  | .lam t b _ => ⟨exprEqPW_stripFvarTys t, exprEqPW_stripFvarTys b, fun _ => rfl⟩
  | .forallE t b _ => ⟨exprEqPW_stripFvarTys t, exprEqPW_stripFvarTys b, fun _ => rfl⟩
  | .letE t v b _ => ⟨exprEqPW_stripFvarTys t, exprEqPW_stripFvarTys v, exprEqPW_stripFvarTys b⟩
  | .lit _ => rfl
  | .proj _ _ e => ⟨rfl, rfl, exprEqPW_stripFvarTys e⟩

omit [SetTheory V] in
private theorem wscoped_stripFvarTys (d : Nat) : ∀ (e : Expr md),
    Expr.fvarsBelow d e → Expr.WScoped d (stripFvarTys e)
  | .bvar _, _ => by simp [stripFvarTys, Expr.WScoped]
  | .fvar _ _, h => by simp [stripFvarTys, Expr.WScoped]; exact h
  | .sort _, _ => by simp [stripFvarTys, Expr.WScoped]
  | .const _ _, _ => by simp [stripFvarTys, Expr.WScoped]
  | .app f a, h => by simp [stripFvarTys, Expr.WScoped]; exact ⟨wscoped_stripFvarTys d f h.1, wscoped_stripFvarTys d a h.2⟩
  | .lam t b _, h => by simp [stripFvarTys, Expr.WScoped]; exact ⟨wscoped_stripFvarTys d t h.1, wscoped_stripFvarTys d b h.2⟩
  | .forallE t b _, h => by simp [stripFvarTys, Expr.WScoped]; exact ⟨wscoped_stripFvarTys d t h.1, wscoped_stripFvarTys d b h.2⟩
  | .letE t v b _, h => by simp [stripFvarTys, Expr.WScoped]; exact ⟨wscoped_stripFvarTys d t h.1, wscoped_stripFvarTys d v h.2.1, wscoped_stripFvarTys d b h.2.2⟩
  | .lit _, _ => by simp [stripFvarTys, Expr.WScoped]
  | .proj _ _ e, h => by simp [stripFvarTys, Expr.WScoped]; exact wscoped_stripFvarTys d e h

theorem denoteMeta_bvarsBelow_of_fvarsBelow {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {d : Nat} {e : Expr md} {ea : AnnotTerm}
    (hfb : Expr.fvarsBelow d e) (hlb : e.looseBVarsBounded 0 = true)
    (hden : denoteMeta m.acval env φ d e = some ea) :
    Term.bvarsBelow d ea.erase := by
  have hpw := exprEqPW_stripFvarTys e
  have hden' : denoteMeta m.acval env φ d (stripFvarTys e) = some ea :=
    (denoteMeta_of_exprEqPW hpw).symm.trans hden
  have hlb' : (stripFvarTys e).looseBVarsBounded 0 = true :=
    (ExprEqPW.looseBVarsBounded hpw 0).symm.trans hlb
  exact denoteMeta_bvarsBelow m (wscoped_stripFvarTys d e hfb) hlb' hden'


end BlockRecKit

end Ix.Kernel.Model.Uniform
