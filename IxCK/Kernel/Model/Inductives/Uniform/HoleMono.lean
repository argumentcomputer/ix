module

public import IxCK.Kernel.Semantics.NoBVar
public import IxCK.Kernel.Semantics.Tower.TowerLeaf

@[expose] public section

/-!
# Monotonicity in the holes, case by case

The semantic half of positivity-to-monotonicity, over readings (`AnnotTerm`) and
`interp`, one lemma per case of the positivity walk (`const`, `pi`, `holeApp`,
`whnf` step, and field telescopes). Ported cleanly from `con-leche` `7efab4142`.
-/

namespace Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open SetTheory
open Ix.Kernel.SetTheory.Tower

universe uv

variable {V : Type uv} [SetTheory V]

/-! ## Local helpers on `piR` and `mkAppN` -/

/-- Monotonicity of `piR` in its codomain family. -/
theorem piR_subset_mono {v : Nat} {A : V} {B B' : V → V}
    (h : ∀ x, x ∈ˢ A → B x ⊆ˢ B' x) : piR v A B ⊆ˢ piR v A B' := by
  by_cases hv : v = 0
  · subst hv
    rw [piR_zero, piR_zero]
    intro y hy
    rw [eq_pt_of_mem_truthVal hy]
    refine pt_mem_truthVal fun x hx => ?_
    obtain ⟨z, hz⟩ := of_mem_truthVal hy x hx
    exact ⟨z, h x hx z hz⟩
  · rw [piR_pos hv, piR_pos hv]
    intro f hf
    rw [← eq_graph_app_of_mem_piSet hf]
    exact graph_mem_piSet fun x hx => h x hx _ (app_mem_of_mem_piSet hf hx)

/-- `interp` of an iterated application equals `foldl app` over the mapped arguments. -/
theorem interp_mkAppN_foldl (ρ : Nat → V) :
    ∀ (f : AnnotTerm) (es : List AnnotTerm),
      interp V ρ (AnnotTerm.mkAppN f es) = (es.map (interp V ρ)).foldl SetTheory.app (interp V ρ f)
  | _, [] => rfl
  | f, e :: es => by
    rw [AnnotTerm.mkAppN_cons, interp_mkAppN_foldl ρ (.app f e) es, interp_app, List.map_cons,
      List.foldl_cons]

/-! ## The relation and the two predicates -/

/-- A relation from a smaller frame to a larger one. -/
abbrev FrameRel (V : Type uv) := (Nat → V) → (Nat → V) → Prop

/-- **Positive**: the reading grows along the relation. -/
def MonoOn (R : FrameRel V) (a : AnnotTerm) : Prop :=
  ∀ ρ ρ', R ρ ρ' → interp V ρ a ⊆ˢ interp V ρ' a

/-- **Hole-free**: the reading is the same at related frames. -/
def ConstOn (R : FrameRel V) (a : AnnotTerm) : Prop :=
  ∀ ρ ρ', R ρ ρ' → interp V ρ a = interp V ρ' a

namespace FrameRel

/-- **Under a binder** of domain `A`: the same bound value at both
frames, a member of the SMALLER frame's domain. -/
def under (R : FrameRel V) (A : AnnotTerm) : FrameRel V :=
  fun σ σ' => ∃ x ρ ρ', σ = cons x ρ ∧ σ' = cons x ρ' ∧ R ρ ρ' ∧ x ∈ˢ interp V ρ A

/-- **Along a field telescope**: under each field in turn. -/
def underTele : FrameRel V → List AnnotTerm → FrameRel V
  | R, [] => R
  | R, F :: Fs => underTele (R.under F) Fs

/-- Related frames agree off the positions `P` (the holes). -/
def AgreesOff (R : FrameRel V) (P : Nat → Prop) : Prop :=
  ∀ ρ ρ', R ρ ρ' → AgreeOff P ρ ρ'

theorem AgreesOff.under {R : FrameRel V} {P : Nat → Prop} (h : R.AgreesOff P) (A : AnnotTerm) :
    (R.under A).AgreesOff (shiftP P) := by
  rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, -⟩
  exact agreeOff_cons (h ρ ρ' hR) x

/-- The frames a fitting spine reaches are related along the
telescope. -/
theorem underTele_consList :
    ∀ {R : FrameRel V} {ρ ρ' : Nat → V} (Fs : List AnnotTerm) (as : List V),
      R ρ ρ' → SpineFit ρ Fs as → R.underTele Fs (consList as ρ) (consList as ρ')
  | _, _, _, [], [], hR, _ => hR
  | _, _, _, [], _ :: _, _, h => h.elim
  | _, _, _, _ :: _, [], _, h => h.elim
  | _, ρ, ρ', _ :: Fs, a :: as, hR, h =>
    underTele_consList (R := _) Fs as ⟨a, ρ, ρ', rfl, rfl, hR, h.1⟩ h.2

end FrameRel

/-! ## The cases -/

/-- A hole-free reading is (trivially) positive. -/
theorem ConstOn.monoOn {R : FrameRel V} {a : AnnotTerm} (h : ConstOn R a) : MonoOn R a :=
  fun ρ ρ' hR => by rw [h ρ ρ' hR]; exact Subset.refl _

/-- **`const`**: a reading that mentions no hole is hole-free. -/
theorem ConstOn.of_noBVar {R : FrameRel V} {P : Nat → Prop} (hR : R.AgreesOff P)
    {a : AnnotTerm} (h : NoBVar P a) : ConstOn R a :=
  fun ρ ρ' hr => interp_congr_noBVar a h (hR ρ ρ' hr)

/-- **The `whnf` step**: a term whose reading is the reading of a
positive reduct, at every frame of the domain `Q` the relation lives
in, is positive. -/
theorem MonoOn.of_eqOn {R : FrameRel V} {Q : (Nat → V) → Prop}
    (hdom : ∀ ρ ρ', R ρ ρ' → Q ρ ∧ Q ρ') {a b : AnnotTerm}
    (heq : ∀ ρ, Q ρ → interp V ρ a = interp V ρ b) (hb : MonoOn R b) : MonoOn R a := by
  intro ρ ρ' hR
  rw [heq ρ (hdom ρ ρ' hR).1, heq ρ' (hdom ρ ρ' hR).2]
  exact hb ρ ρ' hR

/-- The same for `ConstOn`. -/
theorem ConstOn.of_eqOn {R : FrameRel V} {Q : (Nat → V) → Prop}
    (hdom : ∀ ρ ρ', R ρ ρ' → Q ρ ∧ Q ρ') {a b : AnnotTerm}
    (heq : ∀ ρ, Q ρ → interp V ρ a = interp V ρ b) (hb : ConstOn R b) : ConstOn R a := by
  intro ρ ρ' hR
  rw [heq ρ (hdom ρ ρ' hR).1, heq ρ' (hdom ρ ρ' hR).2]
  exact hb ρ ρ' hR

/-- **`pi`**: a product with a hole-free domain and a positive codomain
is positive. -/
theorem MonoOn.pi {R : FrameRel V} {A B : AnnotTerm} (u v : Nat) (hA : ConstOn R A)
    (hB : MonoOn (R.under A) B) : MonoOn R (.pi u v A B) := by
  intro ρ ρ' hR
  rw [interp_pi, interp_pi, ← hA ρ ρ' hR]
  exact piR_subset_mono fun x hx => hB _ _ ⟨x, ρ, ρ', rfl, rfl, hR, hx⟩

/-- **The hole order at position `h`**: at related frames the hole's
values, applied to any `n` arguments, grow (a curried family over its
parameters and indices, compared at its full arity). -/
def HoleOn (R : FrameRel V) (h n : Nat) : Prop :=
  ∀ ρ ρ', R ρ ρ' → ∀ as : List V, as.length = n → as.foldl app (ρ h) ⊆ˢ as.foldl app (ρ' h)

/-- The hole order survives a binder (the hole one position further). -/
theorem HoleOn.under {R : FrameRel V} {h n : Nat} (hh : HoleOn R h n) (A : AnnotTerm) :
    HoleOn (R.under A) (h + 1) n := by
  rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, -⟩ as has
  exact hh ρ ρ' hR as has

/-- **`holeApp`**: a hole applied to hole-free arguments, at its full
arity, is positive. -/
theorem MonoOn.holeApp {R : FrameRel V} {h : Nat} {es : List AnnotTerm}
    (hh : HoleOn R h es.length) (hes : ∀ e ∈ es, ConstOn R e) :
    MonoOn R (AnnotTerm.mkAppN (.bvar h) es) := by
  intro ρ ρ' hR
  rw [interp_mkAppN_foldl, interp_mkAppN_foldl, interp_bvar, interp_bvar]
  have hmap : es.map (interp V ρ) = es.map (interp V ρ') :=
    List.map_congr_left fun e he => hes e he ρ ρ' hR
  rw [hmap]
  exact hh ρ ρ' hR _ (by simp)

/-! ## The field telescope -/

/-- **Every field positive under its predecessors.** -/
def TeleMonoOn : FrameRel V → List AnnotTerm → Prop
  | _, [] => True
  | R, F :: Fs => MonoOn R F ∧ TeleMonoOn (R.under F) Fs

/-- **A fitting spine fits the larger telescope.** -/
theorem spineFit_mono :
    ∀ {R : FrameRel V} (Fs : List AnnotTerm), TeleMonoOn R Fs →
      ∀ {ρ ρ' : Nat → V}, R ρ ρ' → ∀ {as : List V}, SpineFit ρ Fs as → SpineFit ρ' Fs as
  | _, [], _, _, _, _, [], _ => trivial
  | _, [], _, _, _, _, _ :: _, h => h.elim
  | _, _ :: _, _, _, _, _, [], h => h.elim
  | _, _ :: Fs, ⟨hF, hFs⟩, ρ, ρ', hR, a :: _, h =>
    ⟨hF ρ ρ' hR a h.1, spineFit_mono Fs hFs ⟨a, ρ, ρ', rfl, rfl, hR, h.1⟩ h.2⟩

/-! ## Hole-free telescopes (an unreached member's hole) -/

/-- No field of the telescope mentions the positions `P` (shifted under
its predecessors). -/
def NoBVarTele : (Nat → Prop) → List AnnotTerm → Prop
  | _, [] => True
  | P, F :: Fs => NoBVar P F ∧ NoBVarTele (shiftP P) Fs

end Ix.Kernel.Semantics
