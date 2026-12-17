module

public import IxCK.Kernel.Semantics.Interp
public import IxCK.Kernel.SetModel.Ops
public import IxCK.Kernel.Semantics.Sat

@[expose] public section

/-!
# Base lemmas of the block route

Set-level and interpretation lemmas the lfp-block route reads that the
rest of the kernel does not: `piR` is monotone in its fibres, and the
interpretation of an application spine as a left fold.
-/

namespace Ix.Kernel.SetModel
open SetTheory

variable {V : Type u} [SetTheory V]

/-- `piR` is monotone in its fibres. -/
theorem piR_subset_mono {v : Nat} {A : V} {B B' : V → V} (h : ∀ x, x ∈ˢ A → B x ⊆ˢ B' x) :
    piR v A B ⊆ˢ piR v A B' := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [piR_zero, piR_zero]
    intro z hz
    obtain ⟨hp, rfl⟩ := mem_truthVal.mp hz
    exact mem_truthVal.mpr ⟨fun x hx => (hp x hx).elim fun y hy => ⟨y, h x hx y hy⟩, rfl⟩
  · have hv' : v ≠ 0 := Nat.pos_iff_ne_zero.mp hv
    intro f hf
    obtain ⟨hg, hB, -, -⟩ := mem_piR_pos hv' hf
    rw [piR_pos hv', ← hg]
    exact graph_mem_piSet fun x hx => h x hx _ (hB x hx)

end Ix.Kernel.SetModel

namespace Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory

variable {V : Type w} [SetTheory V]

/-- `interp` of an application spine, as a `map`-then-`foldl`. -/
theorem interp_mkAppN_foldl (ρ : Nat → V) :
    ∀ (f : AnnotTerm) (es : List AnnotTerm),
      interp V ρ (AnnotTerm.mkAppN f es) = (es.map (interp V ρ)).foldl SetTheory.app (interp V ρ f)
  | _, [] => rfl
  | f, e :: es => by
    rw [AnnotTerm.mkAppN_cons, interp_mkAppN_foldl ρ (.app f e) es]
    rfl

/-- Dropping entries shifts the valuation. -/
theorem Sat_drop {Δ : List AnnotTerm} {ρ : Nat → V} (h : Sat V Δ ρ)
    (m : Nat) : Sat V (Δ.drop m) (fun j => ρ (j + m)) := by
  intro i Aa hi
  rw [List.getElem?_drop] at hi
  have h1 := h (m + i) Aa hi
  show ρ (i + m) ∈ˢ interp V (fun j => ρ (j + i + 1 + m)) Aa
  have e : (fun j => ρ (j + i + 1 + m)) = fun j => ρ (j + (m + i) + 1) := by
    funext j; congr 1; omega
  rw [e, Nat.add_comm i m]
  exact h1

end Ix.Kernel.Semantics
