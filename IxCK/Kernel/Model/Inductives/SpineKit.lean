module

public import IxCK.Kernel.Model.IndSubst
public import IxCK.Kernel.Model.Annot.BitLemmas
public import IxCK.Kernel.Semantics.Tower.TowerLeaf
public import IxCK.Kernel.Model.Annot.Laws
public import IxCK.Kernel.Verify.Denote.OpenVars

public section

/-!
# Generic spine and Π-tower bookkeeping lemmas (`SpineKit`)

Small environment-independent spine and `PiTeleAV` lemmas shared by `Model/Iota`,
`Model/Inductives/Uniform/PosContKit`, `Model/Inductives/FixRecRead`, and
`Model/Inductives/StructEntryKit`, extracted so callers need not wait for the
full recursive-recursor or structure-entry reading proofs.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key Level)

variable {env : Env md} {φ : LevelParam → Nat}

/-- A read spine, re-read entry by entry at another frame. -/
theorem DenoteMetaSpine.map_map {acval : Key md → (LevelParam → Nat) → AnnotTerm} {d d' : Nat}
    {f g : Expr md → Expr md} {h : AnnotTerm → AnnotTerm} :
    ∀ {as : List (Expr md)} {vs : List AnnotTerm},
      DenoteMetaSpine acval env φ d (as.map f) vs →
      (∀ (a : Expr md) (v : AnnotTerm), a ∈ as → denoteMeta acval env φ d (f a) = some v →
        denoteMeta acval env φ d' (g a) = some (h v)) →
      DenoteMetaSpine acval env φ d' (as.map g) (vs.map h)
  | [], vs, hsp, _ => by
    cases hsp
    exact .nil
  | a :: as, vs, hsp, hfg => by
    rw [List.map_cons] at hsp
    cases hsp with
    | cons hd htl =>
      exact .cons (hfg a _ List.mem_cons_self hd)
        (DenoteMetaSpine.map_map htl fun x v hx hv => hfg x v (List.mem_cons_of_mem _ hx) hv)

/-- A canonical opening's variables are scoped. -/
theorem openFvars_WScoped {base k d : Nat} (h : base + k ≤ d) :
    ∀ (q : Nat) (x : Expr md), (openFvars base k)[q]? = some x → Expr.WScoped d x := by
  intro q x hq
  have hqk : q < k := by
    rcases Nat.lt_or_ge q k with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none (by simp; omega)] at hq
      exact nomatch hq
  rw [openFvars_getElem? hqk] at hq
  obtain rfl := (Option.some.inj hq).symm
  simp only [Expr.WScoped]
  exact ⟨by omega, trivial⟩

/-- A `mkPisAV` tower is a `PiTeleAV` over its reversed domains. -/
theorem piTeleAV_mkPisAV :
    ∀ (ds : List (Nat × Nat × AnnotTerm)) (b : AnnotTerm),
      PiTeleAV ds.length (mkPisAV ds b) ((ds.map (·.2.2)).reverse) b
  | [], _ => PiTeleAV.nil
  | d :: ds, b => by
    simp only [List.length_cons, mkPisAV, List.map_cons, List.reverse_cons]
    exact PiTeleAV.cons (piTeleAV_mkPisAV ds b)

/-- **The fit-free peel**: the syntactic Π-peel of a tower along a
spine of the tower's length is the body's instantiation sequence
(`teleFitPA_of_tower`'s spine, memberships dropped). -/
theorem peelPis_of_piTeleAV :
    ∀ (k : Nat) {T : AnnotTerm} {Γ : List AnnotTerm} {R : AnnotTerm},
      PiTeleAV k T Γ R → ∀ {ws : List AnnotTerm}, ws.length = k →
      Ix.Kernel.Model.AnnotTerm.peelPis T ws
        = some (Ix.Kernel.Model.AnnotTerm.instSeq ws (k - 1) R) := by
  intro k
  induction k with
  | zero =>
    intro T Γ R h ws hlen
    cases h
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rfl
  | succ k ihk =>
    intro T Γ R h ws hlen
    obtain ⟨u, v, A, B, Γ', rfl, rfl, htail⟩ := h.succ_inv
    match ws, hlen with
    | w :: ws', hlen =>
    have hlen' : ws'.length = k := by simpa using hlen
    have hinst := htail.inst w 0
    have := ihk hinst hlen'
    rw [show Ix.Kernel.Model.AnnotTerm.instSeq (w :: ws') (k + 1 - 1) R
        = Ix.Kernel.Model.AnnotTerm.instSeq ws' (k - 1) (R.inst w k) from by
      rw [AnnotTerm.instSeq_cons]
      simp only [Nat.add_sub_cancel]]
    rw [show (0 : Nat) + k = k from Nat.zero_add k] at this
    exact this

/-- A fitting spine's prefix fits the fields' prefix. -/
theorem spineFit_take {V : Type w} [SetTheory V] {Fs : List AnnotTerm} {ρ : Nat → V} {as : List V}
    (h : SpineFit ρ Fs as) {i : Nat} (hi : i ≤ Fs.length) :
    SpineFit ρ (Fs.take i) (as.take i) := by
  induction i generalizing Fs ρ as with
  | zero => exact trivial
  | succ i ih =>
    cases Fs with
    | nil => exact nomatch hi
    | cons F Fs' =>
      cases as with
      | nil => exact h.elim
      | cons a as' => exact ⟨h.1, ih h.2 (Nat.le_of_succ_le_succ hi)⟩

end Ix.Kernel.Model
