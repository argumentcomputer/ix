import IxCC.Own.Proof.Heap
import IxCC.Own.Semantics

/-! Policy-independent value lemmas copied mechanically from Own.Proof.Immortal for scratch RC refinement. No immortal-heap premise is used. Production files and fences remain unchanged. -/

set_option autoImplicit false
namespace IxCC.Own.Plain.Values

variable {nc : Bool}
open IxCC.Sem (Forall2)
open IxCC.Own.Proof
variable {H : Heap nc}

theorem den_lit_inv {H : Heap} {v : RVal} {l : Lam.Lit} (h : Den H v (.lit l)) : v = .lit l := by
  cases v with
  | lit l' => simp only [Den, Heap.value?, toFir, Option.some.injEq, Fir.Val.lit.injEq] at h; rw [h]
  | ctor0 c => simp [Den, Heap.value?, toFir] at h
  | erased => simp [Den, Heap.value?, toFir] at h
  | loc ℓ =>
    obtain ⟨_, _, _, _, _, hw, _⟩ := den_loc h
    cases hw

theorem den_erased_inv {v : RVal} (h : Den H v .erased) : v = .erased := by
  cases v with
  | lit l' => simp [Den, Heap.value?, toFir] at h
  | ctor0 c => simp [Den, Heap.value?, toFir] at h
  | erased => rfl
  | loc ℓ =>
    obtain ⟨_, _, _, _, ⟨_, _, hw⟩ | ⟨_, _, hw, _⟩⟩ := den_locN h <;> cases hw

theorem dens_of_toFirList {fuel : Nat} (hf : fuel ≤ H.size + 1) :
    ∀ {vs : List RVal} {ws : List Fir.Val}, toFirList H fuel vs = some ws → Forall2 (Den H) vs ws
  | [], ws, h => by simp only [toFirList, Option.some.injEq] at h; subst h; exact .nil
  | v :: vs, ws, h => by
    simp only [toFirList] at h
    cases hv : toFir H fuel v with
    | none => rw [hv] at h; cases h
    | some w =>
      cases hvs : toFirList H fuel vs with
      | none => rw [hv, hvs] at h; cases h
      | some ws' =>
        rw [hv, hvs] at h
        simp only [Option.some.injEq] at h
        subst h
        exact .cons (toFir_ext (Ext.refl H) hf hv) (dens_of_toFirList hf hvs)

/-- A literal peels as its denotation does, in either mode. -/
theorem asCtor_den_lit (K : Lam.Known) (l : Lam.Lit) :
    (∀ key fs, (Fir.Val.lit l).asCtor K = some (key, fs) →
      ∃ vs, (RVal.lit l).asCtor K H = some (key, vs) ∧ Forall2 (Den H) vs fs) ∧
      ((Fir.Val.lit l).asCtor K = none → (RVal.lit l).asCtor K H = none) := by
  rcases l with (_ | n) | s
  · refine ⟨fun key fs hk => ?_, fun hk => ?_⟩
    · simp only [Fir.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hk
      obtain ⟨c, hc, rfl, rfl⟩ := hk
      exact ⟨[], by simp [RVal.asCtor, hc], .nil⟩
    · simp only [Fir.Val.asCtor, Option.map_eq_none_iff] at hk
      simp [RVal.asCtor, hk]
  · refine ⟨fun key fs hk => ?_, fun hk => ?_⟩
    · simp only [Fir.Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hk
      obtain ⟨c, hc, rfl, rfl⟩ := hk
      exact ⟨[.lit (.nat n)], by simp [RVal.asCtor, hc], .cons (den_lit H _) .nil⟩
    · simp only [Fir.Val.asCtor, Option.map_eq_none_iff] at hk
      simp [RVal.asCtor, hk]
  · exact ⟨fun _ _ hk => by simp [Fir.Val.asCtor] at hk, fun _ => by simp [RVal.asCtor]⟩

theorem asCtor_den (K : Lam.Known) {v : RVal} {w : Fir.Val} (h : Den H v w) :
    (∀ key fs, w.asCtor K = some (key, fs) → ∃ vs, v.asCtor K H = some (key, vs) ∧ Forall2 (Den H) vs fs) ∧
      (w.asCtor K = none → v.asCtor K H = none) := by
  cases v with
  | lit l =>
    have : w = .lit l := by simp only [Den, Heap.value?, toFir, Option.some.injEq] at h; exact h.symm
    subst this
    exact asCtor_den_lit K l
  | ctor0 c =>
    have : w = .ctor c [] := by simp only [Den, Heap.value?, toFir, Option.some.injEq] at h; exact h.symm
    subst this
    exact ⟨fun key fs hk => by
      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨[], by simp [RVal.asCtor], .nil⟩, fun hk => by simp [Fir.Val.asCtor] at hk⟩
  | erased =>
    have : w = .erased := by simp only [Den, Heap.value?, toFir, Option.some.injEq] at h; exact h.symm
    subst this
    exact ⟨fun _ _ hk => by simp [Fir.Val.asCtor] at hk, fun _ => by simp [RVal.asCtor]⟩
  | loc ℓ =>
    obtain ⟨r, m, b, hc, ⟨n, hn, rfl⟩ | ⟨hn, ws, rfl, hws⟩⟩ := den_locN h
    · rw [asCtor_natCellN K hc hn]
      exact asCtor_den_lit K (.nat n)
    · refine ⟨fun key fs hk => ?_, fun hk => by simp [Fir.Val.asCtor] at hk⟩
      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨b.fields, asCtor_cellN K hc hn, dens_of_toFirList (by omega) hws⟩

theorem natArgs_den {H : Heap} : ∀ {vs : List RVal} {ws : List Fir.Val}, Forall2 (Den H) vs ws →
    Own.natArgs vs = Fir.natArgs ws
  | _, _, .nil => rfl
  | v :: _, w :: _, .cons hd hvs => by
    cases w with
    | lit l =>
      rw [den_lit_inv hd]
      rcases l with n | s
      · simp [Own.natArgs, Fir.natArgs, natArgs_den hvs]
      · rfl
    | ctor c fs =>
      cases v with
      | lit l => simp [Den, Heap.value?, toFir] at hd
      | _ => rfl
    | erased => rw [den_erased_inv hd]; rfl


end IxCC.Own.Plain.Values
