module

public import IxCK.Kernel.Model.Annot.EnvModelL
public import IxCK.Kernel.Model.Annot.BitConsCross
import IxCK.Kernel.Verify.Inductives.ReplaceApps
public import IxCK.Kernel.Inductives.ReplaceConsts

public section

/-!
# The canonical constructor crest (M2)

`LfpCtorReads` (`Model/Annot/EnvModelL.lean`) records the readings of a
stored constructor type's canonical abstraction (`nestCanonCrest`: its
whole member applications abstracted at the canonical holes, its
parameters instantiated at the canonical variables) and of the members'
hole types (the formers at the canonical parameters): the terms
`CanonOf`.  Every variable they introduce is annotated `Sort 0`, so they
mention only the stored type's constants and projections: they are
prefix-bound wherever the type is (`canonOf_constsBound`) and cross
every cons the type crosses (`canonOf_consCrossAt`) — the two facts the
record's transport (`EnvModelM.lfp_ok_transport`'s `hreadC`) needs at
the cons funnel.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.Verify
open Ix.Kernel (Env Expr Key Level ConstantInfo instPisWith)

/-! ## Constant replacement -/

theorem constsBound_replaceConsts {env₀ : Env md} {f : Key md → List Level → Option (Expr md)}
    (hf : ∀ c us e, f c us = some e → ConstsBound env₀ e) :
    ∀ (e : Expr md), ConstsBound env₀ e → ConstsBound env₀ (e.replaceConsts f) := by
  intro e
  induction e with
  | bvar i => intro _; simp [Ix.Kernel.Expr.replaceConsts]
  | fvar i ty ih =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, constsBound_fvar] at h ⊢
    exact ih h
  | sort u => intro _; simp [Ix.Kernel.Expr.replaceConsts]
  | const c us =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts]
    cases hc : f c us with
    | none => exact h
    | some e => exact hf c us e hc
  | lit l => intro _; simp [Ix.Kernel.Expr.replaceConsts]
  | app a b iha ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, constsBound_app] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | lam ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, constsBound_lam] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, constsBound_forallE] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, constsBound_letE] at h ⊢
    exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s i e ih =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, constsBound_proj] at h ⊢
    exact ih h

theorem noProjAt_replaceConsts {T : Key md} {q : Nat} {f : Key md → List Level → Option (Expr md)}
    (hf : ∀ c us e, f c us = some e → Ix.Kernel.Expr.NoProjAt T q e) :
    ∀ (e : Expr md), Ix.Kernel.Expr.NoProjAt T q e →
      Ix.Kernel.Expr.NoProjAt T q (e.replaceConsts f) := by
  intro e
  induction e with
  | bvar i => intro _; simp [Ix.Kernel.Expr.replaceConsts]
  | fvar i ty ih =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, Ix.Kernel.Expr.noProjAt_fvar] at h ⊢
    exact ih h
  | sort u => intro _; simp [Ix.Kernel.Expr.replaceConsts]
  | const c us =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts]
    cases hc : f c us with
    | none => exact h
    | some e => exact hf c us e hc
  | lit l => intro _; simp [Ix.Kernel.Expr.replaceConsts]
  | app a b iha ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, Ix.Kernel.Expr.noProjAt_app] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | lam ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, Ix.Kernel.Expr.noProjAt_lam] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, Ix.Kernel.Expr.noProjAt_forallE] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, Ix.Kernel.Expr.noProjAt_letE] at h ⊢
    exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s i e ih =>
    intro h
    simp only [Ix.Kernel.Expr.replaceConsts, Ix.Kernel.Expr.noProjAt_proj] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-! ## Instantiation along a telescope -/

theorem constsBound_instPisWith {env₀ : Env md} :
    ∀ {as : List (Expr md)} {e r : Expr md}, (∀ a ∈ as, ConstsBound env₀ a) → ConstsBound env₀ e →
      instPisWith as e = some r → ConstsBound env₀ r
  | [], e, r, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, e, r, has, he, h => by
    match e, h with
    | .forallE t b m, h =>
      have h' : instPisWith as (b.instantiate1 a) = some r := h
      simp only [constsBound_forallE] at he
      exact constsBound_instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (ConstsBound.instantiate1 (has a List.mem_cons_self) b 0 he.2) h'

theorem noProjAt_instPisWith {T : Key md} {q : Nat} :
    ∀ {as : List (Expr md)} {e r : Expr md}, (∀ a ∈ as, Ix.Kernel.Expr.NoProjAt T q a) →
      Ix.Kernel.Expr.NoProjAt T q e → instPisWith as e = some r → Ix.Kernel.Expr.NoProjAt T q r
  | [], e, r, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, e, r, has, he, h => by
    match e, h with
    | .forallE t b m, h =>
      have h' : instPisWith as (b.instantiate1 a) = some r := h
      simp only [Ix.Kernel.Expr.noProjAt_forallE] at he
      exact noProjAt_instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (Ix.Kernel.Expr.NoProjAt.instantiate1 (has a List.mem_cons_self) b 0 he.2) h'

/-! ## The whole-application replacement -/

theorem constsBound_replaceApps {env₀ : Env md} {f : Key md → List Level → Option (Expr md)} {b n : Nat}
    (hf : ∀ c us e, f c us = some e → ConstsBound env₀ e) :
    ∀ (e : Expr md), ConstsBound env₀ e → ConstsBound env₀ (e.replaceApps f b n) := by
  intro e
  induction e with
  | bvar i => intro _; simp [Ix.Kernel.Expr.replaceApps]
  | fvar i ty ih => intro h; simpa [Ix.Kernel.Expr.replaceApps] using h
  | sort u => intro _; simp [Ix.Kernel.Expr.replaceApps]
  | const c us =>
    intro h
    rw [Ix.Kernel.Expr.replaceApps_const]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := Ix.Kernel.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · exact h
  | lit l => intro _; simp [Ix.Kernel.Expr.replaceApps]
  | app a x iha ihx =>
    intro h
    rw [Ix.Kernel.Expr.replaceApps_app]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := Ix.Kernel.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · simp only [constsBound_app] at h ⊢
      exact ⟨iha h.1, ihx h.2⟩
  | lam ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, constsBound_lam] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, constsBound_forallE] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, constsBound_letE] at h ⊢
    exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s i e ih =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, constsBound_proj] at h ⊢
    exact ih h

theorem noProjAt_replaceApps {T : Key md} {q : Nat} {f : Key md → List Level → Option (Expr md)}
    {b n : Nat} (hf : ∀ c us e, f c us = some e → Ix.Kernel.Expr.NoProjAt T q e) :
    ∀ (e : Expr md), Ix.Kernel.Expr.NoProjAt T q e →
      Ix.Kernel.Expr.NoProjAt T q (e.replaceApps f b n) := by
  intro e
  induction e with
  | bvar i => intro _; simp [Ix.Kernel.Expr.replaceApps]
  | fvar i ty ih => intro h; simpa [Ix.Kernel.Expr.replaceApps] using h
  | sort u => intro _; simp [Ix.Kernel.Expr.replaceApps]
  | const c us =>
    intro h
    rw [Ix.Kernel.Expr.replaceApps_const]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := Ix.Kernel.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · exact h
  | lit l => intro _; simp [Ix.Kernel.Expr.replaceApps]
  | app a x iha ihx =>
    intro h
    rw [Ix.Kernel.Expr.replaceApps_app]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := Ix.Kernel.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · simp only [Ix.Kernel.Expr.noProjAt_app] at h ⊢
      exact ⟨iha h.1, ihx h.2⟩
  | lam ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, Ix.Kernel.Expr.noProjAt_lam] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b m iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, Ix.Kernel.Expr.noProjAt_forallE] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, Ix.Kernel.Expr.noProjAt_letE] at h ⊢
    exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s i e ih =>
    intro h
    simp only [Ix.Kernel.Expr.replaceApps, Ix.Kernel.Expr.noProjAt_proj] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-! ## The canonical crest -/

theorem mem_canonParams {nP : Nat} {x : Expr md} (h : x ∈ canonParams nP) :
    ∃ i, i < nP ∧ x = .fvar i (.sort .zero) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem canonOf_constsBound {env₀ : Env md} {ty A : Expr md} (he : ConstsBound env₀ ty)
    (hA : CanonOf ty A) : ConstsBound env₀ A := by
  have hp : ∀ n, ∀ x ∈ canonParams n, ConstsBound env₀ x := fun _ x hx => by
    obtain ⟨i, -, rfl⟩ := mem_canonParams hx
    simp
  rcases hA with ⟨names, us, n, hA⟩ | ⟨n, hA⟩
  · unfold Ix.Kernel.nestCanonCrest at hA
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hA
    refine constsBound_replaceApps (fun c us' r hr => ?_) _ (constsBound_instPisWith (hp _) he ht)
    obtain ⟨m, -, -, -, rfl⟩ := Ix.Kernel.nestCanonSub_some hr
    simp
  · exact constsBound_instPisWith (hp _) he hA

theorem canonOf_noProjAt {T : Key md} {q : Nat} {ty A : Expr md}
    (he : Ix.Kernel.Expr.NoProjAt T q ty) (hA : CanonOf ty A) : Ix.Kernel.Expr.NoProjAt T q A := by
  have hp : ∀ n, ∀ x ∈ canonParams n, Ix.Kernel.Expr.NoProjAt T q x := fun _ x hx => by
    obtain ⟨i, -, rfl⟩ := mem_canonParams hx
    simp
  rcases hA with ⟨names, us, n, hA⟩ | ⟨n, hA⟩
  · unfold Ix.Kernel.nestCanonCrest at hA
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hA
    refine noProjAt_replaceApps (fun c us' r hr => ?_) _ (noProjAt_instPisWith (hp _) he ht)
    obtain ⟨m, -, -, -, rfl⟩ := Ix.Kernel.nestCanonSub_some hr
    simp
  · exact noProjAt_instPisWith (hp _) he hA

theorem canonOf_consCrossAt {c₀ : ConstantInfo md} {ty A : Expr md} (he : ConsCrossAt c₀ ty)
    (hA : CanonOf ty A) : ConsCrossAt c₀ A :=
  fun tbl heq q => canonOf_noProjAt (he tbl heq q) hA

theorem canonParams_getElem? {nP i : Nat} {x : Expr md} (h : (canonParams nP)[i]? = some x) :
    x = .fvar i (.sort .zero) := by
  have hi : i < nP := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa [canonParams, Ix.Kernel.nestPhs] using this
  simp [canonParams, Ix.Kernel.nestPhs, List.getElem?_range hi] at h
  exact h.symm

theorem canonParams_length (nP : Nat) : (canonParams (md := md) nP).length = nP := by
  simp [canonParams, Ix.Kernel.nestPhs]

end Ix.Kernel.Model
