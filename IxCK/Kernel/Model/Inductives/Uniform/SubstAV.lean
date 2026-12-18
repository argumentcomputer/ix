module

public import IxCK.Kernel.Semantics.Tower.TowerLeaf
public import IxCK.Kernel.Model.Annot.Valid
import IxCK.Kernel.Verify.Denote.VClosed
import IxCK.Kernel.Semantics.Tower.TowerWire

@[expose] public section

/-!
# Parallel substitution of annotated terms (`SubstAV`)

Ports `SubstAV` from `con-leche` `7efab4142` cleanly to IxCK's `AnnotTerm`
(including `.chain` and `.bgraph`), adding `WellDenoted_substAV`,
`AnnotValid_substAV`, and `bvarsBelow_substAV`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel.SetModel
open Ix.Kernel.Term
open Ix.Kernel.SetTheory
open Ix.Kernel.Model

universe w

namespace AnnotTerm

/-- **Parallel substitution** at the cut `k`: `bvar (k + j) ↦ (τ j).liftN k`. -/
def substAV (τ : Nat → AnnotTerm) : AnnotTerm → (k : Nat) → AnnotTerm
  | .bvar i, k => if i < k then .bvar i else (τ (i - k)).liftN k
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .app f a, k => .app (substAV τ f k) (substAV τ a k)
  | .lam u A b, k => .lam u (substAV τ A k) (substAV τ b (k + 1))
  | .pi u v A B, k => .pi u v (substAV τ A k) (substAV τ B (k + 1))
  | .eqE a b, k => .eqE (substAV τ a k) (substAV τ b k)
  | .fst e, k => .fst (substAV τ e k)
  | .snd e, k => .snd (substAV τ e k)
  | .prf, _ => .prf
  | .chain g e, k => .chain (fun m => substAV τ (g m) k) (substAV τ e k)
  | .bgraph m f, k => .bgraph m (substAV τ f k)

@[simp] theorem substAV_app (τ : Nat → AnnotTerm) (f a : AnnotTerm) (k : Nat) :
    substAV τ (.app f a) k = .app (substAV τ f k) (substAV τ a k) := rfl
@[simp] theorem substAV_pi (τ : Nat → AnnotTerm) (u v : Nat) (A B : AnnotTerm) (k : Nat) :
    substAV τ (.pi u v A B) k = .pi u v (substAV τ A k) (substAV τ B (k + 1)) := rfl
@[simp] theorem substAV_lam (τ : Nat → AnnotTerm) (u : Nat) (A b : AnnotTerm) (k : Nat) :
    substAV τ (.lam u A b) k = .lam u (substAV τ A k) (substAV τ b (k + 1)) := rfl
@[simp] theorem substAV_eqE (τ : Nat → AnnotTerm) (a b : AnnotTerm) (k : Nat) :
    substAV τ (.eqE a b) k = .eqE (substAV τ a k) (substAV τ b k) := rfl
@[simp] theorem substAV_fst (τ : Nat → AnnotTerm) (e : AnnotTerm) (k : Nat) :
    substAV τ (.fst e) k = .fst (substAV τ e k) := rfl
@[simp] theorem substAV_snd (τ : Nat → AnnotTerm) (e : AnnotTerm) (k : Nat) :
    substAV τ (.snd e) k = .snd (substAV τ e k) := rfl
@[simp] theorem substAV_chain (τ : Nat → AnnotTerm) (g : Nat → AnnotTerm) (e : AnnotTerm) (k : Nat) :
    substAV τ (.chain g e) k = .chain (fun m => substAV τ (g m) k) (substAV τ e k) := rfl
@[simp] theorem substAV_bgraph (τ : Nat → AnnotTerm) (m : Nat) (f : AnnotTerm) (k : Nat) :
    substAV τ (.bgraph m f) k = .bgraph m (substAV τ f k) := rfl

theorem substAV_bvar_lt (τ : Nat → AnnotTerm) {i k : Nat} (h : i < k) :
    substAV τ (.bvar i) k = .bvar i := by
  simp [substAV, h]

theorem substAV_bvar_ge (τ : Nat → AnnotTerm) {i k : Nat} (h : k ≤ i) :
    substAV τ (.bvar i) k = (τ (i - k)).liftN k := by
  simp [substAV, show ¬ i < k by omega]

/-- **A term closed below the cut is fixed.** -/
theorem substAV_eq_self (τ : Nat → AnnotTerm) : ∀ (e : AnnotTerm) {k : Nat},
    Term.bvarsBelow k e.erase → substAV τ e k = e := by
  intro e
  induction e with
  | bvar i =>
    intro k h
    have h' : i < k := h
    simp [substAV, h']
  | sort _ | const _ _ | prf => intro _ _; rfl
  | app f a ihf iha => intro k h; rw [substAV_app, ihf h.1, iha h.2]
  | lam _ _ _ ihA ihb => intro k h; rw [substAV_lam, ihA h.1, ihb h.2]
  | pi _ _ _ _ ihA ihB => intro k h; rw [substAV_pi, ihA h.1, ihB h.2]
  | eqE _ _ iha ihb => intro k h; rw [substAV_eqE, iha h.1, ihb h.2]
  | fst _ ihe => intro k h; rw [substAV_fst, ihe h]
  | snd _ ihe => intro k h; rw [substAV_snd, ihe h]
  | chain _ _ ihg ihe =>
    intro k h
    rw [substAV_chain, ihe h.2]
    congr 1; funext m; exact ihg m (h.1 m)
  | bgraph _ _ ihf => intro k h; rw [substAV_bgraph, ihf h]

theorem substAV_mkAppN (τ : Nat → AnnotTerm) (k : Nat) :
    ∀ (as : List AnnotTerm) (f : AnnotTerm),
      substAV τ (mkAppN f as) k = mkAppN (substAV τ f k) (as.map (substAV τ · k))
  | [], _ => rfl
  | a :: as, f => by
    rw [mkAppN_cons, substAV_mkAppN τ k as, substAV_app]; rfl

theorem substAV_projAV (τ : Nat → AnnotTerm) (k : Nat) :
    ∀ (i : Nat) (e : AnnotTerm), substAV τ (projAV i e) k = projAV i (substAV τ e k)
  | 0, _ => rfl
  | i + 1, e => by
    show substAV τ (projAV i (.snd e)) k = projAV i (.snd (substAV τ e k))
    rw [substAV_projAV τ k i]; rfl

/-- Bound-variable bound through parallel substitution. -/
theorem bvarsBelow_substAV {τ : Nat → AnnotTerm} {m : Nat}
    (hτ : ∀ j, Term.bvarsBelow m (τ j).erase) :
    ∀ (e : AnnotTerm) (k : Nat), Term.bvarsBelow (k + m) (substAV τ e k).erase := by
  intro e
  induction e with
  | bvar i =>
    intro k
    by_cases h : i < k
    · rw [substAV_bvar_lt τ h]; show i < k + m; omega
    · rw [substAV_bvar_ge τ (by omega), erase_liftN]
      have h1 := VExprAux.bvarsBelow_liftN k (τ (i - k)).erase m 0 (hτ (i - k))
      rwa [Nat.add_comm] at h1
  | sort _ | const _ _ | prf => intro _; trivial
  | app f a ihf iha => intro k; exact ⟨ihf k, iha k⟩
  | lam _ _ _ ihA ihb =>
    intro k
    refine ⟨ihA k, ?_⟩
    have := ihb (k + 1)
    rwa [show k + 1 + m = k + m + 1 by omega] at this
  | pi _ _ _ _ ihA ihB =>
    intro k
    refine ⟨ihA k, ?_⟩
    have := ihB (k + 1)
    rwa [show k + 1 + m = k + m + 1 by omega] at this
  | eqE _ _ iha ihb => intro k; exact ⟨iha k, ihb k⟩
  | fst _ ihe => intro k; exact ihe k
  | snd _ ihe => intro k; exact ihe k
  | chain _ _ ihg ihe => intro k; exact ⟨fun j => ihg j k, ihe k⟩
  | bgraph _ _ ihf => intro k; exact ihf k

/-- A Π-tower's binder data, substituted at increasing cuts. -/
def substTele (τ : Nat → AnnotTerm) : Nat → List (Nat × Nat × AnnotTerm) → List (Nat × Nat × AnnotTerm)
  | _, [] => []
  | k, d :: ds => (d.1, d.2.1, substAV τ d.2.2 k) :: substTele τ (k + 1) ds

theorem substAV_mkPisAV (τ : Nat → AnnotTerm) (B : AnnotTerm) :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (k : Nat),
      substAV τ (mkPisAV ab B) k = mkPisAV (substTele τ k ab) (substAV τ B (k + ab.length))
  | [], _ => rfl
  | _ :: ab, k => by
    show AnnotTerm.pi _ _ _ (substAV τ (mkPisAV ab B) (k + 1)) = AnnotTerm.pi _ _ _ _
    rw [substAV_mkPisAV τ B ab (k + 1), List.length_cons,
      show k + 1 + ab.length = k + (ab.length + 1) by omega]

end AnnotTerm

variable (V : Type w) [SetTheory V]

/-- The valuation `substAV τ · k` reads its subject at: the `k` innermost
positions kept, position `k + j` holding `τ j`'s value (read below the `k` binders). -/
noncomputable def substE (τ : Nat → AnnotTerm) (k : Nat) (ρ : Nat → V) : Nat → V :=
  fun i => if i < k then ρ i else interp V (shiftE k 0 ρ) (τ (i - k))

theorem cons_substE (τ : Nat → AnnotTerm) (k : Nat) (x : V) (ρ : Nat → V) :
    cons x (substE V τ k ρ) = substE V τ (k + 1) (cons x ρ) := by
  funext i
  cases i with
  | zero => simp [substE]
  | succ j =>
    show substE V τ k ρ j = substE V τ (k + 1) (cons x ρ) (j + 1)
    simp only [substE]
    by_cases h : j < k
    · rw [if_pos h, if_pos (show j + 1 < k + 1 by omega)]; rfl
    · rw [if_neg h, if_neg (show ¬ (j + 1 < k + 1) by omega), shiftE_succ_cons,
        show j + 1 - (k + 1) = j - k by omega]

/-- **The substitution lemma** for parallel substitution. -/
theorem interp_substAV (τ : Nat → AnnotTerm) :
    ∀ (e : AnnotTerm) (k : Nat) (ρ : Nat → V),
      interp V ρ (AnnotTerm.substAV τ e k) = interp V (substE V τ k ρ) e := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ
    by_cases h : i < k
    · rw [AnnotTerm.substAV_bvar_lt τ h, interp_bvar, interp_bvar]
      simp [substE, h]
    · rw [AnnotTerm.substAV_bvar_ge τ (by omega), interp_liftN, interp_bvar]
      simp only [substE, if_neg h]
  | sort _ | const _ _ | prf => intro _ _; rfl
  | app _ _ ihf iha =>
    intro k ρ; rw [AnnotTerm.substAV_app, interp_app, interp_app, ihf, iha]
  | lam _ _ _ ihA ihb =>
    intro k ρ
    rw [AnnotTerm.substAV_lam, interp_lam, interp_lam, ihA]
    congr 1; funext x; rw [ihb, ← cons_substE]
  | pi _ _ _ _ ihA ihB =>
    intro k ρ
    rw [AnnotTerm.substAV_pi, interp_pi, interp_pi, ihA]
    congr 1; funext x; rw [ihB, ← cons_substE]
  | eqE _ _ iha ihb =>
    intro k ρ; rw [AnnotTerm.substAV_eqE, interp_eqE, interp_eqE, iha, ihb]
  | fst _ ihe => intro k ρ; rw [AnnotTerm.substAV_fst, interp_fst, interp_fst, ihe]
  | snd _ ihe => intro k ρ; rw [AnnotTerm.substAV_snd, interp_snd, interp_snd, ihe]
  | chain _ _ ihg ihe =>
    intro k ρ
    rw [AnnotTerm.substAV_chain, interp_chain, interp_chain, ihe]
    congr 1; funext m; exact ihg m k ρ
  | bgraph _ _ ihf =>
    intro k ρ
    rw [AnnotTerm.substAV_bgraph, interp_bgraph, interp_bgraph, ihf]

/-- **`WellDenoted` through parallel substitution.** -/
theorem WellDenoted_substAV {τ : Nat → AnnotTerm} :
    ∀ (e : AnnotTerm) (k : Nat) (ρ : Nat → V),
      (∀ j, WellDenoted V (shiftE k 0 ρ) (τ j)) →
      WellDenoted V (substE V τ k ρ) e →
      WellDenoted V ρ (AnnotTerm.substAV τ e k) := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ hτ _
    by_cases h : i < k
    · rw [AnnotTerm.substAV_bvar_lt τ h]; trivial
    · rw [AnnotTerm.substAV_bvar_ge τ (by omega), WellDenoted_liftN]
      exact hτ (i - k)
  | sort _ | const _ _ | prf => intro _ _ _ _; trivial
  | app f a ihf iha =>
    intro k ρ hτ h
    rw [WellDenoted_app] at h
    rw [AnnotTerm.substAV_app, WellDenoted_app]
    obtain ⟨hf, ha, v, A, B, hfm, ham, hcod⟩ := h
    exact ⟨ihf k ρ hτ hf, iha k ρ hτ ha, v, A, B,
      by rwa [interp_substAV], by rwa [interp_substAV], hcod⟩
  | lam u A b ihA ihb =>
    intro k ρ hτ h
    rw [WellDenoted_lam] at h
    rw [AnnotTerm.substAV_lam, WellDenoted_lam]
    obtain ⟨hA, hb, B, hBm, h0⟩ := h
    refine ⟨ihA k ρ hτ hA, fun x hx => ?_, B, fun x hx => ?_, fun hu x hx => ?_⟩
    · rw [interp_substAV] at hx
      refine ihb (k + 1) (cons x ρ) (fun j => by rw [shiftE_succ_cons]; exact hτ j) ?_
      rw [← cons_substE]; exact hb x hx
    · rw [interp_substAV] at hx ⊢
      rw [← cons_substE]; exact hBm x hx
    · rw [interp_substAV] at hx
      exact h0 hu x hx
  | pi u v A B ihA ihB =>
    intro k ρ hτ h
    rw [WellDenoted_pi] at h
    rw [AnnotTerm.substAV_pi, WellDenoted_pi]
    obtain ⟨hA, hB⟩ := h
    refine ⟨ihA k ρ hτ hA, fun x hx => ?_⟩
    rw [interp_substAV] at hx
    refine ihB (k + 1) (cons x ρ) (fun j => by rw [shiftE_succ_cons]; exact hτ j) ?_
    rw [← cons_substE]; exact hB x hx
  | eqE a b iha ihb =>
    intro k ρ hτ h
    rw [WellDenoted_eqE] at h
    rw [AnnotTerm.substAV_eqE, WellDenoted_eqE]
    exact ⟨iha k ρ hτ h.1, ihb k ρ hτ h.2⟩
  | fst e ihe =>
    intro k ρ hτ h
    rw [WellDenoted_fst] at h
    rw [AnnotTerm.substAV_fst, WellDenoted_fst]
    obtain ⟨he, u, v, A, B, hm, hA, hB⟩ := h
    exact ⟨ihe k ρ hτ he, u, v, A, B, by rwa [interp_substAV], hA, hB⟩
  | snd e ihe =>
    intro k ρ hτ h
    rw [WellDenoted_snd] at h
    rw [AnnotTerm.substAV_snd, WellDenoted_snd]
    obtain ⟨he, u, v, A, B, hm, hA, hB⟩ := h
    exact ⟨ihe k ρ hτ he, u, v, A, B, by rwa [interp_substAV], hA, hB⟩
  | chain g e ihg ihe =>
    intro k ρ hτ h
    rw [WellDenoted_chain] at h
    rw [AnnotTerm.substAV_chain, WellDenoted_chain]
    exact ⟨fun m => ihg m k ρ hτ (h.1 m), ihe k ρ hτ h.2⟩
  | bgraph m f ihf =>
    intro k ρ hτ h
    rw [WellDenoted_bgraph] at h
    rw [AnnotTerm.substAV_bgraph, WellDenoted_bgraph]
    exact ihf k ρ hτ h

/-- **`AnnotValid` through parallel substitution.** -/
theorem AnnotValid_substAV {τ : Nat → AnnotTerm} :
    ∀ (e : AnnotTerm) (k : Nat) (ρ : Nat → V),
      (∀ j, AnnotValid V (shiftE k 0 ρ) (τ j)) →
      AnnotValid V (substE V τ k ρ) e →
      AnnotValid V ρ (AnnotTerm.substAV τ e k) := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ hτ _
    by_cases h : i < k
    · rw [AnnotTerm.substAV_bvar_lt τ h]; trivial
    · rw [AnnotTerm.substAV_bvar_ge τ (by omega), AnnotValid_liftN]
      exact hτ (i - k)
  | sort _ | const _ _ | prf => intro _ _ _ _; trivial
  | app f a ihf iha =>
    intro k ρ hτ h
    rw [AnnotValid_app] at h
    rw [AnnotTerm.substAV_app, AnnotValid_app]
    exact ⟨ihf k ρ hτ h.1, iha k ρ hτ h.2⟩
  | lam u A b ihA ihb =>
    intro k ρ hτ h
    rw [AnnotValid_lam] at h
    rw [AnnotTerm.substAV_lam, AnnotValid_lam]
    refine ⟨ihA k ρ hτ h.1, fun x hx => ?_⟩
    rw [interp_substAV] at hx
    refine ihb (k + 1) (cons x ρ) (fun j => by rw [shiftE_succ_cons]; exact hτ j) ?_
    rw [← cons_substE]; exact h.2 x hx
  | pi u v A B ihA ihB =>
    intro k ρ hτ h
    rw [AnnotValid_pi] at h
    rw [AnnotTerm.substAV_pi, AnnotValid_pi]
    refine ⟨ihA k ρ hτ h.1, fun x hx => ?_, fun hv x hx => ?_⟩
    · rw [interp_substAV] at hx
      refine ihB (k + 1) (cons x ρ) (fun j => by rw [shiftE_succ_cons]; exact hτ j) ?_
      rw [← cons_substE]; exact h.2.1 x hx
    · rw [interp_substAV] at hx ⊢
      rw [← cons_substE]; exact h.2.2 hv x hx
  | eqE a b iha ihb =>
    intro k ρ hτ h
    rw [AnnotValid_eqE] at h
    rw [AnnotTerm.substAV_eqE, AnnotValid_eqE]
    exact ⟨iha k ρ hτ h.1, ihb k ρ hτ h.2⟩
  | fst e ihe =>
    intro k ρ hτ h
    rw [AnnotValid_fst] at h
    rw [AnnotTerm.substAV_fst, AnnotValid_fst]
    exact ihe k ρ hτ h
  | snd e ihe =>
    intro k ρ hτ h
    rw [AnnotValid_snd] at h
    rw [AnnotTerm.substAV_snd, AnnotValid_snd]
    exact ihe k ρ hτ h
  | chain g e ihg ihe =>
    intro k ρ hτ h
    rw [AnnotValid_chain] at h
    rw [AnnotTerm.substAV_chain, AnnotValid_chain]
    exact ⟨fun m => ihg m k ρ hτ (h.1 m), ihe k ρ hτ h.2⟩
  | bgraph m f ihf =>
    intro k ρ hτ h
    rw [AnnotValid_bgraph] at h
    rw [AnnotTerm.substAV_bgraph, AnnotValid_bgraph]
    exact ihf k ρ hτ h

/-- Below a spine of values, the cut moves up by the spine's length. -/
theorem substE_consList (τ : Nat → AnnotTerm) :
    ∀ (fs : List V) (k : Nat) (ρ : Nat → V),
      substE V τ (fs.length + k) (consList fs ρ) = consList fs (substE V τ k ρ)
  | [], _, _ => by simp [consList]
  | f :: fs, k, ρ => by
    rw [List.length_cons, show fs.length + 1 + k = fs.length + (k + 1) by omega, consList_cons,
      substE_consList τ fs (k + 1) (cons f ρ), ← cons_substE, consList_cons]

/-- **A spine fits a substituted telescope exactly when it fits the
telescope at the substituted valuation.** -/
theorem spineFit_substTele (τ : Nat → AnnotTerm) :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (k : Nat) (ρ : Nat → V) (fs : List V),
      SpineFit ρ ((AnnotTerm.substTele τ k ab).map (·.2.2)) fs ↔
        SpineFit (substE V τ k ρ) (ab.map (·.2.2)) fs
  | [], _, _, [] => Iff.rfl
  | [], _, _, _ :: _ => Iff.rfl
  | _ :: _, _, _, [] => Iff.rfl
  | d :: ab, k, ρ, f :: fs => by
    show (f ∈ˢ interp V ρ (AnnotTerm.substAV τ d.2.2 k) ∧ _) ↔ (f ∈ˢ interp V _ d.2.2 ∧ _)
    rw [interp_substAV, spineFit_substTele τ ab (k + 1) (cons f ρ) fs, ← cons_substE]

end Ix.Kernel.Semantics
