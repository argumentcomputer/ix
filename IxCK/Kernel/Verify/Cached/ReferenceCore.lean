module

public import IxCK.Kernel.Verify.BridgeDecl

@[expose] public section

/-!
# Reference-level acceptance and fuel monotonicity (`ReferenceCore`)

Pure fuel-monotonicity and determinism lemmas for `checkDecl` / `checkDeclsPure`
together with `AcceptsRef`, split out of `Verify/Cached/Reference.lean` so
model-free callers (`Verify.Rename.Fold`, `Verify.Cached.ReferenceUnder`,
`Verify.Cached.SilentRef`) need not wait for `Verify.Cached.InstalledC` or the
model stack.
-/

namespace Ix.Kernel

variable {mode : CheckMode} {ev : Evidences md}

/-! ## Fuel -/

/-- **The pure declaration checker is monotone in its fuel.** -/
theorem checkDecl_mono {F F' : Nat} (hle : F ≤ F') {env env' : Env md} {d : Declaration md}
    (h : checkDecl mode (fueledOps mode F) ev env d = .ok env') :
    checkDecl mode (fueledOps mode F') ev env d = .ok env' := by
  rw [← checkDecl_datF] at h ⊢
  exact (checkDecl mode (fueledOpsM mode) ev env d).property hle h

/-- The pure fold from any environment is monotone in its fuel. -/
theorem checkDeclsFrom_mono {F F' : Nat} (hle : F ≤ F') {ds : List (Declaration md)}
    {env env' : Env md} (h : ds.foldlM (checkDecl mode (fueledOps mode F) ev) env = .ok env') :
    ds.foldlM (checkDecl mode (fueledOps mode F') ev) env = .ok env' := by
  have hF : ∀ G, (ds.foldlM (checkDecl mode (fueledOpsM mode) ev) env).val G =
      ds.foldlM (checkDecl mode (fueledOps mode G) ev) env := by
    intro G
    rw [foldlM_atF]
    simp only [checkDecl_datF]
  rw [← hF] at h ⊢
  exact (ds.foldlM (checkDecl mode (fueledOpsM mode) ev) env).property hle h

/-- **Two accepting runs of the pure checker, at any two fuels, install the
same environment.** -/
theorem checkDecl_deterministic {F₁ F₂ : Nat} {env e₁ e₂ : Env md} {d : Declaration md}
    (h₁ : checkDecl mode (fueledOps mode F₁) ev env d = .ok e₁)
    (h₂ : checkDecl mode (fueledOps mode F₂) ev env d = .ok e₂) : e₁ = e₂ := by
  have h := checkDecl_mono (Nat.le_max_left F₁ F₂) h₁
  rw [checkDecl_mono (Nat.le_max_right F₁ F₂) h₂] at h
  exact (Except.ok.inj h).symm

/-- Two accepting runs of the pure fold from one environment, at any two
fuels, install the same environment. -/
theorem checkDeclsFrom_deterministic {F₁ F₂ : Nat} {ds : List (Declaration md)}
    {env e₁ e₂ : Env md}
    (h₁ : ds.foldlM (checkDecl mode (fueledOps mode F₁) ev) env = .ok e₁)
    (h₂ : ds.foldlM (checkDecl mode (fueledOps mode F₂) ev) env = .ok e₂) : e₁ = e₂ := by
  have h := checkDeclsFrom_mono (Nat.le_max_left F₁ F₂) h₁
  rw [checkDeclsFrom_mono (Nat.le_max_right F₁ F₂) h₂] at h
  exact (Except.ok.inj h).symm

end Ix.Kernel

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {μ : CheckMode} {ev : Evidences md}

/-! ## Reference acceptance -/

/-- **Reference acceptance**: the pure fold, at some fuel, accepts `ds` and
installs `env`. -/
def AcceptsRef (μ : CheckMode) (ev : Evidences md) (ds : List (Declaration md)) (env : Env md) :
    Prop :=
  ∃ F, checkDeclsPure μ (fueledOps μ F) ev ds = .ok env

/-- Reference acceptance, unfolded (for modules that cannot see its body). -/
theorem AcceptsRef.iff {ds : List (Declaration md)} {env : Env md} :
    AcceptsRef μ ev ds env ↔ ∃ F, checkDeclsPure μ (fueledOps μ F) ev ds = .ok env :=
  Iff.rfl

/-- **A reference accept determines its environment.** -/
theorem AcceptsRef.unique {ds : List (Declaration md)} {env₁ env₂ : Env md}
    (h₁ : AcceptsRef μ ev ds env₁) (h₂ : AcceptsRef μ ev ds env₂) : env₁ = env₂ := by
  obtain ⟨F₁, h₁⟩ := h₁
  obtain ⟨F₂, h₂⟩ := h₂
  unfold checkDeclsPure at h₁ h₂
  exact checkDeclsFrom_deterministic h₁ h₂

end Ix.Kernel.Cached
