module

public import IxCK.Kernel.Verify.Cached.ReferenceCore
public import IxCK.Kernel.Verify.Cached.InstalledC

public section

/-!
# The reference level: the executed fold refines the pure fold

The executed fold `Cached.checkDecls` is
proved sound by walking its install run with the model beside it, and every
step of that walk is a run of the pure declaration checker at some fuel
(`annotStepC_model`). Pure fuel monotonicity, determinism, and `AcceptsRef`
live in `Verify/Cached/ReferenceCore.lean` (re-exported here); this module
adds the model-assisted refinement:

* `installRun_ref`, `checkDecls_refines_ref`: **an accept of the executed
  fold is a reference accept of the same environment**.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

universe w
variable {μ : CheckMode} {ev : Evidences md}

/-- **The install run is a run of the pure fold**: along an accepting run
of phase A whose records all check at the final index, the pure fold at
some fuel installs the run's final environment from its first. The model
travels beside the walk, as in `installRun_model`. -/
theorem installRun_ref {V : Type w} [SetTheory V] (hμ : μ.verifiedChecks = true)
    {ds : List (Declaration md)}
    {p : Nat × FEnv md × Array (PendingCheck md)} {s : CState md}
    {q : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md} {core : CoreConfig}
    (hrun : InstallRun μ ev ds p s q s') :
    p.2.1 = mkFEnv p.2.1.env → EnvModelOkU V μ p.2.1.env →
    NodupNames q.2.1.env →
    (∀ pc ∈ q.2.2.toList, ∃ s'', checkPending μ q.2.1 pc { core } = .ok ((), s'')) →
    ∃ F, ds.foldlM (checkDecl μ (fueledOps μ F) ev) p.2.1.env = .ok q.2.1.env := by
  induction hrun with
  | nil p s => exact fun _ _ _ _ => ⟨0, rfl⟩
  | @cons pd ds p p₁ q s s₁ s' hstep rest ih =>
    intro hfe hm hnd hB
    obtain ⟨i, fe, pend⟩ := p
    have hanc := annotDeclStep_anchor_none hstep
    obtain ⟨fe₁, pend₁, rfl, hstepC⟩ := annotDeclStep_ok hstep
    simp only at hfe hstepC
    obtain ⟨hpush₁, -⟩ :=
      annotStepC_push μ i (PushChain.self hfe) pend pd s (fe₁, pend₁) s₁ hstepC
    have hfe₁ : fe₁ = mkFEnv fe₁.env := hpush₁.canon
    obtain ⟨hchainF, new₁, hpend₁⟩ := installRun_trace μ rest (PushChain.self hfe₁)
    obtain ⟨hm₁, -, F₁, hF₁⟩ :=
      annotStepC_model hμ hfe hfe₁ hm hanc hstepC hchainF hpend₁ hnd hB
    obtain ⟨F₂, hF₂⟩ := ih hfe₁ hm₁ hnd hB
    refine ⟨max F₁ F₂, ?_⟩
    rw [List.foldlM_cons, checkDecl_mono (Nat.le_max_left F₁ F₂) hF₁]
    exact checkDeclsFrom_mono (Nat.le_max_right F₁ F₂) hF₂

/-- **The executed fold refines the reference fold**: an accept of
`checkDecls` at any `FoldConfig` is a reference accept (`AcceptsRef`) of
the same environment. -/
theorem checkDecls_refines_ref (V : Type w) [SetTheory V] (hμ : μ.verifiedChecks = true)
    {ds : Array (Declaration md)} {cfg : FoldConfig} {env : Env md}
    (h : checkDecls μ ev ds cfg = .ok env) :
    AcceptsRef μ ev ds.toList env := by
  obtain ⟨fc, rfl⟩ := checkDecls_fullyChecked μ h
  obtain ⟨n, s, r⟩ := fc.1.run
  have hchain := installRun_trace μ r (PushChain.refl Env.empty)
  exact installRun_ref (V := V) hμ r rfl EnvModelOkU.empty
    (hchain.1.2.2 List.nodup_nil) fc.records

end Ix.Kernel.Cached
