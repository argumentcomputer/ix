module

public import IxCK.Kernel.Verify.Silent
public import IxCK.Kernel.Verify.Cached.ReferenceCore
public import IxCK.Kernel.Model.JudgeRulesCore
public import IxCK.Kernel.Model.Fold
public import IxCK.Kernel.Denotes
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota
import IxCK.Kernel.Model.Inductives.Uniform.BlockSound

public section

/-!
# Model and consistency capstones for the `SilentM` (`Except Unit`) pure kernel

Connects the pure `Msg`-erased, `HashSet`-free, `preAnnotated`-capable checker
(`IxCK/Kernel/Checker/Silent.lean`) directly to:
* `Cached.AcceptsRef` (for `checkDeclsSilent`, via `checkDeclsSilent_sound_pure`);
* `Model.EnvModelOk` and `Model.EnvModelT` (via `foldPM` and `declStep_preservesT`
  at `Model.rulesJ`, covering arbitrary `preAnnotated : Bool` flags);
* public `Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-! ## `checkDeclsSilent` → `AcceptsRef` and `EnvModelOk` -/

/-- Every accepting run of `checkDeclsSilent` is a reference accept (`AcceptsRef`). -/
theorem checkDeclsSilent_acceptsRef {mode : CheckMode} {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent mode F ev ds = .ok env) :
    Cached.AcceptsRef mode ev ds env :=
  Cached.AcceptsRef.iff.mpr ⟨F, checkDeclsSilent_sound_pure h⟩

/-- Compositional `EnvModelOkU` preservation for `checkDeclsSilentFrom`. -/
theorem checkDeclsSilentFrom_envModelOkU {V : Type w} [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env₀ env' : Env md}
    (h0 : EnvModelOkU V μ env₀)
    (h : checkDeclsSilentFrom μ F ev env₀ ds = .ok env') :
    EnvModelOkU V μ env' :=
  foldPMU hμ ds env₀ h0 (checkDeclsSilentFrom_sound_pure h)

/-- Model existence for `checkDeclsSilent`. -/
theorem checkDeclsSilent_sound (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent μ F ev ds = .ok env) :
    Nonempty (EnvModelM V μ env) :=
  checkDeclsPure_sound_of (V := V) hμ (checkDeclsSilent_sound_pure h)

/-- Public `Ix.Kernel.Model` existence for `checkDeclsSilent`. -/
theorem checkDeclsSilent_model (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent .verified F ev ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsSilent_sound V rfl h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for `checkDeclsSilent`. -/
theorem checkDeclsSilent_no_proof_of_False (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent μ F ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  no_proof_of_False_pure V hμ (checkDeclsSilent_sound_pure h)

/-- Consistency (`Empty`) for `checkDeclsSilent`. -/
theorem checkDeclsSilent_no_proof_of_Empty (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent μ F ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  no_proof_of_Empty_pure V hμ (checkDeclsSilent_sound_pure h)

/-! ## `checkDeclsSilentPre` → `EnvModelTU` (with `preAnnotated = true` binder skip) -/

/-- `Model.rulesJ` satisfies `RulesPack`. -/
theorem rulesPack_rulesJ : RulesPack (Model.rulesJ (md := md)) where
  annot := fun _ _ _ _ h => h
  infer := fun _ _ _ _ h => h
  defeq := fun _ _ _ _ h => h
  sort := fun _ _ _ _ h => h
  isZero := fun _ h => h
  thmValue := fun _ _ => rfl

/-- Helper: an accepting pure `.indDecl` step preserves `EtaFamiliesClosed` and
produces a `ModelExt` on `EnvModelU` (covering pinned basis and uniform inductives). -/
private theorem pureInd_modelExtU {V : Type w} [SetTheory V]
    {F : Nat} {ev : Evidences md} {env envI : Env md}
    (u : Uniform.EnvModelU V .verified env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    {block : List (ConstantInfo md)} {nP : Nat}
    (hI : checkDecl .verified (fueledOps .verified F) ev env (.indDecl block nP) = .ok envI) :
    EtaFamiliesClosed envI ∧ ∃ u₂ : Uniform.EnvModelU V .verified envI, ModelExt u.mp u₂.mp := by
  have hrun := checkDeclRun_ofEnvFactsE hI
  have hstep : ∀ {block' : List (ConstantInfo md)} {nP' : Nat} {envI' : Env md},
      DeclUniformRunJ (runJ .verified F) (whnfRun .verified F) env block' nP' envI' →
      EtaFamiliesClosed envI' ∧ ∃ u₂ : Uniform.EnvModelU V .verified envI', ModelExt u.mp u₂.mp :=
    fun h' => Uniform.declUniformRunJ_rulesJ u hT hE
      (h'.mapJW (judgeWHom_runJ_rulesPack rulesPack_rulesJ F))
  refine ⟨declEtaStepRun (fun h' => (hstep h').1) hE hrun, ?_⟩
  simp only [DeclRun] at hrun
  split at hrun
  · exact Uniform.basisStepExtU u hrun
  · exact (hstep hrun).2

/-- Single-declaration preservation of `EnvModelTU` for `checkDeclSilentPre`
(at any `preAnnotated : Bool`). -/
theorem checkDeclSilentPre_envModelTU {V : Type w} [SetTheory V]
    {F : Nat} {ev : Evidences md} {env env' : Env md} {dp : Declaration md × Bool}
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclSilentPre .verified F ev env dp = .ok env') :
    EnvModelTU V .verified env' := by
  rcases checkDeclSilentPre_step rulesPack_rulesJ h with rfl | hrun
  · exact h0
  · obtain ⟨⟨u, hT⟩, hE⟩ := h0
    exact declStep_preservesTU rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ env) hE (fun hI => pureInd_modelExtU u hT hE hI) hrun

/-- Compositional `EnvModelTU` preservation for `checkDeclsSilentPreFrom`. -/
theorem checkDeclsSilentPreFrom_envModelTU {V : Type w} [SetTheory V]
    {F : Nat} {ev : Evidences md} :
    ∀ {ds : List (Declaration md × Bool)} {env₀ env' : Env md},
      EnvModelTU V .verified env₀ →
      checkDeclsSilentPreFrom .verified F ev env₀ ds = .ok env' →
      EnvModelTU V .verified env'
  | [], _, _, h0, h => by
    simp only [checkDeclsSilentPreFrom, List.foldlM, SilentM.pure_eq,
      SilentM.ok.injEq] at h
    exact h ▸ h0
  | dp :: ds, env₀, env', h0, h => by
    simp only [checkDeclsSilentPreFrom, List.foldlM, SilentM.bind_eq, SilentM.bind] at h
    cases hd : checkDeclSilentPre .verified F ev env₀ dp with
    | error _ => rw [hd] at h; exact nomatch h
    | ok env₁ =>
      rw [hd] at h
      exact checkDeclsSilentPreFrom_envModelTU (checkDeclSilentPre_envModelTU h0 hd) h

/-- Model existence (`EnvModelM`) for `checkDeclsSilentPre`. -/
theorem checkDeclsSilentPre_sound (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  obtain ⟨⟨mp, _⟩, _⟩ := (checkDeclsSilentPreFrom_envModelTU (V := V) EnvModelTU.empty h).toT
  exact ⟨mp⟩

/-- Public `Ix.Kernel.Model` existence for `checkDeclsSilentPre`. -/
theorem checkDeclsSilentPre_model (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsSilentPre_sound V h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for `checkDeclsSilentPre`. -/
theorem checkDeclsSilentPre_no_proof_of_False (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsSilentPre_sound V h
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- Consistency (`Empty`) for `checkDeclsSilentPre`. -/
theorem checkDeclsSilentPre_no_proof_of_Empty (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨mp⟩ := checkDeclsSilentPre_sound V h
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- Model existence for `checkDeclsSilentAllPre`. -/
theorem checkDeclsSilentAllPre_sound (V : Type w) [SetTheory V]
    {F : Nat} {preAnnotated : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilentAllPre .verified F preAnnotated ev ds = .ok env) :
    Nonempty (EnvModelM V .verified env) :=
  checkDeclsSilentPre_sound V h

/-- Consistency (`False`) for `checkDeclsSilentAllPre`. -/
theorem checkDeclsSilentAllPre_no_proof_of_False (V : Type w) [SetTheory V]
    {F : Nat} {preAnnotated : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilentAllPre .verified F preAnnotated ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  checkDeclsSilentPre_no_proof_of_False V h

/-- Consistency (`Empty`) for `checkDeclsSilentAllPre`. -/
theorem checkDeclsSilentAllPre_no_proof_of_Empty (V : Type w) [SetTheory V]
    {F : Nat} {preAnnotated : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilentAllPre .verified F preAnnotated ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  checkDeclsSilentPre_no_proof_of_Empty V h

end Ix.Kernel
