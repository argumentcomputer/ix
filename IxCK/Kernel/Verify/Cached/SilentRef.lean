module

public import IxCK.Kernel.Verify.Silent
public import IxCK.Kernel.Verify.Cached.Reference
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.Fold
public import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Model.DeclInd
import IxCK.Kernel.Model.Inductives.DeclNative
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota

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

/-- Compositional `EnvModelOk` preservation for `checkDeclsSilentFrom`. -/
theorem checkDeclsSilentFrom_envModelOk {V : Type w} [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env₀ env' : Env md}
    (h0 : EnvModelOk V μ env₀)
    (h : checkDeclsSilentFrom μ F ev env₀ ds = .ok env') :
    EnvModelOk V μ env' :=
  foldPM hμ ds env₀ h0 (checkDeclsSilentFrom_sound_pure h)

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

/-! ## `checkDeclsSilentPre` → `EnvModelT` (with `preAnnotated = true` binder skip) -/

/-- `Model.rulesJ` satisfies `RulesPack`. -/
theorem rulesPack_rulesJ : RulesPack (Model.rulesJ (md := md)) where
  annot := fun _ _ _ _ h => h
  infer := fun _ _ _ _ h => h
  defeq := fun _ _ _ _ h => h
  sort := fun _ _ _ _ h => h
  isZero := fun _ h => h
  thmValue := fun _ _ => rfl
  whnf := fun _ _ _ _ h => h

/-- Helper: an accepting pure `.indDecl` step preserves `EtaFamiliesClosed` and
produces a `ModelExt` (covering pinned basis, native, and modeled inductives). -/
private theorem pureInd_modelExt {V : Type w} [SetTheory V]
    {F : Nat} {ev : Evidences md} {env envI : Env md}
    (mp : EnvModelM V .verified env) (hT : ThmValOk mp) (hE : EtaFamiliesClosed env)
    {block : List (ConstantInfo md)} {nP : Nat}
    (hI : checkDecl .verified (fueledOps .verified F) ev env (.indDecl block nP) = .ok envI) :
    EtaFamiliesClosed envI ∧ ∃ mp₂ : EnvModelM V .verified envI, ModelExt mp mp₂ := by
  have hrun := checkDeclRun_ofEnvFactsE hI
  have hE' : EtaFamiliesClosed envI :=
    declEtaStepRun (fun h' => declIndRunDispatchEtaClosed hE h') hE hrun
  refine ⟨hE', ?_⟩
  simp only [DeclRun] at hrun
  split at hrun
  · exact basisStepExt mp hrun
  · have hdisp : DeclIndRunDispatch .verified F env block nP envI := hrun
    unfold DeclIndRunDispatch at hdisp
    cases hdf : nativeParts? nP block with
    | some p =>
      rw [hdf] at hdisp
      obtain ⟨mp₂, hext⟩ :=
        declNativeJ (fun _ => judgeFrames_runJ F) (fun m => judgeSound_runJ rfl m F)
          (judgeInv_runJ rfl F) (fun m => sortClaim_runJ rfl m F) mp hE hdf
          (declNativeRun_runJ hdisp)
      exact ⟨mp₂, hext hT⟩
    | none =>
      rw [hdf] at hdisp
      exact declIndExt rfl mp hE hdisp

/-- Single-declaration preservation of `EnvModelT` for `checkDeclSilentPre`
(at any `preAnnotated : Bool`). -/
theorem checkDeclSilentPre_envModelT {V : Type w} [SetTheory V]
    {F : Nat} {ev : Evidences md} {env env' : Env md} {dp : Declaration md × Bool}
    (h0 : EnvModelT V .verified env)
    (h : checkDeclSilentPre .verified F ev env dp = .ok env') :
    EnvModelT V .verified env' := by
  rcases checkDeclSilentPre_step rulesPack_rulesJ h with rfl | hrun
  · exact h0
  · obtain ⟨⟨mp, hT⟩, hE⟩ := h0
    exact declStep_preservesT rulesJ_thmValue mp hT (judgeSound_rulesJ_of mp)
      (axiomBits_rulesJ env) hE (fun hI => pureInd_modelExt mp hT hE hI) hrun

/-- Compositional `EnvModelT` preservation for `checkDeclsSilentPreFrom`. -/
theorem checkDeclsSilentPreFrom_envModelT {V : Type w} [SetTheory V]
    {F : Nat} {ev : Evidences md} :
    ∀ {ds : List (Declaration md × Bool)} {env₀ env' : Env md},
      EnvModelT V .verified env₀ →
      checkDeclsSilentPreFrom .verified F ev env₀ ds = .ok env' →
      EnvModelT V .verified env'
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
      exact checkDeclsSilentPreFrom_envModelT (checkDeclSilentPre_envModelT h0 hd) h

/-- Model existence (`EnvModelM`) for `checkDeclsSilentPre` (with arbitrary
per-declaration `preAnnotated` flags). -/
theorem checkDeclsSilentPre_sound (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  obtain ⟨⟨mp, _⟩, _⟩ := checkDeclsSilentPreFrom_envModelT (V := V) EnvModelT.empty h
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

/-- Model existence for `checkDeclsSilentAllPre` (uniform `preAnnotated` flag). -/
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
