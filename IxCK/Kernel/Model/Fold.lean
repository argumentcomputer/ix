module

public import IxCK.Kernel.Model.FoldBase
public import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.Semantics.Bridge.Sound
import IxCK.Kernel.Model.JudgeSound
import IxCK.Kernel.Model.AxiomBits
import IxCK.Kernel.Model.Inductives.Uniform.BlockSound

public section

/-!
# The host declaration fold on `EnvModelU`

Re-exports `Model/FoldBase.lean` (`EnvModelOk`, `declStep_preserves`,
`AxiomStepPB`, `BasisStepPB`, `IndStepPB`) and carries the pure checker's
declaration fold on the uniform inductive route (`checkBlock`,
`DeclUniformRunJ`) over `EnvModelU` (`Model/Inductives/Uniform/LfpClause.lean`).

Because the host checker stores theorems by their raw declared value (opaque to
reduction, `runJ`'s `thmValue`), the host fold carries `EnvModelOkU` —
`Nonempty (EnvModelU V μ env) ∧ EtaFamiliesClosed env`, without `ThmValOk` —
and transports `EnvModelU` across a raw theorem cons directly via
`EnvModelU.ofConsAcval`.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Model.Uniform

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal
  Declaration checkDecl checkDeclsPure fueledOps RulesPack whnfRun)

universe w

variable {V : Type w} [SetTheory V]
variable {μ : CheckMode}
variable {ev : Ix.Kernel.Evidences md}

/-- The derivation package `Model.rulesJ` satisfies `RulesPack`. -/
theorem rulesPack_rulesJ_model : RulesPack (rulesJ (md := md)) where
  annot := fun _ _ _ _ h => h
  infer := fun _ _ _ _ h => h
  defeq := fun _ _ _ _ h => h
  sort := fun _ _ _ _ h => h
  isZero := fun _ h => h
  thmValue := fun _ _ => rfl

/-- **Transport of `EnvModelU` along an extension keeping every existing leaf**
(`EnvModelU.ofExt` with the acval-preservation fact passed directly instead of
through `ModelExt`, so a raw-value theorem cons needs no `ThmValOk`). -/
def Uniform.EnvModelU.ofExtAcval {env env₂ : Env md} (u : EnvModelU V μ env)
    (mp₂ : EnvModelM V μ env₂)
    (hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k)
    (hF : FindPreserved env env₂) (hG : LitGuardsMono env env₂)
    (hP : ∀ (sn : Key md) (i : Nat), env.findProj? sn i = none → env₂.findProj? sn i = none)
    (hind : ∀ n cv caps, env₂.find? n = some (.indInfo cv caps) →
      env.find? n = some (.indInfo cv caps))
    (hnc : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k →
      uNestContainer env₂ (D.member c) = uNestContainer env (D.member c)) :
    EnvModelU V μ env₂ :=
  u.transport mp₂
    (fun _ _ hf _ => hF hf)
    (fun n _ hf _ => hag n (by rw [hf]; rfl))
    (fun n cv caps hf ψ ta hta => by
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun n cv nP nF hf ψ ta hta => by
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun n cv nP nF hf names B hB ψ d ta hta => by
      have hcb := uNestCanonCrest_constsBound
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hB
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d B hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d B hcb hta)
    (fun n cv caps hf nP ty hty ψ d ta hta => by
      have hcb := uInstPisWith_constsBound (uNestPhs_constsBound nP)
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hty
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d ty hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d ty hcb hta)
    (fun n cv caps hf _ _ => ⟨hind n cv caps hf, List.not_mem_nil⟩)
    (fun _ hn => nomatch hn)
    hnc

/-- **A fresh non-inductive cons keeping existing leaves preserves `EnvModelU`**,
without requiring `ModelExt`. -/
def Uniform.EnvModelU.ofConsAcval {env : Env md} (u : EnvModelU V μ env) {c₀ : ConstantInfo md}
    (mp₂ : EnvModelM V μ ⟨c₀ :: env.consts⟩)
    (hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k)
    (hfresh : (env.find? c₀.name).isNone = true)
    (hntc : ∀ tbl, c₀ ≠ .projInfo tbl := by intro _ h; exact nomatch h)
    (hnind : ∀ cv caps, c₀ ≠ .indInfo cv caps := by intro _ _ h; exact nomatch h)
    (hnctor : ∀ cv nP nF, c₀ ≠ .ctorInfo cv nP nF := by intro _ _ _ h; exact nomatch h) :
    EnvModelU V μ ⟨c₀ :: env.consts⟩ :=
  have hf0 : env.find? c₀.name = none := Option.isNone_iff_eq_none.mp hfresh
  have hext3 := basisInstallRun_ext (bs := [c₀]) ⟨hfresh, rfl⟩
    (fun c hc tbl => by
      rcases List.mem_singleton.mp hc with rfl
      exact hntc tbl)
  have hent : ∀ C : Key md, uCtorEntry C c₀ = none := by
    intro C
    cases c₀ with
    | ctorInfo cv nP nF => exact absurd rfl (hnctor cv nP nF)
    | _ => rfl
  u.ofExtAcval mp₂ hag hext3.1 hext3.2.1 hext3.2.2
    (fun n cv caps hf => by
      rw [Ix.Kernel.Env.find?_cons] at hf
      split at hf
      · exact absurd (Option.some.inj hf) (hnind cv caps)
      · exact hf)
    (fun D hD c hc => by
      obtain ⟨cv, caps, hf⟩ := (u.lfp_ok D hD).2.1.2.1 c hc
      exact uNestContainer_cons hf0 (by rw [hf]; rfl) (hent _))

/-- **The host uniform fold invariant**: an `EnvModelU` plus the η-family closure
(no `ThmValOk`, since host theorems store raw values). -/
@[expose] def EnvModelOkU (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md) : Prop :=
  Nonempty (EnvModelU V μ env) ∧ EtaFamiliesClosed env

theorem EnvModelOkU.empty : EnvModelOkU V μ (Env.empty : Env md) :=
  ⟨⟨EnvModelU.empty V μ⟩, EtaFamiliesClosed.empty⟩

theorem EnvModelOkU.toOk {env : Env md} (h : EnvModelOkU V μ env) : EnvModelOk V μ env :=
  let ⟨⟨u⟩, hE⟩ := h
  ⟨⟨u.mp⟩, hE⟩

/-- **The per-declaration host step on `EnvModelOkU`** over an arbitrary unpinned
inductive predicate `Ind` (generalizing `declStep_preservesU`). -/
theorem declStep_preservesU_at (hμ : μ.verifiedChecks = true)
    {Ind : List (ConstantInfo md) → Nat → Env md → Prop}
    {F : Nat} {env env₂ : Env md} {d : Declaration md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (hind : ∀ {block : List (ConstantInfo md)} {nP : Nat} {envI : Env md},
      Ind block nP envI →
        EtaFamiliesClosed envI ∧ Nonempty (EnvModelU V μ envI))
    (hrun : DeclRun μ F Ind env d env₂) :
    EnvModelOkU V μ env₂ := by
  refine ⟨?_, declEtaStepRun (fun h' => (hind h').1) hE hrun⟩
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨mp₂, hext⟩ := harvestDefnJ u.mp (judgeSound_runJ hμ u.mp F) (declDefnRun_runJ hrun)
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact ⟨u.ofCons mp₂ hext hcv.1⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hrun
    obtain ⟨A, mp₂, hac, -⟩ := harvestThmJ u.mp (judgeSound_runJ hμ u.mp F) hcv hvfr
    have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k := by
      intro k hk
      rw [hac]
      refine acvalWith_ne (fun heq => ?_)
      subst heq
      rw [Option.isNone_iff_eq_none.mp hcv.1] at hk
      exact nomatch hk
    exact ⟨u.ofConsAcval mp₂ hag hcv.1⟩
  | opaqueDecl cv value =>
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨u⟩
    · obtain ⟨mp₂, hext⟩ := harvestOpaqueJ u.mp (judgeSound_runJ hμ u.mp F) hR
      obtain ⟨type', value', hcv, -, rfl⟩ := hR
      exact ⟨u.ofCons mp₂ hext hcv.1⟩
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨u⟩
    obtain ⟨type', hcv, hbranch⟩ := hR
    rcases hbranch with ⟨hok, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · obtain ⟨mp₂, hext⟩ :=
        axiomStdJ u.mp (judgeSound_runJ hμ u.mp F) (axiomBits_runJ hμ F) hcv hok
      exact ⟨u.ofCons mp₂ hext hcv.1⟩
    · exact ⟨u⟩
  | basisDecl kind =>
    obtain ⟨u₂, -⟩ := basisStepExtU u hrun
    exact ⟨u₂⟩
  | quotDecl k cv =>
    cases k with
    | type =>
      obtain ⟨u₂, -⟩ := basisStepExtU u hrun
      exact ⟨u₂⟩
    | _ => exact (show env₂ = env from hrun) ▸ ⟨u⟩
  | indDecl block nP =>
    simp only [DeclRun] at hrun
    split at hrun
    · obtain ⟨u₂, -⟩ := basisStepExtU u hrun
      exact ⟨u₂⟩
    · obtain ⟨-, hu₂⟩ := hind hrun
      exact hu₂

/-- **The per-declaration host step on `EnvModelOkU`** (uniform inductive route). -/
theorem declStep_preservesU (hμ : μ.verifiedChecks = true)
    {F : Nat} {env env₂ : Env md} {d : Declaration md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (hrun : DeclRun μ F (DeclUniformRunJ (runJ μ F) (whnfRun μ F) env) env d env₂) :
    EnvModelOkU V μ env₂ :=
  declStep_preservesU_at hμ u hE (fun h => by
    cases μ with
    | trusted => exact nomatch hμ
    | verified =>
      exact declUniformRunJ_rulesJ_noThm u hE
        (h.mapJW (judgeWHom_runJ_rulesPack rulesPack_rulesJ_model F))) hrun

/-- **The host uniform fold**: threads `EnvModelOkU` across `checkDecl` runs. -/
theorem foldPMU (hμ : μ.verifiedChecks = true) {F : Nat} :
    ∀ (ds : List (Declaration md)) (env : Env md) {env' : Env md},
      EnvModelOkU V μ env →
      ds.foldlM (checkDecl μ (fueledOps μ F) ev) env = .ok env' →
      EnvModelOkU V μ env'
  | [], _, _, hm, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hm
  | d :: ds, env, _, hm, h => by
    simp only [List.foldlM, Bind.bind, Except.bind] at h
    cases hd : checkDecl μ (fueledOps μ F) ev env d with
    | error e => rw [hd] at h; exact nomatch h
    | ok env1 =>
      rw [hd] at h
      obtain ⟨⟨u⟩, hE⟩ := hm
      exact foldPMU hμ ds env1
        (declStep_preservesU hμ u hE (checkDeclRun_ofEnvFactsE hd)) h

/-- **The host uniform fold on a stream with no `.indDecl`s**: needs no
inductive-step hypothesis. -/
theorem foldPMU_noInd (hμ : μ.verifiedChecks = true) {F : Nat} :
    ∀ (ds : List (Declaration md)) (env : Env md) {env' : Env md},
      (∀ d ∈ ds, match d with | .indDecl _ _ => False | _ => True) →
      EnvModelOkU V μ env →
      ds.foldlM (checkDecl μ (fueledOps μ F) ev) env = .ok env' →
      EnvModelOkU V μ env'
  | [], _, _, _, hm, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hm
  | d :: ds, env, _, hni, hm, h => by
    simp only [List.foldlM, Bind.bind, Except.bind] at h
    cases hd : checkDecl μ (fueledOps μ F) ev env d with
    | error e => rw [hd] at h; exact nomatch h
    | ok env1 =>
      rw [hd] at h
      obtain ⟨⟨u⟩, hE⟩ := hm
      have hd_ni := hni d (List.mem_cons_self)
      have hrun : DeclRun μ F (fun _ _ _ => False) env d env1 := by
        have hr := checkDeclRun_ofEnvFactsE hd
        cases d with
        | indDecl _ _ => exact hd_ni.elim
        | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
          exact hr
      have hstep := declStep_preservesU_at (Ind := fun _ _ _ => False) hμ u hE
        (fun h => h.elim) hrun
      exact foldPMU_noInd hμ ds env1 (fun d' hd' => hni d' (List.mem_cons_of_mem _ hd')) hstep h

/-- **Pure fold acceptance**: every environment accepted by `checkDeclsPure`
carries the graded model. -/
theorem checkDeclsPure_sound_of (hμ : μ.verifiedChecks = true) {F : Nat}
    {ds : List (Declaration md)} {env' : Env md}
    (h : checkDeclsPure μ (fueledOps μ F) ev ds = .ok env') :
    Nonempty (EnvModelM V μ env') :=
  (foldPMU hμ ds Env.empty EnvModelOkU.empty h).toOk.1

/-- **Pure consistency (`Empty`, uncurried)**. -/
theorem no_proof_of_Empty_pure_of (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat}
    {ds : List (Declaration md)} {env' : Env md}
    (h : checkDeclsPure μ (fueledOps μ F) ev ds = .ok env')
    (c : ConstantInfo md) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨mp⟩ := checkDeclsPure_sound_of (V := V) hμ h
  exact no_constant_of_Empty mp c hc hty

/-- **Pure consistency (`Empty`)**. -/
theorem no_proof_of_Empty_pure (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat}
    {ds : List (Declaration md)} {env' : Env md}
    (h : checkDeclsPure μ (fueledOps μ F) ev ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const emptyName [] → False :=
  fun c hc hty => no_proof_of_Empty_pure_of V hμ h c hc hty

/-- **Pure consistency (`False`)**. -/
theorem no_proof_of_False_pure (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat}
    {ds : List (Declaration md)} {env' : Env md}
    (h : checkDeclsPure μ (fueledOps μ F) ev ds = .ok env') :
    ∀ c ∈ env'.consts,
      c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsPure_sound_of (V := V) hμ h
  exact fun c hc hty => no_constant_of_False mp c hc hty

end Ix.Kernel.Model
