module

public import IxCK.ConIx.Verify.CfkFastMirror
import all IxCK.ConIx.Verify.CfkFastMirror
public import IxCK.ConIx.Verify.FastSound
import all IxCK.ConIx.Verify.FastSound
import all IxCK.ConIx.Verify.CfkFastEnv
import all IxCK.ConIx.Verify.IxeV6Helpers
import all IxCK.ConIx.Verify.EnvBuildExt
import all IxCK.Kernel.PropWhen
import all IxCK.ConIx.Verify.FastSoundBase
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Inductives.Uniform.BlockRunAdapter
import IxCK.Kernel.Model.Harvest
import all IxCK.Kernel.Model.FoldU
import IxCK.Kernel.Model.Capstone

public section

/-!
# End-to-End ZFC+ω Soundness of `CFK1` `ConIx-KHM` Fast Path (`IxCK.ConIx.Verify.CfkFastSound`)

Proves end-to-end ZFC+ω soundness for the live `modeCfk1` fast path in `IxCK.ConIx.ABI`
(`conix_check_batch` / `conix_check_batch_cached` → `checkCfkBatchLoop` → `checkCfkValTaskFast`
+ `IxCK.Native` fallback) covering **ALL** task counts (`tasks.size < cfCheckErrBit`, both `≤ 8`
and `> 8`!):
1. **Section 1 (`cfkRenJ` & `judgeSound_cfkRenJ`):** Level-parameter-renaming judgement package
   over `Rules.{Annot, Infer, DefEq, Red}` proved sound into `EnvModel` via unconditional
   `denotePInstLevels`, plus `declStep_val_preservesTU` and `cfkUnren_constsResolve`.
2. **Section 2 (`computeCfkCapsSnap_sound`):** Proves `CapsSound ce envAt lim (computeCfkCapsSnap ...)`.
3. **Section 3 (`cfkTranslateToScratchGo_sound`):** Proves O(DAG)-memoized translation into
   `ScratchExprSoA` with lazy `cfkMirrorConst` preserves `CfkMirrorInv`, `WorkerInv`, and yields
   exact `ExprDenotes` + `allLevelParamsDefined`.
4. **Section 4 (`cfkAnnotateScratchGo_sound`):** Proves Pass-2 on-demand `pwCode` annotation
   preserves `WorkerInv` and yields a valid `allLevelParamsDefined` candidate expression.
5. **Section 5 (`CfkWorkerStateInv` & `checkCfkValTaskFast_sound`):** Proves `CfkWorkerState.init_inv`
   and `checkCfkValTaskFast_sound` via `conIxFast_accept_sound`.
6. **Section 6 (`cfkMirrorConst_prefix_eq` & `checkCfkBatchLoop_sound`):** Prefix-invariance of
   `checkCfkValTaskFast` under `FinalHEnvPrefix`, plus full batch-loop soundness.
7. **Section 7 (`cfkEnvAtOfList` & `phaseATrace_replay_cfk_envModelT`):** Zero-circularity
   prefix timeline + forward `PhaseATrace` replay accepting BOTH `ConIx-KHM` fast-path AND
   verified `IxCK.Native` fallback tasks.
8. **Section 8 (Headline All-Task-Count Capstones):** `conIxABI_cfk1_has_model_all`,
   `conIxABI_cfk1_cached_has_model_all`, `conIxABI_cfk1_no_proof_of_False_all`, and
   `conIxABI_cfk1_no_proof_of_Empty_all`.

Strictly `⊆ [propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` custom axioms).
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.ScopedFVarTable (OccFVarExpr renFVarExpr)
open Ix.Kernel (CheckMode Env Expr HExpr Key Role Level LevelParam Literal BinderMeta PropWhen
  ConstantVal ConstantInfo Declaration ReducibilityHint FinalHEnv
  EnvWF RecCtorsResolved NatOpGuardInv FinalHEnvInv FinalHEnvShapeInv
  EnvThmSub EnvThmEquiv EnvExt StoreClosed EtaFamiliesClosed
  SetTheory reservedBasisNames falseName emptyName natOpNames natDivModNames HConstInfo
  natListNodupFO hexprEqFO natLitSupported strLitSupported punitReady isUnitLikeTy natOpStored
  punitName punitRecName projTableName)
open Ix.Kernel.Rules (Grade Annot Infer Red DefEq)
open Ix.Kernel.Semantics (Judgements ConstantValRunJ ValueFrontRunJ DeclRunJ DeclUniformRunJ
  DeclDefnRunJ DeclThmRunJ DeclOpaqueRunJ AnnotTerm declEtaStepRunJ)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  JudgeFrames JudgeSound InferClaimJ DefEqClaimJ InferReadsJ InferFrameJ
  EnvModel EnvModelM EnvModelT EnvModelTU ThmValOk ModelExt
  CtxOk WellDenotedV declStep_preservesTU harvestDefnJ harvestThmJ harvestOpaqueJ
  no_constant_of_False no_constant_of_Empty denotePInstLevels
  annot_wscoped annot_bounded annot_leaves)
open Ix.Kernel.Model.Uniform (EnvModelU)

universe w

attribute [local instance high] instBEqU8Cfk instBEqU32Cfk instBEqU64Cfk instBEqNatCfk instBEqBoolCfk

private theorem my_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem my_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ## Section 1: `cfkRenJ`, `judgeSound_cfkRenJ`, `declStep_val_preservesTU`, & `constsResolve` -/

theorem instLevels_fvarsBelow (ks : List LevelParam) (us : List Level) (d : Nat) :
    ∀ e : Expr .anon,
      Expr.fvarsBelow d (e.instantiateLevelParams ks us) ↔ Expr.fvarsBelow d e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp [Expr.instantiateLevelParams, Expr.fvarsBelow]
  | .fvar i ty => by
    simp only [Expr.instantiateLevelParams, Expr.fvarsBelow]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp only [Expr.instantiateLevelParams, Expr.fvarsBelow]
    exact and_congr (instLevels_fvarsBelow ks us d f) (instLevels_fvarsBelow ks us d a)
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.fvarsBelow]
    exact and_congr (instLevels_fvarsBelow ks us d t)
      (and_congr (instLevels_fvarsBelow ks us d v) (instLevels_fvarsBelow ks us d b))
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.fvarsBelow]
    exact instLevels_fvarsBelow ks us d s

theorem instLevels_wscoped (ks : List LevelParam) (us : List Level) :
    ∀ (d : Nat) (e : Expr .anon),
      Expr.WScoped d (e.instantiateLevelParams ks us) ↔ Expr.WScoped d e
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => by simp [Expr.instantiateLevelParams, Expr.WScoped]
  | d, .fvar i ty => by
    simp only [Expr.instantiateLevelParams, Expr.WScoped]
    exact and_congr Iff.rfl (instLevels_wscoped ks us i ty)
  | d, .app f a | d, .lam f a _ | d, .forallE f a _ => by
    simp only [Expr.instantiateLevelParams, Expr.WScoped]
    exact and_congr (instLevels_wscoped ks us d f) (instLevels_wscoped ks us d a)
  | d, .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.WScoped]
    exact and_congr (instLevels_wscoped ks us d t)
      (and_congr (instLevels_wscoped ks us d v) (instLevels_wscoped ks us d b))
  | d, .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.WScoped]
    exact instLevels_wscoped ks us d s

theorem instLevels_looseBVarsBounded (ks : List LevelParam) (us : List Level) :
    ∀ (e : Expr .anon) (k : Nat),
      (e.instantiateLevelParams ks us).looseBVarsBounded k = e.looseBVarsBounded k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => by
    simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded]
  | .app f a, k => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      instLevels_looseBVarsBounded ks us f k, instLevels_looseBVarsBounded ks us a k]
  | .lam t b _, k | .forallE t b _, k => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      instLevels_looseBVarsBounded ks us t k, instLevels_looseBVarsBounded ks us b (k + 1)]
  | .letE t v b _, k => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      instLevels_looseBVarsBounded ks us t k, instLevels_looseBVarsBounded ks us v k,
      instLevels_looseBVarsBounded ks us b (k + 1)]
  | .proj _ _ s, k => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded]
    exact instLevels_looseBVarsBounded ks us s k

theorem instLevels_hasFvar (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon, (e.instantiateLevelParams ks us).hasFvar = e.hasFvar
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .fvar _ _ => by
    simp [Expr.instantiateLevelParams, Expr.hasFvar]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
      instLevels_hasFvar ks us f, instLevels_hasFvar ks us a]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
      instLevels_hasFvar ks us t, instLevels_hasFvar ks us v, instLevels_hasFvar ks us b]
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar]
    exact instLevels_hasFvar ks us s

theorem instLevels_fvarLeaves (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon,
      (e.instantiateLevelParams ks us).fvarLeaves =
        e.fvarLeaves.map (fun l => (l.1, l.2.instantiateLevelParams ks us))
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by
    simp [Expr.instantiateLevelParams, Expr.fvarLeaves]
  | .fvar i ty => by
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.map_cons,
      instLevels_fvarLeaves ks us ty]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.map_append,
      instLevels_fvarLeaves ks us f, instLevels_fvarLeaves ks us a]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.map_append,
      instLevels_fvarLeaves ks us t, instLevels_fvarLeaves ks us v, instLevels_fvarLeaves ks us b]
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves]
    exact instLevels_fvarLeaves ks us s

theorem instLevels_leavesBounded (ks : List LevelParam) (us : List Level) (e : Expr .anon) :
    Expr.LeavesBounded (e.instantiateLevelParams ks us) ↔ Expr.LeavesBounded e := by
  unfold Expr.LeavesBounded
  rw [instLevels_fvarLeaves]
  constructor
  · intro h l hl
    have h1 := h (l.1, l.2.instantiateLevelParams ks us)
      (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simpa [instLevels_looseBVarsBounded] using h1
  · intro h l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    simpa [instLevels_looseBVarsBounded] using h l0 hl0

theorem instLevels_ctxOk {V : Type w} [SetTheory V] {env : Env .anon}
    (m : EnvModel V env) (φ : LevelParam → Nat) (ks : List LevelParam) (us : List Level)
    (d : Nat) (Δa : List AnnotTerm) (e : Expr .anon) :
    CtxOk m φ d Δa (e.instantiateLevelParams ks us) ↔
      CtxOk m (Level.substFn φ ks us) d Δa e := by
  unfold CtxOk
  rw [instLevels_fvarLeaves]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, fun l hl => ?_⟩
    obtain ⟨hlt, hfb, tya, Aa, hden, hda, hi, hwd⟩ :=
      h (l.1, l.2.instantiateLevelParams ks us) (List.mem_map.mpr ⟨l, hl, rfl⟩)
    rw [instLevels_fvarsBelow] at hfb
    rw [denotePInstLevels] at hden
    exact ⟨hlt, hfb, tya, Aa, hden, hda, hi, hwd⟩
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, fun l hl => ?_⟩
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hlt, hfb, tya, Aa, hden, hda, hi, hwd⟩ := h l0 hl0
    refine ⟨hlt, (instLevels_fvarsBelow ks us l0.1 l0.2).mpr hfb, tya, Aa, ?_, hda, hi, hwd⟩
    rw [denotePInstLevels]; exact hden

/-- Level-parameter-renaming judgement package over `Rules.{Annot, Infer, DefEq, Red}`:
lifts any derivation carried out in canonical `0..lps.length - 1` parameters back to `lps`
via `cfkUnrenExpr lps` (`instantiateLevelParams (List.range lps.length) (lps.map Level.param)`). -/
@[expose] def cfkRenJ (lps : List LevelParam) : Judgements .anon where
  annot _ d e e' := Annot d e e' ∨
    (∃ eR eR', cfkUnrenExpr lps eR = e ∧ cfkUnrenExpr lps eR' = e' ∧ Annot d eR eR')
  infer env d e t := ∃ eR tR, cfkUnrenExpr lps eR = e ∧ cfkUnrenExpr lps tR = t ∧ Infer env .full d eR tR
  defeq env d a b := ∃ aR bR, cfkUnrenExpr lps aR = a ∧ cfkUnrenExpr lps bR = b ∧ DefEq env d aR bR
  sort env d t u := ∃ tR uR, cfkUnrenExpr lps tR = t ∧ cfkUnrenLvl lps uR = u ∧ Red env d tR (.sort uR)
  isZero u := ∀ φ : LevelParam → Nat, Level.eval φ u = 0
  thmValue _ v' := v'

theorem cfkRenJ_thmValue (lps : List LevelParam) (v v' : Expr .anon) :
    (cfkRenJ lps).thmValue v v' = v' := rfl

theorem judgeFrames_cfkRenJ (lps : List LevelParam) (env : Env .anon) :
    JudgeFrames (cfkRenJ lps) env where
  annot_syntax := fun hann hf hb => by
    rcases hann with h | ⟨eR, eR', rfl, rfl, h⟩
    · exact ⟨Expr.not_hasFvar_of_fvarsBelow_zero
               ((annot_wscoped h (Expr.WScoped.of_not_hasFvar hf)).fvarsBelow),
             annot_bounded h hb⟩
    · rw [cfkUnrenExpr, instLevels_hasFvar] at hf ⊢
      rw [cfkUnrenExpr] at hb
      rw [instLevels_looseBVarsBounded] at hb ⊢
      exact ⟨Expr.not_hasFvar_of_fvarsBelow_zero
               ((annot_wscoped h (Expr.WScoped.of_not_hasFvar hf)).fvarsBelow),
             annot_bounded h hb⟩
  annot_wscoped := fun hann hw => by
    rcases hann with h | ⟨eR, eR', rfl, rfl, h⟩
    · exact annot_wscoped h hw
    · rw [cfkUnrenExpr, instLevels_wscoped] at hw ⊢
      exact annot_wscoped h hw
  annot_bounded := fun hann hb => by
    rcases hann with h | ⟨eR, eR', rfl, rfl, h⟩
    · exact annot_bounded h hb
    · rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hb ⊢
      exact annot_bounded h hb
  annot_leaves := fun hann hw hb l hl => by
    rcases hann with h | ⟨eR, eR', rfl, rfl, h⟩
    · exact annot_leaves h hw hb l hl
    · rw [cfkUnrenExpr, instLevels_wscoped] at hw
      rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hb
      rw [cfkUnrenExpr, instLevels_fvarLeaves] at hl ⊢
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨l0, annot_leaves h hw hb l0 hl0, rfl⟩

/-- **`JudgeSound` for `cfkRenJ lps`**, proved directly from `judgeSound_rulesJ_of` and
the unconditional exact crossing `denotePInstLevels`! -/
theorem judgeSound_cfkRenJ {V : Type w} [SetTheory V] {μ : CheckMode} {env : Env .anon}
    (mp : EnvModelM V μ env) (lps : List LevelParam) :
    JudgeSound (cfkRenJ lps) mp.base2 := by
  have hR := judgeSound_rulesJ_of mp
  let ks := List.range lps.length
  let us := lps.map Level.param
  refine {
    toJudgeFrames := judgeFrames_cfkRenJ lps env
    accepted := fun φ d e t ⟨eR, tR, he, ht, hInf⟩ hws hb hL => by
      subst he ht
      rw [cfkUnrenExpr, instLevels_wscoped] at hws
      rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hb
      rw [cfkUnrenExpr, instLevels_leavesBounded] at hL
      rw [cfkUnrenExpr, denotePInstLevels]
      exact hR.accepted (Level.substFn φ ks us) hInf hws hb hL
    infer := fun φ d e t Δa ⟨eR, tR, he, ht, hInf⟩ hws hb hL ea ta hC hea hta => by
      subst he ht
      rw [cfkUnrenExpr, instLevels_wscoped] at hws
      rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hb
      rw [cfkUnrenExpr, instLevels_leavesBounded] at hL
      rw [cfkUnrenExpr, instLevels_ctxOk] at hC
      rw [cfkUnrenExpr, denotePInstLevels] at hea hta
      exact hR.infer (Level.substFn φ ks us) hInf hws hb hL hC hea hta
    defeq := fun φ d a b Δa ⟨aR, bR, ha, hb', hDE⟩ hwa hba hLa hwb hbb hLb aa ba hCa hCb hra hrb hga hgb => by
      subst ha hb'
      rw [cfkUnrenExpr, instLevels_wscoped] at hwa hwb
      rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hba hbb
      rw [cfkUnrenExpr, instLevels_leavesBounded] at hLa hLb
      rw [cfkUnrenExpr, instLevels_ctxOk] at hCa hCb
      rw [cfkUnrenExpr, denotePInstLevels] at hra hrb
      exact hR.defeq (Level.substFn φ ks us) hDE hwa hba hLa hwb hbb hLb hCa hCb hra hrb hga hgb
    reads := fun φ d e t Δa ea ⟨eR, tR, he, ht, hInf⟩ hws hb hL hC hea => by
      subst he ht
      rw [cfkUnrenExpr, instLevels_wscoped] at hws
      rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hb
      rw [cfkUnrenExpr, instLevels_leavesBounded] at hL
      rw [cfkUnrenExpr, instLevels_ctxOk] at hC
      rw [cfkUnrenExpr, denotePInstLevels] at hea ⊢
      exact hR.reads (Level.substFn φ ks us) hInf hws hb hL hC hea
    frame := fun φ d e t Δa ea ⟨eR, tR, he, ht, hInf⟩ hws hb hL hC hea => by
      subst he ht
      rw [cfkUnrenExpr, instLevels_wscoped] at hws ⊢
      rw [cfkUnrenExpr, instLevels_looseBVarsBounded] at hb ⊢
      rw [cfkUnrenExpr, instLevels_leavesBounded] at hL
      rw [cfkUnrenExpr, instLevels_ctxOk] at hC
      rw [cfkUnrenExpr, denotePInstLevels] at hea
      obtain ⟨hwt, hbt, hlv⟩ := hR.frame (Level.substFn φ ks us) hInf hws hb hL hC hea
      refine ⟨hwt, hbt, fun l hl => ?_⟩
      rw [instLevels_fvarLeaves] at hl ⊢
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨l0, hlv l0 hl0, rfl⟩
  }

/-- Value-declaration preservation of `EnvModelTU` for ANY sound judgement package `J`
(`defnDecl`, `thmDecl`, `opaqueDecl` — requires ZERO `AxiomBitsJ`!). -/
theorem declStep_val_preservesTU {V : Type w} [SetTheory V] {μ : CheckMode}
    {J : Judgements .anon}
    {env env₂ : Env .anon}
    (hTV : ∀ v v' : Expr .anon, J.thmValue v v' = v')
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hJ : JudgeSound J u.mp.base2)
    (hE : EtaFamiliesClosed env) :
    (∀ {cv val hint}, DeclRunJ J (fun _ _ _ => False) env (.defnDecl cv val hint) env₂ → EnvModelTU V μ env₂) ∧
    (∀ {cv val}, DeclRunJ J (fun _ _ _ => False) env (.thmDecl cv val) env₂ → EnvModelTU V μ env₂) ∧
    (∀ {cv val}, DeclRunJ J (fun _ _ _ => False) env (.opaqueDecl cv val) env₂ → EnvModelTU V μ env₂) := by
  refine ⟨fun hrun => ?_, fun hrun => ?_, fun hrun => ?_⟩
  · have hE2 := declEtaStepRunJ (fun h => nomatch h) hE (d := .defnDecl _ _ _) hrun
    obtain ⟨mp₂, hext⟩ := harvestDefnJ u.mp hJ hrun
    obtain ⟨type', value', hcv, -, rfl, -⟩ := hrun
    let hu₂ := u.ofCons mp₂ hext hcv.1
    exact ⟨⟨hu₂, hT.of_ext hext⟩, hE2⟩
  · have hE2 := declEtaStepRunJ (fun h => nomatch h) hE (d := .thmDecl _ _) hrun
    obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hrun
    obtain ⟨A, mp₂, hac, hA⟩ := harvestThmJ u.mp hJ hcv hvfr
    have hext : ModelExt u.mp mp₂ := .step
      (c₀ := .thmInfo ⟨_, _, type'⟩ (J.thmValue _ value')) (A := A)
      .refl (Option.isNone_iff_eq_none.mp hcv.1)
      (fun _ _ _ => Ix.Kernel.Model.ConsCrossAt.ofNtc (fun _ h => nomatch h))
      (fun cv₂ v₂ heq => by
        injection heq with _ hv
        subst hv
        rw [hTV]
        exact ⟨hvfr.2.2.2.2.1, hA⟩) hac
    let hu₂ := u.ofCons mp₂ hext hcv.1
    exact ⟨⟨hu₂, hT.of_ext hext⟩, hE2⟩
  · have hE2 := declEtaStepRunJ (fun h => nomatch h) hE (d := .opaqueDecl _ _) hrun
    obtain ⟨mp₂, hext⟩ := harvestOpaqueJ u.mp hJ hrun
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    let hu₂ := u.ofCons mp₂ hext hcv.1
    exact ⟨⟨hu₂, hT.of_ext hext⟩, hE2⟩

theorem constsResolve_instantiateLevelParams (env : Env .anon) (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon, (e.instantiateLevelParams ks us).constsResolve env = e.constsResolve env
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by
    simp [Expr.instantiateLevelParams, Expr.constsResolve]
  | .fvar _ ty => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us ty]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us f, constsResolve_instantiateLevelParams env ks us a]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us t, constsResolve_instantiateLevelParams env ks us v,
      constsResolve_instantiateLevelParams env ks us b]
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us s]

private theorem fvarTypesResolve_of_not_hasFvar (env : Env .anon) :
    ∀ (e : Expr .anon), e.hasFvar = false → Ix.Kernel.Model.Uniform.fvarTypesResolve env e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarTypesResolve_of_not_hasFvar env f h.1, fvarTypesResolve_of_not_hasFvar env a h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarTypesResolve_of_not_hasFvar env t h.1.1, fvarTypesResolve_of_not_hasFvar env v h.1.2,
           fvarTypesResolve_of_not_hasFvar env b h.2⟩
  | .proj _ _ s, h => fvarTypesResolve_of_not_hasFvar env s h

theorem cfkUnrenLvl_allParamsDefined {lps : List LevelParam} :
    ∀ u : Level, u.allParamsDefined (List.range lps.length) = true →
      (cfkUnrenLvl lps u).allParamsDefined lps = true
  | .zero, _ => rfl
  | .succ u, h => cfkUnrenLvl_allParamsDefined u h
  | .max u v, h | .imax u v, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true, cfkUnrenLvl, Level.subst] at h ⊢
    exact ⟨cfkUnrenLvl_allParamsDefined u h.1, cfkUnrenLvl_allParamsDefined v h.2⟩
  | .param p, h => by
    have hlt : p < lps.length := List.mem_range.mp (List.contains_iff_mem.mp h)
    unfold cfkUnrenLvl
    have h1 := level_subst_range_param 0 (lps.map Level.param) p (by rw [List.length_map]; exact hlt)
    rw [List.range_eq_range', show p = 0 + p from (Nat.zero_add p).symm,
        ← List.length_map (f := Level.param) (as := lps), h1]
    simp only [List.getElem_map, Level.allParamsDefined]
    exact List.contains_iff_mem.mpr (List.getElem_mem hlt)

theorem cfkUnrenExpr_allLevelParamsDefined {lps : List LevelParam} :
    ∀ e : Expr .anon, e.allLevelParamsDefined (List.range lps.length) = true →
      (cfkUnrenExpr lps e).allLevelParamsDefined lps = true
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => cfkUnrenExpr_allLevelParamsDefined ty h
  | .sort u, h => cfkUnrenLvl_allParamsDefined u h
  | .const _ lvls, h => by
    simp only [cfkUnrenExpr, Expr.instantiateLevelParams, Expr.allLevelParamsDefined, List.all_eq_true] at h ⊢
    intro u hu
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    exact cfkUnrenLvl_allParamsDefined u0 (h u0 hu0)
  | .app f a, h => by
    simp only [cfkUnrenExpr, Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨cfkUnrenExpr_allLevelParamsDefined f h.1, cfkUnrenExpr_allLevelParamsDefined a h.2⟩
  | .lam t b bm, h | .forallE t b bm, h => by
    simp only [cfkUnrenExpr, Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    refine ⟨⟨cfkUnrenExpr_allLevelParamsDefined t h.1.1, cfkUnrenExpr_allLevelParamsDefined b h.1.2⟩, ?_⟩
    exact Level.substPW_paramsDefined (ps' := lps)
      (by simp)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        simpa [Level.allParamsDefined] using List.contains_iff_mem.mpr hp)
      h.2
  | .letE t v b _, h => by
    simp only [cfkUnrenExpr, Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨cfkUnrenExpr_allLevelParamsDefined t h.1.1, cfkUnrenExpr_allLevelParamsDefined v h.1.2⟩,
           cfkUnrenExpr_allLevelParamsDefined b h.2⟩
  | .proj _ _ s, h => cfkUnrenExpr_allLevelParamsDefined s h

theorem zeta_allLevelParamsDefined (ps : List LevelParam) :
    ∀ e : Expr .anon, e.allLevelParamsDefined ps = true →
      (zeta e).allLevelParamsDefined ps = true := by
  have hLift : ∀ (e : Expr .anon) (amt cut : Nat),
      e.allLevelParamsDefined ps = true → (Expr.liftLooseBVars amt cut e).allLevelParamsDefined ps = true := by
    intro e; induction e with
    | bvar j => intro amt cut _; unfold Expr.liftLooseBVars; split <;> rfl
    | fvar _ ty ih => intro _ _ h; exact h
    | sort _ | const _ _ | lit _ => intro _ _ h; exact h
    | app f a ihf iha =>
      intro amt cut h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.liftLooseBVars, Expr.allLevelParamsDefined, ihf amt cut h.1, iha amt cut h.2, Bool.and_self]
    | lam t b mb iht ihb | forallE t b mb iht ihb =>
      intro amt cut h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.liftLooseBVars, Expr.allLevelParamsDefined, iht amt cut h.1.1, ihb amt (cut + 1) h.1.2, h.2, Bool.and_self]
    | letE t x b _ iht ihx ihb =>
      intro amt cut h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.liftLooseBVars, Expr.allLevelParamsDefined, iht amt cut h.1.1, ihx amt cut h.1.2, ihb amt (cut + 1) h.2, Bool.and_self]
    | proj _ _ s ih => intro amt cut h; exact ih amt cut h
  have hInst : ∀ (e v : Expr .anon) (k : Nat),
      e.allLevelParamsDefined ps = true → v.allLevelParamsDefined ps = true →
      (e.instantiate1Lift v k).allLevelParamsDefined ps = true := by
    intro e
    induction e with
    | bvar j =>
      intro v k _ hv; unfold Expr.instantiate1Lift; split; exact hLift v k 0 hv; split <;> rfl
    | fvar _ ty ih => intro v k h _; exact h
    | sort _ | const _ _ | lit _ => intro _ _ h _; exact h
    | app f a ihf iha =>
      intro v k h hv; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.instantiate1Lift, Expr.allLevelParamsDefined, ihf v k h.1 hv, iha v k h.2 hv, Bool.and_self]
    | lam t b mb iht ihb | forallE t b mb iht ihb =>
      intro v k h hv; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.instantiate1Lift, Expr.allLevelParamsDefined, iht v k h.1.1 hv, ihb v (k + 1) h.1.2 hv, h.2, Bool.and_self]
    | letE t x b _ iht ihx ihb =>
      intro v k h hv; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.instantiate1Lift, Expr.allLevelParamsDefined, iht v k h.1.1 hv, ihx v k h.1.2 hv, ihb v (k + 1) h.2 hv, Bool.and_self]
    | proj _ _ s ih => intro v k h hv; exact ih v k h hv
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro h; exact h
  | fvar _ ty ih => intro h; exact ih h
  | app f a ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [zeta, Expr.allLevelParamsDefined, ihf h.1, iha h.2, Bool.and_self]
  | lam t b mb iht ihb | forallE t b mb iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [zeta, Expr.allLevelParamsDefined, iht h.1.1, ihb h.1.2, h.2, Bool.and_self]
  | letE t v b _ _ ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact hInst (zeta b) (zeta v) 0 (ihb h.2) (ihv h.1.2)
  | proj _ _ s ih => intro h; exact ih h

theorem zeta_eq_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → zeta e = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => congrArg (Expr.fvar _) (zeta_eq_of_noLetE h)
  | .app _ _, ⟨h1, h2⟩ => by simp only [zeta, zeta_eq_of_noLetE h1, zeta_eq_of_noLetE h2]
  | .lam _ _ _, ⟨h1, h2⟩ => by simp only [zeta, zeta_eq_of_noLetE h1, zeta_eq_of_noLetE h2]
  | .forallE _ _ _, ⟨h1, h2⟩ => by simp only [zeta, zeta_eq_of_noLetE h1, zeta_eq_of_noLetE h2]
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ _, h => congrArg (Expr.proj _ _) (zeta_eq_of_noLetE h)

theorem cfkUnren_constsResolve_of_infer {env : Env .anon} {lps : List LevelParam}
    {e ty : Expr .anon}
    (hproj : ∀ sn i entry, env.findProj? sn i = some entry → (env.find? sn).isSome = true)
    (hInf : Infer env .full 0 e ty) (hnofv : e.hasFvar = false) :
    (cfkUnrenExpr lps e).constsResolve env = true := by
  rw [cfkUnrenExpr, constsResolve_instantiateLevelParams]
  exact Ix.Kernel.Model.Uniform.rules_infer_constsResolve hproj hInf (fvarTypesResolve_of_not_hasFvar env e hnofv)

/-! ## Section 2: `computeCfkCapsSnap_sound` -/

private theorem u32_and_or_distrib (a b m : UInt32) :
    (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

private theorem computeCfkNatOpBitsLoop_spec (ctx : FinalHEnv .anon) (tLim : Nat) :
    ∀ (rem : Nat) (acc : UInt32), rem ≤ 15 →
      (∀ opIdx : UInt32, opIdx.toNat < 15 → (acc &&& capBitNatOp opIdx) ≠ (0 : UInt32) →
        ∃ (r : Role) (slot : UInt32) (cv : Ix.Kernel.HConstantVal .anon) (val : HExpr .anon) (hint : ReducibilityHint),
          cidToRole? (cidNatPred + opIdx) = some r ∧
          ctx.findSlot? (.role r) = some (slot, .defnInfo cv val hint) ∧
          slot ≠ (0 : UInt32) ∧ slot.toNat ≤ tLim) →
      ∀ opIdx : UInt32, opIdx.toNat < 15 →
        ((computeCfkNatOpBitsLoop ctx tLim rem acc) &&& capBitNatOp opIdx) ≠ (0 : UInt32) →
        ∃ (r : Role) (slot : UInt32) (cv : Ix.Kernel.HConstantVal .anon) (val : HExpr .anon) (hint : ReducibilityHint),
          cidToRole? (cidNatPred + opIdx) = some r ∧
          ctx.findSlot? (.role r) = some (slot, .defnInfo cv val hint) ∧
          slot ≠ (0 : UInt32) ∧ slot.toNat ≤ tLim
  | 0, acc, _, hacc => hacc
  | rem + 1, acc, hle, hacc => by
    unfold computeCfkNatOpBitsLoop; dsimp only
    refine computeCfkNatOpBitsLoop_spec ctx tLim rem _ (by omega) (fun opIdx hlt hne => ?_)
    cases hcr : cidToRole? (cidNatPred + UInt32.ofNat rem) with
    | none => rw [hcr] at hne; exact hacc opIdx hlt hne
    | some r =>
      rw [hcr] at hne; dsimp only at hne
      cases hfs : ctx.findSlot? (.role r) with
      | none => rw [hfs] at hne; exact hacc opIdx hlt hne
      | some p =>
        rcases p with ⟨slot, hci⟩; rw [hfs] at hne
        cases hci with
        | defnInfo cv val hint =>
          dsimp only at hne
          cases hc : (slot != (0 : UInt32) && Nat.ble slot.toNat tLim) with
          | false => rw [hc] at hne; simp only [Bool.false_eq_true, ↓reduceIte] at hne; exact hacc opIdx hlt hne
          | true =>
            rw [hc] at hne; simp only [↓reduceIte] at hne
            rw [u32_and_or_distrib] at hne
            by_cases heq : opIdx = UInt32.ofNat rem
            · subst heq
              obtain ⟨hNe0B, hLeB⟩ := Bool.and_eq_true_iff.mp hc
              have hNe0 : slot ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp hNe0B
              exact ⟨r, slot, cv, val, hint, hcr, hfs, hNe0, Nat.le_of_ble_eq_true hLeB⟩
            · have hDisj : capBitNatOp (UInt32.ofNat rem) &&& capBitNatOp opIdx = (0 : UInt32) := by
                have hremLt : (UInt32.ofNat rem).toNat < 15 := by rw [u32_ofNat_toNat (by omega)]; omega
                have hneN : (UInt32.ofNat rem).toNat ≠ opIdx.toNat := fun h =>
                  heq (u32_eq_of_toNat_eq_fs h.symm)
                unfold capBitNatOp
                rw [(u32Lt_eq_true _ _).mpr hremLt, (u32Lt_eq_true _ _).mpr hlt]
                simp only [↓reduceIte]
                have h16a : ((16 : UInt32) + UInt32.ofNat rem).toNat = 16 + (UInt32.ofNat rem).toNat := by
                  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change 16 + (UInt32.ofNat rem).toNat < 2 ^ 32; omega)]; rfl
                have h16b : ((16 : UInt32) + opIdx).toNat = 16 + opIdx.toNat := by
                  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change 16 + opIdx.toNat < 2 ^ 32; omega)]; rfl
                have hbit1 : ∀ (k : Nat), k ≠ 0 → ((1 : UInt32).toBitVec.getLsbD k) = false := fun k hk => by
                  rw [BitVec.getLsbD]
                  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : UInt32).toNat < 2 ^ 1)
                    (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ k)))
                apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
                rw [UInt32.toBitVec_and, BitVec.getLsbD_and,
                    u32_shiftLeft_getLsbD (1 : UInt32) _ hi,
                    u32_shiftLeft_getLsbD (1 : UInt32) _ hi,
                    h16a, h16b,
                    Nat.mod_eq_of_lt (by omega : 16 + (UInt32.ofNat rem).toNat < 32),
                    Nat.mod_eq_of_lt (by omega : 16 + opIdx.toNat < 32),
                    show (0 : UInt32).toBitVec.getLsbD i = false from by rw [UInt32.toBitVec_ofNat]; exact BitVec.getLsbD_zero]
                by_cases hA : i = 16 + (UInt32.ofNat rem).toNat
                · by_cases hleB : 16 + opIdx.toNat ≤ i
                  · rw [hbit1 (i - (16 + opIdx.toNat)) (by omega)]
                    simp only [Bool.and_false]
                  · simp only [decide_eq_false hleB, Bool.false_and, Bool.and_false]
                · by_cases hleA : 16 + (UInt32.ofNat rem).toNat ≤ i
                  · rw [hbit1 (i - (16 + (UInt32.ofNat rem).toNat)) (by omega)]
                    simp only [Bool.and_false, Bool.false_and]
                  · simp only [decide_eq_false hleA, Bool.false_and]
              rw [hDisj, u32_or_zero] at hne
              exact hacc opIdx hlt hne
        | axiomInfo _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
          exact hacc opIdx hlt hne

private theorem u32_and_assoc_c (a b c : UInt32) :
    (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]

private theorem u32_and_zero_c (a : UInt32) : a &&& (0 : UInt32) = (0 : UInt32) := by
  apply UInt32.eq_of_toBitVec_eq; simp

private theorem u32_zero_or_c (a : UInt32) : (0 : UInt32) ||| a = a := by
  apply UInt32.eq_of_toBitVec_eq; simp

private theorem u32_shl8_mask (x : UInt32) :
    ((x &&& (0xFF : UInt32)) <<< (8 : UInt32)) &&& (0x0000FF00 : UInt32) =
      (x &&& (0xFF : UInt32)) <<< (8 : UInt32) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and,
      u32_shiftLeft_getLsbD (x &&& (0xFF : UInt32)) (8 : UInt32) hi,
      UInt32.toBitVec_and, BitVec.getLsbD_and]
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  rw [h8]
  by_cases h1 : 8 ≤ i
  · by_cases h2 : i < 16
    · have hbit : ((0x0000FF00 : UInt32).toBitVec.getLsbD i) = true := by
        have hor : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [hbit, Bool.and_true]
    · have hbit0 : ((0xFF : UInt32).toBitVec.getLsbD (i - 8)) = false := by
        have hge : 8 ≤ i - 8 := by omega
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0xFF : UInt32).toNat < 2 ^ 8) (Nat.pow_le_pow_right (n := 2) (by decide) hge))
      simp only [hbit0, Bool.and_false, Bool.false_and]
  · simp only [decide_eq_false h1, Bool.false_and]

private theorem packCapsSnap_decode (hN hS hP hE hQ hA : Bool) (nOp opBits : UInt32) :
    let c := packCapsSnap hN hS hP hE hQ hA nOp opBits
    (capsHasNat c = true → hN = true) ∧
    (capsHasStr c = true → hS = true) ∧
    (capsHasPUnit c = true → hP = true) ∧
    (∀ opIdx : UInt32, opIdx.toNat < 15 → capsHasNatOp c opIdx = true → (opBits &&& capBitNatOp opIdx) ≠ (0 : UInt32)) := by
  have hAndAll : ∀ m : UInt32,
      packCapsSnap hN hS hP hE hQ hA nOp opBits &&& m =
        ((if hN then capBitNat else 0) &&& m) ||| ((if hS then capBitStr else 0) &&& m) |||
        ((if hP then capBitPUnit else 0) &&& m) ||| ((if hE then capBitEq else 0) &&& m) |||
        ((if hQ then capBitQuot else 0) &&& m) ||| ((if hA then capBitAnd else 0) &&& m) |||
        ((if nOp != 0 || (opBits &&& 0x7FFF0000) != 0 then capBitNatOps else 0) &&& m) |||
        (((nOp &&& 0xFF) <<< 8) &&& m) ||| ((opBits &&& 0x7FFF0000) &&& m) := fun m => by
    unfold packCapsSnap; simp only [u32_and_or_distrib]
  have hCntZero : ∀ m : UInt32, (0x0000FF00 : UInt32) &&& m = (0 : UInt32) →
      ((nOp &&& (0xFF : UInt32)) <<< (8 : UInt32)) &&& m = (0 : UInt32) := fun m hm => by
    rw [← u32_shl8_mask nOp, u32_and_assoc_c, hm, u32_and_zero_c]
  have hOpsZero : ∀ m : UInt32, (0x7FFF0000 : UInt32) &&& m = (0 : UInt32) →
      (opBits &&& (0x7FFF0000 : UInt32)) &&& m = (0 : UInt32) := fun m hm => by
    rw [u32_and_assoc_c, hm, u32_and_zero_c]
  have hIfZero : ∀ (b : Bool) (x m : UInt32), x &&& m = (0 : UInt32) → (if b then x else 0) &&& m = (0 : UInt32) :=
    fun b x m hx => by cases b with | true => exact hx | false => apply UInt32.eq_of_toBitVec_eq; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; cases hN with
    | true => rfl
    | false =>
      exfalso; unfold capsHasNat at h; rw [hAndAll capBitNat] at h
      rw [hIfZero hS capBitStr capBitNat (by decide), hIfZero hP capBitPUnit capBitNat (by decide),
          hIfZero hE capBitEq capBitNat (by decide), hIfZero hQ capBitQuot capBitNat (by decide),
          hIfZero hA capBitAnd capBitNat (by decide), hIfZero _ capBitNatOps capBitNat (by decide),
          hCntZero capBitNat (by decide), hOpsZero capBitNat (by decide)] at h
      exact absurd h (by decide)
  · intro h; cases hS with
    | true => rfl
    | false =>
      exfalso; unfold capsHasStr at h; rw [hAndAll capBitStr] at h
      rw [hIfZero hN capBitNat capBitStr (by decide), hIfZero hP capBitPUnit capBitStr (by decide),
          hIfZero hE capBitEq capBitStr (by decide), hIfZero hQ capBitQuot capBitStr (by decide),
          hIfZero hA capBitAnd capBitStr (by decide), hIfZero _ capBitNatOps capBitStr (by decide),
          hCntZero capBitStr (by decide), hOpsZero capBitStr (by decide)] at h
      exact absurd h (by decide)
  · intro h; cases hP with
    | true => rfl
    | false =>
      exfalso; unfold capsHasPUnit at h; rw [hAndAll capBitPUnit] at h
      rw [hIfZero hN capBitNat capBitPUnit (by decide), hIfZero hS capBitStr capBitPUnit (by decide),
          hIfZero hE capBitEq capBitPUnit (by decide), hIfZero hQ capBitQuot capBitPUnit (by decide),
          hIfZero hA capBitAnd capBitPUnit (by decide), hIfZero _ capBitNatOps capBitPUnit (by decide),
          hCntZero capBitPUnit (by decide), hOpsZero capBitPUnit (by decide)] at h
      exact absurd h (by decide)
  · intro opIdx hlt h
    unfold capsHasNatOp at h; rw [hAndAll (capBitNatOp opIdx)] at h
    have hDisj :
        capBitNat &&& capBitNatOp opIdx = 0 ∧ capBitStr &&& capBitNatOp opIdx = 0 ∧
        capBitPUnit &&& capBitNatOp opIdx = 0 ∧ capBitEq &&& capBitNatOp opIdx = 0 ∧
        capBitQuot &&& capBitNatOp opIdx = 0 ∧ capBitAnd &&& capBitNatOp opIdx = 0 ∧
        capBitNatOps &&& capBitNatOp opIdx = 0 ∧ (0x0000FF00 : UInt32) &&& capBitNatOp opIdx = 0 ∧
        (0x7FFF0000 : UInt32) &&& capBitNatOp opIdx = capBitNatOp opIdx := by
      have hOpEq : opIdx = UInt32.ofNat opIdx.toNat := UInt32.ofNat_toNat.symm
      rw [hOpEq]; generalize opIdx.toNat = n at hlt
      match n, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => decide
    rw [hIfZero hN _ _ hDisj.1, hIfZero hS _ _ hDisj.2.1, hIfZero hP _ _ hDisj.2.2.1,
        hIfZero hE _ _ hDisj.2.2.2.1, hIfZero hQ _ _ hDisj.2.2.2.2.1, hIfZero hA _ _ hDisj.2.2.2.2.2.1,
        hIfZero _ _ _ hDisj.2.2.2.2.2.2.1, hCntZero _ hDisj.2.2.2.2.2.2.2.1,
        u32_and_assoc_c, hDisj.2.2.2.2.2.2.2.2] at h
    simp only [u32_zero_or_c] at h
    exact (bneU32_eq_true _ _).mp h

private theorem natOpIdxOfCid_spec {cid : ConstId} (hne : natOpIdxOfCid cid ≠ notFound32) :
    (natOpIdxOfCid cid).toNat < 15 ∧ cidNatPred + natOpIdxOfCid cid = cid := by
  unfold natOpIdxOfCid at hne ⊢
  cases hc : (u32Le cidNatPred cid && u32Le cid cidNatShiftRight) with
  | false => rw [hc] at hne; simp only [Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hgeB, hleB⟩ := Bool.and_eq_true_iff.mp hc
    have hge := (u32Le_eq_true _ _).mp hgeB
    have hle := (u32Le_eq_true _ _).mp hleB
    have hSR : cidNatShiftRight.toNat = cidNatPred.toNat + 14 := by decide
    have hsub : (cid - cidNatPred).toNat = cid.toNat - cidNatPred.toNat := u32_sub_toNat_fs hge
    refine ⟨by omega, ?_⟩
    apply u32_eq_of_toNat_eq_fs
    rw [UInt32.toNat_add, hsub, Nat.mod_eq_of_lt (by have := UInt32.toNat_lt cid; omega)]; omega

theorem computeCfkCapsSnap_sound {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ce : ConIxEnv} {envNatOpCount tLim tNatOpCount : Nat} {hN hS hP : Bool}
    (hctx : CfkCtxSpec ctx envAt) (hclean : ConIxEnvKeysClean ce)
    (htLim32 : tLim < 2 ^ 32)
    (hN_ok : hN = true → natLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hS_ok : hS = true → strLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hP_ok : hP = true → punitReady (envAt (UInt32.ofNat tLim)) = true) :
    let lim32 := UInt32.ofNat tLim
    let effHN := hN && ce.consts.isVisibleAt cidNatSucc lim32
    CapsSound ce envAt lim32 (computeCfkCapsSnap ctx envNatOpCount tLim effHN hS hP tNatOpCount) := by
  intro lim32 effHN
  have hLimNat : lim32.toNat = tLim := u32_ofNat_toNat htLim32
  unfold computeCfkCapsSnap; dsimp only
  have hdec := packCapsSnap_decode effHN hS hP (ctx.hasAt tLim (.role .eq))
    (ctx.hasAt tLim (.role .quot)) (ctx.hasAt tLim (projTableName (.role .and)))
    (if (ctx.natOps && Nat.beq tNatOpCount envNatOpCount) = true then UInt32.ofNat tNatOpCount else 0)
    (if (ctx.natOps && Nat.beq tNatOpCount envNatOpCount) = true then computeCfkNatOpBitsLoop ctx tLim 15 0 else 0)
  dsimp only at hdec
  refine ⟨fun h => ?_, fun h => hS_ok (hdec.2.1 h), fun h us => ?_, fun cid hno hhas _ => ?_⟩
  · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (hdec.1 h)
    exact ⟨hN_ok h1, h2⟩
  · have hpr := hP_ok (hdec.2.2.1 h)
    unfold punitReady at hpr
    unfold isUnitLikeTy
    have hEq : (punitName (md := .anon) == punitName) = true := by decide
    simp only [hEq, Bool.true_and]; exact hpr
  · obtain ⟨hlt15, hadd⟩ := natOpIdxOfCid_spec hno
    have hbit := hdec.2.2.2 (natOpIdxOfCid cid) hlt15 hhas
    cases heff : (ctx.natOps && Nat.beq tNatOpCount envNatOpCount) with
    | false =>
      rw [heff] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit
      have : (0 : UInt32) &&& capBitNatOp (natOpIdxOfCid cid) = (0 : UInt32) := by
        apply UInt32.eq_of_toBitVec_eq; simp
      exact absurd this hbit
    | true =>
      rw [heff] at hbit; simp only [↓reduceIte] at hbit
      obtain ⟨r, slot, cv, val, hint, hcr, hfs, hNe0, hLe⟩ :=
        computeCfkNatOpBitsLoop_spec ctx tLim 15 0 (Nat.le_refl _)
          (fun _ _ h0 => absurd (by apply UInt32.eq_of_toBitVec_eq; simp) h0)
          (natOpIdxOfCid cid) hlt15 hbit
      rw [hadd] at hcr
      have hKey : ce.keyOfCid cid = .role r := hclean.roles cid r hcr
      have hfind := hctx.findSlot_find (lim := lim32) hfs hNe0 (by rw [hLimNat]; exact hLe)
      unfold natOpStored
      rw [hKey, hfind]; rfl

/-! ## Section 3: `pwCodeParamsBounded`, `HExprScratchMemo` Epoch Bump, & `cfkTranslateToScratchGo_sound` -/

private theorem u32_and_0xff {x : UInt32} (hlt : x.toNat < 256) :
    x &&& (0xFF : UInt32) = x := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h8 : i < 8
  · have hbit : ((0xFF : UInt32).toBitVec.getLsbD i) = true := by
      have hor : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [hbit, Bool.and_true]
  · have hge : 8 ≤ i := by omega
    have h0 : x.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by decide) hge))
    simp only [h0, Bool.false_and]

theorem pwCodeParamsBounded_spec {pw numLvls : UInt32}
    (hv : pwCodeValid pw = true) (hb : pwCodeParamsBounded pw numLvls = true) :
    (decodePwCode8 (pw &&& (0xFF : UInt32))).paramsDefined (List.range numLvls.toNat) = true := by
  have ⟨hne0B, hlt251B⟩ := Bool.and_eq_true_iff.mp hv
  have hne0 : pw.toNat ≠ 0 := fun h => by
    have hp : pw = pwCodeUnknown := u32_eq_of_toNat_eq_fs h
    exact (bneU32_eq_true _ _).mp hne0B hp
  have hlt251 : pw.toNat < 251 := (u32Lt_eq_true _ _).mp hlt251B
  rw [u32_and_0xff (by omega)]
  unfold pwCodeParamsBounded at hb
  cases hN : (pw == pwCodeNever) with
  | true =>
    have hEq := (beqU32_eq_true _ _).mp hN
    rw [hEq]; rfl
  | false =>
    cases hA : (pw == pwCodeAlways) with
    | true =>
      have hEq := (beqU32_eq_true _ _).mp hA
      rw [hEq]; rfl
    | false =>
      simp only [hN, hA, Bool.or_self, Bool.false_eq_true, hv, Bool.not_true, ↓reduceIte] at hb
      have hneN : pw.toNat ≠ 1 := fun h =>
        (beqU32_eq_false _ _).mp hN (show pw = pwCodeNever from u32_eq_of_toNat_eq_fs h)
      have hneA : pw.toNat ≠ 2 := fun h =>
        (beqU32_eq_false _ _).mp hA (show pw = pwCodeAlways from u32_eq_of_toNat_eq_fs h)
      have hge3 : u32Le pwCodeOneBase pw = true := (u32Le_eq_true _ _).mpr (by change 3 ≤ pw.toNat; omega)
      cases hOne : u32Lt pw pwCodeTwoBase with
      | true =>
        simp only [hOne, ↓reduceIte] at hb
        have hLt : (pw - pwCodeOneBase).toNat < numLvls.toNat := (u32Lt_eq_true _ _).mp hb
        unfold decodePwCode8
        simp only [hN, hA, hge3, hOne, Bool.false_eq_true, Bool.and_self, ↓reduceIte,
          PropWhen.paramsDefined_ifAllZero, List.all_cons, List.all_nil, Bool.and_true]
        exact List.contains_iff_mem.mpr (List.mem_range.mpr hLt)
      | false =>
        simp only [hOne, Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨hpB, hqB⟩ := Bool.and_eq_true_iff.mp hb
        have hpLt := (u32Lt_eq_true _ _).mp hpB
        have hqLt := (u32Lt_eq_true _ _).mp hqB
        have hge2 : u32Le pwCodeTwoBase pw = true := (u32Le_eq_true _ _).mpr (by
          by_cases h : pw.toNat < pwCodeTwoBase.toNat
          · rw [(u32Lt_eq_true _ _).mpr h] at hOne; exact Bool.noConfusion hOne
          · omega)
        unfold decodePwCode8
        simp only [hN, hA, hge3, hOne, hge2, hlt251B, Bool.false_eq_true, Bool.and_false,
          Bool.and_self, ↓reduceIte, PropWhen.paramsDefined_ifAllZero, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true]
        exact ⟨List.contains_iff_mem.mpr (List.mem_range.mpr hpLt),
               List.contains_iff_mem.mpr (List.mem_range.mpr hqLt)⟩

/-- Upper bound on all stamps stored in `HExprScratchMemo` (enables O(1) epoch bump!). -/
@[expose] def HExprScratchMemoBounded (m : HExprScratchMemo) (ep : UInt32) : Prop :=
  ∀ i : Nat, i < m.stamps.size → ((m.stamps.getD i 0) ||| 0).toNat ≤ ep.toNat

theorem hExprScratchMemo_empty_bounded (cap maxProbe : Nat) (ep : UInt32) :
    HExprScratchMemoBounded (HExprScratchMemo.empty cap maxProbe) ep := by
  intro i hi
  unfold HExprScratchMemo.empty at hi ⊢; dsimp only at hi ⊢
  rw [mkFill32_size] at hi
  rw [array_getD_eq_getElem! _ i _ (by rw [mkFill32_size]; exact hi), mkFill32_getElem! 0 hi]
  exact Nat.zero_le _

theorem hExprScratchMemo_clearStamps_bounded (m : HExprScratchMemo) (ep : UInt32) :
    HExprScratchMemoBounded m.clearStamps ep := by
  rcases m with ⟨hlo, hhi, tlo, thi, ks, vs, st, msk, mp⟩
  intro i hi; unfold HExprScratchMemo.clearStamps at hi ⊢; dsimp only at hi ⊢
  rw [clearArray32_size] at hi
  rw [u32_or_zero, array_getD_eq_getElem! _ i _ (by rw [clearArray32_size]; exact hi), clearArray32_getElem! st hi]
  exact Nat.zero_le _

theorem hExprScratchMemo_insert_bounded {m : HExprScratchMemo} {ep : UInt32}
    (hb : HExprScratchMemoBounded m ep) (e : HExpr .anon) (tag : UInt64) (val : ExprId) (trustHash : Bool) :
    HExprScratchMemoBounded (m.insert e tag val ep trustHash) ep := by
  unfold HExprScratchMemo.insert; dsimp only
  split
  · exact hb
  · rcases m with ⟨hlo, hhi, tlo, thi, ks, vs, st, msk, mp⟩
    intro i hi; dsimp only at hi ⊢
    rw [Array.size_setIfInBounds] at hi
    rw [u32_or_zero, array_getD_eq_getElem! _ i _ (by simp [hi]), array_setIfInBounds_getElem! _ _ i _ hi]
    split
    · rw [u32_or_zero]; exact Nat.le_refl _
    · have := hb i hi; rwa [u32_or_zero, array_getD_eq_getElem! _ i _ hi] at this

private theorem cfkExprMapKeys_allLevelParamsDefined (f : Key .anon → Key .anon) (ps : List LevelParam) :
    ∀ E : Expr .anon, (exprMapKeys f E).allLevelParamsDefined ps = E.allLevelParamsDefined ps
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => cfkExprMapKeys_allLevelParamsDefined f ps ty
  | .app g a | .lam g a _ | .forallE g a _ => by
    simp only [exprMapKeys, Expr.allLevelParamsDefined,
      cfkExprMapKeys_allLevelParamsDefined f ps g, cfkExprMapKeys_allLevelParamsDefined f ps a]
  | .letE t v b _ => by
    simp only [exprMapKeys, Expr.allLevelParamsDefined,
      cfkExprMapKeys_allLevelParamsDefined f ps t, cfkExprMapKeys_allLevelParamsDefined f ps v,
      cfkExprMapKeys_allLevelParamsDefined f ps b]
  | .proj _ _ s => cfkExprMapKeys_allLevelParamsDefined f ps s

/-- Exact postcondition predicate for `cfkTranslateToScratchGo` entries cached in `memo`. -/
@[expose] def CfkTransPred (lps : List LevelParam) (synthPw trustHash : Bool) (a : ConIxArena)
    (e : HExpr .anon) (_tag : UInt64) (id : ExprId) : Prop :=
  isSentinel32 id = false ∧
  ∃ E : Expr .anon,
    ExprDenotes a id E ∧ E.hasFvar = false ∧
    E.allLevelParamsDefined (List.range lps.length) = true ∧
    ((!synthPw && !trustHash) = true →
      e.toExpr.allLevelParamsDefined lps = true ∧
      ExprNoEmptyKeys e.toExpr ∧
      (NoLetE e.toExpr → E = cfkRenExpr lps e.toExpr))

private theorem cfkTransPred_mono_arena {lps : List LevelParam} {synthPw trustHash : Bool}
    {a₁ a₂ : ConIxArena} (hext : ArenaExt a₁ a₂)
    {e : HExpr .anon} {tag : UInt64} {id : ExprId}
    (h : CfkTransPred lps synthPw trustHash a₁ e tag id) :
    CfkTransPred lps synthPw trustHash a₂ e tag id :=
  let ⟨h1, E, hD, hfv, hLP, hT⟩ := h
  ⟨h1, E, hD.mono hext, hfv, hLP, hT⟩

private theorem cfkTransPred_mono_env {lps : List LevelParam} {synthPw trustHash : Bool}
    {a₁ a₂ : ConIxArena}
    (hext : ConIxEnvExt a₁.env a₂.env) (hclean₁ : ConIxEnvKeysClean a₁.env)
    (hsl : a₂.scratchLvls = a₁.scratchLvls) (hse : a₂.scratchExprs = a₁.scratchExprs)
    {e : HExpr .anon} {tag : UInt64} {id : ExprId}
    (h : CfkTransPred lps synthPw trustHash a₁ e tag id) :
    CfkTransPred lps synthPw trustHash a₂ e tag id := by
  obtain ⟨h1, E, hD, hfv, hLP, hT⟩ := h
  refine ⟨h1, exprMapKeys (ceMapKeyFrom a₁.env a₂.env) E,
    exprDenotes_of_envExt_from hext hclean₁ hsl hse hD,
    by rw [exprMapKeys_hasFvar]; exact hfv,
    by rw [cfkExprMapKeys_allLevelParamsDefined]; exact hLP,
    fun hst => ?_⟩
  obtain ⟨hlp, hne, heq⟩ := hT hst
  refine ⟨hlp, hne, fun hnl => ?_⟩
  have hE := heq hnl
  rw [hE] at hD ⊢
  exact (exprDenotes_of_envExt_from hext hclean₁ hsl hse hD).det
    (exprDenotes_of_envExt_noEmptyKeys hext hclean₁ hsl hse hD (cfkRenExpr_noEmptyKeys _ _ hne))

/-- O(1) `rfl` zero-fuel unfolding of `cfkTranslateToScratchGo` (bypasses Lean's `mkEqns` splitter). -/
theorem cfkTranslateToScratchGo_zero (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (e : HExpr .anon) (expectProp : Bool)
    (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId) (memo enm : HExprScratchMemo) :
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch 0
      e expectProp bvMask predMask a km nuc memo enm = (false, a, km, nuc, memo, enm, nullHandle) := rfl

/-- Memo tag computed by `cfkTranslateToScratchGo` for `(synthPw, expectProp, bvMask, predMask, e)`. -/
@[expose] def cfkTransMemoTag (synthPw expectProp : Bool) (bvMask predMask : UInt64) (e : HExpr .anon) : UInt64 :=
  if !synthPw then (0 : UInt64)
  else
    let effMask :=
      if Nat.beq (Ix.Kernel.hMetaBVarRaw e.metaW).toNat 0 then (0 : UInt64)
      else bvMask ^^^ (predMask * (0x9e3779b97f4a7c15 : UInt64))
    ((effMask <<< (1 : UInt64)) ||| (if expectProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63

/-- O(1) `rfl` per-constructor succ-fuel unfoldings of `cfkTranslateToScratchGo`
(keeps each branch tiny — zero 180-line goal blowup in `cfkTranslateToScratchGo_sound` or Section 6!). -/
theorem cfkTranslateToScratchGo_succ_fvar (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (i : Nat) (ty : HExpr .anon)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .fvar m h i ty
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else (false, a, km, nuc, memo, enm, nullHandle) := rfl

theorem cfkTranslateToScratchGo_succ_bvar (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (i : Nat)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .bvar m h i
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else if !Nat.blt i 0x100000000 then (false, a, km, nuc, memo, enm, nullHandle)
      else
        let (a1, id) := a.mkBVar (UInt32.ofNat i) arEpoch
        if isSentinel32 id then (false, a1, km, nuc, memo, enm, nullHandle)
        else (true, a1, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id) := rfl

theorem cfkTranslateToScratchGo_succ_sort (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (u : Level)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .sort m h u
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (a1, uid) := cfkInternScratchLevel a lps arEpoch u
        if isSentinel32 uid then (false, a1, km, nuc, memo, enm, nullHandle)
        else
          let (a2, id) := a1.mkSort uid arEpoch
          if isSentinel32 id then (false, a2, km, nuc, memo, enm, nullHandle)
          else (true, a2, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id) := rfl

/-- Helper wrapping the `const`/`proj` lookup-or-mirror step in `cfkTranslateToScratchGo`
parameterized by `fuelM` so `rcases` NEVER reduces `cfkMirrorConst ... 256`! -/
@[expose] def cfkLookupMirrorConst (ctx : FinalHEnv .anon) (taskLimit fuelM : Nat)
    (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (k : Key .anon) :
    Bool × ConIxArena × CfkKeyMap × ConstId × HExprScratchMemo × ConstId :=
  let hit := km.getRaw k
  if hit == cfkFailedCid32 then (false, a, km, nuc, enm, notFound32)
  else if hit != notFound32 then
    if cmetaKind (a.env.consts.meta0At hit) != ckindEmpty &&
       u32Lt (a.env.consts.declLimitAt hit) (UInt32.ofNat taskLimit) then
      (true, a, km, nuc, enm, hit)
    else (false, a, km, nuc, enm, notFound32)
  else
    let ⟨eb0, sl0, se0⟩ := a
    let (okM, env1, km', nuc', enm', cid') := cfkMirrorConst ctx taskLimit fuelM k eb0.get km nuc enm
    (okM, ⟨ConIxEnvBox.wrap env1, sl0, se0⟩, km', nuc', enm', cid')

theorem cfkTranslateToScratchGo_succ_const (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (k : Key .anon) (us : List Level)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .const m h k us
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (okC, a1, km1, nuc1, enm1, cid) := cfkLookupMirrorConst ctx taskLimit 256 a km nuc enm k
        if !okC then (false, a1, km1, nuc1, memo, enm1, nullHandle)
        else
          let (okU, a2, uIds) := cfkInternScratchLevels lps arEpoch us a1 (emptyU32 us.length)
          if !okU then (false, a2, km1, nuc1, memo, enm1, nullHandle)
          else
            let (a3, id) := a2.mkConst cid uIds arEpoch
            if isSentinel32 id then (false, a3, km1, nuc1, memo, enm1, nullHandle)
            else (true, a3, km1, nuc1, memo.insert e memoTag id memoEpoch trustHash, enm1, id) := rfl

theorem cfkTranslateToScratchGo_succ_app (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (f arg : HExpr .anon)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .app m h f arg
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (ok1, a1, km1, nuc1, m1, enm1, fid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel f expectProp bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let argExpProp := synthPw && appArgIsProofSlot a1 fid
          let (ok2, a2, km2, nuc2, m2, enm2, aid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel arg argExpProp bvMask predMask a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let (a3, id) := a2.mkApp fid aid arEpoch
            if isSentinel32 id then (false, a3, km2, nuc2, m2, enm2, nullHandle)
            else (true, a3, km2, nuc2, m2.insert e memoTag id memoEpoch trustHash, enm2, id) := rfl

theorem cfkTranslateToScratchGo_succ_lam (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64)
    (ty bd : HExpr .anon) (bm : BinderMeta)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .lam m h ty bd bm
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (ok1, a1, km1, nuc1, m1, enm1, tid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let (ok2, a2, km2, nuc2, m2, enm2, bid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel bd expectProp bvMask' predMask' a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let pw :=
              if !synthPw then cfkEncodePwCode lps bm.pw
              else if expectProp then pwCodeAlways
              else
                let spw := synthLamBodyPwCode a2 8 bid bvMask'
                if pwCodeValid spw then spw else pwCodeNever
            if !pwCodeValid pw || !pwCodeParamsBounded pw (UInt32.ofNat lps.length) then
              (false, a2, km2, nuc2, m2, enm2, nullHandle)
            else
              let (a3, id) := a2.mkLam tid bid pw arEpoch
              if isSentinel32 id then (false, a3, km2, nuc2, m2, enm2, nullHandle)
              else (true, a3, km2, nuc2, m2.insert e memoTag id memoEpoch trustHash, enm2, id) := rfl

theorem cfkTranslateToScratchGo_succ_forallE (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64)
    (ty bd : HExpr .anon) (bm : BinderMeta)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .forallE m h ty bd bm
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (ok1, a1, km1, nuc1, m1, enm1, tid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let (ok2, a2, km2, nuc2, m2, enm2, bid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel bd false bvMask' predMask' a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let pw :=
              if !synthPw then cfkEncodePwCode lps bm.pw
              else if isSynthPropType a2 bid predMask' then pwCodeAlways
              else pwCodeNever
            if !pwCodeValid pw || !pwCodeParamsBounded pw (UInt32.ofNat lps.length) then
              (false, a2, km2, nuc2, m2, enm2, nullHandle)
            else
              let (a3, id) := a2.mkForallE tid bid pw arEpoch
              if isSentinel32 id then (false, a3, km2, nuc2, m2, enm2, nullHandle)
              else (true, a3, km2, nuc2, m2.insert e memoTag id memoEpoch trustHash, enm2, id) := rfl

theorem cfkTranslateToScratchGo_succ_letE (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64)
    (ty vl bd : HExpr .anon) (lm : Ix.Kernel.LetMeta)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .letE m h ty vl bd lm
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (ok1, a1, km1, nuc1, m1, enm1, tid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          let (ok2, a2, km2, nuc2, m2, enm2, vid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel vl domIsProp bvMask predMask a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
            let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
            let (ok3, a3, km3, nuc3, m3, enm3, bid) :=
              cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel bd expectProp bvMask' predMask' a2 km2 nuc2 m2 enm2
            if !ok3 then (false, a3, km3, nuc3, m3, enm3, nullHandle)
            else
              let (a4, id) := a3.mkLetE tid vid bid arEpoch
              if isSentinel32 id then (false, a4, km3, nuc3, m3, enm3, nullHandle)
              else (true, a4, km3, nuc3, m3.insert e memoTag id memoEpoch trustHash, enm3, id) := rfl

theorem cfkTranslateToScratchGo_succ_natLit (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (n : Nat)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .lit m h (.natVal n)
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let (a1, id) := a.mkNatLit n arEpoch
        if isSentinel32 id then (false, a1, km, nuc, memo, enm, nullHandle)
        else (true, a1, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id) := rfl

theorem cfkTranslateToScratchGo_succ_strLit (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64) (s : String)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .lit m h (.strVal s)
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else
        let bs := s.toUTF8.data
        if !Nat.blt bs.size 0x100000000 then (false, a, km, nuc, memo, enm, nullHandle)
        else
          let (a1, id) := a.mkStrLit bs arEpoch
          if isSentinel32 id then (false, a1, km, nuc, memo, enm, nullHandle)
          else (true, a1, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id) := rfl

theorem cfkTranslateToScratchGo_succ_proj (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) (fuel : Nat) (m h : UInt64)
    (sn : Key .anon) (i : Nat) (sub : HExpr .anon)
    (expectProp : Bool) (bvMask predMask : UInt64) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId)
    (memo enm : HExprScratchMemo) :
    let e : HExpr .anon := .proj m h sn i sub
    let memoTag := cfkTransMemoTag synthPw expectProp bvMask predMask e
    cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch (fuel + 1)
      e expectProp bvMask predMask a km nuc memo enm =
      if memo.getRaw e memoTag memoEpoch trustHash != notFound32 then
        (true, a, km, nuc, memo, enm, memo.getRaw e memoTag memoEpoch trustHash)
      else if !Nat.blt i 0x100000000 then (false, a, km, nuc, memo, enm, nullHandle)
      else
        let (okC, a1, km1, nuc1, enm1, scid) := cfkLookupMirrorConst ctx taskLimit 256 a km nuc enm sn
        if !okC then (false, a1, km1, nuc1, memo, enm1, nullHandle)
        else
          let (ok1, a2, km2, nuc2, m1, enm2, sid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel sub false bvMask predMask a1 km1 nuc1 memo enm1
          if !ok1 then (false, a2, km2, nuc2, m1, enm2, nullHandle)
          else
            let (a3, id) := a2.mkProj scid (UInt32.ofNat i) sid arEpoch
            if isSentinel32 id then (false, a3, km2, nuc2, m1, enm2, nullHandle)
            else (true, a3, km2, nuc2, m1.insert e memoTag id memoEpoch trustHash, enm2, id) := rfl

private theorem cfkLookupMirrorConst_spec
    {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {taskLimit fuelM : Nat} {lps : List LevelParam} {synthPw trustHash : Bool} {memoEpoch : UInt32}
    (w0 : ConIxWorker) (nsVis : Bool) (hctx : CfkCtxSpec ctx envAt)
    (hCapPres : ∀ ce' : ConIxEnv, ConIxEnvKeysClean ce' →
      ce'.consts.isVisibleAt cidNatSucc w0.taskLimit = nsVis →
      CapsSound ce' envAt w0.taskLimit w0.taskCaps)
    {a : ConIxArena} {km : CfkKeyMap} {nuc : ConstId} {memo enm : HExprScratchMemo}
    (hinv : CfkMirrorInv ctx envAt a.env km nuc enm)
    (hw : WorkerInv envAt { w0 with arena := a })
    (hns : CfkNatSuccClosed ctx taskLimit a.env km nuc)
    (hvis : a.env.consts.isVisibleAt cidNatSucc w0.taskLimit = nsVis)
    (hm : HExprScratchMemoInv memo (CfkTransPred lps synthPw trustHash a) memoEpoch)
    (k : Key .anon) :
    let (okC, a1, km1, nuc1, enm1, cid) := cfkLookupMirrorConst ctx taskLimit fuelM a km nuc enm k
    CfkMirrorInv ctx envAt a1.env km1 nuc1 enm1 ∧
    CfkStepRel ctx taskLimit a.env km nuc a1.env km1 nuc1 ∧
    WorkerInv envAt { w0 with arena := a1 } ∧
    HExprScratchMemoInv memo (CfkTransPred lps synthPw trustHash a1) memoEpoch ∧
    (∀ x X, ExprDenotes a x X → ∃ X', ExprDenotes a1 x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
      (X.hasFvar = false → X'.hasFvar = false) ∧
      (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true)) ∧
    (okC = true → a1.env.keyOfCid cid = k ∧ ¬ isConIxEmptyKey k) := by
  unfold cfkLookupMirrorConst; dsimp only
  cases hfl : (km.getRaw k == cfkFailedCid32) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, fun _ X hX => ⟨X, hX, fun _ => rfl, id, id⟩, fun h => nomatch h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hnf : (km.getRaw k != notFound32) with
    | true =>
      simp only [↓reduceIte]
      have hneNF : km.getRaw k ≠ notFound32 := (bneU32_eq_true _ _).mp hnf
      have hneFl : km.getRaw k ≠ cfkFailedCid32 := (beqU32_eq_false _ _).mp hfl
      obtain ⟨hkEq, hkNE, _⟩ := hinv.kmSound k hneNF hneFl
      cases hvisC : (cmetaKind (a.env.consts.meta0At (km.getRaw k)) != ckindEmpty &&
          u32Lt (a.env.consts.declLimitAt (km.getRaw k)) (UInt32.ofNat taskLimit)) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, fun _ X hX => ⟨X, hX, fun _ => rfl, id, id⟩, fun _ => ⟨hkEq, hkNE⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, fun _ X hX => ⟨X, hX, fun _ => rfl, id, id⟩, fun h => nomatch h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases a with ⟨eb0, sl0, se0⟩
      dsimp only at hinv hw hns hvis hm ⊢
      have hM := cfkMirrorConst_spec (ceilLim := taskLimit) (fuel := fuelM) (k := k) hctx hinv
      dsimp only [ConIxArena.env] at hM
      rcases hMEq : cfkMirrorConst ctx taskLimit fuelM k eb0.get km nuc enm with ⟨okM, env1, km', nuc', enm', cid'⟩
      rw [hMEq] at hM; dsimp only at hM ⊢
      obtain ⟨hinv1, hstep1, hokM⟩ := hM
      let a1 : ConIxArena := ⟨ConIxEnvBox.wrap env1, sl0, se0⟩
      have ha1Env : a1.env = env1 := envBox_wrap_get env1
      have hnsEq := hstep1.natSuccNoNew hns
      have hcs1 : CapsSound env1 envAt w0.taskLimit w0.taskCaps :=
        hCapPres env1 hinv1.keysClean ((hnsEq w0.taskLimit).trans hvis)
      have hw1 : WorkerInv envAt { w0 with arena := a1 } :=
        workerInv_of_conIxEnvExt (w := { w0 with arena := ⟨eb0, sl0, se0⟩ }) (ce₂ := env1)
          hw hinv1.envInv hinv1.fastSim hstep1.envExt
          hinv.keysClean hinv.emptyMeta0 hinv1.keysClean hinv1.globalInj
          hctx.storeNoEmpty hnsEq hcs1
      have hstep1A : CfkStepRel ctx taskLimit (⟨eb0, sl0, se0⟩ : ConIxArena).env km nuc a1.env km' nuc' :=
        ha1Env.symm ▸ hstep1
      refine ⟨ha1Env.symm ▸ hinv1, hstep1A, hw1,
              hExprScratchMemoInv_mono hm (fun _ _ _ hp => cfkTransPred_mono_env hstep1A.envExt hinv.keysClean rfl rfl hp),
              fun x X hX =>
                ⟨exprMapKeys (ceMapKeyFrom (⟨eb0, sl0, se0⟩ : ConIxArena).env a1.env) X,
                 exprDenotes_of_envExt_from hstep1A.envExt hinv.keysClean rfl rfl hX,
                 fun hne => (exprDenotes_of_envExt_from hstep1A.envExt hinv.keysClean rfl rfl hX).det
                   (exprDenotes_of_envExt_noEmptyKeys hstep1A.envExt hinv.keysClean rfl rfl hX hne),
                 fun hfv => by rw [exprMapKeys_hasFvar]; exact hfv,
                 fun hlp => by rw [cfkExprMapKeys_allLevelParamsDefined]; exact hlp⟩,
              fun hok => let ⟨_, _, h1, h2⟩ := hokM hok; ⟨by rw [ha1Env]; exact h1, h2⟩⟩

/-- Soundness of `cfkTranslateToScratchGo`: preserves `CfkMirrorInv`, `CfkStepRel`, `WorkerInv`,
`HExprScratchMemoInv`, `HExprScratchMemoBounded`, and produces a valid `fvar`-free denoted scratch
`ExprId` with all level parameters strictly in `List.range lps.length` (and exact `cfkRenExpr lps e.toExpr`
when `synthPw = false ∧ trustHash = false`). -/
theorem cfkTranslateToScratchGo_sound
    {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {taskLimit : Nat} {lps : List LevelParam} {synthPw trustHash : Bool} {arEpoch memoEpoch : UInt32}
    (w0 : ConIxWorker) (nsVis : Bool)
    (hctx : CfkCtxSpec ctx envAt)
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true)
    (hCapPres : ∀ ce' : ConIxEnv, ConIxEnvKeysClean ce' →
      ce'.consts.isVisibleAt cidNatSucc w0.taskLimit = nsVis →
      CapsSound ce' envAt w0.taskLimit w0.taskCaps) :
    ∀ (fuel : Nat) (e : HExpr .anon) (expectProp : Bool) (bvMask predMask : UInt64)
      (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId) (memo enm : HExprScratchMemo),
      CfkMirrorInv ctx envAt a.env km nuc enm →
      WorkerInv envAt { w0 with arena := a } →
      CfkNatSuccClosed ctx taskLimit a.env km nuc →
      a.env.consts.isVisibleAt cidNatSucc w0.taskLimit = nsVis →
      HExprScratchMemoInv memo (CfkTransPred lps synthPw trustHash a) memoEpoch →
      HExprScratchMemoBounded memo memoEpoch →
      let (ok, a', km', nuc', memo', enm', id) :=
        cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
          e expectProp bvMask predMask a km nuc memo enm
      CfkMirrorInv ctx envAt a'.env km' nuc' enm' ∧
      CfkStepRel ctx taskLimit a.env km nuc a'.env km' nuc' ∧
      WorkerInv envAt { w0 with arena := a' } ∧
      HExprScratchMemoInv memo' (CfkTransPred lps synthPw trustHash a') memoEpoch ∧
      HExprScratchMemoBounded memo' memoEpoch ∧
      (∀ (x : ExprId) (X : Expr .anon),
        ExprDenotes a x X →
        ∃ X', ExprDenotes a' x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
          (X.hasFvar = false → X'.hasFvar = false) ∧
          (X.allLevelParamsDefined (List.range lps.length) = true →
            X'.allLevelParamsDefined (List.range lps.length) = true)) ∧
      (ok = true → CfkTransPred lps synthPw trustHash a' e (0 : UInt64) id) := by
  have hPreserveArena : ∀ {a₁ a₂ : ConIxArena}, ArenaExt a₁ a₂ →
      ∀ (x : ExprId) (X : Expr .anon), ExprDenotes a₁ x X →
        ∃ X', ExprDenotes a₂ x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
          (X.hasFvar = false → X'.hasFvar = false) ∧
          (X.allLevelParamsDefined (List.range lps.length) = true →
            X'.allLevelParamsDefined (List.range lps.length) = true) :=
    fun hext x X hX => ⟨X, hX.mono hext, fun _ => rfl, id, id⟩
  have hPreserveEnv : ∀ {a₁ a₂ : ConIxArena},
      ConIxEnvExt a₁.env a₂.env → ConIxEnvKeysClean a₁.env →
      a₂.scratchLvls = a₁.scratchLvls → a₂.scratchExprs = a₁.scratchExprs →
      ∀ (x : ExprId) (X : Expr .anon), ExprDenotes a₁ x X →
        ∃ X', ExprDenotes a₂ x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
          (X.hasFvar = false → X'.hasFvar = false) ∧
          (X.allLevelParamsDefined (List.range lps.length) = true →
            X'.allLevelParamsDefined (List.range lps.length) = true) :=
    fun {a₁ a₂} hext hcl hsl hse x X hX =>
      ⟨exprMapKeys (ceMapKeyFrom a₁.env a₂.env) X,
       exprDenotes_of_envExt_from hext hcl hsl hse hX,
       fun hne => (exprDenotes_of_envExt_from hext hcl hsl hse hX).det
         (exprDenotes_of_envExt_noEmptyKeys hext hcl hsl hse hX hne),
       fun hfv => by rw [exprMapKeys_hasFvar]; exact hfv,
       fun hlp => by rw [cfkExprMapKeys_allLevelParamsDefined]; exact hlp⟩
  have hPreserveTrans : ∀ {a₁ a₂ a₃ : ConIxArena},
      (∀ x X, ExprDenotes a₁ x X → ∃ X', ExprDenotes a₂ x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
        (X.hasFvar = false → X'.hasFvar = false) ∧
        (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true)) →
      (∀ x X, ExprDenotes a₂ x X → ∃ X', ExprDenotes a₃ x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
        (X.hasFvar = false → X'.hasFvar = false) ∧
        (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true)) →
      ∀ x X, ExprDenotes a₁ x X → ∃ X', ExprDenotes a₃ x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
        (X.hasFvar = false → X'.hasFvar = false) ∧
        (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true) :=
    fun h12 h23 x X hX => by
      obtain ⟨X1, hX1, hne1, hfv1, hlp1⟩ := h12 x X hX
      obtain ⟨X2, hX2, hne2, hfv2, hlp2⟩ := h23 x X1 hX1
      exact ⟨X2, hX2, fun hne => by have h := hne1 hne; subst h; exact hne2 hne,
        fun hfv => hfv2 (hfv1 hfv), fun hlp => hlp2 (hlp1 hlp)⟩
  have hFinish : ∀ {a a' : ConIxArena} {km km' : CfkKeyMap} {nuc nuc' : ConstId}
      {memo enm' : HExprScratchMemo} {e : HExpr .anon} {memoTag : UInt64} {id : ExprId},
      CfkMirrorInv ctx envAt a'.env km' nuc' enm' →
      CfkStepRel ctx taskLimit a.env km nuc a'.env km' nuc' →
      WorkerInv envAt { w0 with arena := a' } →
      HExprScratchMemoInv memo (CfkTransPred lps synthPw trustHash a') memoEpoch →
      HExprScratchMemoBounded memo memoEpoch →
      (∀ x X, ExprDenotes a x X → ∃ X', ExprDenotes a' x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
        (X.hasFvar = false → X'.hasFvar = false) ∧
        (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true)) →
      (isSentinel32 id = false → CfkTransPred lps synthPw trustHash a' e (0 : UInt64) id) →
      let res :=
        if isSentinel32 id = true then (false, a', km', nuc', memo, enm', nullHandle)
        else (true, a', km', nuc', memo.insert e memoTag id memoEpoch trustHash, enm', id)
      CfkMirrorInv ctx envAt res.2.1.env res.2.2.1 res.2.2.2.1 res.2.2.2.2.2.1 ∧
      CfkStepRel ctx taskLimit a.env km nuc res.2.1.env res.2.2.1 res.2.2.2.1 ∧
      WorkerInv envAt { w0 with arena := res.2.1 } ∧
      HExprScratchMemoInv res.2.2.2.2.1 (CfkTransPred lps synthPw trustHash res.2.1) memoEpoch ∧
      HExprScratchMemoBounded res.2.2.2.2.1 memoEpoch ∧
      (∀ x X, ExprDenotes a x X → ∃ X', ExprDenotes res.2.1 x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
        (X.hasFvar = false → X'.hasFvar = false) ∧
        (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true)) ∧
      (res.1 = true → CfkTransPred lps synthPw trustHash res.2.1 e (0 : UInt64) res.2.2.2.2.2.2) := by
    intro a a' km km' nuc nuc' memo enm' e memoTag id hinv' hstep' hw' hm' hmb' hpres hok
    cases hs : isSentinel32 id with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hinv', hstep', hw', hm', hmb', hpres, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hneNF : id ≠ notFound32 := fun h => by rw [h] at hs; exact absurd hs (by decide)
      have hp := hok hs
      exact ⟨hinv', hstep', hw',
             hExprScratchMemo_insert_inv hm' e memoTag id trustHash hneNF hp,
             hExprScratchMemo_insert_bounded hmb' e memoTag id trustHash,
             hpres, fun _ => hp⟩
  intro fuel
  induction fuel with
  | zero =>
    intro e _ _ _ a km nuc memo enm hinv hw _ _ hm hmb
    rw [cfkTranslateToScratchGo_zero]; dsimp only
    exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, hmb, hPreserveArena (ArenaExt.refl _), fun h => Bool.noConfusion h⟩
  | succ fuel ih =>
    intro e expectProp bvMask predMask a km nuc memo enm hinv hw hns hvis hm hmb
    have hHitBranch : ∀ {e0 : HExpr .anon} {mt : UInt64},
        (memo.getRaw e0 mt memoEpoch trustHash != notFound32) = true →
        CfkMirrorInv ctx envAt a.env km nuc enm ∧
        CfkStepRel ctx taskLimit a.env km nuc a.env km nuc ∧
        WorkerInv envAt { w0 with arena := a } ∧
        HExprScratchMemoInv memo (CfkTransPred lps synthPw trustHash a) memoEpoch ∧
        HExprScratchMemoBounded memo memoEpoch ∧
        (∀ x X, ExprDenotes a x X → ∃ X', ExprDenotes a x X' ∧ (ExprNoEmptyKeys X → X' = X) ∧
          (X.hasFvar = false → X'.hasFvar = false) ∧
          (X.allLevelParamsDefined (List.range lps.length) = true → X'.allLevelParamsDefined (List.range lps.length) = true)) ∧
        (True → CfkTransPred lps synthPw trustHash a e0 (0 : UInt64) (memo.getRaw e0 mt memoEpoch trustHash)) := by
      intro e0 mt hHit
      have hne : memo.getRaw e0 mt memoEpoch trustHash ≠ notFound32 := (bneU32_eq_true _ _).mp hHit
      obtain ⟨k, hkEq, hPk⟩ := hExprScratchMemo_getRaw_sound hm e0 mt trustHash hne
      obtain ⟨hns0, E, hD, hfv, hLP, hT⟩ := hPk
      refine ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, hmb, hPreserveArena (ArenaExt.refl _), fun _ =>
        ⟨hns0, E, hD, hfv, hLP, fun hst => ?_⟩⟩
      have htrF : trustHash = false := by cases trustHash with | false => rfl | true => simp at hst
      rw [← hkEq htrF]; exact hT hst
    cases e with
    | fvar m h i ty =>
      rw [cfkTranslateToScratchGo_succ_fvar]; dsimp only
      cases hHit : (memo.getRaw (.fvar m h i ty) (cfkTransMemoTag synthPw expectProp bvMask predMask (.fvar m h i ty)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, hmb, hPreserveArena (ArenaExt.refl _), False.elim⟩
    | bvar m h i =>
      rw [cfkTranslateToScratchGo_succ_bvar]; dsimp only
      cases hHit : (memo.getRaw (.bvar m h i) (cfkTransMemoTag synthPw expectProp bvMask predMask (.bvar m h i)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hiB : !Nat.blt i 0x100000000 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, hmb, hPreserveArena (ArenaExt.refl _), fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hiLt : i < 2 ^ 32 := by
            cases hb : Nat.blt i 0x100000000 with
            | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hiB; exact Bool.noConfusion hiB
          have hmk := mkBVar_spec a (UInt32.ofNat i) arEpoch hw.arenaInv
          rcases hmkEq : a.mkBVar (UInt32.ofNat i) arEpoch with ⟨a1, id⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          obtain ⟨hext1, hi1, hden1⟩ := hmk
          have heqE : a1.env = a.env := hext1.env_eq_get
          exact hFinish (enm' := enm) (heqE ▸ hinv) (heqE ▸ CfkStepRel.refl _ _ _ _ _) (hw.withArena hext1 hi1)
            (hExprScratchMemoInv_mono hm (fun _ _ _ hp => cfkTransPred_mono_arena hext1 hp)) hmb
            (hPreserveArena hext1) (fun hns =>
              ⟨hns, .bvar (UInt32.ofNat i).toNat, hden1 hns, rfl, rfl,
               fun _ => ⟨rfl, trivial, fun _ => by simp only [HExpr.toExpr, cfkRenExpr, Expr.instantiateLevelParams, u32_ofNat_toNat hiLt]⟩⟩)
    | sort m h u =>
      rw [cfkTranslateToScratchGo_succ_sort]; dsimp only
      cases hHit : (memo.getRaw (.sort m h u) (cfkTransMemoTag synthPw expectProp bvMask predMask (.sort m h u)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hl := cfkInternScratchLevel_spec arEpoch hw.arenaInv hlt hnd u
        rcases hlEq : cfkInternScratchLevel a lps arEpoch u with ⟨a1, uid⟩
        rw [hlEq] at hl; dsimp only at hl ⊢
        obtain ⟨hext1, hi1, hlOk⟩ := hl
        have heq1 : a1.env = a.env := hext1.env_eq_get
        have hw1 := hw.withArena hext1 hi1
        cases hs1 : isSentinel32 uid with
        | true =>
          simp only [↓reduceIte]
          exact ⟨heq1 ▸ hinv, heq1 ▸ CfkStepRel.refl _ _ _ _ _, hw1,
                 hExprScratchMemoInv_mono hm (fun _ _ _ hp => cfkTransPred_mono_arena hext1 hp),
                 hmb, hPreserveArena hext1, fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨huDef, huDen⟩ := hlOk hs1
          have hmk := mkSort_spec a1 uid arEpoch hi1 huDen
          rcases hmkEq : a1.mkSort uid arEpoch with ⟨a2, id⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          obtain ⟨hext2, hi2, hden2⟩ := hmk
          have hext12 := hext1.trans hext2
          have heq2 : a2.env = a.env := hext12.env_eq_get
          exact hFinish (heq2 ▸ hinv) (heq2 ▸ CfkStepRel.refl _ _ _ _ _) (hw.withArena hext12 hi2)
            (hExprScratchMemoInv_mono hm (fun _ _ _ hp => cfkTransPred_mono_arena hext12 hp)) hmb
            (hPreserveArena hext12) (fun hns =>
              ⟨hns, .sort (cfkRenLvl lps u), hden2 hns, rfl, cfkRenLvl_allParamsDefined hnd u huDef,
               fun _ => ⟨huDef, trivial, fun _ => rfl⟩⟩)
    | const m h k us =>
      rw [cfkTranslateToScratchGo_succ_const]; dsimp only
      cases hHit : (memo.getRaw (.const m h k us) (cfkTransMemoTag synthPw expectProp bvMask predMask (.const m h k us)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hMirrorStep := cfkLookupMirrorConst_spec (fuelM := 256) w0 nsVis hctx hCapPres hinv hw hns hvis hm k
        rcases hrC : cfkLookupMirrorConst ctx taskLimit 256 a km nuc enm k with ⟨okC, a1, km1, nuc1, enm1, cid⟩
        rw [hrC] at hMirrorStep; dsimp only at hMirrorStep ⊢
        obtain ⟨hinv1, hstep1, hw1, hm1, hpres1, hokC⟩ := hMirrorStep
        cases okC with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv1, hstep1, hw1, hm1, hmb, hpres1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hKey1, hNE1⟩ := hokC rfl
          have hU := cfkInternScratchLevels_spec arEpoch hlt hnd us a1 (emptyU32 us.length) [] hw1.arenaInv
            (by simp [emptyU32]) (fun _ hi => nomatch hi)
          rcases hUEq : cfkInternScratchLevels lps arEpoch us a1 (emptyU32 us.length) with ⟨okU, a2, uIds⟩
          rw [hUEq] at hU; dsimp only at hU ⊢
          obtain ⟨hext2, hi2, hokU⟩ := hU
          have heq2 : a2.env = a1.env := hext2.env_eq_get
          have hw2 := hw1.withArena hext2 hi2
          have hm2 := hExprScratchMemoInv_mono hm1 (fun _ _ _ hp => cfkTransPred_mono_arena hext2 hp)
          have hpres12 := hPreserveTrans hpres1 (hPreserveArena hext2)
          cases okU with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨heq2 ▸ hinv1, heq2 ▸ hstep1, hw2, hm2, hmb, hpres12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨huDefs, huSz0, huDens⟩ := hokU rfl
            have huSz : uIds.size = us.length := by simpa using huSz0
            have hmk := mkConst_spec a2 cid uIds arEpoch (Ls := us.map (cfkRenLvl lps)) hi2
              (by simp [huSz]) (fun i hii => by simpa using huDens i (by simpa using hii))
            rcases hmkEq : a2.mkConst cid uIds arEpoch with ⟨a3, id⟩
            rw [hmkEq] at hmk; dsimp only at hmk ⊢
            obtain ⟨hext3, hi3, hden3⟩ := hmk
            have heq3 : a3.env = a1.env := hext3.env_eq_get.trans heq2
            have hw3 := hw2.withArena hext3 hi3
            have hm3 := hExprScratchMemoInv_mono hm2 (fun _ _ _ hp => cfkTransPred_mono_arena hext3 hp)
            have hpres13 := hPreserveTrans hpres12 (hPreserveArena hext3)
            exact hFinish (heq3 ▸ hinv1) (heq3 ▸ hstep1) hw3 hm3 hmb hpres13 (fun hns =>
              ⟨hns, .const (a2.env.keyOfCid cid) (us.map (cfkRenLvl lps)), hden3 hns, rfl,
               by
                 simp only [Expr.allLevelParamsDefined, List.all_eq_true]
                 intro u hu; obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
                 exact cfkRenLvl_allParamsDefined hnd u0 (huDefs u0 hu0),
               fun _ => ⟨by simp only [HExpr.toExpr, Expr.allLevelParamsDefined, List.all_eq_true]; exact huDefs,
                 hNE1, fun _ => by simp only [HExpr.toExpr, cfkRenExpr, Expr.instantiateLevelParams, heq2, hKey1]; rfl⟩⟩)
    | app m h f arg =>
      rw [cfkTranslateToScratchGo_succ_app]; dsimp only
      cases hHit : (memo.getRaw (.app m h f arg) (cfkTransMemoTag synthPw expectProp bvMask predMask (.app m h f arg)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := ih f expectProp bvMask predMask a km nuc memo enm hinv hw hns hvis hm hmb
        rcases hr1 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
            f expectProp bvMask predMask a km nuc memo enm with ⟨ok1, a1, km1, nuc1, m1, enm1, fid⟩
        rw [hr1] at h1; dsimp only at h1 ⊢
        obtain ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, hok1⟩ := h1
        cases ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hfPred := hok1 rfl
          have hns1 := hstep1.preserves_natSuccClosed hns
          have hvis1 := (hstep1.natSuccNoNew hns w0.taskLimit).trans hvis
          have h2 := ih arg (synthPw && appArgIsProofSlot a1 fid) bvMask predMask a1 km1 nuc1 m1 enm1 hinv1 hw1 hns1 hvis1 hm1 hmb1
          rcases hr2 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
              arg (synthPw && appArgIsProofSlot a1 fid) bvMask predMask a1 km1 nuc1 m1 enm1 with ⟨ok2, a2, km2, nuc2, m2, enm2, aid⟩
          rw [hr2] at h2; dsimp only at h2 ⊢
          obtain ⟨hinv2, hstep2, hw2, hm2, hmb2, hpres2, hok2⟩ := h2
          have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
          have hpres12 := hPreserveTrans hpres1 hpres2
          cases ok2 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have haPred := hok2 rfl
            obtain ⟨_, F0, hF0, hFfv0, hFLP0, hFT0⟩ := hfPred
            obtain ⟨F, hFD, hFne, hFfvF, hFLPF⟩ := hpres2 fid F0 hF0
            obtain ⟨_, A, hAD, hAfv, hALP, hAT⟩ := haPred
            have hmk := mkApp_spec a2 fid aid arEpoch hw2.arenaInv hFD hAD
            rcases hmkEq : a2.mkApp fid aid arEpoch with ⟨a3, id⟩
            rw [hmkEq] at hmk; dsimp only at hmk ⊢
            obtain ⟨hext3, hi3, hden3⟩ := hmk
            have heq3 : a3.env = a2.env := hext3.env_eq_get
            exact hFinish (heq3 ▸ hinv2) (heq3 ▸ hstep12) (hw2.withArena hext3 hi3)
              (hExprScratchMemoInv_mono hm2 (fun _ _ _ hp => cfkTransPred_mono_arena hext3 hp)) hmb2
              (hPreserveTrans hpres12 (hPreserveArena hext3)) (fun hns =>
                ⟨hns, .app F A, hden3 hns,
                 by simp only [Expr.hasFvar, hFfvF hFfv0, hAfv, Bool.or_self],
                 by simp only [Expr.allLevelParamsDefined, hFLPF hFLP0, hALP, Bool.and_self],
                 fun hT =>
                   let ⟨h1, h2, h3⟩ := hFT0 hT; let ⟨h4, h5, h6⟩ := hAT hT
                   ⟨by simp only [HExpr.toExpr, Expr.allLevelParamsDefined, h1, h4, Bool.and_self], ⟨h2, h5⟩,
                    fun ⟨hnlF, hnlA⟩ => by
                      have hF0Eq := h3 hnlF
                      have hFEq : F = cfkRenExpr lps f.toExpr := (hFne (hF0Eq ▸ cfkRenExpr_noEmptyKeys _ _ h2)).trans hF0Eq
                      rw [hFEq, h6 hnlA]; rfl⟩⟩)
    | lam m h ty bd bm =>
      rw [cfkTranslateToScratchGo_succ_lam]; dsimp only
      cases hHit : (memo.getRaw (.lam m h ty bd bm) (cfkTransMemoTag synthPw expectProp bvMask predMask (.lam m h ty bd bm)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := ih ty false bvMask predMask a km nuc memo enm hinv hw hns hvis hm hmb
        rcases hr1 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
            ty false bvMask predMask a km nuc memo enm with ⟨ok1, a1, km1, nuc1, m1, enm1, tid⟩
        rw [hr1] at h1; dsimp only at h1 ⊢
        obtain ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, hok1⟩ := h1
        cases ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have htPred := hok1 rfl
          let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if (synthPw && isSynthPropType a1 tid predMask) = true then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let predMask' := ((predMask <<< (1 : UInt64)) ||| (if (synthPw && isPredTypeArena a1 32 tid) = true then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          have hns1 := hstep1.preserves_natSuccClosed hns
          have hvis1 := (hstep1.natSuccNoNew hns w0.taskLimit).trans hvis
          have h2 := ih bd expectProp bvMask' predMask' a1 km1 nuc1 m1 enm1 hinv1 hw1 hns1 hvis1 hm1 hmb1
          rcases hr2 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
              bd expectProp bvMask' predMask' a1 km1 nuc1 m1 enm1 with ⟨ok2, a2, km2, nuc2, m2, enm2, bid⟩
          rw [hr2] at h2; dsimp only at h2 ⊢
          obtain ⟨hinv2, hstep2, hw2, hm2, hmb2, hpres2, hok2⟩ := h2
          have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
          have hpres12 := hPreserveTrans hpres1 hpres2
          cases ok2 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hbPred := hok2 rfl
            let pw : UInt32 :=
              if (!synthPw) = true then cfkEncodePwCode lps bm.pw
              else if expectProp = true then pwCodeAlways
              else
                let spw := synthLamBodyPwCode a2 8 bid bvMask'
                if pwCodeValid spw = true then spw else pwCodeNever
            cases hpwBad : (!pwCodeValid pw || !pwCodeParamsBounded pw (UInt32.ofNat lps.length)) with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hpvB, hpbB⟩ := Bool.or_eq_false_iff.mp hpwBad
              have hpv : pwCodeValid pw = true := by cases hb : pwCodeValid pw <;> simp [hb] at hpvB ⊢
              have hpb : pwCodeParamsBounded pw (UInt32.ofNat lps.length) = true := by
                cases hb : pwCodeParamsBounded pw (UInt32.ofNat lps.length) <;> simp [hb] at hpbB ⊢
              have hpwLt256 : pw.toNat < 256 := by
                have h251 : (251 : UInt32).toNat = 251 := by decide
                have := (u32Lt_eq_true _ _).mp (Bool.and_eq_true_iff.mp hpv).2; omega
              have hpwDefR : (decodePwCode8 pw).paramsDefined (List.range lps.length) = true := by
                have h0 := pwCodeParamsBounded_spec hpv hpb
                rwa [u32_and_0xff hpwLt256, u32_ofNat_toNat hlt] at h0
              obtain ⟨_, T0, hT0, hTfv0, hTLP0, hTT0⟩ := htPred
              obtain ⟨T, hTD, hTne, hTfvF, hTLPF⟩ := hpres2 tid T0 hT0
              obtain ⟨_, B, hBD, hBfv, hBLP, hBT⟩ := hbPred
              have hmk := mkLam_spec a2 tid bid pw arEpoch hw2.arenaInv hTD hBD hpwLt256
              rcases hmkEq : a2.mkLam tid bid pw arEpoch with ⟨a3, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨hext3, hi3, hden3⟩ := hmk
              have heq3 : a3.env = a2.env := hext3.env_eq_get
              exact hFinish (heq3 ▸ hinv2) (heq3 ▸ hstep12) (hw2.withArena hext3 hi3)
                (hExprScratchMemoInv_mono hm2 (fun _ _ _ hp => cfkTransPred_mono_arena hext3 hp)) hmb2
                (hPreserveTrans hpres12 (hPreserveArena hext3)) (fun hns =>
                  ⟨hns, .lam T B { pw := decodePwCode8 pw }, hden3 hns,
                   by simp only [Expr.hasFvar, hTfvF hTfv0, hBfv, Bool.or_self],
                   by simp only [Expr.allLevelParamsDefined, hTLPF hTLP0, hBLP, hpwDefR, Bool.and_self],
                   fun hT => by
                     have hsF : synthPw = false := by cases synthPw <;> simp at hT ⊢
                     have hpwEq : pw = cfkEncodePwCode lps bm.pw := by dsimp only [pw]; simp only [hsF, Bool.not_false, ↓reduceIte]
                     have hpvE : pwCodeValid (cfkEncodePwCode lps bm.pw) = true := hpwEq ▸ hpv
                     have hpwDef := cfkEncodePwCode_paramsDefined hlt hnd hpvE
                     have hpwSub := cfkEncodePwCode_eq_substPW hlt hnd hpvE
                     rw [← hpwEq, u32_and_0xff hpwLt256] at hpwSub
                     obtain ⟨h1, h2, h3⟩ := hTT0 hT; obtain ⟨h4, h5, h6⟩ := hBT hT
                     refine ⟨by simp only [HExpr.toExpr, Expr.allLevelParamsDefined, h1, h4, hpwDef, Bool.and_self], ⟨h2, h5⟩,
                       fun ⟨hnlT, hnlB⟩ => ?_⟩
                     have hT0Eq := h3 hnlT
                     have hTEq : T = cfkRenExpr lps ty.toExpr := (hTne (hT0Eq ▸ cfkRenExpr_noEmptyKeys _ _ h2)).trans hT0Eq
                     have hbm : ({ pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } : BinderMeta) =
                         { bm with pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } :=
                       congrArg (BinderMeta.mk _) (Subsingleton.elim _ _)
                     rw [hTEq, h6 hnlB, hpwSub, hbm]; rfl⟩)
    | forallE m h ty bd bm =>
      rw [cfkTranslateToScratchGo_succ_forallE]; dsimp only
      cases hHit : (memo.getRaw (.forallE m h ty bd bm) (cfkTransMemoTag synthPw expectProp bvMask predMask (.forallE m h ty bd bm)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := ih ty false bvMask predMask a km nuc memo enm hinv hw hns hvis hm hmb
        rcases hr1 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
            ty false bvMask predMask a km nuc memo enm with ⟨ok1, a1, km1, nuc1, m1, enm1, tid⟩
        rw [hr1] at h1; dsimp only at h1 ⊢
        obtain ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, hok1⟩ := h1
        cases ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have htPred := hok1 rfl
          let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if (synthPw && isSynthPropType a1 tid predMask) = true then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let predMask' := ((predMask <<< (1 : UInt64)) ||| (if (synthPw && isPredTypeArena a1 32 tid) = true then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          have hns1 := hstep1.preserves_natSuccClosed hns
          have hvis1 := (hstep1.natSuccNoNew hns w0.taskLimit).trans hvis
          have h2 := ih bd false bvMask' predMask' a1 km1 nuc1 m1 enm1 hinv1 hw1 hns1 hvis1 hm1 hmb1
          rcases hr2 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
              bd false bvMask' predMask' a1 km1 nuc1 m1 enm1 with ⟨ok2, a2, km2, nuc2, m2, enm2, bid⟩
          rw [hr2] at h2; dsimp only at h2 ⊢
          obtain ⟨hinv2, hstep2, hw2, hm2, hmb2, hpres2, hok2⟩ := h2
          have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
          have hpres12 := hPreserveTrans hpres1 hpres2
          cases ok2 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hbPred := hok2 rfl
            let pw : UInt32 :=
              if (!synthPw) = true then cfkEncodePwCode lps bm.pw
              else if isSynthPropType a2 bid predMask' = true then pwCodeAlways
              else pwCodeNever
            cases hpwBad : (!pwCodeValid pw || !pwCodeParamsBounded pw (UInt32.ofNat lps.length)) with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hpvB, hpbB⟩ := Bool.or_eq_false_iff.mp hpwBad
              have hpv : pwCodeValid pw = true := by cases hb : pwCodeValid pw <;> simp [hb] at hpvB ⊢
              have hpb : pwCodeParamsBounded pw (UInt32.ofNat lps.length) = true := by
                cases hb : pwCodeParamsBounded pw (UInt32.ofNat lps.length) <;> simp [hb] at hpbB ⊢
              have hpwLt256 : pw.toNat < 256 := by
                have h251 : (251 : UInt32).toNat = 251 := by decide
                have := (u32Lt_eq_true _ _).mp (Bool.and_eq_true_iff.mp hpv).2; omega
              have hpwDefR : (decodePwCode8 pw).paramsDefined (List.range lps.length) = true := by
                have h0 := pwCodeParamsBounded_spec hpv hpb
                rwa [u32_and_0xff hpwLt256, u32_ofNat_toNat hlt] at h0
              obtain ⟨_, T0, hT0, hTfv0, hTLP0, hTT0⟩ := htPred
              obtain ⟨T, hTD, hTne, hTfvF, hTLPF⟩ := hpres2 tid T0 hT0
              obtain ⟨_, B, hBD, hBfv, hBLP, hBT⟩ := hbPred
              have hmk := mkForallE_spec a2 tid bid pw arEpoch hw2.arenaInv hTD hBD hpwLt256
              rcases hmkEq : a2.mkForallE tid bid pw arEpoch with ⟨a3, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨hext3, hi3, hden3⟩ := hmk
              have heq3 : a3.env = a2.env := hext3.env_eq_get
              exact hFinish (heq3 ▸ hinv2) (heq3 ▸ hstep12) (hw2.withArena hext3 hi3)
                (hExprScratchMemoInv_mono hm2 (fun _ _ _ hp => cfkTransPred_mono_arena hext3 hp)) hmb2
                (hPreserveTrans hpres12 (hPreserveArena hext3)) (fun hns =>
                  ⟨hns, .forallE T B { pw := decodePwCode8 pw }, hden3 hns,
                   by simp only [Expr.hasFvar, hTfvF hTfv0, hBfv, Bool.or_self],
                   by simp only [Expr.allLevelParamsDefined, hTLPF hTLP0, hBLP, hpwDefR, Bool.and_self],
                   fun hT => by
                     have hsF : synthPw = false := by cases synthPw <;> simp at hT ⊢
                     have hpwEq : pw = cfkEncodePwCode lps bm.pw := by dsimp only [pw]; simp only [hsF, Bool.not_false, ↓reduceIte]
                     have hpvE : pwCodeValid (cfkEncodePwCode lps bm.pw) = true := hpwEq ▸ hpv
                     have hpwDef := cfkEncodePwCode_paramsDefined hlt hnd hpvE
                     have hpwSub := cfkEncodePwCode_eq_substPW hlt hnd hpvE
                     rw [← hpwEq, u32_and_0xff hpwLt256] at hpwSub
                     obtain ⟨h1, h2, h3⟩ := hTT0 hT; obtain ⟨h4, h5, h6⟩ := hBT hT
                     refine ⟨by simp only [HExpr.toExpr, Expr.allLevelParamsDefined, h1, h4, hpwDef, Bool.and_self], ⟨h2, h5⟩,
                       fun ⟨hnlT, hnlB⟩ => ?_⟩
                     have hT0Eq := h3 hnlT
                     have hTEq : T = cfkRenExpr lps ty.toExpr := (hTne (hT0Eq ▸ cfkRenExpr_noEmptyKeys _ _ h2)).trans hT0Eq
                     have hbm : ({ pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } : BinderMeta) =
                         { bm with pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } :=
                       congrArg (BinderMeta.mk _) (Subsingleton.elim _ _)
                     rw [hTEq, h6 hnlB, hpwSub, hbm]; rfl⟩)
    | letE m h ty vl bd lm =>
      rw [cfkTranslateToScratchGo_succ_letE]; dsimp only
      cases hHit : (memo.getRaw (.letE m h ty vl bd lm) (cfkTransMemoTag synthPw expectProp bvMask predMask (.letE m h ty vl bd lm)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := ih ty false bvMask predMask a km nuc memo enm hinv hw hns hvis hm hmb
        rcases hr1 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
            ty false bvMask predMask a km nuc memo enm with ⟨ok1, a1, km1, nuc1, m1, enm1, tid⟩
        rw [hr1] at h1; dsimp only at h1 ⊢
        obtain ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, hok1⟩ := h1
        cases ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv1, hstep1, hw1, hm1, hmb1, hpres1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have htPred := hok1 rfl
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          have hns1 := hstep1.preserves_natSuccClosed hns
          have hvis1 := (hstep1.natSuccNoNew hns w0.taskLimit).trans hvis
          have h2 := ih vl domIsProp bvMask predMask a1 km1 nuc1 m1 enm1 hinv1 hw1 hns1 hvis1 hm1 hmb1
          rcases hr2 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
              vl domIsProp bvMask predMask a1 km1 nuc1 m1 enm1 with ⟨ok2, a2, km2, nuc2, m2, enm2, vid⟩
          rw [hr2] at h2; dsimp only at h2 ⊢
          obtain ⟨hinv2, hstep2, hw2, hm2, hmb2, hpres2, hok2⟩ := h2
          have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
          have hpres12 := hPreserveTrans hpres1 hpres2
          cases ok2 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hvPred := hok2 rfl
            let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp = true then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
            let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred = true then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
            have hns2 := hstep2.preserves_natSuccClosed hns1
            have hvis2 := (hstep2.natSuccNoNew hns1 w0.taskLimit).trans hvis1
            have h3 := ih bd expectProp bvMask' predMask' a2 km2 nuc2 m2 enm2 hinv2 hw2 hns2 hvis2 hm2 hmb2
            rcases hr3 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
                bd expectProp bvMask' predMask' a2 km2 nuc2 m2 enm2 with ⟨ok3, a3, km3, nuc3, m3, enm3, bid⟩
            rw [hr3] at h3; dsimp only at h3 ⊢
            obtain ⟨hinv3, hstep3, hw3, hm3, hmb3, hpres3, hok3⟩ := h3
            have hstep13 := hstep12.trans hinv.kmNoEmpty hstep3
            have hpres13 := hPreserveTrans hpres12 hpres3
            have hpres23 := hPreserveTrans hpres2 hpres3
            cases ok3 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hinv3, hstep13, hw3, hm3, hmb3, hpres13, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hbPred := hok3 rfl
              obtain ⟨_, T0, hT0, hTfv0, hTLP0, hTT0⟩ := htPred
              obtain ⟨T, hTD, _, hTfvF, hTLPF⟩ := hpres23 tid T0 hT0
              obtain ⟨_, V0, hV0, hVfv0, hVLP0, hVT0⟩ := hvPred
              obtain ⟨V, hVD, _, hVfvF, hVLPF⟩ := hpres3 vid V0 hV0
              obtain ⟨_, B, hBD, hBfv, hBLP, hBT⟩ := hbPred
              have hmk := mkLetE_spec a3 tid vid bid arEpoch hw3.arenaInv hTD hVD hBD
              rcases hmkEq : a3.mkLetE tid vid bid arEpoch with ⟨a4, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨hext4, hi4, hden4⟩ := hmk
              have heq4 : a4.env = a3.env := hext4.env_eq_get
              exact hFinish (heq4 ▸ hinv3) (heq4 ▸ hstep13) (hw3.withArena hext4 hi4)
                (hExprScratchMemoInv_mono hm3 (fun _ _ _ hp => cfkTransPred_mono_arena hext4 hp)) hmb3
                (hPreserveTrans hpres13 (hPreserveArena hext4)) (fun hns =>
                  ⟨hns, .letE T V B { nonDep := false }, hden4 hns,
                   by simp only [Expr.hasFvar, hTfvF hTfv0, hVfvF hVfv0, hBfv, Bool.or_self],
                   by simp only [Expr.allLevelParamsDefined, hTLPF hTLP0, hVLPF hVLP0, hBLP, Bool.and_self],
                   fun hT =>
                     let ⟨h1, h2, _⟩ := hTT0 hT; let ⟨h4, h5, _⟩ := hVT0 hT; let ⟨h7, h8, _⟩ := hBT hT
                     ⟨by simp only [HExpr.toExpr, Expr.allLevelParamsDefined, h1, h4, h7, Bool.and_self],
                      ⟨h2, h5, h8⟩, fun hnl => False.elim hnl⟩⟩)
    | lit m h l =>
      cases l with
      | natVal n =>
        rw [cfkTranslateToScratchGo_succ_natLit]; dsimp only
        cases hHit : (memo.getRaw (.lit m h (.natVal n)) (cfkTransMemoTag synthPw expectProp bvMask predMask (.lit m h (.natVal n))) memoEpoch trustHash != notFound32) with
        | true => simp only [↓reduceIte]; exact hHitBranch hHit
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmk := mkNatLit_spec a n arEpoch hw.arenaInv
          rcases hmkEq : a.mkNatLit n arEpoch with ⟨a1, id⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          obtain ⟨hext1, hi1, hden1⟩ := hmk
          have heq1 : a1.env = a.env := hext1.env_eq_get
          exact hFinish (heq1 ▸ hinv) (heq1 ▸ CfkStepRel.refl _ _ _ _ _) (hw.withArena hext1 hi1)
            (hExprScratchMemoInv_mono hm (fun _ _ _ hp => cfkTransPred_mono_arena hext1 hp)) hmb
            (hPreserveArena hext1) (fun hns =>
              ⟨hns, .lit (.natVal n), hden1 hns, rfl, rfl, fun _ => ⟨rfl, trivial, fun _ => rfl⟩⟩)
      | strVal s =>
        rw [cfkTranslateToScratchGo_succ_strLit]; dsimp only
        cases hHit : (memo.getRaw (.lit m h (.strVal s)) (cfkTransMemoTag synthPw expectProp bvMask predMask (.lit m h (.strVal s))) memoEpoch trustHash != notFound32) with
        | true => simp only [↓reduceIte]; exact hHitBranch hHit
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hszB : !Nat.blt s.toUTF8.data.size 0x100000000 with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, hmb, hPreserveArena (ArenaExt.refl _), fun h => Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hmk := ConIxArena.mkStrLit_spec a s.toUTF8.data arEpoch hw.arenaInv
            rcases hmkEq : a.mkStrLit s.toUTF8.data arEpoch with ⟨a1, id⟩
            rw [hmkEq] at hmk; dsimp only at hmk ⊢
            obtain ⟨hext1, hi1, hden1⟩ := hmk
            have heq1 : a1.env = a.env := hext1.env_eq_get
            exact hFinish (heq1 ▸ hinv) (heq1 ▸ CfkStepRel.refl _ _ _ _ _) (hw.withArena hext1 hi1)
              (hExprScratchMemoInv_mono hm (fun _ _ _ hp => cfkTransPred_mono_arena hext1 hp)) hmb
              (hPreserveArena hext1) (fun hns =>
                let ⟨hd, hsEq⟩ := hden1 hns
                ⟨hns, .lit (.strVal s), by rw [hsEq s rfl] at hd; exact hd, rfl, rfl,
                 fun _ => ⟨rfl, trivial, fun _ => rfl⟩⟩)
    | proj m h sn i sub =>
      rw [cfkTranslateToScratchGo_succ_proj]; dsimp only
      cases hHit : (memo.getRaw (.proj m h sn i sub) (cfkTransMemoTag synthPw expectProp bvMask predMask (.proj m h sn i sub)) memoEpoch trustHash != notFound32) with
      | true => simp only [↓reduceIte]; exact hHitBranch hHit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hiB : !Nat.blt i 0x100000000 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hw, hm, hmb, hPreserveArena (ArenaExt.refl _), fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hiLt : i < 2 ^ 32 := by
            cases hb : Nat.blt i 0x100000000 with
            | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hiB; exact Bool.noConfusion hiB
          have hMirrorStep := cfkLookupMirrorConst_spec (fuelM := 256) w0 nsVis hctx hCapPres hinv hw hns hvis hm sn
          rcases hrC : cfkLookupMirrorConst ctx taskLimit 256 a km nuc enm sn with ⟨okC, a1, km1, nuc1, enm1, scid⟩
          rw [hrC] at hMirrorStep; dsimp only at hMirrorStep ⊢
          obtain ⟨hinv1, hstep1, hw1, hm1, hpres1, hokC⟩ := hMirrorStep
          cases okC with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv1, hstep1, hw1, hm1, hmb, hpres1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hKey1, hNE1⟩ := hokC rfl
            have hns1 := hstep1.preserves_natSuccClosed hns
            have hvis1 := (hstep1.natSuccNoNew hns w0.taskLimit).trans hvis
            have h1 := ih sub false bvMask predMask a1 km1 nuc1 memo enm1 hinv1 hw1 hns1 hvis1 hm1 hmb
            rcases hr1 : cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
                sub false bvMask predMask a1 km1 nuc1 memo enm1 with ⟨ok1, a2, km2, nuc2, m1, enm2, sid⟩
            rw [hr1] at h1; dsimp only at h1 ⊢
            obtain ⟨hinv2, hstep2, hw2, hm2, hmb2, hpres2, hok1⟩ := h1
            have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
            have hpres12 := hPreserveTrans hpres1 hpres2
            cases ok1 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hinv2, hstep12, hw2, hm2, hmb2, hpres12, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hsPred := hok1 rfl
              have hKey2 : a2.env.keyOfCid scid = sn := (hstep2.envExt.keysAgree scid (hKey1 ▸ hNE1)).trans hKey1
              obtain ⟨_, S, hSD, hSfv, hSLP, hST⟩ := hsPred
              have hmk := mkProj_spec a2 scid (UInt32.ofNat i) sid arEpoch hw2.arenaInv hSD
              rcases hmkEq : a2.mkProj scid (UInt32.ofNat i) sid arEpoch with ⟨a3, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨hext3, hi3, hden3⟩ := hmk
              have heq3 : a3.env = a2.env := hext3.env_eq_get
              exact hFinish (heq3 ▸ hinv2) (heq3 ▸ hstep12) (hw2.withArena hext3 hi3)
                (hExprScratchMemoInv_mono hm2 (fun _ _ _ hp => cfkTransPred_mono_arena hext3 hp)) hmb2
                (hPreserveTrans hpres12 (hPreserveArena hext3)) (fun hns =>
                  ⟨hns, .proj (a2.env.keyOfCid scid) (UInt32.ofNat i).toNat S, hden3 hns, hSfv, hSLP,
                   fun hT =>
                     let ⟨h1, h2, h3⟩ := hST hT
                     ⟨h1, ⟨hNE1, h2⟩, fun hnl => by
                       simp only [HExpr.toExpr, cfkRenExpr, Expr.instantiateLevelParams, hKey2, u32_ofNat_toNat hiLt, h3 hnl]⟩⟩)

/-! ## Section 4: `cfkAnnotateScratchGo_sound` -/

private theorem expr_instantiate1_allLevelParamsDefined (ps : List LevelParam) {v : Expr .anon}
    (hv : v.allLevelParamsDefined ps = true) :
    ∀ (e : Expr .anon) (k : Nat),
      e.allLevelParamsDefined ps = true → (e.instantiate1 v k).allLevelParamsDefined ps = true
  | .bvar _, _, _ => by unfold Expr.instantiate1; split; exact hv; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined,
      expr_instantiate1_allLevelParamsDefined ps hv f k h.1,
      expr_instantiate1_allLevelParamsDefined ps hv a k h.2, Bool.and_self]
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined,
      expr_instantiate1_allLevelParamsDefined ps hv t k h.1.1,
      expr_instantiate1_allLevelParamsDefined ps hv b (k + 1) h.1.2, h.2, Bool.and_self]
  | .letE t x b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined,
      expr_instantiate1_allLevelParamsDefined ps hv t k h.1.1,
      expr_instantiate1_allLevelParamsDefined ps hv x k h.1.2,
      expr_instantiate1_allLevelParamsDefined ps hv b (k + 1) h.2, Bool.and_self]
  | .proj _ _ s, k, h => expr_instantiate1_allLevelParamsDefined ps hv s k h

private theorem expr_abstract1_allLevelParamsDefined (ps : List LevelParam) (fv : Nat) :
    ∀ (e : Expr .anon) (d : Nat),
      e.allLevelParamsDefined ps = true → (e.abstract1 fv d).allLevelParamsDefined ps = true
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .fvar i ty, d, h => by unfold Expr.abstract1; split; rfl; exact h
  | .app f a, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined,
      expr_abstract1_allLevelParamsDefined ps fv f d h.1,
      expr_abstract1_allLevelParamsDefined ps fv a d h.2, Bool.and_self]
  | .lam t b _, d, h | .forallE t b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined,
      expr_abstract1_allLevelParamsDefined ps fv t d h.1.1,
      expr_abstract1_allLevelParamsDefined ps fv b (d + 1) h.1.2, h.2, Bool.and_self]
  | .letE t x b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined,
      expr_abstract1_allLevelParamsDefined ps fv t d h.1.1,
      expr_abstract1_allLevelParamsDefined ps fv x d h.1.2,
      expr_abstract1_allLevelParamsDefined ps fv b (d + 1) h.2, Bool.and_self]
  | .proj _ _ s, d, h => expr_abstract1_allLevelParamsDefined ps fv s d h

private theorem activeExpr_of_openBinder {t t' : ScopedFVarTable} {Dom Body : Expr .anon} {fvId : Nat}
    (hActDom : ActiveExpr t Dom) (hActBody : ActiveExpr t Body)
    (hSub : ∀ u, ActiveSet t u → ActiveSet t' u)
    (hMem : ActiveSet t' fvId) (hLt : ∀ u, ActiveSet t u → u < fvId) :
    ActiveExpr t' (Body.instantiate1 (.fvar fvId Dom) 0) := by
  have hFV : ActiveExpr t' (.fvar fvId Dom) :=
    ⟨hMem, fVarsOrdered_mono (fun u hu => ⟨hSub u hu, hLt u hu⟩) hActDom⟩
  have hBody' : ActiveExpr t' Body := fVarsOrdered_mono hSub hActBody
  have hInst : ∀ (e : Expr .anon) (k : Nat), ActiveExpr t' e → ActiveExpr t' (e.instantiate1 (.fvar fvId Dom) k) := by
    intro e; induction e with
    | bvar _ => intro k _; unfold Expr.instantiate1; split; exact hFV; split <;> trivial
    | fvar _ _ => intro _ h; exact h
    | sort _ | const _ _ | lit _ => intro _ _; trivial
    | app _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 k h2⟩
    | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
    | letE _ _ _ _ ih1 ih2 ih3 => intro k ⟨h1, h2, h3⟩; exact ⟨ih1 k h1, ih2 k h2, ih3 (k + 1) h3⟩
    | proj _ _ _ ih => intro k h; exact ih k h
  exact hInst Body 0 hBody'

private theorem activeExpr_of_abstract1 {t tClose : ScopedFVarTable} {B : Expr .anon} {fvId : Nat}
    (hB : ActiveExpr t B) (hClose : ∀ u, ActiveSet t u → u ≠ fvId → ActiveSet tClose u)
    (hTop : ∀ u, ActiveSet t u → u ≤ fvId) :
    ∀ d : Nat, ActiveExpr tClose (B.abstract1 fvId d) := by
  induction B with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar i ty _ =>
    intro d; unfold Expr.abstract1
    split
    · trivial
    · rename_i hne
      have hne' : i ≠ fvId := fun h => hne h
      have hiLe : i ≤ fvId := hTop i hB.1
      exact ⟨hClose i hB.1 hne',
        fVarsOrdered_mono (fun j ⟨hj, hlt⟩ => ⟨hClose j hj (by omega), hlt⟩) hB.2⟩
  | app _ _ ih1 ih2 => intro d; exact ⟨ih1 hB.1 d, ih2 hB.2 d⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => intro d; exact ⟨ih1 hB.1 d, ih2 hB.2 (d + 1)⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro d; exact ⟨ih1 hB.1 d, ih2 hB.2.1 d, ih3 hB.2.2 (d + 1)⟩
  | proj _ _ _ ih => intro d; exact ih hB d

private theorem hasFvar_false_of_activeExpr_zero {t : ScopedFVarTable} {E : Expr .anon}
    (had : t.activeDepth = (0 : UInt32)) (hAct : ActiveExpr t E) : E.hasFvar = false := by
  induction E with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar i _ =>
    obtain ⟨m, hm, _⟩ := hAct.1
    rw [had] at hm; exact absurd hm (Nat.not_lt_zero _)
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    simp [Expr.hasFvar, ih1 hAct.1, ih2 hAct.2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp [Expr.hasFvar, ih1 hAct.1, ih2 hAct.2.1, ih3 hAct.2.2]
  | proj _ _ _ ih => exact ih hAct

/-- Semantic predicate for `EpochMap32` (`am`) entries in `cfkAnnotateScratchGo`:
every cached entry is closed (`hasFvar = false`), valid in `a`, and has all level params
strictly in `List.range numLvls.toNat`. -/
@[expose] def CfkAnnotMemoPred (a : ConIxArena) (numLvls : UInt32) (_k res _rl _cp : UInt32) : Prop :=
  isSentinel32 res = false ∧
  ∃ E : Expr .anon, ExprDenotes a res E ∧ E.hasFvar = false ∧
    E.allLevelParamsDefined (List.range numLvls.toNat) = true

private theorem cfkAnnotMemoPred_mono {a₁ a₂ : ConIxArena} {numLvls : UInt32} (hext : ArenaExt a₁ a₂)
    {k res rl cp : UInt32} (h : CfkAnnotMemoPred a₁ numLvls k res rl cp) :
    CfkAnnotMemoPred a₂ numLvls k res rl cp :=
  let ⟨hns, E, hD, hfv, hLP⟩ := h
  ⟨hns, E, hD.mono hext, hfv, hLP⟩

private theorem epochMap32_getSessionRaw_sound {m : EpochMap32}
    {P : UInt32 → UInt32 → UInt32 → UInt32 → Prop} {ep : UInt32}
    (hinv : m.Inv P ep) (k : UInt32) (hne : m.getSessionRaw k ep ≠ notFound32) :
    ∃ rLim cp : UInt32, P k (m.getSessionRaw k ep) rLim cp := by
  unfold EpochMap32.getSessionRaw at hne ⊢
  cases h0 : (ep == (0 : UInt32) || Nat.beq m.keys.size 0) with
  | true => simp only [h0, ↓reduceIte] at hne; exact absurd rfl hne
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hloop : ∀ (fuel : Nat) (idx : UInt32), idx.toNat < m.keys.size →
        EpochMap32.probeSessionGetLoop m.keys m.vals m.stamps m.mask ep k fuel idx ≠ notFound32 →
        ∃ rLim cp : UInt32, P k (EpochMap32.probeSessionGetLoop m.keys m.vals m.stamps m.mask ep k fuel idx) rLim cp := by
      intro fuel; induction fuel with
      | zero => intro _ _ h; exact absurd rfl h
      | succ f ih =>
        intro idx hidx h
        have ⟨⟨_, hvSz, hrSz, hcSz, hsSz, hmask⟩, _, hP⟩ := hinv
        unfold EpochMap32.probeSessionGetLoop at h ⊢; dsimp only at h ⊢
        rw [array_getD_eq_getElem! _ _ _ (hsSz ▸ hidx), array_getD_eq_getElem! _ _ _ hidx,
            array_getD_eq_getElem! _ _ _ (hvSz ▸ hidx), u32_or_zero, u32_or_zero, u32_or_zero] at h ⊢
        cases hst : (m.stamps[idx.toNat]! != ep) with
        | true => simp only [hst, ↓reduceIte] at h; exact absurd rfl h
        | false =>
          simp only [hst, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hstEq : m.stamps[idx.toNat]! = ep := (bneU32_eq_false _ _).mp hst
          cases hk : (m.keys[idx.toNat]! == k) with
          | true =>
            simp only [↓reduceIte]
            have hkEq : m.keys[idx.toNat]! = k := (beqU32_eq_true _ _).mp hk
            exact ⟨m.reqLim[idx.toNat]!, m.caps[idx.toNat]!, hkEq ▸ hP idx.toNat hidx hstEq⟩
          | false =>
            simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ih ((idx + (1 : UInt32)) &&& m.mask) (u32_and_mask_lt hmask) h
    exact hloop m.maxProbe.toNat (hash32 k &&& m.mask) (u32_and_mask_lt hinv.1.2.2.2.2.2) hne

private theorem epochMap32_inv_mono {m : EpochMap32} {P Q : UInt32 → UInt32 → UInt32 → UInt32 → Prop}
    {ep : UInt32} (h : m.Inv P ep) (hPQ : ∀ k v r c, P k v r c → Q k v r c) : m.Inv Q ep :=
  ⟨h.1, h.2.1, fun i hi hst => hPQ _ _ _ _ (h.2.2 i hi hst)⟩

/-- O(1) `rfl` zero-fuel unfolding of `cfkAnnotateScratchGoParam`. -/
theorem cfkAnnotateScratchGoParam_zero (inferFuel wmFuel : Nat) (annotEp maxScr numLvls : UInt32)
    (w : ConIxWorker) (am : EpochMap32) (e : ExprId) (expectProp : Bool) :
    cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls 0 w am e expectProp =
      (w, am, fallbackSentinel32) := rfl

/-- O(1) `rfl` succ-fuel unfolding of `cfkAnnotateScratchGoParam`. -/
theorem cfkAnnotateScratchGoParam_succ (inferFuel wmFuel : Nat) (annotEp maxScr numLvls : UInt32)
    (fuel : Nat) (w : ConIxWorker) (am : EpochMap32) (e : ExprId) (expectProp : Bool) :
    cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls (fuel + 1) w am e expectProp =
      if !isValidHandle32 e || w.arena.needsReset || u32Le maxScr w.arena.scratchExprs.exprCount then
        (w, am, fallbackSentinel32)
      else
        let t := w.arena.exprTag e
        if t == etagBVar || t == etagFVar || t == etagSort || isConstTag t || isNatTag t || t == etagStrLit then
          (w, am, e)
        else
          let canMemo := w.fvars.activeDepth == (0 : UInt32) && !w.arena.exprHasFVar e
          let mKey := (e &&& handleMagMask32) |||
            (if isScratchHandle e then (0x40000000 : UInt32) else (0 : UInt32)) |||
            (if expectProp then (0x80000000 : UInt32) else (0 : UInt32))
          let hit := if canMemo then am.getSessionRaw mKey annotEp else notFound32
          if hit != notFound32 then (w, am, hit)
          else
            let a0 := w.arena.exprArg0 e
            let a1 := w.arena.exprArg1 e
            if t == etagApp then
              let (w1, am1, f') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 expectProp
              if isSentinel32 f' then (w1, am1, fallbackSentinel32)
              else
                let (w2, am2, x') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w1 am1 a1 (appArgIsProofSlot w1.arena f')
                if isSentinel32 x' then (w2, am2, fallbackSentinel32)
                else cfkAnnotAppFinish annotEp canMemo mKey e a0 a1 f' x' w2 am2
            else if t == etagProj then
              let fIdx := w.arena.extra0At a1
              let sub := w.arena.extra1At a1
              let (w1, am1, sub') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am sub false
              if isSentinel32 sub' then (w1, am1, fallbackSentinel32)
              else cfkAnnotProjFinish annotEp canMemo mKey e a0 fIdx sub sub' w1 am1
            else if t == etagForallE then
              let (w1, am1, ty') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 false
              if isSentinel32 ty' then (w1, am1, fallbackSentinel32)
              else
                let (wO, fvId, bodyOpen) := cfkAnnotOpenBody wmFuel w1 ty' a1 (isTypeSortPropArena w1.arena ty')
                if isSentinel32 bodyOpen then (wO, am1, fallbackSentinel32)
                else
                  let (w2, am2, b') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am1 bodyOpen false
                  cfkAnnotForallEFinish annotEp numLvls inferFuel wmFuel canMemo mKey ty' fvId w2 am2 b'
            else if t == etagLam then
              let (w1, am1, ty') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 false
              if isSentinel32 ty' then (w1, am1, fallbackSentinel32)
              else
                let (wO, fvId, bodyOpen) := cfkAnnotOpenBody wmFuel w1 ty' a1 (isTypeSortPropArena w1.arena ty')
                if isSentinel32 bodyOpen then (wO, am1, fallbackSentinel32)
                else
                  let (w2, am2, b') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am1 bodyOpen expectProp
                  cfkAnnotLamFinish annotEp numLvls inferFuel wmFuel canMemo mKey ty' fvId expectProp w2 am2 b'
            else if t == etagLetE then
              let v0 := w.arena.extra0At a1
              let b0 := w.arena.extra1At a1
              let (w1, am1, ty') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 false
              if isSentinel32 ty' then (w1, am1, fallbackSentinel32)
              else
                let domIsProp := isTypeSortPropArena w1.arena ty'
                let (w2, am2, v') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w1 am1 v0 domIsProp
                if isSentinel32 v' then (w2, am2, fallbackSentinel32)
                else
                  let (wO, fvId, bOpen) := cfkAnnotOpenBody wmFuel w2 ty' b0 domIsProp
                  if isSentinel32 bOpen then (wO, am2, fallbackSentinel32)
                  else
                    let (w3, am3, b') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am2 bOpen expectProp
                    cfkAnnotLetEFinish annotEp wmFuel canMemo mKey ty' v' fvId w3 am3 b'
            else (w, am, e) := rfl

private theorem fvarSameActive_closeBinder {t₁ t₂ : ScopedFVarTable}
    (h : FVarSameActive t₁ t₂) : FVarSameActive t₁.closeBinder t₂.closeBinder := by
  unfold ScopedFVarTable.closeBinder
  cases hz : (t₁.activeDepth == (0 : UInt32)) with
  | true =>
    have hz2 : (t₂.activeDepth == (0 : UInt32)) = true := by rw [h.activeDepth_eq]; exact hz
    simp only [hz2, ↓reduceIte]; exact h
  | false =>
    have hz2 : (t₂.activeDepth == (0 : UInt32)) = false := by rw [h.activeDepth_eq]; exact hz
    have hpos : 0 < t₁.activeDepth.toNat := by
      have hne := (beqU32_eq_false _ _).mp hz
      by_cases h0 : t₁.activeDepth.toNat = 0
      · exact absurd (u32_eq_of_toNat_eq_fs h0) hne
      · omega
    simp only [hz2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨h.maxFVars_eq, h.activeCap_eq, h.nextFVar_le, h.parent_agree⟩,
      by rw [h.activeDepth_eq], fun m hm => h.activeStack_eq m (by
        have h1n : (1 : UInt32).toNat = 1 := rfl
        rw [u32_sub_toNat_fs (by omega)] at hm; omega)⟩

private theorem activeSet_of_sameActive_rev {t₁ t₂ : ScopedFVarTable} {u : Nat}
    (h : FVarSameActive t₁ t₂) (hu : ActiveSet t₂ u) : ActiveSet t₁ u :=
  let ⟨m, hm, hget⟩ := hu
  have hm1 : m < t₁.activeDepth.toNat := h.activeDepth_eq ▸ hm
  ⟨m, hm1, by rw [← h.activeStack_eq m hm1]; exact hget⟩

private theorem cfkAnnotForallEPw_spec {envAt : UInt32 → Env .anon}
    (inferFuel : Nat) {w2 : ConIxWorker} {b' : ExprId} {B' : Expr .anon}
    (hw2 : WorkerInv envAt w2) (hBD' : ExprDenotes w2.arena b' B') (hActB' : ActiveExpr w2.fvars B') :
    let (w3, _) := cfkAnnotForallEPw inferFuel w2 b'
    WorkerInv envAt w3 ∧ ArenaExt w2.arena w3.arena ∧ FVarTableExt w2.fvars w3.fvars ∧
    FVarSameActive w2.fvars w3.fvars ∧ w3.curEpoch = w2.curEpoch ∧
    w3.taskLimit = w2.taskLimit ∧ w3.taskCaps = w2.taskCaps := by
  unfold cfkAnnotForallEPw
  by_cases h1p : isTypeSortPropArena w2.arena b' = true
  · rw [my_if_pos h1p]; exact ⟨hw2, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl⟩
  rw [my_if_neg h1p]
  by_cases h2p : (w2.arena.exprTag b' == etagSort) = true
  · rw [my_if_pos h2p]; exact ⟨hw2, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl⟩
  rw [my_if_neg h2p]
  by_cases h3p : (w2.arena.exprTag b' == etagForallE) = true
  · rw [my_if_pos h3p]; exact ⟨hw2, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl⟩
  rw [my_if_neg h3p]; dsimp only
  have hI0 := (fastMutual_sound envAt inferFuel).hInfer true w2 b' B' hw2 hBD' hActB'
  rcases hrI0 : inferKhm inferFuel true w2 b' with ⟨wS0, sb0⟩
  rw [hrI0] at hI0; dsimp only at hI0 ⊢
  obtain ⟨hpb0, hokI0⟩ := hI0
  have hIS :
      let (wS, sb) := if (isSentinel32 sb0 && wS0.arena.exprHasLetProj b') = true then inferKhm inferFuel false wS0 b' else (wS0, sb0)
      WorkerPostBase envAt w2 wS ∧ (isSentinel32 sb = false → ∃ Sb, ExprDenotes wS.arena sb Sb ∧ ActiveExpr wS.fvars Sb) := by
    cases hc : (isSentinel32 sb0 && wS0.arena.exprHasLetProj b') with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hpb0, fun hns => let ⟨Sb, hD, _, _, hAct, _⟩ := hokI0 hns; ⟨Sb, hD, hAct⟩⟩
    | true =>
      simp only [↓reduceIte]
      have hI1 := (fastMutual_sound envAt inferFuel).hInfer false wS0 b' B' hpb0.inv'
        (hBD'.mono hpb0.arenaExt)
        (fVarsOrdered_mono (fun u ⟨m, hm, hget⟩ => ⟨m, hpb0.fvarSame.activeDepth_eq ▸ hm,
          by rw [hpb0.fvarSame.activeStack_eq m hm]; exact hget⟩) hActB')
      rcases hrI1 : inferKhm inferFuel false wS0 b' with ⟨wS, sb⟩
      rw [hrI1] at hI1; dsimp only at hI1 ⊢
      obtain ⟨hpb1, hokI1⟩ := hI1
      exact ⟨hpb0.trans hpb1, fun hns => let ⟨Sb, hD, _, _, hAct, _⟩ := hokI1 hns; ⟨Sb, hD, hAct⟩⟩
  cases hcS : (isSentinel32 sb0 && wS0.arena.exprHasLetProj b') with
  | false =>
    simp only [hcS, Bool.false_eq_true, ↓reduceIte] at hIS ⊢
    obtain ⟨hpbS, hokS⟩ := hIS
    cases hsbS : isSentinel32 sb0 with
    | true => simp only [↓reduceIte]; exact ⟨hpbS.inv', hpbS.arenaExt, hpbS.fvarSame.1, hpbS.fvarSame, hpbS.epEq, hpbS.tlEq, hpbS.tcEq⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Sb, hSbD, hActSb⟩ := hokS hsbS
      have hES := (fastMutual_sound envAt inferFuel).hEnsureSort wS0 sb0 Sb hpbS.inv' hSbD hActSb
      rcases hrES : ensureSortKhm inferFuel wS0 sb0 with ⟨wV, vLvl⟩
      rw [hrES] at hES; dsimp only at hES ⊢
      have hpbSV := hpbS.trans hES.1
      cases isSentinel32 vLvl <;> exact ⟨hpbSV.inv', hpbSV.arenaExt, hpbSV.fvarSame.1, hpbSV.fvarSame, hpbSV.epEq, hpbSV.tlEq, hpbSV.tcEq⟩
  | true =>
    simp only [hcS, ↓reduceIte] at hIS ⊢
    rcases hrI1 : inferKhm inferFuel false wS0 b' with ⟨wS, sb⟩
    rw [hrI1] at hIS; dsimp only at hIS ⊢
    obtain ⟨hpbS, hokS⟩ := hIS
    cases hsbS : isSentinel32 sb with
    | true => simp only [↓reduceIte]; exact ⟨hpbS.inv', hpbS.arenaExt, hpbS.fvarSame.1, hpbS.fvarSame, hpbS.epEq, hpbS.tlEq, hpbS.tcEq⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Sb, hSbD, hActSb⟩ := hokS hsbS
      have hES := (fastMutual_sound envAt inferFuel).hEnsureSort wS sb Sb hpbS.inv' hSbD hActSb
      rcases hrES : ensureSortKhm inferFuel wS sb with ⟨wV, vLvl⟩
      rw [hrES] at hES; dsimp only at hES ⊢
      have hpbSV := hpbS.trans hES.1
      cases isSentinel32 vLvl <;> exact ⟨hpbSV.inv', hpbSV.arenaExt, hpbSV.fvarSame.1, hpbSV.fvarSame, hpbSV.epEq, hpbSV.tlEq, hpbSV.tcEq⟩

private theorem cfkAnnotLamPw_spec {envAt : UInt32 → Env .anon}
    (inferFuel : Nat) {w2 : ConIxWorker} {b' : ExprId} {B' : Expr .anon} (expectProp : Bool)
    (hw2 : WorkerInv envAt w2) (hBD' : ExprDenotes w2.arena b' B') (hActB' : ActiveExpr w2.fvars B') :
    let (w3, _) := cfkAnnotLamPw inferFuel w2 b' expectProp
    WorkerInv envAt w3 ∧ ArenaExt w2.arena w3.arena ∧ FVarTableExt w2.fvars w3.fvars ∧
    FVarSameActive w2.fvars w3.fvars ∧ w3.curEpoch = w2.curEpoch ∧
    w3.taskLimit = w2.taskLimit ∧ w3.taskCaps = w2.taskCaps := by
  unfold cfkAnnotLamPw
  by_cases h1p : expectProp = true
  · rw [my_if_pos h1p]; exact ⟨hw2, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl⟩
  rw [my_if_neg h1p]
  by_cases h2p : (w2.arena.exprTag b' == etagLam) = true
  · rw [my_if_pos h2p]; exact ⟨hw2, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl⟩
  rw [my_if_neg h2p]
  by_cases h3p : isProofFastExpr w2.arena b' = true
  · rw [my_if_pos h3p]; exact ⟨hw2, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl⟩
  rw [my_if_neg h3p]; dsimp only
  have hI0 := (fastMutual_sound envAt inferFuel).hInfer true w2 b' B' hw2 hBD' hActB'
  rcases hrI0 : inferKhm inferFuel true w2 b' with ⟨wI0, bt0⟩
  rw [hrI0] at hI0; dsimp only at hI0 ⊢
  obtain ⟨hpb0, hokI0⟩ := hI0
  have hStep : ∀ (wI : ConIxWorker) (bt : ExprId),
      WorkerPostBase envAt w2 wI →
      (isSentinel32 bt = false → ∃ Bt, ExprDenotes wI.arena bt Bt ∧ ActiveExpr wI.fvars Bt) →
      let r :=
        if isSentinel32 bt = true then (wI, pwCodeOverflow)
        else if isTypeSortPropArena wI.arena bt = true then (wI, pwCodeAlways)
        else if (wI.arena.exprTag bt == etagSort) = true then (wI, pwCodeNever)
        else if (wI.arena.exprTag bt == etagForallE) = true then (wI, wI.arena.exprPwCode bt)
        else
          let (wS0, btt0) := inferKhm inferFuel true wI bt
          let (wS, btt) := if (isSentinel32 btt0 && wS0.arena.exprHasLetProj bt) = true then inferKhm inferFuel false wS0 bt else (wS0, btt0)
          if isSentinel32 btt = true then (wS, pwCodeOverflow)
          else
            let (wV, vLvl) := ensureSortKhm inferFuel wS btt
            if isSentinel32 vLvl = true then (wV, pwCodeOverflow) else (wV, wV.arena.lvlZeronessPwCode vLvl)
      WorkerInv envAt r.1 ∧ ArenaExt w2.arena r.1.arena ∧ FVarTableExt w2.fvars r.1.fvars ∧
      FVarSameActive w2.fvars r.1.fvars ∧ r.1.curEpoch = w2.curEpoch ∧
      r.1.taskLimit = w2.taskLimit ∧ r.1.taskCaps = w2.taskCaps := by
    intro wI bt hpbI hokI
    cases hsbt : isSentinel32 bt with
    | true => simp only [↓reduceIte]; exact ⟨hpbI.inv', hpbI.arenaExt, hpbI.fvarSame.1, hpbI.fvarSame, hpbI.epEq, hpbI.tlEq, hpbI.tcEq⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h4p : isTypeSortPropArena wI.arena bt = true
      · rw [my_if_pos h4p]; exact ⟨hpbI.inv', hpbI.arenaExt, hpbI.fvarSame.1, hpbI.fvarSame, hpbI.epEq, hpbI.tlEq, hpbI.tcEq⟩
      rw [my_if_neg h4p]
      by_cases h5p : (wI.arena.exprTag bt == etagSort) = true
      · rw [my_if_pos h5p]; exact ⟨hpbI.inv', hpbI.arenaExt, hpbI.fvarSame.1, hpbI.fvarSame, hpbI.epEq, hpbI.tlEq, hpbI.tcEq⟩
      rw [my_if_neg h5p]
      by_cases h6p : (wI.arena.exprTag bt == etagForallE) = true
      · rw [my_if_pos h6p]; exact ⟨hpbI.inv', hpbI.arenaExt, hpbI.fvarSame.1, hpbI.fvarSame, hpbI.epEq, hpbI.tlEq, hpbI.tcEq⟩
      rw [my_if_neg h6p]
      obtain ⟨Bt, hBtD, hActBt⟩ := hokI hsbt
      have hS0 := (fastMutual_sound envAt inferFuel).hInfer true wI bt Bt hpbI.inv' hBtD hActBt
      rcases hrS0 : inferKhm inferFuel true wI bt with ⟨wS0, btt0⟩
      rw [hrS0] at hS0; dsimp only at hS0 ⊢
      obtain ⟨hpbS0, hokS0⟩ := hS0
      have hFinishSort : ∀ (wS : ConIxWorker) (btt : ExprId),
          WorkerPostBase envAt w2 wS →
          (isSentinel32 btt = false → ∃ Btt, ExprDenotes wS.arena btt Btt ∧ ActiveExpr wS.fvars Btt) →
          let r :=
            if isSentinel32 btt = true then (wS, pwCodeOverflow)
            else
              let (wV, vLvl) := ensureSortKhm inferFuel wS btt
              if isSentinel32 vLvl = true then (wV, pwCodeOverflow) else (wV, wV.arena.lvlZeronessPwCode vLvl)
          WorkerInv envAt r.1 ∧ ArenaExt w2.arena r.1.arena ∧ FVarTableExt w2.fvars r.1.fvars ∧
          FVarSameActive w2.fvars r.1.fvars ∧ r.1.curEpoch = w2.curEpoch ∧
          r.1.taskLimit = w2.taskLimit ∧ r.1.taskCaps = w2.taskCaps := by
        intro wS btt hpbS hokS
        cases hsbtt : isSentinel32 btt with
        | true => simp only [↓reduceIte]; exact ⟨hpbS.inv', hpbS.arenaExt, hpbS.fvarSame.1, hpbS.fvarSame, hpbS.epEq, hpbS.tlEq, hpbS.tcEq⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Btt, hBttD, hActBtt⟩ := hokS hsbtt
          have hES := (fastMutual_sound envAt inferFuel).hEnsureSort wS btt Btt hpbS.inv' hBttD hActBtt
          rcases hrES : ensureSortKhm inferFuel wS btt with ⟨wV, vLvl⟩
          rw [hrES] at hES; dsimp only at hES ⊢
          have hpbSV := hpbS.trans hES.1
          cases isSentinel32 vLvl <;> exact ⟨hpbSV.inv', hpbSV.arenaExt, hpbSV.fvarSame.1, hpbSV.fvarSame, hpbSV.epEq, hpbSV.tlEq, hpbSV.tcEq⟩
      cases hcS : (isSentinel32 btt0 && wS0.arena.exprHasLetProj bt) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hFinishSort wS0 btt0 (hpbI.trans hpbS0) (fun hns => let ⟨Btt, hD, _, _, hAct, _⟩ := hokS0 hns; ⟨Btt, hD, hAct⟩)
      | true =>
        simp only [↓reduceIte]
        have hS1 := (fastMutual_sound envAt inferFuel).hInfer false wS0 bt Bt hpbS0.inv'
          (hBtD.mono hpbS0.arenaExt)
          (fVarsOrdered_mono (fun u ⟨m, hm, hget⟩ => ⟨m, hpbS0.fvarSame.activeDepth_eq ▸ hm,
            by rw [hpbS0.fvarSame.activeStack_eq m hm]; exact hget⟩) hActBt)
        rcases hrS1 : inferKhm inferFuel false wS0 bt with ⟨wS, btt⟩
        rw [hrS1] at hS1; dsimp only at hS1 ⊢
        obtain ⟨hpbS1, hokS1⟩ := hS1
        exact hFinishSort wS btt ((hpbI.trans hpbS0).trans hpbS1) (fun hns => let ⟨Btt, hD, _, _, hAct, _⟩ := hokS1 hns; ⟨Btt, hD, hAct⟩)
  cases hcI : (isSentinel32 bt0 && wI0.arena.exprHasLetProj b') with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hStep wI0 bt0 hpb0 (fun hns => let ⟨Bt, hD, _, _, hAct, _⟩ := hokI0 hns; ⟨Bt, hD, hAct⟩)
  | true =>
    simp only [↓reduceIte]
    have hI1 := (fastMutual_sound envAt inferFuel).hInfer false wI0 b' B' hpb0.inv'
      (hBD'.mono hpb0.arenaExt)
      (fVarsOrdered_mono (fun u ⟨m, hm, hget⟩ => ⟨m, hpb0.fvarSame.activeDepth_eq ▸ hm,
        by rw [hpb0.fvarSame.activeStack_eq m hm]; exact hget⟩) hActB')
    rcases hrI1 : inferKhm inferFuel false wI0 b' with ⟨wI, bt⟩
    rw [hrI1] at hI1; dsimp only at hI1 ⊢
    obtain ⟨hpb1, hokI1⟩ := hI1
    exact hStep wI bt (hpb0.trans hpb1) (fun hns => let ⟨Bt, hD, _, _, hAct, _⟩ := hokI1 hns; ⟨Bt, hD, hAct⟩)

/-- Packaged postcondition for `cfkAnnotateScratchGoParam` and its non-recursive finish helpers. -/
private structure CfkAnnotPost (envAt : UInt32 → Env .anon) (annotEp numLvls : UInt32)
    (w : ConIxWorker) (out : ConIxWorker × EpochMap32 × ExprId) : Prop where
  workerInv : WorkerInv envAt out.1
  arenaExt : ArenaExt w.arena out.1.arena
  fvarExt : FVarTableExt w.fvars out.1.fvars
  fvarSameActive : FVarSameActive w.fvars out.1.fvars
  curEpochEq : out.1.curEpoch = w.curEpoch
  taskLimitEq : out.1.taskLimit = w.taskLimit
  taskCapsEq : out.1.taskCaps = w.taskCaps
  amInv : out.2.1.Inv (CfkAnnotMemoPred out.1.arena numLvls) annotEp
  resOk : isSentinel32 out.2.2 = false →
    ∃ E' : Expr .anon, ExprDenotes out.1.arena out.2.2 E' ∧ ActiveExpr out.1.fvars E' ∧
      E'.allLevelParamsDefined (List.range numLvls.toNat) = true

/-- Packaged postcondition for `cfkAnnotOpenBody`. -/
private structure CfkAnnotOpenPost (envAt : UInt32 → Env .anon) (w1 : ConIxWorker)
    (Ty' Bd : Expr .anon) (out : ConIxWorker × UInt32 × ExprId) : Prop where
  workerInv : WorkerInv envAt out.1
  arenaExt : ArenaExt w1.arena out.1.arena
  fvarExt : FVarTableExt w1.fvars out.1.fvars
  curEpochEq : out.1.curEpoch = w1.curEpoch
  taskLimitEq : out.1.taskLimit = w1.taskLimit
  taskCapsEq : out.1.taskCaps = w1.taskCaps
  failSameActive : isSentinel32 out.2.2 = true → FVarSameActive w1.fvars out.1.fvars
  okSpec : isSentinel32 out.2.2 = false →
    out.1.fvars.activeDepth.toNat = w1.fvars.activeDepth.toNat + 1 ∧
    (∀ m, m < w1.fvars.activeDepth.toNat → out.1.fvars.activeStack[m]! = w1.fvars.activeStack[m]!) ∧
    (out.1.fvars.activeStack[w1.fvars.activeDepth.toNat]!).toNat = out.2.1.toNat ∧
    (∀ u, ActiveSet w1.fvars u → u < out.2.1.toNat) ∧
    FVarSameActive w1.fvars out.1.fvars.closeBinder ∧
    ExprDenotes out.1.arena out.2.2 (Bd.instantiate1 (.fvar out.2.1.toNat Ty') 0)

private theorem cfkAnnotSameActiveSub {t₁ t₂ : ScopedFVarTable} {X : Expr .anon}
    (hsa : FVarSameActive t₁ t₂) (hAct : ActiveExpr t₁ X) : ActiveExpr t₂ X :=
  fVarsOrdered_mono (fun u ⟨m, hm, hget⟩ =>
    ⟨m, hsa.activeDepth_eq ▸ hm, by rw [hsa.activeStack_eq m hm]; exact hget⟩) hAct

private theorem cfkAnnotPost_prepend {envAt : UInt32 → Env .anon} {annotEp numLvls : UInt32}
    {w₀ w₁ : ConIxWorker} {out : ConIxWorker × EpochMap32 × ExprId}
    (hext : ArenaExt w₀.arena w₁.arena) (hfv : FVarTableExt w₀.fvars w₁.fvars)
    (hsa : FVarSameActive w₀.fvars w₁.fvars)
    (hep : w₁.curEpoch = w₀.curEpoch) (htl : w₁.taskLimit = w₀.taskLimit) (htc : w₁.taskCaps = w₀.taskCaps)
    (hp : CfkAnnotPost envAt annotEp numLvls w₁ out) :
    CfkAnnotPost envAt annotEp numLvls w₀ out :=
  ⟨hp.workerInv, hext.trans hp.arenaExt, hfv.trans hp.fvarExt, hsa.trans hp.fvarSameActive,
   hp.curEpochEq.trans hep, hp.taskLimitEq.trans htl, hp.taskCapsEq.trans htc, hp.amInv, hp.resOk⟩

private theorem cfkAnnotPost_fail {envAt : UInt32 → Env .anon} {annotEp numLvls : UInt32}
    {w w' : ConIxWorker} {am' : EpochMap32}
    (hw' : WorkerInv envAt w') (hext : ArenaExt w.arena w'.arena)
    (hfv : FVarTableExt w.fvars w'.fvars) (hsa : FVarSameActive w.fvars w'.fvars)
    (hep : w'.curEpoch = w.curEpoch) (htl : w'.taskLimit = w.taskLimit) (htc : w'.taskCaps = w.taskCaps)
    (ham' : am'.Inv (CfkAnnotMemoPred w'.arena numLvls) annotEp) :
    CfkAnnotPost envAt annotEp numLvls w (w', am', fallbackSentinel32) :=
  ⟨hw', hext, hfv, hsa, hep, htl, htc, ham',
    fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩

private theorem cfkAnnotInsertFinish_spec {envAt : UInt32 → Env .anon} {annotEp numLvls : UInt32}
    {w w' : ConIxWorker} {am' : EpochMap32} {canMemo : Bool} {mKey res : UInt32} {E' : Expr .anon}
    (hw' : WorkerInv envAt w') (hext : ArenaExt w.arena w'.arena)
    (hfv : FVarTableExt w.fvars w'.fvars) (hsa : FVarSameActive w.fvars w'.fvars)
    (hep : w'.curEpoch = w.curEpoch) (htl : w'.taskLimit = w.taskLimit) (htc : w'.taskCaps = w.taskCaps)
    (ham' : am'.Inv (CfkAnnotMemoPred w'.arena numLvls) annotEp)
    (hcm0 : canMemo = true → w.fvars.activeDepth = (0 : UInt32))
    (hok : isSentinel32 res = false → ExprDenotes w'.arena res E' ∧ ActiveExpr w'.fvars E' ∧
      E'.allLevelParamsDefined (List.range numLvls.toNat) = true) :
    CfkAnnotPost envAt annotEp numLvls w
      (if isSentinel32 res = true then (w', am', fallbackSentinel32)
       else (w', if canMemo = true then am'.insert mKey res (0 : UInt32) (0 : UInt32) annotEp else am', res)) := by
  cases hs : isSentinel32 res with
  | true =>
    simp only [↓reduceIte]
    exact cfkAnnotPost_fail hw' hext hfv hsa hep htl htc ham'
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hD, hAct, hLP⟩ := hok hs
    refine ⟨hw', hext, hfv, hsa, hep, htl, htc, ?_, fun _ => ⟨E', hD, hAct, hLP⟩⟩
    cases hcm : canMemo with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ham'
    | true =>
      simp only [↓reduceIte]
      have had' : w'.fvars.activeDepth = (0 : UInt32) := by
        rw [hsa.activeDepth_eq, hcm0 hcm]
      exact EpochMap32.insert_inv ham' ⟨hs, E', hD, hasFvar_false_of_activeExpr_zero had' hAct, hLP⟩

private theorem activeSet_after_close_binder {fv1 fvO fv2 fv4 : ScopedFVarTable} {fvId : UInt32}
    (hadOp : fvO.activeDepth.toNat = fv1.activeDepth.toNat + 1)
    (hstkOld : ∀ m, m < fv1.activeDepth.toNat → fvO.activeStack[m]! = fv1.activeStack[m]!)
    (hstkTop : (fvO.activeStack[fv1.activeDepth.toNat]!).toNat = fvId.toNat)
    (hsaO2 : FVarSameActive fvO fv2)
    (hsa14 : FVarSameActive fv1 fv4) :
    ∀ u, ActiveSet fv2 u → u ≠ fvId.toNat → ActiveSet fv4 u := by
  rintro u ⟨m, hm, hget⟩ hne
  have hmOp : m < fvO.activeDepth.toNat := hsaO2.activeDepth_eq ▸ hm
  have hgetOp : (fvO.activeStack[m]!).toNat = u := by rw [← hsaO2.activeStack_eq m hmOp]; exact hget
  have hmLt : m < fv1.activeDepth.toNat := by
    by_cases heq : m = fv1.activeDepth.toNat
    · subst heq; rw [hstkTop] at hgetOp; exact absurd hgetOp.symm hne
    · omega
  exact ⟨m, hsa14.activeDepth_eq ▸ hmLt,
    (congrArg UInt32.toNat (hsa14.activeStack_eq m hmLt)).trans ((congrArg UInt32.toNat (hstkOld m hmLt)).symm.trans hgetOp)⟩

private theorem cfkAnnotAppFinish_spec {envAt : UInt32 → Env .anon}
    (annotEp numLvls : UInt32) (canMemo : Bool) (mKey e a0 a1 f' x' : UInt32)
    {w2 : ConIxWorker} {am2 : EpochMap32} {F0 X0 F' X' : Expr .anon}
    (hw2 : WorkerInv envAt w2)
    (ham2 : am2.Inv (CfkAnnotMemoPred w2.arena numLvls) annotEp)
    (hcm0 : canMemo = true → w2.fvars.activeDepth = (0 : UInt32))
    (hOrig : ExprDenotes w2.arena e (.app F0 X0))
    (hActOrig : ActiveExpr w2.fvars (.app F0 X0))
    (hLPOrig : (Expr.app F0 X0).allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hFD' : ExprDenotes w2.arena f' F') (hActF' : ActiveExpr w2.fvars F')
    (hLPF' : F'.allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hXD' : ExprDenotes w2.arena x' X') (hActX' : ActiveExpr w2.fvars X')
    (hLPX' : X'.allLevelParamsDefined (List.range numLvls.toNat) = true) :
    CfkAnnotPost envAt annotEp numLvls w2 (cfkAnnotAppFinish annotEp canMemo mKey e a0 a1 f' x' w2 am2) := by
  unfold cfkAnnotAppFinish
  cases hSame : (f' == a0 && x' == a1) with
  | true =>
    simp only [↓reduceIte]
    exact cfkAnnotInsertFinish_spec (E' := .app F0 X0) hw2 (ArenaExt.refl _)
      (FVarTableExt.refl _) (FVarSameActive.refl _) rfl rfl rfl ham2 hcm0
      (fun _ => ⟨hOrig, hActOrig, hLPOrig⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmk := mkApp_spec w2.arena f' x' w2.curEpoch hw2.arenaInv hFD' hXD'
    rcases hmkEq : w2.arena.mkApp f' x' w2.curEpoch with ⟨ar', id⟩
    rw [hmkEq] at hmk; dsimp only at hmk ⊢
    obtain ⟨hext3, hi3, hden3⟩ := hmk
    have hw3 := hw2.withArena hext3 hi3
    have ham3 := epochMap32_inv_mono ham2 (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hext3 hp)
    exact cfkAnnotInsertFinish_spec (E' := .app F' X') hw3 hext3
      (FVarTableExt.refl _) (FVarSameActive.refl _) rfl rfl rfl ham3 hcm0
      (fun hns => ⟨hden3 hns, ⟨hActF', hActX'⟩,
        by simp [Expr.allLevelParamsDefined, hLPF', hLPX']⟩)

private theorem cfkAnnotProjFinish_spec {envAt : UInt32 → Env .anon}
    (annotEp numLvls : UInt32) (canMemo : Bool) (mKey e scid fIdx sub sub' : UInt32)
    {w1 : ConIxWorker} {am1 : EpochMap32} {Sub Sub' : Expr .anon}
    (hw1 : WorkerInv envAt w1)
    (ham1 : am1.Inv (CfkAnnotMemoPred w1.arena numLvls) annotEp)
    (hcm0 : canMemo = true → w1.fvars.activeDepth = (0 : UInt32))
    (hOrig : ExprDenotes w1.arena e (.proj (w1.arena.env.keyOfCid scid) fIdx.toNat Sub))
    (hActOrig : ActiveExpr w1.fvars (.proj (w1.arena.env.keyOfCid scid) fIdx.toNat Sub))
    (hLPOrig : (Expr.proj (w1.arena.env.keyOfCid scid) fIdx.toNat Sub).allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hSubD' : ExprDenotes w1.arena sub' Sub') (hActSub' : ActiveExpr w1.fvars Sub')
    (hLPSub' : Sub'.allLevelParamsDefined (List.range numLvls.toNat) = true) :
    CfkAnnotPost envAt annotEp numLvls w1 (cfkAnnotProjFinish annotEp canMemo mKey e scid fIdx sub sub' w1 am1) := by
  unfold cfkAnnotProjFinish
  cases hSame : (sub' == sub) with
  | true =>
    simp only [↓reduceIte]
    exact cfkAnnotInsertFinish_spec (E' := .proj (w1.arena.env.keyOfCid scid) fIdx.toNat Sub)
      hw1 (ArenaExt.refl _) (FVarTableExt.refl _) (FVarSameActive.refl _) rfl rfl rfl ham1 hcm0
      (fun _ => ⟨hOrig, hActOrig, hLPOrig⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmk := mkProj_spec w1.arena scid fIdx sub' w1.curEpoch hw1.arenaInv hSubD'
    rcases hmkEq : w1.arena.mkProj scid fIdx sub' w1.curEpoch with ⟨ar', id⟩
    rw [hmkEq] at hmk; dsimp only at hmk ⊢
    obtain ⟨hext2, hi2, hden2⟩ := hmk
    have hw2 := hw1.withArena hext2 hi2
    have ham2 := epochMap32_inv_mono ham1 (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hext2 hp)
    exact cfkAnnotInsertFinish_spec (E' := .proj (w1.arena.env.keyOfCid scid) fIdx.toNat Sub')
      hw2 hext2 (FVarTableExt.refl _) (FVarSameActive.refl _) rfl rfl rfl ham2 hcm0
      (fun hns => ⟨hden2 hns, hActSub', hLPSub'⟩)

private theorem cfkAnnotOpenBody_spec {envAt : UInt32 → Env .anon}
    (wmFuel : Nat) (hwmFuel : wmFuel < 2 ^ 32)
    {w1 : ConIxWorker} {ty' body : ExprId} {domIsProp : Bool} {Ty' Bd : Expr .anon}
    (hw1 : WorkerInv envAt w1)
    (hTyD' : ExprDenotes w1.arena ty' Ty')
    (hBd : ExprDenotes w1.arena body Bd)
    (hDomProp : domIsProp = true → TypeSortPropSpec w1.arena.env Ty') :
    CfkAnnotOpenPost envAt w1 Ty' Bd (cfkAnnotOpenBody wmFuel w1 ty' body domIsProp) := by
  unfold cfkAnnotOpenBody
  have hOpen := openBinder_spec (isPrf := domIsProp)
    hw1.arenaInv hw1.fvarValid hw1.fvarChain hw1.fvarEntries hTyD' hDomProp
  rcases hrOp : w1.fvars.openBinder w1.arena ty' w1.curEpoch domIsProp with ⟨fv1, openRes⟩
  rw [hrOp] at hOpen; dsimp only at hOpen ⊢
  obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
  cases hsOp : isSentinel32 openRes.fvarExpr with
  | true =>
    simp only [↓reduceIte]
    have hwOp := (hw1.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp
    exact ⟨hwOp, hextOp, hfvExtOp, rfl, rfl, rfl, fun _ => hFailOp hsOp ▸ FVarSameActive.refl _,
      fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hadOp, hstkOld, hstkTop, _, _, hltOp, _, hfvExprD, hsaClose⟩ := hOkOp hsOp
    have hInst := wmInst1_sound wmFuel openRes.arena w1.wm body openRes.fvarExpr w1.curEpoch
      hiOp hw1.wmWF (hBd.mono hextOp) hfvExprD hwmFuel
    rcases hrIn : wmInst1 wmFuel openRes.arena w1.wm body openRes.fvarExpr w1.curEpoch with ⟨ar2, wm2, bodyOpen⟩
    rw [hrIn] at hInst; dsimp only at hInst ⊢
    obtain ⟨hextIn, hiIn, hwmIn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hInOk⟩ := hInst
    have hwOpen : WorkerInv envAt { w1 with arena := ar2, wm := wm2, fvars := fv1 } :=
      ((hw1.withArena (hextOp.trans hextIn) hiIn).withWm hwmIn).withFVars
        hfvExtOp hsvOp hacOp (hentOp.mono hextIn)
    cases hsIn : isSentinel32 bodyOpen with
    | true =>
      simp only [↓reduceIte]
      have ⟨hsvC, hacC, hentC, hfvC⟩ := closeBinder_spec hwOpen.fvarValid hwOpen.fvarChain hwOpen.fvarEntries
      exact ⟨hwOpen.withFVars hfvC hsvC hacC hentC, hextOp.trans hextIn, hfvExtOp.trans hfvC,
        rfl, rfl, rfl, fun _ => hsaClose,
        fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hwOpen, hextOp.trans hextIn, hfvExtOp, rfl, rfl, rfl,
        fun h => by rw [hsIn] at h; exact Bool.noConfusion h,
        fun _ => ⟨hadOp, hstkOld, congrArg UInt32.toNat hstkTop, hltOp, hsaClose, hInOk hsIn⟩⟩

private theorem cfkAnnotForallEFinish_spec {envAt : UInt32 → Env .anon}
    (annotEp numLvls : UInt32) (inferFuel wmFuel : Nat) (hwmFuel : wmFuel < 2 ^ 32)
    (canMemo : Bool) (mKey ty' fvId : UInt32)
    {w1 wO w2 : ConIxWorker} {am2 : EpochMap32} {b' : ExprId} {Ty' : Expr .anon}
    (hext1O : ArenaExt w1.arena wO.arena) (hfv1O : FVarTableExt w1.fvars wO.fvars)
    (hep1O : wO.curEpoch = w1.curEpoch) (htl1O : wO.taskLimit = w1.taskLimit) (htc1O : wO.taskCaps = w1.taskCaps)
    (hadOp : wO.fvars.activeDepth.toNat = w1.fvars.activeDepth.toNat + 1)
    (hstkOld : ∀ m, m < w1.fvars.activeDepth.toNat → wO.fvars.activeStack[m]! = w1.fvars.activeStack[m]!)
    (hstkTop : (wO.fvars.activeStack[w1.fvars.activeDepth.toNat]!).toNat = fvId.toNat)
    (hltOp : ∀ u, ActiveSet w1.fvars u → u < fvId.toNat)
    (hsaClose : FVarSameActive w1.fvars wO.fvars.closeBinder)
    (hTyD' : ExprDenotes w1.arena ty' Ty') (hActTy' : ActiveExpr w1.fvars Ty')
    (hLPTy' : Ty'.allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hcm0 : canMemo = true → w1.fvars.activeDepth = (0 : UInt32))
    (hp2 : CfkAnnotPost envAt annotEp numLvls wO (w2, am2, b')) :
    CfkAnnotPost envAt annotEp numLvls w1
      (cfkAnnotForallEFinish annotEp numLvls inferFuel wmFuel canMemo mKey ty' fvId w2 am2 b') := by
  unfold cfkAnnotForallEFinish
  have hext12 := hext1O.trans hp2.arenaExt
  have hfv12 := hfv1O.trans hp2.fvarExt
  have hsa2C : FVarSameActive w1.fvars w2.fvars.closeBinder :=
    hsaClose.trans (fvarSameActive_closeBinder hp2.fvarSameActive)
  have hep12 := hp2.curEpochEq.trans hep1O
  have htl12 := hp2.taskLimitEq.trans htl1O
  have htc12 := hp2.taskCapsEq.trans htc1O
  cases hsb : isSentinel32 b' with
  | true =>
    simp only [↓reduceIte]
    have ⟨hsvC, hacC, hentC, hfvC⟩ := closeBinder_spec hp2.workerInv.fvarValid hp2.workerInv.fvarChain hp2.workerInv.fvarEntries
    exact cfkAnnotPost_fail (hp2.workerInv.withFVars hfvC hsvC hacC hentC)
      hext12 (hfv12.trans hfvC) hsa2C hep12 htl12 htc12 hp2.amInv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨B', hBD', hActB', hLPB'⟩ := hp2.resOk hsb
    have hPwStep := cfkAnnotForallEPw_spec inferFuel hp2.workerInv hBD' hActB'
    rcases hrPw : cfkAnnotForallEPw inferFuel w2 b' with ⟨w3, pw⟩
    rw [hrPw] at hPwStep; dsimp only at hPwStep ⊢
    obtain ⟨hw3, hext3, hfvExt3, hsa3, hep3, htl3, htc3⟩ := hPwStep
    have hext13 := hext12.trans hext3
    have hfv13 := hfv12.trans hfvExt3
    have ham3 := epochMap32_inv_mono hp2.amInv (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hext3 hp)
    have ⟨hsvC, hacC, hentC, hfvC⟩ := closeBinder_spec hw3.fvarValid hw3.fvarChain hw3.fvarEntries
    let w4 := { w3 with fvars := w3.fvars.closeBinder }
    have hw4 : WorkerInv envAt w4 := hw3.withFVars hfvC hsvC hacC hentC
    have hsa3C : FVarSameActive w1.fvars w4.fvars := hsa2C.trans (fvarSameActive_closeBinder hsa3)
    have hep13 := hep3.trans hep12
    have htl13 := htl3.trans htl12
    have htc13 := htc3.trans htc12
    cases hpwBad : (!pwCodeValid pw || !pwCodeParamsBounded pw numLvls) with
    | true =>
      simp only [↓reduceIte]
      exact cfkAnnotPost_fail hw4 hext13 (hfv13.trans hfvC) hsa3C hep13 htl13 htc13 ham3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpvB, hpbB⟩ := Bool.or_eq_false_iff.mp hpwBad
      have hpv : pwCodeValid pw = true := by cases hb : pwCodeValid pw <;> simp [hb] at hpvB ⊢
      have hpb : pwCodeParamsBounded pw numLvls = true := by cases hb : pwCodeParamsBounded pw numLvls <;> simp [hb] at hpbB ⊢
      have hpwLt256 : pw.toNat < 256 := by
        have h251 : (251 : UInt32).toNat = 251 := by decide
        have := (u32Lt_eq_true _ _).mp (Bool.and_eq_true_iff.mp hpv).2; omega
      have hpwDefR : (decodePwCode8 pw).paramsDefined (List.range numLvls.toNat) = true := by
        have h0 := pwCodeParamsBounded_spec hpv hpb; rwa [u32_and_0xff hpwLt256] at h0
      have hAbs := wmAbstract1_sound fvId w4.curEpoch wmFuel w4.arena 0 b'
        hw4.arenaInv (hBD'.mono hext3) (by change 0 + wmFuel < 2 ^ 32; omega)
      rcases hrAbs : wmAbstract1 fvId w4.curEpoch wmFuel w4.arena 0 b' with ⟨ar3, bAbs⟩
      rw [hrAbs] at hAbs; dsimp only at hAbs ⊢
      obtain ⟨hextAbs, hiAbs, hAbsOk⟩ := hAbs
      have hw4a := hw4.withArena hextAbs hiAbs
      have ham4a := epochMap32_inv_mono ham3 (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hextAbs hp)
      cases hsAbs : isSentinel32 bAbs with
      | true =>
        simp only [↓reduceIte]
        exact cfkAnnotPost_fail hw4a (hext13.trans hextAbs) (hfv13.trans hfvC) hsa3C hep13 htl13 htc13 ham4a
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hBAbsD := hAbsOk hsAbs
        have hTy4 : ExprDenotes ar3 ty' Ty' := hTyD'.mono (hext13.trans hextAbs)
        have hmk := mkForallE_spec ar3 ty' bAbs pw w4.curEpoch hiAbs hTy4 hBAbsD hpwLt256
        rcases hmkEq : ar3.mkForallE ty' bAbs pw w4.curEpoch with ⟨ar4, res⟩
        rw [hmkEq] at hmk; dsimp only at hmk ⊢
        obtain ⟨hextMk, hiMk, hdenMk⟩ := hmk
        have hw5 := hw4a.withArena hextMk hiMk
        have ham5 := epochMap32_inv_mono ham4a (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hextMk hp)
        have hCloseAct := activeSet_after_close_binder hadOp hstkOld hstkTop hp2.fvarSameActive hsa3C
        exact cfkAnnotInsertFinish_spec (E' := .forallE Ty' (B'.abstract1 fvId.toNat 0) { pw := decodePwCode8 pw })
          hw5 ((hext13.trans hextAbs).trans hextMk) (hfv13.trans hfvC) hsa3C hep13 htl13 htc13 ham5 hcm0
          (fun hns => ⟨hdenMk hns,
            ⟨cfkAnnotSameActiveSub hsa3C hActTy', activeExpr_of_abstract1 hActB' hCloseAct
              (fun u hu => by
                by_cases heq : u = fvId.toNat
                · omega
                · exact Nat.le_of_lt (hltOp u (activeSet_of_sameActive_rev hsa3C (hCloseAct u hu heq)))) 0⟩,
            by simp [Expr.allLevelParamsDefined, hLPTy',
              expr_abstract1_allLevelParamsDefined (List.range numLvls.toNat) _ B' 0 hLPB', hpwDefR]⟩)

private theorem cfkAnnotLamFinish_spec {envAt : UInt32 → Env .anon}
    (annotEp numLvls : UInt32) (inferFuel wmFuel : Nat) (hwmFuel : wmFuel < 2 ^ 32)
    (canMemo : Bool) (mKey ty' fvId : UInt32) (expectProp : Bool)
    {w1 wO w2 : ConIxWorker} {am2 : EpochMap32} {b' : ExprId} {Ty' : Expr .anon}
    (hext1O : ArenaExt w1.arena wO.arena) (hfv1O : FVarTableExt w1.fvars wO.fvars)
    (hep1O : wO.curEpoch = w1.curEpoch) (htl1O : wO.taskLimit = w1.taskLimit) (htc1O : wO.taskCaps = w1.taskCaps)
    (hadOp : wO.fvars.activeDepth.toNat = w1.fvars.activeDepth.toNat + 1)
    (hstkOld : ∀ m, m < w1.fvars.activeDepth.toNat → wO.fvars.activeStack[m]! = w1.fvars.activeStack[m]!)
    (hstkTop : (wO.fvars.activeStack[w1.fvars.activeDepth.toNat]!).toNat = fvId.toNat)
    (hltOp : ∀ u, ActiveSet w1.fvars u → u < fvId.toNat)
    (hsaClose : FVarSameActive w1.fvars wO.fvars.closeBinder)
    (hTyD' : ExprDenotes w1.arena ty' Ty') (hActTy' : ActiveExpr w1.fvars Ty')
    (hLPTy' : Ty'.allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hcm0 : canMemo = true → w1.fvars.activeDepth = (0 : UInt32))
    (hp2 : CfkAnnotPost envAt annotEp numLvls wO (w2, am2, b')) :
    CfkAnnotPost envAt annotEp numLvls w1
      (cfkAnnotLamFinish annotEp numLvls inferFuel wmFuel canMemo mKey ty' fvId expectProp w2 am2 b') := by
  unfold cfkAnnotLamFinish
  have hext12 := hext1O.trans hp2.arenaExt
  have hfv12 := hfv1O.trans hp2.fvarExt
  have hsa2C : FVarSameActive w1.fvars w2.fvars.closeBinder :=
    hsaClose.trans (fvarSameActive_closeBinder hp2.fvarSameActive)
  have hep12 := hp2.curEpochEq.trans hep1O
  have htl12 := hp2.taskLimitEq.trans htl1O
  have htc12 := hp2.taskCapsEq.trans htc1O
  cases hsb : isSentinel32 b' with
  | true =>
    simp only [↓reduceIte]
    have ⟨hsvC, hacC, hentC, hfvC⟩ := closeBinder_spec hp2.workerInv.fvarValid hp2.workerInv.fvarChain hp2.workerInv.fvarEntries
    exact cfkAnnotPost_fail (hp2.workerInv.withFVars hfvC hsvC hacC hentC)
      hext12 (hfv12.trans hfvC) hsa2C hep12 htl12 htc12 hp2.amInv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨B', hBD', hActB', hLPB'⟩ := hp2.resOk hsb
    have hPwStep := cfkAnnotLamPw_spec inferFuel expectProp hp2.workerInv hBD' hActB'
    rcases hrPw : cfkAnnotLamPw inferFuel w2 b' expectProp with ⟨w3, pw⟩
    rw [hrPw] at hPwStep; dsimp only at hPwStep ⊢
    obtain ⟨hw3, hext3, hfvExt3, hsa3, hep3, htl3, htc3⟩ := hPwStep
    have hext13 := hext12.trans hext3
    have hfv13 := hfv12.trans hfvExt3
    have ham3 := epochMap32_inv_mono hp2.amInv (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hext3 hp)
    have ⟨hsvC, hacC, hentC, hfvC⟩ := closeBinder_spec hw3.fvarValid hw3.fvarChain hw3.fvarEntries
    let w4 := { w3 with fvars := w3.fvars.closeBinder }
    have hw4 : WorkerInv envAt w4 := hw3.withFVars hfvC hsvC hacC hentC
    have hsa3C : FVarSameActive w1.fvars w4.fvars := hsa2C.trans (fvarSameActive_closeBinder hsa3)
    have hep13 := hep3.trans hep12
    have htl13 := htl3.trans htl12
    have htc13 := htc3.trans htc12
    cases hpwBad : (!pwCodeValid pw || !pwCodeParamsBounded pw numLvls) with
    | true =>
      simp only [↓reduceIte]
      exact cfkAnnotPost_fail hw4 hext13 (hfv13.trans hfvC) hsa3C hep13 htl13 htc13 ham3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpvB, hpbB⟩ := Bool.or_eq_false_iff.mp hpwBad
      have hpv : pwCodeValid pw = true := by cases hb : pwCodeValid pw <;> simp [hb] at hpvB ⊢
      have hpb : pwCodeParamsBounded pw numLvls = true := by cases hb : pwCodeParamsBounded pw numLvls <;> simp [hb] at hpbB ⊢
      have hpwLt256 : pw.toNat < 256 := by
        have h251 : (251 : UInt32).toNat = 251 := by decide
        have := (u32Lt_eq_true _ _).mp (Bool.and_eq_true_iff.mp hpv).2; omega
      have hpwDefR : (decodePwCode8 pw).paramsDefined (List.range numLvls.toNat) = true := by
        have h0 := pwCodeParamsBounded_spec hpv hpb; rwa [u32_and_0xff hpwLt256] at h0
      have hAbs := wmAbstract1_sound fvId w4.curEpoch wmFuel w4.arena 0 b'
        hw4.arenaInv (hBD'.mono hext3) (by change 0 + wmFuel < 2 ^ 32; omega)
      rcases hrAbs : wmAbstract1 fvId w4.curEpoch wmFuel w4.arena 0 b' with ⟨ar3, bAbs⟩
      rw [hrAbs] at hAbs; dsimp only at hAbs ⊢
      obtain ⟨hextAbs, hiAbs, hAbsOk⟩ := hAbs
      have hw4a := hw4.withArena hextAbs hiAbs
      have ham4a := epochMap32_inv_mono ham3 (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hextAbs hp)
      cases hsAbs : isSentinel32 bAbs with
      | true =>
        simp only [↓reduceIte]
        exact cfkAnnotPost_fail hw4a (hext13.trans hextAbs) (hfv13.trans hfvC) hsa3C hep13 htl13 htc13 ham4a
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hBAbsD := hAbsOk hsAbs
        have hTy4 : ExprDenotes ar3 ty' Ty' := hTyD'.mono (hext13.trans hextAbs)
        have hmk := mkLam_spec ar3 ty' bAbs pw w4.curEpoch hiAbs hTy4 hBAbsD hpwLt256
        rcases hmkEq : ar3.mkLam ty' bAbs pw w4.curEpoch with ⟨ar4, res⟩
        rw [hmkEq] at hmk; dsimp only at hmk ⊢
        obtain ⟨hextMk, hiMk, hdenMk⟩ := hmk
        have hw5 := hw4a.withArena hextMk hiMk
        have ham5 := epochMap32_inv_mono ham4a (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hextMk hp)
        have hCloseAct := activeSet_after_close_binder hadOp hstkOld hstkTop hp2.fvarSameActive hsa3C
        exact cfkAnnotInsertFinish_spec (E' := .lam Ty' (B'.abstract1 fvId.toNat 0) { pw := decodePwCode8 pw })
          hw5 ((hext13.trans hextAbs).trans hextMk) (hfv13.trans hfvC) hsa3C hep13 htl13 htc13 ham5 hcm0
          (fun hns => ⟨hdenMk hns,
            ⟨cfkAnnotSameActiveSub hsa3C hActTy', activeExpr_of_abstract1 hActB' hCloseAct
              (fun u hu => by
                by_cases heq : u = fvId.toNat
                · omega
                · exact Nat.le_of_lt (hltOp u (activeSet_of_sameActive_rev hsa3C (hCloseAct u hu heq)))) 0⟩,
            by simp [Expr.allLevelParamsDefined, hLPTy',
              expr_abstract1_allLevelParamsDefined (List.range numLvls.toNat) _ B' 0 hLPB', hpwDefR]⟩)

private theorem cfkAnnotLetEFinish_spec {envAt : UInt32 → Env .anon}
    (annotEp numLvls : UInt32) (wmFuel : Nat) (hwmFuel : wmFuel < 2 ^ 32)
    (canMemo : Bool) (mKey ty' v' fvId : UInt32)
    {w2 wO w3 : ConIxWorker} {am3 : EpochMap32} {b' : ExprId} {Ty' V' : Expr .anon}
    (hext2O : ArenaExt w2.arena wO.arena) (hfv2O : FVarTableExt w2.fvars wO.fvars)
    (hep2O : wO.curEpoch = w2.curEpoch) (htl2O : wO.taskLimit = w2.taskLimit) (htc2O : wO.taskCaps = w2.taskCaps)
    (hadOp : wO.fvars.activeDepth.toNat = w2.fvars.activeDepth.toNat + 1)
    (hstkOld : ∀ m, m < w2.fvars.activeDepth.toNat → wO.fvars.activeStack[m]! = w2.fvars.activeStack[m]!)
    (hstkTop : (wO.fvars.activeStack[w2.fvars.activeDepth.toNat]!).toNat = fvId.toNat)
    (hltOp : ∀ u, ActiveSet w2.fvars u → u < fvId.toNat)
    (hsaClose : FVarSameActive w2.fvars wO.fvars.closeBinder)
    (hTyD2 : ExprDenotes w2.arena ty' Ty') (hActTy2 : ActiveExpr w2.fvars Ty')
    (hLPTy' : Ty'.allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hVD' : ExprDenotes w2.arena v' V') (hActV' : ActiveExpr w2.fvars V')
    (hLPV' : V'.allLevelParamsDefined (List.range numLvls.toNat) = true)
    (hcm0 : canMemo = true → w2.fvars.activeDepth = (0 : UInt32))
    (hp3 : CfkAnnotPost envAt annotEp numLvls wO (w3, am3, b')) :
    CfkAnnotPost envAt annotEp numLvls w2
      (cfkAnnotLetEFinish annotEp wmFuel canMemo mKey ty' v' fvId w3 am3 b') := by
  unfold cfkAnnotLetEFinish
  have hext23 := hext2O.trans hp3.arenaExt
  have hfv23 := hfv2O.trans hp3.fvarExt
  have ⟨hsvC, hacC, hentC, hfvC⟩ := closeBinder_spec hp3.workerInv.fvarValid hp3.workerInv.fvarChain hp3.workerInv.fvarEntries
  let w4 := { w3 with fvars := w3.fvars.closeBinder }
  have hw4 : WorkerInv envAt w4 := hp3.workerInv.withFVars hfvC hsvC hacC hentC
  have hsa3C : FVarSameActive w2.fvars w4.fvars :=
    hsaClose.trans (fvarSameActive_closeBinder hp3.fvarSameActive)
  have hep23 := hp3.curEpochEq.trans hep2O
  have htl23 := hp3.taskLimitEq.trans htl2O
  have htc23 := hp3.taskCapsEq.trans htc2O
  cases hsb : isSentinel32 b' with
  | true =>
    simp only [↓reduceIte]
    exact cfkAnnotPost_fail hw4 hext23 (hfv23.trans hfvC) hsa3C hep23 htl23 htc23 hp3.amInv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨B', hBD', hActB', hLPB'⟩ := hp3.resOk hsb
    have hAbs := wmAbstract1_sound fvId w4.curEpoch wmFuel w4.arena 0 b'
      hw4.arenaInv hBD' (by change 0 + wmFuel < 2 ^ 32; omega)
    rcases hrAbs : wmAbstract1 fvId w4.curEpoch wmFuel w4.arena 0 b' with ⟨ar3, bAbs⟩
    rw [hrAbs] at hAbs; dsimp only at hAbs ⊢
    obtain ⟨hextAbs, hiAbs, hAbsOk⟩ := hAbs
    have hw4a := hw4.withArena hextAbs hiAbs
    have ham4a := epochMap32_inv_mono hp3.amInv (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hextAbs hp)
    cases hsAbs : isSentinel32 bAbs with
    | true =>
      simp only [↓reduceIte]
      exact cfkAnnotPost_fail hw4a (hext23.trans hextAbs) (hfv23.trans hfvC) hsa3C hep23 htl23 htc23 ham4a
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hBAbsD := hAbsOk hsAbs
      have hext24 := hext23.trans hextAbs
      have hmk := mkLetE_spec ar3 ty' v' bAbs w4.curEpoch hiAbs (hTyD2.mono hext24) (hVD'.mono hext24) hBAbsD
      rcases hmkEq : ar3.mkLetE ty' v' bAbs w4.curEpoch with ⟨ar4, res⟩
      rw [hmkEq] at hmk; dsimp only at hmk ⊢
      obtain ⟨hextMk, hiMk, hdenMk⟩ := hmk
      have hw5 := hw4a.withArena hextMk hiMk
      have ham5 := epochMap32_inv_mono ham4a (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hextMk hp)
      have hCloseAct := activeSet_after_close_binder hadOp hstkOld hstkTop hp3.fvarSameActive hsa3C
      exact cfkAnnotInsertFinish_spec (E' := .letE Ty' V' (B'.abstract1 fvId.toNat 0) default)
        hw5 (hext24.trans hextMk) (hfv23.trans hfvC) hsa3C hep23 htl23 htc23 ham5 hcm0
        (fun hns => ⟨hdenMk hns,
          ⟨cfkAnnotSameActiveSub hsa3C hActTy2, cfkAnnotSameActiveSub hsa3C hActV',
           activeExpr_of_abstract1 hActB' hCloseAct
             (fun u hu => by
               by_cases heq : u = fvId.toNat
               · omega
               · exact Nat.le_of_lt (hltOp u (activeSet_of_sameActive_rev hsa3C (hCloseAct u hu heq)))) 0⟩,
          by simp [Expr.allLevelParamsDefined, hLPTy', hLPV',
            expr_abstract1_allLevelParamsDefined (List.range numLvls.toNat) _ B' 0 hLPB']⟩)

private theorem cfkAnnotateScratchGoParam_sound {envAt : UInt32 → Env .anon}
    (inferFuel wmFuel : Nat) (hwmFuel : wmFuel < 2 ^ 32) (annotEp maxScr numLvls : UInt32) :
    ∀ (fuel : Nat) (w : ConIxWorker) (am : EpochMap32) (e : ExprId) (expectProp : Bool) {E : Expr .anon},
      WorkerInv envAt w →
      am.Inv (CfkAnnotMemoPred w.arena numLvls) annotEp →
      ExprDenotes w.arena e E →
      ActiveExpr w.fvars E →
      E.allLevelParamsDefined (List.range numLvls.toNat) = true →
      CfkAnnotPost envAt annotEp numLvls w
        (cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am e expectProp) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w am e _ E hw ham _ _ _
    rw [cfkAnnotateScratchGoParam_zero]
    exact cfkAnnotPost_fail hw (ArenaExt.refl _) (FVarTableExt.refl _) (FVarSameActive.refl _) rfl rfl rfl ham
  | succ fuel ih =>
    intro w am e expectProp E hw ham hE hAct hLP
    rw [cfkAnnotateScratchGoParam_succ]
    by_cases hStop : (!isValidHandle32 e || w.arena.needsReset || u32Le maxScr w.arena.scratchExprs.exprCount) = true
    · rw [my_if_pos hStop]
      exact cfkAnnotPost_fail hw (ArenaExt.refl _) (FVarTableExt.refl _) (FVarSameActive.refl _) rfl rfl rfl ham
    rw [my_if_neg hStop]
    extract_lets t canMemo mKey hit a0 a1 fIdx sub
    by_cases hAtom : (t == etagBVar || t == etagFVar || t == etagSort ||
        isConstTag t || isNatTag t || t == etagStrLit) = true
    · rw [my_if_pos hAtom]
      exact ⟨hw, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl, ham,
        fun _ => ⟨E, hE, hAct, hLP⟩⟩
    rw [my_if_neg hAtom]
    have hcm0 : canMemo = true → w.fvars.activeDepth = (0 : UInt32) := fun h =>
      (beqU32_eq_true _ _).mp (Bool.and_eq_true_iff.mp h).1
    by_cases hHit : (hit != notFound32) = true
    · rw [my_if_pos hHit]
      have hcmT : canMemo = true := by
        cases hb : canMemo with
        | true => rfl
        | false =>
          have h1 : hit = notFound32 := by show (if canMemo = true then _ else notFound32) = _; rw [my_if_neg (by rw [hb]; decide)]
          rw [h1] at hHit; exact absurd hHit (by decide)
      have hHitEq : hit = am.getSessionRaw mKey annotEp := by
        show (if canMemo = true then _ else notFound32) = _; exact my_if_pos hcmT
      rw [hHitEq] at hHit ⊢
      have hne : am.getSessionRaw mKey annotEp ≠ notFound32 := (bneU32_eq_true _ _).mp hHit
      obtain ⟨_, _, _, E', hD', hfv', hLP'⟩ := epochMap32_getSessionRaw_sound ham mKey hne
      exact ⟨hw, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl, ham,
        fun _ => ⟨E', hD', fVarsOrdered_of_not_hasFvar _ hfv', hLP'⟩⟩
    rw [my_if_neg hHit]
    -- Case 1: `etagApp`
    by_cases htApp : (t == etagApp) = true
    · rw [my_if_pos htApp]
      have htEq : w.arena.exprTag e = etagApp := (beqU32_eq_true _ _).mp htApp
      cases hE with
      | @app _ a0' a1' F0 X0 hrApp _ ha0 ha1 hF hX =>
        have ha0Eq : a0 = a0' := ha0
        have ha1Eq : a1 = a1' := ha1
        rw [ha0Eq, ha1Eq]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLP
        have hp1 := ih w am a0' expectProp hw ham hF hAct.1 hLP.1
        rcases hr1 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0' expectProp with ⟨w1, am1, f'⟩
        rw [hr1] at hp1; dsimp only
        cases hsf : isSentinel32 f' with
        | true =>
          simp only [↓reduceIte]
          exact cfkAnnotPost_fail hp1.workerInv hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
            hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq hp1.amInv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨F', hFD', hActF', hLPF'⟩ := hp1.resOk hsf
          have hp2 := ih w1 am1 a1' (appArgIsProofSlot w1.arena f') hp1.workerInv hp1.amInv
            (hX.mono hp1.arenaExt) (cfkAnnotSameActiveSub hp1.fvarSameActive hAct.2) hLP.2
          rcases hr2 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w1 am1 a1' (appArgIsProofSlot w1.arena f') with ⟨w2, am2, x'⟩
          rw [hr2] at hp2; dsimp only
          have hext12 := hp1.arenaExt.trans hp2.arenaExt
          have hfv12 := hp1.fvarExt.trans hp2.fvarExt
          have hsa12 := hp1.fvarSameActive.trans hp2.fvarSameActive
          cases hsx : isSentinel32 x' with
          | true =>
            simp only [↓reduceIte]
            exact cfkAnnotPost_fail hp2.workerInv hext12 hfv12 hsa12
              (hp2.curEpochEq.trans hp1.curEpochEq) (hp2.taskLimitEq.trans hp1.taskLimitEq)
              (hp2.taskCapsEq.trans hp1.taskCapsEq) hp2.amInv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨X', hXD', hActX', hLPX'⟩ := hp2.resOk hsx
            exact cfkAnnotPost_prepend hext12 hfv12 hsa12
              (hp2.curEpochEq.trans hp1.curEpochEq) (hp2.taskLimitEq.trans hp1.taskLimitEq)
              (hp2.taskCapsEq.trans hp1.taskCapsEq)
              (cfkAnnotAppFinish_spec annotEp numLvls canMemo mKey e a0' a1' f' x' hp2.workerInv hp2.amInv
                (fun hcm => by rw [hsa12.activeDepth_eq, hcm0 hcm])
                ((ExprDenotes.app hrApp htEq ha0 ha1 hF hX).mono hext12)
                (cfkAnnotSameActiveSub hsa12 hAct) (by simp [Expr.allLevelParamsDefined, hLP.1, hLP.2])
                (hFD'.mono hp2.arenaExt) (cfkAnnotSameActiveSub hp2.fvarSameActive hActF') hLPF'
                hXD' hActX' hLPX')
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [htEq] at ht'; exact absurd ht' (by decide)
    rw [my_if_neg htApp]
    -- Case 2: `etagProj`
    by_cases htProj : (t == etagProj) = true
    · rw [my_if_pos htProj]
      have htEq : w.arena.exprTag e = etagProj := (beqU32_eq_true _ _).mp htProj
      cases hE with
      | @proj _ scid ex fidx sub0 Sub hrP _ ha0 ha1 hex hx0 hx1 hSub =>
        have ha0Eq : a0 = scid := ha0
        have ha1Eq : a1 = ex := ha1
        have hfIdxEq : fIdx = fidx := by change w.arena.extra0At a1 = fidx; rw [ha1Eq]; exact hx0
        have hSubEq : sub = sub0 := by change w.arena.extra1At a1 = sub0; rw [ha1Eq]; exact hx1
        rw [ha0Eq, hfIdxEq, hSubEq]
        have hp1 := ih w am sub0 false hw ham hSub hAct hLP
        rcases hr1 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am sub0 false with ⟨w1, am1, sub'⟩
        rw [hr1] at hp1; dsimp only
        cases hss : isSentinel32 sub' with
        | true =>
          simp only [↓reduceIte]
          exact cfkAnnotPost_fail hp1.workerInv hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
            hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq hp1.amInv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Sub', hSubD', hActSub', hLPSub'⟩ := hp1.resOk hss
          have hOrig1 : ExprDenotes w1.arena e (.proj (w1.arena.env.keyOfCid scid) fidx.toNat Sub) := by
            rw [hp1.arenaExt.env_eq_get]
            exact (ExprDenotes.proj hrP htEq ha0 ha1 hex hx0 hx1 hSub).mono hp1.arenaExt
          exact cfkAnnotPost_prepend hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
            hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq
            (cfkAnnotProjFinish_spec annotEp numLvls canMemo mKey e scid fidx sub0 sub' hp1.workerInv hp1.amInv
              (fun hcm => by rw [hp1.fvarSameActive.activeDepth_eq, hcm0 hcm])
              hOrig1 (cfkAnnotSameActiveSub hp1.fvarSameActive hAct)
              (by show Sub.allLevelParamsDefined (List.range numLvls.toNat) = true; exact hLP)
              hSubD' hActSub' hLPSub')
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ => rw [htEq] at ht'; exact absurd ht' (by decide)
    rw [my_if_neg htProj]
    -- Case 3: `etagForallE`
    by_cases htFa : (t == etagForallE) = true
    · rw [my_if_pos htFa]
      have htEq : w.arena.exprTag e = etagForallE := (beqU32_eq_true _ _).mp htFa
      cases hE with
      | @forallE _ tyId bdId Ty Bd hrF _ ha0 ha1 hTy hBd =>
        have ha0Eq : a0 = tyId := ha0
        have ha1Eq : a1 = bdId := ha1
        rw [ha0Eq, ha1Eq]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLP
        have hp1 := ih w am tyId false hw ham hTy hAct.1 hLP.1.1
        rcases hr1 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am tyId false with ⟨w1, am1, ty'⟩
        rw [hr1] at hp1; dsimp only
        cases hst : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact cfkAnnotPost_fail hp1.workerInv hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
            hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq hp1.amInv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Ty', hTyD', hActTy', hLPTy'⟩ := hp1.resOk hst
          have hOp := cfkAnnotOpenBody_spec wmFuel hwmFuel hp1.workerInv hTyD' (hBd.mono hp1.arenaExt)
            (fun hp => isTypeSortPropArena_denotes_spec hTyD' hp)
          rcases hrOp : cfkAnnotOpenBody wmFuel w1 ty' bdId (isTypeSortPropArena w1.arena ty') with ⟨wO, fvId, bodyOpen⟩
          rw [hrOp] at hOp; dsimp only at hOp ⊢
          have hamO := epochMap32_inv_mono hp1.amInv (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hOp.arenaExt hp)
          cases hsOp : isSentinel32 bodyOpen with
          | true =>
            simp only [↓reduceIte]
            exact cfkAnnotPost_fail hOp.workerInv (hp1.arenaExt.trans hOp.arenaExt)
              (hp1.fvarExt.trans hOp.fvarExt) (hp1.fvarSameActive.trans (hOp.failSameActive hsOp))
              (hOp.curEpochEq.trans hp1.curEpochEq) (hOp.taskLimitEq.trans hp1.taskLimitEq)
              (hOp.taskCapsEq.trans hp1.taskCapsEq) hamO
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hadOp, hstkOld, hstkTop, hltOp, hsaClose, hBOpD⟩ := hOp.okSpec hsOp
            dsimp only at hadOp hstkOld hstkTop hltOp hsaClose hBOpD
            have hSubOp : ∀ u, ActiveSet w1.fvars u → ActiveSet wO.fvars u :=
              fun u ⟨m, hm, hget⟩ => ⟨m, by omega, (congrArg UInt32.toNat (hstkOld m hm)).trans hget⟩
            have hMemOp : ActiveSet wO.fvars fvId.toNat := ⟨w1.fvars.activeDepth.toNat, by omega, hstkTop⟩
            have hActBOp := activeExpr_of_openBinder hActTy' (cfkAnnotSameActiveSub hp1.fvarSameActive hAct.2) hSubOp hMemOp hltOp
            have hLPBOp := expr_instantiate1_allLevelParamsDefined (List.range numLvls.toNat)
              (show (Expr.fvar fvId.toNat Ty').allLevelParamsDefined (List.range numLvls.toNat) = true from hLPTy') Bd 0 hLP.1.2
            have hp2 := ih wO am1 bodyOpen false hOp.workerInv hamO hBOpD hActBOp hLPBOp
            rcases hr2 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am1 bodyOpen false with ⟨w2, am2, b'⟩
            rw [hr2] at hp2; dsimp only
            exact cfkAnnotPost_prepend hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
              hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq
              (cfkAnnotForallEFinish_spec annotEp numLvls inferFuel wmFuel hwmFuel canMemo mKey ty' fvId
                hOp.arenaExt hOp.fvarExt hOp.curEpochEq hOp.taskLimitEq hOp.taskCapsEq
                hadOp hstkOld hstkTop hltOp hsaClose hTyD' hActTy' hLPTy'
                (fun hcm => by rw [hp1.fvarSameActive.activeDepth_eq, hcm0 hcm]) hp2)
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [htEq] at ht'; exact absurd ht' (by decide)
    rw [my_if_neg htFa]
    -- Case 4: `etagLam`
    by_cases htLam : (t == etagLam) = true
    · rw [my_if_pos htLam]
      have htEq : w.arena.exprTag e = etagLam := (beqU32_eq_true _ _).mp htLam
      cases hE with
      | @lam _ tyId bdId Ty Bd hrL _ ha0 ha1 hTy hBd =>
        have ha0Eq : a0 = tyId := ha0
        have ha1Eq : a1 = bdId := ha1
        rw [ha0Eq, ha1Eq]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLP
        have hp1 := ih w am tyId false hw ham hTy hAct.1 hLP.1.1
        rcases hr1 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am tyId false with ⟨w1, am1, ty'⟩
        rw [hr1] at hp1; dsimp only
        cases hst : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact cfkAnnotPost_fail hp1.workerInv hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
            hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq hp1.amInv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Ty', hTyD', hActTy', hLPTy'⟩ := hp1.resOk hst
          have hOp := cfkAnnotOpenBody_spec wmFuel hwmFuel hp1.workerInv hTyD' (hBd.mono hp1.arenaExt)
            (fun hp => isTypeSortPropArena_denotes_spec hTyD' hp)
          rcases hrOp : cfkAnnotOpenBody wmFuel w1 ty' bdId (isTypeSortPropArena w1.arena ty') with ⟨wO, fvId, bodyOpen⟩
          rw [hrOp] at hOp; dsimp only at hOp ⊢
          have hamO := epochMap32_inv_mono hp1.amInv (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hOp.arenaExt hp)
          cases hsOp : isSentinel32 bodyOpen with
          | true =>
            simp only [↓reduceIte]
            exact cfkAnnotPost_fail hOp.workerInv (hp1.arenaExt.trans hOp.arenaExt)
              (hp1.fvarExt.trans hOp.fvarExt) (hp1.fvarSameActive.trans (hOp.failSameActive hsOp))
              (hOp.curEpochEq.trans hp1.curEpochEq) (hOp.taskLimitEq.trans hp1.taskLimitEq)
              (hOp.taskCapsEq.trans hp1.taskCapsEq) hamO
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hadOp, hstkOld, hstkTop, hltOp, hsaClose, hBOpD⟩ := hOp.okSpec hsOp
            dsimp only at hadOp hstkOld hstkTop hltOp hsaClose hBOpD
            have hSubOp : ∀ u, ActiveSet w1.fvars u → ActiveSet wO.fvars u :=
              fun u ⟨m, hm, hget⟩ => ⟨m, by omega, (congrArg UInt32.toNat (hstkOld m hm)).trans hget⟩
            have hMemOp : ActiveSet wO.fvars fvId.toNat := ⟨w1.fvars.activeDepth.toNat, by omega, hstkTop⟩
            have hActBOp := activeExpr_of_openBinder hActTy' (cfkAnnotSameActiveSub hp1.fvarSameActive hAct.2) hSubOp hMemOp hltOp
            have hLPBOp := expr_instantiate1_allLevelParamsDefined (List.range numLvls.toNat)
              (show (Expr.fvar fvId.toNat Ty').allLevelParamsDefined (List.range numLvls.toNat) = true from hLPTy') Bd 0 hLP.1.2
            have hp2 := ih wO am1 bodyOpen expectProp hOp.workerInv hamO hBOpD hActBOp hLPBOp
            rcases hr2 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am1 bodyOpen expectProp with ⟨w2, am2, b'⟩
            rw [hr2] at hp2; dsimp only
            exact cfkAnnotPost_prepend hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
              hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq
              (cfkAnnotLamFinish_spec annotEp numLvls inferFuel wmFuel hwmFuel canMemo mKey ty' fvId expectProp
                hOp.arenaExt hOp.fvarExt hOp.curEpochEq hOp.taskLimitEq hOp.taskCapsEq
                hadOp hstkOld hstkTop hltOp hsaClose hTyD' hActTy' hLPTy'
                (fun hcm => by rw [hp1.fvarSameActive.activeDepth_eq, hcm0 hcm]) hp2)
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [htEq] at ht'; exact absurd ht' (by decide)
    rw [my_if_neg htLam]
    -- Case 5: `etagLetE`
    by_cases htLet : (t == etagLetE) = true
    · rw [my_if_pos htLet]
      have htEq : w.arena.exprTag e = etagLetE := (beqU32_eq_true _ _).mp htLet
      cases hE with
      | @letE _ tyId ex v0 b0 Ty V B hrLt _ ha0 ha1 hex hx0 hx1 hTy hV hB =>
        have ha0Eq : a0 = tyId := ha0
        have ha1Eq : a1 = ex := ha1
        have hv0Eq : fIdx = v0 := by change w.arena.extra0At a1 = v0; rw [ha1Eq]; exact hx0
        have hb0Eq : sub = b0 := by change w.arena.extra1At a1 = b0; rw [ha1Eq]; exact hx1
        rw [ha0Eq, hv0Eq, hb0Eq]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLP
        have hp1 := ih w am tyId false hw ham hTy hAct.1 hLP.1.1
        rcases hr1 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am tyId false with ⟨w1, am1, ty'⟩
        rw [hr1] at hp1; dsimp only
        cases hst : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact cfkAnnotPost_fail hp1.workerInv hp1.arenaExt hp1.fvarExt hp1.fvarSameActive
            hp1.curEpochEq hp1.taskLimitEq hp1.taskCapsEq hp1.amInv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Ty', hTyD', hActTy', hLPTy'⟩ := hp1.resOk hst
          let domIsProp := isTypeSortPropArena w1.arena ty'
          have hp2 := ih w1 am1 v0 domIsProp hp1.workerInv hp1.amInv
            (hV.mono hp1.arenaExt) (cfkAnnotSameActiveSub hp1.fvarSameActive hAct.2.1) hLP.1.2
          rcases hr2 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w1 am1 v0 domIsProp with ⟨w2, am2, v'⟩
          rw [hr2] at hp2; dsimp only
          have hext12 := hp1.arenaExt.trans hp2.arenaExt
          have hfv12 := hp1.fvarExt.trans hp2.fvarExt
          have hsa12 := hp1.fvarSameActive.trans hp2.fvarSameActive
          cases hsv' : isSentinel32 v' with
          | true =>
            simp only [↓reduceIte]
            exact cfkAnnotPost_fail hp2.workerInv hext12 hfv12 hsa12
              (hp2.curEpochEq.trans hp1.curEpochEq) (hp2.taskLimitEq.trans hp1.taskLimitEq)
              (hp2.taskCapsEq.trans hp1.taskCapsEq) hp2.amInv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨V', hVD', hActV', hLPV'⟩ := hp2.resOk hsv'
            have hTyD2 : ExprDenotes w2.arena ty' Ty' := hTyD'.mono hp2.arenaExt
            have hOp := cfkAnnotOpenBody_spec wmFuel hwmFuel hp2.workerInv hTyD2 (hB.mono hext12)
              (fun hp => by
                have h0 := isTypeSortPropArena_denotes_spec hTyD' hp
                rwa [← hp2.arenaExt.env_eq_get] at h0)
            rcases hrOp : cfkAnnotOpenBody wmFuel w2 ty' b0 domIsProp with ⟨wO, fvId, bOpen⟩
            rw [hrOp] at hOp; dsimp only at hOp ⊢
            have hamO := epochMap32_inv_mono hp2.amInv (fun _ _ _ _ hp => cfkAnnotMemoPred_mono hOp.arenaExt hp)
            cases hsOp : isSentinel32 bOpen with
            | true =>
              simp only [↓reduceIte]
              exact cfkAnnotPost_fail hOp.workerInv (hext12.trans hOp.arenaExt)
                (hfv12.trans hOp.fvarExt) (hsa12.trans (hOp.failSameActive hsOp))
                ((hOp.curEpochEq.trans hp2.curEpochEq).trans hp1.curEpochEq)
                ((hOp.taskLimitEq.trans hp2.taskLimitEq).trans hp1.taskLimitEq)
                ((hOp.taskCapsEq.trans hp2.taskCapsEq).trans hp1.taskCapsEq) hamO
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hadOp, hstkOld, hstkTop, hltOp, hsaClose, hBOpD⟩ := hOp.okSpec hsOp
              dsimp only at hadOp hstkOld hstkTop hltOp hsaClose hBOpD
              have hSubOp : ∀ u, ActiveSet w2.fvars u → ActiveSet wO.fvars u :=
                fun u ⟨m, hm, hget⟩ => ⟨m, by omega, (congrArg UInt32.toNat (hstkOld m hm)).trans hget⟩
              have hMemOp : ActiveSet wO.fvars fvId.toNat := ⟨w2.fvars.activeDepth.toNat, by omega, hstkTop⟩
              have hActTy2 := cfkAnnotSameActiveSub hp2.fvarSameActive hActTy'
              have hActBOp := activeExpr_of_openBinder hActTy2 (cfkAnnotSameActiveSub hsa12 hAct.2.2) hSubOp hMemOp hltOp
              have hLPBOp := expr_instantiate1_allLevelParamsDefined (List.range numLvls.toNat)
                (show (Expr.fvar fvId.toNat Ty').allLevelParamsDefined (List.range numLvls.toNat) = true from hLPTy') B 0 hLP.2
              have hp3 := ih wO am2 bOpen expectProp hOp.workerInv hamO hBOpD hActBOp hLPBOp
              rcases hr3 : cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am2 bOpen expectProp with ⟨w3, am3, b'⟩
              rw [hr3] at hp3; dsimp only
              exact cfkAnnotPost_prepend hext12 hfv12 hsa12
                (hp2.curEpochEq.trans hp1.curEpochEq) (hp2.taskLimitEq.trans hp1.taskLimitEq)
                (hp2.taskCapsEq.trans hp1.taskCapsEq)
                (cfkAnnotLetEFinish_spec annotEp numLvls wmFuel hwmFuel canMemo mKey ty' v' fvId
                  hOp.arenaExt hOp.fvarExt hOp.curEpochEq hOp.taskLimitEq hOp.taskCapsEq
                  hadOp hstkOld hstkTop hltOp hsaClose hTyD2 hActTy2 hLPTy' hVD' hActV' hLPV'
                  (fun hcm => by rw [hsa12.activeDepth_eq, hcm0 hcm]) hp3)
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    -- Other tags
    rw [my_if_neg htLet]
    exact ⟨hw, ArenaExt.refl _, FVarTableExt.refl _, FVarSameActive.refl _, rfl, rfl, rfl, ham,
      fun _ => ⟨E, hE, hAct, hLP⟩⟩

theorem cfkAnnotateScratchGo_sound {envAt : UInt32 → Env .anon}
    (annotEp maxScr numLvls : UInt32) :
    ∀ (fuel : Nat) (w : ConIxWorker) (am : EpochMap32) (e : ExprId) (expectProp : Bool) {E : Expr .anon},
      WorkerInv envAt w →
      am.Inv (CfkAnnotMemoPred w.arena numLvls) annotEp →
      ExprDenotes w.arena e E →
      ActiveExpr w.fvars E →
      E.allLevelParamsDefined (List.range numLvls.toNat) = true →
      let (w', am', res) := cfkAnnotateScratchGo annotEp maxScr numLvls fuel w am e expectProp
      WorkerInv envAt w' ∧
      ArenaExt w.arena w'.arena ∧
      FVarTableExt w.fvars w'.fvars ∧
      FVarSameActive w.fvars w'.fvars ∧
      w'.curEpoch = w.curEpoch ∧ w'.taskLimit = w.taskLimit ∧ w'.taskCaps = w.taskCaps ∧
      am'.Inv (CfkAnnotMemoPred w'.arena numLvls) annotEp ∧
      (isSentinel32 res = false →
        ∃ E' : Expr .anon, ExprDenotes w'.arena res E' ∧ ActiveExpr w'.fvars E' ∧
          E'.allLevelParamsDefined (List.range numLvls.toNat) = true) := by
  intro fuel w am e expectProp E hw ham hE hAct hLP
  have hp := cfkAnnotateScratchGoParam_sound 256 1024 (by decide) annotEp maxScr numLvls
    fuel w am e expectProp hw ham hE hAct hLP
  exact ⟨hp.workerInv, hp.arenaExt, hp.fvarExt, hp.fvarSameActive,
    hp.curEpochEq, hp.taskLimitEq, hp.taskCapsEq, hp.amInv, hp.resOk⟩

/-! ## Section 5: `CfkWorkerStateInv`, `CfkWorkerState.init_inv`, & `checkCfkValTaskFast_sound` -/

/-- Persistent worker-local invariant for `CfkWorkerState` against `(ctx, envAt)`. -/
structure CfkWorkerStateInv (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (st : CfkWorkerState) : Prop where
  workerInv  : WorkerInv envAt st.worker
  mirrorInv  : CfkMirrorInv ctx envAt st.worker.arena.env st.keyMap st.nextUserCid st.envMemo
  emSizes    : st.exprMemo.hashesLo.size = st.exprMemo.stamps.size ∧
               st.exprMemo.hashesHi.size = st.exprMemo.stamps.size ∧
               st.exprMemo.tagsLo.size = st.exprMemo.stamps.size ∧
               st.exprMemo.tagsHi.size = st.exprMemo.stamps.size ∧
               st.exprMemo.keys.size = st.exprMemo.stamps.size ∧
               st.exprMemo.vals.size = st.exprMemo.stamps.size
  emBounded  : HExprScratchMemoBounded st.exprMemo st.memoEpoch
  amWF       : st.annotMemo.WellFormed
  amBounded  : st.annotMemo.StampsBounded st.memoEpoch
  epNe0      : st.memoEpoch ≠ (0 : UInt32)

private theorem preInternParamsLoop_spec {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    (hctx : CfkCtxSpec ctx envAt) :
    ∀ (rem i : Nat) (ce : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo),
      CfkMirrorInv ctx envAt ce km nuc enm →
      let ce' : ConIxEnv := ⟨CfkWorkerState.preInternParamsLoop rem i ce.levels,
        ce.exprs, ce.consts, ce.recRules, ce.projTbls, ce.tasks, ce.constKeys, ce.failed⟩
      CfkMirrorInv ctx envAt ce' km nuc enm
  | 0, _, ce, km, nuc, enm, hinv => by
    cases ce; unfold CfkWorkerState.preInternParamsLoop; exact hinv
  | rem + 1, i, ce, km, nuc, enm, hinv => by
    unfold CfkWorkerState.preInternParamsLoop; dsimp only
    have hmp := EnvLevelSoA.mkParam_spec hinv.envInv (UInt32.ofNat i)
    rcases hr : ce.levels.mkParam (UInt32.ofNat i) with ⟨el1, uid⟩
    rw [hr] at hmp; dsimp only at hmp ⊢
    obtain ⟨hext1, hce1, _⟩ := hmp
    let ce1 : ConIxEnv := ⟨el1, ce.exprs, ce.consts, ce.recRules, ce.projTbls, ce.tasks, ce.constKeys, ce.failed⟩
    have hclean1 : ConIxEnvKeysClean ce1 :=
      ⟨hinv.keysClean.emptyIdx, hinv.keysClean.roles, hinv.keysClean.rolesInBounds, hinv.keysClean.instNonEmpty⟩
    have hsim1 : FastEnvSim ce1 envAt :=
      fastEnvSim_of_ext_sameConsts hctx hinv.envInv hinv.keysClean hinv.fastSim
        hinv.projWF hinv.projWF hinv.aux1ProjBd hinv.aux1RecBd
        hext1 rfl hce1 hclean1 hinv.globalInj
    have hrec1 : RecRuleEntrySpec ctx envAt ce1 := fun hrec hlo hhi hni hpl => by
      obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RecTyRaw, RhsRaw,
        hvis, hnl, hfsC, hneC, hrf, hcp, hnf, hle1, hle2, hlt32, hfire, hpb, hsub,
        hnlT, hneT, hTD, hTI, hnlR, hneR, hRD, hRI⟩ := hinv.recRuleSp hrec hlo hhi hni hpl
      exact ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RecTyRaw, RhsRaw,
        hvis, hnl, hfsC, hneC, hrf, hcp, hnf, hle1, hle2, hlt32, hfire, hpb, hsub,
        hnlT, hneT, exprDenotes_of_extLvls_sameExprsKeys hext1.lvlsLe hext1.lvlsAgree rfl (fun _ => rfl) hTD, hTI,
        hnlR, hneR, exprDenotes_of_extLvls_sameExprsKeys hext1.lvlsLe hext1.lvlsAgree rfl (fun _ => rfl) hRD, hRI⟩
    have hinv1 : CfkMirrorInv ctx envAt ce1 km nuc enm :=
      { envInv := hce1, keysClean := hclean1, emptyMeta0 := hinv.emptyMeta0,
        globalInj := hinv.globalInj, fastSim := hsim1, projWF := hinv.projWF, recWF := hinv.recWF,
        projCtorSp := hinv.projCtorSp, recRuleSp := hrec1, aux1ProjBd := hinv.aux1ProjBd,
        aux1RecBd := hinv.aux1RecBd, nucGe64 := hinv.nucGe64, nucLeMax := hinv.nucLeMax,
        kmWF := hinv.kmWF, kmLenLeNuc := hinv.kmLenLeNuc, kmNoEmpty := hinv.kmNoEmpty,
        kmSound := hinv.kmSound, slotBound := hinv.slotBound, instBound := hinv.instBound,
        unalloc := hinv.unalloc,
        enmInv := hExprScratchMemoInv_mono hinv.enmInv (fun _ _ _ hp => envMemoPred_of_ext hext1 hinv.keysClean hp) }
    exact preInternParamsLoop_spec hctx rem (i + 1) ce1 km nuc enm hinv1

private theorem conIxEnv_empty_cfkMirrorInv {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    (hctx : CfkCtxSpec ctx envAt) (constCap exprCap kmCap enmCap : Nat) :
    CfkMirrorInv ctx envAt (ConIxEnv.empty constCap exprCap)
      (CfkKeyMap.empty kmCap) cidFirstUser (HExprScratchMemo.empty enmCap 8) := by
  let ce0 := ConIxEnv.empty constCap exprCap
  have hce0 : EnvSoAInv ce0 := ConIxEnv.empty_inv constCap exprCap
  have hclean0 : ConIxEnvKeysClean ce0 := ConIxEnv.empty_keysClean constCap exprCap
  have hem0 : ConIxEnvEmptyMetaZero ce0 := ConIxEnv.empty_emptyMetaZero constCap exprCap
  have hmeta0 : ∀ c : ConstId, ce0.consts.meta0At c = (0 : UInt32) :=
    fun c => ConstSoA.empty_meta0At _ c
  have hneVis : ∀ (c lim : UInt32), ce0.consts.isVisibleAt c lim = false := fun c lim => by
    unfold ConstSoA.isVisibleAt; rw [hmeta0 c]
    have h0 : (cmetaKind (0 : UInt32) != ckindEmpty) = false := by decide
    simp [h0]
  have hkey0 : ∀ cid : ConstId, ce0.keyOfCid cid =
      match cidToRole? cid with | some r => .role r | none => conIxEmptyKey cid.toNat := by
    let c := if Nat.blt constCap cidFirstUser.toNat then cidFirstUser.toNat else constCap
    have hmk := mkDefaultKeysLoop_spec c (Array.emptyWithCapacity (c + 16))
      (fun i hi => by simp at hi)
    intro cid
    unfold ConIxEnv.keyOfCid
    change (if Nat.blt cid.toNat (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size = true then
      (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).getD cid.toNat (conIxEmptyKey cid.toNat)
      else match cidToRole? cid with | some r => .role r | none => conIxEmptyKey cid.toNat) = _
    cases hb : Nat.blt cid.toNat (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hlt : cid.toNat < (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size :=
        Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      rw [hmk.1] at hlt
      rw [hmk.2 cid.toNat hlt, UInt32.ofNat_toNat]
      rfl
  have hinj0 : GlobalKeyInj ce0 := fun {c₁ c₂} heq => by
    rw [hkey0 c₁, hkey0 c₂] at heq
    cases h1 : cidToRole? c₁ <;> cases h2 : cidToRole? c₂ <;> rw [h1, h2] at heq
    · unfold conIxEmptyKey at heq
      injection heq with _ hi; injection hi with hn
      exact u32_eq_of_toNat_eq_fs hn
    · cases heq
    · cases heq
    · injection heq with hr; subst hr
      have ha := (roleToCid?_iff_cidToRole? _ c₁).mpr h1
      have hb := (roleToCid?_iff_cidToRole? _ c₂).mpr h2
      rw [ha] at hb; exact Option.some.inj hb
  have hsim0 : FastEnvSim ce0 envAt :=
    { envMono := fun hle => hctx.envMono hle
      storeNoLetE := hctx.storeNoLetE
      storeClosed := hctx.storeClosed
      pinnedRoles := fun cid r hr => hclean0.roles cid r hr
      constInfo := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      defnUnfold := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      recRulePlain := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      projTable := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      projCtorInfo := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      proofFastConst := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      typeSortPropConst := fun hv => by rw [hneVis] at hv; exact Bool.noConfusion hv
      keyInj := fun _ _ h => hinj0 h
      envClosed := ⟨hce0.lvlClosed, hce0.exprClosed⟩ }
  refine {
    envInv := hce0, keysClean := hclean0, emptyMeta0 := hem0, globalInj := hinj0, fastSim := hsim0
    projWF := by
      change ProjTblSoAWF (ProjTableSoA.empty 32)
      unfold ProjTableSoA.empty ProjTblSoAWF envEmptyU32; simp; omega
    recWF := by
      change RecRuleSoAWF (RecRuleSoA.empty 64)
      unfold RecRuleSoA.empty RecRuleSoAWF; simp
    projCtorSp := fun ti h1 hlt => by
      change ti < (ProjTableSoA.empty 32).structCid.size at hlt
      unfold ProjTableSoA.empty envEmptyU32 at hlt; simp at hlt; omega
    recRuleSp := fun hrec => by rw [hmeta0] at hrec; exact absurd hrec (by decide)
    aux1ProjBd := fun c hne => by rw [hmeta0] at hne; exact absurd rfl hne
    aux1RecBd := fun c hrec => by rw [hmeta0] at hrec; exact absurd hrec (by decide)
    nucGe64 := Nat.le_refl _
    nucLeMax := by decide
    kmWF := cfkKeyMap_empty_wf kmCap
    kmLenLeNuc := by unfold CfkKeyMap.empty; dsimp only; exact Nat.zero_le _
    kmNoEmpty := fun k _ => cfkKeyMap_empty_getRaw kmCap k
    kmSound := fun k hnf => absurd (cfkKeyMap_empty_getRaw kmCap k) hnf
    slotBound := fun c hne hnr => by
      exfalso; rw [hkey0 c, hnr] at hne; exact hne (isConIxEmptyKey_conIxEmptyKey c.toNat)
    instBound := fun c hne => by rw [hmeta0] at hne; exact absurd rfl hne
    unalloc := fun c hge => ⟨by rw [hmeta0]; rfl, by
      rw [hkey0 c, cidToRole?_none_of_ge_64 hge]; exact isConIxEmptyKey_conIxEmptyKey c.toNat⟩
    enmInv := hExprScratchMemo_empty_inv enmCap 8 (EnvMemoPred ce0) (1 : UInt32) }

theorem CfkWorkerState.init_inv {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    (hctx : CfkCtxSpec ctx envAt) (isSmall : Bool) :
    CfkWorkerStateInv ctx envAt (CfkWorkerState.init isSmall) := by
  unfold CfkWorkerState.init; dsimp only
  have hmir0 := conIxEnv_empty_cfkMirrorInv hctx (if isSmall then 128 else 1024)
    (if isSmall then 256 else 4096) (if isSmall then 256 else 2048) (if isSmall then 512 else 16384)
  have hmir1 := preInternParamsLoop_spec hctx 8 0 _ _ _ _ hmir0
  have hec : (if isSmall then 4096 else 262144) < 2 ^ 29 := by cases isSmall <;> decide
  have hw1 : WorkerInv envAt (ConIxWorker.ofEnv _ (if isSmall then 4096 else 262144)
      (if isSmall then 1024 else 16384) (if isSmall then 1024 else 4096)) :=
    ConIxWorker.ofEnv_workerInv hmir1.envInv hmir1.fastSim hec
  have hem := hExprScratchMemo_empty_inv (if isSmall then 512 else 4096) 8 (fun _ _ _ => True) initEpoch32
  unfold HExprScratchMemoInv at hem
  have ham := EpochMap32.empty_inv (epoch := initEpoch32) (fun _ _ _ _ => True) (if isSmall then 512 else 4096) 8 (show initEpoch32 ≠ (0 : UInt32) by decide)
  exact ⟨hw1, by simpa [ConIxWorker.ofEnv, env_ofEnv] using hmir1,
    ⟨hem.1, hem.2.1, hem.2.2.1, hem.2.2.2.1, hem.2.2.2.2.1, hem.2.2.2.2.2.1⟩,
    hExprScratchMemo_empty_bounded _ _ _, ham.1, ham.2.1, show initEpoch32 ≠ (0 : UInt32) by decide⟩

/-- Soundness certificate produced whenever `checkCfkValTaskFast` returns `acceptVerdict32`! -/
structure CfkFastValAccepted (envAt : UInt32 → Env .anon)
    (isThm checkValEq preAnn valPreAnn : Bool) (tLim : Nat)
    (lps : List LevelParam) (tyH valH expectedTyH expectedValH : HExpr .anon) : Prop where
  lpsNodup   : LevelParam.nodup lps = true
  tLimLt32   : tLim < 2 ^ 32
  preAnnT    : preAnn = true
  tyEqExp    : tyH.toExpr = expectedTyH.toExpr
  tyLPDef    : tyH.toExpr.allLevelParamsDefined lps = true
  tyCert     : ∃ (Ty stype : Expr .anon) (u : Level),
    (NoLetE tyH.toExpr → Ty = cfkRenExpr lps tyH.toExpr) ∧
    Ty.looseBVarsBounded 0 = true ∧
    Ty.hasFvar = false ∧
    Annot 0 Ty (zeta Ty) ∧
    Infer (envAt (UInt32.ofNat tLim)) .full 0 (zeta Ty) stype ∧
    Red (envAt (UInt32.ofNat tLim)) 0 stype (.sort u) ∧
    (isThm = true → ∀ φ : LevelParam → Nat, Level.eval φ u = 0) ∧
    ∃ (Val vtype : Expr .anon),
      Val.allLevelParamsDefined (List.range lps.length) = true ∧
      Val.looseBVarsBounded 0 = true ∧
      Val.hasFvar = false ∧
      Annot 0 Val (zeta Val) ∧
      Infer (envAt (UInt32.ofNat tLim)) .full 0 (zeta Val) vtype ∧
      DefEq (envAt (UInt32.ofNat tLim)) 0 vtype (zeta Ty) ∧
      ((valPreAnn = true ∧ (isThm = false ∨ checkValEq = true)) →
        valH.toExpr.allLevelParamsDefined lps = true ∧
        (NoLetE valH.toExpr → Val = cfkRenExpr lps valH.toExpr)) ∧
      (checkValEq = true → valPreAnn = true ∧ valH.toExpr = expectedValH.toExpr ∧
        valH.toExpr.allLevelParamsDefined lps = true ∧
        (NoLetE valH.toExpr → Val = cfkRenExpr lps valH.toExpr))

/-- `checkValTaskFast` preserves `WorkerInv`, `ArenaExt`, `arena.env`, and `fvars.activeDepth = 0`
whenever `w.arena.needsReset = false ∧ w.fvars.needsReset = false` (enabling Pass-2 `cfkAnnotateScratchGo`). -/
private theorem checkValTaskFast_ext_post {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {isThm : Bool}
    {tyId valId : ExprId} {fuel : Nat} {Ty Val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId Ty)
    (hVal : ExprDenotes w.arena valId Val)
    (harNR : w.arena.needsReset = false) (hfvNR : w.fvars.needsReset = false) :
    let (w', _) := checkValTaskFast w declLimit capsSnap isThm tyId valId fuel
    WorkerInv envAt w' ∧ ArenaExt w.arena w'.arena ∧ w'.arena.env = w.arena.env ∧
    w'.fvars.activeDepth = (0 : UInt32) := by
  have hbt := beginTask_workerInv hw hcs
  obtain ⟨hw0, henv0, had0, _, _, _, _⟩ := hbt
  have ha0Eq : (w.beginTask declLimit capsSnap).arena = w.arena := by
    unfold ConIxWorker.beginTask; simp [harNR, hfvNR]
  have hTy0 : ExprDenotes (w.beginTask declLimit capsSnap).arena tyId Ty := ha0Eq ▸ hTy
  have hVal0 : ExprDenotes (w.beginTask declLimit capsSnap).arena valId Val := ha0Eq ▸ hVal
  have hext0 : ArenaExt w.arena (w.beginTask declLimit capsSnap).arena := ha0Eq ▸ ArenaExt.refl _
  unfold checkValTaskFast; dsimp only
  generalize hw0Eq : w.beginTask declLimit capsSnap = w0 at hw0 henv0 had0 hTy0 hVal0 hext0 ⊢
  cases hguard : (!isValidHandle32 tyId || !isValidHandle32 valId ||
      !exprMaskClosed w0.arena tyId || w0.arena.exprHasFVar tyId ||
      !exprMaskClosed w0.arena valId || w0.arena.exprHasFVar valId) with
  | true => simp only [↓reduceIte]; exact ⟨hw0, hext0, henv0, had0⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨hg5, hfvValF⟩ := Bool.or_eq_false_iff.mp hguard
    have ⟨hg4, _⟩ := Bool.or_eq_false_iff.mp hg5
    have ⟨_, hfvTyF⟩ := Bool.or_eq_false_iff.mp hg4
    have hTyNoFV : Ty.hasFvar = false := (hw0.arenaInv.metaOk hTy0).noFVar hfvTyF
    have hValNoFV : Val.hasFvar = false := (hw0.arenaInv.metaOk hVal0).noFVar hfvValF
    have hInfTy := (fastMutual_sound envAt fuel).hInfer false w0 tyId Ty hw0 hTy0 (fVarsOrdered_of_not_hasFvar _ hTyNoFV)
    rcases hrITy : inferKhm fuel false w0 tyId with ⟨w1, st⟩
    rw [hrITy] at hInfTy; dsimp only at hInfTy ⊢
    obtain ⟨hpb1, hInfTyOk⟩ := hInfTy
    have hd1 : w1.fvars.activeDepth = (0 : UInt32) := by
      apply u32_eq_of_toNat_eq_fs; rw [hpb1.activeDepth_eq, had0]
    cases hns1 : isSentinel32 st with
    | true => simp only [↓reduceIte]; exact ⟨hpb1.inv', hext0.trans hpb1.arenaExt, hpb1.arenaExt.env_eq_get.trans henv0, hd1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨St, hStD, _, _, hActSt, _⟩ := hInfTyOk hns1
      have hES := (fastMutual_sound envAt fuel).hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES; dsimp only at hES ⊢
      obtain ⟨hpb2, _⟩ := hES
      have hpb12 := hpb1.trans hpb2
      have hd2 : w2.fvars.activeDepth = (0 : UInt32) := by
        apply u32_eq_of_toNat_eq_fs; rw [hpb2.activeDepth_eq, hd1]
      cases hns2 : isSentinel32 uLvl with
      | true => simp only [↓reduceIte]; exact ⟨hpb2.inv', hext0.trans hpb12.arenaExt, hpb12.arenaExt.env_eq_get.trans henv0, hd2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hthm : (isThm && !w2.arena.lvlIsAlwaysZero uLvl) with
        | true => simp only [↓reduceIte]; exact ⟨hpb2.inv', hext0.trans hpb12.arenaExt, hpb12.arenaExt.env_eq_get.trans henv0, hd2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hInfVal := (fastMutual_sound envAt fuel).hInfer false w2 valId Val hpb2.inv'
            (hVal0.mono hpb12.arenaExt) (fVarsOrdered_of_not_hasFvar _ hValNoFV)
          rcases hrIVal : inferKhm fuel false w2 valId with ⟨w3, tv⟩
          rw [hrIVal] at hInfVal; dsimp only at hInfVal ⊢
          obtain ⟨hpb3, hInfValOk⟩ := hInfVal
          have hpb13 := hpb12.trans hpb3
          have hd3 : w3.fvars.activeDepth = (0 : UInt32) := by
            apply u32_eq_of_toNat_eq_fs; rw [hpb3.activeDepth_eq, hd2]
          cases hns3 : isSentinel32 tv with
          | true => simp only [↓reduceIte]; exact ⟨hpb3.inv', hext0.trans hpb13.arenaExt, hpb13.arenaExt.env_eq_get.trans henv0, hd3⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Tv, hTvD, _, _, hActTv, _⟩ := hInfValOk hns3
            have hDE := (fastMutual_sound envAt fuel).hDefEq w3 tv tyId Tv Ty hpb3.inv' hTvD
              (hTy0.mono hpb13.arenaExt) hActTv (fVarsOrdered_of_not_hasFvar _ hTyNoFV)
            rcases hrDE : defEqKhm fuel w3 tv tyId with ⟨w4, ok⟩
            rw [hrDE] at hDE; dsimp only at hDE ⊢
            have hpb14 := hpb13.trans hDE.1
            have hd4 : w4.fvars.activeDepth = (0 : UInt32) := by
              apply u32_eq_of_toNat_eq_fs; rw [hDE.1.activeDepth_eq, hd3]
            exact ⟨hDE.1.inv', hext0.trans hpb14.arenaExt, hpb14.arenaExt.env_eq_get.trans henv0, hd4⟩

private theorem checkCfkValTaskFastParam_sound {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {envNatOpCount tLim tNatOpCount fastFuel fuelNS fuelT fuelA : Nat}
    {st : CfkWorkerState} {isThm checkValEq preAnn valPreAnn hN hS hP : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr .anon}
    (hctx : CfkCtxSpec ctx envAt)
    (hst : CfkWorkerStateInv ctx envAt st)
    (hN_ok : tLim < 2 ^ 32 → hN = true → natLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hS_ok : tLim < 2 ^ 32 → hS = true → strLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hP_ok : tLim < 2 ^ 32 → hP = true → punitReady (envAt (UInt32.ofNat tLim)) = true) :
    let (st', v) := checkCfkValTaskFastParam ctx envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel fuelNS fuelT fuelA
    CfkWorkerStateInv ctx envAt st' ∧
    (v = acceptVerdict32 →
      CfkFastValAccepted envAt isThm checkValEq preAnn valPreAnn tLim lps tyH valH expectedTyH expectedValH) := by
  unfold checkCfkValTaskFastParam; dsimp -zeta only
  by_cases hg1B : (!natListNodupFO lps || !Nat.blt lps.length 65536 || !preAnn || !hexprEqFO tyH expectedTyH || !Nat.blt tLim 0x100000000) = true
  · rw [my_if_pos hg1B]; dsimp only; exact ⟨hst, fun h => absurd h (by decide)⟩
  · rw [my_if_neg hg1B]
    have hg1 : (!natListNodupFO lps || !Nat.blt lps.length 65536 || !preAnn || !hexprEqFO tyH expectedTyH || !Nat.blt tLim 0x100000000) = false :=
      Bool.eq_false_iff.mpr hg1B
    by_cases hg2B : (checkValEq && (!valPreAnn || !hexprEqFO valH expectedValH)) = true
    · rw [my_if_pos hg2B]; dsimp only; exact ⟨hst, fun h => absurd h (by decide)⟩
    · rw [my_if_neg hg2B]
      have hg2 : (checkValEq && (!valPreAnn || !hexprEqFO valH expectedValH)) = false :=
        Bool.eq_false_iff.mpr hg2B
      by_cases hg3B : (!Nat.beq (Ix.Kernel.hMetaBVarRaw tyH.metaW).toNat 0 || !Nat.beq (Ix.Kernel.hMetaFVarRaw tyH.metaW).toNat 0 ||
          !Nat.beq (Ix.Kernel.hMetaBVarRaw valH.metaW).toNat 0 || !Nat.beq (Ix.Kernel.hMetaFVarRaw valH.metaW).toNat 0) = true
      · rw [my_if_pos hg3B]; dsimp only; exact ⟨hst, fun h => absurd h (by decide)⟩
      · rw [my_if_neg hg3B]
        obtain ⟨hg1234, htLimB⟩ := Bool.or_eq_false_iff.mp hg1
        obtain ⟨hg123, htyEqB⟩ := Bool.or_eq_false_iff.mp hg1234
        obtain ⟨hg12, hpreB⟩ := Bool.or_eq_false_iff.mp hg123
        obtain ⟨hndB, hlpLenB⟩ := Bool.or_eq_false_iff.mp hg12
        have hLpsNd : LevelParam.nodup lps = true := by
          rw [← Ix.Kernel.natListNodupFO_eq]
          cases hb : natListNodupFO lps with | true => rfl | false => rw [hb] at hndB; exact Bool.noConfusion hndB
        have hLpsLt : lps.length < 2 ^ 32 := by
          cases hb : Nat.blt lps.length 65536 with
          | true => have := (nat_blt_eq_true _ _).mp hb; omega | false => rw [hb] at hlpLenB; exact Bool.noConfusion hlpLenB
        have hPreT : preAnn = true := by cases preAnn <;> simp at hpreB ⊢
        have hTyExp : tyH.toExpr = expectedTyH.toExpr := by
          cases hb : hexprEqFO tyH expectedTyH with
          | true => exact Ix.Kernel.hexprEqFO_toExpr hb | false => rw [hb] at htyEqB; exact Bool.noConfusion htyEqB
        have htLim32 : tLim < 2 ^ 32 := by
          cases hb : Nat.blt tLim 0x100000000 with
          | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at htLimB; exact Bool.noConfusion htLimB
        have hChkVal : checkValEq = true → valPreAnn = true ∧ valH.toExpr = expectedValH.toExpr := by
          intro hcv; rw [hcv, Bool.true_and] at hg2
          obtain ⟨hv1, hv2⟩ := Bool.or_eq_false_iff.mp hg2
          refine ⟨by cases valPreAnn <;> simp at hv1 ⊢, ?_⟩
          cases hb : hexprEqFO valH expectedValH with
          | true => exact Ix.Kernel.hexprEqFO_toExpr hb | false => rw [hb] at hv2; exact Bool.noConfusion hv2
        -- Step 0: `st.bumpMemoEpoch` yields fresh `(em0, am0, mEp)` with empty inv at `mEp`
        have hBump0 :
            let ⟨w0, km0a, nuc0a, em0, enm0a, am0, mEp⟩ := st.bumpMemoEpoch
            WorkerInv envAt w0 ∧ CfkMirrorInv ctx envAt w0.arena.env km0a nuc0a enm0a ∧
            mEp ≠ (0 : UInt32) ∧
            ∀ (Q : HExpr .anon → UInt64 → ExprId → Prop)
              (QA : UInt32 → UInt32 → UInt32 → UInt32 → Prop),
              HExprScratchMemoInv em0 Q mEp ∧ HExprScratchMemoBounded em0 mEp ∧ am0.Inv QA mEp := by
          rcases st with ⟨w0, km0a, nuc0a, em0a, enm0a, am0a, ep0a⟩
          unfold CfkWorkerState.bumpMemoEpoch; dsimp only at hst ⊢
          have hneSpec := nextEpoch_spec ep0a
          rcases hneEq : nextEpoch ep0a with ⟨mEp, wrapped⟩
          rw [hneEq] at hneSpec; dsimp only at hneSpec ⊢
          obtain ⟨hmEpNe0, hmEpNW, _⟩ := hneSpec
          cases wrapped with
          | true =>
            simp only [↓reduceIte]
            refine ⟨hst.workerInv, hst.mirrorInv, hmEpNe0, fun Q QA =>
              ⟨?_, hExprScratchMemo_clearStamps_bounded em0a mEp,
               EpochMap32.clearStamps_inv hst.amWF hmEpNe0 QA⟩⟩
            rcases em0a with ⟨hlo, hhi, tlo, thi, ks, vs, st0, msk, mp⟩
            unfold HExprScratchMemoInv HExprScratchMemo.clearStamps; dsimp only
            have hsz := clearArray32_size st0
            refine ⟨hst.emSizes.1.trans hsz.symm, hst.emSizes.2.1.trans hsz.symm,
                    hst.emSizes.2.2.1.trans hsz.symm, hst.emSizes.2.2.2.1.trans hsz.symm,
                    hst.emSizes.2.2.2.2.1.trans hsz.symm, hst.emSizes.2.2.2.2.2.trans hsz.symm,
                    fun i hi hst0 hep => ?_⟩
            have hz : ((clearArray32 st0).getD i 0) ||| 0 = (0 : UInt32) := by
              rw [u32_or_zero, array_getD_eq_getElem! _ i _ hi, clearArray32_getElem! st0 (hsz ▸ hi)]
            rw [hz] at hst0; exact absurd hst0.symm hep
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hNW, hEq, hLt⟩ := hmEpNW rfl
            refine ⟨hst.workerInv, hst.mirrorInv, hmEpNe0, fun Q QA =>
              ⟨?_, fun i hi => Nat.le_trans (hst.emBounded i hi) (Nat.le_of_lt hLt),
               hEq ▸ EpochMap32.inv_bump_epoch hst.amWF hst.amBounded hNW QA⟩⟩
            unfold HExprScratchMemoInv
            exact ⟨hst.emSizes.1, hst.emSizes.2.1, hst.emSizes.2.2.1, hst.emSizes.2.2.2.1,
              hst.emSizes.2.2.2.2.1, hst.emSizes.2.2.2.2.2,
              fun i hi hst0 _ => by
                have hle : ((em0a.stamps.getD i 0) ||| 0).toNat ≤ ep0a.toNat := hst.emBounded i hi
                rw [hst0] at hle; exact absurd (Nat.lt_of_lt_of_le hLt hle) (Nat.lt_irrefl _)⟩
        rcases hB0Eq : st.bumpMemoEpoch with ⟨w0, km0a, nuc0a, em0, enm0a, am0, mEp⟩
        rw [hB0Eq] at hBump0; dsimp only at hBump0 ⊢
        obtain ⟨hw0, hmir0, hmEpNe0, hMemoBump⟩ := hBump0
        -- Helper: `resetSession` + `beginTask` on any `w` whose arena env was extended by `ConIxEnvExt`
        -- (even when `cidNatSucc` transitioned `empty → installed`!) preserves `WorkerInv` with fresh `capsSnap`.
        have hResetAfterEnvExt : ∀ (wBase : ConIxWorker) (ceNew : ConIxEnv),
            WorkerInv envAt wBase →
            EnvSoAInv ceNew → FastEnvSim ceNew envAt →
            ConIxEnvExt wBase.arena.env ceNew →
            ConIxEnvKeysClean wBase.arena.env → ConIxEnvEmptyMetaZero wBase.arena.env →
            let wTmp := { wBase with arena := ⟨ConIxEnvBox.wrap ceNew, wBase.arena.scratchLvls, wBase.arena.scratchExprs⟩ }
            let wR := wTmp.resetSession
            wR.arena.env = ceNew ∧
            WorkerInv envAt { wR with taskCaps := (0 : UInt32) } ∧
            ∀ (limC capsC : UInt32), CapsSound ceNew envAt limC capsC →
              WorkerInv envAt (wR.beginTask limC capsC) ∧
              (wR.beginTask limC capsC).arena.env = ceNew ∧
              (wR.beginTask limC capsC).fvars.activeDepth = (0 : UInt32) ∧
              (wR.beginTask limC capsC).taskLimit = limC ∧
              (wR.beginTask limC capsC).taskCaps = capsC := by
          intro wBase ceNew hwB hceN hsimN hextN hclB hem0B
          have hbtWith : ∀ (wX : ConIxWorker) (tl tc limC capsC : UInt32),
              ({ wX with taskLimit := tl, taskCaps := tc } : ConIxWorker).beginTask limC capsC =
                wX.beginTask limC capsC := fun wX tl tc limC capsC => by
            unfold ConIxWorker.beginTask
            cases hnr : (wX.arena.needsReset || wX.fvars.needsReset) with
            | false => dsimp only; rcases nextEpoch wX.taskEpoch with ⟨te, twr⟩; cases twr <;> rfl
            | true =>
              dsimp only
              have hrEq : ({ wX with taskLimit := tl, taskCaps := tc } : ConIxWorker).resetSession =
                  { wX.resetSession with taskLimit := tl, taskCaps := tc } := by
                unfold ConIxWorker.resetSession; rcases nextEpoch wX.curEpoch with ⟨ep, wr⟩; cases wr <;> rfl
              rw [hrEq]; dsimp only; rcases nextEpoch wX.resetSession.taskEpoch with ⟨te, twr⟩; cases twr <;> rfl
          let aTmp : ConIxArena := ⟨ConIxEnvBox.wrap ceNew, wBase.arena.scratchLvls, wBase.arena.scratchExprs⟩
          have haTmpEnv : aTmp.env = ceNew := envBox_wrap_get ceNew
          have hiTmp : ArenaInv aTmp :=
            arenaInv_of_conIxEnvExt hwB.arenaInv hceN hextN hclB hem0B
          let wTmp : ConIxWorker := { wBase with arena := aTmp }
          have hspecR := nextEpoch_spec wTmp.curEpoch
          have hRcore :
              let wR := wTmp.resetSession
              wR.arena.env = ceNew ∧ wR.curEpoch ≠ (0 : UInt32) ∧ ArenaInv wR.arena ∧
              wR.wm.WellFormed ∧ wR.fvars.ScopeValid wR.curEpoch ∧ ActiveChainExact wR.fvars ∧
              FVarEntriesInv wR.arena wR.fvars ∧
              wR.whnfCoreC.Inv (WhnfCacheEntry envAt wR.arena wR.fvars) wR.curEpoch ∧
              wR.whnfC.Inv (WhnfCacheEntry envAt wR.arena wR.fvars) wR.curEpoch ∧
              wR.rawWhnfC.Inv (WmWhnfCacheEntry envAt wR.arena) wR.curEpoch ∧
              wR.deltaC.Inv (DeltaCacheEntry envAt wR.arena) wR.curEpoch ∧
              wR.instC.Inv (InstCacheEntry wR.arena) wR.curEpoch ∧
              wR.inferC.Inv (InferCacheEntry envAt .full wR.arena wR.fvars) wR.curEpoch ∧
              wR.inferIOC.Inv (InferCacheEntry envAt .io wR.arena wR.fvars) wR.curEpoch ∧
              wR.defeqC.Inv (DefEqCacheEntry envAt wR.arena wR.fvars) wR.curEpoch ∧
              LvlLeqCacheInv wR.arena wR.curEpoch wR.lvlLeqC ∧
              wR.maxReadLim = (0 : UInt32) := by
            unfold ConIxWorker.resetSession
            rcases hneR : nextEpoch wTmp.curEpoch with ⟨epR, wrR⟩
            rw [hneR] at hspecR; dsimp only at hspecR ⊢
            have hhiRb := arenaInv_resetBump hiTmp (haTmpEnv ▸ hsimN.envClosed.1) (haTmpEnv ▸ hsimN.envClosed.2)
            have hfvRs := resetSession_scopeValid hwB.fvarValid
            cases wrR with
            | true =>
              simp only [↓reduceIte]
              have hepNe0 : epR ≠ (0 : UInt32) := hspecR.1
              have hhiCs := arenaInv_clearStamps hhiRb
              have hfvCs := clearStamps_scopeValid (ep2 := epR) hfvRs.1 hfvRs.2
              exact ⟨haTmpEnv, hepNe0, hhiCs, WmArea.reset_wf hwB.wmWF, hfvCs.1, hfvCs.2,
                ⟨hwB.fvarEntries.activeCapLt, fun v h1 h2 => by dsimp [ScopedFVarTable.resetSession, ScopedFVarTable.clearStamps] at h2; omega⟩,
                EpochMap32.clearStamps_inv hwB.whnfCoreInv.1 hepNe0 _,
                EpochMap32.clearStamps_inv hwB.whnfInv.1 hepNe0 _,
                EpochMap32.clearStamps_inv hwB.rawWhnfInv.1 hepNe0 _,
                EpochMap32.clearStamps_inv hwB.deltaInv.1 hepNe0 _,
                EpochMap64.clearStamps_inv hwB.instInv.1 hepNe0 _,
                EpochMap32.clearStamps_inv hwB.inferInv.1 hepNe0 _,
                EpochMap32.clearStamps_inv hwB.inferIOInv.1 hepNe0 _,
                EpochMap64.clearStamps_inv hwB.defeqInv.1 hepNe0 _,
                EpochMap64.clearStamps_inv hwB.lvlCacheInv.1 hepNe0 _, trivial⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hNeMax, hEpSucc, hLt⟩ := hspecR.2.1 rfl
              have hepNe0 : epR ≠ (0 : UInt32) := hspecR.1
              have hfvMono := scopeValid_mono_epoch (Nat.le_of_lt hLt) hfvRs.1
              exact ⟨haTmpEnv, hepNe0, hhiRb, WmArea.reset_wf hwB.wmWF, hfvMono, hfvRs.2,
                ⟨hwB.fvarEntries.activeCapLt, fun v h1 h2 => by dsimp [ScopedFVarTable.resetSession] at h2; omega⟩,
                hEpSucc ▸ EpochMap32.inv_bump_epoch hwB.whnfCoreInv.1 hwB.whnfCoreInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap32.inv_bump_epoch hwB.whnfInv.1 hwB.whnfInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap32.inv_bump_epoch hwB.rawWhnfInv.1 hwB.rawWhnfInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap32.inv_bump_epoch hwB.deltaInv.1 hwB.deltaInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap64.inv_bump_epoch hwB.instInv.1 hwB.instInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap32.inv_bump_epoch hwB.inferInv.1 hwB.inferInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap32.inv_bump_epoch hwB.inferIOInv.1 hwB.inferIOInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap64.inv_bump_epoch hwB.defeqInv.1 hwB.defeqInv.2.1 hNeMax _,
                hEpSucc ▸ EpochMap64.inv_bump_epoch hwB.lvlCacheInv.1 hwB.lvlCacheInv.2.1 hNeMax _, trivial⟩
          dsimp only at hRcore ⊢
          obtain ⟨hREnv, hepR, hiR, hwmR, hfvVR, hfvCR, hfvER, hwccR, hwcR, hrwcR, hdcR, hicR, hinfR, hiioR, hdeqR, hlvlR, hmrlR⟩ := hRcore
          have hwR0Zero : WorkerInv envAt { wTmp.resetSession with taskCaps := (0 : UInt32) } :=
            ⟨hepR, hiR, hwmR, hfvVR, hfvCR, hfvER, hwccR, hwcR, hrwcR, hdcR, hicR, hinfR, hiioR, hdeqR, hlvlR,
             hREnv ▸ hsimN, capsSound_zero _ envAt _, by rw [hmrlR]; exact Nat.zero_le _⟩
          refine ⟨hREnv, hwR0Zero, fun limC capsC hcsC => ?_⟩
          have hwR0 : WorkerInv envAt { wTmp.resetSession with taskLimit := limC, taskCaps := capsC } :=
            ⟨hepR, hiR, hwmR, hfvVR, hfvCR, hfvER, hwccR, hwcR, hrwcR, hdcR, hicR, hinfR, hiioR, hdeqR, hlvlR,
             hREnv ▸ hsimN, hREnv ▸ hcsC, by rw [hmrlR]; exact Nat.zero_le _⟩
          rw [← hbtWith wTmp.resetSession limC capsC limC capsC]
          have hbt := beginTask_workerInv hwR0 (hREnv ▸ hcsC)
          exact ⟨hbt.1, hbt.2.1.trans hREnv, hbt.2.2.1, hbt.2.2.2.1, hbt.2.2.2.2.1⟩
        -- Step 1: one-time eager `cidNatSucc` mirror
        have hStep1 :
            let (w0a, km0, nuc0, enm0) := cfkEagerNatSuccStep ctx tLim fuelNS w0 km0a nuc0a enm0a
            CfkMirrorInv ctx envAt w0a.arena.env km0 nuc0 enm0 ∧
            CfkNatSuccClosed ctx tLim w0a.arena.env km0 nuc0 ∧
            (∀ (limC capsC : UInt32), CapsSound w0a.arena.env envAt limC capsC →
              let w1 := cfkBeginWithReset w0a limC capsC
              WorkerInv envAt w1 ∧ w1.arena.env = w0a.arena.env ∧
              w1.fvars.activeDepth = (0 : UInt32) ∧ w1.taskLimit = limC ∧ w1.taskCaps = capsC) := by
          unfold cfkEagerNatSuccStep cfkBeginWithReset; dsimp only
          have hWrapBegin : ∀ (wX : ConIxWorker), WorkerInv envAt wX →
              ∀ (limC capsC : UInt32), CapsSound wX.arena.env envAt limC capsC →
                let w0' := if u32Le (getScratchExprCap wX.arena >>> (1 : UInt32)) (getScratchExprCount wX.arena) then wX.resetSession else wX
                let w1 := w0'.beginTask limC capsC
                WorkerInv envAt w1 ∧ w1.arena.env = wX.arena.env ∧
                w1.fvars.activeDepth = (0 : UInt32) ∧ w1.taskLimit = limC ∧ w1.taskCaps = capsC := by
            intro wX hwX limC capsC hcsC
            cases u32Le (getScratchExprCap wX.arena >>> (1 : UInt32)) (getScratchExprCount wX.arena) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hbt := beginTask_workerInv hwX hcsC
              exact ⟨hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbt.2.2.2.2.1⟩
            | true =>
              simp only [↓reduceIte]
              have hrs := resetSession_workerInv hwX
              have hbt := beginTask_workerInv hrs.1 (hrs.2.1.symm ▸ hcsC)
              exact ⟨hbt.1, hbt.2.1.trans hrs.2.1, hbt.2.2.1, hbt.2.2.2.1, hbt.2.2.2.2.1⟩
          cases hDoNS : (!(cmetaKind (w0.arena.env.consts.meta0At cidNatSucc) != ckindEmpty) &&
              km0a.getRaw (.role .natSucc) == notFound32 && ctx.hasAt tLim (.role .natSucc)) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨hmir0, ?_, hWrapBegin w0 hw0⟩
            by_cases h1 : cmetaKind (w0.arena.env.consts.meta0At cidNatSucc) ≠ ckindEmpty
            · exact Or.inl h1
            by_cases h3 : ctx.hasAt tLim (.role .natSucc) = false
            · exact Or.inr (Or.inr (Or.inl h3))
            · have h1B : (cmetaKind (w0.arena.env.consts.meta0At cidNatSucc) != ckindEmpty) = false :=
                (bneU32_eq_false _ _).mpr (Classical.not_not.mp h1)
              have h3T : ctx.hasAt tLim (.role .natSucc) = true := by
                cases hb : ctx.hasAt tLim (.role .natSucc) with | true => rfl | false => exact absurd hb h3
              rw [h1B, h3T] at hDoNS; simp only [Bool.not_false, Bool.true_and, Bool.and_true] at hDoNS
              exact Or.inr (Or.inl ((beqU32_eq_false _ _).mp hDoNS))
          | true =>
            simp only [↓reduceIte]
            rcases w0 with ⟨⟨ebS, slS, seS⟩, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
            dsimp only at hw0 hmir0 hDoNS ⊢
            have hM := cfkMirrorConst_spec (ceilLim := tLim) (fuel := fuelNS + 1) (k := .role .natSucc) hctx hmir0
            have hNSClosedS := cfkMirrorConst_natSuccClosed (ceilLim := tLim) (fuel' := fuelNS) hctx hmir0
            dsimp only [ConIxArena.env] at hM hNSClosedS
            rcases hMEq : cfkMirrorConst ctx tLim (fuelNS + 1) (.role .natSucc) ebS.get km0a nuc0a enm0a with ⟨okS, envS, kmS, nucS, enmS, cidS⟩
            rw [hMEq] at hM hNSClosedS; dsimp only at hM hNSClosedS ⊢
            obtain ⟨hinvS, hstepS, _⟩ := hM
            let wBase : ConIxWorker := ⟨⟨ebS, slS, seS⟩, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
            let wTmp : ConIxWorker := ⟨⟨ConIxEnvBox.wrap envS, slS, seS⟩, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
            have hResetTC : ∀ (wX : ConIxWorker) (tc : UInt32),
                ({ wX with taskCaps := tc } : ConIxWorker).resetSession = { wX.resetSession with taskCaps := tc } := fun wX tc => by
              unfold ConIxWorker.resetSession; rcases nextEpoch wX.curEpoch with ⟨ep, wr⟩; cases wr <;> rfl
            have hBeginTC : ∀ (wX : ConIxWorker) (tc limC capsC : UInt32),
                ({ wX with taskCaps := tc } : ConIxWorker).beginTask limC capsC = wX.beginTask limC capsC := fun wX tc limC capsC => by
              unfold ConIxWorker.beginTask
              cases hnr : (wX.arena.needsReset || wX.fvars.needsReset) with
              | false => dsimp only; rcases nextEpoch wX.taskEpoch with ⟨te, twr⟩; cases twr <;> rfl
              | true => dsimp only; rw [hResetTC]; dsimp only; rcases nextEpoch wX.resetSession.taskEpoch with ⟨te, twr⟩; cases twr <;> rfl
            cases hInstNS : (cmetaKind (envS.consts.meta0At cidNatSucc) != ckindEmpty) with
            | true =>
              simp only [↓reduceIte]
              have hneNS : cmetaKind (envS.consts.meta0At cidNatSucc) ≠ ckindEmpty := (bneU32_eq_true _ _).mp hInstNS
              have hR := hResetAfterEnvExt wBase envS hw0 hinvS.envInv hinvS.fastSim
                hstepS.envExt hmir0.keysClean hmir0.emptyMeta0
              obtain ⟨hREnv, hR0, hRBegin⟩ := hR
              change CfkMirrorInv ctx envAt wTmp.resetSession.arena.env kmS nucS enmS ∧
                CfkNatSuccClosed ctx tLim wTmp.resetSession.arena.env kmS nucS ∧ _
              refine ⟨hREnv.symm ▸ hinvS, Or.inl (hREnv.symm ▸ hneNS), fun limC capsC hcsC => ?_⟩
              cases u32Le (getScratchExprCap wTmp.resetSession.arena >>> (1 : UInt32)) (getScratchExprCount wTmp.resetSession.arena) with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb := hRBegin limC capsC (hREnv ▸ hcsC)
                exact ⟨hb.1, hb.2.1.trans hREnv.symm, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
              | true =>
                simp only [↓reduceIte]
                have hR2 := resetSession_workerInv hR0
                have hbtEq : wTmp.resetSession.resetSession.beginTask limC capsC =
                    ({ wTmp.resetSession with taskCaps := (0 : UInt32) } : ConIxWorker).resetSession.beginTask limC capsC := by
                  rw [hResetTC wTmp.resetSession 0]; exact (hBeginTC wTmp.resetSession.resetSession 0 limC capsC).symm
                rw [hbtEq]
                have hbt := beginTask_workerInv hR2.1 (hR2.2.1.symm ▸ hcsC)
                exact ⟨hbt.1, hbt.2.1.trans hR2.2.1, hbt.2.2.1, hbt.2.2.2.1, hbt.2.2.2.2.1⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hEqNS : cmetaKind (envS.consts.meta0At cidNatSucc) = ckindEmpty := (bneU32_eq_false _ _).mp hInstNS
              have hNSVis : ∀ lim : UInt32, envS.consts.isVisibleAt cidNatSucc lim = ebS.get.consts.isVisibleAt cidNatSucc lim := by
                intro lim
                have h0 : cmetaKind (ebS.get.consts.meta0At cidNatSucc) = ckindEmpty := by
                  obtain ⟨h12, _⟩ := Bool.and_eq_true_iff.mp hDoNS
                  obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp h12
                  dsimp only [ConIxArena.env] at h1
                  cases hb : (cmetaKind (ebS.get.consts.meta0At cidNatSucc) != ckindEmpty) with
                  | false => exact (bneU32_eq_false _ _).mp hb | true => rw [hb] at h1; exact Bool.noConfusion h1
                unfold ConstSoA.isVisibleAt; rw [hEqNS, h0]; simp [ckindEmpty]
              have hwBase0 : WorkerInv envAt { wBase with taskCaps := (0 : UInt32) } :=
                { hw0 with capsSound := capsSound_zero _ envAt _ }
              have hwTmp0 : WorkerInv envAt { wTmp with taskCaps := (0 : UInt32) } :=
                workerInv_of_conIxEnvExt hwBase0 hinvS.envInv hinvS.fastSim hstepS.envExt
                  hmir0.keysClean hmir0.emptyMeta0 hinvS.keysClean hinvS.globalInj
                  hctx.storeNoEmpty hNSVis (capsSound_zero envS envAt _)
              have haTmpEnv : wTmp.arena.env = envS := envBox_wrap_get envS
              change CfkMirrorInv ctx envAt wTmp.arena.env kmS nucS enmS ∧
                CfkNatSuccClosed ctx tLim wTmp.arena.env kmS nucS ∧ _
              refine ⟨haTmpEnv.symm ▸ hinvS, haTmpEnv.symm ▸ hNSClosedS, fun limC capsC hcsC => ?_⟩
              have hWrap := hWrapBegin { wTmp with taskCaps := (0 : UInt32) } hwTmp0 limC capsC hcsC
              have hEqBT : (if u32Le (getScratchExprCap wTmp.arena >>> (1 : UInt32)) (getScratchExprCount wTmp.arena) = true
                    then wTmp.resetSession else wTmp).beginTask limC capsC =
                  (if u32Le (getScratchExprCap wTmp.arena >>> (1 : UInt32)) (getScratchExprCount wTmp.arena) = true
                    then ({ wTmp with taskCaps := (0 : UInt32) } : ConIxWorker).resetSession
                    else { wTmp with taskCaps := (0 : UInt32) }).beginTask limC capsC := by
                cases u32Le (getScratchExprCap wTmp.arena >>> (1 : UInt32)) (getScratchExprCount wTmp.arena) with
                | false => exact (hBeginTC wTmp 0 limC capsC).symm
                | true => simp only [↓reduceIte]; rw [hResetTC]; exact (hBeginTC _ 0 limC capsC).symm
              rw [hEqBT]; exact hWrap
        -- Extract Step 1 result cleanly (O(1) without touching `cfkMirrorConst 64`!)
        rcases hS1Eq : cfkEagerNatSuccStep ctx tLim fuelNS w0 km0a nuc0a enm0a with ⟨w0a, km0, nuc0, enm0⟩
        rw [hS1Eq] at hStep1; dsimp only at hStep1 ⊢
        obtain ⟨hinv0, hNSClosed, hBegin0⟩ := hStep1
        -- Step 2: `capsSnap` + `beginTask`
        let lim32 := UInt32.ofNat tLim
        let nsVis := w0a.arena.env.consts.isVisibleAt cidNatSucc lim32
        let effHN := hN && nsVis
        let capsSnap := computeCfkCapsSnap ctx envNatOpCount tLim effHN hS hP tNatOpCount
        have hCapPres : ∀ ce' : ConIxEnv, ConIxEnvKeysClean ce' →
            ce'.consts.isVisibleAt cidNatSucc lim32 = nsVis → CapsSound ce' envAt lim32 capsSnap := fun ce' hcl heq => by
          have h := computeCfkCapsSnap_sound (envNatOpCount := envNatOpCount) (tNatOpCount := tNatOpCount)
            (hN := hN) (hS := hS) (hP := hP) hctx hcl htLim32 (hN_ok htLim32) (hS_ok htLim32) (hP_ok htLim32)
          dsimp only at h; rwa [heq] at h
        have hcs0 : CapsSound w0a.arena.env envAt lim32 capsSnap := hCapPres w0a.arena.env hinv0.keysClean rfl
        have hB1 := hBegin0 lim32 capsSnap hcs0
        rcases hW1R : cfkBeginWithReset w0a lim32 capsSnap with ⟨ar1, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩
        rw [hW1R] at hB1; dsimp only at hB1 ⊢
        obtain ⟨hw1, hw1Env, hw1AD, hw1TL, hw1TC⟩ := hB1
        have hinv1a : CfkMirrorInv ctx envAt ar1.env km0 nuc0 enm0 := hw1Env ▸ hinv0
        have hNSClosed1 : CfkNatSuccClosed ctx tLim ar1.env km0 nuc0 := hw1Env ▸ hNSClosed
        have hVis1 : ar1.env.consts.isVisibleAt cidNatSucc tl1 = nsVis := by
          rw [hw1Env, hw1TL]
        have hCapPresW1 : ∀ ce' : ConIxEnv, ConIxEnvKeysClean ce' →
            ce'.consts.isVisibleAt cidNatSucc tl1 = nsVis →
            CapsSound ce' envAt tl1 tc1 := by
          rw [hw1TL, hw1TC]; exact hCapPres
        -- Step 3: Translate `tyH` (`synthPw = false, trustHash = false`)
        obtain ⟨hem0Inv, hem0Bnd, ham0Inv⟩ := hMemoBump (CfkTransPred lps false false ar1) (fun _ _ _ _ => True)
        have hTrTy := cfkTranslateToScratchGo_sound (taskLimit := tLim) (lps := lps)
          (synthPw := false) (trustHash := false) (arEpoch := ep1) (memoEpoch := mEp)
          ⟨ar1, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩
          nsVis hctx hLpsLt hLpsNd hCapPresW1
          fuelT tyH false 0 0 ar1 km0 nuc0 em0 enm0 hinv1a hw1 hNSClosed1 hVis1 hem0Inv hem0Bnd
        rcases hTrTyEq : cfkTranslateToScratchGo ctx tLim lps false false ep1 mEp fuelT tyH false 0 0 ar1 km0 nuc0 em0 enm0 with
          ⟨okTy, ar2, km2, nuc2, em2, enm2, tyId⟩
        rw [hTrTyEq] at hTrTy; dsimp only at hTrTy ⊢
        obtain ⟨hinv2, hstep2, hw2, hem2Inv, hem2Bnd, _, hokTy⟩ := hTrTy
        have hem2Sz : em2.hashesLo.size = em2.stamps.size ∧ em2.hashesHi.size = em2.stamps.size ∧
            em2.tagsLo.size = em2.stamps.size ∧ em2.tagsHi.size = em2.stamps.size ∧
            em2.keys.size = em2.stamps.size ∧ em2.vals.size = em2.stamps.size :=
          ⟨hem2Inv.1, hem2Inv.2.1, hem2Inv.2.2.1, hem2Inv.2.2.2.1, hem2Inv.2.2.2.2.1, hem2Inv.2.2.2.2.2.1⟩
        cases okTy with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨⟨hw2, hinv2, hem2Sz, hem2Bnd, ham0Inv.1, ham0Inv.2.1, hmEpNe0⟩, fun h => absurd h (by decide)⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hTyPred := hokTy rfl
          obtain ⟨_, Ty2, hTyD2, _, _, hTyT2⟩ := hTyPred
          obtain ⟨hTyLP, hTyNE, hTyEq2⟩ := hTyT2 rfl
          -- Step 4: Unconditional memo epoch bump (`P1-5`: never share `mEp` between `tyH` and `valH`) + translate `valH`
          have hStep4Memo :
              let (em2', am2', mEp2) := cfkBumpValMemo em2 am0 mEp
              HExprScratchMemoInv em2' (CfkTransPred lps (!valPreAnn) false ar2) mEp2 ∧
              HExprScratchMemoBounded em2' mEp2 ∧
              am2'.WellFormed ∧ am2'.StampsBounded mEp2 ∧ mEp2 ≠ (0 : UInt32) ∧
              (∀ Q : UInt32 → UInt32 → UInt32 → UInt32 → Prop, am2'.Inv Q mEp2) := by
            unfold cfkBumpValMemo
            have hne2 := nextEpoch_spec mEp
            rcases hne2Eq : nextEpoch mEp with ⟨e', wr'⟩
            rw [hne2Eq] at hne2; dsimp only at hne2 ⊢
            obtain ⟨he'Ne0, he'NW, _⟩ := hne2
            cases wr' with
            | true =>
              simp only [↓reduceIte]
              refine ⟨?_, hExprScratchMemo_clearStamps_bounded em2 e',
                (EpochMap32.clearStamps_inv ham0Inv.1 he'Ne0 (fun _ _ _ _ => True)).1,
                (EpochMap32.clearStamps_inv ham0Inv.1 he'Ne0 (fun _ _ _ _ => True)).2.1,
                he'Ne0, fun Q => EpochMap32.clearStamps_inv ham0Inv.1 he'Ne0 Q⟩
              rcases em2 with ⟨hlo, hhi, tlo, thi, ks, vs, st0, msk, mp⟩
              unfold HExprScratchMemoInv HExprScratchMemo.clearStamps; dsimp only
              have hsz := clearArray32_size st0
              refine ⟨hem2Sz.1.trans hsz.symm, hem2Sz.2.1.trans hsz.symm,
                      hem2Sz.2.2.1.trans hsz.symm, hem2Sz.2.2.2.1.trans hsz.symm,
                      hem2Sz.2.2.2.2.1.trans hsz.symm, hem2Sz.2.2.2.2.2.trans hsz.symm,
                      fun i hi hst0 hep => ?_⟩
              have hz : ((clearArray32 st0).getD i 0) ||| 0 = (0 : UInt32) := by
                rw [u32_or_zero, array_getD_eq_getElem! _ i _ hi, clearArray32_getElem! st0 (hsz ▸ hi)]
              rw [hz] at hst0; exact absurd hst0.symm hep
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hNW, hEq, hLt⟩ := he'NW rfl
              refine ⟨?_, fun i hi => Nat.le_trans (hem2Bnd i hi) (Nat.le_of_lt hLt),
                ham0Inv.1, (hEq ▸ EpochMap32.inv_bump_epoch ham0Inv.1 ham0Inv.2.1 hNW (fun _ _ _ _ => True)).2.1,
                he'Ne0, fun Q => hEq ▸ EpochMap32.inv_bump_epoch ham0Inv.1 ham0Inv.2.1 hNW Q⟩
              unfold HExprScratchMemoInv
              exact ⟨hem2Sz.1, hem2Sz.2.1, hem2Sz.2.2.1, hem2Sz.2.2.2.1,
                hem2Sz.2.2.2.2.1, hem2Sz.2.2.2.2.2,
                fun i hi hst0 _ => by have := hem2Bnd i hi; rw [hst0] at this; omega⟩
          rcases hS4MEq : cfkBumpValMemo em2 am0 mEp with ⟨em2', am2', mEp2⟩
          rw [hS4MEq] at hStep4Memo; dsimp only at hStep4Memo ⊢
          obtain ⟨hem2'Inv, hem2'Bnd, ham2'WF, ham2'Bnd, hmEp2Ne0, ham2'Fresh⟩ := hStep4Memo
          have hNSClosed2 := hstep2.preserves_natSuccClosed hNSClosed1
          have hVis2 : ar2.env.consts.isVisibleAt cidNatSucc tl1 = nsVis :=
            (hstep2.natSuccNoNew hNSClosed1 tl1).trans hVis1
          have hTrVal := cfkTranslateToScratchGo_sound (taskLimit := tLim) (lps := lps)
            (synthPw := !valPreAnn) (trustHash := false) (arEpoch := ep1) (memoEpoch := mEp2)
            ⟨ar1, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩
            nsVis hctx hLpsLt hLpsNd hCapPresW1
            fuelT valH isThm 0 0 ar2 km2 nuc2 em2' enm2 hinv2 hw2 hNSClosed2 hVis2 hem2'Inv hem2'Bnd
          rcases hTrValEq : cfkTranslateToScratchGo ctx tLim lps (!valPreAnn) false ep1 mEp2
              fuelT valH isThm 0 0 ar2 km2 nuc2 em2' enm2 with ⟨okVal, ar3, km3, nuc3, em3, enm3, valId⟩
          rw [hTrValEq] at hTrVal; dsimp only at hTrVal ⊢
          obtain ⟨hinv3, hstep3, hw3, hem3Inv, hem3Bnd, hpres23, hokVal⟩ := hTrVal
          have hem3Sz : em3.hashesLo.size = em3.stamps.size ∧ em3.hashesHi.size = em3.stamps.size ∧
              em3.tagsLo.size = em3.stamps.size ∧ em3.tagsHi.size = em3.stamps.size ∧
              em3.keys.size = em3.stamps.size ∧ em3.vals.size = em3.stamps.size :=
            ⟨hem3Inv.1, hem3Inv.2.1, hem3Inv.2.2.1, hem3Inv.2.2.2.1, hem3Inv.2.2.2.2.1, hem3Inv.2.2.2.2.2.1⟩
          let w3 : ConIxWorker := ⟨ar3, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩
          cases okVal with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨⟨hw3, hinv3, hem3Sz, hem3Bnd, ham2'WF, ham2'Bnd, hmEp2Ne0⟩, fun h => absurd h (by decide)⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hValPred := hokVal rfl
            cases hNR3 : (ar3.needsReset || fv1.needsReset) with
            | true =>
              simp only [↓reduceIte]
              exact ⟨⟨hw3, hinv3, hem3Sz, hem3Bnd, ham2'WF, ham2'Bnd, hmEp2Ne0⟩, fun h => absurd h (by decide)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨har3NR, hfv1NR⟩ := Bool.or_eq_false_iff.mp hNR3
              obtain ⟨Ty3, hTyD3, hTyEq3Raw, _, _⟩ := hpres23 tyId Ty2 hTyD2
              have hTyEq3 : NoLetE tyH.toExpr → Ty3 = cfkRenExpr lps tyH.toExpr := fun hnl => by
                have h2 := hTyEq2 hnl
                exact (hTyEq3Raw (h2 ▸ cfkRenExpr_noEmptyKeys _ _ hTyNE)).trans h2
              obtain ⟨_, Val, hValD3, hValNoFV3, hValLP3, hValT3⟩ := hValPred
              have hValEx3 : (valPreAnn = true ∧ (isThm = false ∨ checkValEq = true)) →
                  valH.toExpr.allLevelParamsDefined lps = true ∧ (NoLetE valH.toExpr → Val = cfkRenExpr lps valH.toExpr) := by
                rintro ⟨hvp, _⟩
                have hb : (!(!valPreAnn) && !false) = true := by simp [hvp]
                let ⟨h1, _, h3⟩ := hValT3 hb; exact ⟨h1, h3⟩
              have hValChk3 : checkValEq = true → valPreAnn = true ∧ valH.toExpr = expectedValH.toExpr ∧
                  valH.toExpr.allLevelParamsDefined lps = true ∧ (NoLetE valH.toExpr → Val = cfkRenExpr lps valH.toExpr) := by
                intro hcv
                have ⟨hvp, hveq⟩ := hChkVal hcv
                have ⟨h1, h3⟩ := hValEx3 ⟨hvp, Or.inr hcv⟩
                exact ⟨hvp, hveq, h1, h3⟩
              have hcs3 : CapsSound ar3.env envAt lim32 capsSnap :=
                hCapPres ar3.env hinv3.keysClean ((hstep3.natSuccNoNew hNSClosed2 lim32).trans (hw1TL ▸ hVis2))
              -- Step 5A: Pass-1 `checkValTaskFast`
              have hP1 := checkValTaskFast_ext_post (isThm := isThm) (fuel := fastFuel)
                hw3 hcs3 hTyD3 hValD3 har3NR hfv1NR
              rcases hP1Eq : checkValTaskFast w3 lim32 capsSnap isThm tyId valId fastFuel with ⟨w4, v⟩
              rw [hP1Eq] at hP1; dsimp only at hP1 ⊢
              obtain ⟨hw4, hext34, hw4Env, hw4AD⟩ := hP1
              have hinv4 : CfkMirrorInv ctx envAt w4.arena.env km3 nuc3 enm3 := hw4Env ▸ hinv3
              cases hv1 : (v == acceptVerdict32) with
              | true =>
                simp only [↓reduceIte]
                refine ⟨⟨hw4, hinv4, hem3Sz, hem3Bnd, ham2'WF, ham2'Bnd, hmEp2Ne0⟩, fun _ => ?_⟩
                have hAcc1 : FastAcceptOutcome (checkValTaskFast w3 lim32 capsSnap isThm tyId valId fastFuel).2 := by
                  rw [hP1Eq]; exact (beqU32_eq_true _ _).mp hv1
                obtain ⟨_, hTyB1, hTyFV1, hValB1, hValFV1, hAnnT1, hAnnV1,
                  ⟨St1, u1, hInfT1, hSortT1, hThmZ1⟩, ⟨Tv1, hInfV1, hDefV1⟩⟩ :=
                  conIxFast_accept_sound hw3 hcs3 hTyD3 hValD3
                    (Or.inr ⟨har3NR, hfv1NR⟩) (Or.inr ⟨har3NR, hfv1NR⟩) hAcc1
                exact ⟨hLpsNd, htLim32, hPreT, hTyExp, hTyLP,
                  ⟨Ty3, St1, u1, hTyEq3, hTyB1, hTyFV1, hAnnT1, hInfT1, hSortT1, hThmZ1,
                   ⟨Val, Tv1, hValLP3, hValB1, hValFV1, hAnnV1, hInfV1, hDefV1, hValEx3, hValChk3⟩⟩⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hDoP2 : (isThm && !valPreAnn && u32Lt (getScratchExprCount ar3 - getScratchExprCount ar1) 8192 &&
                    !w4.arena.needsReset && !w4.fvars.needsReset) with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨⟨hw4, hinv4, hem3Sz, hem3Bnd, ham2'WF, ham2'Bnd, hmEp2Ne0⟩, fun h => absurd h (by decide)⟩
                | true =>
                  simp only [↓reduceIte]
                  obtain ⟨h1234, hfv4NRB⟩ := Bool.and_eq_true_iff.mp hDoP2
                  obtain ⟨h123, har4NRB⟩ := Bool.and_eq_true_iff.mp h1234
                  obtain ⟨h12, _⟩ := Bool.and_eq_true_iff.mp h123
                  obtain ⟨hIsThmT, hvpNeg⟩ := Bool.and_eq_true_iff.mp h12
                  have hvpF : valPreAnn = false := by cases valPreAnn <;> simp at hvpNeg ⊢
                  have har4NR : w4.arena.needsReset = false := by cases hb : w4.arena.needsReset <;> simp [hb] at har4NRB ⊢
                  have hfv4NR : w4.fvars.needsReset = false := by cases hb : w4.fvars.needsReset <;> simp [hb] at hfv4NRB ⊢
                  -- Step 5B: Pass-2 `cfkAnnotateScratchGo` + `checkValTaskFast`
                  have hLP4 : Val.allLevelParamsDefined (List.range (UInt32.ofNat lps.length).toNat) = true := by
                    rwa [u32_ofNat_toNat hLpsLt]
                  have hAnn := cfkAnnotateScratchGo_sound (envAt := envAt)
                    mEp2 (getScratchExprCount w4.arena + 16384) (UInt32.ofNat lps.length)
                    fuelA w4 am2' valId true hw4 (ham2'Fresh _)
                    (hValD3.mono hext34) (fVarsOrdered_of_not_hasFvar _ hValNoFV3) hLP4
                  rcases hAnnEq : cfkAnnotateScratchGo mEp2 (getScratchExprCount w4.arena + 16384)
                      (UInt32.ofNat lps.length) fuelA w4 am2' valId true with ⟨w5, am5, valAnn⟩
                  rw [hAnnEq] at hAnn; dsimp only at hAnn ⊢
                  obtain ⟨hw5, hext45, _, _, _, _, _, ham5, hAnnOk⟩ := hAnn
                  have hw5Env : w5.arena.env = ar3.env := hext45.env_eq_get.trans hw4Env
                  have hinv5 : CfkMirrorInv ctx envAt w5.arena.env km3 nuc3 enm3 := hw5Env ▸ hinv3
                  cases hBad5 : (isSentinel32 valAnn || w5.arena.needsReset || w5.fvars.needsReset) with
                  | true =>
                    simp only [↓reduceIte]
                    exact ⟨⟨hw5, hinv5, hem3Sz, hem3Bnd, ham5.1, ham5.2.1, hmEp2Ne0⟩, fun h => absurd h (by decide)⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨h512, hfv5NR⟩ := Bool.or_eq_false_iff.mp hBad5
                    obtain ⟨hsAnnF, har5NR⟩ := Bool.or_eq_false_iff.mp h512
                    obtain ⟨ValAnn, hValAnnD, _, hValAnnLP0⟩ := hAnnOk hsAnnF
                    have hValAnnLP : ValAnn.allLevelParamsDefined (List.range lps.length) = true := by
                      rwa [u32_ofNat_toNat hLpsLt] at hValAnnLP0
                    have hTyD5 : ExprDenotes w5.arena tyId Ty3 := hTyD3.mono (hext34.trans hext45)
                    have hcs5 : CapsSound w5.arena.env envAt lim32 capsSnap := hw5Env ▸ hcs3
                    have hP2 := checkValTaskFast_ext_post (isThm := true) (fuel := fastFuel)
                      hw5 hcs5 hTyD5 hValAnnD har5NR hfv5NR
                    rcases hP2Eq : checkValTaskFast w5 lim32 capsSnap true tyId valAnn fastFuel with ⟨w6, v2⟩
                    rw [hP2Eq] at hP2; dsimp only at hP2 ⊢
                    obtain ⟨hw6, _, hw6Env, _⟩ := hP2
                    have hinv6 : CfkMirrorInv ctx envAt w6.arena.env km3 nuc3 enm3 := hw6Env ▸ hinv5
                    refine ⟨⟨hw6, hinv6, hem3Sz, hem3Bnd, ham5.1, ham5.2.1, hmEp2Ne0⟩, fun hv2 => ?_⟩
                    have hAcc2 : FastAcceptOutcome (checkValTaskFast w5 lim32 capsSnap true tyId valAnn fastFuel).2 := by
                      rw [hP2Eq]; exact hv2
                    obtain ⟨_, hTyB2, hTyFV2, hValB2, hValFV2, hAnnT2, hAnnV2,
                      ⟨St2, u2, hInfT2, hSortT2, hThmZ2⟩, ⟨Tv2, hInfV2, hDefV2⟩⟩ :=
                      conIxFast_accept_sound hw5 hcs5 hTyD5 hValAnnD
                        (Or.inr ⟨har5NR, hfv5NR⟩) (Or.inr ⟨har5NR, hfv5NR⟩) hAcc2
                    have hChkF : checkValEq = true → valPreAnn = true ∧ valH.toExpr = expectedValH.toExpr ∧
                        valH.toExpr.allLevelParamsDefined lps = true ∧ (NoLetE valH.toExpr → ValAnn = cfkRenExpr lps valH.toExpr) := fun hcv => by
                      have ⟨hvpT, _⟩ := hChkVal hcv; rw [hvpF] at hvpT; exact Bool.noConfusion hvpT
                    exact ⟨hLpsNd, htLim32, hPreT, hTyExp, hTyLP,
                      ⟨Ty3, St2, u2, hTyEq3, hTyB2, hTyFV2, hAnnT2, hInfT2, hSortT2, fun _ => hThmZ2 rfl,
                       ⟨ValAnn, Tv2, hValAnnLP, hValB2, hValFV2, hAnnV2, hInfV2, hDefV2,
                        fun ⟨hvpT, _⟩ => by rw [hvpF] at hvpT; exact Bool.noConfusion hvpT, hChkF⟩⟩⟩

/-- **Master Soundness Theorem for `checkCfkValTaskFast`:**
Preserves `CfkWorkerStateInv ctx envAt` on EVERY call (accept OR fallback), and whenever
`verdict = acceptVerdict32`, yields a complete `CfkFastValAccepted` certificate in
`envAt (UInt32.ofNat tLim)`! -/
theorem checkCfkValTaskFast_sound {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {envNatOpCount tLim tNatOpCount fastFuel : Nat}
    {st : CfkWorkerState} {isThm checkValEq preAnn valPreAnn hN hS hP : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr .anon}
    (hctx : CfkCtxSpec ctx envAt)
    (hst : CfkWorkerStateInv ctx envAt st)
    (hN_ok : tLim < 2 ^ 32 → hN = true → natLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hS_ok : tLim < 2 ^ 32 → hS = true → strLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hP_ok : tLim < 2 ^ 32 → hP = true → punitReady (envAt (UInt32.ofNat tLim)) = true) :
    let (st', v) := checkCfkValTaskFast ctx envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel
    CfkWorkerStateInv ctx envAt st' ∧
    (v = acceptVerdict32 →
      CfkFastValAccepted envAt isThm checkValEq preAnn valPreAnn tLim lps tyH valH expectedTyH expectedValH) := by
  unfold checkCfkValTaskFast
  exact checkCfkValTaskFastParam_sound (fuelNS := 63) (fuelT := 4096) (fuelA := 512) hctx hst hN_ok hS_ok hP_ok

end Ix.ConIx.Verify
