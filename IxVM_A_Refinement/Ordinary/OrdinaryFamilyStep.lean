import IxVM_A_Refinement.Ordinary.OrdinaryBlockStep
import IxVM_A_Refinement.Ordinary.ScopedCtxLift
import IxVM_A_Refinement.Ordinary.BridgeFormers
import IxVM_A_Refinement.Ordinary.CtorsBridgeDischarge
import IxVM_A_Refinement.Ordinary.PosAugDischarge
import IxVM_A_Refinement.Ordinary.RecsBridgeDischarge
import IxVM_A_Refinement.Ordinary.UniformStoreAr

/-! # End-to-end ordinary-record family step (`OrdinaryFamilyStep`)

Assembles all five stages of `w9-ordinary-a` into `OrdinaryBlockStep.declBlockRunJ_of_stages` and
`OrdinaryBlockStep.uniformInv_of_stages`:

1. **Disjoint-environment `OracleTables` composition** (`composeStageOracles`): combines the four
   stage oracle tables (`T_formers` at `env`, `T_ctors` and `T_pos` plus a `pinSortInf` fallback at
   `env₁`, and `T_recs` at `env_ctors`) into a single sound `T : OracleTables` with
   `OracleSound T`.
2. **`TableKeyed` `Core.ScopedCtx` lifting** (`tableKeyed_lift_consBlockInds`,
   `tableKeyed_lift_consBlockCtors`, `tableKeyed_lift_consBlockRecsT`): threads
   `EnvExt`, `Core.CoreEnvFacts`, `Core.ScopedLoadFacts`, `Core.CoreGood`, and `TableKeyed`
   across `env` → `env₁ = consBlockInds ... env` → `env_ctors = consBlockCtors ... env₁` →
   `env_recs = consBlockRecsT ... env_ctors`.
3. **Stage-by-stage assembly** (`ordinaryFamilyStep`):
   - Block recognition & `Nodup` / `NonAuxKey` / `basisPinHit = none` via
     `OrdinaryBlockParts.blockParts_of_ordinary`, `RecsBridgeDischarge.readsBlock_member_ctor_fields`,
     `RecsBridgeDischarge.nodup_of_readsBlock`, `RecsBridgeDischarge.blockParts_nodup_of_members`,
     `RecsBridgeDischarge.nonAuxKey_of_readsBlock`, and `RecsBridgeDischarge.basisPinHit_of_readsBlock`.
   - Stage 1 (Type formers) + Stage 6 (Index sorts) via
     `BridgeFormers.blockIndsRunJ_and_idxSorts_of_check_originals_and_peers`, re-instantiated over
     the composed `T` via `FormersRun.blockIndsRunJ_oracleOps` and `FormersRun.checkBlockIdxSorts_oracleOps`.
   - Stage 2 (Constructors) via `CtorsBridgeDischarge.blockCtorsRunJ_of_readsBlock_and_guards`.
   - Stage 3 (Positivity, classes, `nestSeeds`, `memberFree`) via
     `PosAugDischarge.positivity_and_classes_discharged`.
   - Stage 4 (Recursor generation, stored recursors, rule firing) via
     `BridgeRecs.checkBlockRec_of_scopedRecSlots`,
     `RecsBridgeDischarge.checkStoredRecs_of_scopedRecSlots_letFree`, and
     `BridgeRecs.tgtStoredRules_fire_ne_inert_of_scopedMajor`.
   - Stage 5 (Projection tables) via `RecsBridgeDischarge.checkBlockTables_of_scopedProj_discharged`.
   - Final installation via `OrdinaryBlockStep.declBlockRunJ_of_stages` and
     `OrdinaryBlockStep.uniformInv_of_stages`, yielding:
     `BlockRouteJ rulesJ cS.env (Declared.block data es) p₀.nP env₂`,
     `IxVM.Refinement.Decl.Uniform.Inv V env₂`,
     `IxVM.Consistency.claimedEnv env₂ = env₂`, and
     `∀ k, ¬ HasModel env₂ k`.
4. **Explicit residual bundle** (`OrdinaryStepResidual`): collects every remaining narrow upstream
   bridge obligation in a single machine-checked structure. -/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

/-! ## Section 1: Disjoint-environment `OracleTables` composition -/

/-- Compose the four stage oracle tables across `env`, `env₁`, and `env_ctors`, with a
`pinSortInf OracleTables.empty` fallback on `env₁` so `checkBlockIdxSorts` always finds
sort-reducing types for index domains without overriding `T_ctors` or `T_pos`. -/
noncomputable def composeStageOracles
    (env env₁ env_ctors : Env .anon)
    (T_formers T_ctors T_pos T_recs : OracleTables) : OracleTables :=
  (T_formers.atEnv env).union
    ((((T_ctors.union T_pos).union (pinSortInf OracleTables.empty)).atEnv env₁).union
      (T_recs.atEnv env_ctors))

theorem oracleSound_composeStageOracles
    {env env₁ env_ctors : Env .anon}
    {T_formers T_ctors T_pos T_recs : OracleTables}
    (hF : OracleSound T_formers) (hC : OracleSound T_ctors)
    (hP : OracleSound T_pos) (hR : OracleSound T_recs) :
    OracleSound (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs) := by
  unfold composeStageOracles
  exact OracleSound.union
    (OracleSound.atEnv env hF)
    (OracleSound.union
      (OracleSound.atEnv env₁
        (OracleSound.union (OracleSound.union hC hP) (oracleSound_pinSortInf oracleSound_empty)))
      (OracleSound.atEnv env_ctors hR))

theorem composeStageOracles_ann_env
    {env env₁ env_ctors : Env .anon}
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {e e' : Expr .anon}
    (h : T_formers.ann env d e = some e') :
    (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs).ann env d e =
      some e' := by
  unfold composeStageOracles
  exact OracleTables.union_ann_left (by rw [OracleTables.atEnv_ann_self]; exact h)

theorem formerOk_composeStageOracles
    {env env₁ env_ctors : Env .anon}
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (h : FormerOk T_formers env nP ms tyA s) :
    FormerOk (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs)
      env nP ms tyA s where
  fresh := h.fresh
  notReserved := h.notReserved
  notProjFn := h.notProjFn
  lpsNodup := h.lpsNodup
  bounded := h.bounded
  noFvar := h.noFvar
  lpsRaw := h.lpsRaw
  lpsAnn := h.lpsAnn
  constsResolve := h.constsResolve
  ann := composeStageOracles_ann_env h.ann
  tele := h.tele
  typed := h.typed

theorem consBlockInds_consts_length (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat) (env : Env .anon),
      (consBlockInds p₁ isRec cvTas i env).consts.length = env.consts.length + cvTas.length
  | [], _, _ => by simp [consBlockInds]
  | _ :: rest, i, env => by
    simp only [consBlockInds]
    rw [consBlockInds_consts_length p₁ isRec rest (i + 1)]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem consSumCtors_consts_length (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (env : Env .anon),
      (consSumCtors nP cs env).consts.length = env.consts.length + cs.length
  | [], _ => by simp [consSumCtors]
  | _ :: rest, env => by
    simp only [consSumCtors]
    rw [consSumCtors_consts_length nP rest]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem consBlockCtors_consts_length (nP : Nat) :
    ∀ (ctorsAs : List (List (ConstantVal .anon × Nat))) (env : Env .anon),
      (consBlockCtors nP ctorsAs env).consts.length =
        env.consts.length + (ctorsAs.map List.length).sum
  | [], _ => by simp [consBlockCtors]
  | cs :: rest, env => by
    simp only [consBlockCtors, List.map_cons, List.sum_cons]
    rw [consBlockCtors_consts_length nP rest, consSumCtors_consts_length nP cs]
    omega

theorem env_ne_consBlockInds_cons {env : Env .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cv0 : ConstantVal .anon} {rest : List (ConstantVal .anon)} {i : Nat} :
    env ≠ consBlockInds p₁ isRec (cv0 :: rest) i env := by
  intro heq
  have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
  rw [consBlockInds_consts_length] at hlen
  simp at hlen

theorem env_ne_consBlockCtors_consBlockInds_cons {env : Env .anon} {p₁ : BlockShape .anon}
    {isRec : Bool} {cv0 : ConstantVal .anon} {rest : List (ConstantVal .anon)} {i nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} :
    env ≠ consBlockCtors nP ctorsAs (consBlockInds p₁ isRec (cv0 :: rest) i env) := by
  intro heq
  have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
  rw [consBlockCtors_consts_length, consBlockInds_consts_length] at hlen
  simp at hlen
  omega

theorem composeStageOracles_ann_env₁_ctors
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {e e' : Expr .anon}
    (h : T_ctors.ann env₁ d e = some e') :
    (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs).ann env₁ d e =
      some e' := by
  classical
  unfold composeStageOracles
  have hleft : (T_formers.atEnv env).ann env₁ d e = none := by
    simp [OracleTables.atEnv, hne.symm]
  rw [OracleTables.union_ann_right hleft]
  refine OracleTables.union_ann_left ?_
  rw [OracleTables.atEnv_ann_self]
  exact OracleTables.union_ann_left (OracleTables.union_ann_left h)

theorem composeStageOracles_inf_env₁_ctors
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {e t : Expr .anon}
    (h : T_ctors.inf env₁ d e = some t) :
    (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs).inf env₁ d e =
      some t := by
  classical
  unfold composeStageOracles
  have hleft : (T_formers.atEnv env).inf env₁ d e = none := by
    simp [OracleTables.atEnv, hne.symm]
  rw [OracleTables.union_inf_right hleft]
  refine OracleTables.union_inf_left ?_
  rw [OracleTables.atEnv_inf_self]
  exact OracleTables.union_inf_left (OracleTables.union_inf_left h)

theorem composeStageOracles_srt_env₁_ctors
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {t : Expr .anon} {u : Level}
    (h : T_ctors.srt env₁ d t = some u) :
    (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs).srt env₁ d t =
      some u := by
  classical
  unfold composeStageOracles
  have hleft : (T_formers.atEnv env).srt env₁ d t = none := by
    simp [OracleTables.atEnv, hne.symm]
  rw [OracleTables.union_srt_right hleft]
  refine OracleTables.union_srt_left ?_
  rw [OracleTables.atEnv_srt_self]
  exact OracleTables.union_srt_left (OracleTables.union_srt_left h)

theorem composeStageOracles_ann_env_ctors_recs
    {env env₁ env_ctors : Env .anon} (hne0 : env ≠ env_ctors)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {e e' : Expr .anon}
    (hdisj : env₁ = env_ctors → (T_ctors.union T_pos).ann env₁ d e = none)
    (h : T_recs.ann env_ctors d e = some e') :
    (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs).ann env_ctors d e =
      some e' := by
  classical
  unfold composeStageOracles
  have hleft0 : (T_formers.atEnv env).ann env_ctors d e = none := by
    simp [OracleTables.atEnv, hne0.symm]
  rw [OracleTables.union_ann_right hleft0]
  have hleft1 : (((T_ctors.union T_pos).union (pinSortInf OracleTables.empty)).atEnv env₁).ann
      env_ctors d e = none := by
    by_cases h1 : env_ctors = env₁
    · subst h1
      rw [OracleTables.atEnv_ann_self]
      rw [OracleTables.union_ann_right (hdisj rfl)]
      rfl
    · simp [OracleTables.atEnv, h1]
  rw [OracleTables.union_ann_right hleft1, OracleTables.atEnv_ann_self]
  exact h

theorem idxSortsPinned_composeStageOracles
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁) (hext : EnvExt env env₁)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    (hinfSort : ∀ d e ty, (T_ctors.union T_pos).inf env₁ d e = some ty →
      ∃ u, rulesJ.sort env₁ d ty u)
    {nP : Nat} {ms : MemberShape .anon} {cvTa : ConstantVal .anon} {stype : Expr .anon}
    (hinf : rulesJ.infer env 0 cvTa.type stype) :
    IdxSortsPinned (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs)
      env₁ nP ms cvTa := by
  classical
  intro fvs body hop j hj
  set dom := ((fvs.drop nP)[j]'hj).fvarTypeD
  have hleft : (T_formers.atEnv env).inf env₁ (nP + j) dom = none := by
    simp [OracleTables.atEnv, hne.symm]
  cases hcp : (T_ctors.union T_pos).inf env₁ (nP + j) dom with
  | some ty =>
    obtain ⟨u, hu⟩ := hinfSort (nP + j) dom ty hcp
    refine ⟨ty, u, ?_, hu⟩
    unfold composeStageOracles
    rw [OracleTables.union_inf_right hleft]
    refine OracleTables.union_inf_left ?_
    rw [OracleTables.atEnv_inf_self]
    exact OracleTables.union_inf_left hcp
  | none =>
    have hex : ∃ domTy u, rulesJ.infer env₁ (nP + j) dom domTy ∧ rulesJ.sort env₁ (nP + j) domTy u :=
      former_idx_doms_have_sorts hext hinf hop j hj
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).choose, ?_,
      (Classical.choose_spec hex).choose_spec.2⟩
    unfold composeStageOracles
    rw [OracleTables.union_inf_right hleft]
    refine OracleTables.union_inf_left ?_
    rw [OracleTables.atEnv_inf_self, OracleTables.union_inf_right hcp]
    unfold pinSortInf
    dsimp only
    rw [dite_eq_left hex]

/-! ## Section 2: `TableKeyed` `Core.ScopedCtx` lifting across all 3 partial environments -/

/-- `consBlockInds` preserves `Decl.NonAuxKey` on all environment constants. -/
theorem env_nonAux_consBlockInds {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {env : Env .anon},
      (∀ ci ∈ env.consts, Decl.NonAuxKey ci.name) →
      (∀ cv ∈ cvTas, Decl.NonAuxKey cv.name) →
      ∀ ci ∈ (consBlockInds p₁ isRec cvTas i env).consts, Decl.NonAuxKey ci.name
  | [], _, env, henv, _ => henv
  | cv :: rest, i, env, henv, hcvs => by
    unfold consBlockInds
    refine env_nonAux_consBlockInds (fun ci hci => ?_)
      (fun x hx => hcvs x (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.mp hci with rfl | hmem
    · exact hcvs cv List.mem_cons_self
    · exact henv ci hmem

/-- Every non-auxiliary key is distinct from `projTableName T`. -/
theorem ne_projTableName_of_nonAuxKey {k : Key .anon} (h : Decl.NonAuxKey k) (T : Key .anon) :
    k ≠ projTableName T := by
  intro heq
  unfold projTableName at heq
  exact h T _ heq

/-- **Stage 1 `TableKeyed` `ScopedCtx` lift** (`env` → `env₁ = consBlockInds p₁ isRec cvTas 0 env`). -/
theorem tableKeyed_lift_consBlockInds {cS : Core.ScopedCtx} [cS.TableKeyed]
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {calls : List (Call F)}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (heta : EtaStable cS.env)
    (hnd : (cvTas.map (·.name)).Nodup)
    (hfresh : ∀ cv ∈ cvTas, cS.env.find? cv.name = none)
    (hnt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T)
    (hwf : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve cS.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true)
    (hnew : ∀ added : List (ConstantInfo .anon),
      consBlockInds p₁ isRec cvTas 0 cS.env = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added) :
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    EnvExt cS.env env₁ ∧
    Core.CoreEnvFacts cS₁.toCtx ∧
    Core.ScopedLoadFacts cS₁ ∧
    Core.CoreGood cS₁ calls := by
  obtain ⟨hef₁, hext₁⟩ := coreEnvFacts_consBlockInds (isRec := isRec) hef hnd hfresh hnt hwf
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas 0
  have hloads₁ : Core.ScopedLoadFacts (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)) := by
    have hnl := hnew added (heq cS.env) hmem
    have hextA : EnvExt cS.env ⟨added ++ cS.env.consts⟩ := by simpa [heq] using hext₁
    have hres := scopedLoadFacts_lift_tableKeyed hlf hextA heta hnl
    simpa [heq] using hres
  exact ⟨hext₁, hef₁, hloads₁, coreGood_liftScopedCtx hgood⟩

/-- **Stage 2 `TableKeyed` `ScopedCtx` lift** (`env₁` → `env_ctors = consBlockCtors nP ctorsAs env₁`). -/
theorem tableKeyed_lift_consBlockCtors {cS₁ : Core.ScopedCtx} [cS₁.TableKeyed]
    {nP : Nat} {ctorsAs : List (List (ConstantVal .anon × Nat))} {calls : List (Call F)}
    (hef : Core.CoreEnvFacts cS₁.toCtx)
    (hlf : Core.ScopedLoadFacts cS₁)
    (hgood : Core.CoreGood cS₁ calls)
    (heta : EtaStable cS₁.env)
    (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, cS₁.env.find? x.1.name = none)
    (hnt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T)
    (hwf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve cS₁.env = true ∧ x.1.type.looseBVarsBounded 0 = true)
    (hnew : ∀ added : List (ConstantInfo .anon),
      consBlockCtors nP ctorsAs cS₁.env = ⟨added ++ cS₁.env.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 nP x.2) →
      NewLoads (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩) added) :
    let env_ctors := consBlockCtors nP ctorsAs cS₁.env
    let cS₂ := liftScopedCtx cS₁ env_ctors
    EnvExt cS₁.env env_ctors ∧
    Core.CoreEnvFacts cS₂.toCtx ∧
    Core.ScopedLoadFacts cS₂ ∧
    Core.CoreGood cS₂ calls := by
  obtain ⟨hef₂, hext₂⟩ := coreEnvFacts_consBlockCtors (nP := nP) hef hnd hfresh hnt hwf
  obtain ⟨added, heq, hmem⟩ := consBlockCtors_added nP ctorsAs
  have hloads₂ : Core.ScopedLoadFacts (liftScopedCtx cS₁ (consBlockCtors nP ctorsAs cS₁.env)) := by
    have hnl := hnew added (heq cS₁.env) hmem
    have hextA : EnvExt cS₁.env ⟨added ++ cS₁.env.consts⟩ := by simpa [heq] using hext₂
    have hres := scopedLoadFacts_lift_tableKeyed hlf hextA heta hnl
    simpa [heq] using hres
  exact ⟨hext₂, hef₂, hloads₂, coreGood_liftScopedCtx hgood⟩

/-- **Stage 3 `TableKeyed` `ScopedCtx` lift** (`env_ctors` → `env_recs = consBlockRecsT ... env_ctors`). -/
theorem tableKeyed_lift_consBlockRecsT {cS₂ : Core.ScopedCtx} [cS₂.TableKeyed]
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    {calls : List (Call F)}
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (heta : EtaStable cS₂.env)
    (hfresh : ∀ o ∈ out, cS₂.env.find? o.1.name = none)
    (hnt : ∀ o ∈ out, ∀ T : Key .anon, o.1.name ≠ projTableName T)
    (hstore' : Ix.Kernel.Open.StoreInv (consBlockRecsT f res p 0 out cS₂.env))
    (hnewRecEnv : NewRecEnvFacts cS₂.toCtx (consBlockRecsT f res p 0 out cS₂.env) out)
    (hnewRecLoads : ∀ added : List (ConstantInfo .anon),
      consBlockRecsT f res p 0 out cS₂.env = ⟨added ++ cS₂.env.consts⟩ →
      (∀ ci ∈ added, ∃ o ∈ out, ∃ mI rP rules, ci = .recInfo o.1 mI rP rules) →
      NewRecLoads (liftScopedCtx cS₂ ⟨added ++ cS₂.env.consts⟩) added) :
    let env_recs := consBlockRecsT f res p 0 out cS₂.env
    let cS₃ := liftScopedCtx cS₂ env_recs
    EnvExt cS₂.env env_recs ∧
    Core.CoreEnvFacts cS₃.toCtx ∧
    Core.ScopedLoadFacts cS₃ ∧
    Core.CoreGood cS₃ calls := by
  obtain ⟨hef₃, hext₃⟩ := coreEnvFacts_consBlockRecsT hef hfresh hnt hstore' hnewRecEnv
  obtain ⟨added, heq, hmem⟩ := consBlockRecsT_added f res p 0 out
  have hloads₃ : Core.ScopedLoadFacts (liftScopedCtx cS₂ (consBlockRecsT f res p 0 out cS₂.env)) := by
    have hnrl := hnewRecLoads added (heq cS₂.env) hmem
    have hnl : NewLoads (liftScopedCtx cS₂ ⟨added ++ cS₂.env.consts⟩) added :=
      hnrl.toNewLoads (fun ci hci =>
        let ⟨o, _, mI, rP, rules, hci'⟩ := hmem ci hci
        ⟨o.1, mI, rP, rules, hci'⟩)
    have hextA : EnvExt cS₂.env ⟨added ++ cS₂.env.consts⟩ := by simpa [heq] using hext₃
    have hres := scopedLoadFacts_lift_tableKeyed hlf hextA heta hnl
    simpa [heq] using hres
  exact ⟨hext₃, hef₃, hloads₃, coreGood_liftScopedCtx hgood⟩

/-! ## Section 3: Explicit residual obligation bundle (`OrdinaryStepResidual`) -/

/-- Exact machine-checked list of all remaining upstream bridge obligations needed to run
`ordinaryFamilyStep` end-to-end.

Grouped by stage:
- **Stage 0 (Block recognition & projection records)**: `Declared.ReadsBlock`,
  `DeclaredElimination`, `EndsAt`/`Returns` on members/ctors, `reservedBasisNames` checks, and
  projection-record presence in `cS.E` (for `Nodup`).
- **Stage 1 (Formers + `env`→`env₁` lift)**: observed `check_originals` and `peers_agree` runs,
  `EtaStable cS.env`, and `NewLoads` for `consBlockInds`.
- **Stage 2 (Constructors + `env₁`→`env_ctors` lift)**: `T_ctors`, per-member
  `check_modeled_ctors` and `check_modeled_ctor_guards` runs, `EtaStable env₁`, constructor
  well-formedness, and `NewLoads` for `consBlockCtors`.
- **Stage 3 (Positivity, classes, `nestSeeds`, `memberFree`)**: `T_pos`, `AuxClassesTrace`,
  motive-first recursor prefix layout, and `hctxData` (`BlockPeerMeta`, `PosAugDischargedHyps`
  including `whnfTransport`, class/positivity traces, and `houtside`).
- **Stage 4 (Recursor generation, stored recursors, firing, `env_ctors`→`env_recs` lift)**:
  `T_recs`, `ScopedRecSlotFacts`, `classesNfs`/`classesCtors`/`classFormerTy`/`prefixBinders`/
  `classRecTysOk`/`classRecsRulesOk`, `ScopedMajorFacts`, `checkStoredRecs` (`resetMeta`
  agreement), `EtaStable env_ctors`, `NewRecEnvFacts`, and `NewRecLoads`.
- **Stage 5 (Projection tables)**: per-structure-field `ScopedProjectionFieldCheck` at `env_recs`. -/
structure OrdinaryStepResidual
    (cS : ScopedCtx) [cS.TableKeyed]
    (calls : List (Call F))
    (b₀ bRec : ByteAddr) (ptrBlk : SV)
    (m0 : Member) (dataRest : List Member) (es : List Eliminator)
    (delta : Nat)
    (T_ctors T_pos T_recs : OracleTables) : Prop where
  /-- Well-formedness of the role table and `AuxRootSynced` in the initial environment. -/
  ht : cS.t.check = .ok ()
  htwf : cS.t.wf = true
  hstore_run : LoadedReads.RunStore calls cS.E
  hstore_env : Ix.Kernel.Open.StoreInv cS.env
  hef : Core.CoreEnvFacts cS.toCtx
  hlf : Core.ScopedLoadFacts cS
  hgood : Core.CoreGood cS calls
  hall : ∀ cl, cS.allowed cl
  hauxSynced : Decl.AuxRootSynced cS.env
  -- Stage 0: Block recognition & Nodup
  hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk (m0 :: dataRest) es
  helim : DeclaredElimination (m0 :: dataRest) es
  hdelta : delta ≤ 1
  he0 : ∀ e0, es[0]? = some e0 →
    e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)
  hends : ∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u
  hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false
  hresC : ∀ m ∈ (m0 :: dataRest), ∀ c ∈ m.ctors, reservedBasisNames.contains c.key = false
  hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false
  hret : ∀ m ∈ (m0 :: dataRest), ∀ c ∈ m.ctors,
    Declared.Returns (m0.raw.params + c.raw.fields) c.raw.type m.key m0.raw.lvls
  hmemLt : (m0 :: dataRest).length < UInt64.size
  hctorLt : ∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size
  hrecLt : es.length < UInt64.size
  hprojInd : ∀ (j : Nat) (m : Member), (m0 :: dataRest)[j]? = some m →
    ∃ ind, recordOf cS.E (memberAddr (ixAddr b₀) j (.indc ind)) =
      some (memberProjection (ixAddr b₀) j (.indc ind))
  hprojCtor : ∀ (j : Nat) (m : Member) (k : Nat) (ct : FieldRow),
    (m0 :: dataRest)[j]? = some m → m.ctors[k]? = some ct →
    recordOf cS.E (ctorAddr (ixAddr b₀) j k) =
      some (constructorProjection (ixAddr b₀) j k)
  hprojRec : ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
    ∃ r, recordOf cS.E (memberAddr (ixAddr bRec) j (.recr r)) =
      some (memberProjection (ixAddr bRec) j (.recr r))
  -- Stage 1: Formers (`check_originals` + `peers_agree`) & `env` → `env₁` lift
  hstage1 : ∀ (p₀ : BlockParts .anon),
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    ∃ (csOrig csPeers : List (Call F)) (h₀ h₀' h₁ h₁' : Heap F)
      (rc₀ block originals np₀ nl₀ outOrig : SV)
      (rc₁ typeAddrs nl₁ lvl0 outPeers : SV) (ℓ0 : KLevel)
      (bytes : ByteArray) (src : Ixon.Constant) (ms : Array Ixon.MutConst)
      (inds : List Ixon.Inductive) (xs : List ByteAddr)
      (blob : _root_.Address → Option ByteArray),
      Core.RCRep cS.t cS.lim h₀ rc₀ ∧
      Core.RCRep cS.t cS.lim h₁ rc₁ ∧
      RepKLevel h₁ ℓ0 lvl0 ∧
      Bounded calls ∧
      ¬ HashConflict calls ∧
      BlobCoverage calls blob ∧
      Hashed calls bytes ∧
      _root_.Address.blake3Pure bytes = ixAddr b₀ ∧
      Ixon.deConstantExact bytes = .ok src ∧
      src.info = .muts ms ∧
      ms.size < 2 ^ 39 ∧
      ms.toList = inds.map .indc ∧
      (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m, #[], #[], #[], #[]⟩)) ∧
      AddressRef h₀ b₀ block ∧
      RepList addrListEnum AddressRef h₀ xs originals ∧
      RepList addrListEnum AddressRef h₁ xs typeAddrs ∧
      xs.length = ms.size ∧
      xs.map ixAddr = (ms.toList.mapIdx fun i m =>
        Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m)) ∧
      (∀ cl ∈ csOrig, cl ∈ calls) ∧
      ObsFn Obs.W "KernelModeled::check_originals"
        [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig ∧
      (∀ cl ∈ csPeers, cl ∈ calls) ∧
      ObsFn Obs.W "KernelModeled::peers_agree"
        [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers ∧
      (∀ j (hj : j < (m0 :: dataRest).length),
        ∃ ind, inds[j]? = some ind ∧
          p₀.nP = ind.params.toNat ∧
          (m0 :: dataRest)[j].key = Core.keyOf cS.t (memberAddr (ixAddr b₀) j (.indc ind)) ∧
          (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
          (exprReader cS.t blob src id (blockSelf cS.t (ixAddr b₀) ms)).read ind.typ =
            .ok (m0 :: dataRest)[j].type) ∧
      (∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none)
  heta₀ : EtaStable cS.env
  hlift₁ : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon) (cvTas : List (ConstantVal .anon)),
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    (∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve cS.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true) ∧
    (∀ added : List (ConstantInfo .anon),
      env₁ = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added)
  -- Stages 2–5 oracle tables soundness and residual stage bridges
  hT_ctors : OracleSound T_ctors
  hT_pos : OracleSound T_pos
  hT_recs : OracleSound T_recs
  hinfSort_env₁ : ∀ (env₁ : Env .anon) d e ty,
    (T_ctors.union T_pos).inf env₁ d e = some ty → ∃ u, rulesJ.sort env₁ d ty u
  -- Stage 2: Constructors & `env₁` → `env_ctors` lift
  hstage2 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    OracleSound T_formers →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    cvTas.length = p.members.length →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∃ (ind_lvl : KLevel),
      (∀ m u d, (m0 :: dataRest)[0]? = some m →
        EndsAt (m.raw.params + m.raw.indices) m.type u →
        (d == (1 : Nat)) = u.isNeverZero →
        p.large = (d == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u) ∧
      m0.raw.lvls < 4294967296 ∧
      p.nP < 72057594037927936 ∧
      Core.LvEq p.resSort ind_lvl ∧
      p.isProp = (Level.isEquiv p.resSort .zero == some true) ∧
      (∀ idx < p.members.length,
        ∃ (mem : Member) (cvTa : ConstantVal .anon)
          (rcCtors blockArgCtors rCtors : SV) (startCtors stopCtors : Heap F)
          (csCtors : List (Call F))
          (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SV)
          (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
          (m0 :: dataRest)[idx]? = some mem ∧
          cvTas[idx]? = some cvTa ∧
          idx < 72057594037927936 ∧
          cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
          mem.shape.nIdx < 72057594037927936 ∧
          mem.shape.ctors.length < 72057594037927936 ∧
          (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
          (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
          (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
          Core.RCRep cS₁.t cS₁.lim startCtors rcCtors ∧
          Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
          (∀ cl ∈ csCtors, cl ∈ calls) ∧
          ObsFn W "KernelCheck::check_modeled_ctors"
            [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
              .field (m0.raw.lvls : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
            startCtors rCtors stopCtors csCtors ∧
          Core.RCRep cS₁.t cS₁.lim startGuards rcGuards ∧
          Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
          Decl.TmExact cS₁.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
          RepKLevel startGuards ind_lvl lvl0 ∧
          (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
          (∀ cl ∈ csGuards, cl ∈ calls) ∧
          ObsFn W "KernelModeled::check_modeled_ctor_guards"
            [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
              membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
            startGuards rGuards stopGuards csGuards)
  hlift₂ : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat))),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    EtaStable env₁ ∧
    ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup ∧
    (∀ cs ∈ ctorsAs, ∀ x ∈ cs, env₁.find? x.1.name = none) ∧
    (∀ cs ∈ ctorsAs, ∀ x ∈ cs, Decl.NonAuxKey x.1.name) ∧
    (∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve env₁ = true ∧ x.1.type.looseBVarsBounded 0 = true) ∧
    (∀ added : List (ConstantInfo .anon),
      env_ctors = ⟨added ++ env₁.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
      NewLoads (liftScopedCtx cS₁ ⟨added ++ env₁.consts⟩) added)
  -- Stage 3: Positivity, classes, `nestSeeds`, `memberFree`
  hstage3 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₁ := liftScopedCtx cS env₁
    let T := composeStageOracles cS.env env₁ env_ctors T_formers T_ctors T_pos T_recs
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∃ (rc block paramsV blockLevelV entries members nl np : SV)
      (hAux hAux' : Heap F)
      (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
      (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux' ∧
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys.length) ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
        p₁.memberNames[t]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
      (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
        e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
      (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        BlockPeerMeta cS₁ ctx b₀ ∧
        PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
        (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
          rulesJ.whnf env₁ d_circ e_raw w_raw →
          exprMentionsAny ctx.names e_raw = false →
          PosRel ctx d_circ dep e_raw e_nest →
          ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
            PosRel ctx d_circ dep w_raw w_nest) ∧
        (∀ k ∈ motiveKeys,
          ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
        (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
          ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
        (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
          (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
          ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
            { classKeyCanon ctx.params k with ds := ds' }) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
            c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
            (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
            (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          LevelParam.nodup c.1.levelParams = true ∧
          ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
            ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
              (∀ h₀, Heap.Extends h h₀ →
                RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
              (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                v₂ ≠ .field 0 →
                NoLetHeap h₂ wv) ∧
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
              Core.RCRep cS₁.t cS₁.lim h rc ∧
              Core.TypesRep cS₁.κ Γ h d_circ types ∧
              Core.GhostScoped Γ d_circ ∧
              Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
              PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
              crest.stripPis c.2 = some (bs, body) ∧
              ∀ fuel ks nds cur,
                FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                  c.2 0 crest ks nds cur →
                (((List.range c.2).any fun i =>
                  ks.getD i .ordinary != .ordinary &&
                  structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
                nestResHead cur = true ∧
                cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
        (∀ (rootFuel : Expr .anon → Nat)
            (outss : List (List (List NestFieldKind × Expr .anon))),
          ctorsAs.length = outss.length →
          (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
            ctorsAs[m]? = some cs → outss[m]? = some os →
            CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
              (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
          ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
            ctorsAs[m]? = some cs →
            ∀ (os : List (List NestFieldKind × Expr .anon)),
              outss[m]? = some os →
              ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
              ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                o.2.allLevelParamsDefined ctx.lps = true ∧
                ∃ xq : List (Expr .anon) × Expr .anon,
                  openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                  ∀ j < c.2, ∃ fv ty u,
                    xq.1[j]? = some fv ∧
                    (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                    (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                    ((Level.isEquiv ctx.sort .zero == some true) = false →
                      ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
        (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
          checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
          ∀ M ∈ Ms, M.member = none →
            let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
            ∃ cvC capsC ty sL F,
              ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
              s.1.lvls.length = cvC.levelParams.length ∧
              (cvC.type.stripPis s.1.ds.length).isSome = true ∧
              instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
              ty.piBinders.2 = .sort sL ∧
              ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
              (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
              ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
        (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
        (∀ x ∈ holes, x.occDeep p.memberNames = false))
  -- Stage 4: Recursor generation, stored recursors, firing, & `env_ctors` → `env_recs` lift
  hstage4 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (ctx : NestCtx .anon) (rd : ClassRead .anon) (Ms : List (TargetMajor .anon))
      (_outss : List (List (List NestFieldKind × Expr .anon))) (st : NestState .anon)
      (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
    let T := composeStageOracles cS.env env₁ env_ctors T_formers T_ctors T_pos T_recs
    Core.CoreEnvFacts cS₂.toCtx →
    Core.ScopedLoadFacts cS₂ →
    ∃ (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F)
      (Ms' : List (TargetMajor .anon))
      (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
      (ctors : List (List (ClassCtor .anon))) (formerTysC : List (Expr .anon))
      (pre : List (Expr .anon × BinderMeta))
      (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      p.toBlockShape.recs.length = es.length ∧
      p.toBlockShape.recs.length = tyAs.length ∧
      (delta = 1 → p.toBlockShape.elim = m0.raw.lvls) ∧
      (∀ rcS ∈ p.toBlockShape.recs,
        rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) ∧
      (∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false) ∧
      ((p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
        List.range p.toBlockShape.k) ∧
      (p.toBlockShape.recs.map (·.cvR.name)).Nodup ∧
      (∀ m u d, (m0 :: dataRest)[0]? = some m →
        EndsAt (m.raw.params + m.raw.indices) m.type u →
        (d == (1 : Nat)) = u.isNeverZero →
        p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero) ∧
      Core.RCRep cS₂.t cS₂.lim hStart rc ∧
      (∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
        p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
        ∃ (slotAddr : ByteAddr),
          rcS.cvR.levelParams.length < 4294967296 ∧
          env_ctors.find? rcS.cvR.name = none ∧
          reservedBasisNames.contains rcS.cvR.name = false ∧
          rcS.cvR.name.isProjFnShape = false ∧
          rcS.cvR.type.looseBVarsBounded 0 = true ∧
          rcS.cvR.type.hasFvar = false ∧
          rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
          (env₁ = env_ctors → (T_ctors.union T_pos).ann env₁ 0 rcS.cvR.type = none) ∧
          T_recs.ann env_ctors 0 rcS.cvR.type = some tyA ∧
          tyA.constsResolve env_ctors = true ∧
          (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
          ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
              j slotAddr hStart hEnd ∧
            ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
              Heap.Extends hStart h →
              ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
              loadValue m₁ x = .ok ci →
              ci = .construct "KernelTypes::KConstantInfo" "Rec"
                [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
              ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
                (.field (j : F)) ci m₁ m₂ →
              nl' = .field (rcS.cvR.levelParams.length : F) ∧
              ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
      classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms =
        .ok Ms' ∧
      classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' =
        .ok ctors ∧
      (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC ∧
      (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
        some pre ∧
      classRecTysOk (oracleOps T) (mkFEnv env_ctors)
        ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
        p.toBlockShape.k p.toBlockShape.recs
        ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
        rd.recCls = .ok cvGs ∧
      classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
        (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctors))
        ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
        (classRecOf rd.recCls cvGs)
        (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
        cvGs rd.recCls = .ok out ∧
      -- Major-premise checks for firing (`rl.fire ≠ .inert`)
      (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some entry →
        ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
          (np_n nmot_n nmin_n ni_n : Nat),
          np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
          p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
          p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
          cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
          ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
            (.field (ni_n : F)) expected aux args levels hm hm' ∧
          (∀ m, entry.2.1.member = some m →
            aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
            Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
            ∃ expLvls, RepKLevelList hm expLvls levels ∧
              ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
                expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                  (entry.1.levelParams.map Level.param))) ∧
          (entry.2.1.member = none →
            entry.1.type.constsResolve env_ctors = true ∧
            entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
            ∀ lvls pins,
              Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
                (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
              pins.length = entry.2.1.nPc)) ∧
      -- Stored recursors (`checkStoredRecs` with `out' = out` via `resetMeta` agreement)
      blockHasLet p.toBlockShape = false ∧
      es.length = out.length ∧
      (∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some g → g.2.1.member.isSome = true →
        ∀ ct ∈ g.2.1.ctors, ∀ TKey cv caps, env_ctors.find? TKey = some (.indInfo cv caps) →
          caps.ruleK = false) ∧
      (∀ (j : Nat) (e : Eliminator)
        (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out[j]? = some g →
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.2.length ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
        ∃ sh,
          storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
          sh.rules.length = g.2.2.length ∧
          letFree g.1.type = true ∧
          g.1.type.hasFvar = false ∧
          g.1.type.allLevelParamsDefined g.1.levelParams = true ∧
          g.1.type.resetMeta = e.type.resetMeta ∧
          HasLeanBinders (sh.typePos g.1.type) .plain g.1.type ∧
          ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
            sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
            ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
              letFree gr = true ∧
              gr.hasFvar = false ∧
              gr.allLevelParamsDefined g.1.levelParams = true ∧
              gr.resetMeta = dr.resetMeta ∧
              HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
              let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
                (sh.typePos g.1.type) .plain g.1.type
              let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
              let rP := sh.nP + sh.slots.length
              cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∧
      -- `env_ctors` → `env_recs` lift & Stage 5 projection-table checks
      let env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p.toBlockShape 0 out env_ctors
      let cS₃ := liftScopedCtx cS₂ env_recs
      EtaStable env_ctors ∧
      (∀ o ∈ out, env_ctors.find? o.1.name = none) ∧
      (∀ o ∈ out, Decl.NonAuxKey o.1.name) ∧
      Ix.Kernel.Open.StoreInv env_recs ∧
      NewRecEnvFacts cS₂.toCtx env_recs out ∧
      (∀ added : List (ConstantInfo .anon),
        env_recs = ⟨added ++ env_ctors.consts⟩ →
        (∀ ci ∈ added, ∃ o ∈ out, ∃ mI rP rules, ci = .recInfo o.1 mI rP rules) →
        NewRecLoads (liftScopedCtx cS₂ ⟨added ++ env_ctors.consts⟩) added) ∧
      (∀ (sortsss : List (List (List Level))),
        let entries := p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts))
        ctorsAs.length = p.members.length →
        sortsss.length = p.members.length →
        Core.CoreEnvFacts cS₃.toCtx →
        Core.ScopedLoadFacts cS₃ →
        ∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat)
          (sorts : List Level) (s : Level),
          (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
          (∃ nl, Declared.Returns (p.nP + cA.2) cA.1.type ms.cvT.name nl) ∧
          cA.1.type.hasFvar = false ∧
          cA.1.type.allLevelParamsDefined p.lps = true ∧
          cA.1.type.constsResolve env_recs = true ∧
          cA.1.type.looseBVarsBounded 0 = true ∧
          (env_recs.find? ms.cvT.name).isSome = true ∧
          (∀ j < cA.2,
            ∃ (Γ : Nat → KExpr) (d : Nat) (rc_p block_p idx_p addr_p after_p ctx_p : SV)
              (h_p h_p' : Heap F) (T_p : KExpr) (a_p : ByteAddr),
              0 < d ∧
              j < 18446744069414584321 ∧
              Core.RCRep cS₃.t cS₃.lim h_p rc_p ∧
              Core.TypesRep cS₃.κ Γ h_p d ctx_p ∧
              Core.GhostScoped Γ d ∧
              Core.Tm cS₃.κ d Γ h_p 0 T_p after_p ∧
              AddressRef h_p a_p addr_p ∧
              Core.ProjPermitted cS₃.κ (ixAddr a_p) ∧
              ScopedProjectionFieldCheck calls rc_p block_p idx_p addr_p after_p ctx_p j h_p h_p'))

/-! ## Section 5: End-to-end `ordinaryFamilyStep` theorem -/

private theorem zip_map_fst_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg (x :: ·) (zip_map_fst_eq (Nat.succ.inj h))

/-- Model-free ordinary-record family step producing `BlockRouteJ rulesJ` from `StoreInv`,
`ThmLevels`, and `StoreArR` without any set-theory model parameter. -/
theorem ordinaryFamilyStep_blockRoute
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {delta : Nat}
    {T_ctors T_pos T_recs : OracleTables}
    (hStore₀ : Ix.Kernel.Open.StoreInv cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (res : OrdinaryStepResidual cS calls b₀ bRec ptrBlk m0 dataRest es delta T_ctors T_pos T_recs) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJ rulesJ cS.env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ := by
  let data := m0 :: dataRest
  -- Stage 0: Block recognition, Nodup, NonAuxKey, basisPinHit = none
  obtain ⟨first, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields res.hread
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty res.hread
  have hes0 : es[0]? = some e0 := by
    cases es with
    | nil => cases he0Head
    | cons x _ => simpa using he0Head
  have hmlvl : ∀ m ∈ data, m.raw.lvls = m0.raw.lvls := fun m hm =>
    (hmemFields m hm).1.trans hmlvl0.symm
  have hclvl : ∀ m ∈ data, ∀ c ∈ m.ctors, c.raw.params = m0.raw.params ∧ c.raw.lvls = m0.raw.lvls := by
    intro m hm c hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨_, hp, hl⟩ := hctorFields m hm k c hk
    exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩
  obtain ⟨hmemNd, hctorNd, _⟩ := nodup_of_readsBlock res.hread res.htwf res.hmemLt res.hctorLt
    res.hrecLt res.hprojInd res.hprojCtor res.hprojRec
  obtain ⟨p₀, hparts, hpMembers, hpNP, hpLps, hpLarge⟩ :=
    Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0) (nP := m0.raw.params)
      (nl := m0.raw.lvls) (delta := delta)
      rfl hes0 rfl res.hdelta (res.he0 e0 hes0) res.hends hmlvl hclvl
      res.hresM res.hresC res.hresR hmemNd res.hret
  obtain ⟨hctorsNd, hmemsNd⟩ := blockParts_nodup_of_members hpMembers hmemNd hctorNd
  have hnames : ∀ ci ∈ Declared.block data es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock res.hread
  have hunpinned : basisPinHit (Declared.block data es) = none :=
    basisPinHit_of_readsBlock res.hread
  -- Stage 1: Formers (`check_originals` + `peers_agree`)
  set isRec := blockRawRec p₀
  obtain ⟨csOrig, csPeers, h₀, h₀', h₁, h₁', rc₀, block₀, originals, np₀, nl₀, outOrig,
    rc₁, typeAddrs, nl₁, lvl0, outPeers, ℓ0, bytes, src, ms, inds, xs, blob,
    hrc₀, hrc₁, hlvl0, hbd, unique, cover, hash, owner, decoded, shape, small, order, projected,
    base, repXs₀, repXs₁, xsLen, xsNames, insideOrig, runOrig, insidePeers, runPeers, hdecl, hfresh⟩ :=
    res.hstage1 p₀ hparts hpMembers hpNP hpLps hpLarge
  obtain ⟨T_formers, tyA0, s0, annsRest, hT_formers, h0Ok, hrestOk, hagree,
    _halignedF, hInd, hext₁F, _isortsF, _hisortsF, _hisLenF⟩ :=
    blockIndsRunJ_and_idxSorts_of_check_originals_and_peers (isRec := isRec)
      res.ht res.hstore_env res.hef res.hlf res.hgood hrc₀ hrc₁ hlvl0 hbd unique cover hash owner
      decoded shape small order projected base repXs₀ repXs₁ xsLen xsNames insideOrig runOrig
      insidePeers runPeers hpMembers (fun m hm => hmlvl m (List.mem_cons_of_mem _ hm))
      hdecl hfresh res.hresM
  set cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
  set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
    (dataRest.map Member.shape) annsRest
  set cvTas := cvTa0 :: cvsRest.map (·.1)
  set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
  set p := p₀.complete p₁
  set env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
  -- Lift `Core.ScopedCtx` from `cS.env` to `env₁`
  have hcvTasNames : cvTas.map (·.name) = p₀.memberNames := by
    have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
    have hrestNames : (cvsRest.map (·.1)).map (·.name) = (dataRest.map Member.shape).map (·.cvT.name) := by
      apply List.ext_getElem
      · simp only [cvsRest, List.length_map, List.length_zipWith]
        rw [List.length_map] at hlenR
        omega
      · intro i hi1 hi2
        simp [cvsRest]
    change cvTa0.name :: (cvsRest.map (·.1)).map (·.name) = p₀.members.map (·.cvT.name)
    rw [hpMembers, List.map_cons, List.map_cons, hrestNames]
  have hcvTasNd : (cvTas.map (·.name)).Nodup := by
    rw [hcvTasNames]; exact hmemsNd
  have hcvTasFresh : ∀ cv ∈ cvTas, cS.env.find? cv.name = none := by
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact h0Ok.fresh
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
      have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      obtain ⟨i, hi, rfl⟩ := (List.mem_iff_getElem.mp hpair)
      have hiD : i < (dataRest.map Member.shape).length := by simp [cvsRest, hlenR] at hi; omega
      have hiA : i < annsRest.length := by omega
      have hfi : FormerCore cS.env p₀.nP (dataRest.map Member.shape)[i] annsRest[i].1 annsRest[i].2 := by
        have hgo : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β},
            List.Forall₂ R xs ys → ∀ (k : Nat) (hx : k < xs.length) (hy : k < ys.length), R (xs[k]'hx) (ys[k]'hy) := by
          intro α β R xs ys h
          induction h with
          | nil => intro k hx _; exact absurd hx (Nat.not_lt_zero _)
          | cons ha _ ih =>
            intro k hx hy
            cases k with
            | zero => exact ha
            | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
        exact hgo hrestOk i hiD hiA
      simpa [cvsRest] using hfi.fresh
  have hcvTasNonAux : ∀ cv ∈ cvTas, Decl.NonAuxKey cv.name := by
    intro cv hcv
    have hmemN : cv.name ∈ p₀.memberNames := by
      rw [← hcvTasNames]; exact List.mem_map_of_mem hcv
    rw [BlockShape.memberNames, hpMembers, List.map_map] at hmemN
    obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmemN
    have hciMem : ConstantInfo.indInfo m.cv {} ∈ Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    have hna := hnames _ hciMem
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, Member.shape, ← hmEq] using hna
  have hcvTasNt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T := fun cv hcv =>
    ne_projTableName_of_nonAuxKey (hcvTasNonAux cv hcv)
  obtain ⟨hwf₁, hnewLoads₁⟩ := res.hlift₁ p₀ p₁ cvTas
  obtain ⟨hext₁, hef₁, hlf₁, hgood₁⟩ :=
    tableKeyed_lift_consBlockInds res.hef res.hlf res.hgood res.heta₀ hcvTasNd hcvTasFresh
      hcvTasNt hwf₁ hnewLoads₁
  set cS₁ := liftScopedCtx cS env₁
  have hlenCvTas : cvTas.length = p.members.length := by
    have hmemP : p.members = m0.shape :: dataRest.map Member.shape := by
      simp only [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      simpa [List.map_cons] using hpMembers
    rw [hmemP]
    simp [cvTas, cvsRest, hrestOk.length_eq]
  -- Stage 2: Constructors (`BlockCtorsRunJ` at `T_ctors`, then lifted to composed `T`)
  obtain ⟨ind_lvl, hmatch, hnl_lt, hnP_lt, hlveq, hisProp, hmembersC⟩ :=
    res.hstage2 p₀ p₁ cvTas T_formers hT_formers hpMembers hpNP hpLps hpLarge hlenCvTas hef₁ hlf₁
  have hpMembersP : p.members = data.map Member.shape := by
    simp only [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members]
    exact hpMembers
  have hpLpsP : p.lps = List.range m0.raw.lvls := by
    simpa [p, BlockParts.complete, p₁, BlockShape.withSorts, BlockShape.lps] using hpLps
  have hpNPP : ∀ m0', data[0]? = some m0' → p.nP = m0'.raw.params := by
    intro m0' hm0'
    simp only [data, List.getElem?_cons_zero, Option.some.injEq] at hm0'
    subst hm0'
    simp only [p, BlockParts.complete_nP, p₁, BlockShape.withSorts_nP]
    exact hpNP
  have hnlP : ∀ m0', data[0]? = some m0' → m0.raw.lvls = m0'.raw.lvls := by
    intro m0' hm0'
    simp only [data, List.getElem?_cons_zero, Option.some.injEq] at hm0'
    subst hm0'; rfl
  -- Run relational `BlockCtorsRunJ rulesJ` directly from `check_modeled_ctors` & `check_modeled_ctor_guards`.
  obtain ⟨ctorsAs, sortsssT, hCtors, _⟩ :=
    blockCtorsRunJ_of_readsBlock_and_guards (cS := cS₁)
      res.ht res.hstore_run res.hread res.helim hmatch hpMembersP hpLpsP hnl_lt
      hpNPP hnlP hnP_lt hlenCvTas hlveq hisProp hef₁ hlf₁ hgood₁.raw res.hall hmembersC
  set env_ctors := consBlockCtors p.nP ctorsAs env₁
  -- Compose the 4 stage `OracleTables` into a single sound `T`!
  set T := composeStageOracles cS.env env₁ env_ctors T_formers T_ctors T_pos T_recs
  have hT : OracleSound T :=
    oracleSound_composeStageOracles hT_formers res.hT_ctors res.hT_pos res.hT_recs
  have hne01 : cS.env ≠ env₁ := env_ne_consBlockInds_cons
  have hne02 : cS.env ≠ env_ctors := env_ne_consBlockCtors_consBlockInds_cons
  -- Instantiate Stage 6 (`checkBlockIdxSorts`) over `T`!
  have hidxPinT : ∀ mc ∈ p.members.zip cvTas, IdxSortsPinned T env₁ p₁.nP mc.1 mc.2 := by
    intro mc hmc
    have hmemP : p.members = m0.shape :: dataRest.map Member.shape := by
      simpa [data, List.map_cons] using hpMembersP
    rw [hmemP] at hmc
    simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
    rcases hmc with rfl | hmc
    · obtain ⟨stype, hinf⟩ := h0Ok.typed
      exact idxSortsPinned_composeStageOracles hne01 hext₁ (res.hinfSort_env₁ env₁) hinf
    · have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      have hlenCvs : (cvsRest.map (·.1)).length = (dataRest.map Member.shape).length := by
        simp [cvsRest, List.length_zipWith, hlenR]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
      simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
      simp only [List.getElem_zip] at hget
      rw [← hget]
      have hiA : i < annsRest.length := by omega
      have hfi : FormerCore cS.env p₀.nP (dataRest.map Member.shape)[i]
          annsRest[i].1 annsRest[i].2 := by
        have hgo : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β},
            List.Forall₂ R xs ys → ∀ (k : Nat) (hx : k < xs.length) (hy : k < ys.length), R (xs[k]'hx) (ys[k]'hy) := by
          intro α β R xs ys h
          induction h with
          | nil => intro k hx _; exact absurd hx (Nat.not_lt_zero _)
          | cons ha _ ih =>
            intro k hx hy
            cases k with
            | zero => exact ha
            | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
        exact hgo hrestOk i hi hiA
      obtain ⟨stype, hinf⟩ := hfi.typed
      have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
          annsRest[i].1 := by
        simp only [List.getElem_map, cvsRest, List.getElem_zipWith]
      exact idxSortsPinned_composeStageOracles hne01 hext₁ (res.hinfSort_env₁ env₁)
        (by simpa only [htyEq] using hinf)
  obtain ⟨_, _, isorts, hIdxSortsT, _⟩ :=
    blockIndsRunJ_and_idxSorts_oracleOps (isRec := isRec) hT
      (by simpa [data, List.map_cons] using hpMembers) h0Ok hrestOk hagree hidxPinT
  -- Lift `Core.ScopedCtx` from `env₁` to `env_ctors`
  obtain ⟨heta₁, hctorsAsNd, hctorsAsFresh, hctorsAsNonAux, hctorsAsWf, hnewLoads₂⟩ :=
    res.hlift₂ p₀ p₁ cvTas ctorsAs
  have hctorsAsNt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T :=
    fun cs hcs x hx => ne_projTableName_of_nonAuxKey (hctorsAsNonAux cs hcs x hx)
  obtain ⟨hext₂, hef₂, hlf₂, hgood₂⟩ :=
    tableKeyed_lift_consBlockCtors hef₁ hlf₁ hgood₁ heta₁ hctorsAsNd hctorsAsFresh
      hctorsAsNt hctorsAsWf hnewLoads₂
  set cS₂ := liftScopedCtx cS₁ env_ctors
  -- Stage 3: Positivity, classes, `nestSeeds`, `memberFree`
  obtain ⟨rcP, blockP, paramsV, blockLevelV, entriesP, membersP, nlP_sv, npP_sv, hAux, hAux',
    rc0, motiveKeys, nMin, pvs, bodyRec, haux, hheadRec, hrpRec, hopenRec, hmot, hmin, hrecConcl,
    hlenK, hprefK, hsuffK, hwhnfFree, hctxData⟩ :=
    res.hstage3 p₀ p₁ cvTas ctorsAs T_formers hInd hef₁ hlf₁
  have hctorsNoFv : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false :=
    fun cs hcs c hc => (hctorsAsWf cs hcs c hc).1
  obtain ⟨ctx, holes, rd, Ms, rootFuel, seedFuel, outss, pos, st,
    hCtx, hCls, _hMsLen, hPos, hSeeds, hMemFree, _, _⟩ :=
    positivity_and_classes_discharged (T := T) (cS := cS₁) (env := cS.env)
      res.htwf hef₁ hlf₁ hgood₁ hmemsNd hInd haux hheadRec hrpRec hopenRec hmot hmin hrecConcl
      hlenK hprefK hsuffK hwhnfFree hctorsNoFv hctxData
  -- Stage 4: Recursor generation, stored recursors, rule firing
  obtain ⟨rcR, blockR, recBlockR, originalsR, flatR, ownR, familyR, countR, npR, bnlR, offR,
    hStart, hEnd, Ms', cvGs, tyAs, ctorsR, formerTysC, pre, out,
    hrecsLen, htyAsLen, helimParam, hrecParams, hunres, hown, hrecNd, hlargeRes, hrcR,
    hstreamSlots, hnfs, hctorsR, hminors, hformers, hpre, hrecTys, hrulesR, hmajorSlots,
    hnoLet, hesOutLen, hnoK, hstoredSlots,
    heta₂, houtFresh, houtNonAux, hstoreRecs, hnewRecEnv, hnewRecLoads, hstructProj⟩ :=
    res.hstage4 p₀ p₁ cvTas ctorsAs ctx rd Ms outss st T_formers hef₂ hlf₂
  have hpMembersShape : p.toBlockShape.members = data.map Member.shape := hpMembersP
  have hpLpsShape : p.toBlockShape.lps = List.range m0.raw.lvls := hpLpsP
  have hpLargeShape : p.toBlockShape.large = (delta == 1) := by
    simp only [p, BlockParts.complete_toBlockShape, p₁, BlockShape.withSorts_large]
    exact hpLarge
  have hStoreC : Ix.Kernel.Open.StoreInv env_ctors :=
    (blockRoute_storeInv_ctors judgeFrames_rulesJ hStore₀ hctorsNd hmemsNd hInd rfl hCtors).1
  have hThmC : Ix.Kernel.ThmLevels env_ctors :=
    thmLevels_consBlockCtors (thmLevels_consBlockInds hThm₀)
  have hArC : Ix.Kernel.StoreAr env_ctors := by
    have hndCFlat : ((p.members.map (·.ctors.map (·.1.name))).flatten).Nodup := by
      have h1 : (p₀.allCtors.map (·.1.name)) =
          (p.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
        simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def, p, p₁,
          BlockShape.withSorts_members]
      rwa [← h1]
    exact (storeArR_consBlockCtors (storeArR_consBlockInds hAr₀ hmemsNd hInd) hndCFlat
      hCtors hlenCvTas).toStoreAr
  have hstreamSlotsT : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (slotAddr : ByteAddr),
        rcS.cvR.levelParams.length < 4294967296 ∧
        env_ctors.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann env_ctors 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve env_ctors = true ∧
        (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
        ScopedRecSlotFacts calls rcR blockR recBlockR originalsR flatR ownR familyR countR npR bnlR offR
            j slotAddr hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, npR, ni, countR, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rcR blockR recBlockR originalsR familyR ptr countR npR bnlR offR
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (rcS.cvR.levelParams.length : F) ∧
            ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
    intro j rcS tyA hrcS htyA
    obtain ⟨slotAddr, h1, h3, h4, h5, h6, h7, h8, hdisj, hann, h9, h10, h11, h12⟩ :=
      hstreamSlots j rcS tyA hrcS htyA
    exact ⟨slotAddr, h1, h3, h4, h5, h6, h7, h8,
      composeStageOracles_ann_env_ctors_recs hne02 hdisj hann, h9, h10, h11, h12⟩
  have hRec : checkBlockRec (oracleOps T) env_ctors p
      (blockNestedBit p.toBlockShape (outss.map (·.map (·.1))))
      ctx.params st.ctorNfs.toList rd Ms (Declared.block data es) cvTas = .ok out :=
    checkBlockRec_of_scopedRecSlots hT res.hread res.helim hpMembersShape hrecsLen htyAsLen
      hpLpsShape hpLargeShape helimParam res.hdelta hrecParams hunres hown hrecNd hlargeRes
      hStoreC hThmC hArC hrcR hef₂ hlf₂ hgood₂ hstreamSlotsT hnfs hctorsR hminors hformers hpre hrecTys hrulesR
      hmajorSlots
  have hStored : StoredRecsRun env_ctors.find? p.toBlockShape rd
      (Declared.block data es) out out :=
    storedRecsRun_of_checkStoredRecs
      (checkStoredRecs_of_scopedRecSlots_letFree (c := cS₂) res.hread res.helim hnoLet hesOutLen
        hnoK hstoredSlots)
  have hFire : ∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some t →
      ∀ rl ∈ tgtStoredRules env_ctors.find? (·.constsResolve env_ctors) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert := by
    have hrecTysRun := classRecTysOk_run hrecTys
    have hrulesRun := classRecsRulesOk_run hrulesR
    intro j entry hentry
    obtain ⟨ty, expected, aux, args, levels, hm, hm', np_n, nmot_n, nmin_n, ni_n,
      hbound, hrP_eq, hmI_eq, hrepPos, hmaj, hmemB, hauxB⟩ := hmajorSlots j entry hentry
    have hEntryPerm : entry.1.levelParams.Perm (List.range entry.1.levelParams.length) := by
      have hjOut : j < out.length := (List.getElem?_eq_some_iff.mp hentry).1
      have hjR : j < p.toBlockShape.recs.length := by
        rw [hrecsLen, hesOutLen]; exact hjOut
      obtain ⟨c0, cvG, hc0, hG0, ⟨T0⟩⟩ := hrecTysRun.2 j _ (List.getElem?_eq_getElem hjR)
      obtain ⟨rhss0, ho0, _⟩ := hrulesRun.2 j cvG c0 hG0 hc0
      obtain rfl : entry = (cvG, _, rhss0) := Option.some.inj (hentry.symm.trans ho0)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcvEq⟩ := classConstOk_inv T0.hcv
      have hlpEq : cvG.levelParams = p.toBlockShape.recs[j].cvR.levelParams := by
        simpa using congrArg ConstantVal.levelParams hcvEq
      rw [hlpEq, hrecParams _ (List.getElem_mem hjR)]
      exact recLps_perm_range (delta == 1) m0.raw.lvls
    exact tgtStoredRules_fire_ne_inert_of_scopedMajor hef₂ hlf₂ hgood₂ hbound hEntryPerm hrP_eq hmI_eq
      hrepPos hmaj hmemB hauxB
  -- Lift `Core.ScopedCtx` from `env_ctors` to `env_recs`
  set env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p.toBlockShape 0 out env_ctors
  have houtNt : ∀ o ∈ out, ∀ T : Key .anon, o.1.name ≠ projTableName T :=
    fun o ho => ne_projTableName_of_nonAuxKey (houtNonAux o ho)
  obtain ⟨_hext₃, hef₃, hlf₃, hgood₃⟩ :=
    tableKeyed_lift_consBlockRecsT hef₂ hlf₂ hgood₂ heta₂ houtFresh houtNt hstoreRecs
      hnewRecEnv hnewRecLoads
  set cS₃ := liftScopedCtx cS₂ env_recs
  -- Stage 5: Projection tables (`checkBlockTables`)
  have hfreshAux_env₃ : ∀ m ∈ data,
      (∀ j, env_recs.find? (projFnName m.key j) = none) ∧
      env_recs.find? (projTableName m.key) = none := by
    intro m hm
    have hciMem : ConstantInfo.indInfo m.cv {} ∈ Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    have hna : Decl.NonAuxKey m.key := hnames _ hciMem
    have hfr : cS.env.find? m.key = none := hfresh m hm
    exact ⟨fun j => auxKey_fresh_of_auxRootSynced res.hauxSynced hcvTasNonAux hctorsAsNonAux
        houtNonAux hna hfr (.projFn j),
      auxKey_fresh_of_auxRootSynced res.hauxSynced hcvTasNonAux hctorsAsNonAux
        houtNonAux hna hfr .projTable⟩
  have hlenCtorsAs := hCtors.1
  have hlenSortsss := hCtors.2.1
  have hlenZip : (p.members.zip cvTas).length = p.members.length := by
    rw [List.length_zip, hlenCvTas, Nat.min_self]
  rw [hlenZip] at hlenCtorsAs hlenSortsss
  have hlenMemberSorts : p.memberSorts.length = p.members.length := by
    simp only [p, BlockParts.complete_toBlockShape, p₁,
      BlockShape.withSorts_memberSorts, BlockShape.withSorts_members]
    rw [hpMembers]
    simp [cvsRest, hrestOk.length_eq]
  have hmemEq_entries :
      (p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map (·.1.cvT.name) =
        data.map Member.key := by
    have hlenRhs : (ctorsAs.zip (sortsssT.zip p.memberSorts)).length = p.members.length := by
      simp [hlenCtorsAs, hlenSortsss, hlenMemberSorts]
    have hfst := zip_map_fst_eq hlenRhs.symm
    have hmap : (p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map (·.1.cvT.name) =
        ((p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map Prod.fst).map (·.cvT.name) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfst, hpMembersP]
    simp [List.map_map, Function.comp_def, Member.shape, Member.cv]
  obtain ⟨⟨env₂, hTables⟩, _⟩ :=
    checkBlockTables_of_scopedProj_discharged (c := cS₃) (calls := calls)
      (p := p.toBlockShape) (data := data)
      (entries := p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts)))
      cS₃.κ_eq hmemEq_entries hmemNd hfreshAux_env₃ hef₃ hlf₃ hgood₃
      (hstructProj sortsssT hlenCtorsAs hlenSortsss hef₃ hlf₃)
  -- Final assembly: `declBlockRunJ_of_stages` + `uniformInv_of_stages`
  have hrun : DeclBlockRunJ rulesJ cS.env (Declared.block data es) p₀ env₂ :=
    declBlockRunJ_of_stages hT semanticEqLvl_sound hctorsNd hmemsNd hInd hCtors hCtx hCls hPos
      hSeeds rfl hIdxSortsT hRec hStored hFire hTables hMemFree
  have hparts' : blockParts? p₀.nP (Declared.block data es) = some p₀ := by
    rw [hpNP]; exact hparts
  exact ⟨p₀, env₂, hparts, ⟨p₀, hparts', hrun⟩⟩

/-- **End-to-end ordinary-record family step**: lifts `ordinaryFamilyStep_blockRoute` through
`Decl.Uniform.Inv V`. -/
theorem ordinaryFamilyStep {V : Type _} [SetTheory V]
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {delta : Nat}
    {T_ctors T_pos T_recs : OracleTables}
    (inv : IxVM.Refinement.Decl.Uniform.Inv V cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (res : OrdinaryStepResidual cS calls b₀ bRec ptrBlk m0 dataRest es delta T_ctors T_pos T_recs) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJ rulesJ cS.env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ ∧
      IxVM.Refinement.Decl.Uniform.Inv V env₂ ∧
      IxVM.Consistency.claimedEnv env₂ = env₂ ∧
      (∀ k, ¬ HasModel env₂ k) := by
  obtain ⟨p₀, env₂, hparts, route⟩ := ordinaryFamilyStep_blockRoute inv.store hThm₀ hAr₀ res
  have hnames : ∀ ci ∈ Declared.block (m0 :: dataRest) es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock res.hread
  have hunpinned : basisPinHit (Declared.block (m0 :: dataRest) es) = none :=
    basisPinHit_of_readsBlock res.hread
  have inv' : IxVM.Refinement.Decl.Uniform.Inv V env₂ := inv.install hnames hunpinned route
  exact ⟨p₀, env₂, hparts, route, inv', inv'.clean.claimed, inv'.clean.noModel⟩

/-! ## Section 6: Scoped parameterization (`noBlockProjScopedCtx` + arbitrary `T_pos`) -/

/-- When `env ≠ env₁` and `T_ctors.wh env₁ d e = none`, `composeStageOracles` routes `.wh` at
`env₁` directly to `T_pos.wh env₁ d e`. -/
theorem composeStageOracles_wh_env₁_pos
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {e w : Expr .anon}
    (hC : T_ctors.wh env₁ d e = none)
    (hP : T_pos.wh env₁ d e = some w) :
    (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs).wh env₁ d e =
      some w := by
  classical
  unfold composeStageOracles
  have hleft : (T_formers.atEnv env).wh env₁ d e = none := by
    simp [OracleTables.atEnv, hne.symm]
  rw [OracleTables.union_wh_right hleft]
  refine OracleTables.union_wh_left ?_
  rw [OracleTables.atEnv_wh_self]
  exact OracleTables.union_wh_left (by rw [OracleTables.union_wh_right hC]; exact hP)

/-- When `env ≠ env₁`, `T_ctors.wh env₁ d e = none`, and `T_pos.wh env₁ d e = some w`,
`(oracleOps (composeStageOracles ...)).whnf env₁ d e = .ok w`. -/
theorem oracleOps_composeStageOracles_whnf_env₁_pos
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁)
    {T_formers T_ctors T_pos T_recs : OracleTables}
    {d : Nat} {e w : Expr .anon}
    (hC : T_ctors.wh env₁ d e = none)
    (hP : T_pos.wh env₁ d e = some w) :
    (oracleOps (composeStageOracles env env₁ env_ctors T_formers T_ctors T_pos T_recs)).whnf
      env₁ d e = .ok w :=
  oracleOps_whnf_of_some (composeStageOracles_wh_env₁_pos hne hC hP)

/-- Stage 1 `TableKeyed` `ScopedCtx` lift accepting a direct `Core.ScopedLoadFacts` lift
(compatible with `noBlockProjScopedCtx` and `Stage12Closure.scopedLoadFacts_lift_tableKeyed_scoped`). -/
theorem tableKeyed_lift_consBlockInds_scoped {cS : Core.ScopedCtx} [cS.TableKeyed]
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {calls : List (Call F)}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hgood : Core.CoreGood cS calls)
    (hnd : (cvTas.map (·.name)).Nodup)
    (hfresh : ∀ cv ∈ cvTas, cS.env.find? cv.name = none)
    (hnt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T)
    (hwf : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve cS.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true)
    (hlfLift : ∀ added : List (ConstantInfo .anon),
      consBlockInds p₁ isRec cvTas 0 cS.env = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      EnvExt cS.env ⟨added ++ cS.env.consts⟩ →
      Core.ScopedLoadFacts (liftScopedCtx cS ⟨added ++ cS.env.consts⟩)) :
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    EnvExt cS.env env₁ ∧
    Core.CoreEnvFacts cS₁.toCtx ∧
    Core.ScopedLoadFacts cS₁ ∧
    Core.CoreGood cS₁ calls := by
  obtain ⟨hef₁, hext₁⟩ := coreEnvFacts_consBlockInds (isRec := isRec) hef hnd hfresh hnt hwf
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas 0
  have hloads₁ : Core.ScopedLoadFacts (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)) := by
    have hextA : EnvExt cS.env ⟨added ++ cS.env.consts⟩ := by simpa [heq] using hext₁
    simpa [heq] using hlfLift added (heq cS.env) hmem hextA
  exact ⟨hext₁, hef₁, hloads₁, coreGood_liftScopedCtx hgood⟩

/-- Stage 2 `TableKeyed` `ScopedCtx` lift accepting a direct `Core.ScopedLoadFacts` lift
(compatible with `noBlockProjScopedCtx` and `Stage12Closure.scopedLoadFacts_lift_tableKeyed_scoped`). -/
theorem tableKeyed_lift_consBlockCtors_scoped {cS₁ : Core.ScopedCtx} [cS₁.TableKeyed]
    {nP : Nat} {ctorsAs : List (List (ConstantVal .anon × Nat))} {calls : List (Call F)}
    (hef : Core.CoreEnvFacts cS₁.toCtx)
    (hgood : Core.CoreGood cS₁ calls)
    (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, cS₁.env.find? x.1.name = none)
    (hnt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T)
    (hwf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve cS₁.env = true ∧ x.1.type.looseBVarsBounded 0 = true)
    (hlfLift : ∀ added : List (ConstantInfo .anon),
      consBlockCtors nP ctorsAs cS₁.env = ⟨added ++ cS₁.env.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 nP x.2) →
      EnvExt cS₁.env ⟨added ++ cS₁.env.consts⟩ →
      Core.ScopedLoadFacts (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩)) :
    let env_ctors := consBlockCtors nP ctorsAs cS₁.env
    let cS₂ := liftScopedCtx cS₁ env_ctors
    EnvExt cS₁.env env_ctors ∧
    Core.CoreEnvFacts cS₂.toCtx ∧
    Core.ScopedLoadFacts cS₂ ∧
    Core.CoreGood cS₂ calls := by
  obtain ⟨hef₂, hext₂⟩ := coreEnvFacts_consBlockCtors (nP := nP) hef hnd hfresh hnt hwf
  obtain ⟨added, heq, hmem⟩ := consBlockCtors_added nP ctorsAs
  have hloads₂ : Core.ScopedLoadFacts (liftScopedCtx cS₁ (consBlockCtors nP ctorsAs cS₁.env)) := by
    have hextA : EnvExt cS₁.env ⟨added ++ cS₁.env.consts⟩ := by simpa [heq] using hext₂
    simpa [heq] using hlfLift added (heq cS₁.env) hmem hextA
  exact ⟨hext₂, hef₂, hloads₂, coreGood_liftScopedCtx hgood⟩

private theorem extract_modeled_ctor_run_scoped {cS : Core.ScopedCtx}
    {b₀ : Bytes.Address} {i : F} {j nP nIdx nF : Nat}
    {Tkey : KKey} {lps : List LevelParam} {cvC cvCa : ConstantVal .anon}
    {rc : SourceValue F} {start : Heap F} {calls : List (Call F)}
    (st : ModeledCtorRun b₀ i (j : F) nP nIdx lps.length 0 rc start calls)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val i)) = Tkey)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnPF : nP + nF < 144115188075855872)
    (hnPI : nP + nIdx < 144115188075855872)
    (hvs : ValStored cvCa cvC)
    (hlps_c : cvC.levelParams = lps)
    (hlbd : cvC.type.looseBVarsBounded 0 = true)
    (hfv : cvC.type.hasFvar = false)
    (hrawLp : cvC.type.allLevelParamsDefined cvC.levelParams = true)
    (hfresh : cS.env.find? cvC.name = none)
    (hbasis : reservedBasisNames.contains cvC.name = false)
    (hshape : cvC.name.isProjFnShape = false)
    (hv : Decl.ValRepExact cS.κ st.after st.nl st.ty cvCa)
    (hnf : st.numFields = .field (nF : F))
    (hrc : Core.RCRep cS.t cS.lim start rc)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls) :
    ModeledCtorExtracted cS.env Tkey lps nP nIdx cvC nF cvCa st.retAfter st.ty := by
  have hlps_ca : cvCa.levelParams = List.range lps.length := by
    rw [hvs.2.1, hlps_c]; exact hlps
  have hlps_ca_len : cvCa.levelParams = List.range cvCa.levelParams.length := by
    rw [hlps_ca]; simp
  have e_after_scope : Heap.Extends st.after st.scopeBefore := st.extended
  have e_scope_sort : Heap.Extends st.scopeBefore st.sortBefore := by
    have e1 := st.scopeRun.heap_extends
    rw [st.nilTypes]
    exact e1.trans (Heap.Extends.snoc _ _)
  have e_start_sort : Heap.Extends start st.sortBefore :=
    st.fromStart.trans (st.loaded.heap_extends.trans (e_after_scope.trans e_scope_sort))
  have hv_scope : Decl.ValRepExact cS.κ st.scopeBefore st.nl st.ty cvCa :=
    ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.mono e_after_scope⟩
  have htypes : Core.TypesRep cS.κ (fun _ => default) st.sortBefore 0
      (.ptr (.enum Core.kexprListEnum) st.scopeAfter.length) := by
    rw [st.nilTypes]
    exact Decl.typesRep_alloc_nil cS.κ (fun _ => default) st.scopeAfter
  have hg_sort : Core.CoreGood cS st.sortCalls := hgood.sub st.sortSubset
  obtain ⟨hchk, sty₀, u₀, _, hinf₀, hred₀, _, _⟩ :=
    Decl.constantValCheckJ_of_scoped (c := cS) (Γ := fun _ => default) hvs hv_scope
      hlbd hfv hfresh hbasis hshape hef.store (Decl.PosSortLift.of_range hlps_ca_len)
      st.scopeRun e_scope_sort (hrc.mono e_start_sort) htypes hef hlf hg_sort st.sortRun
  obtain ⟨ty', hcvRun, hcvEq⟩ := hchk
  have hty'_eq : ty' = cvCa.type := (congrArg ConstantVal.type hcvEq).symm
  subst hty'_eq
  rw [hlps_ca, Decl.posOf_range] at hinf₀
  have e_after_ret : Heap.Extends st.after st.retBefore :=
    e_after_scope.trans (e_scope_sort.trans (st.sortRun.heap_extends.trans st.sortToRet))
  have htm_ret : Decl.TmExact cS.κ 0 (fun _ => default) st.retBefore 0 cvCa.type st.ty := by
    have h0 := (hv.2.2.2 0 (fun _ => default)).mono e_after_ret
    rwa [hlps_ca, Decl.posOf_range] at h0
  have hretRun := st.retRun
  rw [hnf] at hretRun
  have hbound_ret : Bounded st.retCalls := (hgood.sub st.retSubset).bounded
  obtain ⟨hnt, cbs, es, hstrip, _, hesLen⟩ :=
    check_ctor_return_type_exact_spec hbound_ret hlps hlps_lt hnPF hnPI htm_ret
      (Bytes.repAddressRef_heapMono₂ addrTy (st.loaded.heap_extends.trans e_after_ret) st.blockRep)
      hretRun
  rw [hkey] at hstrip
  obtain ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩ :=
    Decl.ctor_openPis_residual hstrip hesLen
  exact {
    cvRun := hcvRun
    cvEq := hcvEq
    rawLp := hrawLp
    sortWitness := ⟨sty₀, u₀, hinf₀, hred₀⟩
    noTopLet := hnt
    strip := ⟨cbs, es, hstrip, hesLen⟩
    openRes := ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩
  }

/-- Scoped version of `CtorsBridgeDischarge.blockCtorsRunJ_of_readsBlock_and_guards`: requires
only `Core.CoreGood cS calls` instead of `Core.Good cS.toCtx calls` + `∀ cl, cS.allowed cl`, so
it runs natively under `noBlockProjScopedCtx`. -/
theorem blockCtorsRunJ_of_readsBlock_and_guards_scoped
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      p.large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u)
    (hpMembers : p.members = data.map Declared.Member.shape)
    (hpLps : p.lps = List.range nl)
    (hnl_lt : nl < 4294967296)
    (hnP : ∀ m0, data[0]? = some m0 → p.nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnP_lt : p.nP < 72057594037927936)
    (hlenT : cvTas.length = p.members.length)
    (hlveq : Core.LvEq p.resSort ind_lvl)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep cS.t cS.lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ cS.env cS.env p.toBlockShape (p.members.zip cvTas)
        ctorsAs sortsss ∧
      CtorCanonAlignedAt cS.E (ixAddr b₀) data ctorsAs := by
  classical
  have hperMem : ∀ idx (hidx : idx < p.members.length),
      ∃ (ms : MemberShape .anon) (cvTa : ConstantVal .anon)
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
    intro idx hidx
    obtain ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      rcGuards, blockArgGuards, membersArg, nlArg, indTy, lvl0, isUnsafe, rGuards,
      startGuards, stopGuards, csGuards,
      hmem, hcvTa, hidxLt, hkey, hnIdx, hncLt, hfresh, hbasis, hshape,
      hrcC, hbpC, hsubC, evC, hrcG, hbpG, hIndTy, hLvl0, hTaOpen, hsubG, evG⟩ :=
      hmembers idx hidx
    obtain ⟨ctorsA, hloads, hcanonMem, hnoTopLoads, hlpsC, hlbdC, hfvC, hrawLpC, hnFC⟩ :=
      modeledMemberCtorLoads_of_readsBlock ht hstore hgood.bounded hread hidxLt hmem hnP hnl hncLt
        hbpC hsubC evC
    have hkey' : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = mem.shape.cvT.name := by
      rwa [Ingress.val_cast_u56_ing hidxLt]
    have hruns := modeled_ctor_runs (b := b₀) (n := mem.shape.ctors.length)
      (levels := (List.range nl).length) (params := p.nP) (indices := mem.shape.nIdx)
      (i := (idx : F)) (safety := 0) hncLt (calls := calls) (rc := rcCtors) (start := startCtors)
      mem.shape.ctors.length 0 (Nat.add_zero _) (Heap.Extends.refl startCtors) hsubC hbpC
      (by simpa [List.length_range] using evC)
    have hguards := modeled_ctor_guard_runs (b := b₀) (n := mem.shape.ctors.length)
      (params := p.nP) (i := (idx : F)) hncLt (calls := calls) (rc := rcGuards)
      (members := membersArg) (nl := nlArg) (indTy := indTy) (lvl0 := lvl0)
      (isUnsafe := isUnsafe) (start := startGuards) mem.shape.ctors.length 0 (Nat.add_zero _)
      (Heap.Extends.refl startGuards) hsubG hbpG evG
    obtain ⟨tfvs₀, trest₀, hopT₀⟩ := hTaOpen
    obtain ⟨tbs₀, tbody₀, hstT₀, -⟩ := Ix.Kernel.Verify.openPisAtFvars_stripPis p.nP hopT₀
    have hperSpec : ∀ j (hj : j < mem.shape.ctors.length),
        ∃ c cvCa sorts,
          mem.shape.ctors[j]? = some c ∧
          ctorsA[j]? = some (cvCa, c.2) ∧
          CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) p.nP mem.shape.nIdx
            p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
      intro j hj
      obtain ⟨st⟩ := hruns j (Nat.zero_le j) hj
      obtain ⟨c, cvCa, hc, hcA, hvs, hload⟩ := hloads.2 j hj
      have hc_mem : c ∈ mem.shape.ctors := List.mem_of_getElem? hc
      have hnF : c.2 < 72057594037927936 := hnFC c hc_mem
      obtain ⟨nl', cty', cblk', cnp', cnf', hld', hv', _, hnf'⟩ :=
        hload st.blockArg st.ptr st.before st.after st.loadCalls st.loadSubset st.blockRep st.loaded
      have htag := st.tag
      rw [hld'] at htag
      injection htag with hval; injection hval with _ _ hxs
      injection hxs with hnl_eq hxs; injection hxs with hcty_eq hxs
      injection hxs with _ hxs; injection hxs with _ hxs
      injection hxs with _ hxs; injection hxs with _ hxs
      injection hxs with hcnf_eq _
      rw [hnl_eq, hcty_eq] at hv'
      have hnf_st : st.numFields = .field (c.2 : F) := hcnf_eq.symm.trans hnf'
      have hex := extract_modeled_ctor_run_scoped st hkey' (by simp) (by simpa using hnl_lt)
        (by omega) (by omega) hvs (hlpsC c hc_mem) (hlbdC c hc_mem) (hfvC c hc_mem)
        (hrawLpC c hc_mem) (hfresh c hc_mem) (hbasis c hc_mem) (hshape c hc_mem)
        hv' hnf_st hrcC hef hlf hgood
      obtain ⟨guard⟩ := hguards j (Nat.zero_le j) hj
      obtain ⟨nlG, ctyG, _, _, _, hldG, hvG, _, _⟩ :=
        hload guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
          guard.loadSubset guard.blockRep guard.loaded
      have htagG := guard.tag
      rw [hldG] at htagG
      injection htagG with hvalG; injection hvalG with _ _ hxsG
      injection hxsG with hnlG_eq hxsG; injection hxsG with hctyG_eq _
      rw [hnlG_eq, hctyG_eq] at hvG
      have hCaClosed : cvCa.type.hasFvar = false :=
        Decl.annotates_hasFvar_false hvs.2.2 (hfvC c hc_mem)
      have hlps_ca : cvCa.levelParams = List.range nl := hvs.2.1.trans (hlpsC c hc_mem)
      obtain ⟨fvsP₀, crest₀, xFvs₀, idxArgs₀, hopP₀, hopF₀, hopAll₀, hidxLen₀⟩ := hex.openRes
      obtain ⟨cbsAll, esAll, hstripAll, _⟩ := hex.strip
      obtain ⟨cbsP, cbodyP, _, hstripP, _⟩ := stripPis_split p.nP c.2 hstripAll
      have extStartPa : Heap.Extends startGuards guard.paBefore :=
        guard.fromStart.trans (guard.loaded.heap_extends.trans guard.afterToPa)
      have htmCtyPa : Decl.TmExact cS.κ 0 (fun _ => default) guard.paBefore 0 cvCa.type guard.cty := by
        have h0 := (hvG.2.2.2 0 (fun _ => default)).mono guard.afterToPa
        rwa [hlps_ca, Decl.posOf_range] at h0
      have hgPa : Core.CoreGood cS guard.paCalls := hgood.sub guard.paSubset
      have hsharedJ : SharedStructDomsJ rulesJ cS.env fvsP₀ tfvs₀ p.nP :=
        sharedStructDomsJ_of_check_param_agreement hnP_lt (hrcG.mono extStartPa) hef hlf hgPa
          (hIndTy.mono extStartPa) htmCtyPa guard.paRun hopT₀ hopP₀ hstT₀ hstripP hCaClosed
      have extPaFu : Heap.Extends guard.paBefore guard.paAfter := guard.paRun.heap_extends
      have htmCtyFu : Decl.TmExact cS.κ 0 (fun _ => default) guard.paAfter 0 cvCa.type guard.cty :=
        htmCtyPa.mono extPaFu
      have hntFu : Decl.NoTopLetSpine (p.nP + c.2) guard.paAfter guard.cty :=
        (hnoTopLoads j hj c hc guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
          guard.loadSubset guard.blockRep guard.loaded _ _ _ _ _ _ _ _ guard.tag).mono
          (guard.afterToPa.trans extPaFu)
      have hgFu : Core.CoreGood cS guard.fuCalls := hgood.sub guard.fuSubset
      obtain ⟨sorts, hfs₀⟩ := extract_field_sorts_of_declaredElim helim hmatch hex (by omega) hlveq hisProp
        hopP₀ hopF₀ hopAll₀ (hrcG.mono (extStartPa.trans extPaFu)) hef hlf hgFu
        (KernelLevels.repKLevel_heapMono₂ (extStartPa.trans extPaFu) hLvl0)
        htmCtyFu.toTm hntFu guard.fuRun
      refine ⟨c, cvCa, sorts, hc, hcA,
        CtorSpecJ.ofSameEnv hex.cvRun hex.cvEq hex.strip
          ⟨fvsP₀, crest₀, tfvs₀, trest₀, xFvs₀, idxArgs₀, hopP₀, hopT₀, Or.inr hsharedJ,
            hopF₀, hidxLen₀, hfs₀⟩⟩
    let sortss : List (List Level) :=
      (List.finRange mem.shape.ctors.length).map fun j =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hperSpec j.1 j.2)))
    have hmsAt : p.members[idx]? = some mem.shape := by
      rw [hpMembers, List.getElem?_map, hmem]; rfl
    refine ⟨mem.shape, cvTa, ctorsA, sortss, hmsAt, hcvTa, hloads.1, by simp [sortss], hcanonMem, ?_⟩
    rw [hpLps]
    intro j hj
    have hp := hperSpec j hj
    let c₀ := Classical.choose hp
    let cvCa₀ := Classical.choose (Classical.choose_spec hp)
    let sorts₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    obtain ⟨hc₀, hcA₀, hspec₀⟩ :=
      show mem.shape.ctors[j]? = some c₀ ∧
        ctorsA[j]? = some (cvCa₀, c₀.2) ∧
        CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) p.nP mem.shape.nIdx
          p.resSort p.isProp p.large c₀.1 c₀.2 cvTa cvCa₀ sorts₀ from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
    have hsAt : sortss[j]? = some sorts₀ := by
      rw [List.getElem?_eq_getElem (by simp [sortss]; exact hj)]
      simp only [sortss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨c₀, cvCa₀, sorts₀, hc₀, hcA₀, hsAt, hspec₀⟩
  let ctorsAs : List (List (ConstantVal .anon × Nat)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2)))
  let sortsss : List (List (List Level)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2))))
  refine ⟨ctorsAs, sortsss, blockCtorsRunJ_rulesJ hlenT (by simp [ctorsAs]) (by simp [sortsss]) ?_, ?_⟩
  · intro idx hidx
    have hp := hperMem idx hidx
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, hcvTa, hlenA, hlenS, _, hspecs⟩ :=
      show p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hctA : ctorsAs[idx]? = some ctorsA := by
      rw [List.getElem?_eq_getElem (by simp [ctorsAs]; exact hidx)]
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hssA : sortsss[idx]? = some sortss := by
      rw [List.getElem?_eq_getElem (by simp [sortsss]; exact hidx)]
      simp only [sortsss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hctA, hssA, hlenA, hlenS, hspecs⟩
  · intro src ms' hrec' hshape' idx hiD hiC ind hmsIdx j hj hjC ct hctJ
    have hidx : idx < p.members.length := by rw [hpMembers, List.length_map]; exact hiD
    have hp := hperMem idx hidx
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, _, _, _, hcanonM, _⟩ :=
      show p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hmsEq : ms = (data[idx]'hiD).shape := by
      have h1 : p.members[idx]? = some (data[idx]'hiD).shape := by
        rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
      exact Option.some.inj (hms.symm.trans h1)
    have hcsEq : ctorsAs[idx]'hiC = ctorsA := by
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hjM : j < ms.ctors.length := hmsEq ▸ hj
    have hjA : j < ctorsA.length := hcsEq ▸ hjC
    have h1 := hcanonM src ms' hrec' hshape' ind hmsIdx j hjM hjA ct hctJ
    simpa only [hmsEq, hcsEq] using h1

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_composeStageOracles
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_ann_env
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formerOk_composeStageOracles
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockInds_consts_length
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consSumCtors_consts_length
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockCtors_consts_length
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.env_ne_consBlockInds_cons
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.env_ne_consBlockCtors_consBlockInds_cons
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_ann_env₁_ctors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_inf_env₁_ctors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_srt_env₁_ctors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_ann_env_ctors_recs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.idxSortsPinned_composeStageOracles
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.env_nonAux_consBlockInds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ne_projTableName_of_nonAuxKey
  []
#guard_kernel_axioms IxVM_A.Ordinary.tableKeyed_lift_consBlockInds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tableKeyed_lift_consBlockCtors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tableKeyed_lift_consBlockRecsT
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStep_blockRoute
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStep
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_wh_env₁_pos
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_composeStageOracles_whnf_env₁_pos
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tableKeyed_lift_consBlockInds_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tableKeyed_lift_consBlockCtors_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCtorsRunJ_of_readsBlock_and_guards_scoped
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
