module

import IxCK.Kernel.Model.Inductives.GenRecFinal
import IxCK.Kernel.Model.Inductives.GenRuleCtorOk
import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxCK.Kernel.Verify.EnvBound
import IxCK.Kernel.Model.Inductives.PosDerivTie
import IxCK.Kernel.Model.Inductives.BlockPosRun
import IxCK.Kernel.Model.Inductives.BlockModelRecords
import IxCK.Kernel.Model.Inductives.BlockHoleGrade
import IxCK.Kernel.Model.Inductives.BlockCtorReads
import IxCK.Kernel.Model.Inductives.BlockCover
import IxCK.Kernel.Model.Inductives.BlockStageRec
import IxCK.Kernel.Verify.Inductives.BlockPartsInv
import IxCK.Kernel.Semantics.Inductives.DeclBlockEta
import IxCK.Kernel.Model.Inductives.BlockRecData
public import IxCK.Kernel.Verify.Inductives.RecStage
public import IxCK.Kernel.Model.Inductives.GenRecAssembly
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJ
public import IxCK.Kernel.Model.JudgeRules
import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
import IxCK.Kernel.Verify.Inductives.BlockWF
import IxCK.Kernel.Verify.Extend.Inversions
import IxCK.Kernel.Model.Annot.BitExtendOk
import IxCK.Kernel.Model.Inductives.BlockRecPreRun
public import IxCK.Kernel.Model.Inductives.DeclBlock
public import IxCK.Kernel.Model.ThmVal
import IxCK.Kernel.Model.Inductives.BlockRecPreHpre
import IxCK.Kernel.Model.Inductives.RecSwap

public section

/-!
# The uniform block step

`declBlock`: **the P carrier survives the UNIFORM install's run at `k`
members**, nested blocks included — from a covered carrier, some covered
carrier at the installed environment.  It is the fold's block step
(`declStep_preserves`, `Model/Fold.lean`).  One straight path, each stage
read off its own run:

* the formers' and the constructors' stage (`blockTablesStageO`, the
  hole fit's accessibility at every level) and the fields' grading
  (`blockHoleGradeO`), under coverage at the formers' carrier
  (`lfpCover_formers`);
* the constructors consed (`stageBlockCtors`), the block's lfp clause
  recorded, coverage across the conses;
* the recursors' stage (`GenRecStageAt`, the four cons-monotonicities
  `BlockRecStagedT` at the generated family);
* the stored family in the generated one's place (`recSwapStage_of_rec`,
  `RecSwap.lean`): the same four facts at the family `checkStoredRecs`
  returns, every rule of it firing;
* the tables (`stageBlockTables`).

The path is stated once, at any operations whose every success is a derivation
(`declBlockO`): the stages' judgement package is the operations' own (`opsJ`), and the
walk's normal forms are member-free by the run's scan or by the kernel's own reduction.
`declBlock` is it at the kernel's runs, `declBlockJ` at a record over the derivations.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal RecFieldKind IndCaps
  BlockShape BlockParts MemberShape BinderMeta RecRule TargetMajor NestCtx PosTree fueledOps)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-! ## The block step -/

/-- **The generated recursors' stage at operations `ops`**: from the generated stage's
context and every stored rule's constructor record, the four cons-monotonicities at the
generated family (`genRecStage` at the kernel's runs). -/
@[expose] def GenRecStageAt (V : Type w) [SetTheory V] (μ : CheckMode)
    (ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)) : Prop :=
  ∀ {J : Judgements md} {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)}
    {cvTasR : List (ConstantVal md)} {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md},
    GenRecCtx V μ ops J block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR →
    (∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat ×
        List ((ConstantVal md) × Nat)), (Ix.Kernel.tgtRs out)[j]? = some r →
      ∀ rl ∈ Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r,
        Ix.Kernel.RuleCtorOk envC.find? r.1 (pp.toBlockShape.majorIdxAt j)
          (pp.toBlockShape.rulePrefixAt j) rl) →
    BlockRecStagedT (V := V) μ envC pp.toBlockShape out mpC

/-- **The generated rules' constructor records at operations `ops`**: every rule the
installer stores for a generated recursor satisfies `RuleCtorOk`, given the generated
stage's context and the recursor stage's run (`genRuleCtorOk` at the kernel's runs). -/
@[expose] def GenRuleCtorOkAt (V : Type w) [SetTheory V] (μ : CheckMode)
    (ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)) : Prop :=
  ∀ {J : Judgements md} {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)}
    {cvTasR : List (ConstantVal md)} {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md},
    GenRecCtx V μ ops J block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR →
    ∀ {nested : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
      {rd : Ix.Kernel.ClassRead md} {Ms : List (TargetMajor md)},
    Ix.Kernel.checkBlockRec ops envC pp nested params tbl rd Ms block cvTasR = .ok out →
    ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (Ix.Kernel.tgtRs out)[j]? = some r →
      ∀ rl ∈ Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r,
        Ix.Kernel.RuleCtorOk envC.find? r.1 (pp.toBlockShape.majorIdxAt j)
          (pp.toBlockShape.rulePrefixAt j) rl

/-- The constructors the per-member check returns are fresh in the
environment it ran at, at any operations. -/
private theorem checkBlockCtors_freshAt {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {env₀ env : Env md} {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (h : Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss)) :
    ∀ ctorsA ∈ ctorsAs, ∀ c ∈ ctorsA, env.find? c.1.name = none := by
  obtain ⟨hlen, -, hall⟩ := Ix.Kernel.checkBlockCtors_invAt h
  intro ctorsA hcA c hc
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hcA
  have hil : i < l.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨ctorsA', sortss, hcA', -, hcs⟩ := hall i l[i] (List.getElem?_eq_getElem hil)
  obtain rfl := Option.some.inj (hi.symm.trans hcA')
  obtain ⟨hlenC, -, hallc⟩ := Ix.Kernel.checkDeclCtors_invAt hcs
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  have hjl : j < l[i].1.ctors.length := by
    rw [← hlenC]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨-, sorts, -, hrun⟩ := hallc j (l[i].1.ctors[j]) c (List.getElem?_eq_getElem hjl) hj
  obtain ⟨⟨ty', hccv⟩, -, -⟩ := Ix.Kernel.checkDeclCtor_shapeAt hrun
  rw [(Ix.Kernel.checkConstantVal_lpsAt hccv).1]
  exact (Ix.Kernel.checkConstantVal_invAt hccv).1

/-- Judged operations are judged by their own run package. -/
private theorem opsJudged_opsJ (O : RulesOps md) : OpsJudged O.ops (Ix.Kernel.opsJ O.ops) where
  annot _ _ _ _ h := h
  infer _ _ _ _ h := h
  defeq _ _ _ _ h := h
  sort _ _ _ _ h := h
  whnf _ _ _ _ h := h
  leq := O.judged.leq

/-- A judged record's annotations are derivations, so they keep scoping. -/
private theorem judgeFrames_opsJ (O : RulesOps md) {env : Env md} :
    JudgeFrames (Ix.Kernel.opsJ O.ops) env where
  annot_syntax := fun h => (judgeFrames_rulesJ env).annot_syntax (O.judged.annot _ _ _ _ h)
  annot_wscoped := fun h => (judgeFrames_rulesJ env).annot_wscoped (O.judged.annot _ _ _ _ h)
  annot_bounded := fun h => (judgeFrames_rulesJ env).annot_bounded (O.judged.annot _ _ _ _ h)
  annot_leaves := fun h => (judgeFrames_rulesJ env).annot_leaves (O.judged.annot _ _ _ _ h)

/-- **THE UNIFORM BLOCK STEP at judged operations**: `declBlock`'s stages at any operations
whose every success is a derivation, the walk's normal forms member-free (scanned, or the
kernel's own reduction), the generated recursors' stage and its rules' constructor records
taken as `hgen` and `hctor`. -/
theorem declBlockO {O : RulesOps md} {env env₂ : (Env md)}
    {block : List (ConstantInfo md)} {nPd : Nat} {p₀ : BlockParts md}
    {isRec : Bool} {env₁ : Env md} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    {p : BlockParts md} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))} {ctx : NestCtx md} {holes : List (Expr md)}
    {rd : Ix.Kernel.ClassRead md} {Ms : List (TargetMajor md)}
    {kinds : List (List (List Ix.Kernel.NestFieldKind))} {nfs : List (List (Expr md))}
    {nodes st : Ix.Kernel.NestState md} {isorts : List (List Level)}
    {outR outR' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (mp : EnvModelM V μ env)
    (hE : Ix.Kernel.EtaFamiliesClosed env) (hdp : Ix.Kernel.blockParts? nPd block = some p₀)
    (hEta₂ : Ix.Kernel.EtaFamiliesClosed env₂)
    (hndC₀ : (p₀.allCtors.map (·.1.name)).Nodup) (hndM₀ : p₀.memberNames.Nodup)
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hp : p = p₀.complete p₁)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas)
      ctorsAs sortsss)
    (hctxR : Ix.Kernel.blockNestCtx (m := Ix.Kernel.CheckM md) p.toBlockShape cvTas env₁.find?
      = .ok (ctx, holes))
    {eqLvl : Level → Level → Ix.Kernel.CheckM md Bool} (heqLvl : Ix.Kernel.EqLvlSound eqLvl)
    {rootFuel : Expr md → Nat} {seedFuel : Ix.Kernel.NestKey md → Nat}
    (hcls : Ix.Kernel.checkBlockClassesAt eqLvl O.ops (Ix.Kernel.mkFEnv env₁) env₁ p.toBlockShape
      ctx.params ctorsAs = .ok (rd, Ms))
    (hPos : Ix.Kernel.checkBlockPositivityAt eqLvl rootFuel O.ops env₁ env₁.find? p cvTas ctorsAs
      = .ok (kinds, nfs, nodes))
    (hst : Ix.Kernel.nestSeedsAt eqLvl seedFuel O.ops env₁ ctx (Ix.Kernel.classSeeds ctx holes Ms) nodes = .ok st)
    (hsorts : Ix.Kernel.checkBlockIdxSorts O.ops env₁ p.toBlockShape (p.members.zip cvTas)
      = .ok isorts)
    (hRec : Ix.Kernel.checkBlockRec O.ops (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁) p
      (Ix.Kernel.blockNestedBit p.toBlockShape kinds) ctx.params st.ctorNfs.toList rd Ms block
      cvTas = .ok outR)
    (hSt : Ix.Kernel.StoredRecsRun
      (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁).find? p.toBlockShape rd block outR outR')
    (hFire : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), outR'[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁).find?
          (·.constsResolve (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁)) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert)
    (hTbl : Ix.Kernel.checkBlockTables (m := Ix.Kernel.CheckM md) p.toBlockShape
      (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
      (Ix.Kernel.consBlockRecsT (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁).find?
        (·.constsResolve (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁)) p.toBlockShape 0 outR'
        (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁)) = .ok env₂)
    (hfree : Ix.Kernel.Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok ∨
      ∃ F, μ = .verified ∧ O = runOps F)
    (hgen : GenRecStageAt V μ O.ops) (hctor : GenRuleCtorOkAt V μ O.ops)
    (hcov : LfpCover mp []) :
    ∃ mp' : EnvModelM V μ env₂, LfpCover mp' [] ∧ (ThmValOk mp → ModelExt mp mp') ∧
      Ix.Kernel.EtaFamiliesClosed env₂ := by
  classical
  subst hp
  -- ## the recogniser's facts, moved to the shape the formers' stage completed
  have hshape := Ix.Kernel.blockParts?_inv hdp
  obtain ⟨-, -, -, hmembersOk, -, hClps₀, -, -, -⟩ := Ix.Kernel.blockShape?_inv hshape
  have hInd' := hInd
  obtain ⟨ms0, mrest, cvTa0, s0, cvs, hmem0, htele0, -, -, hq, hcvTas, hcons⟩ := hInd'
  have hlps₀ : ∀ ms ∈ p₀.members, ms.cvT.levelParams = p₀.lps :=
    fun ms hms => (hmembersOk ms hms).1
  have hndM : p₁.memberNames.Nodup := by rw [hq]; exact hndM₀
  have hndC : (p₁.allCtors.map (·.1.name)).Nodup := by rw [hq]; exact hndC₀
  have hClps : ∀ c ∈ p₁.allCtors, c.1.levelParams = p₁.lps ∧
      Ix.Kernel.reservedBasisNames.contains c.1.name = false := by rw [hq]; exact hClps₀
  -- ## the formers' and the constructors' run, read positionally
  obtain ⟨ppsOf₀, sOf₀, hF⟩ := blockFormerFactsO mp hInd hlps₀
  have hlenCA := hCtors.1
  have hlenSA := hCtors.2.1
  have hkm : p₁.k = p₁.members.length := rfl
  have hlenCtorsAs : ctorsAs.length = p₁.k := by
    rw [hlenCA, List.length_zip, hF.lenCv, hkm]
    exact Nat.min_self _
  have hlenSortsss : sortsss.length = p₁.k := by
    rw [hlenSA, List.length_zip, hF.lenCv, hkm]
    exact Nat.min_self _
  -- ## the stored constructors are the recogniser's
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq (by rw [hF.lenCv]; rfl))
    rw [(Ix.Kernel.Semantics.blockCtorsRunJ_freshAt hCtors).1, ← hz, List.map_map]
    rfl
  have hmemCtors : ∀ (m : Nat), m < p₁.k →
      ∀ c ∈ (p₁.members.getD m default).ctors, c ∈ p₁.allCtors := by
    intro m hm c hc
    rw [Ix.Kernel.BlockShape.allCtors, List.mem_flatten]
    refine ⟨_, List.mem_map.mpr ⟨_, ?_, rfl⟩, hc⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < p₁.members.length from hm)]
    exact List.getElem_mem _
  have hfacts := fun (m : Nat) (cvTa : (ConstantVal md)) (hm : m < p₁.k)
      (hcv : cvTas[m]? = some cvTa) =>
    blockCtorFacts_of (blockCtorRuns_of hCtors hF.nameOf m cvTa hm hcv)
      (fun c hc => hClps c (hmemCtors m hm c hc))
  -- ## the member name, read off the member list
  have hmnameEq : ∀ (m : Nat), m < p₁.k →
      p₁.memberNames.getD m default = (p₁.members.getD m default).cvT.name := by
    intro m hm
    rw [Ix.Kernel.BlockShape.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show m < p₁.members.length from hm),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < p₁.members.length from hm)]
    rfl
  -- ## the tables' loop's entries, positionally
  have hzipEntry : ∀ (m : Nat), m < p₁.k →
      (p₁.members.zip (ctorsAs.zip (sortsss.zip p₁.memberSorts)))[m]?
        = some (p₁.members.getD m default, ctorsAs.getD m [], sortsss.getD m [],
            p₁.memberSorts.getD m .zero) := by
    intro m hm
    have hc1 : ctorsAs[m]? = some (ctorsAs.getD m []) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlenCtorsAs]; exact hm)]
      rfl
    have hs1 : sortsss[m]? = some (sortsss.getD m []) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlenSortsss]; exact hm)]
      rfl
    have hS1 : p₁.memberSorts[m]? = some (p₁.memberSorts.getD m .zero) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hF.lenS]; exact hm)]
      rfl
    have hm1 : p₁.members[m]? = some (p₁.members.getD m default) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show m < p₁.members.length from hm)]
      rfl
    rw [List.getElem?_zip_eq_some]
    exact ⟨hm1, by
      rw [List.getElem?_zip_eq_some]
      exact ⟨hc1, by rw [List.getElem?_zip_eq_some]; exact ⟨hs1, hS1⟩⟩⟩
  -- ## conjunct ⑪'s two freshness facts, pulled back to the formers'
  -- environment (a name absent above a cons was absent below it)
  have hpull : ∀ n : Key md,
      (Ix.Kernel.consBlockRecsT (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
        (·.constsResolve (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)) p₁ 0 outR'
        (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)).find? n = none → env₁.find? n = none :=
    fun n h => find?_none_consBlockCtors (find?_none_consBlockRecsT h)
  have hfamFree : ∀ (m : Nat) (cA : (ConstantVal md) × Nat) (sorts : List Level), m < p₁.k →
      ctorsAs.getD m [] = [cA] → sortsss.getD m [] = [sorts] →
      (p₁.members.getD m default).nIdx = 0 → 0 < cA.2 →
      env₁.find? (projFnName (p₁.memberNames.getD m default) 0) = none := by
    intro m cA sorts hm hcA hs hn0 hpos
    rw [hmnameEq m hm]
    exact hpull _ (blockTablesFamFree (q := p₁) (p₁.members.zip (ctorsAs.zip (sortsss.zip p₁.memberSorts))) _ env₂
      hTbl m _ (hzipEntry m hm) cA sorts hcA hs hn0 hpos)
  have hprojTbl : ∀ (m : Nat) (cA : (ConstantVal md) × Nat) (sorts : List Level), m < p₁.k →
      ctorsAs.getD m [] = [cA] → sortsss.getD m [] = [sorts] →
      (p₁.members.getD m default).nIdx = 0 →
      env₁.find? (projTableName (p₁.memberNames.getD m default)) = none := by
    intro m cA sorts hm hcA hs hn0
    rw [hmnameEq m hm]
    exact hpull _ (blockTablesTblFree (q := p₁) (p₁.members.zip (ctorsAs.zip (sortsss.zip p₁.memberSorts))) _ env₂
      hTbl m _ (hzipEntry m hm) cA sorts hcA hs hn0)
  -- ## the formers' and the constructors' stage
  obtain ⟨pk, uOf, ppsOf, mpI, hN, hS, hcore, hEtaI, hfreshC, hnfs, hagI, hextI⟩ :=
    blockTablesStageO (O := O) ⟨id, id, id, id, id⟩ mp hE hlps₀ hndM hndC hClps hInd hCtors hsorts
      heqLvl hPos rfl rfl rfl rfl rfl hfree hfamFree hprojTbl hcov
  have hlenN : p₁.memberNames.length = p₁.k := by
    show (p₁.members.map _).length = _; simp; rfl
  have hcvOfK : ∀ m, m < p₁.k → ∃ cvTb, cvTas[m]? = some cvTb :=
    fun m hm => ⟨_, List.getElem?_eq_getElem (by rw [hF.lenCv]; exact hm)⟩
  have hmemCv : ∀ cvTb ∈ cvTas, env.find? cvTb.name = none := by
    intro cvTb hcvTb
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hcvTb
    exact hF.freshOf m cvTb hm
  -- the formers' model: the input's clauses, the members exempt, `mpI`'s leaves
  have hformers : ∃ mk : EnvModelM V μ env₁, mk.base2 = mpI.base2 ∧
      mk.lfpBlocks = mp.lfpBlocks ∧ LfpCover mk p₁.memberNames :=
    lfpCover_formers mp hcons mpI hmemCv hagI (names := p₁.memberNames)
      (fun cvTb hcvTb => by
        obtain ⟨t, ht⟩ := List.getElem?_of_mem hcvTb
        have htk : t < p₁.k := by
          have := (List.getElem?_eq_some_iff.mp ht).1; rwa [hF.lenCv] at this
        rw [hF.nameOf t cvTb ht]
        exact getD_mem _ (by rw [hlenN]; exact htk))
      (fun n hn => by
        obtain ⟨t, ht⟩ := List.getElem?_of_mem hn
        have htk : t < p₁.k := by
          have := (List.getElem?_eq_some_iff.mp ht).1; rwa [hlenN] at this
        obtain ⟨cvTb, hcv⟩ := hcvOfK t htk
        have hname := hF.nameOf t cvTb hcv
        rw [List.getD_eq_getElem?_getD, ht] at hname
        rw [← show cvTb.name = n from hname]
        exact hF.freshOf t cvTb hcv) hcov
  have hctorsAt : ∀ c, c < p₁.k → ctorsAs[c]? = some (ctorsAs.getD c []) := fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenCtorsAs]; exact hc)]
    rfl
  have hkD : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k
      = (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberNames.length := by
    simp [blockDataOf, blockDataPre, BlockData.withPhi, Ix.Kernel.BlockShape.k,
      Ix.Kernel.BlockShape.memberNames]
  -- every constructor at the block's own levels (the root frame's key)
  have hlpsA : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat),
      ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j]? = some cA →
      cA.1.levelParams = p₁.lps := fun c j cA hj =>
    hS.lpsA c (hN.2.2 ▸ hN.2.1 c j cA hj) cA (List.mem_of_getElem? hj)
  -- every member's own parameter telescope holds where the block's does
  have hsynT : ∀ (c : Nat) (cvTb : ConstantVal md), cvTas[c]? = some cvTb →
      ∃ bs s, cvTb.type.stripPis ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP
        + (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nIdxAt c) = some (bs, .sort s) :=
    fun c cvTb hc => let ⟨bs, h⟩ := hF.stripOf c cvTb hc; ⟨bs, _, h⟩
  have hparsT : ∀ t, t < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k → ∀ (ψ : LevelParam → Nat)
      (ρ : Nat → V), Sat V ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).params ψ).reverse ρ →
      Sat V ((((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ppsM t ψ).take
        (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP).map (·.2.2)).reverse ρ :=
    fun t ht ψ ρ h => hS.toBlockCtorsStage.paramsOf 0 (by omega) ψ ρ h t ht
  -- ## the constructors, consed
  have hctorsAs : ∀ c, c < ctorsAs.length →
      ctorsAs[c]? = some ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c) := by
    intro c hc
    show ctorsAs[c]? = some (ctorsAs.getD c [])
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    rfl
  obtain ⟨mpC₀', hEtaC, hcoreC', hagC, hextC'⟩ :=
    stageBlockCtors (judgeFrames_rulesJ env₁) hN hN.2.2 hS.toBlockCtorsStage hlenCtorsAs hctorsAs ctorsAs 0 env₁ mpI
      (fun c => by rw [Nat.zero_add]) (Nat.zero_add _) hEtaI hcore
      (fun c _ j cA hj => hfreshC c j cA hj)
  -- ## coverage across the formers' and the constructors' conses:
  -- the stage's carrier, rebuilt with the input's recorded list; the block's
  -- members pending
  -- every constructor's result head is its member (the check's `is_valid_ind_app`)
  have hheadK : ∀ m, m < p₁.k → ∀ cA ∈ ctorsAs.getD m [], ∃ bs body us,
      cA.1.type.stripPis (p₁.nP + cA.2) = some (bs, body) ∧
      body.getAppFn = .const ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName m) us := by
    intro m hm cA hcA
    obtain ⟨cvTa, hcv⟩ := hcvOfK m hm
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
    obtain ⟨c, sorts, -, -, -, -, -, -, -, -, -, -, -, hCtor⟩ := (hfacts m cvTa hm hcv).2 j cA hj
    obtain ⟨-, ⟨cbs, cbody, hs, hres⟩, -⟩ := hCtor
    simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
    obtain ⟨es, hes, -⟩ := Ix.Kernel.residual_shape hres.1.1 hres.2 hres.1.2
    exact ⟨cbs, _, List.map Level.param (p₀.complete p₁).lps, hes ▸ hs, by
      rw [getAppFn_mkAppN_const, hN.1 m cvTa hcv]⟩
  -- every constructor concludes in its member at `nP + nIdx` arguments
  have hshapeK : ∀ m, m < p₁.k → ∀ cA ∈ ctorsAs.getD m [], ∃ bs args,
      cA.1.type.stripPis ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP + cA.2)
        = some (bs, Expr.mkAppN (.const ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName m)
            (cA.1.levelParams.map .param)) args) ∧
      ∀ ψ, args.length = (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP
        + ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).IdsM m ψ).length := by
    intro m hm cA hcA
    obtain ⟨cvTa, hcv⟩ := hcvOfK m hm
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
    obtain ⟨c, sorts, -, -, -, hlpsA, -, -, -, -, -, -, -, hCtor⟩ :=
      (hfacts m cvTa hm hcv).2 j cA hj
    obtain ⟨-, ⟨cbs, cbody, hs, hres⟩, -⟩ := hCtor
    simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
    obtain ⟨es, hes, hesl⟩ := Ix.Kernel.residual_shape hres.1.1 hres.2 hres.1.2
    refine ⟨cbs, Ix.Kernel.structPsAt cA.2 p₁.nP ++ es, ?_, fun ψ => ?_⟩
    · rw [hN.1 m cvTa hcv, hlpsA]; rw [hes] at hs; exact hs
    · have hlen := (hcoreC'.1 m cvTa hcv).2.2.2.len ψ
      have hIds : ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).IdsM m ψ).length
          = (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nIdxAt m := by
        show (((ppsOf m ψ).drop p₁.nP).map (·.2.2)).length = _
        rw [List.length_map, List.length_drop]
        have : (ppsOf m ψ).length
            = p₁.nP + (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nIdxAt m := hlen
        omega
      rw [hIds, List.length_append, hesl]
      simp [Ix.Kernel.structPsAt]
      rfl
  obtain ⟨newI, hnewI, hnewIall⟩ :=
    consBlockInds_consts (p₁ := p₁) (isRec := isRec) cvTas 0 env
  have henv₁ : env₁.consts = newI ++ env.consts := by rw [hcons]; exact hnewI
  have hnewC : ∀ c ∈ (ctorsAs.flatten.map fun cA => ConstantInfo.ctorInfo cA.1 p₁.nP cA.2).reverse,
      ∃ m cA, m < p₁.k ∧ cA ∈ ctorsAs.getD m [] ∧ c = .ctorInfo cA.1 p₁.nP cA.2 := by
    intro c hc
    obtain ⟨cA, hcA, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    obtain ⟨l, hl, hcAl⟩ := List.mem_flatten.mp hcA
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hl
    refine ⟨m, cA, by rw [← hlenCtorsAs]; exact hm, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    exact hcAl
  obtain ⟨mpC₀, hbC, hlC, hcovC⟩ := lfpCover_append (ex := []) (ex' := cvTas.map (·.name)) mp mpC₀'
    (new := (ctorsAs.flatten.map fun cA => ConstantInfo.ctorInfo cA.1 p₁.nP cA.2).reverse ++ newI)
    (by rw [consBlockCtors_consts, henv₁, List.append_assoc]; rfl)
    (fun n ci hf => by
      have hfr : ∀ c ∈ (ctorsAs.flatten.map fun cA => ConstantInfo.ctorInfo cA.1 p₁.nP cA.2).reverse
          ++ newI, env.find? c.name = none := by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨m, cA, hm, hcA, rfl⟩ := hnewC c hc
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
          exact consBlockInds_find?_none (hcons ▸ hfreshC m j cA hj)
        · obtain ⟨cv, hcv, j, rfl⟩ := hnewIall c hc
          exact hmemCv cv hcv
      show List.find? _ _ = _
      rw [consBlockCtors_consts, henv₁, ← List.append_assoc]
      exact find?_append_of_fresh hfr hf)
    (fun c hc tbl h => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨m, cA, -, -, rfl⟩ := hnewC c hc; exact nomatch h
      · obtain ⟨cv, -, j, rfl⟩ := hnewIall c hc; exact nomatch h)
    (fun n hn => by
      have hnI : (env₁.find? n).isSome = true := by
        rw [hcons]; exact consBlockInds_find?_isSome_mono cvTas 0 env n hn
      rw [hagC n hnI]
      exact hagI n fun cvTb hcvTb h => by
        rw [h, hmemCv cvTb hcvTb] at hn; exact nomatch hn)
    (fun _ h => nomatch h)
    (fun n hn => by
      obtain ⟨cvTb, hcvTb, rfl⟩ := List.mem_map.mp hn
      exact Or.inr (hmemCv cvTb hcvTb))
    (fun c hc cv caps h => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨m, cA, -, -, rfl⟩ := hnewC c hc; exact nomatch h
      · obtain ⟨cv', hcv', j, rfl⟩ := hnewIall c hc
        exact List.mem_map.mpr ⟨cv', hcv', rfl⟩)
    (fun c hc C hC => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨m, cA, hm, hcA, rfl⟩ := hnewC c hc
        obtain ⟨bs, body, us, hs, hg⟩ := hheadK m hm cA hcA
        rw [ctorEntry_head rfl hs hg hC]
        obtain ⟨cvTa, hcv⟩ := hcvOfK m hm
        rw [hN.1 m cvTa hcv]
        exact Or.inr (Or.inl (hF.freshOf m cvTa hcv))
      · obtain ⟨cv', -, j, rfl⟩ := hnewIall c hc
        simp [ctorEntry] at hC)
  have hcoreC : BlockCtorsCore mpC₀.base2 (blockDataOf V p₁ ctorsAs pk uOf ppsOf) p₁.lps cvTas
      p₁ isRec (blockLeafH (blockDataOf V p₁ ctorsAs pk uOf ppsOf))
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k := by
    rw [hbC]; exact hcoreC'
  -- ## the block's LFP CLAUSE, recorded at the constructors' environment
  -- the representation is built from the stages' three
  -- records (`blockModelAt_of_records`) and its `maps`/`acc`/`fibre`/`leaf`
  -- enter the invariant (`EnvModelM.addLfp`), so the recursor stage
  -- below — and every later environment — carries it
  have hk0 : 0 < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k := by
    rw [← hN.2.2, hcvTas]; exact Nat.succ_pos _
  -- the constructors' types are closed (stored in a well-formed environment)
  have hclosedC : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat),
      ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j]? = some cA →
      cA.1.type.hasFvar = false ∧ cA.1.type.looseBVarsBounded 0 = true := by
    intro c j cA hj
    have hck : c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k := by
      rw [← hN.2.2]; exact hN.2.1 c j cA hj
    have hf := (hcoreC.2.2.2 c hck j cA hj).1
    have hw := mpC₀.base2.wf _ (List.mem_of_find?_eq_some hf)
    exact ⟨hw.1, hw.2.2.2.1⟩
  have hMC := blockModelAt_of_records hN hS.toBlockCtorsStage hcoreC rfl hk0
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have hLC := blockLfpClause_of_records hN hS.toBlockCtorsStage hcoreC rfl hk0
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    -- the fields with holes are small at a `Type`-valued block (the grading)
    (fun ψ ρp hs _ X hX c hc j hj =>
      ((blockHoleGradeO mpI (O := O) hN (hcore.holeCtx hlpsA hparsT hsynT) heqLvl hPos rfl rfl rfl rfl rfl hkD rfl hctorsAt
        hlenCtorsAs hclosedC hnfs ψ hc hj).2 ρp hs X hX).1)
  have hstC : LfpStored (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf).toLfp := by
    refine ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩
    · obtain ⟨cvTb, hcv⟩ : ∃ cvTb, cvTas[mm]? = some cvTb :=
        ⟨_, List.getElem?_eq_getElem (by rw [hN.2.2]; exact hmm)⟩
      have hname := hN.1 mm cvTb hcv
      exact ⟨cvTb, _, by
        show (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
          ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName mm) = _
        rw [hname]; exact (hcoreC.1 mm cvTb hcv).1⟩
    · have hck : c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k := by
        have : c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k + 0 := hc
        omega
      have hcj : ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j]?
          = some ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j] :=
        List.getElem?_eq_getElem hj
      refine ⟨((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j].1,
        (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP,
        ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j].2, ?_⟩
      show (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
        (((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c).getD j default).1.name
          = some (.ctorInfo ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j].1
              (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP
              ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c)[j].2)
      rw [List.getD_eq_getElem?_getD, hcj, Option.getD_some]
      exact (hcoreC.2.2.2 c hck j _ hcj).1
  -- each member's stored type reads as its hole telescope
  have hrdC : LfpReads mpC₀.base2.acval (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf).toLfp := by
    intro mm hmm
    obtain ⟨cvTb, hcv⟩ : ∃ cvTb, cvTas[mm]? = some cvTb :=
      ⟨_, List.getElem?_eq_getElem (by rw [hN.2.2]; exact hmm)⟩
    have hname := hN.1 mm cvTb hcv
    obtain ⟨hfind, -, -, hFD⟩ := hcoreC.1 mm cvTb hcv
    refine ⟨cvTb, _, by
      show (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
        ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName mm) = _
      rw [hname]; exact hfind, fun ψ => ⟨_, hFD.read ψ, ?_, hFD.bits ψ⟩⟩
    show _ = (((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ppsM mm ψ).take
        (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP).map (·.2.2) ++
      (((blockDataOf V p₁ ctorsAs pk uOf ppsOf).ppsM mm ψ).drop
        (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nP).map (·.2.2)
    rw [← List.map_append, List.take_append_drop]
  -- each constructor reads as its hole telescope, canonically
  have hkLen : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k
      = (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberNames.length := by
    simp [blockDataOf, blockDataPre, BlockData.withPhi, Ix.Kernel.BlockShape.k,
      Ix.Kernel.BlockShape.memberNames]
  have hcrC : LfpCtorReads mpC₀.base2.acval (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf).toLfp :=
    blockCtorReads_of hN hcoreC hkLen
      (fun c cvTb hc hcv => hS.toBlockCtorsStage.lpsT c cvTb hc hcv)
      (fun c cvTb _ hcv => hsynT c cvTb hcv)
      (fun c j cA hj => by
        have hck : c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k := by
          rw [← hN.2.2]; exact hN.2.1 c j cA hj
        have hf := (hcoreC.2.2.2 c hck j cA hj).1
        exact (mpC₀.base2.wf _ (List.mem_of_find?_eq_some hf)).1)
      (canonOcc_of_positivityAt hPos rfl rfl rfl
        (fun c hc => hctorsAs c (by rw [hlenCtorsAs]; exact hc)) hlpsA)
      (fun c hc j cA hj ψ ρ hsat =>
        ((hS.toBlockCtorsStage.frames c hc j cA hj).1 ψ ρ).mp
          (hS.toBlockCtorsStage.paramsOf 0 hk0 ψ ρ hsat c hc))
  let mpC := mpC₀.addLfp (blockDataOf V p₁ ctorsAs pk uOf ppsOf).toLfp hLC hstC hrdC
    hcrC
  have hextC : ModelExt mp mpC :=
    (hextI.trans hextC').of_acval (show mpC₀.base2.acval = mpC₀'.base2.acval by rw [hbC])
  -- ## coverage at the block's record: the members leave the
  -- exemption list; the block owns its constructors
  have hlpsNd : p₁.lps.Nodup := by
    obtain ⟨cvT0, -, -, hl0, hccv0, -⟩ := htele0
    have h0 : ms0.cvT.levelParams.Nodup := by
      rw [← hl0]
      exact Ix.Kernel.nodup_of_levelParamNodup hccv0.inv.2.2.2.1
    rw [hlps₀ ms0 (by rw [hmem0]; exact List.mem_cons_self)] at h0
    rw [hq]; exact h0
  have hcovMpC : LfpCover mpC [] :=
    (hcovC hcov).addLfp_to _ _ _ _ _ hndM hkLen.symm
      (fun mm hmm cv caps hf => by
        obtain ⟨cvTb, hcv⟩ := hcvOfK mm hmm
        have hf' := (hcoreC.1 mm cvTb hcv).1
        rw [← hN.1 mm cvTb hcv] at hf'
        rw [show (blockDataOf V p₁ ctorsAs pk uOf ppsOf).toLfp.member mm
          = (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName mm from rfl, hf'] at hf
        injection hf with hf; injection hf with hcv' hcaps
        rw [← hcaps, blockCapsAt_all]; rfl)
      (blockLfpOwn (d := blockDataOf V p₁ ctorsAs pk uOf ppsOf) (lps := p₁.lps)
        (fun _ => rfl) hheadK
        (fun m hm => by
          obtain ⟨cvTb, hcv⟩ := hcvOfK m hm
          have hf := (hcoreC.1 m cvTb hcv).1
          refine ⟨cvTb, _, by rw [hN.1 m cvTb hcv]; exact hf,
            blockCapsAt_nparams _ _ _, hF.lpsOf m cvTb hcv, ?_⟩
          rw [blockCapsAt_ctors, ctorsAs_names_getD hnames])
        hlpsNd
        (fun ψ => by
          obtain ⟨cvTb, hcv⟩ := hcvOfK 0 hk0
          have hlen := (hcoreC.1 0 cvTb hcv).2.2.2.len ψ
          show (((ppsOf 0 ψ).take p₁.nP).map (·.2.2)).length = p₁.nP
          rw [List.length_map, List.length_take]
          have : (ppsOf 0 ψ).length
              = p₁.nP + (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nIdxAt 0 := hlen
          omega)
        (fun c hc j cA hj => (hcoreC.2.2.2 c hc j cA hj).1) hshapeK)
      (by
        rw [List.filter_eq_nil_iff]
        intro n hn
        obtain ⟨cvTb, hcvTb, rfl⟩ := List.mem_map.mp hn
        obtain ⟨m, hm⟩ := List.getElem?_of_mem hcvTb
        have hmk : m < p₁.k := by
          rw [← hF.lenCv]; exact (List.getElem?_eq_some_iff.mp hm).1
        simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
          Classical.not_not]
        rw [← hN.1 m cvTb hm]
        exact getD_mem _ (by
          show m < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberNames.length
          rw [← hkLen]; exact hmk))
  -- ## every member's projection slots, free at the constructors' environment
  have hnpEnvC : ∀ c, c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k →
      (∃ cA, (blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c = [cA]) →
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nIdxAt c = 0 → ∀ j,
      NoProjEnv (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)
        ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c) j := by
    intro c hc h1 h2 j
    obtain ⟨cvTa, hcv⟩ : ∃ cvTa, cvTas[c]? = some cvTa :=
      ⟨_, List.getElem?_eq_getElem (by rw [hF.lenCv]; exact hc)⟩
    have hname : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c = cvTa.name :=
      (hF.nameOf c cvTa hcv).symm
    have h0 : NoProjEnv env
        ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c) j := by
      rw [hname]
      exact noProjEnv_of_fresh mp.base2.wf (hF.freshOf c cvTa hcv) j
    have h1' : NoProjEnv env₁
        ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c) j := by
      rw [hcons]
      refine noProjEnv_consBlockInds h0 (fun cvTb hcvTb => ?_)
      obtain ⟨t, ht⟩ := List.getElem?_of_mem hcvTb
      exact hS.noProjT c t cvTb hc ht j
    refine noProjEnv_consBlockCtors h1' (fun ctorsA hl cA hcA => ?_)
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hl
    obtain ⟨jj, hjj⟩ := List.getElem?_of_mem hcA
    refine hS.noProjC c t jj cA hc h1 h2 ?_ j
    show (ctorsAs.getD t [])[jj]? = some cA
    rw [List.getD_eq_getElem?_getD, ht]
    exact hjj
  -- ## every member's projection TABLE is absent at the constructors'
  -- environment: the tables' stage checked it free above the
  -- recursors, and a name absent there was absent below them
  have hslotC : ∀ c, c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k →
      (∃ cA, (blockDataOf V p₁ ctorsAs pk uOf ppsOf).ctorsM c = [cA]) →
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf).nIdxAt c = 0 → ∀ j,
      (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).findProj?
        ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c) j = none := by
    intro c hc h1 h2 j
    obtain ⟨cA, hcA⟩ := h1
    have hck : c < p₁.k := hc
    have hcAs : ctorsAs.getD c [] = [cA] := by
      rw [List.getD_eq_getElem?_getD,
        hctorsAs c (by rw [hlenCtorsAs]; exact hck), hcA]
      rfl
    -- the member's sorts list is a singleton, because it is as long as
    -- its constructor list (`checkSumCtors_inv`)
    obtain ⟨sorts, hs⟩ : ∃ sorts, sortsss.getD c [] = [sorts] := by
      obtain ⟨-, -, hall⟩ := hCtors
      obtain ⟨mc, hmc⟩ : ∃ mc, (p₁.members.zip cvTas)[c]? = some mc := by
        refine ⟨_, List.getElem?_eq_getElem ?_⟩
        rw [List.length_zip, hF.lenCv, hkm, Nat.min_self]
        exact Nat.lt_of_lt_of_eq hck hkm
      obtain ⟨ctorsA, sortss, hcs, hss, hsum⟩ := hall c mc hmc
      obtain ⟨hlc, hls, -⟩ := hsum
      have hlen1 : sortss.length = 1 := by
        rw [hls, ← hlc]
        have : ctorsA = ctorsAs.getD c [] := by
          rw [List.getD_eq_getElem?_getD, hcs]; rfl
        rw [this, hcAs]
        rfl
      match sortss, hlen1 with
      | [sorts], _ => exact ⟨sorts, by rw [List.getD_eq_getElem?_getD, hss]; rfl⟩
    have hn0 : (p₁.members.getD c default).nIdx = 0 := by
      rw [← blockNIdxs_getD (q := p₁) (j := c) (Nat.lt_of_lt_of_eq hck hkm)]
      exact h2
    have hfree := find?_none_consBlockRecsT
      (blockTablesTblFree (q := p₁) (p₁.members.zip (ctorsAs.zip (sortsss.zip p₁.memberSorts))) _ env₂
        hTbl c _ (hzipEntry c hck) cA sorts hcAs hs hn0)
    have hname : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c
        = (p₁.members.getD c default).cvT.name := hmnameEq c hck
    have hfree' : (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
        (projTableName (p₁.members.getD c default).cvT.name) = none := hfree
    rw [hname, Ix.Kernel.Env.findProj?, hfree']
  -- ## the block over the input environment
  have hover : BlockOverEnv (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)
      (p₀.complete p₁).toBlockShape.memberNames := by
    show BlockOverEnv _ p₁.memberNames
    refine ⟨env, mp.base2.wf, fun n hn => ?_, fun n ci hf => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hn
      have hmk : m < p₁.k := by
        have : m < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberNames.length := hm
        rw [← hkLen] at this; exact this
      obtain ⟨cvTb, hcv⟩ := hcvOfK m hmk
      have hname : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName m = cvTb.name :=
        hN.1 m cvTb hcv
      have hget : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName m = p₁.memberNames[m] := by
        show p₁.memberNames.getD m default = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        rfl
      show env.find? p₁.memberNames[m] = none
      rw [← hget, hname]
      exact hF.freshOf m cvTb hcv
    · have hcs : (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).consts
          = (ctorsAs.flatten.map fun c => ConstantInfo.ctorInfo c.1 p₁.nP c.2).reverse
            ++ (newI ++ env.consts) := by
        rw [consBlockCtors_consts, henv₁]
      unfold Ix.Kernel.Env.find? at hf
      rw [hcs, List.find?_append, List.find?_append] at hf
      cases h1 : List.find? (fun x => x.name == n)
          (ctorsAs.flatten.map fun c => ConstantInfo.ctorInfo c.1 p₁.nP c.2).reverse with
      | some ci' =>
        rw [h1] at hf
        obtain rfl : ci' = ci := Option.some.inj hf
        have hmem := List.mem_of_find?_eq_some h1
        rw [List.mem_reverse, List.mem_map] at hmem
        obtain ⟨cA, hcA, rfl⟩ := hmem
        obtain ⟨l, hl, hcAl⟩ := List.mem_flatten.mp hcA
        obtain ⟨m, hm⟩ := List.getElem?_of_mem hl
        have hmk : m < p₁.k := by
          have := (List.getElem?_eq_some_iff.mp hm).1
          rw [hlenCtorsAs] at this; exact this
        have hgl : ctorsAs.getD m [] = l := by
          rw [List.getD_eq_getElem?_getD, hm]; rfl
        obtain ⟨bs, body, us, hs, hhd⟩ := hheadK m hmk cA (by rw [hgl]; exact hcAl)
        refine Or.inr (Or.inr ⟨cA.1, p₁.nP, cA.2, bs, body, us, _, rfl, hs, hhd, ?_⟩)
        exact getD_mem _ (by
          show m < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberNames.length
          rw [← hkLen]; exact hmk)
      | none =>
        rw [h1, Option.none_or] at hf
        cases h2 : List.find? (fun x => x.name == n) newI with
        | some ci' =>
          rw [h2] at hf
          obtain rfl : ci' = ci := Option.some.inj hf
          obtain ⟨cv, -, j, rfl⟩ := hnewIall _ (List.mem_of_find?_eq_some h2)
          exact Or.inr (Or.inl ⟨cv, _, rfl⟩)
        | none =>
          rw [h2, Option.none_or] at hf
          exact Or.inl hf
  -- ## the positivity model at the formers' environment: the input's clauses, the members exempt, `mpC`'s leaves
  have hmkI : FormersModelAt (V := V) env₁ (p₀.complete p₁).toBlockShape.memberNames mpC
      (blockDataOf V p₁ ctorsAs pk uOf ppsOf) p₁.lps cvTas p₁ isRec := by
    obtain ⟨mk, hbk, hlk, hck⟩ := hformers
    have hagk : ∀ n, (env₁.find? n).isSome = true → mpC.base2.acval n = mk.base2.acval n := by
      intro n hn
      show mpC₀.base2.acval n = mk.base2.acval n
      rw [hbC, hbk]
      exact hagC n hn
    -- the constructors' conses keep every lookup (their names fresh at `env₁`)
    have hEq : Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁
        = ⟨(ctorsAs.flatten.map fun cA => ConstantInfo.ctorInfo cA.1 p₁.nP cA.2).reverse
            ++ env₁.consts⟩ := by
      rw [← consBlockCtors_consts]
    have hfrC : ∀ c ∈ (ctorsAs.flatten.map fun cA => ConstantInfo.ctorInfo cA.1 p₁.nP cA.2).reverse,
        env₁.find? c.name = none := by
      intro c hc
      obtain ⟨m, cA, -, hcA, rfl⟩ := hnewC c hc
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
      exact hfreshC m j cA hj
    have hfwdC : ∀ (n : Key md) (ci : (ConstantInfo md)), env₁.find? n = some ci →
        (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find? n = some ci := by
      intro n ci hf
      rw [hEq]
      exact find?_append_of_fresh hfrC hf
    have hprojC : ∀ (sn : Key md) (i : Nat), env₁.findProj? sn i = none →
        (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).findProj? sn i = none := by
      intro sn i h
      rw [hEq]
      exact findProj?_append_none (fun c hc tbl h' => by
        obtain ⟨m, cA, -, -, rfl⟩ := hnewC c hc; exact nomatch h') sn i h
    refine ⟨mk, hck, fun D hD => ?_, hagk, fun D hD => ?_, ?_, ?_⟩
    · rw [hlk, ← hlC] at hD
      exact List.mem_cons_of_mem _ hD
    · rcases List.mem_cons.mp hD with rfl | hD
      · exact Or.inl rfl
      · rw [hlC, ← hlk] at hD
        exact Or.inr hD
    · rw [hbk]; exact hcore.holeCtx hlpsA hparsT hsynT
    · intro ψ dd e ea h
      refine denoteMeta_envExtend_mono_ok (fun hf => hfwdC _ _ hf)
        ⟨natLitSupported_mono_of_keep hfwdC, strLitSupported_mono_of_keep hfwdC⟩ hprojC dd e ?_
      rw [denoteMeta_acval_congr (env := env₁) (acval₂ := mk.base2.acval) hagk]
      exact h
  -- ## the recursors' stage, and the tables' invariant across it
  -- the block's constructors' heads, and the stage's run with the pass's classes and walk
  have hheads : ∀ c ∈ ctorsAs.flatten, env₁.find? c.1.name = none ∧ ∀ C,
      (ctorEntry C (.ctorInfo c.1 (p₀.complete p₁).nP c.2)).isSome = true →
      C ∈ (p₀.complete p₁).toBlockShape.memberNames := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hl
    have hmk : m < p₁.k := by rw [← hlenCtorsAs]; exact hm
    refine ⟨?_, fun C hC => ?_⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hcl
      exact hfreshC m j c (by
        show (ctorsAs.getD m [])[j]? = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]; exact hj)
    obtain ⟨bs, body, us, hs, hg⟩ := hheadK m hmk c (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; exact hcl)
    rw [ctorEntry_head rfl hs hg hC]
    have hml : m < p₁.memberNames.length := by
      simpa [Ix.Kernel.BlockShape.memberNames, Ix.Kernel.BlockShape.k] using hmk
    simp only [BlockData.memberName, blockDataOf, blockDataPre, BlockData.withPhi,
      BlockParts.complete_toBlockShape]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml, Option.getD_some]
    exact List.getElem_mem hml
  have hagC : Ix.Kernel.ClassEnvAgree (p₀.complete p₁).toBlockShape (mkFEnv env₁)
      (mkFEnv (Ix.Kernel.consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)) := by
    unfold Ix.Kernel.ClassEnvAgree
    intro I cv caps hI hf
    rw [Ix.Kernel.mkFEnv_find?] at hf
    have hne : ∀ ctorsA ∈ ctorsAs, I ∉ ctorsA.map (·.1.name) := by
      intro ctorsA hcA hmem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
      have := ((Ix.Kernel.Semantics.blockCtorsRunJ_freshAt hCtors).2 ctorsA hcA c hc).1
      rw [hf] at this
      exact nomatch this
    have hfC : (Ix.Kernel.consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find? I
        = some (.indInfo cv caps) := by
      rw [Ix.Kernel.Semantics.consBlockCtors_find?_of_ne hne]; exact hf
    refine ⟨by rw [Ix.Kernel.mkFEnv_find?, Ix.Kernel.mkFEnv_find?, hfC, hf], ?_⟩
    rw [targetCtorsOf_mkFEnv, targetCtorsOf_mkFEnv]
    exact nestContainer_consBlockCtors hheads hI hfC
  have hR := Ix.Kernel.genRecRun_ofAt heqLvl hagC
    (by rw [show (mkFEnv env₁).find? = env₁.find? from funext (Ix.Kernel.mkFEnv_find? env₁)]
        exact hctxR) hcls hst (Ix.Kernel.checkBlockRec_gen hRec).1
  have hctxG : GenRecCtx V μ O.ops rulesJ block (Ix.Kernel.consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)
      env₁ (p₀.complete p₁) cvTas ctorsAs outR mpC (blockDataOf V p₁ ctorsAs pk uOf ppsOf) isRec
      (blockLeafH (blockDataOf V p₁ ctorsAs pk uOf ppsOf)) kinds nfs nodes :=
    ⟨⟨eqLvl, rootFuel, heqLvl, hPos⟩, rfl, hnames, hndM, hN, hS.toBlockCtorsStage, hcoreC,
      fun c hc => hctorsAs c hc, ⟨pk, uOf, ppsOf, rfl⟩,
      EnvModelM.mem_addLfp mpC₀ _ hLC hstC hrdC hcrC, hcovMpC, hmkI, hover, hR, hheads⟩
  obtain ⟨mpR₀, hag, hfindMono, hden, hnpMono, hextR₀⟩ :=
    recSwapStage_of_rec (hgen hctxG (hctor hctxG hRec)) hRec hSt hFire
  have hcoreT :=
    (blockTablesCore_of hN hcoreC hnpEnvC).consRecs hag hfindMono hden hnpMono hslotC
  -- ## coverage across the recursors' conses: only recursors
  -- are stored, every old name keeps its leaf
  obtain ⟨newR, hnewR, hnewRall⟩ := consBlockRecsT_consts
    (find? := (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?)
    (res := (·.constsResolve (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)))
    (q := (p₀.complete p₁).toBlockShape) 0 outR'
    (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)
  obtain ⟨mpR, hbR, -, hcovR⟩ := lfpCover_append (ex := []) (ex' := []) mpC mpR₀ hnewR hfindMono
    (fun c hc tbl h => by obtain ⟨r, -, mI, rP, rules, rfl⟩ := hnewRall c hc; exact nomatch h)
    hag (fun _ h => h) (fun _ h => Or.inl h)
    (fun c hc cv caps h => by obtain ⟨r, -, mI, rP, rules, rfl⟩ := hnewRall c hc; exact nomatch h)
    (fun c hc C hC => by
      obtain ⟨r, -, mI, rP, rules, rfl⟩ := hnewRall c hc
      simp [ctorEntry] at hC)
  rw [← hbR] at hcoreT
  have hextR : ModelExt mp mpR := hextC.trans (hextR₀.of_acval (by rw [hbR]))
  -- every theorem stored at the recursors' environment was stored before the block
  have hthmEnv : ∀ (cv : ConstantVal md) (v : Expr md), ConstantInfo.thmInfo cv v ∈
      (Ix.Kernel.consBlockRecsT (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
        (·.constsResolve (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁))
        (p₀.complete p₁).toBlockShape 0 outR'
        (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)).consts →
      ConstantInfo.thmInfo cv v ∈ env.consts := by
    intro cv v hm
    rw [hnewR, consBlockCtors_consts, henv₁] at hm
    rcases List.mem_append.mp hm with h0 | hm
    · obtain ⟨o, -, mI, rP, rules, h⟩ := hnewRall _ h0; exact nomatch h
    rcases List.mem_append.mp hm with h0 | hm
    · obtain ⟨m, cA, -, -, h⟩ := hnewC _ h0; exact nomatch h
    rcases List.mem_append.mp hm with h0 | hm
    · obtain ⟨cv', -, j, h⟩ := hnewIall _ h0; exact nomatch h
    exact hm
  -- ## the tables
  suffices hT : ∃ mpF : EnvModelM V μ env₂,
      ((∀ (cv : ConstantVal md) (v : Expr md), ConstantInfo.thmInfo cv v ∈
          (Ix.Kernel.consBlockRecsT (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁).find?
            (·.constsResolve (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁))
            (p₀.complete p₁).toBlockShape 0 outR'
            (Ix.Kernel.consBlockCtors p₁.nP ctorsAs env₁)).consts →
        ∀ c j, c < (blockDataOf V p₁ ctorsAs pk uOf ppsOf).k →
          Ix.Kernel.Expr.NoProjAt ((blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c) j v) →
        ModelExt mpR mpF) ∧ (LfpCover mpR [] → LfpCover mpF []) by
    obtain ⟨mpF, hextF, hF'⟩ := hT
    refine ⟨mpF, hF' (hcovR hcovMpC), fun hthm => hextR.trans (hextF fun cv v hm c j hc => ?_),
      hEta₂⟩
    -- a stored theorem value resolves before the block, where no member is stored
    have hmem := hthmEnv cv v hm
    obtain ⟨cvTb, hcv⟩ := hcvOfK c hc
    have hname : (blockDataOf V p₁ ctorsAs pk uOf ppsOf).memberName c = cvTb.name :=
      hN.1 c cvTb hcv
    rw [hname]
    exact Ix.Kernel.Expr.noProjAt_of_constsResolve (hF.freshOf c cvTb hcv) _
      (hthm.resolve cv v hmem)
  refine stageBlockTables hN hS rfl rfl rfl
    (p₁.members.zip (ctorsAs.zip (sortsss.zip p₁.memberSorts))) 0 _ env₂
    mpR ?_ hTbl hcoreT
  intro c e hce
  have hck : c < p₁.k := by
    have h := (List.getElem?_eq_some_iff.mp hce).1
    rw [List.length_zip, List.length_zip, List.length_zip, hlenCtorsAs, hlenSortsss, hF.lenS] at h
    simp only [Nat.min_self] at h
    rw [hkm]
    omega
  obtain rfl : e = (p₁.members.getD c default, ctorsAs.getD c [], sortsss.getD c [],
      p₁.memberSorts.getD c .zero) :=
    Option.some.inj (hce.symm.trans (hzipEntry c hck))
  refine ⟨by rw [Nat.zero_add]; exact hck, ?_, ?_, ?_, ?_, by rw [Nat.zero_add]⟩
  · rw [Nat.zero_add]; exact (hmnameEq c hck).symm
  · rw [Nat.zero_add]
    show (p₁.members.getD c default).nIdx = p₁.nIdxs.getD c 0
    rw [blockNIdxs_getD (q := p₁) (j := c) (show c < p₁.members.length from hck)]
  · rw [Nat.zero_add]; rfl
  · intro sorts hss
    rw [Nat.zero_add]
    show sorts = (sortsss.getD c []).getD 0 []
    have hss' : sortsss.getD c [] = [sorts] := hss
    rw [hss']
    rfl

/-- **THE UNIFORM BLOCK STEP**: the
install's run from a covered carrier leaves a covered carrier that extends the
input's (`ModelExt`, when every stored theorem value reads to its leaf, as a
table's cons needs), at an environment whose η families are closed
(`declBlockRun_etaClosed`).  The run's
eleven conjuncts, one stage at a time: the formers' and the constructors'
stages (conjuncts ①②③⑥⑦, with the two freshness facts of conjunct ⑪
supplied here) with the operator's monotonicity and the fields' grading,
the constructors consed by `stageBlockCtors` (conjunct ②'s install half),
the recursors' stage `genRecStage` (conjunct ⑧), the stored family in its
place `recSwapStage_of_rec` (conjuncts ⑨⑩), and the tables
`stageBlockTables` (conjunct ⑪).  The invariant that crosses all of it is
`BlockCtorsCore` → (at the recursors) `BlockTablesCore`. -/
theorem declBlock (hμ : μ.verifiedChecks = true) {F : Nat} {env env₂ : (Env md)}
    {block : List (ConstantInfo md)} {nPd : Nat} {p₀ : BlockParts md}
    (mp : EnvModelM V μ env)
    (hE : Ix.Kernel.EtaFamiliesClosed env) (hdp : Ix.Kernel.blockParts? nPd block = some p₀)
    (hrun : Ix.Kernel.Semantics.DeclBlockRun μ F env block p₀ env₂) (hcov : LfpCover mp []) :
    ∃ mp' : EnvModelM V μ env₂, LfpCover mp' [] ∧ (ThmValOk mp → ModelExt mp mp') ∧
      Ix.Kernel.EtaFamiliesClosed env₂ := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  have hEta₂ := Ix.Kernel.Semantics.declBlockRun_etaClosed hE hrun
  obtain ⟨hndC₀, hndM₀, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds,
    nfs, nodes, st, isorts, outR, outR', hInd, hp, hCtors, hctxR, hcls, hPos, hst, -, hsorts,
    hRec, hSt, hFire, hTbl⟩ := hrun
  exact declBlockO (O := runOps F) mp hE hdp hEta₂ hndC₀ hndM₀
    (blockIndsRunJ_of_checkBlockInds (runOps F).judged hInd) hp
    (blockCtorsRunJ_of_checkBlockCtors (runOps F).judged hCtors) hctxR
    Ix.Kernel.defaultEqLvl_sound
    (by rwa [Ix.Kernel.checkBlockClasses_eq_at] at hcls)
    (by rwa [Ix.Kernel.checkBlockPositivity_eq_at] at hPos)
    (by rwa [Ix.Kernel.nestSeeds_eq_at] at hst) hsorts hRec
    (Ix.Kernel.storedRecsRun_of_checkStoredRecs hSt) hFire hTbl (.inr ⟨F, rfl, rfl⟩)
    (fun hctx hok => genRecStage rfl hctx hok) (fun hctx => genRuleCtorOk hctx) hcov

/-- **THE UNIFORM BLOCK STEP over the derivations**, given the generated recursors' stage
and its rules' constructor records at every judged record: the record's operations are
judged by the rules (`O := ⟨ops, hO⟩`) and its conjunct 11 is the walk's member-freeness. -/
theorem declBlockJ_of
    (hgen : ∀ O : RulesOps md, GenRecStageAt V μ O.ops)
    (hctor : ∀ O : RulesOps md, GenRuleCtorOkAt V μ O.ops)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nPd : Nat} {p₀ : BlockParts md}
    (mp : EnvModelM V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hdp : Ix.Kernel.blockParts? nPd block = some p₀)
    (hrun : DeclBlockRunJ rulesJ env block p₀ env₂) (hcov : LfpCover mp []) :
    ∃ mp' : EnvModelM V μ env₂, LfpCover mp' [] ∧ (ThmValOk mp → ModelExt mp mp') ∧
      Ix.Kernel.EtaFamiliesClosed env₂ := by
  have hEta₂ := declBlockRunJ_etaClosed hE hrun
  obtain ⟨hndC₀, hndM₀, ops, hO, eqLvl, heqLvl, rootFuel, seedFuel, isRec, env₁, cvTas, p₁, p,
    ctorsAs, sortsss, ctx, holes, rd, Ms, kinds, nfs, nodes, st, isorts, outR, outR', hInd, hp,
    hCtors, hctxR, hcls, hPos, hst, -, hsorts, hRec, hSt, hFire, hTbl, hmf⟩ := hrun
  exact declBlockO (O := ⟨ops, hO⟩) mp hE hdp hEta₂ hndC₀ hndM₀ hInd hp hCtors hctxR heqLvl hcls
    hPos hst hsorts hRec hSt hFire hTbl (.inl hmf) (hgen _) (hctor _) hcov

/-- **THE UNIFORM BLOCK STEP over the derivations**: the uniform installer's record at
operations judged by the rules, from a covered model at an η-closed environment, gives a
covered model at the result, extending the input's when its theorem values are read, and the
η closure there. -/
theorem declBlockJ {env env₂ : Env md} {block : List (ConstantInfo md)} {nPd : Nat}
    {p₀ : BlockParts md} (mp : EnvModelM V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hdp : Ix.Kernel.blockParts? nPd block = some p₀)
    (hrun : DeclBlockRunJ rulesJ env block p₀ env₂) (hcov : LfpCover mp []) :
    ∃ mp' : EnvModelM V μ env₂, LfpCover mp' [] ∧ (ThmValOk mp → ModelExt mp mp') ∧
      Ix.Kernel.EtaFamiliesClosed env₂ :=
  declBlockJ_of (fun O => genRecStage_ops (O := O)) (fun O => genRuleCtorOk (ops := O.ops))
    mp hE hdp hrun hcov

end Ix.Kernel.Model
