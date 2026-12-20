module

public import IxCK.Kernel.Model.Inductives.GenRecAssembly
import IxCK.Kernel.Model.Inductives.NestedRecRest
import IxCK.Kernel.Model.Inductives.BlockRecPreHpre
import IxCK.Kernel.Model.Inductives.BlockDeclRun
import IxCK.Kernel.Model.Inductives.BlockRecAssembly
import IxCK.Kernel.Model.Inductives.GenRecClasses
import IxCK.Kernel.Model.Inductives.GenRecPins
import IxCK.Kernel.Model.Inductives.GenRecStage
public import IxCK.Kernel.Model.Inductives.GenRecRules
public import IxCK.Kernel.Model.Inductives.GenRecPre
import IxCK.Kernel.Model.Inductives.GenRecPreRun
import IxCK.Kernel.Model.Inductives.GenClassNodes
public import IxCK.Kernel.Model.Inductives.GenClsSem
import IxCK.Kernel.Model.Inductives.GenClsMinor
import IxCK.Kernel.Model.Inductives.GenClsRows
import IxCK.Kernel.Model.Inductives.GenClsFrame
import IxCK.Kernel.Model.Inductives.GenClsCall
import IxCK.Kernel.Model.Inductives.GenClsRhs
import IxCK.Kernel.Model.Inductives.GenClsData
import IxCK.Kernel.Verify.Inductives.GenRecScoped
import IxCK.Kernel.Verify.Inductives.NestNfScope
import IxCK.Kernel.Verify.Rules.RedScoped
import IxCK.Kernel.Model.JudgeRules
import IxCK.Kernel.Verify.Rules.StoreClosed

public section

/-!
# The generated recursor stage, assembled

`genRecStage` — the recursors' stage's obligation (`BlockRecStagedT`)
from the GENERATED stage's run, through the generic stage
(`blockRecStaged_dataR`) at the generated family's equation components
(`GenRecAssembly.lean`), its obligations discharged by:
the stage record (`recStage_of_gen_ops`), the rule side (`GenRecRules.lean`),
the family premise (`genRecPre_run_ops`) with its class side
(`genClsSem_run_ops`, `genCls_minor_ops`, `genClassInd_ops`) and the rule frame's
grading (`genCls_frameV_ops`). The stage is stated at any operations whose every success is
a derivation (`genRecStage_ops`); `genRecStage` is it at the kernel's runs.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal BlockShape BlockParts TargetMajor
  ClassGen ClassCtor ClassRead FEnv GenRecRun)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

set_option maxHeartbeats 4000000 in
/-- **THE GENERATED RECURSORS' STAGE at judged operations**, from the generated run `R`, the
classes' data `Dc mc cvc`, and the class side's facts about them at the scoped generator and
the stage record: the rows' calls, arguments, right-hand sides, `ih` pieces and parameter
blindness, the class semantics and readings, and the rows' data at an outside class and at a
member. -/
theorem genRecStage_core {O : RulesOps md} {J : Judgements md}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ O.ops J block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (R : GenRecRun O.ops (Ix.Kernel.mkFEnv envI) envI (Ix.Kernel.mkFEnv envC) pp.toBlockShape
      (Ix.Kernel.blockNestedBit pp.toBlockShape kindsR) posR cvTasR block ctorsAsR out)
    {Dc : Nat → LfpDatum md V} {mc : Nat → Nat} {cvc : Nat → (ConstantVal md)}
    (hcls : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      TgtOutCls mpC (tgtMajor out c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, Dc c = lfpSel mpC dR.toLfp (tgtMajor out c).ind)
    (hruleOk : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat ×
        List ((ConstantVal md) × Nat)), (tgtRs out)[j]? = some r →
      ∀ rl ∈ Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r,
        Ix.Kernel.RuleCtorOk envC.find? r.1 (pp.toBlockShape.majorIdxAt j)
          (pp.toBlockShape.rulePrefixAt j) rl)
    (hcallTyR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
        (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
          envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), ∀ c, c < (tgtRs out).length →
        ∀ j, j < blockRecNCt (tgtRs out) c →
        ∀ xs fs : List V,
        xs.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length →
        SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) (xs ++ fs) →
        ∀ q ∈ genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j,
        ∀ bs, SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs →
          q.1 < (tgtRs out).length ∧ xs.length = pp.toBlockShape.rulePrefixAt q.1 ∧
          SpineFit ρ ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ q.1).map
              (·.2.2))
            (xs ++ (q.2.2.1.map (interp V (consList bs (consList (xs ++ fs) ρ)))
              ++ [interp V (consList bs (consList (xs ++ fs) ρ)) q.2.2.2])))
    (hargsR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
        (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
          envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), ∀ c, c < (tgtRs out).length →
        ∀ j, j < blockRecNCt (tgtRs out) c → ∀ ys : List V,
        SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys →
        (∀ e ∈ tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ c j,
          WellDenotedV V (consList ys ρ) e) ∧
        WellDenotedV V (consList ys ρ) (tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ c j))
    (hrhsR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
        (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
          envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (rs : List V), rs.length = (tgtRs out).length →
        (∀ c, c < (tgtRs out).length →
          rs.getD c pt ∈ˢ interp V ρ (blockRecTyAV mpC.base2.acval envC (tgtRs out) ψ c)) →
        ∀ c, c < (tgtRs out).length → ∀ j, j < blockRecNCt (tgtRs out) c → ∀ ys : List V,
        SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys →
        (∀ v ∈ genIhsAV mpC.base2.acval envC (tgtRs out).length R.g R.rd (genBit pp ψ) ψ c j,
          WellDenotedV V (consList ys (consList rs ρ)) v) ∧
        WellDenotedV V (consList ((genIhsAV mpC.base2.acval envC (tgtRs out).length R.g R.rd
            (genBit pp ψ) ψ c j).map (interp V (consList ys (consList rs ρ)))) (consList ys ρ))
          (genRbAV R.g R.rd c j))
    (hihVR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
        (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
          envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) → GenIhPiecesValid (V := V) (envC := envC) mpC.base2.acval out R.g R.rd
        (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
        (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ))
    (hrowPR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
        (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
          envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) → ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
        (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)),
        r.2.2.2[i]? = some cA → r.2.1[i]? = some rhs → ∀ (ψ₁ ψ₂ : LevelParam → Nat),
        (∀ q ∈ r.1.levelParams, ψ₁ q = ψ₂ q) →
          tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
              = tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
            tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
              = tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
            tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
              = tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i)
    (hcsemR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        GenClsSplit pp out mpC dR Dc mc cvc ψ ρ ∧ GenClsBack pp out mpC dR Dc mc cvc ψ ρ ∧
        GenClsDec pp out mpC dR Dc mc cvc ψ ρ ∧ GenClsDecInv pp out mpC dR Dc mc cvc ψ ρ)
    (hrdAllR : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) → ∀ c, c < (tgtRs out).length → pp.nP ≤ pp.toBlockShape.rulePrefixAt c ∧
        ∃ cvI, GenClsRd mpC dR Dc mc cvc pp out c cvI)
    (hrows3out : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ ψ ρ, GenClsSplit pp out mpC dR Dc mc cvc ψ ρ) → (∀ ψ ρ, GenClsDec pp out mpC dR Dc mc cvc ψ ρ) →
      (∀ ψ ρ, GenClsDecInv pp out mpC dR Dc mc cvc ψ ρ) →
      ∀ {φ : LevelParam → Nat} {j : Nat}
        {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)},
      (tgtRs out)[j]? = some r → (tgtMajor out j).member = none →
      ∀ {i : Nat} {cA : (ConstantVal md) × Nat}, r.2.2.2[i]? = some cA →
      ∀ {cvI : (ConstantVal md)}, GenClsRd mpC dR Dc mc cvc pp out j cvI →
      TgtOutCls mpC (tgtMajor out j) (Dc j) (mc j) (cvc j) →
      pp.nP ≤ pp.toBlockShape.rulePrefixAt j →
      ∀ {lvls : List Level} {pins : List (Expr md)},
      Ix.Kernel.tgtFireOf (·.constsResolve envC) pp.toBlockShape (Ix.Kernel.tgtMajorsOf out) j r
        cA = .nested lvls pins →
      ∀ {rl : Ix.Kernel.RecRule md}, Ix.Kernel.RecRule.fire rl = .nested lvls pins →
      BlockRuleRows3 (V := V) mpC pp (Ix.Kernel.tgtMajorsOf out j).nPc (tgtRs out)
        (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
        (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => blockRecCtorTy mpC.base2.acval envC (tgtRs out) j i ψ) φ j i r cA rl)
    (hrows3mem : Ix.Kernel.ClassGenScoped R.g → Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) →
      (∀ ψ ρ, GenClsSplit pp out mpC dR Dc mc cvc ψ ρ) → (∀ ψ ρ, GenClsDec pp out mpC dR Dc mc cvc ψ ρ) →
      (∀ ψ ρ, GenClsDecInv pp out mpC dR Dc mc cvc ψ ρ) →
      ∀ {φ : LevelParam → Nat} {j : Nat}
        {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)},
      (tgtRs out)[j]? = some r → ∀ {t : Nat}, (tgtMajor out j).member = some t →
      ∀ {i : Nat} {cA : (ConstantVal md) × Nat}, r.2.2.2[i]? = some cA →
      ∀ {rl : Ix.Kernel.RecRule md}, Ix.Kernel.RecRule.fire rl = .plain →
      BlockRuleRows3 (V := V) mpC pp (Ix.Kernel.tgtMajorsOf out j).nPc (tgtRs out)
        (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
        (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => blockRecCtorTy mpC.base2.acval envC (tgtRs out) j i ψ) φ j i r cA rl) :
    BlockRecStagedT (V := V) μ envC pp.toBlockShape out mpC := by
  have hctx0 := hctx
  obtain ⟨⟨eqLvl, rootFuel, heqLvl, hPos⟩, henvC, hnames, -, hN, hS, hcore, hctorsAs, hdR, hlfp, hcov, hmk, hover,
    -, hheads⟩ := hctx0
  obtain ⟨pk, uOfD, ppsOf, hdRe⟩ := hdR
  -- the environments are well formed; the formers' and constructors' types closed
  have hwfC : Ix.Kernel.EnvWF envC := mpC.base2.wf
  have hwfI : Ix.Kernel.EnvWF envI := by
    obtain ⟨mk, -⟩ := hmk
    exact mk.base2.wf
  have hT : ∀ cv ∈ cvTasR, Ix.Kernel.ScB 0 cv.type := by
    intro cv hcv
    obtain ⟨c, hc⟩ := List.getElem?_of_mem hcv
    have hf := (hcore.1 c cv hc).1
    have hw := hwfC _ (List.mem_of_find?_eq_some hf)
    exact Ix.Kernel.ScB.of_closed hw.1 hw.2.2.2.1 0
  have hct : ∀ ctorsA ∈ ctorsAsR, ∀ c ∈ ctorsA, Ix.Kernel.ScB 0 c.1.type := by
    intro ctorsA hA cA hcA
    obtain ⟨c, hc⟩ := List.getElem?_of_mem hA
    have hcl : c < ctorsAsR.length := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
    have hj' : (dR.ctorsM c)[j]? = some cA := by
      rw [← Option.some.inj ((hctorsAs c hcl).symm.trans hc)] at hj; exact hj
    have hck : c < dR.k := by rw [← hN.2.2]; exact hN.2.1 c j cA hj'
    have hf := (hcore.2.2.2 c hck j cA hj').1
    have hw := hwfC _ (List.mem_of_find?_eq_some hf)
    exact Ix.Kernel.ScB.of_closed hw.1 hw.2.2.2.1 0
  have hwW : ∀ d e w, O.ops.whnf envI d e = .ok w → Ix.Kernel.Expr.WScoped d e →
      Ix.Kernel.Expr.WScoped d w := fun _ _ _ hw he =>
    Ix.Kernel.Rules.Red.wscoped hwfI (O.judged.whnf _ _ _ _ hw) he
  have hwB : ∀ d e w, O.ops.whnf envI d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true := fun _ _ _ hw he =>
    Ix.Kernel.Rules.Red.looseBVars hwfI (O.judged.whnf _ _ _ _ hw) he
  have haW : ∀ d e e', O.ops.annotate envI d e = .ok e' → Ix.Kernel.Expr.WScoped d e →
      Ix.Kernel.Expr.WScoped d e' := fun _ _ _ ha hw =>
    annot_wscoped (O.judged.annot _ _ _ _ ha) hw
  have hpos := Ix.Kernel.checkBlockPositivityAt_nfScopedO hwfI hwW hwB hT hct hPos
  have hTlen : pp.toBlockShape.memberNames.length ≤ cvTasR.length := by
    rw [hN.2.2, hdRe]
    simp [blockDataOf, blockDataPre, BlockData.withPhi, Ix.Kernel.BlockShape.k,
      Ix.Kernel.BlockShape.memberNames]
  have hg : Ix.Kernel.ClassGenScoped R.g :=
    Ix.Kernel.genScoped_of_run_of R hwfI hwfC hT hTlen hct hpos hwW hwB haW
  have hTbl := Ix.Kernel.genRun_tbl_scoped_of R hwfI hwfC hT hct hpos hwW hwB haW
  have h : Ix.Kernel.RecStageG O.ops envC pp cvTasR ctorsAsR (tgtRs out) (fun _ => False) :=
    recStage_of_gen_ops R hg (Ix.Kernel.StoreClosed.of_envWF hwfC)
  have hfind := genRecCtor_find (mpC := mpC) R hN hcore hctorsAs ⟨pk, uOfD, ppsOf, hdRe⟩ hcov
  obtain ⟨s, hsP, hTy⟩ := blockRecLevel_run_ops (V := V) (mpC := mpC) h
  -- the open class-side rows
  have hcallTy : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), ∀ c, c < (tgtRs out).length →
      ∀ j, j < blockRecNCt (tgtRs out) c →
      ∀ xs fs : List V,
      xs.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length →
      SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
        ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) (xs ++ fs) →
      ∀ q ∈ genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j,
      ∀ bs, SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs →
        q.1 < (tgtRs out).length ∧ xs.length = pp.toBlockShape.rulePrefixAt q.1 ∧
        SpineFit ρ ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ q.1).map
            (·.2.2))
          (xs ++ (q.2.2.1.map (interp V (consList bs (consList (xs ++ fs) ρ)))
            ++ [interp V (consList bs (consList (xs ++ fs) ρ)) q.2.2.2])) :=
    hcallTyR hg h hfind
  have hargs : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), ∀ c, c < (tgtRs out).length →
      ∀ j, j < blockRecNCt (tgtRs out) c → ∀ ys : List V,
      SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
        ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys →
      (∀ e ∈ tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ c j,
        WellDenotedV V (consList ys ρ) e) ∧
      WellDenotedV V (consList ys ρ) (tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ c j) :=
    hargsR hg h hfind
  have hrhs : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (rs : List V), rs.length = (tgtRs out).length →
      (∀ c, c < (tgtRs out).length →
        rs.getD c pt ∈ˢ interp V ρ (blockRecTyAV mpC.base2.acval envC (tgtRs out) ψ c)) →
      ∀ c, c < (tgtRs out).length → ∀ j, j < blockRecNCt (tgtRs out) c → ∀ ys : List V,
      SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
        ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys →
      (∀ v ∈ genIhsAV mpC.base2.acval envC (tgtRs out).length R.g R.rd (genBit pp ψ) ψ c j,
        WellDenotedV V (consList ys (consList rs ρ)) v) ∧
      WellDenotedV V (consList ((genIhsAV mpC.base2.acval envC (tgtRs out).length R.g R.rd
          (genBit pp ψ) ψ c j).map (interp V (consList ys (consList rs ρ)))) (consList ys ρ))
        (genRbAV R.g R.rd c j) :=
    hrhsR hg h hfind
  have hrowV : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (c : Nat)
      (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[c]? = some r → ∀ (j : Nat) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)),
      r.2.2.2[j]? = some cA → r.2.1[j]? = some rhs →
        FieldsValid ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ∧
        ∀ ys : List V, SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape
            (tgtRs out) ψ c ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys →
          (∀ e ∈ tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ c j,
            AnnotValid V (consList ys ρ) e) ∧
          AnnotValid V (consList ys ρ) (tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ c j) := by
    intro ψ ρ c r hr j cA rhs hcA _
    have hc : c < (tgtRs out).length := (List.getElem?_eq_some_iff.mp hr).1
    have hj : j < blockRecNCt (tgtRs out) c :=
      Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hcA).1 (blockRecNCt_ge hr)
    refine ⟨fieldsValid_of_graded fun l hl zs hzs =>
      (genCls_frameV_ops R hg h mpC hfind ψ hc hj l hl ρ zs hzs).2, fun ys hys => ?_⟩
    obtain ⟨hE, hM⟩ := hargs ψ ρ c hc j hj ys hys
    exact ⟨fun e he => (hE e he).2, hM.2⟩
  have hihV : GenIhPiecesValid (V := V) (envC := envC) mpC.base2.acval out R.g R.rd
      (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
      (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ) :=
    hihVR hg h hfind
  have hrowP : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)),
      r.2.2.2[i]? = some cA → r.2.1[i]? = some rhs → ∀ (ψ₁ ψ₂ : LevelParam → Nat),
      (∀ q ∈ r.1.levelParams, ψ₁ q = ψ₂ q) →
        tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
          tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
          tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i :=
    hrowPR hg h hfind
  -- the class side, both ways
  have hcsem : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      GenClsSplit pp out mpC dR Dc mc cvc ψ ρ ∧ GenClsBack pp out mpC dR Dc mc cvc ψ ρ ∧
      GenClsDec pp out mpC dR Dc mc cvc ψ ρ ∧ GenClsDecInv pp out mpC dR Dc mc cvc ψ ρ := by
    exact hcsemR hg h
  have hrdAll : ∀ c, c < (tgtRs out).length → pp.nP ≤ pp.toBlockShape.rulePrefixAt c ∧
      ∃ cvI, GenClsRd mpC dR Dc mc cvc pp out c cvI := by
    exact hrdAllR hg h
  have hrow3 : ∀ (φ : LevelParam → Nat) (j : Nat)
      (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)),
      r.2.2.2[i]? = some cA → r.2.1[i]? = some rhs →
      Ix.Kernel.tgtFireOf (fun x => Expr.constsResolve envC x) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r cA ≠ Ix.Kernel.RecRuleFire.inert →
      BlockRuleRows3 (V := V) mpC pp (Ix.Kernel.tgtMajorsOf out j).nPc (tgtRs out)
        (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
        (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ)
        (fun ψ => blockRecCtorTy mpC.base2.acval envC (tgtRs out) j i ψ) φ j i r cA
        (Ix.Kernel.recRuleBits envC.find? r.1.name
          { ctor := cA.1.name, nfields := cA.2, ctorParams := (Ix.Kernel.tgtMajorsOf out j).nPc,
            fire := Ix.Kernel.tgtFireOf (fun x => Expr.constsResolve envC x) pp.toBlockShape
              (Ix.Kernel.tgtMajorsOf out) j r cA, rhs := rhs, paramsBlind := true }) := by
    intro φ j r hr i cA rhs hcA _ hne
    have hj : j < (tgtRs out).length := (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨hnP, cvI, Rd⟩ := hrdAll j hj
    cases hmb : (tgtMajor out j).member with
    | none =>
      have hmb' : (Ix.Kernel.tgtMajorsOf out j).member = none := hmb
      have hA : Ix.Kernel.tgtFireOf (fun x => Expr.constsResolve envC x) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r cA
          = Ix.Kernel.auxRuleFireR (fun x => Expr.constsResolve envC x) r.1
              (pp.toBlockShape.majorIdxAt j) (pp.toBlockShape.rulePrefixAt j)
              (Ix.Kernel.tgtMajorsOf out j).nPc := by
        simp only [Ix.Kernel.tgtFireOf, hmb']
      obtain ⟨lvls, pins, hf⟩ : ∃ lvls pins, Ix.Kernel.tgtFireOf (fun x => Expr.constsResolve envC x)
          pp.toBlockShape (Ix.Kernel.tgtMajorsOf out) j r cA = .nested lvls pins := by
        rw [hA]; rw [hA] at hne
        unfold Ix.Kernel.auxRuleFireR at hne ⊢
        cases hsyn : Expr.nestedRuleSyn (fun x => Expr.constsResolve envC x) r.1.levelParams
            r.1.type (pp.toBlockShape.majorIdxAt j) (pp.toBlockShape.rulePrefixAt j)
            (Ix.Kernel.tgtMajorsOf out j).nPc with
        | none => rw [hsyn] at hne; exact absurd rfl hne
        | some q => exact ⟨q.1, q.2, rfl⟩
      exact hrows3out hg h (fun ψ ρ => (hcsem ψ ρ).1) (fun ψ ρ => (hcsem ψ ρ).2.2.1)
        (fun ψ ρ => (hcsem ψ ρ).2.2.2) hr hmb hcA Rd (hcls j hj hmb) hnP hf
        (by rw [Ix.Kernel.recRuleBits_fire]; exact hf)
    | some t =>
      have hmb' : (Ix.Kernel.tgtMajorsOf out j).member = some t := hmb
      have hplain : Ix.Kernel.tgtFireOf (fun x => Expr.constsResolve envC x) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r cA = .plain := by
        revert hne
        simp only [Ix.Kernel.tgtFireOf, hmb']
        split <;> simp
      exact hrows3mem hg h (fun ψ ρ => (hcsem ψ ρ).1)
        (fun ψ ρ => (hcsem ψ ρ).2.2.1) (fun ψ ρ => (hcsem ψ ρ).2.2.2) hr hmb hcA
        (by rw [Ix.Kernel.recRuleBits_fire]; exact hplain)
  -- the family premise
  have hsem : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      GenPreSem pp out mpC dR Dc mc cvc R.g R.rd ψ ρ := by
    intro ψ ρ
    have hS4 := hcsem ψ ρ
    exact ⟨hS4.1, hS4.2.1, hS4.2.2.1, hS4.2.2.2, hcallTy ψ ρ,
      genCls_minor_ops R hg h mpC hfind ψ ρ,
      genClassInd_ops hctx R hg hTbl hcls (fun c _ _ => hsel c) ψ ρ⟩
  have hframe : ∀ (ψ : LevelParam → Nat), ∀ c, c < (tgtRs out).length →
      ∀ j, j < blockRecNCt (tgtRs out) c →
      ∀ l, l < (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j).length →
      ∀ (σ : Nat → V) (ys : List V),
        SpineFit σ ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j).take l) ys →
        WellDenoted V (consList ys σ)
          ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
            ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j).getD l default) :=
    fun ψ c hc j hj l hl σ ys hys =>
      (genCls_frameV_ops R hg h mpC hfind ψ hc hj l hl σ ys hys).1
  have hpre := genRecPre_run_ops R hg h hTy hdRe hlfp hN hS hcore hnames hcls hsem hframe hargs
    hrhs
  have heqB := genRecHeqB_ops (mpC := mpC) R hg h
  have heqV := genRecHeqV_ops R hg h hrowV hihV
  have heqP := genRecHeqP_ops R hg h hsP hrowP
  have hdataS := genRecHdataS_ops R hg h heqB heqV heqP hpre hfind
    (genRulePrefRead_ops mpC R hg h) (genRuleFieldRead R hg mpC.base2.acval) hrow3
  unfold BlockRecStagedT
  rw [Ix.Kernel.consBlockRecsT_eq_R]
  exact blockRecStaged_dataR_ops (ctorTy := fun j i ψ =>
      blockRecCtorTy mpC.base2.acval envC (tgtRs out) j i ψ) mpC h
    (Ix.Kernel.recStageG_nodup h)
    (Ix.Kernel.recRulesShape_tgt envC.find? (·.constsResolve envC) pp.toBlockShape out)
    (fun j r hr cA lvls pins hf => by
      obtain ⟨n1, n2, n3, n4⟩ := Ix.Kernel.tgtFireOf_nested hf
      exact ⟨n1, n2, fun pin hpin => ⟨(n3 pin hpin).1, (n3 pin hpin).2.1,
        (n3 pin hpin).2.2.1, (n3 pin hpin).2.2.2,
        tgtFire_pinsNoProj h j r hr cA lvls pins hf pin hpin⟩, n4⟩)
    hruleOk
    (pdoms0 := fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
    (fdoms0 := fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ)
    (es0 := fun ψ => tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ)
    (ihs := fun ψ => genIhsAV mpC.base2.acval envC (tgtRs out).length R.g R.rd (genBit pp ψ) ψ)
    (mk0 := fun ψ => tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ)
    (Rb0 := fun _ => genRbAV R.g R.rd) (s := s) (nCt := blockRecNCt (tgtRs out))
    heqB heqV heqP hpre
    (fun j r hr => blockRecNCt_ge hr)
    (fun ψ j r hr => blockRulePdomsAV_length_ops mpC h hr ψ)
    (genRecCtor_seam R hN hcore hctorsAs ⟨pk, uOfD, ppsOf, hdRe⟩ hcov) (genRecHtower R)
    (fun m₃ hac φ j r hr _ cA rhs _ _ => recStagePinsOk_ops mpC h m₃ hac φ j r hr cA rhs) hdataS
    (blockRecTyZ_run_ops mpC h) (genRecHRaZ R)

/-- **THE GENERATED RECURSORS' STAGE at judged operations**: the four cons-monotonicities at
the cons at the classes (`BlockRecStagedT`), from the generated stage's context at any
operations whose every success is a derivation. -/
theorem genRecStage_ops {O : RulesOps md} {J : Judgements md}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ O.ops J block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (hruleOk : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat ×
        List ((ConstantVal md) × Nat)), (tgtRs out)[j]? = some r →
      ∀ rl ∈ Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r,
        Ix.Kernel.RuleCtorOk envC.find? r.1 (pp.toBlockShape.majorIdxAt j)
          (pp.toBlockShape.rulePrefixAt j) rl) :
    BlockRecStagedT (V := V) μ envC pp.toBlockShape out mpC := by
  have hctx0 := hctx
  obtain ⟨-, -, hnames, -, hN, hS, hcore, -, hdR, hlfp, hcov, -, -, ⟨R⟩, -⟩ := hctx0
  obtain ⟨pk, uOfD, ppsOf, hdRe⟩ := hdR
  obtain ⟨Dc, mc, cvc, hcls, hsel⟩ := genOutCls (mpC := mpC) R hcov dR.toLfp
  refine genRecStage_core hctx R hcls hsel hruleOk
    (fun hg h hfind ψ ρ => genCallTy_ops R hg h mpC hfind (genBit pp ψ) ψ ρ)
    (fun hg h hfind ψ ρ c hc j hj ys hys => genArgs_graded_ops R hg h mpC hfind ψ ρ hc hj ys hys)
    (fun hg h hfind ψ ρ rs hrl hty => genRhs_ops R hg h mpC hfind ψ ρ rs hrl hty)
    (fun hg h hfind => genIhPiecesValid_run_ops R hg h mpC hfind)
    (fun hg h hfind => genRowParams_ops R hg h mpC hfind)
    (fun hg h ψ ρ => by
      subst hdRe
      exact genClsSem_run_ops R hg hcov h hN hS hcore hlfp hcls ψ ρ)
    (fun hg h c hc => by
      subst hdRe
      obtain ⟨hnP, cvI, Rd, -⟩ := genClsRd_all_ops R hg hcov h hN hS hcore hlfp hcls c hc
      exact ⟨hnP, cvI, Rd⟩)
    (fun hg h hS3 hD hDI => genRows3_out_ops R hg hcov h hS3 hD hDI)
    (fun _ h hS3 hD hDI => genRows3_mem_ops R h hdRe hN hS hcore hlfp hnames hS3 hD hDI)

set_option maxHeartbeats 4000000 in
/-- **THE GENERATED RECURSORS' STAGE**: the four cons-monotonicities at
the cons at the classes (`BlockRecStagedT`). -/
theorem genRecStage (hμ : μ.verifiedChecks = true) {F : Nat} {J : Judgements md}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ (Ix.Kernel.fueledOps μ F) J block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (hruleOk : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat ×
        List ((ConstantVal md) × Nat)), (tgtRs out)[j]? = some r →
      ∀ rl ∈ Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r,
        Ix.Kernel.RuleCtorOk envC.find? r.1 (pp.toBlockShape.majorIdxAt j)
          (pp.toBlockShape.rulePrefixAt j) rl) :
    BlockRecStagedT (V := V) μ envC pp.toBlockShape out mpC := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genRecStage_ops (O := runOps F) hctx hruleOk

end Ix.Kernel.Model
