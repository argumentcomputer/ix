module

public import IxCK.Kernel.Model.Inductives.GenRecAssembly
public import IxCK.Kernel.Model.Inductives.TargetNodePres
import IxCK.Kernel.Model.Inductives.GenNodeCalls
import IxCK.Kernel.Model.Inductives.GenFrameTie
import IxCK.Kernel.Model.Inductives.GenRecParams
import IxCK.Kernel.Model.Inductives.GenRecStage
import IxCK.Kernel.Model.Inductives.TargetNodeSem
import IxCK.Kernel.Model.Inductives.TargetNodeDynOf
import IxCK.Kernel.Model.Inductives.TargetNodeCover
import IxCK.Kernel.Model.Inductives.TargetClassRows
import IxCK.Kernel.Model.Inductives.BlockDeclRun
import IxCK.Kernel.Model.Inductives.BlockRecPreRun
import IxCK.Kernel.Verify.Rules.StoreClosed

public section

/-!
# The class induction at the GENERATED calls

`genClassInd` — `GenClassInd` (`GenRecAssembly.lean`) over the node
route: the node presentation over the positivity derivation's node list
(`TgtNodePres`, generic over the call relation), its calls re-proved for
the generated calls (`genCallT`).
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

/-- The generated stage's context holds the shared one. -/
theorem GenRecCtx.base {F : Nat} {block : List (ConstantInfo md)} {envC envI : (Env md)}
    {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)} {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))} {mpC : EnvModelM V μ envC}
    {dR : (BlockData md) V} {isRecR : Bool} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (h : GenRecCtx V μ (Ix.Kernel.fueledOps μ F) block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR) :
    RecCtxBase V μ F envC envI pp cvTasR ctorsAsR mpC dR isRecR A kindsR nfsR posR := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The generated stage's context holds the shared one, at any operations. -/
theorem GenRecCtx.baseAt {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {block : List (ConstantInfo md)} {envC envI : (Env md)}
    {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)} {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))} {mpC : EnvModelM V μ envC}
    {dR : (BlockData md) V} {isRecR : Bool} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (h : GenRecCtx V μ ops block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR posR) :
    RecCtxBaseAt V μ ops (Ix.Kernel.opsJ ops) envC envI pp cvTasR ctorsAsR mpC dR isRecR A kindsR nfsR
      posR := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **The class tie at the generated stage** (`nestedClassNodes`): at the
generated stage's context, every choice of the outside classes' data and
every prefix spine, a node presentation at the GENERATED calls over the
positivity derivation's node list (`genRecCtx_nodes`), whose dynamic part
is the admissible frames with the generated calls (`genNodeCalls`), and
which covers every guarded class. -/
theorem genClassNodes_ops {μ : CheckMode} {O : RulesOps md}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ O.ops block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (R : GenRecRun O.ops (Ix.Kernel.mkFEnv envI) envI (Ix.Kernel.mkFEnv envC) pp.toBlockShape
      (Ix.Kernel.blockNestedBit pp.toBlockShape kindsR) posR cvTasR block ctorsAsR out)
    (hg : Ix.Kernel.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, Ix.Kernel.ScB pp.nP e.ty)
    {Dc : Nat → LfpDatum md V} {mc : Nat → Nat} {cvc : Nat → (ConstantVal md)}
    (hcls : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      TgtOutCls mpC (tgtMajor out c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      Dc c = lfpSel mpC dR.toLfp (tgtMajor out c).ind)
    (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V) :
    ∃ P : TgtNodePres envC mpC.base2.acval pp.toBlockShape out dR Dc mc cvc ψ ρ xs
      (genCallT (tgtClsTup dR Dc mc cvc pp.toBlockShape out ψ) ρ
        (fun c j => genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j)),
      TgtNodeHex P := by
  obtain ⟨hPos, henvC, -, hndM, hN, hS, hcore, hctorsAs, hdR, hlfp, hcov, hfm, -, -, hheads⟩ := hctx
  have h := recStage_of_gen_ops R hg (Ix.Kernel.StoreClosed.of_envWF mpC.base2.wf)
  have hfm' := hfm
  obtain ⟨mk, hmkC, hmk, hag, hsubC, hcoreK, htr⟩ := hfm'
  have hmr : BlockMembersRun mpC.base2 dR pp.toBlockShape cvTasR := by
    obtain ⟨pk, uOfD, ppsOf, rfl⟩ := hdR; exact blockMembersRun_seam hN hS hcore
  have hparG := genParams_fit_run_ops mpC R hg h hmr hS.synT
  -- the node list
  obtain ⟨fvsP, ns, hctxR, hok, hkids, hpar, hsem, hmemF, ⟨par, hPP⟩, hcovN⟩ :=
    genRecCtx_nodes_ops hPos henvC hN hcore hctorsAs hdR hheads R mk hmkC hcoreK
  have hsp : ∀ t ∈ ns, ∀ ψ : LevelParam → Nat, ∃ dsa, DenoteMetaSpine mpC.base2.acval envC ψ
      ((pp.nestCtx fvsP envI.find?).hiAt t.occ.length) t.key.ds dsa := by
    intro t ht ψ
    obtain ⟨dsa, hdsa⟩ := nodeSem_spOcc (hok t ht) (hsem t ht ψ)
    exact ⟨dsa, DenoteMetaSpine.transport (fun e _ he => htr ψ _ e he) hdsa⟩
  obtain ⟨hparF, hparS⟩ := canonPars_of_forests_ops hcore hmemF
  have hF := nodeListFacts_ofJ henvC hN hS hcore hdR hfm hok hpar hparF hparS hsp
  by_cases hgd : ∃ c, c < (tgtRs out).length ∧
      tgtClsG dR mpC.base2.acval envC pp.toBlockShape out ψ ρ xs c
  case neg => exact ⟨TgtNodePres.empty, fun c hc hg => absurd ⟨c, hc, hg⟩ hgd⟩
  -- the frame half of the class tie
  have hfrT := genNodeFrameTie_ops hN hS hcore hdR R h hparG hctxR ns ψ ρ xs
  -- the dynamic part: the admissible frames and the calls
  have H := dynCtx_ofO (O := O) hPos henvC hN hS hdR hlfp hcov hmkC hmk hag hsubC htr hcoreK hok hkids hpar hsem hF hparF hparS
  have hparams : SpineFit ρ (dR.params ψ) (xs.take dR.nP) := by
    obtain ⟨c0, hc0, hg0⟩ := hgd
    refine hparG c0 hc0 ψ ρ xs ?_
    unfold tgtClsG at hg0
    split at hg0
    · exact hg0.2
    · exact hg0
  have hxs : dR.nP ≤ xs.length := by
    have hl := SpineFit.length_eq hparams
    have hpl : (dR.params ψ).length = dR.nP := by
      have h0 := H.hΔ0 ψ
      rw [List.length_reverse, BlockData.holeCtx, List.length_append, List.length_map,
        List.length_range] at h0
      have hk : dR.k = (pp.nestCtx fvsP envI.find?).names.length := by
        rw [H.hnames]; exact (lfp_namesLen mpC H.hd0).symm
      have hnP := H.hnP
      simp only [Ix.Kernel.NestCtx.hiAt] at h0
      omega
    rw [List.length_take, hpl] at hl
    omega
  have Dy : TgtNodeDynAt μ O.ops mpC (pp.nestCtx fvsP envI.find?) dR pp.toBlockShape
      (cvTasR.map (·.type)) out Dc mc cvc ns ψ ρ xs
      (genCallT (tgtClsTup dR Dc mc cvc pp.toBlockShape out ψ) ρ
        (fun c j => genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j)) := {
    Adm := nodeAdm mk mpC (pp.nestCtx fvsP envI.find?) dR ns ψ ρ xs par
    hAdm := dyn_hAdm H ψ ρ xs hparams par
    top := dyn_top H ψ ρ xs hparams hxs hPP
    trans := dyn_trans H ψ ρ xs hparams hxs par
    hcall := genNodeCalls_ops hPos henvC hndM hN hS hcore hctorsAs hdR hlfp hcov R h hg hTbl hmkC hmk hag hsubC htr hcoreK hok
      hkids hpar hsem hctxR hmemF hPP hF hcls hsel hparams hxs hfrT }
  have hrs : ∀ c (hc : c < (tgtRs out).length),
      (tgtRs out)[c]? = some ((tgtRs out)[c]'hc) := fun c hc => List.getElem?_eq_getElem hc
  refine tgtNodePres_of_listO hcov hlfp hF hcls hsel (fun c hc => ?_) (fun c hc =>
      blockRulePdomsAV_length_ops mpC h (hrs c hc) ψ) (fun c hc hm => ?_) (fun c hc => ?_) Dy hfrT
    (fun c hc hM _ => hcovN c hc hM)
  · -- the prefix holds the parameters
    obtain ⟨hrP, -, hpl, -⟩ := genRec_at R hg hc
    show pp.nP ≤ _
    rw [hrP, hpl]; omega
  · -- a member class's component is a member
    obtain ⟨m, hmb⟩ : ∃ m, (tgtMajor out c).member = some m := Option.isSome_iff_exists.mp hm
    obtain ⟨hrt, -, hfi, -⟩ := (genRec_at R hg hc).2.2.2 m hmb
    rw [hrt]
    have hmk : m < dR.toLfp.k := by
      have h1 := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
      have h2 : m < pp.toBlockShape.members.length := by
        simpa [Ix.Kernel.BlockShape.memberNames] using h1
      obtain ⟨pk, uOfD, ppsOf, rfl⟩ := hdR
      exact h2
    exact Nat.lt_of_lt_of_le hmk (mpC.lfpClause_of_mem hlfp).kN
  · -- the carried constructors are the class's
    rw [genNCt R hg hdR hcls hc]
    have hco : c < out.length := by simpa [tgtRs] using hc
    unfold blockRecNCt tgtMajor
    simp [tgtRs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hco]

/-- **The class tie at the generated stage**, at the kernel's fueled runs. -/
theorem genClassNodes {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ (Ix.Kernel.fueledOps μ F) block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (Ix.Kernel.mkFEnv envI) envI (Ix.Kernel.mkFEnv envC) pp.toBlockShape
      (Ix.Kernel.blockNestedBit pp.toBlockShape kindsR) posR cvTasR block ctorsAsR out)
    (hg : Ix.Kernel.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, Ix.Kernel.ScB pp.nP e.ty)
    {Dc : Nat → LfpDatum md V} {mc : Nat → Nat} {cvc : Nat → (ConstantVal md)}
    (hcls : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      TgtOutCls mpC (tgtMajor out c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      Dc c = lfpSel mpC dR.toLfp (tgtMajor out c).ind)
    (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V) :
    ∃ P : TgtNodePres envC mpC.base2.acval pp.toBlockShape out dR Dc mc cvc ψ ρ xs
      (genCallT (tgtClsTup dR Dc mc cvc pp.toBlockShape out ψ) ρ
        (fun c j => genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j)),
      TgtNodeHex P :=
  by
  obtain rfl := CheckMode.eq_verified hμ
  exact genClassNodes_ops (O := runOps F) hctx R hg hTbl hcls hsel ψ ρ xs

/-- **THE CLASS INDUCTION AT THE GENERATED CALLS**: `GenClassInd` at every level assignment and context value, from
the generated stage's context and run, the outside classes' data. -/
theorem genClassInd_ops {μ : CheckMode} {O : RulesOps md}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ O.ops block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (R : GenRecRun O.ops (Ix.Kernel.mkFEnv envI) envI (Ix.Kernel.mkFEnv envC) pp.toBlockShape
      (Ix.Kernel.blockNestedBit pp.toBlockShape kindsR) posR cvTasR block ctorsAsR out)
    (hg : Ix.Kernel.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, Ix.Kernel.ScB pp.nP e.ty)
    {Dc : Nat → LfpDatum md V} {mc : Nat → Nat} {cvc : Nat → (ConstantVal md)}
    (hcls : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      TgtOutCls mpC (tgtMajor out c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      Dc c = lfpSel mpC dR.toLfp (tgtMajor out c).ind) :
    ∀ ψ ρ, GenClassInd mpC.base2.acval envC pp.toBlockShape out dR Dc mc cvc
      (fun c j => genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j) ψ ρ := by
  intro ψ ρ
  exact tgtClassInd_of_pres fun xs =>
    genClassNodes_ops hctx R hg hTbl hcls hsel ψ ρ xs

/-- **THE CLASS INDUCTION AT THE GENERATED CALLS**, at the kernel's fueled runs. -/
theorem genClassInd {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat}
    {block : List (ConstantInfo md)} {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : (BlockData md) V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md}
    (hctx : GenRecCtx V μ (Ix.Kernel.fueledOps μ F) block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (Ix.Kernel.mkFEnv envI) envI (Ix.Kernel.mkFEnv envC) pp.toBlockShape
      (Ix.Kernel.blockNestedBit pp.toBlockShape kindsR) posR cvTasR block ctorsAsR out)
    (hg : Ix.Kernel.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, Ix.Kernel.ScB pp.nP e.ty)
    {Dc : Nat → LfpDatum md V} {mc : Nat → Nat} {cvc : Nat → (ConstantVal md)}
    (hcls : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      TgtOutCls mpC (tgtMajor out c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < (tgtRs out).length → (tgtMajor out c).member = none →
      Dc c = lfpSel mpC dR.toLfp (tgtMajor out c).ind) :
    ∀ ψ ρ, GenClassInd mpC.base2.acval envC pp.toBlockShape out dR Dc mc cvc
      (fun c j => genIhdAV mpC.base2.acval envC R.g R.rd (genBit pp ψ) ψ c j) ψ ρ :=
  by
  obtain rfl := CheckMode.eq_verified hμ
  exact genClassInd_ops (O := runOps F) hctx R hg hTbl hcls hsel

end Ix.Kernel.Model
