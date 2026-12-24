module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockFormerSound
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecSound
public import IxCK.Kernel.Model.Inductives.Uniform.BlockTableSound
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRunAdapter

@[expose] public section

/-!
# Soundness of the uniform inductive block installer (`BlockSound`)

Composes the four verified uniform inductive model stages and the `DeclUniformRunJ`
adapter into the top-level soundness theorems for:

1. **Standalone Stage-3 recursors** (`declUniformRecsChecked_{rulesJW,rulesJNDW,runJW}`),
   supporting both checked recursor families and `WrapRel` wrapper arms;
2. **Declarative uniform inductive blocks** (`declUniformBlockChecked_{rulesJW,rulesJNDW,runJW}`
   and their `ThmValOk`-free `_noThm` counterparts), covering arbitrary mutual/nested
   inductive blocks with optional recursors and optional dependent projection tables;
3. **Host and theorem-blind uniform installer runs**
   (`declUniformRunJ_{rulesJ,rulesJND,runJ}` and their `ThmValOk`-free `_noThm`
   counterparts), matching `FoldU.foldRulesU`, `PartitionCoherence.UniformStepSound`,
   and `IndexedRef.UniformStepOk` directly with zero dependency on `PartitionCoherence`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower (mkTower)
open Ix.Kernel (Mode CheckMode Env Expr ConstantInfo EtaFamiliesClosed)

universe w

/-! ## Judgement morphisms into `(rulesJ, Rules.Red)` -/

/-- Convert a `JudgementsWHom` morphism into a `JudgeWHom` morphism for `DeclUniformRunJ.mapJW`. -/
theorem judgementsWHom_to_judgeWHom {md : Mode} {J₁ J₂ : JudgementsW md}
    (h : JudgementsWHom J₁ J₂) :
    JudgeWHom J₁.toJudgements J₁.whnf J₂.toJudgements J₂.whnf where
  annot := h.annot
  infer := h.infer
  defeq := h.defeq
  sort := h.sort
  isZero := h.isZero
  whnf := h.whnf

/-- Theorem-blind `(rulesJND, Rules.RedND)` embeds into `(rulesJ, Rules.Red)`. -/
theorem rulesJND_to_rulesJ_W {md : Mode} :
    JudgeWHom (rulesJND (md := md)) Ix.Kernel.Rules.RedND
      (rulesJ (md := md)) Ix.Kernel.Rules.Red :=
  judgementsWHom_to_judgeWHom (rulesJNDW_to_rulesJW (md := md))

/-- Verified fueled runs `(runJ .verified F, whnf .verified · F)` embed into `(rulesJ, Rules.Red)`. -/
theorem runJ_to_rulesJ_W {md : Mode} (F : Nat) :
    JudgeWHom (runJ (md := md) .verified F)
      (fun env d e w => Ix.Kernel.whnf .verified env F d e = .ok w)
      (rulesJ (md := md)) Ix.Kernel.Rules.Red :=
  judgementsWHom_to_judgeWHom (runJW_to_rulesJW (md := md) F)

/-! ## Standalone Stage-3 recursor soundness (`UniformRecsChecked`) -/

/-- **Standalone recursor soundness (`rulesJW`)**: installs a checked recursor family
(supporting both the `ConstantValCheckJ` and `WrapRel` arms) over any `EnvModelU`,
preserving `EtaFamiliesClosed` and producing a `ModelExt`. -/
theorem declUniformRecsChecked_rulesJW
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformRecsChecked (rulesJW (md := md)) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  obtain ⟨rw, hrw⟩ := h
  obtain ⟨u₂, hext, _⟩ := declUniformRecsChecked_rulesJW_sound u hrw
  exact ⟨etaFamiliesClosed_recs_checked hE hrw, u₂, hext⟩

/-- **Standalone recursor soundness (`rulesJNDW`, theorem-blind)**. -/
theorem declUniformRecsChecked_rulesJNDW
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformRecsChecked (rulesJNDW (md := md)) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  obtain ⟨rw, hrw⟩ := h
  exact declUniformRecsChecked_rulesJW u hE ⟨rw, hrw.mapJ rulesJNDW_to_rulesJW⟩

/-- **Standalone recursor soundness (`runJW .verified F`)**. -/
theorem declUniformRecsChecked_runJW
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode} {F : Nat}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformRecsChecked (runJW (md := md) .verified F) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  obtain ⟨rw, hrw⟩ := h
  exact declUniformRecsChecked_rulesJW u hE ⟨rw, hrw.mapJ (runJW_to_rulesJW F)⟩

/-! ## Full declarative uniform block soundness (`UniformBlockChecked`) -/

/-- Stages 1–3 composition for `UniformBlockProof rulesJW`: builds the model at
`envAfterRecs spec env` with `ModelExt` and the block's `LfpDatum` witness for Stage 4. -/
private theorem stageUniformBlock_stage1to3
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w) :
    ∃ u₃ : EnvModelU V μ (envAfterRecs spec env),
      ModelExt u.mp u₃.mp ∧
      ∃ D ∈ u₃.lfpBlocks, D.names = spec.memberNames ∧
        ∀ ψ c j fs, D.inj ψ c j fs =
          injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt])) := by
  obtain ⟨u₂, D, hext12, hDin, _, hDnames, hDinj⟩ := stageUniformFormersCtors_checked u hE h
  rcases h.recs_ok with ⟨hrecsNil, _⟩ | ⟨rw, _, hrw⟩
  · have hEq : envAfterRecs spec env = envAfterCtors spec env := by
      simp [envAfterRecs, consRecs, hrecsNil, consInfos]
    rw [hEq]
    exact ⟨u₂, hext12, D, hDin, hDnames, hDinj⟩
  · obtain ⟨u₃, hext23, hlfp23⟩ := declUniformRecsChecked_rulesJW_sound u₂ hrw
    exact ⟨u₃, ModelExt.trans hext12 hext23, D, hlfp23.symm ▸ hDin, hDnames, hDinj⟩

/-- **Full declarative uniform block soundness (`rulesJW`, with `ThmValOk` and `ModelExt`)**. -/
theorem declUniformBlockChecked_rulesJW
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : UniformBlockChecked (rulesJW (md := md)) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨u₃, hext13, hDinj⟩ := stageUniformBlock_stage1to3 u hE hw
  obtain ⟨u₄, hext34⟩ := stageUniformTables_checked u hT hw u₃ hDinj
  exact ⟨etaFamiliesClosed_checked hE hw, u₄, ModelExt.trans hext13 hext34⟩

/-- **Full declarative uniform block soundness (`rulesJNDW`, with `ThmValOk` and `ModelExt`)**. -/
theorem declUniformBlockChecked_rulesJNDW
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : UniformBlockChecked (rulesJNDW (md := md)) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp :=
  declUniformBlockChecked_rulesJW u hT hE h.of_rulesJNDW

/-- **Full declarative uniform block soundness (`runJW .verified F`, with `ThmValOk` and `ModelExt`)**. -/
theorem declUniformBlockChecked_runJW
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode} {F : Nat}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : UniformBlockChecked (runJW (md := md) .verified F) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp :=
  declUniformBlockChecked_rulesJW u hT hE h.of_runJW

/-- **Full declarative uniform block soundness (`rulesJW`, `ThmValOk`-free host variant)**. -/
theorem declUniformBlockChecked_rulesJW_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformBlockChecked (rulesJW (md := md)) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ Nonempty (EnvModelU V μ env₂) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨u₃, _, hDinj⟩ := stageUniformBlock_stage1to3 u hE hw
  obtain ⟨u₄, _⟩ := stageUniformTables_checked_noThm u hw u₃ hDinj
  exact ⟨etaFamiliesClosed_checked hE hw, ⟨u₄⟩⟩

/-- **Full declarative uniform block soundness (`rulesJNDW`, `ThmValOk`-free variant)**. -/
theorem declUniformBlockChecked_rulesJNDW_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformBlockChecked (rulesJNDW (md := md)) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ Nonempty (EnvModelU V μ env₂) :=
  declUniformBlockChecked_rulesJW_noThm u hE h.of_rulesJNDW

/-- **Full declarative uniform block soundness (`runJW .verified F`, `ThmValOk`-free variant)**. -/
theorem declUniformBlockChecked_runJW_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode} {F : Nat}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : UniformBlockChecked (runJW (md := md) .verified F) env spec env₂) :
    EtaFamiliesClosed env₂ ∧ Nonempty (EnvModelU V μ env₂) :=
  declUniformBlockChecked_rulesJW_noThm u hE h.of_runJW

/-! ## Headline uniform installer soundness (`DeclUniformRunJ`) -/

/-- **Headline uniform inductive block soundness (`rulesJ`, `Rules.Red`)**:
exact step theorem for `FoldU.foldRulesU`, `PartitionCoherence.UniformStepSound`,
and `IndexedRef.UniformStepOk`. -/
theorem declUniformRunJ_rulesJ
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : DeclUniformRunJ (rulesJ (md := md)) Ix.Kernel.Rules.Red env block nP env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  obtain ⟨spec, hchk⟩ := uniformBlockChecked_of_declUniformRunJ u h
  exact declUniformBlockChecked_rulesJW u hT hE hchk

/-- **Headline uniform inductive block soundness (`rulesJ`, `Rules.Red`, `ThmValOk`-free)**:
preserves `EtaFamiliesClosed` and `Nonempty (EnvModelU V μ env₂)` with zero `ThmValOk`
premise (for host declaration folds that store theorems by raw value). -/
theorem declUniformRunJ_rulesJ_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : DeclUniformRunJ (rulesJ (md := md)) Ix.Kernel.Rules.Red env block nP env₂) :
    EtaFamiliesClosed env₂ ∧ Nonempty (EnvModelU V μ env₂) := by
  obtain ⟨spec, hchk⟩ := uniformBlockChecked_of_declUniformRunJ u h
  exact declUniformBlockChecked_rulesJW_noThm u hE hchk

/-- **Theorem-blind uniform inductive block soundness (`rulesJND`, `Rules.RedND`)**. -/
theorem declUniformRunJ_rulesJND
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : DeclUniformRunJ (rulesJND (md := md)) Ix.Kernel.Rules.RedND env block nP env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp :=
  declUniformRunJ_rulesJ u hT hE (h.mapJW rulesJND_to_rulesJ_W)

/-- **Theorem-blind uniform inductive block soundness (`rulesJND`, `Rules.RedND`, `ThmValOk`-free)**. -/
theorem declUniformRunJ_rulesJND_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : DeclUniformRunJ (rulesJND (md := md)) Ix.Kernel.Rules.RedND env block nP env₂) :
    EtaFamiliesClosed env₂ ∧ Nonempty (EnvModelU V μ env₂) :=
  declUniformRunJ_rulesJ_noThm u hE (h.mapJW rulesJND_to_rulesJ_W)

/-- **Fueled verified uniform inductive block soundness (`runJ .verified F`)**. -/
theorem declUniformRunJ_runJ
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode} {F : Nat}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : DeclUniformRunJ (runJ (md := md) .verified F)
      (fun env d e w => Ix.Kernel.whnf .verified env F d e = .ok w) env block nP env₂) :
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp :=
  declUniformRunJ_rulesJ u hT hE (h.mapJW (runJ_to_rulesJ_W F))

/-- **Fueled verified uniform inductive block soundness (`runJ .verified F`, `ThmValOk`-free)**. -/
theorem declUniformRunJ_runJ_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode} {F : Nat}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (h : DeclUniformRunJ (runJ (md := md) .verified F)
      (fun env d e w => Ix.Kernel.whnf .verified env F d e = .ok w) env block nP env₂) :
    EtaFamiliesClosed env₂ ∧ Nonempty (EnvModelU V μ env₂) :=
  declUniformRunJ_rulesJ_noThm u hE (h.mapJW (runJ_to_rulesJ_W F))

end Ix.Kernel.Model.Uniform
