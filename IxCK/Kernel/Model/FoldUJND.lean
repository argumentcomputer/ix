module

public import IxCK.Kernel.Model.FoldUJ
public import IxCK.Kernel.Model.PartitionCoherenceBase
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJMap

public section

/-!
# The uniform-route fold over the theorem-blind package

A stream of records over `rulesJND` whose inductive kind is the uniform installer's
route maps covariantly into one over `rulesJ` (`rulesJND_to_rulesJ`), so it keeps
`EnvModelUT` by `foldRulesU`: the uniform installer's model step is needed at `rulesJ`
only.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Declaration JudgementsHom rulesJND_to_rulesJ)

variable {md : Mode} {J₁ J₂ : Judgements md}

/-- **A declaration record over the uniform route along a package morphism.** -/
theorem DeclRunJ.mapJ_blockRoute (hH : JudgementsHom J₁ J₂) {env env₂ : Env md}
    {d : Declaration md} (h : DeclRunJ J₁ (BlockRouteJ J₁ env) env d env₂) :
    DeclRunJ J₂ (BlockRouteJ J₂ env) env d env₂ := by
  cases d with
  | defnDecl _ _ _ => exact h.mapJ hH
  | thmDecl _ _ => exact h.mapJ hH
  | opaqueDecl _ _ => exact h.mapJ hH
  | axiomDecl _ => exact h.mapJ hH
  | basisDecl _ => exact h
  | quotDecl k _ => cases k <;> exact h
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    cases hpin : Ix.Kernel.basisPinHit block with
    | some kind => rw [hpin] at h; exact h
    | none => rw [hpin] at h; exact h.mapJ hH

/-- **A stream of records over the uniform route along a package morphism.** -/
theorem DeclsRunJ.mapJ_blockRoute (hH : JudgementsHom J₁ J₂) {env env' : Env md}
    {ds : List (Declaration md)} (h : DeclsRunJ J₁ (BlockRouteJ J₁) env ds env') :
    DeclsRunJ J₂ (BlockRouteJ J₂) env ds env' := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.mapJ_blockRoute hH) ih

end Ix.Kernel.Semantics

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (CheckMode Env Declaration rulesJND_to_rulesJ)

universe w

variable {md : Mode} {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **The uniform-route fold over `rulesJND`**: `foldRulesU` after the covariant map
into `rulesJ`. -/
theorem foldRulesUND (hblock : BlockStepJ V μ (rulesJ (md := md)))
    {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJND (BlockRouteJ rulesJND) env ds env')
    (h0 : EnvModelUT V μ env) : EnvModelUT V μ env' :=
  foldRulesU hblock (h.mapJ_blockRoute rulesJND_to_rulesJ) h0

/-- **The uniform-route step over `rulesJND`.** -/
theorem declStep_preservesUT_rulesJND (hblock : BlockStepJ V μ (rulesJ (md := md)))
    {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ rulesJND (BlockRouteJ rulesJND env) env d env₂)
    (h0 : EnvModelUT V μ env) : EnvModelUT V μ env₂ :=
  foldRulesUND hblock (.cons h .nil) h0

end Ix.Kernel.Model
