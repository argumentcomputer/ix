module

import IxCK.Kernel.Verify.Inductives.RecStage
public import IxCK.Kernel.Model.Inductives.BlockStageCtors
public import IxCK.Kernel.Model.Inductives.TargetIhData
import IxCK.Kernel.Model.Inductives.TargetCallCore
import IxCK.Kernel.Model.NatEqs
public import IxCK.Kernel.Model.Inductives.BlockRecTyShapeRun
import IxCK.Kernel.Model.Inductives.TargetResidue
import IxCK.Kernel.Model.Inductives.TargetFrame
import IxCK.Kernel.Model.Inductives.BlockRecData
import IxCK.Kernel.Model.Inductives.BlockRecPreHpre
import IxCK.Kernel.Model.Inductives.StructFrameKit
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Model.Inductives.TargetCallKit
import IxCK.Kernel.Model.Inductives.BlockRecRule
import IxCK.Kernel.Semantics.Kit

public section

/-!
# A target call's target at the CARRIER

`tgtCall_coreFitG` at the valuation that gives every member hole its
member constant's own value: the holes lie in their formers' types (the
constants inhabit their stored types, `EnvModelM.mem_type`), and the
called field lies in its member-abstracted type's reading because at
that valuation the abstraction IS the concrete term (`targetAbs_read`)
and the frame's fields fit their concrete readings.  The call target's
index readings then fit the callee's member's index telescope and the
applied field lies in the member's former applied to the parameters and
them — a MAJOR of the callee's class, which is what the graph kit's `ih`
rows read.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Name Level ConstantVal ConstantInfo FEnv BlockParts TargetMajor)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

section MemberHoles

variable {envC : (Env md)} {mpC : EnvModelM V μ envC} {d : BlockData md V} {pp : (BlockParts md)}
  {cvTas : List (ConstantVal md)}

/-- **The member constants' own values lie in their formers' types**
(`EnvModelM.mem_type`): the holes' values `hv`, when they are the
members' own values. -/
theorem memberHoles_ty (hmr : BlockMembersRun mpC.base2 d pp.toBlockShape cvTas)
    (ψ : LevelParam → Nat) (ρ : Nat → V) {hv : List V}
    (hvget : ∀ t, t < cvTas.length →
      hv.getD t pt = interp V ρ (mpC.base2.acval (d.memberName t) ψ)) :
    ∀ t, t < cvTas.length → ∃ T : AnnotTerm,
      denoteMeta mpC.base2.acval envC ψ 0 (cvTas.getD t default).type = some T ∧
      hv.getD t pt ∈ˢ interp V ρ T := by
  intro t ht
  obtain ⟨cv, hcv⟩ : ∃ cv, cvTas[t]? = some cv := ⟨_, List.getElem?_eq_getElem ht⟩
  obtain ⟨hname, -, ⟨caps, hfind⟩, -, -, hFD⟩ := hmr.2.2.2.1 t cv hcv
  have hgc : cvTas.getD t default = cv := by rw [List.getD_eq_getElem?_getD, hcv]; rfl
  rw [hgc, hvget t ht]
  refine ⟨_, hFD.read ψ, ?_⟩
  have hm := mpC.mem_type (.indInfo cv caps) (List.mem_of_find?_eq_some hfind) ψ _
    (hFD.read ψ) ρ
  rw [hname]
  exact hm

/-- **The member constants: found, at the block's levels, valued by
`hvC`** — `targetAbs_read`'s name premise at the members' own values. -/
theorem memberHoles_names (hN : BlockNamesOk (V := V) d cvTas)
    (hmr : BlockMembersRun mpC.base2 d pp.toBlockShape cvTas)
    (ψ : LevelParam → Nat) (ρ : Nat → V) {hvC : Nat → V}
    (hvget : ∀ t, t < cvTas.length → hvC t = interp V ρ (mpC.base2.acval (d.memberName t) ψ)) :
    ∀ (n : Key md) (t : Nat),
      pp.toBlockShape.memberNames.findIdx? (· == n) = some t →
      t < (cvTas.map (·.type)).length ∧ ∃ ci : (ConstantInfo md), envC.find? n = some ci ∧
        (pp.toBlockShape.lps.map Level.param).length = ci.toConstantVal.levelParams.length ∧
        ∀ σ : Nat → V, interp V σ (mpC.base2.acval n
          (Level.substFn ψ ci.toConstantVal.levelParams (pp.toBlockShape.lps.map Level.param)))
          = hvC t := by
  intro n t hft
  obtain ⟨htl, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hft
  have hmn : pp.toBlockShape.memberNames[t] = n := by simpa using hbeq
  have htl' : t < pp.toBlockShape.members.length := by
    simpa [Ix.Kernel.BlockShape.memberNames] using htl
  have htc : t < cvTas.length := by rw [hN.2.2, hmr.2.1]; exact htl'
  obtain ⟨cv, hcv⟩ : ∃ cv, cvTas[t]? = some cv := ⟨_, List.getElem?_eq_getElem htc⟩
  obtain ⟨hname, hlps, ⟨caps, hfind⟩, -, -, -⟩ := hmr.2.2.2.1 t cv hcv
  obtain ⟨hnameMs, -⟩ := hmr.2.2.2.2.1 t _ (List.getElem?_eq_getElem htl')
  have hn : n = cv.name := by
    rw [← hmn, ← hname, hnameMs]
    simp [Ix.Kernel.BlockShape.memberNames]
  subst hn
  refine ⟨by simpa using htc, .indInfo cv caps, hfind,
    by show _ = cv.levelParams.length; rw [hlps]; simp, fun σ => ?_⟩
  show interp V σ (mpC.base2.acval cv.name (Level.substFn ψ cv.levelParams
    (pp.toBlockShape.lps.map Level.param))) = _
  rw [hlps, Level.substFn_param_self, ← hname, hvget t htc]
  exact acval_interp_closedC mpC.base2 _ ψ σ ρ

end MemberHoles

end Ix.Kernel.Model
