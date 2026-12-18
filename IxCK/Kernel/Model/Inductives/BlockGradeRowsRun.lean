module

import IxCK.Kernel.Model.Rules.InferSoundKit
import IxCK.Kernel.Model.Inductives.BlockLfpHoles
public import IxCK.Kernel.Model.Inductives.BlockRecData
import IxCK.Kernel.Model.Inductives.BlockRuleGrading
import IxCK.Kernel.Model.Inductives.FixKit
import IxCK.Kernel.Verify.Inductives.RecStage

public section

/-!
# Grading the ι rule's constructor readings

Transports of `WellDenotedV` across the rule's lifts (the rule prefix's
non-parameter binders, the `K` chain binders of `chainFrame K a ρ`), and
the gradedness of the constructor's index readings (`blockCtorEs_wdV`)
and of the fired constructor application (`blockRuleMkAV_wdV`), both off
the constructor's stored type (`okTy`, `mem_type`).
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Name Level ConstantVal ConstantInfo)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

variable {envC : (Env md)} {mpC : EnvModelM V μ envC} {p : Ix.Kernel.BlockParts md}
  {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {F : Nat}
  {names : List (Key md)} {d : (BlockData md) V}

/-! ## 1. Transports and the constructor's two graded readings -/

section CtorReadings

/-- **The chain lift, graded**: a form lifted past the `K` chain binders
at the frame's own depth is graded at the chain frame exactly when it
is at the base frame. -/
theorem wellDenotedV_liftN_chainFrame {K : Nat} {a ρ : Nat → V} (ws : List V)
    (e : AnnotTerm) :
    WellDenotedV V (consList ws (chainFrame K a ρ)) (e.liftN K ws.length)
      ↔ WellDenotedV V (consList ws ρ) e := by
  rw [WellDenotedV_liftN, chainFrame,
    shiftE_consList_ih (locals := ws) (ihvals := (List.range K).map a) rfl (by simp)]

end CtorReadings

end Ix.Kernel.Model
