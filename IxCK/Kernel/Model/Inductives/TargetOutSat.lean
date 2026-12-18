module

import IxCK.Kernel.Verify.Leaves
public import IxCK.Kernel.Model.Inductives.TargetClass
public import IxCK.Kernel.Model.Inductives.TargetRuleData
import IxCK.Kernel.Model.Inductives.ContN2
import IxCK.Kernel.Model.Inductives.BlockRecTyping
import IxCK.Kernel.Model.Inductives.BlockRecMem
import IxCK.Kernel.Model.Inductives.ContLeaf
import IxCK.Kernel.Model.Inductives.StructFrameKit
import IxCK.Kernel.Model.Inductives.StructRecKit
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.InferLeaves
import IxCK.Kernel.Verify.InferLemmas
import IxCK.Kernel.Verify.Denote.IndFrame
import IxCK.Kernel.Verify.Inductives.NestScope
import IxCK.Kernel.Verify.Cached.Erase
import IxCK.Kernel.Verify.BridgeWfImp

public section

/-!
# An outside class's reading at the rule prefix

At a recursor whose major is an outside container `I.{us} D⃗`, the rule
rows of the class (`tgtOutDec_core`, `TargetOutRow.lean`) read the
container's parameters `D⃗` at the rule prefix and need them to SATISFY
the container's parameter telescope at the key frame.  Both come from
the check's own run:

* the scoping of `D⃗` — the major type's first `nPc` arguments, whose
  free variables are the recursor type's first `nP` openers
  (`TargetTyEntry.outside_of`);
* the typing (`TargetTyEntry.pinTys_of`): the
  instantiation `I.{us} D⃗` INFERS at the rule prefix `rP`, whose
  context is the recursor type's first `rP` binder readings
  (`blockRulePdomsAV`).  `infer_sound` grades its reading under that
  context, and a graded instance of a recorded member reads its
  parameters in the member's parameter telescope (`keyParamsFit`).

`tgtOutSat` packages the class reading premises of `tgtOutDec_core`
(`hul`, `hds`, `hdsa`, `hlenP`) and its satisfaction premise `hsat` at
every prefix spine fitting the rule's prefix domains — the only spines
the graph producer's rule rows quantify over.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantInfo ConstantVal FEnv BlockShape TargetMajor RecShape
  CheckMode)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

omit [SetTheory V] in
/-- An application's argument is scoped wherever the application is. -/
theorem wscoped_of_getAppArgs : ∀ {e : (Expr md)} {d : Nat}, Expr.WScoped d e →
    ∀ x ∈ e.getAppArgs, Expr.WScoped d x
  | .app f a, d, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    simp only [Expr.WScoped] at h
    rcases hx with hx | rfl
    · exact wscoped_of_getAppArgs h.1 x hx
    · exact h.2
  | .bvar _, _, _, _, hx | .fvar _ _, _, _, _, hx | .sort _, _, _, _, hx
  | .const _ _, _, _, _, hx | .lam _ _ _, _, _, _, hx | .forallE _ _ _, _, _, _, hx
  | .letE _ _ _ _, _, _, _, hx | .lit _, _, _, _, hx | .proj _ _ _, _, _, _, hx => by
    simp [Expr.getAppArgs] at hx

end Ix.Kernel.Model
