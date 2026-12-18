module

public import IxCK.Kernel.Semantics.DeclJ
public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Rules.Rel
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.Rules.AnnotBridge
import IxCK.Kernel.Verify.BetaGate

public section

/-!
# Packages inside the rules

`JudgeInRules J`: each of the five judgements of the package `J` that a declaration
record mentions is a derivation of the rules, at the same environment and depth. A
step proved over the derivation package then holds over every such `J`, by mapping
the record's judgements into the rules.

The kernel's verified runs are such a package at every fuel (`judgeInRules_runJ`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (CheckMode Env Expr Level)

/-- **A package inside the rules**: the annotations, inferences, conversions, sort
reductions and weak-head reductions of `J` are derivations of the rules. -/
structure JudgeInRules (J : Judgements md) : Prop where
  annot : ∀ {env d e e'}, J.annot env d e e' → Rules.Annot d e e'
  infer : ∀ {env d e t}, J.infer env d e t → Rules.Infer env .full d e t
  defeq : ∀ {env d a b}, J.defeq env d a b → Rules.DefEq env d a b
  sort : ∀ {env d t u}, J.sort env d t u → Rules.Red env d t (.sort u)
  whnf : ∀ {env d e w}, J.whnf env d e w → Rules.Red env d e w

/-- **The verified runs are inside the rules**, at every fuel: the five bridges. -/
theorem judgeInRules_runJ {μ : CheckMode} (hμ : μ.verifiedChecks = true) (F : Nat) :
    JudgeInRules (runJ (md := md) μ F) := by
  obtain rfl := CheckMode.eq_verified hμ
  exact
    { annot := fun h => Rules.annotateCore_bridge h
      infer := fun h => Rules.inferTypeCore_bridge h
      defeq := fun h => Rules.isDefEqCore_bridge h
      sort := fun {env _ _ _} h => Rules.ensureSort_bridge (Rules.bridge env F).2.1 h
      whnf := fun h => Rules.whnf_bridge h }

end Ix.Kernel.Semantics
