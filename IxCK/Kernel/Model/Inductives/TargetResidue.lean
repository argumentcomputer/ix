module

public import IxCK.Kernel.Model.Annot.LpDefF
import IxCK.Kernel.Model.Inductives.BlockRuleRun
public import IxCK.Kernel.Model.Inductives.TargetIhData
import IxCK.Kernel.Model.Inductives.BlockRuleFit
import IxCK.Kernel.Model.Inductives.BlockRecPreRun
import IxCK.Kernel.Model.Inductives.BlockRecPreHpre
import IxCK.Kernel.Model.Inductives.BlockRuleParams
import IxCK.Kernel.Model.Inductives.BlockRecPreRun

public section

/-!
# The seam's residue conjunct over the target check

`BlockRuleDataB`'s fourth conjunct (`BlockRecData.lean`): the rule's
λ-tower core, read at the fired frame, against the residue at the `ih`
values.  Here it is proved at the TARGET check's
rule data — `ihs := tgtIhsAV`, `Rb0 := tgtRbAV` (`TargetRuleData.lean`)
— from `targetRuleBodyEq_run` (`TargetFrame.lean`) at the `(j, i)`-th
rule run.

The stage record `h` and the target run `R` (with `rs = tgtRs out`) are
taken together: the frame's prefix and field readings, the recursor
types' facts and the callees' leaves are the stage record's kind-free
inversions.  Nothing here reads a field kind.

What crosses:
* the call's `ih` value — the tgt `ih` term `L.inst (bvar (B + K-1-c))`
  at the chain frame is `L` at the callee's chain value (`interp_inst`,
  `chainFrame_apply`), and `L` is bound below `B + 1`
  (`targetRuleBodyEq_run`'s second conclusion), so the chain below the
  frame is invisible;
* the residue's reading IS `tgtRbAV` (the pinning's `tgtAbs`);
* the callee's leaf is typed at its recursor type (`blockRecAV_facts` at
  the family's regime `hpre`).
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal ConstantInfo CheckMode FEnv BlockShape BlockParts
  TargetMajor RecShape)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- The recomputed width `tgtB` at a stored rule. -/
theorem tgtB_at {p : (BlockShape md)} {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : (tgtRs out)[j]? = some r)
    {i : Nat} {cA : (ConstantVal md) × Nat} (hcA : r.2.2.2[i]? = some cA) :
    tgtB p out j i = p.rulePrefixAt j + cA.2 := by
  rw [tgtB, tgtCtorOf_at hr hcA]; rfl

/-! ## `heqP`'s target rows: the level footprint -/

section Params

variable {ps : List LevelParam}

omit [SetTheory V] in
/-- A spine's arguments carry its footprint. -/
theorem lpDefF_mkAppN_args :
    ∀ (as : List (Expr md)) {f : (Expr md)}, lpDefF ps (Expr.mkAppN f as) = true →
      lpDefF ps f = true ∧ ∀ a ∈ as, lpDefF ps a = true
  | [], f, h => ⟨h, fun a ha => nomatch ha⟩
  | a :: as, f, h => by
    obtain ⟨h1, h2⟩ := lpDefF_mkAppN_args as (f := Expr.app f a) h
    simp only [lpDefF, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.2
    · exact h2 x hx

end Params

end Ix.Kernel.Model
