module

public import IxCK.Kernel.Model.Inductives.TargetIhData

public section

/-!
# The hole fit against the stored fit

The lfp clause's HOLE fit (`blockHoleFitRel`) is the stored fit at the
carrier: the representation's `carrier` (the override law at the least
tuple).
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

/-! ## The hole fit against the stored fit -/

section Fit

variable {env : (Env md)} {mo : EnvModel V env} {names : List (Key md)} {d : BlockData md V}

/-- **The hole fit IS the stored fit** at the carrier, at fitting
parameters and an index tuple of the component (`BlockModelAt.carrier`,
the override law). -/
theorem blockHoleFitRel_iff (hM : BlockModelAt mo names d) {ψ : LevelParam → Nat} {ρ : Nat → V}
    {mem : Nat → Nat} {xs : List V} {c : Nat} {i : V} {j : Nat} {fs : List V}
    (hpar : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hmN : mem c < d.N)
    (hi : i ∈ˢ d.idx ψ (consList (xs.take d.nP) ρ) (mem c)) :
    blockHoleFitRel d ψ ρ mem xs c i j fs ↔ blockStoredFitRel d ψ ρ mem xs c i j fs :=
  hM.carrier ψ _ (d.satOfSpine hpar) (mem c) hmN i hi j fs

end Fit

end Ix.Kernel.Model
