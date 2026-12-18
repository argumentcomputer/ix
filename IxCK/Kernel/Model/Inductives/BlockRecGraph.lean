module

public import IxCK.Kernel.Model.Inductives.BlockRep
public import IxCK.Kernel.SetModel.UnionRec

public section

/-!
# The recursor model's graph data

The pieces the recursor's graph construction is stated over, at any
classes (a member of the block or an outside major's container
instantiation):
* `blockStoredFitRel`: the block's stored fit, as the fit relation the
  construction is parameterised by;
* `graphDecG`: a decoding of a tagged element into its class, constructor
  and fields, which fit that constructor;
* `graphPredG` (`mem_graphPredG`): a decoding's predecessors, the majors
  among the targets of the rule's guarded calls;
* `blockGraphStep`: the rule's residue at the decoding's fields and the
  `ih` values a graph supplies.

The producer that consumes them is `graphRecPre_coreR`
(`ClassRecKit.lean`).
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
open Ix.Kernel (CheckMode Env Expr Name Level ConstantVal ConstantInfo)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-! ## 1. The kit's data at a block -/

section Data

/-- **The fit of a decoding, as a parameter**: the kit is
stated over a relation `fit xs c i j fs` — "the fields `fs` fit class
`c`'s constructor `j` at the index tuple `i`, at the prefix spine
`xs`, at the CARRIER".  The block's own instance is the STORED fit
(`blockStoredFitRel`) — at the carrier the hole fit is the stored fit
(`BlockModelAt.carrier`); the target check's is the lfp clause's HOLE
fit (`Target*`). -/
@[expose] def blockStoredFitRel (d : (BlockData md) V) (ψ : LevelParam → Nat) (ρ : Nat → V)
    (mem : Nat → Nat) (xs : List V) (c : Nat) (i : V) (j : Nat) (fs : List V) : Prop :=
  d.StoredFit ψ (consList (xs.take d.nP) ρ) i (mem c) j fs

/-- **A decoding at the prefix spine `xs`, over ANY classes**: class
`c`'s index sets `Is xs c` and injections `injX c`
are parameters, so a class may be a member of the block or a
container's instantiation (an outside major).  `u` is class `e.1`'s
tagged element built by constructor `e.2.1` from the fields `e.2.2`,
which `fit` that constructor. -/
@[expose] def graphDecG (Is : List V → Nat → V) (injX : Nat → Nat → List V → V)
    (nCt : Nat → Nat) (K : Nat) (fit : List V → Nat → V → Nat → List V → Prop) (xs : List V)
    (u : V) (e : Nat × Nat × List V) : Prop :=
  e.1 < K ∧ e.2.1 < nCt e.1 ∧ ∃ i, i ∈ˢ Is xs e.1 ∧
    fit xs e.1 i e.2.1 e.2.2 ∧ u = tagged e.1 i (injX e.1 e.2.1 e.2.2)

/-- **A decoding's predecessors, over ANY classes**: the majors among
the targets the rule's guarded calls name at its fields. -/
@[expose] noncomputable def graphPredG (Is Cr : List V → Nat → V) (K : Nat)
    (call : List V → Nat → Nat → List V → V → Prop) (xs : List V) (e : Nat × Nat × List V) :
    V :=
  sep (unionSet K (Is xs) (Cr xs)) (call xs e.1 e.2.1 e.2.2)

theorem mem_graphPredG {Is Cr : List V → Nat → V} {K : Nat}
    {call : List V → Nat → Nat → List V → V → Prop} {xs : List V} {e : Nat × Nat × List V}
    {v : V} :
    v ∈ˢ graphPredG Is Cr K call xs e ↔
      v ∈ˢ unionSet K (Is xs) (Cr xs) ∧ call xs e.1 e.2.1 e.2.2 v :=
  mem_sep

/-- **The step**: the rule's residue at the decoding's fields and the
`ih` values the graph `g` supplies. -/
@[expose] noncomputable def blockGraphStep (ρ : Nat → V) (Rb0 : Nat → Nat → AnnotTerm)
    (ihv : List V → Nat → Nat → List V → V → List V) (xs : List V) (e : Nat × Nat × List V)
    (g : V) : V :=
  interp V (consList (ihv xs e.1 e.2.1 e.2.2 g) (consList (xs ++ e.2.2) ρ)) (Rb0 e.1 e.2.1)


end Data

end Ix.Kernel.Model
