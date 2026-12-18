module

public import IxCK.Kernel.Model.Annot.Laws
public import IxCK.Kernel.Model.Annot.BlockLfp
public import IxCK.Kernel.Semantics.Inductives.FieldsEqOn
public import IxCK.Kernel.Inductives.PosDefs

public section

/-!
# The recorded lfp clauses' facts

The environment model (`EnvModelM`, `Model/Annot/EnvModelM.lean`) records
the least-fixed-point clauses of the inductive blocks installed by the
uniform block install: a ghost list `lfpBlocks` of block data (`LfpDatum`,
`Model/Annot/BlockLfp.lean`) and, for each, its lfp clause (`LfpClause`)
together with the three facts stated here, which let every later extension
carry the clause:

* `LfpStored`: the block's members are stored inductive formers and its
  constructors stored constructors;
* `LfpReads`: each member's stored type reads as the Π-tower over its own
  parameters and indices, ending in the block's sort;
* `LfpCtorReads`: each constructor's canonical abstraction (every whole member
  application abstracted, at the canonical parameters) reads as a Π-tower
  over the clause's fields with holes, ending in its member's hole.

Every extension of the environment that keeps the stored formers and
constructors, their leaves and the readings of their types keeps the
records (`EnvModelM.lfp_ok_transport`).
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal IndCaps)

universe w

variable {md : Mode}

/-- **A recorded block is stored**: its members are stored inductive formers
and its constructors stored constructors.  This is what lets every extension
transport the clause, whose `leaf` and `ctor` read the leaf valuation at
those keys (an extension never re-reads a stored key). -/
@[expose] def LfpStored {V : Type w} [SetTheory V] (env : Env md) (D : LfpDatum md V) : Prop :=
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps)) ∧
  ∀ c, c < D.N → ∀ j, j < D.nctors c →
    ∃ cv nP nF, env.find? (D.ctorName c j) = some (.ctorInfo cv nP nF)

/-- **A recorded block's formers read as its hole telescopes**: member `mm`'s
stored type reads, at every level assignment, as the Π-tower over its own
parameters and indices (the binders of its hole value, `LfpDatum.holeVal`)
ending in the block's sort, every binder in the graph regime.  This makes a
container's frame hole (the hole value at the container's instantiation)
inhabit the container's type, and a group-mate's former agree with its hole
value applied to the frame's parameters. -/
@[expose] def LfpReads {V : Type w} [SetTheory V]
    (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md) (D : LfpDatum md V) :
    Prop :=
  ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    ∀ ψ : LevelParam → Nat, ∃ ab : List (Nat × Nat × AnnotTerm),
      denoteMeta acval env ψ 0 cv.type = some (mkPisAV ab (.sort (D.w ψ))) ∧
      ab.map (·.2.2) = D.pars mm ψ ++ D.ids mm ψ ∧ ∀ d ∈ ab, d.2.1 ≠ 0

/-! ### The recorded constructor readings

A container frame (`nestCtors`) walks a stored constructor type with its
group's whole applications replaced by the frame's holes before its
parameters are instantiated: the canonical abstraction (`nestCanonCrest`:
parameter `i` the variable `i`, member `m`'s whole application the variable
`nP + m`, every annotation `Sort 0`), then the key's parameters and the
frame's holes put in.  The record reads the canonical abstraction at the
block's own levels as the Π-tower over the clause's fields with holes; the
container substitution law turns that reading into the frame's. -/

/-- The canonical parameter variables `0 ..< nP` (the walk's `nestPhs`). -/
@[expose] def canonParams (nP : Nat) : List (Expr md) := Ix.Kernel.nestPhs nP

/-- **A term the records read off a stored type**: its canonical abstraction
(`nestCanonCrest`), or its instantiation at the canonical parameters (a
member hole's type). -/
@[expose] def CanonOf (ty A : Expr md) : Prop :=
  (∃ names us n, Ix.Kernel.nestCanonCrest names us n ty = some A) ∨
    ∃ n, Ix.Kernel.instPisWith (canonParams n) ty = some A

/-- **A recorded block's constructors read as their hole telescopes**:
member `c`'s constructor `j` is stored, closed, at the members' level
parameters; its canonical abstraction (every whole member application
abstracted, at the canonical parameters) mentions no member constant, and
reads, at depth `nP + k` and every level assignment, as a Π-tower ending in
member `c`'s hole applied to the result index readings, whose fields read
like the clause's fields with holes at every frame satisfying the hole
context (the parameters, then each member's hole type: its former at the
canonical parameters, `Tys`).  The stored type is the declared one; the
fields with holes are the positivity walk's normal form's, which reads like
it there.

**The constructor's parameters are the block's.**  The stored type reads, at
every level assignment, as a Π-tower whose first `nPc` binders are satisfied
wherever the block's parameter telescope is.  This is the install's
constructor check (the constructor's parameter domains are definitionally the
former's), as it is the official kernel's (`check_constructors`,
`inductive.cpp`).  An outside class's rule certificates read it: the
instantiated constructor's field domains are graded because the parameters'
readings fit the constructor's own parameter binders. -/
@[expose] def LfpCtorReads {V : Type w} [SetTheory V]
    (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md) (D : LfpDatum md V) :
    Prop :=
  D.names.length = D.k ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF) ∧
    cv.type.hasFvar = false ∧
    (∀ mm, mm < D.k → ∃ cvm caps, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
      cvm.levelParams = cv.levelParams) ∧
    (∀ (ψ : LevelParam → Nat) (dsC : List (Nat × Nat × AnnotTerm)) (bodyC : AnnotTerm),
      denoteMeta acval env ψ 0 cv.type = some (mkPisAV dsC bodyC) → nPc ≤ dsC.length →
      ∀ ρ : Nat → V, Sat V (D.params ψ).reverse ρ →
        Sat V ((dsC.take nPc).map (·.2.2)).reverse ρ) ∧
    ∃ A, Ix.Kernel.nestCanonCrest D.names (cv.levelParams.map .param) nPc cv.type = some A ∧
      A.nestOcc D.names 0 0 = false ∧
      ∀ ψ : LevelParam → Nat, (D.params ψ).length = nPc ∧ (D.fields ψ c j).length = nF ∧
        ∃ (ab : List (Nat × Nat × AnnotTerm)) (Tys : List AnnotTerm),
          denoteMeta acval env ψ (nPc + D.k) A
            = some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (nF + (D.k - 1 - c)))
                (D.resIdx ψ c j))) ∧
          ab.length = nF ∧ Tys.length = D.k ∧
          (∀ mm, mm < D.k → ∃ cvm caps ty, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
            Ix.Kernel.instPisWith (canonParams nPc) cvm.type = some ty ∧
            denoteMeta acval env ψ (nPc + mm) ty = some (Tys.getD mm default)) ∧
          FieldsEqOn V (D.params ψ ++ Tys).reverse (ab.map (·.2.2)) (D.fields ψ c j)

end Ix.Kernel.Model
