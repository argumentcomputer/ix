module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate: structure eta and unit-likeness gated on Lean's raw `is_rec`

Mirrors `add_inductive_fn::is_rec` (IC:307-329), stored on every member's
`inductive_val` (IC:361, IC:372-373), and `is_non_rec_structure` (IC:27-33), which gates
structure eta (`try_eta_struct_core`, TC:896), unit-like equality (`is_def_eq_unit_like`,
TC:1159-1170) and the structure-eta rescue of ι-reduction (`to_cnstr_when_structure`,
`inductive.h:65`).

**What it restricts.** `is_rec` is a syntactic `find`: true when the domain of some `∀`
binder of the syntactic telescope of some constructor (parameters included) contains a
constant of the block, with no reduction. A member may have eta or be unit-like only when it
has one constructor, no index and the block is not `is_rec`; unit-likeness further needs
that constructor to have no field. So `mk : (fun _ : Type => Nat) S → S` makes `S`
recursive and withholds eta from it, even though the domain reduces to `Nat`.

**Correspondence.**
* Nested blocks: Lean computes `is_rec` on the auxiliary declaration, whose constructor
  domains mention an auxiliary type where the input mentions a nested occurrence `I Ds`.
  A nested occurrence always mentions a member in `Ds` (IC:1039-1051), so a domain mentions
  a member or an auxiliary type there exactly when it mentions a member here; and when the
  auxiliary list is not empty, some member domain holds a nested occurrence, so `is_rec` is
  already true from the members. Reading the members' declared types is therefore exact.
* The index count is Lean's `m_nindices` (IC:263-284, a `whnf` telescope), which the
  installer computes; the field count is the constructor's syntactic binder count minus
  `nP` (IC:506-513).

**Circuit twin.** One pass over the `∀` domains of every declared constructor type with a
membership test against the `k` member keys: linear in the size of the declared types
times `k`.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- Does the domain of some binder of the syntactic `∀` telescope of `t` mention a member? -/
def piDomsMention (names : List (Key md)) : Expr md → Bool
  | .forallE d b _ => occConst names d || piDomsMention names b
  | _ => false

/-- **Lean's `is_rec`** over the block's declared constructor types (IC:307-329). -/
def rawIsRec (names : List (Key md)) : List (Expr md) → Bool
  | [] => false
  | t :: ts => piDomsMention names t || rawIsRec names ts

/-- **`is_non_rec_structure`** (IC:27-33) of one member: one constructor, no index, and the
block not `is_rec`. Structure eta is allowed exactly when this holds. -/
def nonRecStructure (isRec : Bool) (nCtors nIndices : Nat) : Bool :=
  nCtors == 1 && nIndices == 0 && !isRec

/-- Unit-likeness (TC:1159-1170): `nonRecStructure` and the one constructor has no field. -/
def unitLike (isRec : Bool) (nCtors nIndices nFields : Nat) : Bool :=
  nonRecStructure isRec nCtors nIndices && nFields == 0

end Ix.Kernel.Inductives.Gate
