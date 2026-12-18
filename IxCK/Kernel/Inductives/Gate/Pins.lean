module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate G1: every content field of the block's records is Lean's

An Ixon inductive block stores counts and flags beside its terms (`IxCK/Ixon/Types.lean`:
`Inductive`, `Constructor`, `Recursor`, `RecursorRule`). Each is a field of the declaration
Lean generates: `inductive_val` (IC:372-373), `constructor_val` (IC:506-515) and
`recursor_val` (IC:815-817, restored for nested blocks at IC:1284-1287). This check pins
each to the value Lean computes, so that an accepted record says what Lean's declaration
says.

**What it rejects.**
* Inductive records: a level count other than the block's; a parameter count other than
  the declared `nP`; an index count other than Lean's `m_nindices` (IC:263-284).
* Constructor records: a level count other than the block's; `cidx` other than its position
  (IC:502-516); a parameter count other than `nP`; a field count other than the constructor
  type's syntactic binder count minus `nP` (IC:506-513).
* Recursor records, recursor `j` at class `j` (G7): a level count other than the block's
  plus one for a large eliminator (IC:727-733, G5's verdict); parameters other than `nP`;
  indices other than class `j`'s (IC:816); motives other than members plus auxiliary types,
  minor premises other than the constructors of all of them (IC:798-799, IC:816); a K flag
  other than Lean's `m_K_target` (IC:594-616, IC:817; the same flag for every recursor,
  auxiliary ones included, IC:1287); a rule count other than class `j`'s constructor count,
  or a rule whose field count is not its constructor's (IC:788).
* Any record marked unsafe is declined: Lean checks an unsafe block in its unsafe mode,
  which IxCK does not support.

**Correspondence.** IxCK's reader numbers level parameters positionally, so a record's
level count is the length of Lean's level parameter list. Lean's index counts and K flag
come from reduction and inference, which the installer runs; they are inputs here
(`BlockFacts`). The field counts of an auxiliary class are those of its container's
constructors, whose instantiation keeps every binder (`AuxType.ctorFields`, G3).

**Circuit twin.** Constant work per record and per rule: `O(#records + #rules)` comparisons
of small numbers.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- The content fields of an Ixon `Inductive` record. -/
structure IndRecord where
  isUnsafe : Bool
  lvls : Nat
  params : Nat
  indices : Nat
  deriving Repr, Inhabited, DecidableEq

/-- The content fields of an Ixon `Constructor` record, with its declared type. -/
structure CtorRecord (md : Mode) where
  isUnsafe : Bool
  lvls : Nat
  cidx : Nat
  params : Nat
  fields : Nat
  type : Expr md
  deriving Repr, Inhabited

/-- The content fields of an Ixon `Recursor` record and its rules' field counts. -/
structure RecRecord where
  isUnsafe : Bool
  k : Bool
  lvls : Nat
  params : Nat
  indices : Nat
  motives : Nat
  minors : Nat
  ruleFields : List Nat
  deriving Repr, Inhabited, DecidableEq

/-- What Lean computes for the block, supplied by the installer:
* `nP`, `nLvls`: the declared parameter count and the block's level count (its first
  inductive record's);
* `memberIdx`: Lean's index count of each member (the `whnf` telescope of its type);
* `auxIdx`: the same for each auxiliary type of G3's list;
* `auxCtorFields`: each auxiliary type's constructors' field counts (`AuxType.ctorFields`);
* `large`: G5's verdict (`!elimOnlyAtZero`);
* `k`: `kTarget`. -/
structure BlockFacts where
  nP : Nat
  nLvls : Nat
  memberIdx : List Nat
  auxIdx : List Nat
  auxCtorFields : List (List Nat)
  large : Bool
  k : Bool
  deriving Repr, Inhabited, DecidableEq

/-- The inductive records, member `i` against Lean's index count `idx[i]`. -/
def indPins (f : BlockFacts) : List IndRecord → List Nat → Verdict
  | [], [] => .ok
  | r :: rs, i :: is =>
    if r.isUnsafe then .decline "unsafe inductive declaration"
    else if r.lvls != f.nLvls then .reject "inductive record: level count differs from the block's"
    else if r.params != f.nP then .reject "inductive record: parameter count differs from the block's"
    else if r.indices != i then .reject "inductive record: index count differs from Lean's"
    else indPins f rs is
  | _, _ => .decline "index counts do not line up with the inductive records"

/-- One member's constructor records, from position `j`. -/
def ctorPins (f : BlockFacts) : Nat → List (CtorRecord md) → Verdict
  | _, [] => .ok
  | j, c :: cs =>
    if c.isUnsafe then .decline "unsafe inductive declaration"
    else if c.lvls != f.nLvls then .reject "constructor record: level count differs from the block's"
    else if c.cidx != j then .reject "constructor record: index differs from its position"
    else if c.params != f.nP then .reject "constructor record: parameter count differs from the block's"
    else if c.fields + f.nP != piCount c.type then
      .reject "constructor record: field count differs from its type's"
    else ctorPins f (j + 1) cs

/-- Every member's constructor records. -/
def ctorsPins (f : BlockFacts) : List (List (CtorRecord md)) → Verdict
  | [] => .ok
  | cs :: css => (ctorPins f 0 cs).andThen (ctorsPins f css)

/-- The field counts of a member's constructors (Lean's `nfields`). -/
def ctorFieldsOf (nP : Nat) : List (CtorRecord md) → List Nat
  | [] => []
  | c :: cs => (piCount c.type - nP) :: ctorFieldsOf nP cs

/-- The index count and constructor field counts of every class, members first. -/
def classShapes (f : BlockFacts) (ctors : List (List (CtorRecord md))) : List (Nat × List Nat) :=
  (f.memberIdx.zip (ctors.map (ctorFieldsOf f.nP))) ++ f.auxIdx.zip f.auxCtorFields

/-- The total constructor count over the classes. -/
def totalCtors : List (Nat × List Nat) → Nat
  | [] => 0
  | (_, cs) :: rest => cs.length + totalCtors rest

/-- The recursor records, recursor `j` against class `j`'s shape. -/
def recPins (f : BlockFacts) (nClasses nMinors : Nat) :
    List RecRecord → List (Nat × List Nat) → Verdict
  | [], [] => .ok
  | r :: rs, (idx, fields) :: cls =>
    if r.isUnsafe then .decline "unsafe inductive declaration"
    else if r.lvls != f.nLvls + (if f.large then 1 else 0) then
      .reject "recursor record: level count is not Lean's elimination level"
    else if r.params != f.nP then .reject "recursor record: parameter count differs from the block's"
    else if r.indices != idx then .reject "recursor record: index count differs from its class's"
    else if r.motives != nClasses then .reject "recursor record: motive count differs from Lean's"
    else if r.minors != nMinors then .reject "recursor record: minor premise count differs from Lean's"
    else if r.k != f.k then .reject "recursor record: K flag differs from Lean's"
    else if r.ruleFields != fields then
      .reject "recursor record: rules do not match its class's constructors"
    else recPins f nClasses nMinors rs cls
  | _, _ => .reject "the block does not carry exactly one recursor per member and auxiliary type"

/-- **G1.** Every record field of the block is Lean's.

* `inds`: the members' inductive records, in stored order;
* `ctors`: each member's constructor records, in stored order;
* `recs`: the recursor records, recursor `j` at class `j`;
* `f`: what Lean computes (`BlockFacts`). -/
def recordPins (f : BlockFacts) (inds : List IndRecord) (ctors : List (List (CtorRecord md)))
    (recs : List RecRecord) : Verdict :=
  let shapes := classShapes f ctors
  if ctors.length != inds.length || f.auxIdx.length != f.auxCtorFields.length then
    .decline "block facts do not line up with the records"
  else
    (indPins f inds f.memberIdx).andThen <|
    (ctorsPins f ctors).andThen <|
    recPins f shapes.length (totalCtors shapes) recs shapes

end Ix.Kernel.Inductives.Gate

namespace Ix.Kernel

/-- **A block's stored record fields**, as the front end read them: the
inductive records in member order, each member's constructor records in
order, the recursor records in the block's order.  G1 compares each with
Lean's value. -/
structure BlockRecords (md : Mode) where
  inds : List Inductives.Gate.IndRecord
  ctors : List (List (Inductives.Gate.CtorRecord md))
  recs : List Inductives.Gate.RecRecord
  deriving Inhabited

end Ix.Kernel
