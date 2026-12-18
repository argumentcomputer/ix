module

public import IxCK.Kernel.Checker
public import IxCK.Kernel.Inductives.BlockGateLean

@[expose] public section

/-!
# The fold step with the uniform inductive installer

`checkDeclU` checks one declaration against the current environment and,
on success, returns the extended environment.  An inductive block goes to
the uniform installer (`checkBlock`, `IxCK/Kernel/Inductives/BlockTail.lean`),
which takes every block the recogniser reads (`blockParts?`), at any number
of members, nested blocks included; a block it does not read declines
(`checkShapeless`).  Every other declaration, and the pinned basis blocks
and the quotient package, go to `checkDecl` (`IxCK/Kernel/Checker.lean`)
unchanged.  `checkDeclsU` folds it over a list of declarations, starting
from the empty environment.

This entry is separate from `checkDecl`, whose inductive arm runs the
fixpoint and modeled routes; the shipped checker does not call it.  Every
block runs every Lean-faithfulness check (`leanGate`,
`IxCK/Kernel/Inductives/BlockGateLean.lean`); no caller chooses the checks.
Check G1 reads the block's stored record fields, which a declaration does not
carry: they come beside it (`BlockRecords`), and a block without them is
rejected.  As the cached driver does (`Cached.annotDeclStep`), a declaration
that declares an installation anchor (`And`, `Bool.rec`, …) whose type is not
its specification's declines before anything is installed
(`Declaration.anchorMismatch?`).
-/

namespace Ix.Kernel

variable {md : Mode}

variable {m : Type -> Type} [Monad m] [MonadExcept (CheckError md) m]
variable (mode : CheckMode)

/-- **An inductive block the recogniser does not read** (`blockParts? =
none`): its type formers are checked as constants — a reserved name, a
duplicate, a malformed type are Lean's rejects and stay rejects —
and what survives that is a POSITIVE decline, since the installer
takes every block it recognises and there is no other route.  It never
returns an environment. -/
def checkShapeless (ops : CheckerOps md m) (env : Env md) (block : List (ConstantInfo md)) :
    m (Env md) := do
  block.foldlM (fun (_ : Unit) ci => match ci with
    | .indInfo cv _ => discard <| checkConstantVal ops env cv
    | _ => pure ()) ()
  match block.head? with
  | some ci => throw (.notImplemented msg!"inductive block {ci.name}: shape not recognised")
  | none => throw (.notImplemented "inductive block: shape not recognised")

/-- **Check a single declaration with the uniform installer**, extending the
environment on success.  First the anchor check (`Declaration.anchorMismatch?`).
An inductive block: IxCK's declared-shape check (`checkIndShape`), then a
pinned basis block installs its pin (`basisPinHit`), then the declared
parameter count (`indParamsOk`, Lean's own reject), then the recogniser alone
decides: a block it reads is installed by `checkBlock` with its stored records
`recs?`, any other declines (`checkShapeless`).  Every other declaration is
`checkDecl`'s. -/
def checkDeclU (ops : CheckerOps md m) (ev : Evidences md) (env : Env md)
    (d : Declaration md) (recs? : Option (BlockRecords md)) : m (Env md) := do
  if let some k := d.anchorMismatch? then
    throw (.notImplemented msg!"role specification mismatch ({k})")
  match d with
  | .indDecl block nP => do
    checkIndShape env.find? block
    match basisPinHit block with
    | some kind => checkBasisDecl env kind
    | none =>
      if indParamsOk nP block then
        match blockParts? nP block with
        | some p => checkBlock recs? ops env block p
        | none => checkShapeless ops env block
      else throw (.invalid "number of parameters mismatch")
  | d => checkDecl mode ops ev env d

/-- Check a list of declarations in order with the uniform installer,
starting from the empty environment; each inductive block with its stored
records. -/
def checkDeclsU (ops : CheckerOps md m) (ev : Evidences md)
    (ds : List (Declaration md × Option (BlockRecords md))) : m (Env md) :=
  ds.foldlM (fun env (d, recs?) => checkDeclU mode ops ev env d recs?) Env.empty

end Ix.Kernel
