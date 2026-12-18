module

public import IxCK.Kernel.Checker
public import IxCK.Kernel.Inductives.BlockTail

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
fixpoint and modeled routes; the shipped checker does not call it.  The
Lean-faithfulness checks run at the installer's call points (`BlockGate`),
which the caller supplies.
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
environment on success.  An inductive block: IxCK's declared-shape check
(`checkIndShape`), then a pinned basis block installs its pin
(`basisPinHit`), then the declared parameter count (`indParamsOk`, Lean's own
reject), then the recogniser alone decides: a block it reads is installed by
`checkBlock` at the call points `gate`, any other declines
(`checkShapeless`).  Every other declaration is `checkDecl`'s. -/
def checkDeclU (gate : BlockGate md m) (ops : CheckerOps md m) (ev : Evidences md)
    (env : Env md) (d : Declaration md) : m (Env md) :=
  match d with
  | .indDecl block nP => do
    checkIndShape env.find? block
    match basisPinHit block with
    | some kind => checkBasisDecl env kind
    | none =>
      if indParamsOk nP block then
        match blockParts? nP block with
        | some p => checkBlock gate ops env block p
        | none => checkShapeless ops env block
      else throw (.invalid "number of parameters mismatch")
  | d => checkDecl mode ops ev env d

/-- Check a list of declarations in order with the uniform installer,
starting from the empty environment. -/
def checkDeclsU (gate : BlockGate md m) (ops : CheckerOps md m) (ev : Evidences md)
    (ds : List (Declaration md)) : m (Env md) :=
  ds.foldlM (checkDeclU mode gate ops ev) Env.empty

end Ix.Kernel
