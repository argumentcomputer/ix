module

public import IxCK.Kernel.Inductives.CheckF0
public import IxCK.Kernel.Checker

@[expose] public section

/-!
# The declaration checker through the environment index (task #63)

The `FEnv`-indexed guard twins and the `F`-mirrors of every
`IxCK/Kernel/Checker.lean` declaration-level function.  Each mirror
is its generic counterpart with every environment lookup
(`Env.find?`, `Env.findCV?`, `Expr.constsResolve` and the compound
guards built from them) routed through the index; under `mkFEnv` the
two are equal (`IxCK/Kernel/Verify/CheckerF.lean`), and environment-
extending mirrors return the pushed index (`FEnv.push`, definitionally
`mkFEnv` of the cons-extended environment).

**Representation-free.**  Everything here is `Expr`-typed and
monad-polymorphic over `CheckerOps m`: no core, no state, no
expression representation.  Both executable drivers instantiate these
same functions.

It lived in `IxCK/Kernel/CheckerS.lean` until the interned
removal took that file's shared-state drivers with the arena.
-/

namespace Ix.Kernel

/-! The indexed guards and mirrors that do not read `Checker.lean`'s own
definitions live in `IxCK/Kernel/Inductives/CheckF0.lean` (re-exported above); the
two below read its certificate statements (`divModCertApplied`,
`divModEvidenceReason`). -/

section Mirrors

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- `checkDivModCerts` through the index. -/
def checkDivModCertsF (ops : (CheckerOps md) m) (fe : FEnv md) (c : Key md)
    (annVal : Expr md) : List (List (Expr md) × Expr md) → List (Expr md) → m Bool
  | [], [] => pure true
  | (hyps, eqE) :: srest, proof :: prest => do
    if divModCertGuardF fe c annVal hyps eqE proof then
      let appliedA ← ops.annotate fe.env 4
        (divModCertApplied (Expr.substConstAll c annVal proof)
          (hyps.map (Expr.substConst0 c annVal)))
      let tp ← ops.inferType fe.env 4 appliedA
      if ← ops.isDefEq fe.env 4 tp (Expr.substConst0 c annVal eqE) then
        checkDivModCertsF ops fe c annVal srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `checkDivModEvidence` through the index — the evidence is its
parameter too. -/
def checkDivModEvidenceF (ops : (CheckerOps md) m) (ev : Evidences md)
    (fe fe2 : FEnv md) (c : Key md) : m Unit := do
  if divModEnvGuardF fe2 c then
    match fe2.find? c with
    | some (.defnInfo _ value' _) =>
      match evidenceProofs ev c with
      | some proofs =>
        if divModCertsGuardF proofs fe c value' && evidenceLocal fe.find? c value' proofs then
          ops.orElse (checkDivModCertsF ops fe c value' (divModCertStmts c) proofs) fun r =>
            throw (.notImplemented (divModEvidenceReason c r))
        else throw (.notImplemented msg!"unsupported Nat.div/mod evidence ({c}: certificate \
          ground constants absent or outside the dependency closure)")
      | none => throw (.notImplemented msg!"unsupported Nat.div/mod evidence ({c}: no proof \
          evidence, one per certificate statement)")
    | _ => throw (.internal msg!"Nat.div/mod operation not stored ({c})")
  else throw (.notImplemented
    msg!"unsupported Nat.div/mod environment ({c})")

end Mirrors

end Ix.Kernel
