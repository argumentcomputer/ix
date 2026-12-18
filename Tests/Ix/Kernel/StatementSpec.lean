import IxCK.Kernel.Denotes

/-!
# The host kernel's capstone statements, with the entry as a hole

A specification-only module: each definition is a capstone statement about an
arbitrary checking entry `check`, so the statement is fixed here, before any
proof, and the shipped entry is plugged in by application. The statement lock
(`Tests.Ix.Kernel.StatementLock`) proves each definition at the shipped
entries from the shipped theorems, fences this module's import closure, and
pins a digest of every constant these definitions reach. Changing what a
capstone says therefore means editing this file or a definition it reaches,
and the lock's pinned digest changes with it.

This module imports only the kernel's term language and its semantics
(`Model`, `Denotes`, `SetTheory`); never the entry, the checker's fold, or
any proof.
-/

namespace Ix.Kernel.Spec

open Ix.Kernel

/-- **Model existence**: every environment `check` accepts has a model in every
set theory. -/
def HasModel.{u} {Input Error : Type} (check : Input → Except Error (Env .anon)) : Prop :=
  ∀ (V : Type u) [SetTheory V] {i : Input} {env : Env .anon},
    check i = .ok env → Nonempty (Model V env)

/-- **No proof of `False`**: given a set theory, no constant of an environment
`check` accepts has type `False` (the constant bound to the `False` role). -/
def NoProofOfFalse.{u} {Input Error : Type} (check : Input → Except Error (Env .anon)) : Prop :=
  ∀ (V : Type u) [SetTheory V] {i : Input} {env : Env .anon},
    check i = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False

end Ix.Kernel.Spec
