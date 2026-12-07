module

public import IxCK.Kernel.Cached.Installed

public section

/-!
# Per-block admission (`admitStep`, `checkDeclsPB`)

Extracted from `IxCK/Kernel/Verify/Cached/PerBlock.lean` (definitions only).
Unlike `checkDecls` (which defers value checks to a parallel phase B),
`checkDeclsPB` checks each declaration's deferred records immediately after
installing it.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-- **Per-block admission of one declaration**: phase A's step, then the
records that step added, each checked at the index the step returned, from a
fresh memo state. -/
@[expose] def admitStep (mode : CheckMode) (ev : Evidences md)
    (p : Nat × FEnv md × Array (PendingCheck md)) (pd : Declaration md) :
    StateT (CState md) (Except (CheckError md × Nat)) (Nat × FEnv md × Array (PendingCheck md)) :=
  fun s =>
    match annotDeclStep mode ev p pd s with
    | .error e => .error e
    | .ok (q, s') =>
      match checkPendingList mode q.2.1 (q.2.2.toList.drop p.2.2.size) with
      | .error e => .error e
      | .ok () => .ok (q, s')

/-- **The per-block fold**: `admitStep` over the declarations, from the
empty index and memo state, then the units check (`checkUnits`), as the
deferred fold ends. -/
@[expose] def checkDeclsPB (mode : CheckMode) (ev : Evidences md) (ds : Array (Declaration md)) :
    Except (CheckError md × Nat) (Env md) :=
  match (ds.toList.foldlM (admitStep mode ev) (0, mkFEnv Env.empty, #[])) {} with
  | .ok (p, _) => checkUnits ds >>= fun _ => .ok p.2.1.env
  | .error e => .error e

end Ix.Kernel.Cached
