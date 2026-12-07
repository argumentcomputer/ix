module

public import IxCK.Kernel.Cached.Installed

public section

/-!
# Reference acceptance (`AcceptsRef`)

Extracted from `IxCK/Kernel/Verify/Cached/Reference.lean` (definitions only,
without the 400-module proof tree).
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-- **Reference acceptance**: the pure fold (`checkDeclsPure`), at some fuel,
accepts `ds` and installs `env` — with neither caches nor a fixed fuel. -/
@[expose] def AcceptsRef (μ : CheckMode) (ev : Evidences md) (ds : List (Declaration md))
    (env : Env md) : Prop :=
  ∃ F, checkDeclsPure μ (fueledOps μ F) ev ds = .ok env

end Ix.Kernel.Cached
