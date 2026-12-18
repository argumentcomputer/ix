import Lean.Environment
import Std.Data.HashMap

/-! # Per-environment direct-dependency cache for `IxCK.Kernel.Audit.Axioms`

Kept in its own precompiled leaf module so `IxCK.Kernel.Audit.Axioms` can
initialize and use `axiomAuditCacheExt` in its own self-test controls. The
extension is non-persistent (in-memory only, rolled back automatically with
`Environment` state and never written to `.olean` files). -/

open Lean

namespace Ix.Kernel.Audit

structure Node where
  isAxiom : Bool := false
  dependencies : Array Name := #[]

/-- Direct dependencies may be reused across roots in one fixed environment.
Reachability and axiom sets are computed afresh for each root. -/
abbrev Cache := Std.HashMap Name Node

/-- Non-persistent per-environment cache of `directConstants` nodes, shared
across consecutive `#guard_kernel_axioms` / `#guard_module_axioms` checks in
the same module. -/
initialize axiomAuditCacheExt : EnvExtension Cache ←
  registerEnvExtension (pure {})

end Ix.Kernel.Audit
