import IxDE.IxonData
import IxDE.PreIxon
import IxDE.Store
import IxDE.AgentM
import IxDE.Infra
import IxDE.IxNS
import IxDE.Elab
import IxDE.Server
import IxDE.Wiki
import IxDE.Issues
import IxDE.TraceCert
import IxDE.Console
import IxDE.Git

/-!
# `IxDE` — Unified IxDE 0.7 ("Gauss") Pure-Lean Developer Environment Umbrella

Re-exports all 13 IxDE 0.7 subsystems under a single Mathlib-free, Zero-JSON,
standard-axioms-only Lake package (`IxDE/lakefile.lean`).
See `IxDE.Audit` for the unified compile-time axiom sweep (`#guard_module_axioms_under IxDE`)
and Zero-JSON / Zero-Mathlib import fences covering 100% of `IxDE/**` (including `IxDE.Git.Cli`,
`IxDE.Server.Cli`, and `IxDE.Console.Cli`).
-/
