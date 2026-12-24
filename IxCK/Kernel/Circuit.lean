module

public import IxCK.Kernel.Checker.Circuit

/-!
# Production Certified Circuit Kernel Endpoint (`IxCK.Kernel.Circuit`)

Canonical public facade for the shard-immutable limit-free typing core
(`IxCK/Kernel/Checker/Circuit.lean`), designed for Formal Aiur / `IxVM`
circuit compilation with zero `limit` column and full cross-declaration
trace memoization over a `FinalEnv`.

Soundness against `Ix.Kernel.Rules` and counter-`0` equivalence with
`CoreFast` live in `IxCK/Kernel/Verify/Circuit.lean`. Declaration-level
checkers over `FinalEnv` live in `IxCK/Kernel/Checker/FinalCheck.lean`
and `IxCK/Kernel/Verify/FinalCheck.lean`, with axiom audits and
`StrongModel` corollaries in `IxCK/Kernel/Audit/FinalAudit.lean`.
-/
