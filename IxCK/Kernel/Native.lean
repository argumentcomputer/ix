module

public import IxCK.Kernel.Checker.NativeABI

/-!
# Production Certified Native x86-64 Kernel Endpoint (`IxCK.Kernel.Native`)

Canonical public facade for the pure-`Array` certified x86-64 kernel checker
(`IxCK/Kernel/Checker/NativeTypes.lean`, `IxCK/Kernel/Checker/Native.lean`,
and `IxCK/Kernel/Checker/NativeABI.lean`), designed for both native Lean
(`leanc -O3`) and certified `IxCC` x86-64 (`--nat-cells`) compilation.

Soundness proofs live in `IxCK/Kernel/Verify/NativeTypes.lean`,
`IxCK/Kernel/Verify/NativeCore.lean`, `IxCK/Kernel/Verify/Native.lean`,
`IxCK/Kernel/Verify/Cached/NativeRef.lean`, and
`IxCK/Kernel/Verify/Cached/NativeABIRef.lean`, with axiom audits and
raw-Ixon-bytes ZFC capstones in `IxCK/Kernel/Audit/NativeAudit.lean`.
-/
