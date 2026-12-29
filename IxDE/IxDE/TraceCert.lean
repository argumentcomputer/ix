import IxDE.TraceCert.Cover
import IxDE.TraceCert.Kernel

/-!
# `IxDE.TraceCert` — Gate G5 Progressive Proof Covers (`a ≤ p ≤ c`) & `AgentM` → `F8 03` / `CertiWHIR` Bridge

Re-exports:
- `IxDE.TraceCert.Cover`: Progressive proof covers (`a ≤ p ≤ c`) over `E9 0B` `EventsLogEnvelope`
  chains with machine-checked `cover_extends_monotonically` and `cover_sound`.
- `IxDE.TraceCert.Kernel`: Pure deterministic `verifyTraceKernel` emitting canonical `F8 03`
  `HostAdmissionReceipt` (Speed 1, wire-compatible with `crates/ixde-git/src/issues.rs`) and
  binding the exact `64 B` `B2M16` claim digest for Option D2 `< 500 KiB` `CertiWHIR`
  (`F9 04`/`F9 05`) envelopes (`Ix.Cert.V7.WhirEnvelopeHeader`, Speed 2), ZERO Mathlib!
-/
