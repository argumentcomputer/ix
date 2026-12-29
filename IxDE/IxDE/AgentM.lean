import IxDE.AgentM.Wire
import IxDE.AgentM.Core
import IxDE.AgentM.Meter
import IxDE.AgentM.Grant
import IxDE.AgentM.Turn
import IxDE.AgentM.Episode
import IxDE.AgentM.Boundary

/-!
# `IxDE.AgentM` — Pure Lean Fueled Interaction Trees, Capabilities, Metering & E0 Boundaries

Umbrella module for **IxDE 0.7 Gate G4** re-exporting:
- `IxDE.AgentM.Wire`: Canonical binary `IxON v6` / `64 B` `B2M16` codecs (ZERO JSON)
- `IxDE.AgentM.Core`: Zero-Mathlib fueled ITrees (`AgentM`), `GasBound`, demonic `Runs.gas_le`,
  `interpMetered_eq`, `drive`/`driveO` bridge, `mrecF_gas` / `spawnCount_le`, 6-level spawn
  spectrum (`L0`–`L4⁻`), `E9 0D` `StoredPlanRecord`
- `IxDE.AgentM.Meter`: 12-D restart-safe `Meter` (incl. `cloudCents : UInt64`), disjoint
  `charged + reserved + delegated ≤ grant` invariant, and reserved `Stop` / failure / settlement lane
- `IxDE.AgentM.Grant`: 17-axis capability lattice (`Le` refl/trans/antisymm), `SpawnDerived`,
  lane-subtree authority (`ap/multi-swarm`), retired token `LANE_CLOSED` refusal, per-origin
  commutative inbox, `IxOS.Agent` (`capMask = 0`) & `GuardrailGate` (`u64` spend) bridges
- `IxDE.AgentM.Turn`: `Turn.resume`, `resume_append`, `replay_adequate`, 12-D restart-safe fold
- `IxDE.AgentM.Episode`: `Episode.check_sound`, `E9 0B` `EventsLogEnvelope`, ordinal `CommandReceipt`
- `IxDE.AgentM.Boundary`: E0 `PendingBoundary`, `B2M16` `ClientToken`, PQ `OperatorResolutionEvidence`,
  `AMSD4` boundary-root escalation, human-only landing authority, and `AMSD4C1` cost-regression gate.
-/
