import IxDE.Infra.Spec
import IxDE.Infra.Policy
import IxDE.Infra.Machine
import IxDE.Infra.Proof
import IxDE.Infra.Aws

/-!
# `IxDE.Infra` — Functional DevOps 4-Interpreter Formal Core (IxDE 0.7 §7.3 / Gate G5b)

Umbrella module re-exporting:
- `IxDE.Infra.Spec`: Pure-data `InfraFleetSpec` (`E9 1F`), `InfraStorageSpec` (`E9 20`),
  `InfraCostPolicy` + `SkuSnapshot` (`E9 21`), `InfraReceipt` (`E9 22`), `InfraWalEntry` (`E9 23`),
  `Propellor`-style `RevertableSpec`, `Crossplane`-style `DeletionPolicy`, `Winglang`-style
  `Preflight`/`Inflight` IAM synthesis, and live EC2 60 s-min / stopped-EBS billing.
- `IxDE.Infra.Policy`: `CUE`-style semilattice policy meet (`⊓` with assoc/comm/idem + `⊥`
  conflict detection) and lightweight pure-Lean Cedar-style policy evaluator (`forbid` overrides
  `permit`).
- `IxDE.Infra.Machine`: `InfraOp` sub-algebra embedded into `AgentM` with all 4 interpreters
  (`dryRunPlan`, `costBound`, `awsLive`, `mockCloud`).
- `IxDE.Infra.Proof`: Machine-checked idempotent crash adoption (zero duplicate launches across
  `< 8 h` and `≥ 8 h` `ClientToken` expiry), `IdempotentParameterMismatch`, S3 `412`, Anvil-style
  ESR stabilization, and `Stop`-lane bypass at `0` remaining cloud budget.
-/
