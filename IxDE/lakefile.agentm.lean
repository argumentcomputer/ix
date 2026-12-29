import Lake
open System Lake DSL

/-!
# IxDE Gate G4 Standalone Lakefile (`IxDE/lakefile.agentm.lean`)

Builds and tests:
- `IxDE.AgentM` (pure Lean fueled ITrees, 17-axis `Grant`/`SpawnDerived`, 12-D `Meter`
  + reserved `Stop` lane, `Turn.resume`, `Episode`, E0 `PendingBoundary`, `AMSD4`/`AMSD4C1`,
  `IxOS.Agent` & `GuardrailGate` bridges)
- `IxDE.Infra` (Functional DevOps 4-interpreter formal core: `Spec`, `Policy`, `Machine`, `Proof`,
  canonical binary `E9 1F..23` codecs, `CUE` semilattice meet, Cedar-in-Lean policy evaluator,
  `dryRunPlan`/`costBound`/`awsLive`/`mockCloud`, idempotent adoption & ESR proofs)
- `IxDETests.AgentMTest` (axiom fences + `D02`/`D07`/`D08` negative-control executable suite)

Run from repository root:
  `lake -f IxDE/lakefile.agentm.lean build --wfail`
  `lake -f IxDE/lakefile.agentm.lean exe ixde-agentm-test`
-/

package «ixde-agentm» where
  version := v!"0.7.0"
  allowNonModules := true
  moreLinkArgs :=
    if System.Platform.isLinux then
      #["-Wl,--allow-shlib-undefined", "-Wl,-rpath,$ORIGIN/../lib"]
    else #[]

require cryptix from "../Cryptix"
require Blake3 from "vendor/Blake3"
require batteries from git
  "https://github.com/leanprover-community/batteries" @ "v4.37.0"
require «ix-ck» from "IxCK"

-- Non-default: resolves only the `Ix.*` modules imported by `IxDE.AgentM` / `IxDE.Infra`
-- (`Ix.Address`, `Ix.TagRegistry`, `Ix.Version`).
-- `linter.deprecated` is silenced only on upstream `Ix` (matching `IxCK` & `lakefile.store.lean`),
-- while `IxDE` and `IxDETests` build under full `--wfail` strictness.
lean_lib Ix where
  leanOptions := #[⟨`linter.deprecated, false⟩]

@[default_target]
lean_lib IxDE where
  srcDir := "IxDE"
  roots := #[`IxDE.AgentM, `IxDE.Infra]
  globs := #[.andSubmodules `IxDE.AgentM, .andSubmodules `IxDE.Infra]

@[default_target]
lean_lib IxDETests where
  srcDir := "IxDE"
  roots := #[`IxDETests.AgentMTest]

@[default_target]
lean_exe «ixde-agentm-test» where
  srcDir := "IxDE"
  root := `IxDETests.AgentMTest
