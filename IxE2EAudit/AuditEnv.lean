import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Admission.Theorems
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped
import IxCCArgument.V10ExeArgument
import IxCCArgument.IxNNE909Cert
import Ix.Cert.CompileWritten
import Ix.Cert.Frontend.VerifyElabSound
import Ix.Cert.Aggr.V7OuterQromCapstone
import Ix.Ledger.AcceptPaths
import IxE2EAudit.Core
import IxE2EAudit.E2EStatementLock
import IxE2EAudit.NonVacuity
import IxE2EAudit.Registry

set_option autoImplicit false

/-! # Compiled Audit Environment & Compile-Time Strict-Release Lock (`IxE2EAudit.AuditEnv`)

Aggregates every real `.release` capstone module into a single compiled `.olean` closure
so both:
1. `lake -d IxE2EAudit build` mechanically enforces the **16/16 zero-waiver `--strict-release`**
   statement lock at elaboration time (`run_cmd` below), and
2. `lake -d IxE2EAudit exe e2e-statement-lock` imports `IxE2EAudit.AuditEnv` (with
   `importAll := true`) to run deep `MetaM` audits in `--audit-baseline` and
   `--strict-release` modes without linking heavy proof libraries into the CLI binary. -/

namespace IxE2EAudit.AuditEnv

open Lean Elab Command
open Ix.Audit.E2ELock

-- Compile-time verification that `Ix.Ledger.AcceptPaths.validateLedger` passes cleanly.
#guard Ix.Ledger.AcceptPaths.validateLedger.isOk

-- Compile-time axiom hygiene check on all companion non-vacuity witnesses (`IxE2EAudit.NonVacuity`):
-- strictly `⊆ [propext, Classical.choice, Quot.sound]`, zero `sorryAx`/`ofReduceBool`/`trustCompiler`.
#guard_module_axioms IxE2EAudit.NonVacuity

-- Compile-time mechanical enforcement that ALL 16/16 registered `.release` capstones pass
-- `.strictRelease` with ZERO waivers, ZERO `.baselineRatchet`, ZERO `.plannedSlot`, and ZERO failures!
set_option maxHeartbeats 0 in
run_cmd do
  let pols := IxE2EAudit.Registry.releasePolicies
  unless pols.size == 16 do
    throwError m!"IxE2EAudit.AuditEnv: expected 16 registered .release policies, got {pols.size}"
  let strictSum ← liftTermElabM <| auditPolicies .strictRelease pols
  unless strictSum.allPassed do
    let failed := strictSum.reports.filter (!·.ok)
    let msgs := failed.map (·.render true)
    throwError m!"IxE2EAudit.AuditEnv: strictRelease statement lock failed ({failed.size}):\n{"\n".intercalate msgs.toList}"
  let nStrict := strictSum.countStatus .passedStrict
  let nRatchet := strictSum.countStatus .passedBaselineRatchet
  let nPlanned := strictSum.countStatus .planned
  let nFailed := strictSum.countStatus .failed
  unless nStrict == 16 && nRatchet == 0 && nPlanned == 0 && nFailed == 0 do
    throwError m!"IxE2EAudit.AuditEnv: expected strictProved=16, baselineRatchet=0, planned=0, failed=0; got strictProved={nStrict}, baselineRatchet={nRatchet}, planned={nPlanned}, failed={nFailed}"

end IxE2EAudit.AuditEnv
