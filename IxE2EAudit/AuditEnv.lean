import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Admission.Theorems
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped
import IxCCArgument.V10ExeArgument
import Ix.Ledger.AcceptPaths
import IxE2EAudit.Core
import IxE2EAudit.E2EStatementLock
import IxE2EAudit.NonVacuity
import IxE2EAudit.Registry

set_option autoImplicit false

/-! # Compiled Audit Environment & Compile-Time Baseline Lock (`IxE2EAudit.AuditEnv`)

Aggregates every real `.release` capstone module into a single compiled `.olean` closure
so both:
1. `lake -d IxE2EAudit build` mechanically enforces the baseline statement lock at
   elaboration time (`run_cmd` below), and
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

-- Compile-time mechanical enforcement of all registered `.release` capstones in baseline mode,
-- PLUS verification that `--strict-release` strictly rejects the baseline `v10_exe_argument_capstone`
-- while accepting every `.strictProved` capstone!
set_option maxHeartbeats 0 in
run_cmd do
  let summary ← liftTermElabM <| auditPolicies .baseline IxE2EAudit.Registry.releasePolicies
  unless summary.allPassed do
    let failed := summary.reports.filter (!·.ok)
    let msgs := failed.map (·.render true)
    throwError m!"IxE2EAudit.AuditEnv: baseline statement lock failed ({failed.size}):\n{"\n".intercalate msgs.toList}"
  -- Verify that every `.strictProved` capstone ALSO passes `.strictRelease` with zero waivers.
  let strictOnly := IxE2EAudit.Registry.releasePolicies.filter fun p =>
    p.phase matches .strictProved
  let strictSum ← liftTermElabM <| auditPolicies .strictRelease strictOnly
  unless strictSum.allPassed do
    let failed := strictSum.reports.filter (!·.ok)
    let msgs := failed.map (·.render true)
    throwError m!"IxE2EAudit.AuditEnv: strictProved capstone failed strictRelease:\n{"\n".intercalate msgs.toList}"
  -- Verify that `V10ExeArgument-Capstone` is REJECTED under `.strictRelease` (catching `V7KnowledgeSound128`).
  let some v10Pol := IxE2EAudit.Registry.releasePolicies.find? (·.id == "V10ExeArgument-Capstone")
    | throwError "IxE2EAudit.AuditEnv: missing V10ExeArgument-Capstone policy"
  let (v10Strict, _) ← liftTermElabM <| auditCapstone .strictRelease v10Pol
  if v10Strict.ok then
    throwError "IxE2EAudit.AuditEnv: strictRelease MUST reject baseline v10_exe_argument_capstone (V7KnowledgeSound128)"
  unless v10Strict.issues.any (fun i => i.kind == .bannedSymbol && i.symbol? == some `IxCC.Argument.V10.V7KnowledgeSound128) do
    throwError m!"IxE2EAudit.AuditEnv: strictRelease on v10_exe_argument_capstone did not flag V7KnowledgeSound128:\n{v10Strict.render true}"

end IxE2EAudit.AuditEnv
