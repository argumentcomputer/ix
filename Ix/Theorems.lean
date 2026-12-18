import Ix.Cert.TableAdmission
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.Audit
import Ix.Cert.ModuleAudit
import Ix.Cert.RuntimeAudit
import Ix.Cert.ClosureManifest
import Ix.Cert.CompileCorrectProof
import Ix.HostAdmission.Theorems
import IxSharingVerify
import IxSharingVerify.Audit.Statements
import IxSharingVerify.Audit.CompiledCode
import IxSharingVerify.Audit.SorryFrontier
import Ix.Cert.MultiStark.OuterZkSound
import Ix.Cert.MultiStark.OuterCompiledPinnedSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Security.GuardedField
import Ix.Cert.Security.GuardedCounts
import Ix.Cert.Security.GuardedArity
import Ix.Cert.Security.GuardedPerChannel
import IxCK.Kernel.Audit.Roots
import IxCK.Kernel.Binding.Audit
import IxCK.Kernel.Admission.Audit
import IxCK.Resource.Audit
import Ix.Prover.Compiler

/-! # Root-workspace theorem and audit closure (`Ix.Theorems`)

Umbrella module built by the `IxTheorems` Lake library (`.olean` / `:leanArts`
only) and attached to `lean_exe ix` via `needs`. Separating runtime executable
imports (`Main.lean`, `BatchLogDeg23Core`, `TableAdmissionCore`) from this
theorem library ensures `lake build ix` elaborates and kernel-checks the
root-workspace theorem and audit suites in parallel with Rust FFI without
C-compiling or linking proof and Mathlib `.o` files into the `ix` executable. -/
