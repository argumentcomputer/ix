import IxCK.ConIx.Verify.EpochTable
import IxCK.ConIx.Verify.BVarMask
import IxCK.ConIx.Verify.NonProofMask
import IxCK.ConIx.Verify.ProofBlankSound
import IxCK.ConIx.Verify.RenameFVar
import IxCK.ConIx.Verify.MachineRed
import IxCK.ConIx.Verify.LazySpineSound
import IxCK.ConIx.Verify.FastSound
import IxCK.ConIx.Verify.NbELets
import IxCK.ConIx.Verify.NbEBase
import IxCK.ConIx.Verify.NbERedHelpers
import IxCK.ConIx.Verify.NbERedSound1
import IxCK.ConIx.Verify.NbERedSound2a
import IxCK.ConIx.Verify.NbERedSound2b
import IxCK.ConIx.Verify.NbERedSound
import IxCK.ConIx.Verify.NbEPreAnnSound
import IxCK.ConIx.Verify.NbEUnannBase
import IxCK.ConIx.Verify.NbEUnannSound1
import IxCK.ConIx.Verify.NbESound
import IxCK.ConIx.Verify.CfkFastSound
import IxCK.ConIx.Verify.ExportNbESound
import IxCK.ConIx.Verify.IngressSound
import IxCK.ConIx.Verify.IxeV6Sound
import IxCK.ConIx.Verify.NdjsonFastSound
import IxCK.ConIx.Verify.AnonIxeSound
import IxCK.ConIx.Audit.CoreCapstone
import IxCK.ConIx.Audit.Capstone
import IxCK.Kernel.Audit.Axioms

/-!
# Root Proof Aggregator & Full Axiom Audit for `ConIx-KHM` (`IxCK.ConIxProofs`)

Aggregates all machine-checked verification modules (`IxCK.ConIx.Verify.*`) and both
ZFC soundness capstones (`IxCK.ConIx.Audit.CoreCapstone`, `IxCK.ConIx.Audit.Capstone`),
and enforces that EVERY safe declaration across both `IxCK.ConIx.Verify` and `IxCK.ConIx.Audit`
depends strictly on Lean's standard logical axioms `[propext, Classical.choice, Quot.sound]`
(ZERO `sorry`, `admit`, custom `axiom`, `native_decide`, or `bv_decide`).
-/

#guard_module_axioms
  IxCK.ConIx.Verify.EpochTable
  IxCK.ConIx.Verify.BVarMask
  IxCK.ConIx.Verify.NonProofMask
  IxCK.ConIx.Verify.ProofBlankSound
  IxCK.ConIx.Verify.RenameFVar
  IxCK.ConIx.Verify.MachineRed
  IxCK.ConIx.Verify.LazySpineSound
  IxCK.ConIx.Verify.FastSound
  IxCK.ConIx.Verify.NbELets
  IxCK.ConIx.Verify.NbEBase
  IxCK.ConIx.Verify.NbERedHelpers
  IxCK.ConIx.Verify.NbERedSound1
  IxCK.ConIx.Verify.NbERedSound2a
  IxCK.ConIx.Verify.NbERedSound2b
  IxCK.ConIx.Verify.NbERedSound
  IxCK.ConIx.Verify.NbEPreAnnSound
  IxCK.ConIx.Verify.NbEUnannBase
  IxCK.ConIx.Verify.NbEUnannSound1
  IxCK.ConIx.Verify.NbESound
  IxCK.ConIx.Verify.CfkFastSound
  IxCK.ConIx.Verify.ExportNbESound
  IxCK.ConIx.Verify.IngressSound
  IxCK.ConIx.Verify.IxeV6Sound
  IxCK.ConIx.Verify.NdjsonFastSound
  IxCK.ConIx.Verify.AnonIxeSound
  IxCK.ConIx.Audit.CoreCapstone
  IxCK.ConIx.Audit.Capstone

#guard_module_axioms_under IxCK.ConIx.Verify IxCK.ConIx.Audit
