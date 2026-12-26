import IxCK.ConIx.Verify.EpochTable
import IxCK.ConIx.Verify.BVarMask
import IxCK.ConIx.Verify.NonProofMask
import IxCK.ConIx.Verify.RenameFVar
import IxCK.ConIx.Verify.MachineRed
import IxCK.ConIx.Verify.FastSound
import IxCK.ConIx.Audit.CoreCapstone
import IxCK.Kernel.Audit.Axioms

/-!
# Root Proof Aggregator & Full Axiom Audit for `ConIx-KHM` (`IxCK.ConIxProofs`)

Aggregates all six machine-checked verification modules (`IxCK.ConIx.Verify.*`) and the
ZFC soundness capstone (`IxCK.ConIx.Audit.CoreCapstone`), and enforces that EVERY safe
declaration across both `IxCK.ConIx.Verify` and `IxCK.ConIx.Audit` depends strictly on
Lean's standard logical axioms `[propext, Classical.choice, Quot.sound]` (ZERO `sorry`,
`admit`, custom `axiom`, `native_decide`, or `bv_decide`).
-/

#guard_module_axioms
  IxCK.ConIx.Verify.EpochTable
  IxCK.ConIx.Verify.BVarMask
  IxCK.ConIx.Verify.NonProofMask
  IxCK.ConIx.Verify.RenameFVar
  IxCK.ConIx.Verify.MachineRed
  IxCK.ConIx.Verify.FastSound
  IxCK.ConIx.Audit.CoreCapstone

#guard_module_axioms_under IxCK.ConIx.Verify IxCK.ConIx.Audit
