import IxCK.Kernel.Audit.FinalCapstones
import IxCK.Kernel.Audit.Axioms

/-!
# Exact axiom audit for the shard-immutable `FinalEnv` kernel

Re-exports `IxCK.Kernel.Audit.FinalCapstones` and guards every shard-immutable
`FinalEnv` module and capstone against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

#guard_module_axioms
  IxCK.Kernel.Rules.PrimEqn
  IxCK.Kernel.Checker.PrimOps
  IxCK.Kernel.Verify.PrimOps
  IxCK.Kernel.Env.FinalEnv
  IxCK.Kernel.Checker.Circuit
  IxCK.Kernel.Checker.FinalCheck
  IxCK.Kernel.Verify.FinalEnv
  IxCK.Kernel.Verify.Circuit
  IxCK.Kernel.Verify.FinalCheck
  IxCK.Kernel.Verify.Cached.FinalRef
  IxCK.Kernel.Audit.FinalCapstones

#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinal_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinal_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinal_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinal_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinalFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinalFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclTrieFinal_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinalLoop_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinalFromWithFinal_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinalWithFinal_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.advanceAssumedListFinal_spec [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
