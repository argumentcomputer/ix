import IxCK.Kernel.Audit.SilentCapstones
import IxCK.Kernel.Audit.Axioms

/-!
# Exact axiom audit for the `SilentM` pure kernel

Re-exports `IxCK.Kernel.Audit.SilentCapstones` and guards every `SilentM`
module and exported theorem against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

#guard_module_axioms
  IxCK.Kernel.Env.KeyTrie
  IxCK.Kernel.Checker.SubstFast
  IxCK.Kernel.Checker.EqFast
  IxCK.Kernel.Checker.EvidencePure
  IxCK.Kernel.Checker.Silent
  IxCK.Kernel.Verify.KeyTrie
  IxCK.Kernel.Verify.SubstFast
  IxCK.Kernel.Verify.EqFast
  IxCK.Kernel.Verify.EvidencePure
  IxCK.Kernel.Verify.Silent
  IxCK.Kernel.Verify.Cached.SilentRef
  IxCK.Kernel.Audit.SilentCapstones

#guard_kernel_axioms Ix.Kernel.checkDeclsSilent_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsSilent_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsSilentPre_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsSilentPre_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilent_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilent_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilentPre_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilentPre_model_values [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
