import IxCK.Kernel.Audit.IndexedCapstones
import IxCK.Kernel.Audit.Axioms

/-!
# Exact axiom audit for the indexed single-`FinalTrie` kernel

Re-exports `IxCK.Kernel.Audit.IndexedCapstones` and guards every indexed-kernel
module and exported capstone against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

#guard_module_axioms
  IxCK.Kernel.Checker.SubstFast
  IxCK.Kernel.Checker.EqFast
  IxCK.Kernel.Env.Indexed
  IxCK.Kernel.Checker.LevelFast
  IxCK.Kernel.Checker.CoreFast
  IxCK.Kernel.Checker.NativeFast
  IxCK.Kernel.Checker.UniformFast
  IxCK.Kernel.Checker.Indexed
  IxCK.Kernel.Verify.SubstFast
  IxCK.Kernel.Verify.EqFast
  IxCK.Kernel.Verify.IndexedEnv
  IxCK.Kernel.Verify.LevelFast
  IxCK.Kernel.Verify.CoreFast
  IxCK.Kernel.Verify.InductivesFast
  IxCK.Kernel.Verify.NativeFast
  IxCK.Kernel.Verify.UniformFast
  IxCK.Kernel.Verify.Inductives.BlockRunFast
  IxCK.Kernel.Verify.Indexed
  IxCK.Kernel.Model.FoldU
  IxCK.Kernel.Verify.Cached.IndexedRef
  IxCK.Kernel.Audit.IndexedCapstones

#guard_kernel_axioms Ix.Kernel.checkDeclsIndexed_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsIndexed_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexed_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexed_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexedFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexedFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsIndexedFrom_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsFrom_envModelOk [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
