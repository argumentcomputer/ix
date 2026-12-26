import IxCK.Kernel.Audit.TrieCapstones
import IxCK.Kernel.Audit.Axioms

/-!
# Exact axiom audit for the zero-oracle growing-trie kernel (`TrieCheck`)

Re-exports `IxCK.Kernel.Audit.TrieCapstones` and guards every growing-trie
module and capstone against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

#guard_module_axioms
  IxCK.Kernel.Checker.TrieCheck
  IxCK.Kernel.Verify.TrieCheck
  IxCK.Kernel.Verify.Cached.TrieRef
  IxCK.Kernel.Audit.TrieCapstones

#guard_kernel_axioms Ix.Kernel.checkDeclsTrie_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrie_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrie_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrie_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclTrie_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFrom_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieWithFinal_envModelT [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
