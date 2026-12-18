import IxCK.Kernel.Verify.Cached.TrieRef
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Audit.Axioms

/-!
# StrongModel corollaries and exact axiom audit for the zero-oracle growing-trie kernel (`TrieCheck`)

Bridges `checkDeclsTrie` and `checkDeclsTrieFrom` to `Cached.StrongModel`
and `Cached.ValueClauses`, and guards every growing-trie module and capstone
against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- Every accepting run of `checkDeclsTrie` has a `StrongModel`. -/
theorem checkDeclsTrie_strongModel (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsTrie_sound V h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for `checkDeclsTrie`. -/
theorem checkDeclsTrie_model_values (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsTrie_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- Compositional `StrongModel` preservation for `checkDeclsTrieFrom`. -/
theorem checkDeclsTrieFrom_strongModel {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFrom fuel pre ev env₀ ds = .ok env') :
    Nonempty (StrongModel V env') := by
  obtain ⟨⟨u, _⟩, _⟩ := checkDeclsTrieFrom_envModelTU h0 h
  exact ⟨⟨u.mp⟩⟩

/-- Compositional `ValueClauses` preservation for `checkDeclsTrieFrom`. -/
theorem checkDeclsTrieFrom_model_values {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFrom fuel pre ev env₀ ds = .ok env') :
    ∃ M : Ix.Kernel.Model V env', ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsTrieFrom_strongModel h0 h
  exact ⟨m.model, m.valueClauses⟩

#guard_module_axioms
  IxCK.Kernel.Checker.TrieCheck
  IxCK.Kernel.Verify.TrieCheck
  IxCK.Kernel.Verify.Cached.TrieRef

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
