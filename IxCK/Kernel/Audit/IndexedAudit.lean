import IxCK.Kernel.Verify.Cached.IndexedRef
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Audit.Axioms

/-!
# StrongModel corollaries and exact axiom audit for the indexed single-`FinalTrie` kernel

Bridges `checkDeclsIndexed` and `checkDeclsIndexedFrom` to `Cached.StrongModel`
and `Cached.ValueClauses`, and guards every indexed-kernel module and exported capstone
against the standard logical axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- Every accepting run of `checkDeclsIndexed` has a `StrongModel`. -/
theorem checkDeclsIndexed_strongModel (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsIndexed_sound V h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for `checkDeclsIndexed`. -/
theorem checkDeclsIndexed_model_values (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsIndexed_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- Compositional `StrongModel` preservation for `checkDeclsIndexedFrom`. -/
theorem checkDeclsIndexedFrom_strongModel {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsIndexedFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    Nonempty (StrongModel V env') := by
  obtain ⟨⟨u, _⟩, _⟩ := checkDeclsIndexedFrom_envModelTU h0 h
  exact ⟨⟨u.mp⟩⟩

/-- Compositional `ValueClauses` preservation for `checkDeclsIndexedFrom`. -/
theorem checkDeclsIndexedFrom_model_values {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsIndexedFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    ∃ M : Ix.Kernel.Model V env', ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsIndexedFrom_strongModel h0 h
  exact ⟨m.model, m.valueClauses⟩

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

#guard_kernel_axioms Ix.Kernel.checkDeclsIndexed_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsIndexed_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexed_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexed_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexedFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsIndexedFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsIndexedFrom_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsFrom_envModelOk [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
