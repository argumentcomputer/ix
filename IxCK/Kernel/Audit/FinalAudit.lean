import IxCK.Kernel.Verify.Cached.FinalRef
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Audit.Axioms

/-!
# StrongModel corollaries and exact axiom audit for the shard-immutable `FinalEnv` kernel

Bridges `checkDeclsTrieFinal` and `checkDeclsTrieFinalFrom` to `Cached.StrongModel`
and `Cached.ValueClauses`, and guards every shard-immutable `FinalEnv` module
and capstone against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- Every accepting run of `checkDeclsTrieFinal` has a `StrongModel`. -/
theorem checkDeclsTrieFinal_strongModel (V : Type w) [SetTheory V]
    (hblock : Model.BlockStepJ V .verified (Model.rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsTrieFinal_sound V hblock h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for `checkDeclsTrieFinal`. -/
theorem checkDeclsTrieFinal_model_values (V : Type w) [SetTheory V]
    (hblock : Model.BlockStepJ V .verified (Model.rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsTrieFinal_strongModel V hblock h
  exact ⟨m.model, m.valueClauses⟩

/-- Compositional `StrongModel` preservation for `checkDeclsTrieFinalFrom`. -/
theorem checkDeclsTrieFinalFrom_strongModel {V : Type w} [SetTheory V]
    (hblock : Model.BlockStepJ V .verified (Model.rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md × Option (BlockRecords md))}
    (h0 : Model.EnvModelUT V .verified env₀)
    (h : checkDeclsTrieFinalFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    Nonempty (StrongModel V env') := by
  obtain ⟨⟨mp, _⟩, _⟩ := checkDeclsTrieFinalFrom_envModelT hblock h0 h
  exact ⟨⟨mp⟩⟩

/-- Compositional `ValueClauses` preservation for `checkDeclsTrieFinalFrom`. -/
theorem checkDeclsTrieFinalFrom_model_values {V : Type w} [SetTheory V]
    (hblock : Model.BlockStepJ V .verified (Model.rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md × Option (BlockRecords md))}
    (h0 : Model.EnvModelUT V .verified env₀)
    (h : checkDeclsTrieFinalFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    ∃ M : Ix.Kernel.Model V env', ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsTrieFinalFrom_strongModel hblock h0 h
  exact ⟨m.model, m.valueClauses⟩

#guard_module_axioms
  IxCK.Kernel.Rules.PrimEqn
  IxCK.Kernel.Checker.PrimOps
  IxCK.Kernel.Verify.PrimOps
  IxCK.Kernel.Env.FinalEnv
  IxCK.Kernel.Checker.CoreFinal
  IxCK.Kernel.Checker.FinalCheck
  IxCK.Kernel.Verify.FinalEnv
  IxCK.Kernel.Verify.CoreFinal
  IxCK.Kernel.Verify.FinalCheck
  IxCK.Kernel.Verify.Cached.FinalRef

#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinal_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinal_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinal_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinal_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinalFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsTrieFinalFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclTrieFinal_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinalLoop_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinalFromWithFinal_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsTrieFinalWithFinal_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.advanceAssumedListFinal_spec [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
