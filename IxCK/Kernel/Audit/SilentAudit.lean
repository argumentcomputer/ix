import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Audit.Axioms

/-!
# StrongModel corollaries and exact axiom audit for the `SilentM` pure kernel

Bridges `checkDeclsSilent` and `checkDeclsSilentPre` / `checkDeclsSilentAllPre`
to `Cached.StrongModel` and `Cached.ValueClauses`, and guards every exported
theorem with `#guard_kernel_axioms` against `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- Every accepting run of `checkDeclsSilent` has a `StrongModel`. -/
theorem checkDeclsSilent_strongModel (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent .verified F ev ds = .ok env) :
    Nonempty (StrongModel V env) :=
  (checkDeclsSilent_acceptsRef h).strongModel V

/-- Model existence with `ValueClauses` for `checkDeclsSilent`. -/
theorem checkDeclsSilent_model_values (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilent .verified F ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M :=
  (checkDeclsSilent_acceptsRef h).model_values V

/-- Every accepting run of `checkDeclsSilentPre` (including `preAnnotated = true`)
has a `StrongModel`. -/
theorem checkDeclsSilentPre_strongModel (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsSilentPre_sound V h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for `checkDeclsSilentPre`. -/
theorem checkDeclsSilentPre_model_values (V : Type w) [SetTheory V]
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md × Bool)} {env : Env md}
    (h : checkDeclsSilentPre .verified F ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsSilentPre_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- Every accepting run of `checkDeclsSilentAllPre` has a `StrongModel`. -/
theorem checkDeclsSilentAllPre_strongModel (V : Type w) [SetTheory V]
    {F : Nat} {preAnnotated : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilentAllPre .verified F preAnnotated ev ds = .ok env) :
    Nonempty (StrongModel V env) :=
  checkDeclsSilentPre_strongModel V h

/-- Model existence with `ValueClauses` for `checkDeclsSilentAllPre`. -/
theorem checkDeclsSilentAllPre_model_values (V : Type w) [SetTheory V]
    {F : Nat} {preAnnotated : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsSilentAllPre .verified F preAnnotated ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M :=
  checkDeclsSilentPre_model_values V h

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

#guard_kernel_axioms Ix.Kernel.checkDeclsSilent_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsSilent_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsSilentPre_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsSilentPre_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilent_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilent_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilentPre_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsSilentPre_model_values [propext, Classical.choice, Quot.sound]

end Ix.Kernel.Cached
