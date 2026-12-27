import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Ixon.Values

/-!
# StrongModel corollaries for the `SilentM` pure kernel (`SilentCapstones`)

Theorem-only slice of `IxCK/Kernel/Audit/SilentAudit.lean` (no `#guard_*` commands),
imported by `SilentAudit` and `StatementLock`.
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

end Ix.Kernel.Cached
