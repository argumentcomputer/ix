import IxCK.Kernel.Verify.Cached.FinalRef
import IxCK.Kernel.Ixon.Values

/-!
# StrongModel corollaries for the shard-immutable `FinalEnv` kernel (`FinalCapstones`)

Theorem-only slice of `IxCK/Kernel/Audit/FinalAudit.lean` (no `#guard_*` commands),
imported by `FinalAudit`, `NativeCapstones`, and `StatementLock`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- Every accepting run of `checkDeclsTrieFinal` has a `StrongModel`. -/
theorem checkDeclsTrieFinal_strongModel (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    Nonempty (StrongModel V env) := by
  obtain ⟨mp⟩ := checkDeclsTrieFinal_sound V h
  exact ⟨⟨mp⟩⟩

/-- Model existence with `ValueClauses` for `checkDeclsTrieFinal`. -/
theorem checkDeclsTrieFinal_model_values (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsTrieFinal_strongModel V h
  exact ⟨m.model, m.valueClauses⟩

/-- Compositional `StrongModel` preservation for `checkDeclsTrieFinalFrom`. -/
theorem checkDeclsTrieFinalFrom_strongModel {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFinalFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    Nonempty (StrongModel V env') := by
  obtain ⟨⟨u, _⟩, _⟩ := checkDeclsTrieFinalFrom_envModelTU h0 h
  exact ⟨⟨u.mp⟩⟩

/-- Compositional `ValueClauses` preservation for `checkDeclsTrieFinalFrom`. -/
theorem checkDeclsTrieFinalFrom_model_values {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : Model.EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFinalFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    ∃ M : Ix.Kernel.Model V env', ValueClauses M := by
  obtain ⟨m⟩ := checkDeclsTrieFinalFrom_strongModel h0 h
  exact ⟨m.model, m.valueClauses⟩

end Ix.Kernel.Cached
