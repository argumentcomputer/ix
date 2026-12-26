import IxCK.Kernel.Verify.Cached.IndexedRef
import IxCK.Kernel.Ixon.Values

/-!
# StrongModel corollaries for the indexed single-`FinalTrie` kernel (`IndexedCapstones`)

Theorem-only slice of `IxCK/Kernel/Audit/IndexedAudit.lean` (no `#guard_*` commands),
imported by `IndexedAudit` and `StatementLock`.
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

end Ix.Kernel.Cached
