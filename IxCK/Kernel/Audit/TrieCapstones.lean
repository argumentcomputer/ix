import IxCK.Kernel.Verify.Cached.TrieRef
import IxCK.Kernel.Ixon.Values

/-!
# StrongModel corollaries for the zero-oracle growing-trie kernel (`TrieCapstones`)

Theorem-only slice of `IxCK/Kernel/Audit/TrieAudit.lean` (no `#guard_*` commands),
imported by `TrieAudit` and `StatementLock`.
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

end Ix.Kernel.Cached
