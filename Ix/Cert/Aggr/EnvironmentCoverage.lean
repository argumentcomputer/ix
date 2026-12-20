import Ix.Cert.Aggr.ClaimCoverage

/-! # Coverage of every constant in an Ixon environment

An equality of counts is useful only after proving the audit counts distinct
addresses from this environment. This includes all storage entries, even a
lazy record whose decoding fails. Coverage alone is a property of the public
claim. It does not assert that such a record has a valid derivation.
-/

namespace Aggr

private abbrev Entries := Std.HashSet Address × Array (Address × Address)

private theorem entryKeys {xs : List (Address × Ixon.LazyConstant)}
    {f : Address × Ixon.LazyConstant → Entries → Id (ForInStep Entries)}
    (step : ∀ x acc, ∃ t, f x acc = .yield t ∧ ∃ b, t.2 = acc.2.push (x.1, b))
    (s : Entries) (v : Address × Address) (h : v ∈ (forIn xs s f).run.2) :
    v ∈ s.2 ∨ ∃ c, (v.1, c) ∈ xs := by
  induction xs generalizing s with
  | nil => exact .inl h
  | cons x xs ih =>
    obtain ⟨t, next, b, push⟩ := step x s
    rw [List.forIn_cons, next] at h
    rcases ih t h with prev | ⟨c, rest⟩
    · rw [push] at prev
      rcases Array.mem_push.mp prev with prev | rfl
      · exact .inl prev
      · exact .inr ⟨x.2, List.mem_cons_self⟩
    · exact .inr ⟨c, List.mem_cons_of_mem _ rest⟩

theorem claimable_mem {env : Ixon.Env} {a : Address}
    (ha : a ∈ IxVM.ClaimHarness.claimableConsts env) : a ∈ env.consts := by
  have inside := (Array.mem_filter.mp ha).1
  unfold Ixon.Env.inLogicConsts at inside
  dsimp only at inside
  rw [Std.HashMap.forIn_eq_forIn_toList] at inside
  simp only [Id.run, bind, pure] at inside
  obtain ⟨⟨k, o⟩, hk, e⟩ := Array.mem_filterMap.mp inside
  split at e
  · contradiction
  cases e
  rcases entryKeys (by
      intro x acc
      rcases x with ⟨x,c⟩
      dsimp only
      split
      · exact ⟨_, rfl, _, rfl⟩
      · split <;> exact ⟨_, rfl, _, rfl⟩) _ _ hk with h | ⟨c, hc⟩
  · simp at h
  · exact Std.HashMap.mem_iff_isSome_getElem?.mpr
      (by rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hc]; rfl)

theorem auditAggregateConstants_all {env : Ixon.Env} {statement : CheckEnvTrees} {count : Nat}
    (audit : auditAggregateConstants env statement = .ok count)
    (full : count = env.consts.size) :
    statement.assumptions = none ∧ statement.subjects.leaves.toList.Nodup ∧
    ∀ a, a ∈ statement.subjects.leaves ↔ a ∈ env.consts := by
  obtain ⟨closed, _, size, nd, covered⟩ := auditAggregateConstants_coverage audit
  have sub : statement.subjects.leaves.toList ⊆ env.consts.keys := by
    intro a h
    exact Std.HashMap.mem_keys.mpr (claimable_mem ((covered a).mp (Array.mem_toList_iff.mp h)))
  refine ⟨closed, nd, fun a => ⟨fun h => claimable_mem ((covered a).mp h), ?_⟩⟩
  intro h
  apply Classical.byContradiction
  intro miss
  have fresh : (a :: statement.subjects.leaves.toList).Nodup :=
    List.nodup_cons.mpr ⟨fun m => miss (Array.mem_toList_iff.mp m), nd⟩
  have len := fresh.length_le_of_subset
    (List.cons_subset.mpr ⟨Std.HashMap.mem_keys.mpr h, sub⟩)
  simp only [List.length_cons, Array.length_toList, Std.HashMap.length_keys, size, full] at len
  omega

end Aggr

#guard_kernel_axioms Aggr.claimable_mem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Aggr.auditAggregateConstants_all [propext, Classical.choice, Quot.sound]
