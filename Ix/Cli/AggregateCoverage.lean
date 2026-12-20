import Ix.Cli.FormalAggregate
import Ix.CompileCert.Canon.QSort
import Ix.Cert.Aggr.EnvironmentCoverage

/-! # Coverage options for aggregate verification -/

namespace Ix.Cli.FormalAggregate

theorem excludedAddresses_iff {env : Ixon.Env} {xs : Array Address} {a : Address} :
    a ∈ excludedAddresses env xs ↔ a ∈ env.consts ∧ a ∉ xs := by
  unfold excludedAddresses
  dsimp only
  rw [Ix.CompileCert.Canon.mem_qsort, Array.mem_filterMap]
  constructor
  · rintro ⟨⟨k, c⟩, mem, ok⟩
    split at ok
    · contradiction
    · rename_i absent
      cases ok
      have h := Std.HashMap.mem_toArray_iff_getElem?_eq_some.mp mem
      refine ⟨Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl), ?_⟩
      simpa [Std.HashSet.contains_iff_mem] using absent
  · rintro ⟨mem, absent⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp mem)
    exact ⟨(a, c), Std.HashMap.mem_toArray_iff_getElem?_eq_some.mpr hc,
      by simp [absent]⟩

theorem excluded_from_statement {env : Ixon.Env} {statement : Aggr.CheckEnvTrees} {count : Nat}
    (audit : Aggr.auditAggregateConstants env statement = .ok count) (a : Address) :
    a ∈ excludedAddresses env (IxVM.ClaimHarness.claimableConsts env) ↔
      a ∈ env.consts ∧ a ∉ statement.subjects.leaves := by
  rw [excludedAddresses_iff, (Aggr.auditAggregateConstants_coverage audit).2.2.2.2 a]

theorem requireCoverage_all {env : Ixon.Env} {statement : Aggr.CheckEnvTrees} {count : Nat}
    (audit : Aggr.auditAggregateConstants env statement = .ok count)
    (gate : requireCoverage env.consts.size count = .ok ()) :
    statement.assumptions = none ∧ statement.subjects.leaves.toList.Nodup ∧
    ∀ a, a ∈ statement.subjects.leaves ↔ a ∈ env.consts := by
  unfold requireCoverage at gate
  split at gate
  · exact Aggr.auditAggregateConstants_all audit (eq_of_beq ‹_›)
  · contradiction

end Ix.Cli.FormalAggregate

#guard_kernel_axioms Ix.Cli.FormalAggregate.excluded_from_statement [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cli.FormalAggregate.requireCoverage_all [propext, Classical.choice, Quot.sound]
