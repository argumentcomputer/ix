import Ix.Aggr.Verification
import IxCK.Kernel.Audit.Axioms

/-! # The aggregate coverage audit

The two loops check both inclusions. The first also checks that a leaf is
seen only once. The root may not retain an assumption tree.
-/

namespace Aggr

private abbrev Scan := Std.HashSet Address × Nat × Nat × Option Address × Option Address
private abbrev Missing := Nat × Option Address

private theorem scan {xs : List Address} {s u : Scan} {pool : Std.HashSet Address}
    {f : Address → Scan → Except String (ForInStep Scan)}
    (step : ∀ a v, ∃ w, f a v = .ok (.yield w) ∧
      (w.2.1 = 0 → w.2.2.1 = 0 → v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ a ∉ v.1 ∧ a ∈ pool ∧
        w.1 = v.1.insert a))
    (run : forIn xs s f = .ok u) (dup : u.2.1 = 0) (other : u.2.2.1 = 0) :
    s.2.1 = 0 ∧ s.2.2.1 = 0 ∧ xs.Nodup ∧ (∀ a ∈ xs, a ∉ s.1 ∧ a ∈ pool) ∧
      ∀ a, a ∈ u.1 ↔ a ∈ xs ∨ a ∈ s.1 := by
  induction xs generalizing s with
  | nil =>
    cases run
    exact ⟨dup, other, .nil, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨w, head, keep⟩ := step x s
    rw [List.forIn_cons, head] at run
    obtain ⟨hd, ho, nd, all, mem⟩ := ih (s := w) run
    obtain ⟨vd, vo, fresh, belongs, added⟩ := keep hd ho
    rw [added] at all mem
    refine ⟨vd, vo, List.nodup_cons.mpr ⟨fun hx => (all x hx).1 (by simp), nd⟩, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨fresh, belongs⟩
      obtain ⟨h, good⟩ := all a ha
      exact ⟨fun old => h (Std.HashSet.mem_insert.mpr (.inr old)), good⟩
    · intro a
      rw [mem, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
      simp [eq_comm, or_assoc, or_left_comm]

private theorem missing {xs : List Address} {s u : Missing} {seen : Std.HashSet Address}
    {f : Address → Missing → Except String (ForInStep Missing)}
    (step : ∀ a v, ∃ w, f a v = .ok (.yield w) ∧ (w.1 = 0 → v.1 = 0 ∧ a ∈ seen))
    (run : forIn xs s f = .ok u) (zero : u.1 = 0) :
    s.1 = 0 ∧ ∀ a ∈ xs, a ∈ seen := by
  induction xs generalizing s with
  | nil => cases run; exact ⟨zero, by simp⟩
  | cons x xs ih =>
    obtain ⟨w, head, keep⟩ := step x s
    rw [List.forIn_cons, head] at run
    obtain ⟨hd, all⟩ := ih (s := w) run
    obtain ⟨vd, first⟩ := keep hd
    exact ⟨vd, List.forall_mem_cons.mpr ⟨first, all⟩⟩

private theorem pool_mem (xs : List Address) (s : Std.HashSet Address) (a : Address) :
    a ∈ xs.foldl (fun m x => m.insert x) s ↔ a ∈ xs ∨ a ∈ s := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    simp [eq_comm, or_assoc, or_left_comm]

private theorem bind_ok {α β} {x : Except String α} {k : α → Except String β} {v}
    (run : (x >>= k) = .ok v) : ∃ y, x = .ok y ∧ k y = .ok v := by
  cases x with
  | ok y => exact ⟨y, rfl, run⟩
  | error _ => cases run

theorem auditAggregateConstantsWith_coverage {env : Ixon.Env} {statement : CheckEnvTrees}
    {claimable : Array Address} {count : Nat}
    (ok : auditAggregateConstantsWith env statement claimable = .ok count) :
    statement.assumptions = none ∧ count = claimable.size ∧
    statement.subjects.leaves.size = count ∧ statement.subjects.leaves.toList.Nodup ∧
    ∀ a, a ∈ statement.subjects.leaves ↔ a ∈ claimable := by
  unfold auditAggregateConstantsWith at ok
  cases air : statement.assumptions with
  | some _ => rw [air] at ok; cases ok
  | none =>
    rw [air] at ok
    obtain ⟨s, ran, ok⟩ := bind_ok ok
    obtain ⟨u, checked, ok⟩ := bind_ok ok
    dsimp only at ok
    split at ok
    · cases ok
    rename_i counts
    split at ok
    · cases ok
    rename_i sizes
    cases ok
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at counts
    have size : statement.subjects.leaves.size = claimable.size := by
      by_cases he : statement.subjects.leaves.size = claimable.size
      · exact he
      · exact (sizes (bne_iff_ne.mpr he)).elim
    rw [← Array.forIn_toList] at ran checked
    let pool := claimable.foldl (fun m x => m.insert x) (Std.HashSet.emptyWithCapacity claimable.size)
    obtain ⟨_, _, nd, sub, mem⟩ := scan (pool := pool) (by
      intro a v
      dsimp only
      repeat' split
      all_goals refine ⟨_, rfl, ?_⟩
      all_goals simp_all [pool, Std.HashSet.contains_iff_mem]) ran counts.1.1 counts.1.2
    have all := (missing (seen := s.1) (by
      intro a v
      dsimp only
      repeat' split
      all_goals refine ⟨_, rfl, ?_⟩
      all_goals simp_all [Std.HashSet.contains_iff_mem]) checked counts.2).2
    refine ⟨rfl, rfl, size, nd, ?_⟩
    intro a
    constructor
    · intro h
      have inside := (sub a (Array.mem_toList_iff.mpr h)).2
      simpa [pool, ← Array.foldl_toList, pool_mem] using inside
    · intro h
      simpa [mem] using all a (Array.mem_toList_iff.mpr h)

/-- The public audit uses the environment's own claimability policy. -/
theorem auditAggregateConstants_coverage {env : Ixon.Env} {statement : CheckEnvTrees} {count : Nat}
    (ok : auditAggregateConstants env statement = .ok count) :
    statement.assumptions = none ∧ count = (IxVM.ClaimHarness.claimableConsts env).size ∧
    statement.subjects.leaves.size = count ∧ statement.subjects.leaves.toList.Nodup ∧
    ∀ a, a ∈ statement.subjects.leaves ↔ a ∈ IxVM.ClaimHarness.claimableConsts env :=
  auditAggregateConstantsWith_coverage ok

end Aggr

#guard_kernel_axioms Aggr.auditAggregateConstantsWith_coverage [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Aggr.auditAggregateConstants_coverage [propext, Classical.choice, Quot.sound]
