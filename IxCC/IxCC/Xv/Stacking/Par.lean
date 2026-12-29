import IxCC.Xv.XlSemantics

/-!
# Deterministic LPT-Weighted Parallel Stacking Helpers (`IxCC.Xv.Stacking.Par`)

Provides:
1. `balanceBuckets` and `parMapArrWeighted` (`Task.spawn` LPT worker pool without
   `Inhabited` constraints) with exact kernel-proved propositional equivalence
   `parMapArrWeighted_eq`.
2. `lfuncWeight`: block/instruction scheduling weight for `Func Loc` so large
   functions launch first across distinct workers.
-/

set_option autoImplicit false

namespace IxCC.Xv.Stacking

/-- Longest-processing-time-first (LPT) assignment of indices `0 .. n - 1` into
`w` worker buckets ordered by descending `weight`. Heavy functions are scheduled
first across distinct workers to minimize makespan. -/
def balanceBuckets (w n : Nat) (weight : Nat → Nat) : Array (Array Nat) :=
  let ordered : Array (Nat × Nat) :=
    ((List.range n).toArray.map fun i => (i, weight i)).qsort fun a b =>
      if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let initBuckets : Array (Array Nat) := Array.replicate w #[]
  let initLoads : Array Nat := Array.replicate w 0
  let (buckets, _) := ordered.foldl (init := (initBuckets, initLoads)) fun (bs, loads) (idx, wt) =>
    let best := (List.range w).foldl (init := 0) fun b j =>
      if loads[j]?.getD 0 < loads[b]?.getD 0 then j else b
    let bs' := bs.modify best (·.push idx)
    let loads' := loads.set! best (loads[best]?.getD 0 + wt)
    (bs', loads')
  buckets

/-- Deterministic `workers`-way parallel map over an array `xs` using LPT-balanced
worker pools (`Task.spawn`). When `workers ≤ 1` or `xs.size ≤ 1`, runs strictly
in-thread with zero task overhead. Provably equal to `xs.map f`. -/
def parMapArrWeighted {α β : Type} (workers : Nat) (weight : α → Nat) (xs : Array α) (f : α → β) :
    Array β :=
  if workers ≤ 1 || xs.size ≤ 1 then
    xs.map f
  else
    let w := min workers xs.size
    let buckets := balanceBuckets w xs.size fun i =>
      if h : i < xs.size then weight xs[i] else 0
    let tasks : Array (Task (Array (Nat × β))) :=
      buckets.map fun idxs => Task.spawn fun _ =>
        idxs.filterMap fun i =>
          if h : i < xs.size then some (i, f xs[i]) else none
    let scattered : Array (Option β) :=
      tasks.foldl (init := Array.replicate xs.size none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    xs.mapIdx fun i x =>
      match scattered[i]? with
      | some (some v) => v
      | _ => f x

private def ValidScatterArr {α β : Type} (xs : Array α) (f : α → β) (a : Array (Option β)) : Prop :=
  ∀ i v, a[i]? = some (some v) → ∃ (h : i < xs.size), v = f xs[i]

private theorem validScatterArr_replicate {α β : Type} (xs : Array α) (f : α → β) (n : Nat) :
    ValidScatterArr xs f (Array.replicate n none) := by
  intro i v h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

private theorem validScatterArr_set! {α β : Type} (xs : Array α) (f : α → β)
    (a : Array (Option β)) (ha : ValidScatterArr xs f a)
    (idx : Nat) (hidx : idx < xs.size) :
    ValidScatterArr xs f (a.set! idx (some (f xs[idx]))) := by
  intro i v h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  by_cases heq : idx = i
  · subst heq
    simp only [↓reduceIte] at h
    split at h
    · cases h; exact ⟨hidx, rfl⟩
    · cases h
  · simp only [heq, ↓reduceIte] at h
    exact ha i v h

private theorem validScatterArr_foldl_pairs {α β : Type} (xs : Array α) (f : α → β)
    (ps : List (Nat × β)) (hp : ∀ p ∈ ps, ∃ (h : p.1 < xs.size), p.2 = f xs[p.1])
    (init : Array (Option β)) (hinit : ValidScatterArr xs f init) :
    ValidScatterArr xs f (ps.foldl (fun a (i, v) => a.set! i (some v)) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨hidx, hpv⟩ := hp p (List.mem_cons_self ..)
      have hnext : ValidScatterArr xs f (init.set! p.1 (some p.2)) := by
        rw [hpv]
        exact validScatterArr_set! xs f init hinit p.1 hidx
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hnext

private theorem validScatterArr_foldl_tasks {α β : Type} (xs : Array α) (f : α → β)
    (ts : List (Task (Array (Nat × β))))
    (ht : ∀ t ∈ ts, ∀ p ∈ t.get.toList, ∃ (h : p.1 < xs.size), p.2 = f xs[p.1])
    (init : Array (Option β)) (hinit : ValidScatterArr xs f init) :
    ValidScatterArr xs f (ts.foldl (fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)) init) := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons t rest ih =>
      rw [List.foldl_cons]
      have ht0 : ∀ p ∈ t.get.toList, ∃ (h : p.1 < xs.size), p.2 = f xs[p.1] :=
        ht t (List.mem_cons_self ..)
      have hnext : ValidScatterArr xs f
          (t.get.foldl (init := init) fun a (i, v) => a.set! i (some v)) := by
        rw [← Array.foldl_toList]
        exact validScatterArr_foldl_pairs xs f t.get.toList ht0 init hinit
      exact ih (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) _ hnext

/-- **Exact deterministic equivalence of `parMapArrWeighted`**: for any worker
count `workers` and weight heuristic `weight`, LPT-weighted parallel mapping
returns the exact same array as sequential `xs.map f`. -/
theorem parMapArrWeighted_eq {α β : Type} (workers : Nat) (weight : α → Nat) (xs : Array α)
    (f : α → β) :
    parMapArrWeighted workers weight xs f = xs.map f := by
  unfold parMapArrWeighted
  split
  · rfl
  · dsimp only
    let buckets := balanceBuckets (min workers xs.size) xs.size fun i =>
      if h : i < xs.size then weight xs[i] else 0
    let tasks := buckets.map fun idxs => Task.spawn fun _ =>
      idxs.filterMap fun i =>
        if h : i < xs.size then some (i, f xs[i]) else none
    let scattered := tasks.foldl (init := Array.replicate xs.size none) fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    have hvalid : ValidScatterArr xs f scattered := by
      change ValidScatterArr xs f (tasks.foldl (init := Array.replicate xs.size none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v))
      rw [← Array.foldl_toList]
      apply validScatterArr_foldl_tasks xs f tasks.toList _ _ (validScatterArr_replicate xs f xs.size)
      intro t ht p hp
      have ht' : t ∈ (buckets.map fun idxs => Task.spawn fun _ =>
          idxs.filterMap fun i => if h : i < xs.size then some (i, f xs[i]) else none).toList := ht
      rw [Array.toList_map] at ht'
      obtain ⟨idxs, _, rfl⟩ := List.mem_map.mp ht'
      change p ∈ (idxs.filterMap fun i =>
        if h : i < xs.size then some (i, f xs[i]) else none).toList at hp
      rw [Array.toList_filterMap] at hp
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
      split at hi
      · rename_i hlt
        cases hi
        exact ⟨hlt, rfl⟩
      · cases hi
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hlt : i < xs.size := by simpa using hi2
      simp only [Array.getElem_mapIdx, Array.getElem_map]
      cases h : scattered[i]? with
      | none => rfl
      | some o =>
          cases o with
          | none => rfl
          | some v =>
              obtain ⟨_, hv⟩ := hvalid i v h
              exact hv

/-- Scheduling weight for an Xl function `f`: total instructions plus blocks, so
giant functions launch first in LPT parallel stacking. -/
def lfuncWeight (f : Func Loc) : Nat :=
  f.blocks.foldl (init := f.params.length + 1) fun acc b => acc + b.body.size + 2

end IxCC.Xv.Stacking
