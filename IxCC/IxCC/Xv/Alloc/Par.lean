import IxCC.Xv.Alloc.Apply
import IxCC.Xv.Validate.Check

/-!
# Deterministic LPT-Weighted Parallel Allocation Helpers (`IxCC.Xv.Alloc.Par`)

Provides:
1. `balanceBuckets` and `parMapRangeWeighted` (`Task.spawn` LPT worker pool) with
   exact kernel-proved propositional equivalence `parMapRangeWeighted_eq`.
2. `vfuncWeight`: block/instruction/parameter scheduling weight so large functions
   launch first across distinct workers to minimize makespan.
3. `applyProgramPar` with exact equivalence `applyProgramPar_eq_applyProgram`.
-/

set_option autoImplicit false

namespace IxCC.Xv.Alloc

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

/-- Deterministic `workers`-way parallel map over `0 .. n - 1` using LPT-balanced
worker pools (`Task.spawn`). When `workers ≤ 1` or `n ≤ 1`, runs strictly in-thread
with zero task overhead. Provably equal to `(List.range n).toArray.map f`. -/
def parMapRangeWeighted {α : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat) (f : Nat → α) :
    Array α :=
  if workers ≤ 1 || n ≤ 1 then
    (List.range n).toArray.map f
  else
    let w := min workers n
    let buckets := balanceBuckets w n weight
    let tasks : Array (Task (Array (Nat × α))) :=
      buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)
    let scattered : Array (Option α) :=
      tasks.foldl (init := Array.replicate n none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    (List.range n).toArray.map fun i =>
      match scattered[i]? with
      | some (some v) => v
      | _ => f i

private def ValidScatter {α : Type} (f : Nat → α) (a : Array (Option α)) : Prop :=
  ∀ i v, a[i]? = some (some v) → v = f i

private theorem validScatter_replicate {α : Type} (f : Nat → α) (n : Nat) :
    ValidScatter f (Array.replicate n none) := by
  intro i v h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

private theorem validScatter_set! {α : Type} (f : Nat → α) (a : Array (Option α))
    (ha : ValidScatter f a) (idx : Nat) :
    ValidScatter f (a.set! idx (some (f idx))) := by
  intro i v h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  by_cases heq : idx = i
  · subst heq
    simp only [↓reduceIte] at h
    split at h
    · cases h; rfl
    · cases h
  · simp only [heq, ↓reduceIte] at h
    exact ha i v h

private theorem validScatter_foldl_pairs {α : Type} (f : Nat → α)
    (ps : List (Nat × α)) (hp : ∀ p ∈ ps, p.2 = f p.1)
    (init : Array (Option α)) (hinit : ValidScatter f init) :
    ValidScatter f (ps.foldl (fun a (i, v) => a.set! i (some v)) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hp0 : p.2 = f p.1 := hp p (List.mem_cons_self ..)
      have hnext : ValidScatter f (init.set! p.1 (some p.2)) := by
        rw [hp0]
        exact validScatter_set! f init hinit p.1
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hnext

private theorem validScatter_foldl_tasks {α : Type} (f : Nat → α)
    (ts : List (Task (Array (Nat × α))))
    (ht : ∀ t ∈ ts, ∀ p ∈ t.get.toList, p.2 = f p.1)
    (init : Array (Option α)) (hinit : ValidScatter f init) :
    ValidScatter f (ts.foldl (fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)) init) := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons t rest ih =>
      rw [List.foldl_cons]
      have ht0 : ∀ p ∈ t.get.toList, p.2 = f p.1 := ht t (List.mem_cons_self ..)
      have hnext : ValidScatter f (t.get.foldl (init := init) fun a (i, v) => a.set! i (some v)) := by
        rw [← Array.foldl_toList]
        exact validScatter_foldl_pairs f t.get.toList ht0 init hinit
      exact ih (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) _ hnext

/-- **Exact deterministic equivalence of `parMapRangeWeighted`**: for any worker
count `workers` and weight heuristic `weight`, parallel LPT worker-pool execution
returns the exact same array as sequential `(List.range n).toArray.map f`. -/
theorem parMapRangeWeighted_eq {α : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → α) :
    parMapRangeWeighted workers weight n f = (List.range n).toArray.map f := by
  unfold parMapRangeWeighted
  split
  · rfl
  · dsimp only
    let buckets := balanceBuckets (min workers n) n weight
    let tasks := buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)
    let scattered := tasks.foldl (init := Array.replicate n none) fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    have hvalid : ValidScatter f scattered := by
      change ValidScatter f (tasks.foldl (init := Array.replicate n none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v))
      rw [← Array.foldl_toList]
      apply validScatter_foldl_tasks f tasks.toList _ _ (validScatter_replicate f n)
      intro t ht p hp
      have ht' : t ∈ (buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)).toList := ht
      rw [Array.toList_map] at ht'
      obtain ⟨idxs, _, rfl⟩ := List.mem_map.mp ht'
      change p ∈ (idxs.map fun i => (i, f i)).toList at hp
      rw [Array.toList_map] at hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      rfl
    change ((List.range n).toArray.map fun i =>
      match scattered[i]? with | some (some v) => v | _ => f i) = (List.range n).toArray.map f
    congr 1
    funext i
    cases h : scattered[i]? with
    | none => rfl
    | some o =>
        cases o with
        | none => rfl
        | some v => exact hvalid i v h

/-- Scheduling weight for Xv function `fi` in `p`: weighted by block count,
instruction count, and parameter count so high-pressure functions start first
under LPT scheduling. -/
def vfuncWeight (p : VProgram) (fi : Nat) : Nat :=
  match p.funcs[fi]? with
  | none => 0
  | some f =>
      let insts := f.blocks.foldl (init := 0) fun acc b =>
        acc + b.body.size + b.params.length + 2
      insts + f.blocks.size * 4 + f.params.length + 1

/-! ## Parallel `applyProgram` Helper & Proof -/

/-- Sequentially unwrap precomputed per-function `apply` results in function
index order, matching `applyProgram.go`'s exact first-error formatting. -/
def collectAppliedAux : List (Except String (Func Loc)) → Nat → List (Func Loc) →
    Except String (List (Func Loc))
  | [], _, acc => .ok acc.reverse
  | .error e :: _, i, _ => .error s!"function {i}: {e}"
  | .ok g :: rest, i, acc => collectAppliedAux rest (i + 1) (g :: acc)

/-- Apply allocation `outs[i]` to function `p.funcs[i]`. -/
def applyOneAt (p : VProgram) (outs : Array Output) (i : Nat) : Except String (Func Loc) :=
  match p.funcs[i]?, outs[i]? with
  | some f, some o => apply f o
  | _, _ => .error "the allocation's function count differs from the program's"

theorem applyProgram_go_eq_collectApplied (p : VProgram) (outs : Array Output)
    (hsz : outs.size = p.funcs.size) :
    ∀ (k : Nat) (_hk : k ≤ p.funcs.size) (acc : List (Func Loc)),
      collectAppliedAux
          ((List.range' k (p.funcs.size - k)).map (applyOneAt p outs))
          k acc =
        match applyProgram.go (p.funcs.toList.drop k) (outs.toList.drop k) k with
        | .error e => .error e
        | .ok gs => .ok (acc.reverse ++ gs) := by
  intro k _hk
  induction hrem : p.funcs.size - k generalizing k with
  | zero =>
      intro acc
      have heq : k = p.funcs.size := by omega
      subst heq
      rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp [hsz])]
      simp [collectAppliedAux, applyProgram.go, pure, Except.pure]
  | succ rem ih =>
      intro acc
      have hlt : k < p.funcs.size := by omega
      have hlt' : k < outs.size := by omega
      have hd1 : p.funcs.toList.drop k = p.funcs[k] :: p.funcs.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; rfl
      have hd2 : outs.toList.drop k = outs[k] :: outs.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; rfl
      rw [List.range'_succ, List.map_cons, hd1, hd2]
      simp only [applyOneAt, Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hlt']
      unfold applyProgram.go
      dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw, throwThe]
      cases h : apply p.funcs[k] outs[k] with
      | error e =>
          simp [collectAppliedAux]
      | ok g =>
          simp only [collectAppliedAux]
          rw [ih (k + 1) (by omega) (by omega) (g :: acc)]
          cases applyProgram.go (p.funcs.toList.drop (k + 1)) (outs.toList.drop (k + 1)) (k + 1) with
          | error e => rfl
          | ok gs => simp [List.reverse_cons, List.append_assoc]

/-- Deterministic LPT-weighted parallel `applyProgram`: applies per-function
allocations across `workers` threads and assembles the exact same `LProgram` (or
exact same first error) as sequential `applyProgram`. -/
def applyProgramPar (workers : Nat) (p : VProgram) (outs : List Output) :
    Except String LProgram :=
  let outArr := outs.toArray
  if outArr.size != p.funcs.size then
    applyProgram p outs
  else
    let applied := parMapRangeWeighted workers (vfuncWeight p) p.funcs.size (applyOneAt p outArr)
    match collectAppliedAux applied.toList 0 [] with
    | .error e => .error e
    | .ok funcs => .ok { funcs := ⟨funcs⟩, main := p.main, externs := p.externs }

/-- **Kernel-proved propositional equality (`applyProgramPar_eq_applyProgram`)**:
for every worker count `workers`, `VProgram` `p`, and allocation list `outs`,
`applyProgramPar workers p outs = applyProgram p outs`. -/
theorem applyProgramPar_eq_applyProgram (workers : Nat) (p : VProgram) (outs : List Output) :
    applyProgramPar workers p outs = applyProgram p outs := by
  unfold applyProgramPar
  dsimp only
  by_cases hsz : outs.length = p.funcs.size
  · have hszA : outs.toArray.size = p.funcs.size := by simpa using hsz
    have hne : (outs.toArray.size != p.funcs.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [parMapRangeWeighted_eq, Array.toList_map, List.toList_toArray, List.range_eq_range']
    have h := applyProgram_go_eq_collectApplied p outs.toArray hszA 0 (Nat.zero_le _) []
    simp only [Nat.sub_zero, List.drop_zero, List.reverse_nil, List.nil_append] at h
    rw [h]
    unfold applyProgram
    dsimp only [bind, Except.bind, pure, Except.pure]
    cases applyProgram.go p.funcs.toList outs 0 with
    | error e => rfl
    | ok gs => rfl
  · have hne : (outs.toArray.size != p.funcs.size) = true := by
      simp [bne_iff_ne, hsz]
    simp only [hne, ↓reduceIte]

end IxCC.Xv.Alloc
