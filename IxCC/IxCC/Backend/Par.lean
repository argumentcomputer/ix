import IxCC.X86.Layout.Tunnel
import IxCC.X86.Layout.Linearize
import IxCC.X86.Layout.RelaxShortK
import IxCC.X86.CheckK
import IxCC.X86.CompactK
import IxCC.X86.BlockSharing

/-!
# Deterministic Parallel x86 Layout, Validation, Encoding & Decoding (`IxCC.Backend.Par`)

Provides cost-balanced contiguous-slice and LPT-weighted `Task.spawn` parallel
twins for the x86 backend passes used by `Backend.layPar` and `Backend.finishPar`,
every one with a kernel-proved propositional equality theorem (`=`):

1. `tunnelPar` (`tunnelPar_eq`): eliminates `blockMap` construction (`O(1)` array
   chase) and tunnels blocks in parallel across cost-balanced slices.
2. `orderProducePar` (`orderProducePar_eq`): LPT-weighted parallel per-group
   `groupHotCold` block ordering across functions.
3. `orderCheckPar` (`orderCheckPar_eq`) & `linearizePar` (`linearizePar_eq`) →
   `layoutRunPar` (`layoutRunPar_eq`): parallel `placedClosed` + `O(1)` array
   renumbering and branch inversion across cost-balanced slices.
4. `checkKPar` (`checkKPar_eq`): parallel `Block.wellFormedK` & `instructionsValidK`.
5. `encodeCompactPar` (`encodeCompactPar_eq`): parallel per-block x86 instruction
   encoding (`encodeBlockWith`) across cost-balanced slices, followed by
   deterministic sequential offset assignment & `rel32`/`rel8` relocation patching.
6. `checkWithPar` (`checkWithPar_eq`) & `streamEncodePar` (`streamEncodePar_eq`):
   parallel `indexBlockWith` sizing + parallel per-block x86 stream decoding
   (`Decode.decodeWindowAt`) validation across cost-balanced slices.
-/

set_option autoImplicit false

namespace IxCC.Backend.Par

open IxCC.X86 IxCC.X86.Layout IxCC.X86.Compact IxCC.X86.Encode IxCC.X86.EncodeCompact
open IxCC.X86.Stream IxCC.X86.StreamCompact

/-! ## Cost-Balanced Contiguous-Slice Parallel Primitives -/

/-- Binary-search the first index `i ∈ [lo, hi]` with `pref[i]! ≥ target`. -/
private def lowerBoundArr (pref : Array Nat) (lo hi target : Nat) : Nat := Id.run do
  let mut l := lo
  let mut r := hi
  for _ in [:64] do
    if l ≥ r then break
    let mid := (l + r) >>> 1
    if pref[mid]?.getD 0 < target then l := mid + 1 else r := mid
  return l

private def costBalancedIntervalsAux (pref : Array Nat) (total w n : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | _, 0, cur => [(cur, n)]
  | _, 1, cur => [(cur, n)]
  | k, rem + 2, cur =>
      let target := (total * k) / w
      let raw := lowerBoundArr pref cur n target
      let hi := min n (max cur raw)
      (cur, hi) :: costBalancedIntervalsAux pref total w n (k + 1) (rem + 1) hi

/-- Partition `[0, n)` into `w` contiguous intervals `(lo, hi)` balanced by
cumulative `cost` prefix sums. -/
def costBalancedIntervals (w n : Nat) (cost : Nat → Nat) : List (Nat × Nat) :=
  if w ≤ 1 || n ≤ 1 then [(0, n)]
  else
    let effW := min w n
    let pref : Array Nat := Id.run do
      let mut p := Array.mkEmpty (n + 1)
      p := p.push 0
      let mut acc := 0
      for i in [:n] do
        acc := acc + max 1 (cost i)
        p := p.push acc
      return p
    let total := pref[n]?.getD 0
    costBalancedIntervalsAux pref total effW n 1 effW 0

/-- Contiguous partition invariant covering `[cur, n)`. -/
private inductive Contiguous : Nat → Nat → List (Nat × Nat) → Prop where
  | single {cur n : Nat} (hle : cur ≤ n) : Contiguous cur n [(cur, n)]
  | cons {cur hi n : Nat} {rest : List (Nat × Nat)}
      (h1 : cur ≤ hi) (h2 : hi ≤ n) (hrest : Contiguous hi n rest) :
      Contiguous cur n ((cur, hi) :: rest)

private theorem costBalancedIntervalsAux_contiguous (pref : Array Nat) (total w n : Nat) :
    ∀ (rem k cur : Nat), cur ≤ n →
      Contiguous cur n (costBalancedIntervalsAux pref total w n k rem cur)
  | 0, _, cur, hle => .single hle
  | 1, _, cur, hle => .single hle
  | rem + 2, k, cur, hle => by
      unfold costBalancedIntervalsAux
      dsimp only
      let hi := min n (max cur (lowerBoundArr pref cur n ((total * k) / w)))
      have h1 : cur ≤ hi := by simp [hi]; omega
      have h2 : hi ≤ n := Nat.min_le_left _ _
      exact .cons h1 h2 (costBalancedIntervalsAux_contiguous pref total w n (rem + 1) (k + 1) hi h2)

private theorem costBalancedIntervals_contiguous (w n : Nat) (cost : Nat → Nat) :
    Contiguous 0 n (costBalancedIntervals w n cost) := by
  unfold costBalancedIntervals
  split
  · exact .single (Nat.zero_le n)
  · exact costBalancedIntervalsAux_contiguous _ _ _ n _ 1 0 (Nat.zero_le n)

/-- Tail-recursive array map over `[lo, hi)`. -/
def mapRangeAux {α : Type} (f : Nat → α) (lo hi : Nat) (acc : Array α) : Array α :=
  if lo < hi then mapRangeAux f (lo + 1) hi (acc.push (f lo)) else acc
termination_by hi - lo

private theorem mapRangeAux_toList {α : Type} (f : Nat → α) (lo hi : Nat) (acc : Array α) :
    (mapRangeAux f lo hi acc).toList = acc.toList ++ (List.range' lo (hi - lo)).map f := by
  unfold mapRangeAux
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    rw [mapRangeAux_toList f (lo + 1) hi (acc.push (f lo))]
    have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.map_cons, Array.toList_push, List.append_assoc,
      List.singleton_append]
  · simp only [hlt, ↓reduceIte]
    have h0 : hi - lo = 0 := by omega
    simp [h0]
termination_by hi - lo

private theorem foldl_append_arrays_toList {α : Type} (xss : List (Array α)) (acc : Array α) :
    (xss.foldl (fun a b => a ++ b) acc).toList = acc.toList ++ (xss.map Array.toList).flatten := by
  induction xss generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
      rw [ih, Array.toList_append, List.append_assoc]

private theorem mkEmpty_toList {α : Type} (c : Nat) : (Array.mkEmpty c : Array α).toList = [] := by
  simp [Array.mkEmpty]

private theorem arr_getElem!_eq {α : Type} [Inhabited α] (a : Array α) {i : Nat} (h : i < a.size) :
    a[i]! = a[i] := by
  simp only [Array.getElem!_eq_getD, Array.getD, h, ↓reduceDIte]
  rfl

private theorem contiguous_mapRange_flatten {α : Type} (f : Nat → α) :
    ∀ {cur n : Nat} {ivs : List (Nat × Nat)},
      Contiguous cur n ivs →
      (ivs.map fun (lo, hi) => (mapRangeAux f lo hi (Array.mkEmpty (hi - lo))).toList).flatten =
        (List.range' cur (n - cur)).map f
  | cur, n, _, .single _ => by
      simp [mapRangeAux_toList]
  | cur, n, _, @Contiguous.cons _ hi _ rest h1 h2 hrest => by
      rw [List.map_cons, List.flatten_cons]
      dsimp only
      rw [mapRangeAux_toList, mkEmpty_toList, List.nil_append,
        contiguous_mapRange_flatten f hrest, ← List.map_append]
      have hr : List.range' cur (hi - cur) ++ List.range' hi (n - hi) = List.range' cur (n - cur) := by
        have h := List.range'_append (s := cur) (m := hi - cur) (n := n - hi) (step := 1)
        have hadd : cur + 1 * (hi - cur) = hi := by omega
        have hsum : (hi - cur) + (n - hi) = n - cur := by omega
        rw [hadd, hsum] at h
        exact h
      rw [hr]

/-- Deterministic `workers`-way parallel map over `0 .. n - 1` partitioned into
cost-balanced contiguous slices (`Task.spawn`). Zero scatter or `Option` overhead.
Provably equal to `(List.range n).toArray.map f`. -/
def parMapRangeBalanced {α : Type} (workers : Nat) (cost : Nat → Nat) (n : Nat) (f : Nat → α) :
    Array α :=
  if workers ≤ 1 || n ≤ 1 then
    mapRangeAux f 0 n (Array.mkEmpty n)
  else
    let ivs := (costBalancedIntervals workers n cost).toArray
    let tasks : Array (Task (Array α)) :=
      ivs.map fun (lo, hi) => Task.spawn fun _ => mapRangeAux f lo hi (Array.mkEmpty (hi - lo))
    tasks.foldl (init := Array.mkEmpty n) fun acc t => acc ++ t.get

theorem parMapRangeBalanced_eq {α : Type} (workers : Nat) (cost : Nat → Nat) (n : Nat)
    (f : Nat → α) :
    parMapRangeBalanced workers cost n f = (List.range n).toArray.map f := by
  unfold parMapRangeBalanced
  split
  · apply Array.ext'
    rw [mapRangeAux_toList, mkEmpty_toList]
    simp [List.range_eq_range']
  · dsimp only
    apply Array.ext'
    rw [← Array.foldl_toList, Array.toList_map, List.toList_toArray]
    have hfold :
        ∀ (ts : List (Nat × Nat)) (acc : Array α),
          (ts.map fun (lo, hi) => Task.spawn fun _ => mapRangeAux f lo hi (Array.mkEmpty (hi - lo))).foldl
              (fun acc t => acc ++ t.get) acc =
          (ts.map fun (lo, hi) => mapRangeAux f lo hi (Array.mkEmpty (hi - lo))).foldl
              (fun a b => a ++ b) acc := by
      intro ts
      induction ts with
      | nil => intro acc; rfl
      | cons p rest ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          exact ih _
    rw [hfold, foldl_append_arrays_toList, mkEmpty_toList, List.nil_append, List.map_map]
    change ((costBalancedIntervals workers n cost).map fun (lo, hi) =>
      (mapRangeAux f lo hi (Array.mkEmpty (hi - lo))).toList).flatten = _
    rw [contiguous_mapRange_flatten f (costBalancedIntervals_contiguous workers n cost)]
    simp [List.range_eq_range']

/-- Tail-recursive boolean `all` over `[lo, hi)`. -/
def allRangeAux (p : Nat → Bool) (lo hi : Nat) : Bool :=
  if lo < hi then p lo && allRangeAux p (lo + 1) hi else true
termination_by hi - lo

private theorem allRangeAux_eq (p : Nat → Bool) (lo hi : Nat) :
    allRangeAux p lo hi = (List.range' lo (hi - lo)).all p := by
  unfold allRangeAux
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    rw [allRangeAux_eq p (lo + 1) hi]
    have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.all_cons]
  · simp only [hlt, ↓reduceIte]
    have h0 : hi - lo = 0 := by omega
    simp [h0]
termination_by hi - lo

private theorem contiguous_allRange (p : Nat → Bool) :
    ∀ {cur n : Nat} {ivs : List (Nat × Nat)},
      Contiguous cur n ivs →
      ivs.all (fun (lo, hi) => allRangeAux p lo hi) = (List.range' cur (n - cur)).all p
  | cur, n, _, .single _ => by
      simp [allRangeAux_eq]
  | cur, n, _, @Contiguous.cons _ hi _ rest h1 h2 hrest => by
      rw [List.all_cons]
      dsimp only
      rw [allRangeAux_eq, contiguous_allRange p hrest, ← List.all_append]
      have hr : List.range' cur (hi - cur) ++ List.range' hi (n - hi) = List.range' cur (n - cur) := by
        have h := List.range'_append (s := cur) (m := hi - cur) (n := n - hi) (step := 1)
        have hadd : cur + 1 * (hi - cur) = hi := by omega
        have hsum : (hi - cur) + (n - hi) = n - cur := by omega
        rw [hadd, hsum] at h
        exact h
      rw [hr]

/-- Deterministic `workers`-way parallel `all` over `0 .. n - 1` partitioned into
cost-balanced contiguous slices (`Task.spawn`). Provably equal to
`(List.range n).all p`. -/
def parAllRangeBalanced (workers : Nat) (cost : Nat → Nat) (n : Nat) (p : Nat → Bool) : Bool :=
  if workers ≤ 1 || n ≤ 1 then
    allRangeAux p 0 n
  else
    let ivs := (costBalancedIntervals workers n cost).toArray
    let tasks : Array (Task Bool) :=
      ivs.map fun (lo, hi) => Task.spawn fun _ => allRangeAux p lo hi
    tasks.all Task.get

theorem parAllRangeBalanced_eq (workers : Nat) (cost : Nat → Nat) (n : Nat) (p : Nat → Bool) :
    parAllRangeBalanced workers cost n p = (List.range n).all p := by
  unfold parAllRangeBalanced
  split
  · rw [allRangeAux_eq, Nat.sub_zero, ← List.range_eq_range']
  · dsimp only
    rw [← Array.all_toList, Array.toList_map, List.toList_toArray, List.all_map]
    have hfn : (Task.get ∘ fun x : Nat × Nat => Task.spawn fun _ => allRangeAux p x.1 x.2) =
        fun x : Nat × Nat => allRangeAux p x.1 x.2 := by
      funext ⟨lo, hi⟩; rfl
    rw [hfn, contiguous_allRange p (costBalancedIntervals_contiguous workers n cost),
      Nat.sub_zero, ← List.range_eq_range']

/-! ## LPT-Weighted Array Map (for Heterogeneous Layout Groups) -/

private def balanceBuckets (w n : Nat) (weight : Nat → Nat) : Array (Array Nat) :=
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
      · rename_i hlt; cases hi; exact ⟨hlt, rfl⟩
      · cases hi
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_mapIdx, Array.getElem_map]
      cases h : scattered[i]? with
      | none => rfl
      | some o =>
          cases o with
          | none => rfl
          | some v =>
              obtain ⟨_, hv⟩ := hvalid i v h
              exact hv

/-! ## `blockMap` Direct Array Equivalence -/

private theorem blockMap_foldl_getElem? (bs : List Block) :
    ∀ (base : Nat) (acc : NatMap Block) (i : Nat),
      (∀ k, acc.get? k = if k < base then acc.get? k else none) →
      ((bs.zipIdx base).foldl (fun m (b, idx) => m.insert idx b) acc).get? i =
        if i < base then acc.get? i else bs[i - base]? := by
  induction bs with
  | nil =>
      intro base acc i hacc
      simp only [List.zipIdx_nil, List.foldl_nil]
      by_cases hlt : i < base
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, List.getElem?_nil]
        have hi := hacc i
        simp only [hlt, ↓reduceIte] at hi
        exact hi
  | cons b rest ih =>
      intro base acc i hacc
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hacc' : ∀ k, (acc.insert base b).get? k =
          if k < base + 1 then (acc.insert base b).get? k else none := by
        intro k
        by_cases hlt : k < base + 1
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
          have hne : compare base k ≠ .eq := by
            intro h
            have := Nat.compare_eq_eq.mp h
            omega
          simp only [hne, ↓reduceIte]
          rw [← Std.TreeMap.get?_eq_getElem?, hacc k]
          have hge : ¬ k < base := by omega
          simp [hge]
      rw [ih (base + 1) (acc.insert base b) i hacc']
      by_cases hlt : i < base
      · have hlt1 : i < base + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte]
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        have hne : compare base i ≠ .eq := by
          intro h
          have := Nat.compare_eq_eq.mp h
          omega
        simp only [hne, ↓reduceIte, ← Std.TreeMap.get?_eq_getElem?]
      · by_cases heq : i = base
        · subst heq
          have hlt1 : i < i + 1 := Nat.lt_succ_self i
          have hnot : ¬ i < i := Nat.lt_irrefl i
          simp only [hlt1, hnot, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero]
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
          simp
        · have hnot1 : ¬ i < base + 1 := by omega
          simp only [hlt, hnot1, ↓reduceIte]
          have hsub : i - base = (i - (base + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]

/-- `(blockMap p).get? i = p.blocks[i]?` for every block index `i`. -/
theorem blockMap_get?_eq (p : Program) (i : Nat) :
    (blockMap p).get? i = p.blocks[i]? := by
  unfold blockMap
  have h := blockMap_foldl_getElem? p.blocks.toList 0 {} i (fun k => by simp)
  simpa using h

/-! ## 1. Parallel Tunnelling (`tunnelPar`) -/

/-- Follow empty jump blocks using direct `O(1)` array indexing on `blocks`. -/
def chaseArr (blocks : Array Block) : Nat → BlockId → BlockId
  | 0, t => t
  | fuel + 1, t =>
      match blocks[t.toNat]?.bind emptyJump? with
      | some u => chaseArr blocks fuel u
      | none => t

private theorem chaseArr_eq_chase (p : Program) :
    ∀ (fuel : Nat) (t : BlockId), chaseArr p.blocks fuel t = chase (blockMap p) fuel t
  | 0, _ => rfl
  | fuel + 1, t => by
      simp only [chaseArr, chase, blockMap_get?_eq]
      cases p.blocks[t.toNat]?.bind emptyJump? with
      | none => rfl
      | some u => exact chaseArr_eq_chase p fuel u

def tunnelTerminatorArr (blocks : Array Block) (fuel : Nat) : Terminator → Terminator
  | .jump t => .jump (chaseArr blocks fuel t)
  | .branch producer args condition yes no _ =>
      .branch producer args condition (chaseArr blocks fuel yes) (chaseArr blocks fuel no)
  | t => t

private theorem tunnelTerminatorArr_eq (p : Program) (fuel : Nat) (t : Terminator) :
    tunnelTerminatorArr p.blocks fuel t = tunnelTerminator (blockMap p) fuel t := by
  cases t <;> simp [tunnelTerminatorArr, tunnelTerminator, chaseArr_eq_chase]

/-- Parallel `X86.Layout.tunnel`: avoids `blockMap` construction completely
(`O(1)` array lookups) and tunnels all blocks across `workers` threads
(falling back to a single-thread array scan when `blocks.size < 32768` so
small programs incur zero task-spawn overhead). -/
def tunnelPar (workers : Nat) (p : Program) : Program :=
  let fuel := p.blocks.size
  let w := if p.blocks.size < 32768 then 1 else workers
  let blocks := parMapRangeBalanced w (fun _ => 1) p.blocks.size fun i =>
    let b := p.blocks[i]!
    { b with terminator := tunnelTerminatorArr p.blocks fuel b.terminator }
  { p with blocks }

theorem tunnelPar_eq (workers : Nat) (p : Program) :
    tunnelPar workers p = X86.Layout.tunnel p := by
  unfold tunnelPar X86.Layout.tunnel
  dsimp only
  rw [parMapRangeBalanced_eq]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hlt : i < p.blocks.size := by simpa using hi1
    have hb : p.blocks[i]! = p.blocks[i] := arr_getElem!_eq p.blocks hlt
    simp [hb, tunnelTerminatorArr_eq]

/-! ## 2. Parallel Block Order Oracle (`orderProducePar`) -/

/-- LPT-weighted parallel `Order.produce`: runs per-group `groupHotCold` across
`workers` threads weighted by group block count. -/
def orderProducePar (workers : Nat) (p : Program) (s : Shape) : Order :=
  let m := blockMap p
  let seen := reachable p s.roots
  let split := (parMapArrWeighted workers (fun g => g.count + 1) s.groups.toArray (groupHotCold m seen)).toList
  let hots := split.map (·.1)
  let colds := (split.map (·.2)).flatten
  if colds.isEmpty then hots else hots ++ [colds]

theorem orderProducePar_eq (workers : Nat) (p : Program) (s : Shape) :
    orderProducePar workers p s = X86.Layout.Order.produce p s := by
  unfold orderProducePar X86.Layout.Order.produce
  dsimp only
  rw [parMapArrWeighted_eq, Array.toList_map, List.toList_toArray]

/-! ## 3. Parallel `Order.check` & `linearize` (`layoutRunPar`) -/

private def blockTargetsPlacedPar (hasPlaced : Nat → Bool) (blk : Block) : Bool :=
  blk.instructions.all (fun | .call t => hasPlaced t.toNat | _ => true) &&
    match blk.terminator with
    | .jump t | .tailCall t => hasPlaced t.toNat
    | .branch _ _ _ yes no _ => hasPlaced yes.toNat && hasPlaced no.toNat
    | .ret | .externBlob _ => true

private theorem blockTargetsPlacedPar_eq (hasPlaced : Nat → Bool) (blk : Block) :
    blockTargetsPlacedPar hasPlaced blk = blk.targets.all (fun t => hasPlaced t.toNat) := by
  have hcalls : ∀ (is : List Instr) (f : Instr → Option BlockId),
      (∀ i, f i = match i with | .call t => some t | _ => none) →
      is.all (fun | .call t => hasPlaced t.toNat | _ => true) =
        (is.filterMap f).all (fun t => hasPlaced t.toNat) := by
    intro is f hf
    induction is with
    | nil => rfl
    | cons i is ih =>
        rw [List.all_cons, List.filterMap_cons, hf i]
        cases i <;> simp [ih]
  unfold blockTargetsPlacedPar Block.targets
  rw [List.all_append, ← Array.all_toList, ← hcalls blk.instructions.toList _ (fun i => by cases i <;> rfl)]
  cases blk.terminator <;> simp only [List.all_cons, List.all_nil, Bool.and_true]

/-- Parallel `placedClosed` over cost-balanced slices of `p.blocks`. -/
def placedClosedPar (workers : Nat) (p : Program) (placed : NatSet) : Bool :=
  parAllRangeBalanced workers
    (fun i => match p.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
    p.blocks.size
    fun b =>
      match p.blocks[b]? with
      | none => true
      | some blk => !placed.contains b || blockTargetsPlacedPar placed.contains blk

private def buildPlacedArr (n : Nat) (xs : List Nat) : NatSet × Array Bool :=
  xs.foldl (init := (({} : NatSet), Array.replicate n false)) fun (s, arr) b =>
    (s.insert b, if b < arr.size then arr.set! b true else arr)

private theorem buildPlacedArr_foldl (n : Nat) :
    ∀ (xs : List Nat) (s : NatSet) (arr : Array Bool),
      arr.size = n →
      (∀ k, k < n → arr[k]? = some (s.contains k)) →
      let res := xs.foldl (init := (s, arr)) fun (s, arr) b =>
        (s.insert b, if b < arr.size then arr.set! b true else arr)
      res.1 = xs.foldl (fun acc b => acc.insert b) s ∧
      res.2.size = n ∧
      ∀ k, k < n → res.2[k]? = some (res.1.contains k) := by
  intro xs
  induction xs with
  | nil =>
      intro s arr hsz hget
      exact ⟨rfl, hsz, hget⟩
  | cons b rest ih =>
      intro s arr hsz hget
      simp only [List.foldl_cons]
      have hsz1 : (if b < arr.size then arr.set! b true else arr).size = n := by
        split <;> simp [hsz]
      have hget1 : ∀ k, k < n →
          (if b < arr.size then arr.set! b true else arr)[k]? = some ((s.insert b).contains k) := by
        intro k hk
        rw [Std.TreeSet.contains_insert]
        by_cases hbk : b = k
        · subst hbk
          have hblt : b < arr.size := by omega
          simp only [hblt, ↓reduceIte, Std.ReflCmp.compare_self, beq_self_eq_true, Bool.true_or,
            Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        · have hne : (compare b k == Ordering.eq) = false := by
            cases hc : compare b k with
            | eq => exact absurd (Nat.compare_eq_eq.mp hc) hbk
            | lt => rfl
            | gt => rfl
          simp only [hne, Bool.false_or]
          split
          · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
            simp only [hbk, ↓reduceIte]
            exact hget k hk
          · exact hget k hk
      exact ih (s.insert b) (if b < arr.size then arr.set! b true else arr) hsz1 hget1

private theorem buildPlacedArr_spec (n : Nat) (xs : List Nat) :
    (buildPlacedArr n xs).1 = xs.foldl (fun acc b => acc.insert b) {} ∧
    (buildPlacedArr n xs).2.size = n ∧
    ∀ k, k < n → (buildPlacedArr n xs).2[k]? = some ((buildPlacedArr n xs).1.contains k) :=
  buildPlacedArr_foldl n xs {} (Array.replicate n false) (by simp)
    (fun k hk => by simp [hk])

private def buildPosArr (n : Nat) (xs : List (Nat × Nat)) : NatMap Nat × Array Nat :=
  xs.foldl (init := (({} : NatMap Nat), (List.range n).toArray)) fun (m, arr) (b, i) =>
    (m.insert b i, if b < arr.size then arr.set! b i else arr)

private theorem buildPosArr_foldl (n : Nat) :
    ∀ (xs : List (Nat × Nat)) (m : NatMap Nat) (arr : Array Nat),
      arr.size = n →
      (∀ k, k < n → arr[k]? = some ((m.get? k).getD k)) →
      let res := xs.foldl (init := (m, arr)) fun (m, arr) (b, i) =>
        (m.insert b i, if b < arr.size then arr.set! b i else arr)
      res.1 = xs.foldl (fun acc (b, i) => acc.insert b i) m ∧
      res.2.size = n ∧
      ∀ k, k < n → res.2[k]? = some ((res.1.get? k).getD k) := by
  intro xs
  induction xs with
  | nil =>
      intro m arr hsz hget
      exact ⟨rfl, hsz, hget⟩
  | cons p rest ih =>
      intro m arr hsz hget
      obtain ⟨b, i⟩ := p
      simp only [List.foldl_cons]
      have hsz1 : (if b < arr.size then arr.set! b i else arr).size = n := by
        split <;> simp [hsz]
      have hget1 : ∀ k, k < n →
          (if b < arr.size then arr.set! b i else arr)[k]? = some (((m.insert b i).get? k).getD k) := by
        intro k hk
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        by_cases hbk : b = k
        · subst hbk
          have hblt : b < arr.size := by omega
          simp only [hblt, ↓reduceIte, Std.ReflCmp.compare_self, Option.getD_some,
            Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        · have hne : compare b k ≠ .eq := fun h => hbk (Nat.compare_eq_eq.mp h)
          simp only [hne, ↓reduceIte, ← Std.TreeMap.get?_eq_getElem?]
          split
          · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
            simp only [hbk, ↓reduceIte]
            exact hget k hk
          · exact hget k hk
      exact ih (m.insert b i) (if b < arr.size then arr.set! b i else arr) hsz1 hget1

private theorem buildPosArr_spec (n : Nat) (xs : List (Nat × Nat)) :
    (buildPosArr n xs).1 = xs.foldl (fun acc (b, i) => acc.insert b i) {} ∧
    (buildPosArr n xs).2.size = n ∧
    ∀ k, k < n → (buildPosArr n xs).2[k]? = some (((buildPosArr n xs).1.get? k).getD k) :=
  buildPosArr_foldl n xs {} (List.range n).toArray (by simp)
    (fun k hk => by simp [hk])

/-- Parallel `Order.check` using `coldSetOfShape`, a flat contention-free
`placedArr : Array Bool` (zero `TreeMap` atomic RC traffic across worker
threads), and parallel `placedClosed` over cost-balanced block slices. -/
def orderCheckPar (workers : Nat) (p : Program) (s : Shape) (o : Order) : Bool :=
  let seen := reachable p s.roots
  let flat := o.flatten
  let placedPair := buildPlacedArr p.blocks.size flat
  let placed := placedPair.1
  let placedArr := placedPair.2
  let hasPlaced (k : Nat) : Bool :=
    match placedArr[k]? with | some b => b | none => placed.contains k
  let tailOk : Bool :=
    match o.drop s.groups.length with
    | [] => o.length == s.groups.length
    | [coldTail] =>
        let coldSet := coldSetOfShape s
        coldTail.all coldSet.contains
    | _ => false
  tailOk &&
  placed.size == flat.length &&
  flat.all (· < p.blocks.size) &&
  (s.groups.zip o).all (fun (g, bs) =>
    bs.all g.contains &&
      match g.entry with
      | some e => !seen.contains e || bs.head? == some e
      | none => true) &&
  seen.toList.all hasPlaced &&
  hasPlaced p.entry.toNat &&
  parAllRangeBalanced (if p.blocks.size < 32768 then 1 else workers)
    (fun i => match p.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
    p.blocks.size
    fun b =>
      match p.blocks[b]? with
      | none => true
      | some blk => !hasPlaced b || blockTargetsPlacedPar hasPlaced blk

/-- Parallel `X86.Layout.linearize`: uses `O(1)` block-array and unboxed
`posArr : Array Nat` lookups (skipping `blockMap` and `Option` boxing) and
rewrites all blocks across `workers` threads. -/
def linearizePar (workers : Nat) (p : Program) (order : List Nat) : Program × NatMap Nat :=
  let n := p.blocks.size
  let orderArr := order.toArray
  let posPair := buildPosArr n order.zipIdx
  let pos := posPair.1
  let posArr := posPair.2
  let rn (t : BlockId) : BlockId :=
    let idx := match posArr[t.toNat]? with | some v => v | none => (pos.get? t.toNat).getD t.toNat
    UInt32.ofNat idx
  let w := if orderArr.size < 32768 then 1 else workers
  let blocks := parMapRangeBalanced w
    (fun i => match orderArr[i]? with
      | some b => match p.blocks[b]? with | some blk => blk.instructions.size + 1 | none => 1
      | none => 1)
    orderArr.size
    fun i =>
      let b := orderArr[i]!
      let blk := p.blocks[b]?.getD default
      let instructions := blk.instructions.map fun
        | .call t => .call (rn t)
        | instruction => instruction
      let terminator : Terminator := match blk.terminator with
        | .jump t => .jump (rn t)
        | .tailCall t => .tailCall (rn t)
        | .ret => .ret
        | .externBlob k => .externBlob k
        | .branch producer args c yes no _ =>
            let yes := rn yes
            let no := rn no
            if yes.toNat == i + 1 && no.toNat != i + 1 then .branch producer args c.negate no yes .fall
            else if no.toNat == i + 1 then .branch producer args c yes no .fall
            else .branch producer args c yes no
      ({ instructions, terminator } : Block)
  ({ blocks, entry := rn p.entry }, pos)

/-- Parallel `X86.Layout.run`: `orderCheckPar` + `linearizePar`. -/
def layoutRunPar (workers : Nat) (p : Program) (s : Shape) (o : Order) :
    Except String (Program × NatMap Nat) :=
  if orderCheckPar workers p s o then pure (linearizePar workers p o.flatten)
  else throw "layout: the block order fails its check"

/-! ## 4. Parallel `Program.checkK` (`checkKPar`) -/

/-- Parallel `Program.checkK`: validates `Block.wellFormedK` (and on failure,
`Block.instructionsValidK`) across `workers` cost-balanced slices. -/
def checkKPar (workers : Nat) (program : Program) : Except ValidationError Checked :=
  let n := program.blocks.size
  let cost (i : Nat) : Nat := match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1
  let wf : Bool :=
    !program.blocks.isEmpty && decide (n < 2 ^ 32) && decide (program.entry.toNat < n) &&
    parAllRangeBalanced workers cost n fun i =>
      match program.blocks[i]? with
      | some b => Block.wellFormedK n b
      | none => true
  if hwf : wf = true then
    have hwfK : program.wellFormedK = true := by
      unfold Program.wellFormedK
      dsimp only [wf] at hwf
      rw [parAllRangeBalanced_eq] at hwf
      have hall : program.blocks.toList.all (Block.wellFormedK program.blocks.size) =
          (List.range program.blocks.size).all fun i =>
            match program.blocks[i]? with | some b => Block.wellFormedK program.blocks.size b | none => true := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        constructor
        · intro h i hi
          have hlt : i < program.blocks.size := List.mem_range.mp hi
          rw [Array.getElem?_eq_getElem hlt]
          exact h program.blocks[i] (Array.getElem_mem_toList hlt)
        · intro h b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hlt : i < program.blocks.size := by simpa using hi
          have hgi := h i (List.mem_range.mpr hlt)
          rw [Array.getElem?_eq_getElem hlt] at hgi
          simpa using hgi
      dsimp only
      rw [Array.isEmpty_toList, Array.length_toList, hall]
      exact hwf
    .ok ⟨program, program.wellFormedK_eq ▸ hwfK⟩
  else
    let insOk := parAllRangeBalanced workers cost n fun i =>
      match program.blocks[i]? with
      | some b => Block.instructionsValidK b
      | none => true
    if insOk then .error .malformedControl else .error .malformedInstruction

/-! ## 5. Parallel Compact x86 Encoding (`encodeCompactPar`) -/

/-- Parallel per-block x86 instruction encoding (`encodeBlockWith`) across
`workers` cost-balanced slices, followed by deterministic sequential slot/block
offset assignment, byte concatenation, and `rel32`/`rel8` relocation patching.
Provably bit-exact with `EncodeCompact.encodeKWith` (`encodeCompactPar_eq`). -/
def encodeCompactPar (workers : Nat) (checked : Checked) (plan : EncodingPlan) :
    Except Encode.Error Encode.Output := do
  let n := checked.program.blocks.size
  if (List.range n).any (fun index => (plan.at index).padBefore == 1) then
    throw .malformedControl
  let chunks : Array EncodeCompact.Chunk :=
    parMapRangeBalanced workers
      (fun i => match checked.program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
      n
      fun index => encodeBlockWith (plan.at index) checked.program.blocks[index]!
  let slotOffsets := layoutSlots chunks
  let blockOffsets : Array Nat := (List.range n).toArray.map fun index =>
    slotOffsets[index]! + (plan.at index).padBefore
  let mut text := concatenateChunks chunks
  let mut relocations : Array Encode.Relocation := #[]
  for fixup in locatedCompactFixups chunks slotOffsets do
    match fixup.target with
    | .intrinsic intrinsic =>
        relocations := relocations.push
          { offset := fixup.offset, symbol := intrinsicSymbol intrinsic }
    | .block target =>
        let some targetOffset := blockOffsets[target.toNat]?
          | throw (.missingBlock target)
        match fixup.width with
        | .rel32 =>
            let afterPatch := fixup.offset + 4
            let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned32 displacement then
              text ← patchSigned32 text fixup.offset displacement
            else
              throw (Encode.Error.displacementOutOfRange afterPatch targetOffset)
        | .rel8 =>
            let afterPatch := fixup.offset + 1
            let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned8 displacement then
              text ← patchSigned8 text fixup.offset displacement
            else
              throw (Encode.Error.displacementOutOfRange afterPatch targetOffset)
  return { text, blockOffsets, relocations }

theorem encodeCompactPar_eq (workers : Nat) (checked : Checked) (plan : EncodingPlan) :
    encodeCompactPar workers checked plan = EncodeCompact.encodeKWith checked plan := by
  rw [EncodeCompact.encodeKWith_eq]
  unfold encodeCompactPar EncodeCompact.encodeWith
  simp only [parMapRangeBalanced_eq]
  split
  · rfl
  · congr 1

/-! ## 6. Parallel Compact Stream Validation (`checkWithPar`, `streamEncodePar`) -/

private def decodesFastPar (text : ByteArray) (offset : Nat) (operation : Decode.Operation) (length : Nat) : Bool :=
  Decode.decodeWindowAt text offset == some ⟨operation, length⟩

private def targets32Par (program : Program) (idx : CompactIndex) (text : ByteArray) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) : Bool :=
  let targetOffset := idx.starts[target.toNat]?.getD 0
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned32 ((targetOffset : Int) - (offset + length)) &&
    decodesFastPar text offset (operation (displacement (offset + length) targetOffset)) length

private def targets8Par (program : Program) (idx : CompactIndex) (text : ByteArray) (offset : Nat)
    (operation : UInt8 → Decode.Operation) (target : BlockId) : Bool :=
  let targetOffset := idx.starts[target.toNat]?.getD 0
  decide (target.toNat < program.blocks.size) &&
    Encode.fitsSigned8 ((targetOffset : Int) - (offset + 2)) &&
    decodesFastPar text offset (operation (displacement8 (offset + 2) targetOffset)) 2

private def fallsPar (program : Program) (idx : CompactIndex) (offset : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < program.blocks.size) && idx.slots[target.toNat]?.getD 0 == offset

private def nopPadMatchesPar (text : ByteArray) (offset pad : Nat) : Bool :=
  decide (pad ≠ 1) && nopLengthsMatch decodesFastPar text offset (nopLengths pad)

private def instructionPar (program : Program) (idx : CompactIndex) (text : ByteArray)
    (externals : ExternalTargets) (offset : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => targets32Par program idx text offset .call 5 target
  | .callRuntime intrinsic =>
      match externals intrinsic with
      | none => decodesFastPar text offset (.call 0) 5
      | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
          decodesFastPar text offset (.call (externalDisplacement (offset + 5) target)) 5
  | .fused producer pargs consumer cargs =>
      let size := (Encode.encodeOp producer pargs).size
      decodesFastPar text offset (.op producer pargs) size &&
        decodesFastPar text (offset + size) (.op consumer cargs) (Encode.encodeOp consumer cargs).size
  | .chain first rest => rowsMatch decodesFastPar text offset (first :: rest)
  | _ => decodesFastPar text offset (Encode.instructionOperation instruction) (instructionSize instruction)

private def terminatorPar (program : Program) (idx : CompactIndex) (enc : BlockEnc)
    (text : ByteArray) (offset : Nat) : Terminator → Bool
  | .jump target =>
      if enc.jmpFall then fallsPar program idx offset target
      else if enc.jmpShort then targets8Par program idx text offset .jump8 target
      else targets32Par program idx text offset .jump 5 target
  | .tailCall target =>
      if enc.jmpShort then targets8Par program idx text offset .jump8 target
      else targets32Par program idx text offset .jump 5 target
  | .ret => decodesFastPar text offset .ret 1
  | .externBlob k => bytesMatchList text offset k.bytesList
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeOp producer args).size
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8Par program idx text (offset + size) (.branch8 condition) yes
        else targets32Par program idx text (offset + size) (.branch condition) 6 yes
      let jmpOk := if enc.jmpShort then targets8Par program idx text (offset + size + jccLen) .jump8 no
        else targets32Par program idx text (offset + size + jccLen) .jump 5 no
      decodesFastPar text offset (.op producer args) size && jccOk && jmpOk
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeOp producer args).size
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8Par program idx text (offset + size) (.branch8 condition) yes
        else targets32Par program idx text (offset + size) (.branch condition) 6 yes
      decodesFastPar text offset (.op producer args) size && jccOk && fallsPar program idx (offset + size + jccLen) no

private def blockPar (program : Program) (plan : EncodingPlan) (idx : CompactIndex)
    (output : Encode.Output) (externals : ExternalTargets) (blockIndex : Nat) : Bool :=
  match program.blocks[blockIndex]? with
  | none => false
  | some block =>
      let enc := plan.at blockIndex
      let slot := idx.slots[blockIndex]?.getD 0
      let start := idx.starts[blockIndex]?.getD 0
      let indexedBlock := idx.blocks[blockIndex]?.getD default
      nopPadMatchesPar output.text slot enc.padBefore &&
        (!enc.jmpFall || !block.instructions.isEmpty) &&
        (List.range block.instructions.size).all (fun index =>
          match block.instructions[index]? with
          | none => false
          | some instruction => instructionPar program idx output.text externals
              (start + indexedBlock.positions[index]?.getD 0) instruction) &&
        terminatorPar program idx enc output.text (start + indexedBlock.bodyBytes) block.terminator

/-- Build `CompactIndex` with parallel per-block `indexBlockWith` sizing across
`workers` cost-balanced slices, then sequential prefix sum of slot sizes. -/
def buildCompactIndexPar (workers : Nat) (program : Program) (plan : EncodingPlan) : CompactIndex :=
  let n := program.blocks.size
  let indexed :=
    parMapRangeBalanced workers
      (fun i => match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
      n
      fun i => indexBlockWith (plan.at i) program.blocks[i]!
  let pos := ((indexed.toList.map (·.slotBytes)).scanl (· + ·) 0).toArray
  let slots := pos.pop
  let starts := (List.range n).toArray.map fun i =>
    slots[i]?.getD 0 + (plan.at i).padBefore
  ⟨indexed, slots, starts, pos[indexed.size]?.getD 0⟩

theorem buildCompactIndexPar_eq (workers : Nat) (program : Program) (plan : EncodingPlan) :
    buildCompactIndexPar workers program plan = buildCompactIndex program plan := by
  unfold buildCompactIndexPar buildCompactIndex
  dsimp only
  rw [parMapRangeBalanced_eq]
  have hidx :
      ((List.range program.blocks.size).toArray.map fun i =>
        indexBlockWith (plan.at i) program.blocks[i]!) =
      (program.blocks.toList.zipIdx.map fun (block, i) => indexBlockWith (plan.at i) block).toArray := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hlt : i < program.blocks.size := by simpa using hi1
      have hb : program.blocks[i]! = program.blocks[i] := arr_getElem!_eq program.blocks hlt
      simp [hb]
  rw [hidx]
  rfl

private def relocationsPar (program : Program) (idx : CompactIndex) : Array Encode.Relocation :=
  ((program.blocks.toList.zipIdx).flatMap fun (block, blockIndex) =>
    let start := idx.starts[blockIndex]?.getD 0
    let positions := (idx.blocks[blockIndex]?.getD default).positions
    block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
      match instruction with
      | .callRuntime intrinsic => some {
          offset := start + positions[instructionIndex]?.getD 0 + 1
          symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
      | _ => none).toArray

/-- Parallel `StreamCompact.checkWithStreamK`: builds `CompactIndex` in parallel,
checks header/offsets/relocations, then decodes and verifies every block across
`workers` cost-balanced slices. -/
def checkWithPar (workers : Nat) (program : Program) (plan : EncodingPlan)
    (output : Encode.Output) (externals : ExternalTargets := unresolved) : Bool :=
  let idx := buildCompactIndexPar workers program plan
  let cost (i : Nat) : Nat := match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1
  decide (idx.textBytes < UInt64.size) &&
    output.text.size == idx.textBytes &&
    output.blockOffsets == idx.starts &&
    output.relocations == relocationsPar program idx &&
    parAllRangeBalanced workers cost program.blocks.size (blockPar program plan idx output externals)

/-! ## Proofs for Remaining Parallel Passes -/

theorem placedClosedPar_eq (workers : Nat) (p : Program) (placed : NatSet) :
    placedClosedPar workers p placed = placedClosed p placed := by
  unfold placedClosedPar placedClosed
  rw [parAllRangeBalanced_eq]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h pair hmem
    obtain ⟨blk, b⟩ := pair
    have hget : p.blocks[b]? = some blk := by
      simpa only [Array.getElem?_toList] using List.mk_mem_zipIdx_iff_getElem?.mp hmem
    have hlt : b < p.blocks.size := (Array.getElem?_eq_some_iff.mp hget).1
    have hb := h b (List.mem_range.mpr hlt)
    rw [hget] at hb
    simpa [blockTargetsPlacedPar_eq] using hb
  · intro h b hb
    have hlt : b < p.blocks.size := List.mem_range.mp hb
    have hget : p.blocks[b]? = some p.blocks[b] := Array.getElem?_eq_getElem hlt
    rw [hget]
    have hmem : (p.blocks[b], b) ∈ p.blocks.toList.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?]
      simp
    simpa [blockTargetsPlacedPar_eq] using h (p.blocks[b], b) hmem

theorem orderCheckPar_eq (workers : Nat) (p : Program) (s : Shape) (o : Order) :
    orderCheckPar workers p s o = Order.check p s o := by
  unfold orderCheckPar Order.check
  have hcold : (coldSetOfShape s).contains = isColdInShape s :=
    funext (coldSetOfShape_contains s)
  obtain ⟨hplEq, hplSz, hplGet⟩ := buildPlacedArr_spec p.blocks.size o.flatten
  have hhasApp : ∀ k : Nat,
      (match (buildPlacedArr p.blocks.size o.flatten).2[k]? with
      | some b => b
      | none => (o.flatten.foldl (fun (acc : NatSet) b => acc.insert b) {}).contains k) =
      (o.flatten.foldl (fun (acc : NatSet) b => acc.insert b) {}).contains k := by
    intro k
    by_cases hlt : k < p.blocks.size
    · rw [hplGet k hlt, hplEq]
    · have hge : (buildPlacedArr p.blocks.size o.flatten).2.size ≤ k := by omega
      rw [Array.getElem?_eq_none hge]
  dsimp only
  rw [hcold, hplEq]
  simp only [hhasApp]
  have hpc :
      parAllRangeBalanced (if p.blocks.size < 32768 then 1 else workers)
        (fun i => match p.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
        p.blocks.size
        (fun b => match p.blocks[b]? with
          | none => true
          | some blk => !(o.flatten.foldl (fun (acc : NatSet) b => acc.insert b) {}).contains b ||
              blockTargetsPlacedPar (o.flatten.foldl (fun (acc : NatSet) b => acc.insert b) {}).contains blk) =
      placedClosed p (o.flatten.foldl (fun (acc : NatSet) b => acc.insert b) {}) :=
    placedClosedPar_eq (if p.blocks.size < 32768 then 1 else workers) p _
  rw [hpc]
  cases o.drop s.groups.length with
  | nil => rfl
  | cons a rest => cases rest <;> rfl

theorem linearizePar_eq (workers : Nat) (p : Program) (order : List Nat) :
    linearizePar workers p order = X86.Layout.linearize p order := by
  unfold linearizePar X86.Layout.linearize
  dsimp only
  rw [parMapRangeBalanced_eq]
  obtain ⟨hposEq, hszEq, hgetEq⟩ := buildPosArr_spec p.blocks.size order.zipIdx
  have hrn : ∀ t : BlockId,
      UInt32.ofNat
        (match (buildPosArr p.blocks.size order.zipIdx).2[t.toNat]? with
          | some v => v
          | none => ((order.zipIdx.foldl (fun (acc : NatMap Nat) (b, i) => acc.insert b i) {}).get? t.toNat).getD t.toNat) =
      UInt32.ofNat
        (((order.zipIdx.foldl (fun (acc : NatMap Nat) (b, i) => acc.insert b i) {}).get? t.toNat).getD t.toNat) := by
    intro t
    by_cases hlt : t.toNat < p.blocks.size
    · rw [hgetEq t.toNat hlt, hposEq]
    · have hge : (buildPosArr p.blocks.size order.zipIdx).2.size ≤ t.toNat := by omega
      rw [Array.getElem?_eq_none hge]
  rw [hposEq]
  congr 1
  · congr 1
    · apply Array.ext
      · simp
      · intro i hi1 hi2
        have hlt : i < order.length := by simpa using hi1
        have hbi : order.toArray[i]! = order[i] := by
          rw [arr_getElem!_eq order.toArray (by simpa using hlt)]
          rfl
        simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range, List.getElem_map,
          List.getElem_zipIdx, Nat.zero_add, hbi, blockMap_get?_eq]
        congr 1
        · apply Array.ext'
          simp only [Array.toList_map]
          apply List.map_congr_left
          intro instr _
          cases instr with
          | call t => exact congrArg Instr.call (hrn t)
          | _ => rfl
        · cases (p.blocks[order[i]]?.getD default).terminator with
          | jump t => exact congrArg Terminator.jump (hrn t)
          | tailCall t => exact congrArg Terminator.tailCall (hrn t)
          | ret => rfl
          | externBlob k => rfl
          | branch prod args c yes no reach =>
              dsimp only
              rw [hrn yes, hrn no]
    · exact hrn p.entry

theorem layoutRunPar_eq (workers : Nat) (p : Program) (s : Shape) (o : Order) :
    layoutRunPar workers p s o = X86.Layout.run p s o := by
  unfold layoutRunPar X86.Layout.run
  rw [orderCheckPar_eq, linearizePar_eq]

theorem checkKPar_eq (workers : Nat) (program : Program) :
    checkKPar workers program = program.checkK := by
  unfold checkKPar Program.checkK
  dsimp only
  have hwfEq :
      (!program.blocks.isEmpty && decide (program.blocks.size < 2 ^ 32) &&
        decide (program.entry.toNat < program.blocks.size) &&
        parAllRangeBalanced workers
          (fun i => match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
          program.blocks.size
          fun i => match program.blocks[i]? with | some b => Block.wellFormedK program.blocks.size b | none => true) =
      program.wellFormedK := by
    unfold Program.wellFormedK
    rw [parAllRangeBalanced_eq]
    have hall : (List.range program.blocks.size).all
          (fun i => match program.blocks[i]? with
            | some b => Block.wellFormedK program.blocks.size b
            | none => true) =
        program.blocks.toList.all (Block.wellFormedK program.blocks.toList.length) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro h b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hlt : i < program.blocks.size := by simpa using hi
        have hgi := h i (List.mem_range.mpr hlt)
        rw [Array.getElem?_eq_getElem hlt] at hgi
        simpa using hgi
      · intro h i hi
        have hlt : i < program.blocks.size := List.mem_range.mp hi
        rw [Array.getElem?_eq_getElem hlt]
        exact h program.blocks[i] (Array.getElem_mem_toList hlt)
    simp [Array.isEmpty_toList, Array.length_toList, hall]
  have hinsEq :
      parAllRangeBalanced workers
        (fun i => match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
        program.blocks.size
        (fun i => match program.blocks[i]? with | some b => Block.instructionsValidK b | none => true) =
      program.blocks.toList.all Block.instructionsValidK := by
    rw [parAllRangeBalanced_eq, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hlt : i < program.blocks.size := by simpa using hi
      have hgi := h i (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at hgi
      simpa using hgi
    · intro h i hi
      have hlt : i < program.blocks.size := List.mem_range.mp hi
      rw [Array.getElem?_eq_getElem hlt]
      exact h program.blocks[i] (Array.getElem_mem_toList hlt)
  by_cases hwf : program.wellFormedK = true
  · have h1 :
      (!program.blocks.isEmpty && decide (program.blocks.size < 2 ^ 32) &&
        decide (program.entry.toNat < program.blocks.size) &&
        parAllRangeBalanced workers
          (fun i => match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
          program.blocks.size
          fun i => match program.blocks[i]? with | some b => Block.wellFormedK program.blocks.size b | none => true) = true :=
      hwfEq.trans hwf
    simp only [h1, hwf, ↓reduceDIte]
  · have h1 :
      ¬ ((!program.blocks.isEmpty && decide (program.blocks.size < 2 ^ 32) &&
        decide (program.entry.toNat < program.blocks.size) &&
        parAllRangeBalanced workers
          (fun i => match program.blocks[i]? with | some b => b.instructions.size + 1 | none => 1)
          program.blocks.size
          fun i => match program.blocks[i]? with | some b => Block.wellFormedK program.blocks.size b | none => true) = true) :=
      fun hc => hwf (hwfEq.symm.trans hc)
    simp only [h1, hwf, hinsEq]

private theorem decodesFastPar_eq (text : ByteArray) (offset : Nat) (op : Decode.Operation) (len : Nat) :
    decodesFastPar text offset op len = decodes text offset op len := by
  simp only [decodesFastPar, decodes, Decode.decodeWindowAt_eq]

private theorem nopLengthsMatch_par (text : ByteArray) (offset : Nat) (lens : List Nat) :
    nopLengthsMatch decodesFastPar text offset lens = nopLengthsMatch decodes text offset lens := by
  have hdec : decodesFastPar = decodes := by
    funext t o op l
    exact decodesFastPar_eq t o op l
  rw [hdec]

private theorem nopPadMatchesPar_eq (text : ByteArray) (offset pad : Nat) :
    nopPadMatchesPar text offset pad = nopPadMatches text offset pad := by
  simp [nopPadMatchesPar, nopPadMatches, nopLengthsMatch_par]

private theorem targets32Par_eq (program : Program) (plan : EncodingPlan) (text : ByteArray)
    (offset : Nat) (op : Imm32 → Decode.Operation) (len : Nat) (target : BlockId) :
    targets32Par program (buildCompactIndex program plan) text offset op len target =
      targets32 program plan text offset op len target := by
  by_cases h : target.toNat < program.blocks.size
  · simp [targets32Par, targets32, buildCompactIndex_start program plan h, decodesFastPar_eq]
  · simp [targets32Par, targets32, h]

private theorem targets8Par_eq (program : Program) (plan : EncodingPlan) (text : ByteArray)
    (offset : Nat) (op : UInt8 → Decode.Operation) (target : BlockId) :
    targets8Par program (buildCompactIndex program plan) text offset op target =
      targets8 program plan text offset op target := by
  by_cases h : target.toNat < program.blocks.size
  · simp [targets8Par, targets8, buildCompactIndex_start program plan h, decodesFastPar_eq]
  · simp [targets8Par, targets8, h]

private theorem fallsPar_eq (program : Program) (plan : EncodingPlan) (offset : Nat) (target : BlockId) :
    fallsPar program (buildCompactIndex program plan) offset target =
      fallsWith program plan offset target := by
  by_cases h : target.toNat < program.blocks.size
  · simp [fallsPar, fallsWith, buildCompactIndex_slot program plan h]
  · simp [fallsPar, fallsWith, h]

private theorem rowsMatch_par (text : ByteArray) (offset : Nat) (parts : List (Op × List Arg)) :
    rowsMatch decodesFastPar text offset parts = rowsMatch decodes text offset parts :=
  rowsMatch_congr decodesFastPar_eq text offset parts

private theorem instructionPar_eq (program : Program) (plan : EncodingPlan) (text : ByteArray)
    (externals : ExternalTargets) (offset : Nat) (instr : Instr) :
    instructionPar program (buildCompactIndex program plan) text externals offset instr =
      instructionMatchesWith program plan text externals offset instr := by
  cases instr <;>
    simp [instructionPar, instructionMatchesWith, targets32Par_eq, decodesFastPar_eq, rowsMatch_par] <;> rfl

private theorem terminatorPar_eq (program : Program) (plan : EncodingPlan) (enc : BlockEnc)
    (text : ByteArray) (offset : Nat) (term : Terminator) :
    terminatorPar program (buildCompactIndex program plan) enc text offset term =
      terminatorMatchesWith program plan enc text offset term := by
  cases term with
  | jump _ =>
      cases enc.jmpFall <;> cases enc.jmpShort <;>
        simp [terminatorPar, terminatorMatchesWith, fallsPar_eq, targets8Par_eq, targets32Par_eq]
  | tailCall _ =>
      cases enc.jmpShort <;> simp [terminatorPar, terminatorMatchesWith, targets8Par_eq, targets32Par_eq]
  | ret => simp [terminatorPar, terminatorMatchesWith, decodesFastPar_eq]
  | externBlob _ => rfl
  | branch _ _ _ _ _ reach =>
      cases reach <;> cases enc.jccShort <;> cases enc.jmpShort <;>
        simp [terminatorPar, terminatorMatchesWith, targets8Par_eq, targets32Par_eq,
          decodesFastPar_eq, fallsPar_eq]

private theorem buildCompactIndex_block_getElem? {program : Program} {plan : EncodingPlan}
    {i : Nat} {block : Block} (found : program.blocks[i]? = some block) :
    (buildCompactIndex program plan).blocks[i]? = some (indexBlockWith (plan.at i) block) := by
  have hlt : i < program.blocks.size := (Array.getElem?_eq_some_iff.mp found).1
  have heq : program.blocks[i] = block := (Array.getElem?_eq_some_iff.mp found).2
  simp [buildCompactIndex, hlt, heq]

private theorem list_filterMap_congr {α β : Type} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filterMap_cons, h x List.mem_cons_self]
      rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_all_congr {α : Type} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, h x List.mem_cons_self]
      rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem relocationsPar_eq (program : Program) (plan : EncodingPlan) :
    relocationsPar program (buildCompactIndex program plan) = expectedRelocationsWith program plan := by
  unfold relocationsPar expectedRelocationsWith
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro pair hmem
  obtain ⟨block, blockIndex⟩ := pair
  have found : program.blocks[blockIndex]? = some block := by
    simpa only [Array.getElem?_toList] using List.mk_mem_zipIdx_iff_getElem?.mp hmem
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  simp only [buildCompactIndex_start program plan bound, Option.getD_some]
  apply list_filterMap_congr
  intro item hitem
  obtain ⟨instr, instrIdx⟩ := item
  have hinst : block.instructions[instrIdx]? = some instr := by
    simpa only [Array.getElem?_toList] using List.mk_mem_zipIdx_iff_getElem?.mp hitem
  have hlt := (Array.getElem?_eq_some_iff.mp hinst).1
  have hpos : ((buildCompactIndex program plan).blocks[blockIndex]?.getD default).positions[instrIdx]? =
      some (instructionOffset block instrIdx) := by
    rw [buildCompactIndex_block_getElem? found]
    exact indexBlockWith_position (plan.at blockIndex) block (Nat.le_of_lt hlt)
  cases instr <;> simp [hpos]

private theorem blockPar_eq (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets) (blockIndex : Nat) :
    blockPar program plan (buildCompactIndex program plan) output externals blockIndex =
      blockMatchesWith program plan output externals blockIndex := by
  unfold blockPar blockMatchesWith
  cases found : program.blocks[blockIndex]? with
  | none => rfl
  | some block =>
      have bound := (Array.getElem?_eq_some_iff.mp found).1
      have hbody : ((buildCompactIndex program plan).blocks[blockIndex]?.getD default).bodyBytes =
          instructionOffset block block.instructions.size := by
        rw [buildCompactIndex_block_getElem? found]
        exact indexBlockWith_body (plan.at blockIndex) block
      simp only [buildCompactIndex_slot program plan bound, buildCompactIndex_start program plan bound,
        Option.getD_some, hbody, nopPadMatchesPar_eq, terminatorPar_eq]
      congr 1; congr 1
      apply list_all_congr
      intro index hmem
      have hlt : index < block.instructions.size := List.mem_range.mp hmem
      have hpos : ((buildCompactIndex program plan).blocks[blockIndex]?.getD default).positions[index]? =
          some (instructionOffset block index) := by
        rw [buildCompactIndex_block_getElem? found]
        exact indexBlockWith_position (plan.at blockIndex) block (Nat.le_of_lt hlt)
      rw [hpos]
      cases block.instructions[index]? <;> simp [instructionPar_eq]

theorem checkWithPar_eq (workers : Nat) (program : Program) (plan : EncodingPlan)
    (output : Encode.Output) (externals : ExternalTargets := unresolved) :
    checkWithPar workers program plan output externals =
      checkWithStreamK program plan output externals := by
  rw [checkWithStreamK_eq program plan output externals]
  unfold checkWithPar checkWith
  dsimp only
  rw [buildCompactIndexPar_eq, buildCompactIndex_text, buildCompactIndex_starts,
    relocationsPar_eq, parAllRangeBalanced_eq]
  have hb : blockPar program plan (buildCompactIndex program plan) output externals =
      blockMatchesWith program plan output externals :=
    funext (blockPar_eq program plan output externals)
  rw [hb]

/-- Parallel compact encoder + certified parallel stream decoder/validator:
runs `encodeCompactPar` + `checkWithPar` across `workers` threads, certified
via `checkWith_sound`. Provably equal to `StreamCompact.encodeKWith`. -/
def streamEncodePar (workers : Nat) (checked : Checked) (plan : EncodingPlan) :
    Except Stream.Error (Certified checked plan) := do
  let output ← (encodeCompactPar workers checked plan).mapError Stream.Error.encoder
  if accepted : checkWithPar workers checked.program plan output = true then
    have hcheck : checkWith checked.program plan output = true := by
      have h1 := (checkWithPar_eq workers checked.program plan output).symm.trans accepted
      exact (checkWithStreamK_eq checked.program plan output).symm.trans h1
    return ⟨output, checkWith_sound hcheck⟩
  else throw .invalidStream

theorem streamEncodePar_eq (workers : Nat) (checked : Checked) (plan : EncodingPlan) :
    streamEncodePar workers checked plan = StreamCompact.encodeKWith checked plan := by
  unfold streamEncodePar StreamCompact.encodeKWith
  rw [encodeCompactPar_eq]
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw, throwThe]
  cases (EncodeCompact.encodeKWith checked plan).mapError Stream.Error.encoder with
  | error e => rfl
  | ok output =>
      dsimp only
      have hck := checkWithPar_eq workers checked.program plan output
      by_cases h : checkWithStreamK checked.program plan output = true
      · have hp : checkWithPar workers checked.program plan output = true := hck.trans h
        simp only [hp, h, ↓reduceDIte]
      · have hp : ¬ (checkWithPar workers checked.program plan output = true) :=
          fun hc => h (hck.symm.trans hc)
        simp only [hp, h]

end IxCC.Backend.Par
