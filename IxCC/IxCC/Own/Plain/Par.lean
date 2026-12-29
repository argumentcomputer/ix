import IxCC.Src.NatMap

/-! # Deterministic LPT-Balanced Parallel Primitives for `IxCC.Own.Plain`

Provides worker-pool (`Task.spawn`) parallel combinators over index ranges
(`0 .. n - 1`) and persistent binary-trie maps (`Src.NatMap α`), each with
a kernel-proved propositional equality theorem showing exact identity with
the corresponding sequential definition for every worker count `workers`
(strictly inside `[propext, Classical.choice, Quot.sound]`).

Key primitives:
- `parMapRangeWeighted`: LPT load-balanced `workers`-way map over `0 .. n - 1`.
- `parAllRange`: `workers`-way parallel universal predicate over `0 .. n - 1`.
- `parSumRange`: `workers`-way parallel `Nat` sum over `0 .. n - 1`.
- `parExceptRange`: `workers`-way parallel `Except ε Unit` check returning the
  exact first `.error` in ascending `0 .. n - 1` order.
- `parMapWithKeyNatMap` / `parMapNatMap`: LPT load-balanced `workers`-way map
  over `Src.NatMap α` preserving exact trie shape (including empty internal
  nodes) with zero `[Inhabited]` requirements. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.Par

/-! ## LPT load-balanced range parallelism -/

/-- Longest-processing-time-first (LPT) assignment of indices `0 .. n - 1` into
`w` worker buckets ordered by descending `weight`. Every index `i < n` is placed
into one bucket so heavy functions spread across distinct workers. -/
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

/-- Exact deterministic equivalence of `parMapRangeWeighted`. -/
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

/-- Parallel universal predicate over `0 .. n - 1`, provably equal to `(List.range n).all p`. -/
def parAllRange (workers : Nat) (weight : Nat → Nat) (n : Nat) (p : Nat → Bool) : Bool :=
  if workers ≤ 1 || n ≤ 1 then
    (List.range n).all p
  else
    (parMapRangeWeighted workers weight n p).toList.all id

theorem parAllRange_eq (workers : Nat) (weight : Nat → Nat) (n : Nat) (p : Nat → Bool) :
    parAllRange workers weight n p = (List.range n).all p := by
  unfold parAllRange
  split
  · rfl
  · rw [parMapRangeWeighted_eq, Array.toList_map, List.toList_toArray, List.all_map]
    rfl

/-- Parallel `Nat` sum over `0 .. n - 1`, provably equal to `(List.range n).foldl (fun a i => a + f i) 0`. -/
def parSumRange (workers : Nat) (weight : Nat → Nat) (n : Nat) (f : Nat → Nat) : Nat :=
  if workers ≤ 1 || n ≤ 1 then
    (List.range n).foldl (fun acc i => acc + f i) 0
  else
    (parMapRangeWeighted workers weight n f).foldl (· + ·) 0

theorem parSumRange_eq (workers : Nat) (weight : Nat → Nat) (n : Nat) (f : Nat → Nat) :
    parSumRange workers weight n f = (List.range n).foldl (fun acc i => acc + f i) 0 := by
  unfold parSumRange
  split
  · rfl
  · rw [parMapRangeWeighted_eq, ← Array.foldl_toList, Array.toList_map, List.toList_toArray,
      List.foldl_map]

/-- Return the first `.error e` in a list of `Except ε Unit` results, or `.ok ()`. -/
def firstError {ε : Type} : List (Except ε Unit) → Except ε Unit
  | [] => .ok ()
  | .error e :: _ => .error e
  | .ok () :: rest => firstError rest

/-- Evaluate `f` on `0 .. n - 1` in parallel and return the first `.error` in ascending index order. -/
def parExceptRange {ε : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → Except ε Unit) : Except ε Unit :=
  if workers ≤ 1 || n ≤ 1 then
    firstError ((List.range n).map f)
  else
    firstError (parMapRangeWeighted workers weight n f).toList

theorem parExceptRange_eq {ε : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → Except ε Unit) :
    parExceptRange workers weight n f = firstError ((List.range n).map f) := by
  unfold parExceptRange
  split
  · rfl
  · rw [parMapRangeWeighted_eq, Array.toList_map, List.toList_toArray]

/-! ## Prefix extension invariant for trie-order parallel maps -/

/-- `b` extends `a`: every element of `a` appears at the same index in `b`. -/
def ArrayExtends {α : Type} (a b : Array α) : Prop :=
  a.size ≤ b.size ∧ ∀ i, i < a.size → b[i]? = a[i]?

theorem arrayExtends_refl {α : Type} (a : Array α) : ArrayExtends a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem arrayExtends_trans {α : Type} {a b c : Array α}
    (h1 : ArrayExtends a b) (h2 : ArrayExtends b c) : ArrayExtends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi =>
    (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem arrayExtends_push {α : Type} (a : Array α) (x : α) : ArrayExtends a (a.push x) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

theorem getElem?_push_size {α : Type} (a : Array α) (x : α) :
    (a.push x)[a.size]? = some x := by
  simp

/-! ## LPT-balanced parallel map over `Src.NatMap` preserving exact trie shape -/

/-- Structural trie map passing each entry's reconstructed key (`k` with bit weight `w`). -/
def mapWithKeyAux {α β : Type} (f : Nat → α → β) : Nat → Nat → Src.NatMap α → Src.NatMap β
  | _, _, .leaf => .leaf
  | k, w, .node v z o =>
    .node (v.map (f k)) (mapWithKeyAux f k (2 * w) z) (mapWithKeyAux f (k + w) (2 * w) o)

theorem mapWithKeyAux_const {α β : Type} (f : α → β) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      mapWithKeyAux (fun _ x => f x) k w m = m.map f
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    simp only [mapWithKeyAux, Src.NatMap.map, mapWithKeyAux_const f k (2 * w) z,
      mapWithKeyAux_const f (k + w) (2 * w) o]

/-- Collect all `(key, val)` entries of `m` in exact preorder `(v, z, o)`. -/
def collectKeyEntriesAux {α : Type} :
    Nat → Nat → Src.NatMap α → Array (Nat × α) → Array (Nat × α)
  | _, _, .leaf, acc => acc
  | k, w, .node v z o, acc =>
    let acc1 := match v with | some x => acc.push (k, x) | none => acc
    let acc2 := collectKeyEntriesAux k (2 * w) z acc1
    collectKeyEntriesAux (k + w) (2 * w) o acc2

theorem collectKeyEntriesAux_extends {α : Type} :
    ∀ (k w : Nat) (m : Src.NatMap α) (acc : Array (Nat × α)),
      ArrayExtends acc (collectKeyEntriesAux k w m acc)
  | _, _, .leaf, acc => arrayExtends_refl acc
  | k, w, .node v z o, acc => by
    simp only [collectKeyEntriesAux]
    have h1 : ArrayExtends acc (match v with | some x => acc.push (k, x) | none => acc) := by
      cases v with
      | none => exact arrayExtends_refl acc
      | some x => exact arrayExtends_push acc (k, x)
    exact arrayExtends_trans h1
      (arrayExtends_trans (collectKeyEntriesAux_extends k (2 * w) z _)
        (collectKeyEntriesAux_extends (k + w) (2 * w) o _))

/-- Rebuild the exact trie shape of `m` consuming mapped entries from `res` in preorder. -/
def rebuildKeyEntriesAux {α β : Type} (f : Nat → α → β) (res : Array (Option β)) :
    Nat → Nat → Src.NatMap α → Nat → Src.NatMap β × Nat
  | _, _, .leaf, pos => (.leaf, pos)
  | k, w, .node v z o, pos =>
    match v with
    | none =>
      let (z', p1) := rebuildKeyEntriesAux f res k (2 * w) z pos
      let (o', p2) := rebuildKeyEntriesAux f res (k + w) (2 * w) o p1
      (.node none z' o', p2)
    | some x =>
      let y := match res[pos]? with | some (some r) => r | _ => f k x
      let (z', p1) := rebuildKeyEntriesAux f res k (2 * w) z (pos + 1)
      let (o', p2) := rebuildKeyEntriesAux f res (k + w) (2 * w) o p1
      (.node (some y) z' o', p2)

private theorem rebuildKeyEntriesAux_eq {α β : Type} (f : Nat → α → β)
    (full : Array (Nat × α)) (res : Array (Option β))
    (hres : ∀ (i : Nat) k x, full[i]? = some (k, x) → res[i]? = some (some (f k x))) :
    ∀ (k w : Nat) (m : Src.NatMap α) (acc : Array (Nat × α)),
      ArrayExtends (collectKeyEntriesAux k w m acc) full →
      rebuildKeyEntriesAux f res k w m acc.size =
        (mapWithKeyAux f k w m, (collectKeyEntriesAux k w m acc).size)
  | _, _, .leaf, _, _ => rfl
  | k, w, .node v z o, acc, hext => by
    cases v with
    | none =>
      simp only [collectKeyEntriesAux] at hext ⊢
      have hzo := collectKeyEntriesAux_extends (k + w) (2 * w) o (collectKeyEntriesAux k (2 * w) z acc)
      have hz := rebuildKeyEntriesAux_eq f full res hres k (2 * w) z acc (arrayExtends_trans hzo hext)
      have ho := rebuildKeyEntriesAux_eq f full res hres (k + w) (2 * w) o
        (collectKeyEntriesAux k (2 * w) z acc) hext
      simp only [rebuildKeyEntriesAux, mapWithKeyAux, Option.map_none, hz, ho]
    | some x =>
      simp only [collectKeyEntriesAux] at hext ⊢
      let acc1 := acc.push (k, x)
      have h1z := collectKeyEntriesAux_extends k (2 * w) z acc1
      have hzo := collectKeyEntriesAux_extends (k + w) (2 * w) o (collectKeyEntriesAux k (2 * w) z acc1)
      have h1full : ArrayExtends acc1 full := arrayExtends_trans h1z (arrayExtends_trans hzo hext)
      have hposLt : acc.size < acc1.size := by simp [acc1]
      have hfullAt : full[acc.size]? = some (k, x) := by
        rw [h1full.2 acc.size hposLt]
        exact getElem?_push_size acc (k, x)
      have hresAt : res[acc.size]? = some (some (f k x)) := hres acc.size k x hfullAt
      have hz := rebuildKeyEntriesAux_eq f full res hres k (2 * w) z acc1 (arrayExtends_trans hzo hext)
      have ho := rebuildKeyEntriesAux_eq f full res hres (k + w) (2 * w) o
        (collectKeyEntriesAux k (2 * w) z acc1) hext
      have hsz1 : acc1.size = acc.size + 1 := by simp [acc1]
      rw [hsz1] at hz
      simp only [rebuildKeyEntriesAux, mapWithKeyAux, Option.map_some, hresAt, hz, ho, acc1]

theorem natMap_map_map {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ (m : Src.NatMap α), (m.map f).map g = m.map (fun x => g (f x))
  | .leaf => rfl
  | .node v z o => by
    cases v <;> simp [Src.NatMap.map, natMap_map_map f g z, natMap_map_map f g o]

theorem map_mapWithKeyAux {α β γ : Type} (f : α → β) (g : Nat → β → γ) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      mapWithKeyAux g k w (m.map f) = mapWithKeyAux (fun k x => g k (f x)) k w m
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    cases v <;> simp [Src.NatMap.map, mapWithKeyAux,
      map_mapWithKeyAux f g k (2 * w) z, map_mapWithKeyAux f g (k + w) (2 * w) o]

theorem mapWithKeyAux_map {α β γ : Type} (f : Nat → α → β) (g : β → γ) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      (mapWithKeyAux f k w m).map g = mapWithKeyAux (fun k x => g (f k x)) k w m
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    cases v <;> simp [Src.NatMap.map, mapWithKeyAux,
      mapWithKeyAux_map f g k (2 * w) z, mapWithKeyAux_map f g (k + w) (2 * w) o]

private def ValidOptScatter {α β : Type} (entries : Array (Nat × α)) (f : Nat → α → β)
    (a : Array (Option β)) : Prop :=
  ∀ (i : Nat) (v : β), a[i]? = some (some v) → ∃ k x, entries[i]? = some (k, x) ∧ v = f k x

private theorem validOptScatter_replicate {α β : Type} (entries : Array (Nat × α))
    (f : Nat → α → β) (n : Nat) : ValidOptScatter entries f (Array.replicate n none) := by
  intro i v h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

private theorem validOptScatter_set! {α β : Type} (entries : Array (Nat × α))
    (f : Nat → α → β) (a : Array (Option β)) (ha : ValidOptScatter entries f a)
    (idx k : Nat) (x : α) (hget : entries[idx]? = some (k, x)) :
    ValidOptScatter entries f (a.set! idx (some (f k x))) := by
  intro i v h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  by_cases heq : idx = i
  · subst heq
    simp only [↓reduceIte] at h
    split at h
    · cases h; exact ⟨k, x, hget, rfl⟩
    · cases h
  · simp only [heq, ↓reduceIte] at h
    exact ha i v h

private theorem validOptScatter_foldl_pairs {α β : Type} (entries : Array (Nat × α))
    (f : Nat → α → β) (ps : List (Nat × β))
    (hp : ∀ p ∈ ps, ∃ k x, entries[p.1]? = some (k, x) ∧ p.2 = f k x)
    (init : Array (Option β)) (hinit : ValidOptScatter entries f init) :
    ValidOptScatter entries f (ps.foldl (fun a (i, v) => a.set! i (some v)) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨k, x, hget, hv⟩ := hp p (List.mem_cons_self ..)
    have hnext : ValidOptScatter entries f (init.set! p.1 (some p.2)) := by
      rw [hv]
      exact validOptScatter_set! entries f init hinit p.1 k x hget
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hnext

private theorem validOptScatter_foldl_tasks {α β : Type} (entries : Array (Nat × α))
    (f : Nat → α → β) (ts : List (Task (Array (Nat × β))))
    (ht : ∀ t ∈ ts, ∀ p ∈ t.get.toList, ∃ k x, entries[p.1]? = some (k, x) ∧ p.2 = f k x)
    (init : Array (Option β)) (hinit : ValidOptScatter entries f init) :
    ValidOptScatter entries f (ts.foldl (fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)) init) := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons t rest ih =>
    rw [List.foldl_cons]
    have ht0 := ht t (List.mem_cons_self ..)
    have hnext : ValidOptScatter entries f (t.get.foldl (init := init) fun a (i, v) => a.set! i (some v)) := by
      rw [← Array.foldl_toList]
      exact validOptScatter_foldl_pairs entries f t.get.toList ht0 init hinit
    exact ih (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) _ hnext

private theorem rebuildKeyEntriesAux_of_valid {α β : Type} (f : Nat → α → β)
    (full : Array (Nat × α)) (res : Array (Option β))
    (hres : ValidOptScatter full f res) :
    ∀ (k w : Nat) (m : Src.NatMap α) (acc : Array (Nat × α)),
      ArrayExtends (collectKeyEntriesAux k w m acc) full →
      rebuildKeyEntriesAux f res k w m acc.size =
        (mapWithKeyAux f k w m, (collectKeyEntriesAux k w m acc).size)
  | _, _, .leaf, _, _ => rfl
  | k, w, .node v z o, acc, hext => by
    cases v with
    | none =>
      simp only [collectKeyEntriesAux] at hext ⊢
      have hzo := collectKeyEntriesAux_extends (k + w) (2 * w) o (collectKeyEntriesAux k (2 * w) z acc)
      have hz := rebuildKeyEntriesAux_of_valid f full res hres k (2 * w) z acc (arrayExtends_trans hzo hext)
      have ho := rebuildKeyEntriesAux_of_valid f full res hres (k + w) (2 * w) o
        (collectKeyEntriesAux k (2 * w) z acc) hext
      simp only [rebuildKeyEntriesAux, mapWithKeyAux, Option.map_none, hz, ho]
    | some x =>
      simp only [collectKeyEntriesAux] at hext ⊢
      let acc1 := acc.push (k, x)
      have h1z := collectKeyEntriesAux_extends k (2 * w) z acc1
      have hzo := collectKeyEntriesAux_extends (k + w) (2 * w) o (collectKeyEntriesAux k (2 * w) z acc1)
      have h1full : ArrayExtends acc1 full := arrayExtends_trans h1z (arrayExtends_trans hzo hext)
      have hposLt : acc.size < acc1.size := by simp [acc1]
      have hfullAt : full[acc.size]? = some (k, x) := by
        rw [h1full.2 acc.size hposLt]
        exact getElem?_push_size acc (k, x)
      have hy : (match res[acc.size]? with | some (some r) => r | _ => f k x) = f k x := by
        cases hr : res[acc.size]? with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some r =>
            obtain ⟨k', x', hk', hr'⟩ := hres acc.size r hr
            rw [hfullAt] at hk'
            rcases Prod.mk.inj (Option.some.inj hk') with ⟨rfl, rfl⟩
            exact hr'
      have hz := rebuildKeyEntriesAux_of_valid f full res hres k (2 * w) z acc1 (arrayExtends_trans hzo hext)
      have ho := rebuildKeyEntriesAux_of_valid f full res hres (k + w) (2 * w) o
        (collectKeyEntriesAux k (2 * w) z acc1) hext
      have hsz1 : acc1.size = acc.size + 1 := by simp [acc1]
      rw [hsz1] at hz
      simp only [rebuildKeyEntriesAux, mapWithKeyAux, Option.map_some, hy, hz, ho, acc1]

/-- Deterministic `workers`-way LPT-balanced parallel map over `Src.NatMap α` with key,
preserving exact trie shape and slicing each worker's inputs disjointly so workers do not
share the full `entries` array. Provably equal to `mapWithKeyAux f 0 1 m`. -/
def parMapWithKeyNatMap {α β : Type} (workers : Nat) (weight : Nat → α → Nat)
    (f : Nat → α → β) (m : Src.NatMap α) : Src.NatMap β :=
  if workers ≤ 1 then
    mapWithKeyAux f 0 1 m
  else
    let entries := collectKeyEntriesAux 0 1 m #[]
    if entries.size ≤ 1 then
      mapWithKeyAux f 0 1 m
    else
      let w := min workers entries.size
      let buckets := balanceBuckets w entries.size
        (fun i => match entries[i]? with | some (k, x) => weight k x | none => 0)
      let slices : Array (Array (Nat × Nat × α)) :=
        buckets.map fun idxs =>
          idxs.foldl (init := Array.mkEmpty idxs.size) fun acc i =>
            match entries[i]? with
            | some (k, x) => acc.push (i, k, x)
            | none => acc
      let tasks : Array (Task (Array (Nat × β))) :=
        slices.map fun sl => Task.spawn fun _ => sl.map fun (i, k, x) => (i, f k x)
      let results : Array (Option β) :=
        tasks.foldl (init := Array.replicate entries.size none) fun acc t =>
          t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
      (rebuildKeyEntriesAux f results 0 1 m 0).1

private theorem slice_foldl_mem {α : Type} (entries : Array (Nat × α))
    (idxs : List Nat) (init : Array (Nat × Nat × α))
    (hinit : ∀ p ∈ init.toList, entries[p.1]? = some (p.2.1, p.2.2)) :
    ∀ p ∈ (idxs.foldl (fun acc i =>
      match entries[i]? with | some (k, x) => acc.push (i, k, x) | none => acc) init).toList,
      entries[p.1]? = some (p.2.1, p.2.2) := by
  induction idxs generalizing init with
  | nil => exact hinit
  | cons idx rest ih =>
    simp only [List.foldl_cons]
    cases hget : entries[idx]? with
    | none => exact ih init hinit
    | some kx =>
      apply ih (init.push (idx, kx.1, kx.2))
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with h0 | rfl
      · exact hinit p h0
      · exact hget

theorem parMapWithKeyNatMap_eq {α β : Type} (workers : Nat) (weight : Nat → α → Nat)
    (f : Nat → α → β) (m : Src.NatMap α) :
    parMapWithKeyNatMap workers weight f m = mapWithKeyAux f 0 1 m := by
  unfold parMapWithKeyNatMap
  split
  · rfl
  · dsimp only
    split
    · rfl
    · let entries := collectKeyEntriesAux 0 1 m #[]
      let buckets := balanceBuckets (min workers entries.size) entries.size
        (fun i => match entries[i]? with | some (k, x) => weight k x | none => 0)
      let slices := buckets.map fun idxs =>
        idxs.foldl (init := Array.mkEmpty idxs.size) fun acc i =>
          match entries[i]? with
          | some (k, x) => acc.push (i, k, x)
          | none => acc
      let tasks := slices.map fun sl => Task.spawn fun _ => sl.map fun (i, k, x) => (i, f k x)
      let results := tasks.foldl (init := Array.replicate entries.size none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
      have hvalid : ValidOptScatter entries f results := by
        change ValidOptScatter entries f (tasks.foldl (init := Array.replicate entries.size none) fun acc t =>
          t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v))
        rw [← Array.foldl_toList]
        apply validOptScatter_foldl_tasks entries f tasks.toList _ _ (validOptScatter_replicate entries f entries.size)
        intro t ht p hp
        have ht' : t ∈ (slices.map fun sl => Task.spawn fun _ => sl.map fun (i, k, x) => (i, f k x)).toList := ht
        rw [Array.toList_map] at ht'
        obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ht'
        change p ∈ (sl.map fun (i, k, x) => (i, f k x)).toList at hp
        rw [Array.toList_map] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hsl' : sl ∈ (buckets.map fun idxs =>
            idxs.foldl (init := Array.mkEmpty idxs.size) fun acc i =>
              match entries[i]? with | some (k, x) => acc.push (i, k, x) | none => acc).toList := hsl
        rw [Array.toList_map] at hsl'
        obtain ⟨idxs, _, rfl⟩ := List.mem_map.mp hsl'
        rw [← Array.foldl_toList] at hq
        have hmem := slice_foldl_mem entries idxs.toList (Array.mkEmpty idxs.size)
          (fun _ h => by simp at h) q hq
        exact ⟨q.2.1, q.2.2, hmem, rfl⟩
      have hrb := rebuildKeyEntriesAux_of_valid f entries results hvalid 0 1 m #[] (arrayExtends_refl entries)
      change (rebuildKeyEntriesAux f results 0 1 m (#[] : Array (Nat × α)).size).1 = mapWithKeyAux f 0 1 m
      rw [hrb]

/-- Deterministic `workers`-way LPT-balanced parallel map over `Src.NatMap α`,
preserving exact trie shape. Provably equal to `m.map f`. -/
def parMapNatMap {α β : Type} (workers : Nat) (weight : α → Nat)
    (f : α → β) (m : Src.NatMap α) : Src.NatMap β :=
  parMapWithKeyNatMap workers (fun _ x => weight x) (fun _ x => f x) m

theorem parMapNatMap_eq {α β : Type} (workers : Nat) (weight : α → Nat)
    (f : α → β) (m : Src.NatMap α) :
    parMapNatMap workers weight f m = m.map f := by
  unfold parMapNatMap
  rw [parMapWithKeyNatMap_eq, mapWithKeyAux_const]

end IxCC.Own.Plain.Par
