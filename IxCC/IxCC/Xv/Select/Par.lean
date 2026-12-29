import IxCC.Xv.Select.Branch
import IxCC.Xv.Select.Vec16

/-!
# Deterministic LPT-Weighted Parallel Instruction Selection Helpers (`IxCC.Xv.Select.Par`)

Provides:
1. `balanceBuckets` and `parMapRangeWeighted` (`Task.spawn` LPT worker pool) with
   exact propositional equivalence `parMapRangeWeighted_eq`.
2. `SelStatsOk`: proves that every `SelM` selection combinator produces the exact
   same instructions/errors regardless of `St.stats` / `St.fired`, preserves
   `St.fired` when `stats = false`, and accumulates `St.fired` additively
   (`FiredAdd`) when `stats = true`.
3. `mergeFired` with exact key-wise and `.toList` equivalence proofs for
   deterministic parallel rule-firing statistics aggregation.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select

open IxCC.Lir (VReg Label FunId Word)

/-! ## Deterministic LPT-Weighted Worker Pool -/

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

/-- Scheduling weight for LIR function `fi` in `p`: total statements plus block
count, prioritizing large functions first in LPT scheduling. -/
def lirFuncWeight (p : Lir.Program) (fi : Nat) : Nat :=
  match p.funcs[fi]? with
  | none => 0
  | some F =>
      let stmts := F.blocks.foldl (init := 0) fun acc b => acc + b.body.size + 1
      stmts + F.blocks.size + 1

/-! ## Firing-Statistics Additivity & Stats-Irrelevance for `SelM` -/

/-- Pointwise additive composition of rule-firing maps: `out` has key `k` iff
either `init` or `delta` does, with count equal to the sum of their counts. -/
def FiredAdd (init delta out : Std.TreeMap String Nat compare) : Prop :=
  ∀ k : String,
    match init[k]?, delta[k]? with
    | none, none => out[k]? = none
    | some a, none => out[k]? = some a
    | none, some b => out[k]? = some b
    | some a, some b => out[k]? = some (a + b)

/-- Merge rule-firing counts from `delta` into `acc` by adding per-rule counts. -/
def mergeFired (acc delta : Std.TreeMap String Nat compare) : Std.TreeMap String Nat compare :=
  delta.toList.foldl (init := acc) fun m (k, v) => m.insert k (m.getD k 0 + v)

theorem firedAdd_empty_right (m : Std.TreeMap String Nat compare) : FiredAdd m {} m := by
  intro k
  have he : ({} : Std.TreeMap String Nat compare)[k]? = none := by simp
  rw [he]
  cases m[k]? <;> rfl

theorem firedAdd_empty_left (m : Std.TreeMap String Nat compare) : FiredAdd {} m m := by
  intro k
  have he : ({} : Std.TreeMap String Nat compare)[k]? = none := by simp
  rw [he]
  cases m[k]? <;> rfl

private theorem treeMap_getD_eq (m : Std.TreeMap String Nat compare) (k : String) :
    m.getD k 0 = (m[k]?).getD 0 := by
  simp [Std.TreeMap.getD_eq_getD_getElem?]

theorem firedAdd_inc {init delta out : Std.TreeMap String Nat compare} (h : FiredAdd init delta out)
    (name : String) :
    FiredAdd init (delta.insert name (delta.getD name 0 + 1))
      (out.insert name (out.getD name 0 + 1)) := by
  intro k
  by_cases hk : k = name
  · subst hk
    have h1 := h k
    simp only [Std.TreeMap.getElem?_insert_self, treeMap_getD_eq]
    cases hi : init[k]? <;> cases hd : delta[k]? <;> rw [hi, hd] at h1 <;> simp [h1, Nat.add_assoc]
  · have hcmp : compare name k ≠ Ordering.eq := fun hc =>
      hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc).symm
    rw [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert]
    simp only [hcmp, ↓reduceIte]
    exact h k

private theorem foldl_mergeFired_getElem? :
    ∀ (xs : List (String × Nat)) (acc : Std.TreeMap String Nat compare),
      xs.Pairwise (fun a b => a.1 ≠ b.1) →
      ∀ k : String,
        (xs.foldl (fun m (p : String × Nat) => m.insert p.1 (m.getD p.1 0 + p.2)) acc)[k]? =
          match acc[k]?, xs.find? (fun p => p.1 == k) with
          | none, none => none
          | some a, none => some a
          | none, some p => some p.2
          | some a, some p => some (a + p.2)
  | [], acc, _, k => by
      simp only [List.foldl_nil, List.find?_nil]
      cases acc[k]? <;> rfl
  | (x, v) :: rest, acc, hpw, k => by
      rw [List.pairwise_cons] at hpw
      obtain ⟨hneq, hpwRest⟩ := hpw
      simp only [List.foldl_cons, List.find?_cons]
      rw [foldl_mergeFired_getElem? rest _ hpwRest k]
      by_cases hkx : k = x
      · subst hkx
        have hfind : rest.find? (fun p => p.1 == k) = none := by
          rw [List.find?_eq_none]
          intro p hp
          have hne : k ≠ p.1 := hneq p hp
          simp [Ne.symm hne]
        rw [hfind]
        simp only [beq_self_eq_true, Std.TreeMap.getElem?_insert_self, treeMap_getD_eq]
        cases acc[k]? <;> simp
      · have hbeq : (x == k) = false := beq_false_of_ne (Ne.symm hkx)
        have hcmp : compare x k ≠ Ordering.eq := fun hc =>
          hkx (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc).symm
        simp only [hbeq, Std.TreeMap.getElem?_insert, hcmp, ↓reduceIte]

private theorem pairwise_ne_of_distinctKeys (m : Std.TreeMap String Nat compare) :
    m.toList.Pairwise (fun a b => a.1 ≠ b.1) := by
  have hd := m.distinct_keys_toList
  exact hd.imp fun {a b} h heq => h (by simp [heq])

private theorem find?_toList_eq_getElem? (m : Std.TreeMap String Nat compare) (k : String) :
    (m.toList.find? (fun p => p.1 == k)).map Prod.snd = m[k]? := by
  have hpw := pairwise_ne_of_distinctKeys m
  cases hf : m.toList.find? (fun p => p.1 == k) with
  | none =>
      simp only [Option.map_none]
      cases hm : m[k]? with
      | none => rfl
      | some v =>
          exfalso
          have hmem : (k, v) ∈ m.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm
          have hnone := List.find?_eq_none.mp hf (k, v) hmem
          simp at hnone
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hkey : p.1 = k := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have hget : m[p.1]? = some p.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      simp [hkey] at hget ⊢
      exact hget.symm

theorem firedAdd_mergeFired (acc delta : Std.TreeMap String Nat compare) :
    FiredAdd acc delta (mergeFired acc delta) := by
  intro k
  unfold mergeFired
  rw [foldl_mergeFired_getElem? delta.toList acc (pairwise_ne_of_distinctKeys delta) k]
  have hf := find?_toList_eq_getElem? delta k
  cases hfd : delta.toList.find? (fun p => p.1 == k) with
  | none =>
      rw [hfd] at hf
      simp only [Option.map_none] at hf
      rw [← hf]
      cases acc[k]? <;> rfl
  | some p =>
      rw [hfd] at hf
      simp only [Option.map_some] at hf
      rw [← hf]
      cases acc[k]? <;> rfl

theorem firedAdd_ext {init delta out₁ out₂ : Std.TreeMap String Nat compare}
    (h₁ : FiredAdd init delta out₁) (h₂ : FiredAdd init delta out₂) :
    ∀ k : String, out₁[k]? = out₂[k]? := by
  intro k
  have hk1 := h₁ k
  have hk2 := h₂ k
  cases hi : init[k]? <;> cases hd : delta[k]? <;> rw [hi, hd] at hk1 hk2 <;> rw [hk1, hk2]

theorem firedAdd_congr_init {init₁ init₂ delta out : Std.TreeMap String Nat compare}
    (hEq : ∀ k : String, init₁[k]? = init₂[k]?) (h : FiredAdd init₁ delta out) :
    FiredAdd init₂ delta out := by
  intro k
  have hk := h k
  rw [hEq k] at hk
  exact hk

private theorem pairwise_imp_lt {α : Type} {r s t : α → α → Prop}
    (himp : ∀ a b, r a b → s a b → t a b) :
    ∀ {xs : List α}, xs.Pairwise r → xs.Pairwise s → xs.Pairwise t
  | [], _, _ => .nil
  | _ :: _, hr, hs => by
      rw [List.pairwise_cons] at hr hs ⊢
      exact ⟨fun y hy => himp _ _ (hr.1 y hy) (hs.1 y hy), pairwise_imp_lt himp hr.2 hs.2⟩

/-- Two `Std.TreeMap String Nat compare` maps with identical key lookups have
identical sorted `toList` representations. -/
theorem treeMap_toList_eq_of_getElem?_eq {m₁ m₂ : Std.TreeMap String Nat compare}
    (h : ∀ k : String, m₁[k]? = m₂[k]?) : m₁.toList = m₂.toList := by
  have hstrict : ∀ m : Std.TreeMap String Nat compare,
      m.toList.Pairwise (fun a b => compare a.1 b.1 = .lt) := fun m =>
    pairwise_imp_lt (fun a b hle hne => by
      cases hc : compare a.1 b.1
      · rfl
      · exfalso; exact hne (by simp [hc])
      · simp [hc] at hle) m.ordered_keys_toList m.distinct_keys_toList
  have h1 := hstrict m₁
  have h2 := hstrict m₂
  have hmem : ∀ p : String × Nat, p ∈ m₁.toList ↔ p ∈ m₂.toList := by
    intro ⟨k, v⟩
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.mem_toList_iff_getElem?_eq_some, h k]
  suffices ∀ (xs ys : List (String × Nat)),
      xs.Pairwise (fun a b => compare a.1 b.1 = .lt) →
      ys.Pairwise (fun a b => compare a.1 b.1 = .lt) →
      (∀ p, p ∈ xs ↔ p ∈ ys) →
      xs = ys from this m₁.toList m₂.toList h1 h2 hmem
  intro xs
  induction xs with
  | nil =>
      intro ys _ _ hm
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd ((hm y).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons x xs ih =>
      intro ys hxs hys hm
      cases ys with
      | nil => exact absurd ((hm x).mp (List.mem_cons_self ..)) (List.not_mem_nil)
      | cons y ys =>
          rw [List.pairwise_cons] at hxs hys
          have hx_in : x ∈ y :: ys := (hm x).mp (List.mem_cons_self ..)
          have hy_in : y ∈ x :: xs := (hm y).mpr (List.mem_cons_self ..)
          have hxy : x = y := by
            rcases List.mem_cons.mp hx_in with hxy | hx_tail
            · exact hxy
            · rcases List.mem_cons.mp hy_in with hyx | hy_tail
              · exact hyx.symm
              · exfalso
                have hlt1 : compare y.1 x.1 = .lt := hys.1 x hx_tail
                have hlt2 : compare x.1 y.1 = .lt := hxs.1 y hy_tail
                have hgt : compare y.1 x.1 = .gt :=
                  Std.OrientedCmp.gt_iff_lt.mpr hlt2
                rw [hlt1] at hgt
                cases hgt
          subst hxy
          congr 1
          apply ih ys hxs.2 hys.2
          intro p
          constructor
          · intro hp
            have hmem' := (hm p).mp (List.mem_cons_of_mem _ hp)
            rcases List.mem_cons.mp hmem' with rfl | hp'
            · exfalso
              have hlt := hxs.1 p hp
              have heq : compare p.1 p.1 = .eq := Std.ReflCmp.compare_self
              rw [heq] at hlt; cases hlt
            · exact hp'
          · intro hp
            have hmem' := (hm p).mpr (List.mem_cons_of_mem _ hp)
            rcases List.mem_cons.mp hmem' with rfl | hp'
            · exfalso
              have hlt := hys.1 p hp
              have heq : compare p.1 p.1 = .eq := Std.ReflCmp.compare_self
              rw [heq] at hlt; cases hlt
            · exact hp'

/-! ## `SelStatsOk`: Stats-Irrelevance and Additive-Fired Property for `SelM` -/

/-- A `SelM` action produces identical values/errors/`next`/`consumed` regardless
of `St.stats` and `St.fired`, preserves `fired` when `stats = false`, and
accumulates `fired` additively when `stats = true`. -/
def SelStatsOk {α : Type} (m : SelM α) : Prop :=
  ∀ (c : Ctx) (st₁ st₂ : St),
    st₁.next = st₂.next →
    st₁.consumed = st₂.consumed →
    match m c st₁, m c st₂ with
    | .error e₁, .error e₂ => e₁ = e₂
    | .ok (a₁, s₁), .ok (a₂, s₂) =>
        a₁ = a₂ ∧ s₁.next = s₂.next ∧ s₁.consumed = s₂.consumed ∧
        s₁.stats = st₁.stats ∧ s₂.stats = st₂.stats ∧
        (st₁.stats = false → s₁.fired = st₁.fired) ∧
        (st₂.stats = false → s₂.fired = st₂.fired) ∧
        (∀ init, st₁.stats = true → st₂.stats = true →
          FiredAdd init st₂.fired st₁.fired → FiredAdd init s₂.fired s₁.fired)
    | _, _ => False

private theorem selStatsOk_pure {α : Type} (a : α) : SelStatsOk (pure a : SelM α) := by
  intro c st₁ st₂ hn hcon
  exact ⟨rfl, hn, hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩

private theorem selStatsOk_bind {α β : Type} {f : SelM α} {g : α → SelM β}
    (hf : SelStatsOk f) (hg : ∀ a, SelStatsOk (g a)) : SelStatsOk (f >>= g) := by
  intro c st₁ st₂ hn hcon
  have h1 := hf c st₁ st₂ hn hcon
  show (match (do let (a, s) ← f c st₁; g a c s), (do let (a, s) ← f c st₂; g a c s) with
        | .error e₁, .error e₂ => e₁ = e₂
        | .ok (a₁, s₁), .ok (a₂, s₂) => _
        | _, _ => False)
  cases hf1 : f c st₁ <;> cases hf2 : f c st₂ <;> rw [hf1, hf2] at h1
  · exact h1
  · exact False.elim h1
  · exact False.elim h1
  · rename_i p₁ p₂
    obtain ⟨a₁, s₁⟩ := p₁
    obtain ⟨a₂, s₂⟩ := p₂
    obtain ⟨ha, hn', hc', hst1, hst2, hf1f, hf2f, hadd1⟩ := h1
    subst ha
    simp only [bind, Except.bind]
    have h2 := hg a₁ c s₁ s₂ hn' hc'
    cases hg1 : g a₁ c s₁ <;> cases hg2 : g a₁ c s₂ <;> rw [hg1, hg2] at h2
    · exact h2
    · exact False.elim h2
    · exact False.elim h2
    · rename_i q₁ q₂
      obtain ⟨b₁, t₁⟩ := q₁
      obtain ⟨b₂, t₂⟩ := q₂
      obtain ⟨hb, hnt, hct, hstt1, hstt2, hgf1, hgf2, hadd2⟩ := h2
      refine ⟨hb, hnt, hct, hstt1.trans hst1, hstt2.trans hst2,
        fun h => (hgf1 (hst1.trans h)).trans (hf1f h),
        fun h => (hgf2 (hst2.trans h)).trans (hf2f h),
        fun init hs1 hs2 hfa => hadd2 init (hst1.trans hs1) (hst2.trans hs2) (hadd1 init hs1 hs2 hfa)⟩

private theorem selStatsOk_ite {α : Type} (p : Prop) [Decidable p] {t e : SelM α}
    (ht : SelStatsOk t) (he : SelStatsOk e) : SelStatsOk (if p then t else e) := by
  by_cases h : p <;> simp [h, ht, he]

private theorem selStatsOk_dite {α : Type} (p : Prop) [Decidable p] {t : p → SelM α}
    {e : ¬ p → SelM α} (ht : ∀ h, SelStatsOk (t h)) (he : ∀ h, SelStatsOk (e h)) :
    SelStatsOk (dite p t e) := by
  by_cases h : p <;> simp [h, ht, he]

private theorem selStatsOk_forM {α : Type} (f : α → SelM Unit) (hf : ∀ x, SelStatsOk (f x)) :
    ∀ xs : List α, SelStatsOk (xs.forM f)
  | [] => selStatsOk_pure ()
  | x :: xs => selStatsOk_bind (hf x) fun _ => selStatsOk_forM f hf xs

private theorem selStatsOk_allM {α : Type} (f : α → SelM Bool) (hf : ∀ x, SelStatsOk (f x)) :
    ∀ xs : List α, SelStatsOk (xs.allM f)
  | [] => selStatsOk_pure true
  | x :: xs => by
      unfold List.allM
      exact selStatsOk_bind (hf x) fun b => by
        cases b
        · exact selStatsOk_pure false
        · exact selStatsOk_allM f hf xs

private theorem selStatsOk_read_bind {β : Type} {k : Ctx → SelM β} (hk : ∀ c, SelStatsOk (k c)) :
    SelStatsOk (read >>= k) := by
  intro c st₁ st₂ hn hcon
  exact hk c c st₁ st₂ hn hcon

private theorem selStatsOk_fresh : SelStatsOk fresh := by
  intro c st₁ st₂ hn hcon
  exact ⟨hn, by simp [hn], hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩

private theorem selStatsOk_fire (name : String) : SelStatsOk (fire name) := by
  intro c st₁ st₂ hn hcon
  have h1 : fire name c st₁ =
      .ok ((), if st₁.stats then { st₁ with fired := st₁.fired.insert name (st₁.fired.getD name 0 + 1) } else st₁) := rfl
  have h2 : fire name c st₂ =
      .ok ((), if st₂.stats then { st₂ with fired := st₂.fired.insert name (st₂.fired.getD name 0 + 1) } else st₂) := rfl
  rw [h1, h2]
  cases hs1 : st₁.stats <;> cases hs2 : st₂.stats
  · simp [hn, hcon, hs1, hs2]
  · simp [hn, hcon, hs1]
  · simp [hn, hcon, hs2]
  · simp [hn, hcon]
    intro _ hfa
    exact firedAdd_inc hfa name

private theorem selStatsOk_consume (j : Nat) : SelStatsOk (consume j) := by
  intro c st₁ st₂ hn hcon
  exact ⟨rfl, hn, by simp [hcon], rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩

private theorem selStatsOk_unsupported {α : Type} (form reason : String) :
    SelStatsOk (unsupported form reason : SelM α) := by
  intro c st₁ st₂ _ _
  rfl

private theorem selStatsOk_useCount (x : VReg) : SelStatsOk (useCount x) := by
  intro c st₁ st₂ hn hcon
  exact ⟨rfl, hn, hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩

private theorem selStatsOk_singleUse (x : VReg) : SelStatsOk (singleUse x) := by
  unfold singleUse
  exact selStatsOk_bind (selStatsOk_useCount x) fun _ => selStatsOk_pure _

private theorem selStatsOk_sitePos : SelStatsOk sitePos := by
  intro c st₁ st₂ hn hcon
  exact ⟨rfl, hn, hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩

private theorem defStmt?_eval (x : VReg) (c : Ctx) (st : St) :
    defStmt? x c st =
      match c.defs[x]? with
      | none => .ok (none, st)
      | some (j, r) =>
          if j < c.site.getD c.size then
            if st.consumed.contains j then .ok (none, st)
            else if stableFrom x r ((c.body.drop j).take (c.site.getD c.size - j)) then .ok (some (j, r), st)
            else .ok (none, st)
          else .ok (none, st) := by
  unfold defStmt?
  cases hdef : c.defs[x]? with
  | none =>
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
        MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure, StateT.pure, Except.pure, hdef]
  | some p =>
      obtain ⟨j, r⟩ := p
      by_cases h1 : j < c.site.getD c.size
      · by_cases h2 : st.consumed.contains j
        · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
            MonadReaderOf.read, ReaderT.read, readThe, get, MonadState.get, MonadStateOf.get,
            StateT.get, getThe, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
            pure, ReaderT.pure, StateT.pure, Except.pure, sitePos, hdef, h1, h2, ↓reduceIte]
        · by_cases h3 : stableFrom x r ((c.body.drop j).take (c.site.getD c.size - j))
          · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
              MonadReaderOf.read, ReaderT.read, readThe, get, MonadState.get, MonadStateOf.get,
              StateT.get, getThe, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
              pure, ReaderT.pure, StateT.pure, Except.pure, sitePos, hdef, h1, h2, h3,
              Bool.false_eq_true, ↓reduceIte]
          · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
              MonadReaderOf.read, ReaderT.read, readThe, get, MonadState.get, MonadStateOf.get,
              StateT.get, getThe, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
              pure, ReaderT.pure, StateT.pure, Except.pure, sitePos, hdef, h1, h2, h3,
              Bool.false_eq_true, ↓reduceIte]
      · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
          MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure, StateT.pure, Except.pure,
          sitePos, hdef, h1, ↓reduceIte]

private theorem selStatsOk_defStmt? (x : VReg) : SelStatsOk (defStmt? x) := by
  intro c st₁ st₂ hn hcon
  rw [defStmt?_eval x c st₁, defStmt?_eval x c st₂, hcon]
  cases c.defs[x]? with
  | none => exact ⟨rfl, hn, hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩
  | some p =>
      dsimp only
      by_cases h1 : p.1 < c.site.getD c.size
      · simp only [h1, ↓reduceIte]
        by_cases h2 : st₂.consumed.contains p.1 = true
        · simp only [h2, ↓reduceIte]; simp [hn, hcon]
        · simp only [h2]
          by_cases h3 : stableFrom x p.2 ((c.body.drop p.1).take (c.site.getD c.size - p.1)) = true
          · simp only [h3, ↓reduceIte]; simp [hn, hcon]
          · simp only [h3]; simp [hn, hcon]
      · simp only [h1, ↓reduceIte]; simp [hn, hcon]

private theorem selStatsOk_pureBetween (j i : Nat) : SelStatsOk (pureBetween j i) := by
  intro c st₁ st₂ hn hcon
  exact ⟨rfl, hn, hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩

syntax "sel_stats" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sel_stats [$extras,*]) =>
    `(tactic| (
      repeat (first
        | with_reducible exact selStatsOk_fresh
        | with_reducible exact selStatsOk_fire _
        | with_reducible exact selStatsOk_consume _
        | with_reducible exact selStatsOk_unsupported _ _
        | with_reducible exact selStatsOk_useCount _
        | with_reducible exact selStatsOk_singleUse _
        | with_reducible exact selStatsOk_sitePos
        | with_reducible exact selStatsOk_defStmt? _
        | with_reducible exact selStatsOk_pureBetween _ _
        $[| with_reducible exact $extras]*
        | with_reducible apply selStatsOk_pure
        | with_reducible refine selStatsOk_read_bind (fun _ => ?_)
        | with_reducible refine selStatsOk_bind ?_ (fun _ => ?_)
        | with_reducible apply selStatsOk_ite
        | with_reducible refine selStatsOk_dite _ (fun _ => ?_) (fun _ => ?_)
        | with_reducible refine selStatsOk_forM _ (fun _ => ?_) _
        | with_reducible refine selStatsOk_allM _ (fun _ => ?_) _
        | split
        | dsimp only)))

private theorem selStatsOk_movImm (x : VReg) (k : Word) : SelStatsOk (movImm x k) := by
  unfold movImm; sel_stats []

private theorem selStatsOk_materialize (k : Word) : SelStatsOk (materialize k) := by
  unfold materialize; sel_stats [selStatsOk_movImm _ _]

private theorem selStatsOk_argReg (a : Lir.Arg) : SelStatsOk (argReg a) := by
  cases a <;> unfold argReg <;> sel_stats [selStatsOk_materialize _]

private theorem selStatsOk_argRegs : ∀ as : List Lir.Arg, SelStatsOk (argRegs as)
  | [] => selStatsOk_pure ([], [])
  | a :: as => by
      unfold argRegs
      exact selStatsOk_bind (selStatsOk_argReg a) fun _ =>
        selStatsOk_bind (selStatsOk_argRegs as) fun _ => selStatsOk_pure _

private theorem selStatsOk_argTrunc (w : X86.Width) (a : Lir.Arg) : SelStatsOk (argTrunc w a) := by
  unfold argTrunc; sel_stats [selStatsOk_materialize _]

private theorem selStatsOk_foldOne (l : Lin) (used : List Nat) :
    ∀ ts : List (Xv.Base VReg × Nat), SelStatsOk (foldOne l used ts)
  | [] => selStatsOk_pure none
  | (t, m) :: rest => by
      unfold foldOne
      refine selStatsOk_bind ?_ fun r => ?_
      · sel_stats []
      · cases r with
        | some r => exact selStatsOk_pure (some r)
        | none => exact selStatsOk_foldOne l used rest

private theorem selStatsOk_foldLinFuel : ∀ (fuel : Nat) (l : Lin) (used : List Nat),
    SelStatsOk (foldLinFuel fuel l used)
  | 0, l, used => selStatsOk_pure (l, used)
  | fuel + 1, l, used => by
      unfold foldLinFuel
      exact selStatsOk_bind (selStatsOk_foldOne l used l.terms) fun r => by
        cases r with
        | none => exact selStatsOk_pure (l, used)
        | some p => exact selStatsOk_foldLinFuel fuel p.1 (p.2 :: used)

private theorem selStatsOk_foldLin (l : Lin) : SelStatsOk (foldLin l) :=
  selStatsOk_foldLinFuel 4 l []

private theorem selStatsOk_commitFold (used : List Nat) : SelStatsOk (commitFold used) := by
  unfold commitFold; sel_stats []

private theorem selStatsOk_buildAmode (m : Lir.Addr) : SelStatsOk (buildAmode m) := by
  unfold buildAmode; sel_stats [selStatsOk_foldLin _, selStatsOk_commitFold _]

private theorem selStatsOk_sinkLoad? (y : VReg) (i bytes : Nat) : SelStatsOk (sinkLoad? y i bytes) := by
  unfold sinkLoad?; sel_stats [selStatsOk_buildAmode _]

private theorem selStatsOk_producerArgs (mn : X86.Mnemonic) (w : X86.Width) (a : Xv.XArg VReg)
    (b : Lir.Arg) (tag : String) (imm8 : Bool := true) :
    SelStatsOk (producerArgs mn w a b tag imm8) := by
  unfold producerArgs; sel_stats [selStatsOk_materialize _]

private theorem selStatsOk_cmpProducer (cx : X86.Condition) (w : X86.Width) (a b : Lir.Arg)
    (site : Nat) : SelStatsOk (cmpProducer cx w a b site) := by
  unfold cmpProducer
  sel_stats [selStatsOk_sinkLoad? _ _ _, selStatsOk_producerArgs _ _ _ _ _ _, selStatsOk_materialize _]

private theorem selStatsOk_testImm (cc : X86.Condition) (w : X86.Width) (a : VReg) (k : Word)
    (site : Nat) : SelStatsOk (testImm cc w a k site) := by
  unfold testImm; sel_stats [selStatsOk_sinkLoad? _ _ _, selStatsOk_materialize _]

private theorem selStatsOk_testProducer (zero : Bool) (w : X86.Width) (a b : Lir.Arg)
    (site : Nat) : SelStatsOk (testProducer zero w a b site) := by
  unfold testProducer
  sel_stats [selStatsOk_sinkLoad? _ _ _, selStatsOk_testImm _ _ _ _ _, selStatsOk_materialize _]

private theorem selStatsOk_compareProducer (c : Lir.Cond) (w : X86.Width) (a b : Lir.Arg) :
    SelStatsOk (compareProducer c w a b) := by
  unfold compareProducer
  sel_stats [selStatsOk_cmpProducer _ _ _ _ _, selStatsOk_testProducer _ _ _ _ _]

private theorem selStatsOk_narrowed (w : X86.Width) (x dst : VReg) (body : List (Xv.Inst VReg)) :
    SelStatsOk (narrowed w x dst body) := by
  unfold narrowed; sel_stats []

private theorem selStatsOk_aluImm (mn : X86.Mnemonic) (wo : X86.Width) (dst a : VReg) (k : Word) :
    SelStatsOk (aluImm mn wo dst a k) := by
  unfold aluImm; sel_stats [selStatsOk_materialize _]

private theorem selStatsOk_tieOrder (a b : VReg) : SelStatsOk (tieOrder a b) := by
  unfold tieOrder; sel_stats []

private theorem selStatsOk_leaAdd? (x : VReg) (o : Lir.BinOp) (a b : Lir.Arg) :
    SelStatsOk (leaAdd? x o a b) := by
  unfold leaAdd?; sel_stats [selStatsOk_foldLin _, selStatsOk_commitFold _]

private theorem selStatsOk_selectAlu (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width)
    (a b : Lir.Arg) : SelStatsOk (selectAlu i x o w a b) := by
  unfold selectAlu
  sel_stats [selStatsOk_leaAdd? _ _ _ _, selStatsOk_narrowed _ _ _ _, selStatsOk_sinkLoad? _ _ _,
    selStatsOk_aluImm _ _ _ _ _, selStatsOk_tieOrder _ _, selStatsOk_materialize _]

private theorem selStatsOk_mulImm (wo : X86.Width) (dst a : VReg) (k : Word) :
    SelStatsOk (mulImm wo dst a k) := by
  unfold mulImm; sel_stats [selStatsOk_materialize _]

private theorem selStatsOk_selectMul (i : Nat) (x : VReg) (w : X86.Width) (a b : Lir.Arg) :
    SelStatsOk (selectMul i x w a b) := by
  unfold selectMul
  sel_stats [selStatsOk_narrowed _ _ _ _, selStatsOk_sinkLoad? _ _ _, selStatsOk_mulImm _ _ _ _,
    selStatsOk_tieOrder _ _, selStatsOk_materialize _]

private theorem selStatsOk_selectShift (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelStatsOk (selectShift x o w a b) := by
  unfold selectShift
  sel_stats [selStatsOk_argTrunc _ _, selStatsOk_argReg _, selStatsOk_narrowed _ _ _ _,
    selStatsOk_materialize _]

private theorem selStatsOk_selectRotate (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelStatsOk (selectRotate x o w a b) := by
  unfold selectRotate
  sel_stats [selStatsOk_argTrunc _ _, selStatsOk_argReg _, selStatsOk_narrowed _ _ _ _]

private theorem selStatsOk_selectDiv (i : Nat) (x : VReg) (rem : Bool) (w : X86.Width)
    (a b : Lir.Arg) : SelStatsOk (selectDiv i x rem w a b) := by
  unfold selectDiv
  sel_stats [selStatsOk_argTrunc _ _, selStatsOk_argReg _, selStatsOk_sinkLoad? _ _ _,
    selStatsOk_narrowed _ _ _ _, selStatsOk_materialize _]

private theorem selStatsOk_selectBin (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width)
    (a b : Lir.Arg) : SelStatsOk (selectBin i x o w a b) := by
  cases o <;> unfold selectBin
  · exact selStatsOk_selectAlu i x .add w a b
  · exact selStatsOk_selectAlu i x .sub w a b
  · exact selStatsOk_selectAlu i x .and w a b
  · exact selStatsOk_selectAlu i x .or w a b
  · exact selStatsOk_selectAlu i x .xor w a b
  · exact selStatsOk_selectMul i x w a b
  · exact selStatsOk_selectShift x .shl w a b
  · exact selStatsOk_selectShift x .shr w a b
  · exact selStatsOk_selectShift x .sar w a b
  · exact selStatsOk_selectRotate x .rol w a b
  · exact selStatsOk_selectRotate x .ror w a b
  · exact selStatsOk_selectDiv i x false w a b
  · exact selStatsOk_selectDiv i x true w a b

private theorem selStatsOk_selectSelect (i : Nat) (x : VReg) (c : Lir.Cond) (w : X86.Width)
    (a b t f : Lir.Arg) : SelStatsOk (selectSelect i x c w a b t f) := by
  unfold selectSelect
  sel_stats [selStatsOk_compareProducer _ _ _ _, selStatsOk_argReg _, selStatsOk_sinkLoad? _ _ _,
    selStatsOk_materialize _]

private theorem selStatsOk_selectTest (x : VReg) (c : Lir.Cond) (w : X86.Width) (a b : Lir.Arg) :
    SelStatsOk (selectTest x c w a b) := by
  unfold selectTest; sel_stats [selStatsOk_compareProducer _ _ _ _]

private theorem selStatsOk_selectLoad (x : VReg) (w : X86.Width) (e : Lir.Ext) (m : Lir.Addr) :
    SelStatsOk (selectLoad x w e m) := by
  unfold selectLoad; sel_stats [selStatsOk_buildAmode _, selStatsOk_aluImm _ _ _ _ _]

private theorem selStatsOk_selectStore (w : X86.Width) (m : Lir.Addr) (a : Lir.Arg) :
    SelStatsOk (selectStore w m a) := by
  unfold selectStore
  sel_stats [selStatsOk_buildAmode _, selStatsOk_foldLin _, selStatsOk_commitFold _,
    selStatsOk_materialize _]

private theorem selStatsOk_selectBsr64 (x : VReg) (a : Lir.Arg) : SelStatsOk (selectBsr64 x a) := by
  unfold selectBsr64; sel_stats [selStatsOk_argReg _]

private theorem selStatsOk_selectMulWide (i : Nat) (lo hi : VReg) (a b : Lir.Arg) :
    SelStatsOk (selectMulWide i lo hi a b) := by
  unfold selectMulWide; sel_stats [selStatsOk_sinkLoad? _ _ _, selStatsOk_argReg _]

private theorem selStatsOk_selectLimb (i : Nat) (r1 r2 : VReg) (op : Lir.LimbOp) :
    SelStatsOk (selectLimb i r1 r2 op) := by
  cases op <;> unfold selectLimb <;>
    sel_stats [selStatsOk_selectMulWide _ _ _ _ _, selStatsOk_sinkLoad? _ _ _, selStatsOk_argReg _,
      selStatsOk_materialize _]

private theorem selStatsOk_selectAssign (i : Nat) (x : VReg) (r : Lir.Rhs) :
    SelStatsOk (selectAssign i x r) := by
  cases r <;> unfold selectAssign <;>
    sel_stats [selStatsOk_movImm _ _, selStatsOk_selectBin _ _ _ _ _ _, selStatsOk_selectLoad _ _ _ _,
      selStatsOk_buildAmode _, selStatsOk_selectSelect _ _ _ _ _ _ _ _, selStatsOk_selectTest _ _ _ _ _,
      selStatsOk_selectBsr64 _ _]

theorem selStatsOk_selectStmt (i : Nat) (s : Lir.Stmt) : SelStatsOk (selectStmt i s) := by
  cases s <;> unfold selectStmt <;>
    sel_stats [selStatsOk_selectAssign _ _ _, selStatsOk_selectLimb _ _ _ _, selStatsOk_selectStore _ _ _,
      selStatsOk_argRegs _]

private theorem selStatsOk_edgeArgs (e : Lir.Edge) : SelStatsOk (edgeArgs e) := by
  unfold edgeArgs; sel_stats [selStatsOk_argRegs _]

private theorem selStatsOk_selectBrOvf (o : Lir.Ovf) (x : VReg) (a b : Lir.Arg)
    (ok ovf : Xv.Edge VReg) : SelStatsOk (selectBrOvf o x a b ok ovf) := by
  unfold selectBrOvf
  sel_stats [selStatsOk_sinkLoad? _ _ _, selStatsOk_argReg _, selStatsOk_materialize _,
    selStatsOk_producerArgs _ _ _ _ _ _]

theorem selStatsOk_selectTerm (t : Lir.Term) : SelStatsOk (selectTerm t) := by
  cases t <;> unfold selectTerm <;>
    sel_stats [selStatsOk_edgeArgs _, selStatsOk_compareProducer _ _ _ _,
      selStatsOk_selectBrOvf _ _ _ _ _ _, selStatsOk_argRegs _]

end IxCC.Xv.Select
