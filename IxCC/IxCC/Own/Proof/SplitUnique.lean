import IxCC.Own.SplitUnique
import IxCC.Own.Rc.Unique

/-! # Soundness of `withSplitUnique` (`IxCC.Own.Proof.SplitUnique`)

Certifies:
1. **`HeapSlice.split_disjoint`**: splitting `[start, stop)` at `mid` yields
   disjoint halves `⟨l, start, mid⟩` and `⟨l, mid, stop⟩`.
2. **`evalSliceProg_size` & `evalSliceProg_frame`**: a verified `SliceProg`
   preserves `arr.size` and leaves every index outside `[s.start, s.stop)` unchanged.
3. **`evalSliceProg_comm`**: any two `SliceProg`s verified on disjoint ranges
   commute identically (`p2 (p1 arr) = p1 (p2 arr)` — parallel worker equivalence).
4. **`withSplitUnique_spec`**: exact pointwise result + left-then-right = right-then-left
   commutation for `withSplitUnique`.
5. **`leavesOf_pairwise_disjoint`**: every leaf slice of a checked `SplitTree` is
   pairwise `HeapSlice.disjoint` (for `2^k` `ThreadShell` / NTT / `IxMP` workers).
6. **`splitUnique_heap_rc1_zero_rc`**: executing a `SplitTree` in place on a unique
   cell `l` (`uniqueOf H (.loc l) = true`, `Balance H external (.loc l :: rest)`)
   preserves `H'.size = H.size` (zero heap allocations), `rc = 1`, all other heap
   cells untouched, and exclusivity (`external l = 0 ∧ refsIn l rest = 0 ∧ edgeCount H l = 0`). -/

set_option autoImplicit false

namespace IxCC.Own.Proof.SplitUnique

open IxCC.Own.SplitUnique
open IxCC.Own.Rc (Balance uniqueOf uniqueOf_loc uniqueOf_exclusive refsIn edgeCount setCell
  setCell_size setCell_cell)
open IxCC.Own.Plain (ContractError)

/-! ## Split disjointness -/

theorem HeapSlice.split_ok {s sL sR : HeapSlice} {mid : Nat}
    (h : s.split mid = .ok (sL, sR)) :
    s.start ≤ mid ∧ mid ≤ s.stop ∧
    sL = { loc := s.loc, start := s.start, stop := mid } ∧
    sR = { loc := s.loc, start := mid, stop := s.stop } := by
  unfold HeapSlice.split at h
  by_cases hg : (decide (s.start ≤ mid) && decide (mid ≤ s.stop)) = true
  · simp only [hg, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact ⟨hg.1, hg.2, h.1.symm, h.2.symm⟩
  · have hg' : (decide (s.start ≤ mid) && decide (mid ≤ s.stop)) = false := by
      cases hc : (decide (s.start ≤ mid) && decide (mid ≤ s.stop)) with
      | false => rfl
      | true => exact absurd hc hg
    simp [hg'] at h

theorem HeapSlice.split_disjoint {s sL sR : HeapSlice} {mid : Nat}
    (h : s.split mid = .ok (sL, sR)) :
    sL.disjoint sR ∧ sL.subsliceOf s ∧ sR.subsliceOf s := by
  obtain ⟨h1, h2, rfl, rfl⟩ := HeapSlice.split_ok h
  refine ⟨Or.inr (Or.inl (Nat.le_refl mid)), ?_, ?_⟩
  · exact ⟨rfl, Nat.le_refl s.start, h2⟩
  · exact ⟨rfl, h1, Nat.le_refl s.stop⟩

/-! ## Size & frame preservation for `mapRangeAux` and `evalSliceProg` -/

private theorem getElem?_setIfInBounds_eq (arr : Array Nat) (i v j : Nat) :
    (arr.setIfInBounds i v)[j]? =
      if i = j ∧ j < arr.size then some v else arr[j]? := by
  rw [Array.getElem?_setIfInBounds]
  by_cases hlt : i < arr.size
  · simp only [hlt, ↓reduceIte]
    by_cases heq : i = j
    · subst heq; simp [hlt]
    · simp [heq]
  · simp only [hlt, ↓reduceIte]
    by_cases h : i = j ∧ j < arr.size
    · exact absurd (h.1 ▸ h.2) hlt
    · simp only [h, ↓reduceIte]
      by_cases heq : i = j
      · subst heq
        have hge : arr.size ≤ i := Nat.le_of_not_lt hlt
        simp only [↓reduceIte]
        exact (Array.getElem?_eq_none hge).symm
      · simp only [heq, ↓reduceIte]

private theorem mapRangeAux_size (f : Nat → Nat) :
    ∀ (n i : Nat) (arr : Array Nat), (mapRangeAux f n i arr).size = arr.size
  | 0, _, _ => rfl
  | n + 1, i, arr => by
    simp only [mapRangeAux, mapRangeAux_size, Array.size_setIfInBounds]

private theorem mapRangeAux_getElem? (f : Nat → Nat) :
    ∀ (n i : Nat) (arr : Array Nat) (j : Nat),
      (mapRangeAux f n i arr)[j]? =
        if i ≤ j ∧ j < i + n then
          (arr[j]?).map f
        else arr[j]?
  | 0, i, arr, j => by
    have : ¬ (i ≤ j ∧ j < i + 0) := by omega
    simp only [mapRangeAux, this, ↓reduceIte]
  | n + 1, i, arr, j => by
    simp only [mapRangeAux, mapRangeAux_getElem?]
    by_cases hhead : j = i
    · subst hhead
      have hnot : ¬ (j + 1 ≤ j ∧ j < j + 1 + n) := by omega
      have hin : j ≤ j ∧ j < j + (n + 1) := by omega
      simp only [hnot, hin, ↓reduceIte, getElem?_setIfInBounds_eq]
      cases hj : arr[j]? with
      | none =>
        have hge : ¬ (j < arr.size) := Nat.not_lt.mpr (Array.getElem?_eq_none_iff.mp hj)
        simp [hge]
      | some v =>
        have ⟨hlt, hv⟩ := Array.getElem?_eq_some_iff.mp hj
        simp [hlt, Array.getD, hv]
    · by_cases htail : i + 1 ≤ j ∧ j < i + 1 + n
      · have hin : i ≤ j ∧ j < i + (n + 1) := by omega
        have hne : i ≠ j := Ne.symm hhead
        simp only [htail, hin, ↓reduceIte, getElem?_setIfInBounds_eq, hne, false_and]
      · have hnot : ¬ (i ≤ j ∧ j < i + (n + 1)) := by omega
        have hne : i ≠ j := Ne.symm hhead
        simp only [htail, hnot, ↓reduceIte, getElem?_setIfInBounds_eq, hne, false_and]

theorem evalSliceProg_size (p : SliceProg) (arr : Array Nat) :
    (evalSliceProg p arr).size = arr.size := by
  induction p generalizing arr with
  | skip => rfl
  | writeIdx _ _ | addIdx _ _ | mulIdx _ _ =>
    simp only [evalSliceProg, Array.size_setIfInBounds]
  | swapIdx _ _ =>
    simp only [evalSliceProg, Array.size_setIfInBounds]
  | mapAdd lo hi delta =>
    simp only [evalSliceProg, mapRangeAux_size]
  | mapMul lo hi factor =>
    simp only [evalSliceProg, mapRangeAux_size]
  | seq p1 p2 ih1 ih2 =>
    simp only [evalSliceProg, ih2, ih1]

/-- **Frame theorem**: a verified `SliceProg` never modifies any element outside `[s.start, s.stop)`. -/
theorem evalSliceProg_frame {label : String} {s : HeapSlice} {p : SliceProg}
    (hc : checkSliceProg label s p = .ok ()) (arr : Array Nat) {j : Nat}
    (hout : ¬ s.inRange j) :
    (evalSliceProg p arr)[j]? = arr[j]? := by
  induction p generalizing arr with
  | skip => rfl
  | writeIdx idx val =>
    unfold checkSliceProg at hc
    by_cases hr : s.inRangeB idx = true
    · have hidx := (HeapSlice.inRangeB_iff s idx).mp hr
      have hne : idx ≠ j := fun heq => hout (heq ▸ hidx)
      simp only [evalSliceProg, getElem?_setIfInBounds_eq, hne, false_and, ↓reduceIte]
    · simp [hr] at hc
  | addIdx idx delta =>
    unfold checkSliceProg at hc
    cases hr : s.inRangeB idx with
    | false => simp [hr] at hc
    | true =>
      have hidx := (HeapSlice.inRangeB_iff s idx).mp hr
      have hne : idx ≠ j := fun heq => hout (heq ▸ hidx)
      simp only [evalSliceProg, getElem?_setIfInBounds_eq, hne, false_and, ↓reduceIte]
  | mulIdx idx factor =>
    unfold checkSliceProg at hc
    by_cases hr : s.inRangeB idx = true
    · have hidx := (HeapSlice.inRangeB_iff s idx).mp hr
      have hne : idx ≠ j := fun heq => hout (heq ▸ hidx)
      simp only [evalSliceProg, getElem?_setIfInBounds_eq, hne, false_and, ↓reduceIte]
    · simp [hr] at hc
  | swapIdx i k =>
    unfold checkSliceProg at hc
    cases hi : s.inRangeB i with
    | false => simp [hi] at hc
    | true =>
      cases hk : s.inRangeB k with
      | false => simp [hi, hk] at hc
      | true =>
        have hi' := (HeapSlice.inRangeB_iff s i).mp hi
        have hk' := (HeapSlice.inRangeB_iff s k).mp hk
        have hnei : i ≠ j := fun heq => hout (heq ▸ hi')
        have hnek : k ≠ j := fun heq => hout (heq ▸ hk')
        simp only [evalSliceProg, getElem?_setIfInBounds_eq, hnek, hnei, false_and, ↓reduceIte]
  | mapAdd lo hi delta =>
    unfold checkSliceProg at hc
    by_cases hr : (decide (s.start ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ s.stop)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have hno : ¬ (lo ≤ j ∧ j < lo + (hi - lo)) := fun ⟨h1, h2⟩ =>
        hout ⟨Nat.le_trans hr.1.1 h1, Nat.lt_of_lt_of_le (by omega) hr.2⟩
      simp only [evalSliceProg, mapRangeAux_getElem?, hno, ↓reduceIte]
    · have hrf : (decide (s.start ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ s.stop)) = false := by
        cases h : (decide (s.start ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ s.stop)) with
        | false => rfl | true => exact absurd h hr
      simp [hrf] at hc
  | mapMul lo hi factor =>
    unfold checkSliceProg at hc
    by_cases hr : (decide (s.start ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ s.stop)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have hno : ¬ (lo ≤ j ∧ j < lo + (hi - lo)) := fun ⟨h1, h2⟩ =>
        hout ⟨Nat.le_trans hr.1.1 h1, Nat.lt_of_lt_of_le (by omega) hr.2⟩
      simp only [evalSliceProg, mapRangeAux_getElem?, hno, ↓reduceIte]
    · have hrf : (decide (s.start ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ s.stop)) = false := by
        cases h : (decide (s.start ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ s.stop)) with
        | false => rfl | true => exact absurd h hr
      simp [hrf] at hc
  | seq p1 p2 ih1 ih2 =>
    unfold checkSliceProg at hc
    cases h1 : checkSliceProg label s p1 with
    | error _ => simp [h1] at hc
    | ok u =>
      cases u; simp only [h1] at hc
      simp only [evalSliceProg, ih2 hc, ih1 h1]

/-- A verified `SliceProg`'s output at index `j` depends only on the array entries inside
`[s.start, s.stop)` (plus `arr.size`). -/
theorem evalSliceProg_congr {label : String} {s : HeapSlice} {p : SliceProg}
    (hc : checkSliceProg label s p = .ok ()) {a b : Array Nat}
    (hsz : a.size = b.size)
    (hag : ∀ k, s.inRange k → a[k]? = b[k]?)
    {j : Nat} (hj : s.inRange j) :
    (evalSliceProg p a)[j]? = (evalSliceProg p b)[j]? := by
  induction p generalizing a b j with
  | skip => exact hag j hj
  | writeIdx idx val =>
    simp only [evalSliceProg, getElem?_setIfInBounds_eq, hsz]
    by_cases h : idx = j ∧ j < b.size
    · simp only [h, and_self, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact hag j hj
  | addIdx idx delta =>
    unfold checkSliceProg at hc
    cases hr : s.inRangeB idx with
    | false => simp [hr] at hc
    | true =>
      have hidx := (HeapSlice.inRangeB_iff s idx).mp hr
      have ha : a.getD idx 0 = b.getD idx 0 := by rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, hag idx hidx]
      simp only [evalSliceProg, getElem?_setIfInBounds_eq, hsz, ha]
      by_cases h : idx = j ∧ j < b.size
      · simp only [h, and_self, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hag j hj
  | mulIdx idx factor =>
    unfold checkSliceProg at hc
    by_cases hr : s.inRangeB idx = true
    · have hidx := (HeapSlice.inRangeB_iff s idx).mp hr
      have ha : a.getD idx 0 = b.getD idx 0 := by rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, hag idx hidx]
      simp only [evalSliceProg, getElem?_setIfInBounds_eq, hsz, ha]
      by_cases h : idx = j ∧ j < b.size
      · simp only [h, and_self, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hag j hj
    · simp [hr] at hc
  | swapIdx i k =>
    unfold checkSliceProg at hc
    cases hi : s.inRangeB i with
    | false => simp [hi] at hc
    | true =>
      cases hk : s.inRangeB k with
      | false => simp [hi, hk] at hc
      | true =>
        have hi' := (HeapSlice.inRangeB_iff s i).mp hi
        have hk' := (HeapSlice.inRangeB_iff s k).mp hk
        have hvi : a.getD i 0 = b.getD i 0 := by rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, hag i hi']
        have hvk : a.getD k 0 = b.getD k 0 := by rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, hag k hk']
        simp only [evalSliceProg, getElem?_setIfInBounds_eq, Array.size_setIfInBounds, hsz, hvi, hvk]
        by_cases h1 : k = j ∧ j < b.size
        · simp only [h1, and_self, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : i = j ∧ j < b.size
          · simp only [h2, and_self, ↓reduceIte]
          · simp only [h2, ↓reduceIte]; exact hag j hj
  | mapAdd lo hi delta =>
    simp only [evalSliceProg, mapRangeAux_getElem?, hag j hj]
  | mapMul lo hi factor =>
    simp only [evalSliceProg, mapRangeAux_getElem?, hag j hj]
  | seq p1 p2 ih1 ih2 =>
    unfold checkSliceProg at hc
    cases h1 : checkSliceProg label s p1 with
    | error _ => simp [h1] at hc
    | ok u =>
      cases u; simp only [h1] at hc
      refine ih2 hc ?_ (fun k hk => ih1 h1 hsz hag hk) hj
      rw [evalSliceProg_size, evalSliceProg_size, hsz]

/-! ## Disjoint commutation (`withSplitUnique_spec`) -/

/-- **Parallel commutation theorem**: any two `SliceProg`s verified on disjoint
slices commute identically (`p2 (p1 arr) = p1 (p2 arr)`). -/
theorem evalSliceProg_comm {l1 l2 : String} {s1 s2 : HeapSlice} {p1 p2 : SliceProg}
    (hrange : s1.stop ≤ s2.start ∨ s2.stop ≤ s1.start)
    (hc1 : checkSliceProg l1 s1 p1 = .ok ())
    (hc2 : checkSliceProg l2 s2 p2 = .ok ())
    (arr : Array Nat) :
    evalSliceProg p2 (evalSliceProg p1 arr) = evalSliceProg p1 (evalSliceProg p2 arr) := by
  have hdisj : ∀ j, ¬ (s1.inRange j ∧ s2.inRange j) := by
    intro j ⟨h1, h2⟩
    rcases hrange with h | h <;> (simp only [HeapSlice.inRange] at h1 h2; omega)
  apply Array.ext_getElem?
  intro j
  by_cases h1 : s1.inRange j
  · have h2 : ¬ s2.inRange j := fun hh => hdisj j ⟨h1, hh⟩
    rw [evalSliceProg_frame hc2 _ h2]
    exact (evalSliceProg_congr hc1 (evalSliceProg_size p2 arr).symm
      (fun k hk => (evalSliceProg_frame hc2 arr (fun hh => hdisj k ⟨hk, hh⟩)).symm) h1)
  · by_cases h2 : s2.inRange j
    · rw [evalSliceProg_frame hc1 _ h1]
      exact evalSliceProg_congr hc2 (evalSliceProg_size p1 arr)
        (fun k hk => evalSliceProg_frame hc1 arr (fun hh => hdisj k ⟨hh, hk⟩)) h2
    · rw [evalSliceProg_frame hc2 _ h2, evalSliceProg_frame hc1 _ h1,
          evalSliceProg_frame hc1 _ h1, evalSliceProg_frame hc2 _ h2]

/-- **`withSplitUnique` specification**: exact size preservation, exact pointwise
output for left and right halves, and left-then-right = right-then-left commutation. -/
theorem withSplitUnique_spec {arr out : Array Nat} {mid : Nat} {leftProg rightProg : SliceProg}
    (h : withSplitUnique arr mid leftProg rightProg = .ok out) :
    mid ≤ arr.size ∧
    out.size = arr.size ∧
    out = evalSliceProg leftProg (evalSliceProg rightProg arr) ∧
    (∀ j, j < mid → out[j]? = (evalSliceProg leftProg arr)[j]?) ∧
    (∀ j, mid ≤ j → j < arr.size → out[j]? = (evalSliceProg rightProg arr)[j]?) := by
  unfold withSplitUnique at h
  cases hs : ({ loc := 0, start := 0, stop := arr.size } : HeapSlice).split mid with
  | error _ => simp [hs] at h
  | ok pair =>
    rcases pair with ⟨sL, sR⟩
    simp only [hs] at h
    obtain ⟨_, hmid, rfl, rfl⟩ := HeapSlice.split_ok hs
    cases hL : checkSliceProg "withSplitUnique.left" { loc := 0, start := 0, stop := mid } leftProg with
    | error _ => simp [hL] at h
    | ok u =>
      cases u; simp only [hL] at h
      cases hR : checkSliceProg "withSplitUnique.right" { loc := 0, start := mid, stop := arr.size } rightProg with
      | error _ => simp [hR] at h
      | ok u' =>
        cases u'; simp only [hR, Except.ok.injEq] at h
        subst h
        have hcomm := evalSliceProg_comm (Or.inl (Nat.le_refl mid)) hL hR arr
        refine ⟨hmid, by rw [evalSliceProg_size, evalSliceProg_size], hcomm, ?_, ?_⟩
        · intro j hj
          exact evalSliceProg_frame hR _ (by simp [HeapSlice.inRange]; omega)
        · intro j hlo hhi
          rw [hcomm]
          exact evalSliceProg_frame hL _ (by simp [HeapSlice.inRange]; omega)

/-! ## Recursive `SplitTree` pairwise disjointness -/

theorem leavesOf_subslice {s : HeapSlice} {t : SplitTree}
    (hc : checkSplitTree s t = .ok ()) :
    ∀ u, u ∈ leavesOf s t → u.subsliceOf s := by
  induction t generalizing s with
  | leaf p =>
    intro u hu
    simp only [leavesOf, List.mem_singleton] at hu
    subst hu
    exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | split mid l r ihl ihr =>
    unfold checkSplitTree at hc
    cases hs : s.split mid with
    | error _ => simp [hs] at hc
    | ok pair =>
      rcases pair with ⟨sL, sR⟩
      simp only [hs] at hc
      obtain ⟨_, hsubL, hsubR⟩ := HeapSlice.split_disjoint hs
      obtain ⟨_, _, rfl, rfl⟩ := HeapSlice.split_ok hs
      cases h1 : checkSplitTree { loc := s.loc, start := s.start, stop := mid } l with
      | error _ => simp [h1] at hc
      | ok u1 =>
        cases u1; simp only [h1] at hc
        intro u hu
        simp only [leavesOf, List.mem_append] at hu
        rcases hu with hl | hr
        · have h := ihl h1 u hl
          exact ⟨h.1.trans hsubL.1, Nat.le_trans hsubL.2.1 h.2.1, Nat.le_trans h.2.2 hsubL.2.2⟩
        · have h := ihr hc u hr
          exact ⟨h.1.trans hsubR.1, Nat.le_trans hsubR.2.1 h.2.1, Nat.le_trans h.2.2 hsubR.2.2⟩

/-- Every pair of distinct leaf slices produced by a checked `SplitTree` is disjoint. -/
theorem leavesOf_pairwise_disjoint {s : HeapSlice} {t : SplitTree}
    (hc : checkSplitTree s t = .ok ()) :
    (leavesOf s t).Pairwise HeapSlice.disjoint := by
  induction t generalizing s with
  | leaf p => simp only [leavesOf, List.pairwise_singleton]
  | split mid l r ihl ihr =>
    unfold checkSplitTree at hc
    cases hs : s.split mid with
    | error _ => simp [hs] at hc
    | ok pair =>
      rcases pair with ⟨sL, sR⟩
      simp only [hs] at hc
      obtain ⟨_, _, rfl, rfl⟩ := HeapSlice.split_ok hs
      cases h1 : checkSplitTree { loc := s.loc, start := s.start, stop := mid } l with
      | error _ => simp [h1] at hc
      | ok u1 =>
        cases u1; simp only [h1] at hc
        rw [leavesOf, List.pairwise_append]
        refine ⟨ihl h1, ihr hc, fun a ha b hb => ?_⟩
        have hsA := leavesOf_subslice h1 a ha
        have hsB := leavesOf_subslice hc b hb
        exact Or.inr (Or.inl (Nat.le_trans hsA.2.2 hsB.2.1))

/-! ## Heap-level `rc = 1` & zero-allocation theorem -/

/-- **Zero-RC, zero-allocation heap theorem for `withSplitUnique` / `SplitTree`**:
executing any checked `SplitTree` in place on a unique array cell `l` (`uniqueOf H (.loc l) = true`,
balanced against `external` and `rest`) preserves:
- `H'.size = H.size` (zero heap allocations),
- `H'.cell? l = some (.live 1 .dyn b')` (exact `rc = 1` invariant maintained),
- `∀ k ≠ l, H'.cell? k = H.cell? k` (disjoint from every other live cell),
- `external l = 0 ∧ refsIn l rest = 0 ∧ edgeCount H l = 0` (exclusivity via `uniqueOf_exclusive`),
- and all leaves of `t` are pairwise `HeapSlice.disjoint`. -/

private theorem updateNatCellAt_some {nc : Bool} {f : Array Nat → Array Nat}
    {H H' : Own.Heap nc} {l : Nat} {b : Own.Body}
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hu : updateNatCellAt f H l = some H') :
    ∃ b', H' = setCell H l (.live 1 .dyn b') := by
  have step : ∀ (o : Option (List Nat)),
      (match o with
       | some ns =>
         let fs' := (f ns.toArray).toList.map (fun n => Own.RVal.lit (.nat n))
         some (setCell H l (.live 1 .dyn { ctor := Fir.arrInfo fs'.length, fields := fs' }))
       | none => none) = some H' →
      ∃ b', H' = setCell H l (.live 1 .dyn b') := by
    intro o ho; cases o with | none => cases ho | some ns => exact ⟨_, (Option.some.inj ho).symm⟩
  unfold updateNatCellAt at hu
  rw [hc] at hu
  exact step _ hu

theorem splitUnique_heap_rc1_zero_rc {nc : Bool} {H H' : Own.Heap nc}
    {external : Nat → Nat} {rest : List Own.RVal} {l : Nat} {n : Nat}
    {t : SplitTree}
    (hbal : Balance H external (.loc l :: rest))
    (huniq : uniqueOf H (.loc l) = true)
    (ht : checkSplitTree { loc := l, start := 0, stop := n } t = .ok ())
    (heval : evalSplitTreeHeap t H l = some H') :
    H'.size = H.size ∧
    (∃ b', H'.cell? l = some (.live 1 .dyn b')) ∧
    (∀ k, k ≠ l → H'.cell? k = H.cell? k) ∧
    external l = 0 ∧ refsIn l rest = 0 ∧ edgeCount H l = 0 ∧
    (leavesOf { loc := l, start := 0, stop := n } t).Pairwise HeapSlice.disjoint := by
  obtain ⟨b, hc⟩ := uniqueOf_loc.mp huniq
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨hex, href, hedg⟩ := uniqueOf_exclusive hbal huniq
  obtain ⟨b', rfl⟩ := updateNatCellAt_some hc heval
  refine ⟨setCell_size H l _, ⟨b', ?_⟩, ?_, hex, href, hedg, leavesOf_pairwise_disjoint ht⟩
  · rw [setCell_cell H l _ hl l]; simp only [↓reduceIte]
  · intro k hk
    rw [setCell_cell H l _ hl k, ite_eq_right (Ne.symm hk)]

end IxCC.Own.Proof.SplitUnique
