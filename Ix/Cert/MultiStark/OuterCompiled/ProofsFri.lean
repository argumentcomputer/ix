import Ix.Cert.MultiStark.OuterCompiled.ProofsBase

/-! # Compiled Outer Verifier MMCS & FRI Proofs (`Ix.Cert.MultiStark.OuterCompiled.ProofsFri`)

Exact equivalence lemmas for pruned Merkle multi-openings (`verifyInputMmcs32_eq`,
`verifyFriMmcs32_eq`) and the multi-arity tensor-batched FRI verifier
(`verifyClaimsFromTensorMultiArity32_eq`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Proofs

/-! ### 10.8 Monomorphic Pruned Merkle Multi-Openings (`F32` & `E32`) -/

private theorem dimsMaxLogHeight_eq (dims : List Dimensions) :
    dimsMaxLogHeight dims = Merkle.maxLogHeight dims := by
  induction dims with
  | nil => rfl
  | cons d ds ih => unfold dimsMaxLogHeight Merkle.maxLogHeight; rw [ih]

private theorem dimsHasHeight_eq (h : Nat) (dims : List Dimensions) :
    dimsHasHeight h dims = Merkle.hasHeight dims h := by
  induction dims with
  | nil => rfl
  | cons d ds ih =>
    unfold dimsHasHeight Merkle.hasHeight
    rw [List.any_cons]
    by_cases he : d.logHeight = h
    · simp [he]
    · have hb : (d.logHeight == h) = false := beq_false_of_ne he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he, decide_false, Bool.false_or]
      exact ih

private theorem merkleParent32_base_eq (index : Nat) (d s : Digest) :
    merkleParent32 index d s = Merkle.parent (baseHasherSep .v6Batch) index d s := by
  unfold merkleParent32 Merkle.parent baseHasherSep
  dsimp only
  by_cases h : index % 2 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq d s
  · have hb : (index % 2 == 0) = false := beq_false_of_ne h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq s d

private theorem merkleParent32_ext3_eq (index : Nat) (d s : Digest) :
    merkleParent32 index d s = Merkle.parent (ext3HasherSep .v6Batch) index d s := by
  unfold merkleParent32 Merkle.parent ext3HasherSep
  dsimp only
  by_cases h : index % 2 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq d s
  · have hb : (index % 2 == 0) = false := beq_false_of_ne h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq s d

private theorem addSibling32_eq (sib : Digest) (below : List (Nat × List Digest)) :
    addSibling32 sib below = Pruned.addSibling sib below := by
  induction below with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨idx, path⟩
    unfold addSibling32 Pruned.addSibling
    rw [List.map_cons, ← Pruned.addSibling, ih]

private theorem lookupPath32_eq (key : Nat) (xs : List (Nat × List Digest)) :
    lookupPath32 key xs = xs.lookup key := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, path⟩
    unfold lookupPath32 List.lookup
    by_cases h : k = key
    · subst h; simp
    · have h1 : (k == key) = false := beq_false_of_ne h
      have h2 : (key == k) = false := beq_false_of_ne (Ne.symm h)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Generic insertion sort on `Nat`-keyed pairs, proved equal to `List.mergeSort (·.1 ≤ ·.1)`. -/
private def insertKey {α : Type} (x : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertKey x ys

private def insertSortKey {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | x :: xs => insertKey x (insertSortKey xs)

private theorem insertKey_append {α : Type} (a : Nat × α) :
    ∀ (l1 l2 : List (Nat × α)),
      (∀ b ∈ l1, ¬ (a.1 ≤ b.1)) →
      (∀ c ∈ l2, a.1 ≤ c.1) →
      insertKey a (l1 ++ l2) = l1 ++ a :: l2
  | [], [], _, _ => rfl
  | [], c :: cs, _, h2 => by
    have hc : a.1 ≤ c.1 := h2 c List.mem_cons_self
    simp [insertKey, hc]
  | b :: bs, l2, h1, h2 => by
    have hb : ¬ (a.1 ≤ b.1) := h1 b List.mem_cons_self
    simp only [List.cons_append, insertKey, hb, ↓reduceIte]
    rw [insertKey_append a bs l2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2]

private theorem insertSortKey_eq_mergeSort {α : Type} (l : List (Nat × α)) :
    insertSortKey l = l.mergeSort (fun a b => decide (a.1 ≤ b.1)) := by
  let le : (Nat × α) → (Nat × α) → Bool := fun a b => decide (a.1 ≤ b.1)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c h1 h2; simp only [le, decide_eq_true_eq] at h1 h2 ⊢; omega
  have htotal : ∀ a b, (le a b || le b a) = true := by
    intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega
  induction l with
  | nil => simp [insertSortKey]
  | cons a xs ih =>
    unfold insertSortKey
    rw [ih]
    obtain ⟨l1, l2, h1, h2, h3⟩ := List.mergeSort_cons htrans htotal a xs
    have hpw : (List.mergeSort (a :: xs) le).Pairwise (fun x y => le x y = true) :=
      List.pairwise_mergeSort htrans htotal (a :: xs)
    rw [h1, List.pairwise_append] at hpw
    have hge : ∀ c ∈ l2, a.1 ≤ c.1 := by
      intro c hc
      have hrel := (List.pairwise_cons.mp hpw.2.1).1 c hc
      simpa [le] using hrel
    have hlt : ∀ b ∈ l1, ¬ (a.1 ≤ b.1) := by
      intro b hb
      have hne := h3 b hb
      simp only [le, Bool.not_eq_true', decide_eq_false_iff_not] at hne
      exact hne
    change insertKey a (List.mergeSort xs le) = List.mergeSort (a :: xs) le
    rw [h2, h1]
    exact insertKey_append a l1 l2 hlt hge

private def eraseRepsKeyAux {α : Type} (prev : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | y :: ys => if prev == y.1 then eraseRepsKeyAux y.1 ys else y :: eraseRepsKeyAux y.1 ys

private def eraseRepsKey {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | x :: xs => x :: eraseRepsKeyAux x.1 xs

private theorem eraseRepsBy_loop_eq {α : Type} :
    ∀ (xs : List (Nat × α)) (a : Nat × α) (acc : List (Nat × α)),
      List.eraseRepsBy.loop (fun p q => p.1 == q.1) a xs acc =
        acc.reverse ++ a :: eraseRepsKeyAux a.1 xs
  | [], a, acc => by simp [List.eraseRepsBy.loop, eraseRepsKeyAux]
  | y :: ys, a, acc => by
    unfold List.eraseRepsBy.loop eraseRepsKeyAux
    by_cases h : a.1 = y.1
    · have hb : (a.1 == y.1) = true := beq_iff_eq.mpr h
      simp only [hb, ↓reduceIte]
      rw [eraseRepsBy_loop_eq ys a acc, h]
    · have hb : (a.1 == y.1) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [eraseRepsBy_loop_eq ys y (a :: acc), List.reverse_cons, List.append_assoc,
        List.singleton_append]

private theorem eraseRepsKey_eq {α : Type} (xs : List (Nat × α)) :
    eraseRepsKey xs = xs.eraseRepsBy (fun a b => a.1 == b.1) := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    unfold eraseRepsKey List.eraseRepsBy
    dsimp only
    rw [eraseRepsBy_loop_eq rest a [], List.reverse_nil, List.nil_append]

private theorem map_insertKey {α β : Type} (f : α → β) (x : Nat × α) :
    ∀ (xs : List (Nat × α)),
      insertKey (x.1, f x.2) (xs.map fun p => (p.1, f p.2)) =
        (insertKey x xs).map fun p => (p.1, f p.2)
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons]
    unfold insertKey
    by_cases h : x.1 ≤ y.1
    · simp [h]
    · simp only [h, ↓reduceIte, List.map_cons]
      rw [map_insertKey f x ys]

private theorem map_insertSortKey {α β : Type} (f : α → β) :
    ∀ (xs : List (Nat × α)),
      insertSortKey (xs.map fun p => (p.1, f p.2)) =
        (insertSortKey xs).map fun p => (p.1, f p.2)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons]
    unfold insertSortKey
    rw [map_insertSortKey f xs]
    exact map_insertKey f x (insertSortKey xs)

private theorem map_eraseRepsKeyAux {α β : Type} (f : α → β) :
    ∀ (prev : Nat) (xs : List (Nat × α)),
      eraseRepsKeyAux prev (xs.map fun p => (p.1, f p.2)) =
        (eraseRepsKeyAux prev xs).map fun p => (p.1, f p.2)
  | _, [] => rfl
  | prev, y :: ys => by
    simp only [List.map_cons]
    unfold eraseRepsKeyAux
    by_cases h : prev == y.1
    · simp only [h, ↓reduceIte]; exact map_eraseRepsKeyAux f y.1 ys
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [map_eraseRepsKeyAux f y.1 ys]

private theorem map_eraseRepsKey {α β : Type} (f : α → β) :
    ∀ (xs : List (Nat × α)),
      eraseRepsKey (xs.map fun p => (p.1, f p.2)) =
        (eraseRepsKey xs).map fun p => (p.1, f p.2)
  | [] => rfl
  | x :: xs => by
    simp only [eraseRepsKey, List.map_cons, map_eraseRepsKeyAux]

private theorem array_mapM_option_eq_some {α β : Type} (f : α → Option β) (xs : Array α) :
    ∀ (ys : Array β),
      xs.mapM f = some ys ↔
        ys.size = xs.size ∧ ∀ i (hi : i < xs.size), f xs[i] = ys[i]? := by
  intro ys
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList]
  have hgen : ∀ (l : List α) (acc : Array β) (out : Array β),
      l.foldlM (fun a x => a.push <$> f x) acc = some out ↔
        ∃ tail : List β, out.toList = acc.toList ++ tail ∧ tail.length = l.length ∧
          ∀ k (hk : k < l.length), f l[k] = tail[k]? := by
    intro l
    induction l with
    | nil =>
      intro acc out
      simp only [List.foldlM_nil, pure, Option.some.injEq, List.length_nil]
      constructor
      · intro h; subst h; exact ⟨[], by simp, rfl, fun k hk => by omega⟩
      · rintro ⟨tail, hout, hlen, _⟩
        have ht : tail = [] := List.eq_nil_of_length_eq_zero hlen
        subst ht; simp only [List.append_nil] at hout; exact Array.toList_inj.mp hout.symm
    | cons x xs ih =>
      intro acc out
      rw [List.foldlM_cons]
      cases hfx : f x with
      | none =>
        have hstep : (acc.push <$> (none : Option β)) = none := rfl
        rw [hstep]
        simp only [bind, Option.bind]
        constructor
        · intro h; cases h
        · rintro ⟨tail, _, hlen, hall⟩
          have h0 := hall 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          rw [hfx] at h0
          cases tail with
          | nil => simp at hlen
          | cons _ _ => simp at h0
      | some y =>
        have hstep : (acc.push <$> (some y : Option β)) = some (acc.push y) := rfl
        rw [hstep]
        simp only [bind, Option.bind]
        rw [ih (acc.push y) out]
        constructor
        · rintro ⟨tail, hout, hlen, hall⟩
          refine ⟨y :: tail, ?_, by simp [hlen], fun k hk => ?_⟩
          · simpa [Array.toList_push, List.append_assoc] using hout
          · cases k with
            | zero => simpa using hfx
            | succ k => simpa using hall k (by simpa using hk)
        · rintro ⟨tail, hout, hlen, hall⟩
          cases tail with
          | nil => simp at hlen
          | cons y' tail' =>
            have h0 := hall 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem?_cons_zero, hfx, Option.some.injEq] at h0
            subst h0
            refine ⟨tail', ?_, by simpa using hlen, fun k hk => ?_⟩
            · simpa [Array.toList_push, List.append_assoc] using hout
            · exact hall (k + 1) (by simpa using hk)
  rw [hgen xs.toList #[] ys]
  simp only [List.nil_append, Array.length_toList]
  constructor
  · rintro ⟨tail, hys, hlen, hall⟩
    have hsz : ys.size = xs.size := by rw [← Array.length_toList, hys, hlen]
    refine ⟨hsz, fun i hi => ?_⟩
    have h := hall i hi
    simp only [Array.getElem_toList] at h
    rw [h, ← Array.getElem?_toList, hys]
  · intro ⟨hsz, hall⟩
    refine ⟨ys.toList, rfl, by rw [Array.length_toList]; exact hsz, fun i hi => ?_⟩
    rw [Array.getElem?_toList]
    exact hall i hi

private theorem array_mapM_option_isSome {α β : Type} (f : α → Option β) (xs : Array α) :
    (xs.mapM f).isSome ↔ ∀ i (hi : i < xs.size), (f xs[i]).isSome := by
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList]
  have hgen : ∀ (l : List α) (acc : Array β),
      (l.foldlM (fun a x => a.push <$> f x) acc).isSome ↔
        ∀ x ∈ l, (f x).isSome := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldlM_cons]
      simp only [List.mem_cons]
      cases hfx : f x with
      | none =>
        have hstep : (acc.push <$> (none : Option β)) = none := rfl
        rw [hstep]
        simp only [bind, Option.bind, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        have h0 := hall x (Or.inl rfl)
        rw [hfx] at h0; cases h0
      | some y =>
        have hstep : (acc.push <$> (some y : Option β)) = some (acc.push y) := rfl
        rw [hstep]
        simp only [bind, Option.bind]
        rw [ih (acc.push y)]
        constructor
        · intro h z hz
          rcases hz with rfl | hz
          · simp [hfx]
          · exact h z hz
        · intro h z hz; exact h z (Or.inr hz)
  rw [hgen xs.toList #[]]
  constructor
  · intro h i hi; exact h xs[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
    exact h i hi

/-! #### `F32` Input MMCS -/

private def ofNodeF32 (n : Pruned.Node Goldilocks Digest) : PrunedNodeF32 where
  index := n.index
  digest := n.digest
  rows := n.rows.map (Array.map ofG)
  below := n.below

private theorem widthsMatchF32_eq :
    ∀ (dims : List Dimensions) (rows : List (Array Goldilocks)),
      widthsMatchF32 dims (rows.map (Array.map ofG)) = Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: dims, row :: rows => by
    simp only [List.map_cons, widthsMatchF32, Merkle.widthsMatch, Array.size_map]
    rw [widthsMatchF32_eq dims rows]

private theorem pushF32s_toList (row : Array F32) :
    ∀ (rem i : Nat) (acc : Array F32), i + rem = row.size →
      (pushGroupRowsF32.pushF32s row i rem acc).toList = acc.toList ++ row.toList.drop i
  | 0, i, acc, h => by
    have hge : row.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushGroupRowsF32.pushF32s, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold pushGroupRowsF32.pushF32s
    have hi : i < row.size := by omega
    have hiL : i < row.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [pushF32s_toList row rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL]
    simp only [Array.toList_push, Array.getElem_toList, List.append_assoc, List.singleton_append]

private theorem pushGroupRowsF32_toList :
    ∀ (dims : List Dimensions) (rows : List (Array Goldilocks)) (h : Nat) (acc : Array F32),
      (pushGroupRowsF32 dims (rows.map (Array.map ofG)) h acc).toList =
        acc.toList ++ (Merkle.groupRows dims rows h).map ofG
  | [], [], _, acc => by simp [pushGroupRowsF32, Merkle.groupRows]
  | [], _ :: _, _, acc => by simp [pushGroupRowsF32, Merkle.groupRows]
  | _ :: _, [], _, acc => by simp [pushGroupRowsF32, Merkle.groupRows]
  | d :: dims, row :: rows, h, acc => by
    simp only [List.map_cons, pushGroupRowsF32, Merkle.groupRows]
    by_cases he : d.logHeight = h
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [pushGroupRowsF32_toList dims rows h _, pushF32s_toList _ _ 0 _ (Nat.zero_add _),
        List.drop_zero, Array.toList_map, List.map_append, List.append_assoc]
    · have hb : (d.logHeight == h) = false := beq_false_of_ne he
      simp only [he, hb, Bool.false_eq_true, ↓reduceIte]
      exact pushGroupRowsF32_toList dims rows h acc

private theorem groupDigestF32_eq (dims : List Dimensions) (rows : List (Array Goldilocks)) (h : Nat) :
    groupDigestF32 dims (rows.map (Array.map ofG)) h =
      Merkle.groupDigest (baseHasherSep .v6Batch) dims rows h := by
  unfold groupDigestF32 Merkle.groupDigest
  have harr : pushGroupRowsF32 dims (rows.map (Array.map ofG)) h #[] =
      (Merkle.groupRows dims rows h).toArray.map ofG := by
    apply Array.toList_inj.mp
    rw [pushGroupRowsF32_toList, Array.toList_empty, List.nil_append, Array.toList_map,
      List.toList_toArray]
  rw [harr]
  exact b3HashLeafF32_eq _

private theorem injectF32_eq (dims : List Dimensions) (rows : List (Array Goldilocks)) (h : Nat)
    (d : Digest) :
    injectF32 dims (rows.map (Array.map ofG)) h d =
      Merkle.inject (baseHasherSep .v6Batch) dims rows h d := by
  unfold injectF32 Merkle.inject
  rw [dimsHasHeight_eq]
  by_cases hh : Merkle.hasHeight dims h = true
  · simp only [hh, ↓reduceIte, groupDigestF32_eq]; exact b3CompressMerklePair_eq _ _
  · simp [hh]

private theorem climbF32_eq (dims : List Dimensions) (rows : List (Array Goldilocks)) :
    ∀ (path : List Digest) (h index : Nat) (d : Digest),
      climbF32 dims (rows.map (Array.map ofG)) h index d path =
        Merkle.climb (baseHasherSep .v6Batch) dims rows h index d path
  | [], _, _, _ => rfl
  | sib :: path, h, index, d => by
    unfold climbF32 Merkle.climb
    rw [merkleParent32_base_eq, injectF32_eq]
    exact climbF32_eq dims rows path (h - 1) (index / 2) _

private theorem sortQueriesF32_eq (xs : List (Nat × List (Array F32))) :
    sortQueriesF32 xs = insertSortKey xs := by
  have hins : ∀ x ys, insertQueryF32 x ys = insertKey x ys := by
    intro x ys; induction ys with
    | nil => rfl
    | cons y ys ih => unfold insertQueryF32 insertKey; rw [ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold sortQueriesF32 insertSortKey; rw [ih, hins]

private theorem eraseRepsF32_eq (xs : List (Nat × List (Array F32))) :
    eraseRepsF32 xs = eraseRepsKey xs := by
  have haux : ∀ p ys, eraseRepsF32.eraseRepsF32Aux p ys = eraseRepsKeyAux p ys := by
    intro p ys; induction ys generalizing p with
    | nil => rfl
    | cons y ys ih => unfold eraseRepsF32.eraseRepsF32Aux eraseRepsKeyAux; rw [ih]
  cases xs with
  | nil => rfl
  | cons x xs => unfold eraseRepsF32 eraseRepsKey; dsimp only; rw [haux]

private theorem makeLeavesF32_eq (dims : List Dimensions) (top : Nat)
    (qs : List (Nat × List (Array Goldilocks))) :
    makeLeavesF32 dims top (eraseRepsF32 (sortQueriesF32 (qs.map fun p => (p.1, p.2.map (Array.map ofG))))) =
      (Pruned.leaves (baseHasherSep .v6Batch) dims top qs).map ofNodeF32 := by
  rw [sortQueriesF32_eq, eraseRepsF32_eq, map_insertSortKey, map_eraseRepsKey,
    insertSortKey_eq_mergeSort, eraseRepsKey_eq]
  unfold Pruned.leaves
  dsimp only
  generalize (qs.mergeSort (fun a b => decide (a.1 ≤ b.1))).eraseRepsBy (fun a b => a.1 == b.1) = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨idx, rows⟩
    simp only [List.map_cons, makeLeavesF32, ofNodeF32, groupDigestF32_eq]
    rw [ih]

private theorem zipQueriesF32_eq (indices : Array Nat) (openedRows : Array (Array (Array Goldilocks))) :
    ∀ (rem q : Nat), q + rem = indices.size → openedRows.size = indices.size →
      zipQueriesF32 indices (openedRows.map ofMatF) q rem =
        ((indices.toList.zip (openedRows.toList.map (·.toList))).drop q).map
          fun p => (p.1, p.2.map (Array.map ofG))
  | 0, q, hq, hsz => by
    have hge : (indices.toList.zip (openedRows.toList.map (·.toList))).length ≤ q := by
      simp [Array.length_toList, hsz]; omega
    simp [zipQueriesF32, List.drop_eq_nil_of_le hge]
  | rem + 1, q, hq, hsz => by
    unfold zipQueriesF32
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatF).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatF, arrayToListF32Rows_eq]
    rw [zipQueriesF32_eq indices openedRows rem (q + 1) (by omega) hsz]
    have hqL : q < (indices.toList.zip (openedRows.toList.map (·.toList))).length := by
      simp [Array.length_toList, hsz]; exact hq1
    rw [List.drop_eq_getElem_cons hqL, List.map_cons]
    simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList, Array.toList_map]

private theorem parentNodeF32_eq (dims : List Dimensions) (h : Nat)
    (node : Pruned.Node Goldilocks Digest) (sib : Digest) (belowSib : List (Nat × List Digest)) :
    parentNodeF32 dims h (ofNodeF32 node) sib belowSib =
      ofNodeF32 (node.parent (baseHasherSep .v6Batch) dims h sib belowSib) := by
  unfold parentNodeF32 Pruned.Node.parent ofNodeF32
  dsimp only
  rw [merkleParent32_base_eq, injectF32_eq, addSibling32_eq]

private theorem ascendF32Fuel_eq (dims : List Dimensions) (h : Nat) :
    ∀ (fuel : Nat) (nodes : List (Pruned.Node Goldilocks Digest)) (supplied : List Digest),
      nodes.length ≤ fuel →
      ascendF32Fuel dims h fuel (nodes.map ofNodeF32) supplied =
        (Pruned.ascend (baseHasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeF32, p.2)
  | _, [], supplied, _ => by simp [ascendF32Fuel, Pruned.ascend]
  | 0, _ :: _, _, hle => by simp at hle
  | fuel + 1, [node], supplied, _ => by
    simp only [List.map_cons, List.map_nil]
    unfold ascendF32Fuel Pruned.ascend
    cases supplied with
    | nil => rfl
    | cons sib sup1 =>
      simp [pure, parentNodeF32_eq]
  | fuel + 1, node :: next :: rest, supplied, hle => by
    simp only [List.map_cons]
    conv => lhs; unfold ascendF32Fuel
    conv => rhs; unfold Pruned.ascend
    dsimp only
    have hidx : (ofNodeF32 node).index = node.index := rfl
    have hidx2 : (ofNodeF32 next).index = next.index := rfl
    have hdig : (ofNodeF32 node).digest = node.digest := rfl
    have hdig2 : (ofNodeF32 next).digest = next.digest := rfl
    have hbel2 : (ofNodeF32 next).below = next.below := rfl
    rw [hidx, hidx2]
    by_cases hpar : node.index / 2 = next.index / 2
    · simp only [hpar, beq_self_eq_true, ↓reduceIte, bind, Option.bind, pure]
      rw [ascendF32Fuel_eq dims h fuel rest supplied (by simp at hle; omega)]
      cases Pruned.ascend (baseHasherSep .v6Batch) dims h rest supplied with
      | none => rfl
      | some ps =>
        rcases ps with ⟨parents, sup'⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
          List.cons.injEq, and_true, hdig, hdig2, hbel2]
        rw [addSibling32_eq]
        exact parentNodeF32_eq dims h node next.digest _
    · have hb : (node.index / 2 == next.index / 2) = false := beq_false_of_ne hpar
      simp only [hpar, hb, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
      cases supplied with
      | nil => rfl
      | cons sib sup1 =>
        dsimp only
        have hih := ascendF32Fuel_eq dims h fuel (next :: rest) sup1 (by simp at hle; omega)
        simp only [List.map_cons] at hih
        rw [hih]
        cases Pruned.ascend (baseHasherSep .v6Batch) dims h (next :: rest) sup1 with
        | none => rfl
        | some ps =>
          rcases ps with ⟨parents, sup2⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
            List.cons.injEq, and_true]
          exact parentNodeF32_eq dims h node sib []

private theorem walkF32_eq (dims : List Dimensions) :
    ∀ (h : Nat) (nodes : List (Pruned.Node Goldilocks Digest)) (supplied : List Digest),
      walkF32 dims h (nodes.map ofNodeF32) supplied =
        (Pruned.walk (baseHasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeF32, p.2)
  | 0, _, _ => rfl
  | h + 1, nodes, supplied => by
    unfold walkF32 Pruned.walk
    rw [List.length_map, ascendF32Fuel_eq dims h nodes.length nodes supplied (Nat.le_refl _)]
    cases Pruned.ascend (baseHasherSep .v6Batch) dims h nodes supplied with
    | none => rfl
    | some ps =>
      rcases ps with ⟨parents, sup'⟩
      simp only [Option.map_some, bind, Option.bind]
      exact walkF32_eq dims h parents sup'

private theorem flattenBelowF32_eq (nodes : List (Pruned.Node Goldilocks Digest)) :
    flattenBelowF32 (nodes.map ofNodeF32) = nodes.flatMap (·.below) := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, flattenBelowF32, List.flatMap_cons, ofNodeF32]
    rw [ih]

private theorem verifyOpeningsF32Loop_iff (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array Goldilocks)))
    (found : List (Nat × List Digest)) (hdims : dims.size ≠ 0) (hsz : openedRows.size = indices.size) :
    ∀ (rem q : Nat), q + rem = indices.size →
      (verifyOpeningsF32Loop root dims.toList (Merkle.maxLogHeight dims.toList) indices
          (openedRows.map ofMatF) found q rem = true ↔
        ∀ k, q ≤ k → (hk : k < indices.size) →
          ∃ revPath, found.lookup indices[k] = some revPath ∧
            Merkle.verifyOpening (baseHasherSep .v6Batch) root dims indices[k]
              (openedRows[k]'(by omega)) revPath.reverse = true)
  | 0, q, hq => by
    simp only [verifyOpeningsF32Loop, true_iff]; intro k h1 hk; omega
  | rem + 1, q, hq => by
    unfold verifyOpeningsF32Loop
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatF).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatF, arrayToListF32Rows_eq, lookupPath32_eq]
    cases hlu : found.lookup indices[q] with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨rp, hrp, _⟩ := hall q (Nat.le_refl _) hq1
      rw [hlu] at hrp; cases hrp
    | some revPath =>
      dsimp only
      have hopen :
          (widthsMatchF32 dims.toList (openedRows[q].map (Array.map ofG)).toList &&
            revPath.reverse.length == Merkle.maxLogHeight dims.toList &&
            decide (indices[q] < 2 ^ Merkle.maxLogHeight dims.toList) &&
            digestBeq (climbF32 dims.toList (openedRows[q].map (Array.map ofG)).toList
              (Merkle.maxLogHeight dims.toList) indices[q]
              (groupDigestF32 dims.toList (openedRows[q].map (Array.map ofG)).toList
                (Merkle.maxLogHeight dims.toList)) revPath.reverse) root) =
          Merkle.verifyOpening (baseHasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse := by
        unfold Merkle.verifyOpening
        have hdne : (dims.size != 0) = true := bne_iff_ne.mpr hdims
        simp only [hdne, Bool.true_and, Array.toList_map, widthsMatchF32_eq, groupDigestF32_eq,
          climbF32_eq, digestBeq_eq]
      rw [hopen]
      by_cases hok : Merkle.verifyOpening (baseHasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse = true
      · simp only [hok, ↓reduceIte]
        rw [verifyOpeningsF32Loop_iff root dims indices openedRows found hdims hsz rem (q + 1) (by omega)]
        constructor
        · intro hrest k hk1 hk2
          by_cases hkq : k = q
          · subst hkq; exact ⟨revPath, hlu, hok⟩
          · exact hrest k (by omega) hk2
        · intro hall k hk1 hk2; exact hall k (by omega) hk2
      · simp only [hok, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        obtain ⟨rp, hrp, hv⟩ := hall q (Nat.le_refl _) hq1
        rw [hlu, Option.some.injEq] at hrp; subst hrp
        exact hok hv

private theorem verifyInputMmcs32_eq (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array Goldilocks)))
    (proof : PrunedPaths Digest) :
    verifyInputMmcs32 root dims indices (openedRows.map ofMatF) proof =
      v6InputMmcs.verifyMultiBatch root dims indices openedRows proof := by
  unfold verifyInputMmcs32 v6InputMmcs prunedMmcs restorePaths
  dsimp only
  simp only [Array.size_map, arrayToListDims_eq, arrayToListDigest_eq]
  have hem : dims.isEmpty = (dims.size == 0) := by
    unfold Array.isEmpty; rfl
  by_cases hbad : (dims.size == 0 || openedRows.size != indices.size) = true
  · have hbad2 : (dims.isEmpty || openedRows.size != indices.size) = true := by rw [hem]; exact hbad
    simp [hbad, hbad2]
  · have hbadF : (dims.size == 0 || openedRows.size != indices.size) = false := Bool.eq_false_iff.mpr hbad
    have hbad2F : (dims.isEmpty || openedRows.size != indices.size) = false := by rw [hem]; exact hbadF
    simp only [hbadF, hbad2F, Bool.false_eq_true, ↓reduceIte]
    have hdims : dims.size ≠ 0 := by
      intro h0; apply hbad; simp [h0]
    have hsz : openedRows.size = indices.size := by
      by_cases h : openedRows.size = indices.size
      · exact h
      · exfalso; apply hbad; simp [bne_iff_ne, h]
    rw [dimsMaxLogHeight_eq, zipQueriesF32_eq indices openedRows indices.size 0 (Nat.zero_add _) hsz,
      List.drop_zero, makeLeavesF32_eq, walkF32_eq]
    cases Pruned.walk (baseHasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
        (Pruned.leaves (baseHasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
          (indices.toList.zip (openedRows.toList.map (·.toList)))) proof.siblingHashes.toList with
    | none => simp
    | some ns =>
      rcases ns with ⟨nodes, sup⟩
      cases sup with
      | cons _ _ => simp
      | nil =>
        simp only [Option.map_some, flattenBelowF32_eq]
        generalize nodes.flatMap (·.below) = found
        apply Bool.eq_iff_iff.mpr
        rw [verifyOpeningsF32Loop_iff root dims indices openedRows found hdims hsz indices.size 0 (Nat.zero_add _)]
        cases hmap : indices.mapM (fun index => (found.lookup index).map List.reverse) with
        | none =>
          simp only [Bool.false_eq_true, iff_false]
          intro hall
          have his : (indices.mapM (fun index => (found.lookup index).map List.reverse)).isSome := by
            rw [array_mapM_option_isSome]
            intro i hi
            obtain ⟨rp, hrp, _⟩ := hall i (Nat.zero_le _) hi
            simp [hrp]
          rw [hmap] at his; cases his
        | some paths =>
          obtain ⟨hpsz, hpget⟩ := (array_mapM_option_eq_some _ indices paths).mp hmap
          unfold Merkle.verifyOpenings
          simp only [hsz, hpsz, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
          constructor
          · intro hall q hq
            obtain ⟨rp, hrp, hv⟩ := hall q (Nat.zero_le _) hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            rw [hrp, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
            simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
              Array.getElem?_eq_getElem hq3, ← hpq]
            exact hv
          · intro hall q _ hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            cases hlu : found.lookup indices[q] with
            | none => rw [hlu, Array.getElem?_eq_getElem hq3] at hpq; cases hpq
            | some rp =>
              rw [hlu, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
              have hv := hall q hq
              simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
                Array.getElem?_eq_getElem hq3, ← hpq] at hv
              exact ⟨rp, rfl, hv⟩

/-! #### `E32` FRI MMCS -/

private def ofNodeE32 (n : Pruned.Node GoldilocksExt3 Digest) : PrunedNodeE32 where
  index := n.index
  digest := n.digest
  rows := n.rows.map (Array.map ofE)
  below := n.below

private theorem widthsMatchE32_eq :
    ∀ (dims : List Dimensions) (rows : List (Array GoldilocksExt3)),
      widthsMatchE32 dims (rows.map (Array.map ofE)) = Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: dims, row :: rows => by
    simp only [List.map_cons, widthsMatchE32, Merkle.widthsMatch, Array.size_map]
    rw [widthsMatchE32_eq dims rows]

private theorem pushE32s_toList (row : Array E32) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = row.size →
      (pushGroupRowsE32.pushE32s row i rem acc).toList = acc.toList ++ row.toList.drop i
  | 0, i, acc, h => by
    have hge : row.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushGroupRowsE32.pushE32s, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold pushGroupRowsE32.pushE32s
    have hi : i < row.size := by omega
    have hiL : i < row.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [pushE32s_toList row rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL]
    simp only [Array.toList_push, Array.getElem_toList, List.append_assoc, List.singleton_append]

private theorem pushGroupRowsE32_toList :
    ∀ (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) (h : Nat) (acc : Array E32),
      (pushGroupRowsE32 dims (rows.map (Array.map ofE)) h acc).toList =
        acc.toList ++ (Merkle.groupRows dims rows h).map ofE
  | [], [], _, acc => by simp [pushGroupRowsE32, Merkle.groupRows]
  | [], _ :: _, _, acc => by simp [pushGroupRowsE32, Merkle.groupRows]
  | _ :: _, [], _, acc => by simp [pushGroupRowsE32, Merkle.groupRows]
  | d :: dims, row :: rows, h, acc => by
    simp only [List.map_cons, pushGroupRowsE32, Merkle.groupRows]
    by_cases he : d.logHeight = h
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [pushGroupRowsE32_toList dims rows h _, pushE32s_toList _ _ 0 _ (Nat.zero_add _),
        List.drop_zero, Array.toList_map, List.map_append, List.append_assoc]
    · have hb : (d.logHeight == h) = false := beq_false_of_ne he
      simp only [he, hb, Bool.false_eq_true, ↓reduceIte]
      exact pushGroupRowsE32_toList dims rows h acc

private theorem groupDigestE32_eq (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) (h : Nat) :
    groupDigestE32 dims (rows.map (Array.map ofE)) h =
      Merkle.groupDigest (ext3HasherSep .v6Batch) dims rows h := by
  unfold groupDigestE32 Merkle.groupDigest
  have harr : pushGroupRowsE32 dims (rows.map (Array.map ofE)) h #[] =
      (Merkle.groupRows dims rows h).toArray.map ofE := by
    apply Array.toList_inj.mp
    rw [pushGroupRowsE32_toList, Array.toList_empty, List.nil_append, Array.toList_map,
      List.toList_toArray]
  rw [harr]
  exact b3HashLeafE32_eq _

private theorem injectE32_eq (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) (h : Nat)
    (d : Digest) :
    injectE32 dims (rows.map (Array.map ofE)) h d =
      Merkle.inject (ext3HasherSep .v6Batch) dims rows h d := by
  unfold injectE32 Merkle.inject
  rw [dimsHasHeight_eq]
  by_cases hh : Merkle.hasHeight dims h = true
  · simp only [hh, ↓reduceIte, groupDigestE32_eq]; exact b3CompressMerklePair_eq _ _
  · simp [hh]

private theorem climbE32_eq (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) :
    ∀ (path : List Digest) (h index : Nat) (d : Digest),
      climbE32 dims (rows.map (Array.map ofE)) h index d path =
        Merkle.climb (ext3HasherSep .v6Batch) dims rows h index d path
  | [], _, _, _ => rfl
  | sib :: path, h, index, d => by
    unfold climbE32 Merkle.climb
    rw [merkleParent32_ext3_eq, injectE32_eq]
    exact climbE32_eq dims rows path (h - 1) (index / 2) _

private theorem sortQueriesE32_eq (xs : List (Nat × List (Array E32))) :
    sortQueriesE32 xs = insertSortKey xs := by
  have hins : ∀ x ys, insertQueryE32 x ys = insertKey x ys := by
    intro x ys; induction ys with
    | nil => rfl
    | cons y ys ih => unfold insertQueryE32 insertKey; rw [ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold sortQueriesE32 insertSortKey; rw [ih, hins]

private theorem eraseRepsE32_eq (xs : List (Nat × List (Array E32))) :
    eraseRepsE32 xs = eraseRepsKey xs := by
  have haux : ∀ p ys, eraseRepsE32.eraseRepsE32Aux p ys = eraseRepsKeyAux p ys := by
    intro p ys; induction ys generalizing p with
    | nil => rfl
    | cons y ys ih => unfold eraseRepsE32.eraseRepsE32Aux eraseRepsKeyAux; rw [ih]
  cases xs with
  | nil => rfl
  | cons x xs => unfold eraseRepsE32 eraseRepsKey; dsimp only; rw [haux]

private theorem makeLeavesE32_eq (dims : List Dimensions) (top : Nat)
    (qs : List (Nat × List (Array GoldilocksExt3))) :
    makeLeavesE32 dims top (eraseRepsE32 (sortQueriesE32 (qs.map fun p => (p.1, p.2.map (Array.map ofE))))) =
      (Pruned.leaves (ext3HasherSep .v6Batch) dims top qs).map ofNodeE32 := by
  rw [sortQueriesE32_eq, eraseRepsE32_eq, map_insertSortKey, map_eraseRepsKey,
    insertSortKey_eq_mergeSort, eraseRepsKey_eq]
  unfold Pruned.leaves
  dsimp only
  generalize (qs.mergeSort (fun a b => decide (a.1 ≤ b.1))).eraseRepsBy (fun a b => a.1 == b.1) = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨idx, rows⟩
    simp only [List.map_cons, makeLeavesE32, ofNodeE32, groupDigestE32_eq]
    rw [ih]

private theorem zipQueriesE32_eq (indices : Array Nat) (openedRows : Array (Array (Array GoldilocksExt3))) :
    ∀ (rem q : Nat), q + rem = indices.size → openedRows.size = indices.size →
      zipQueriesE32 indices (openedRows.map ofMatE) q rem =
        ((indices.toList.zip (openedRows.toList.map (·.toList))).drop q).map
          fun p => (p.1, p.2.map (Array.map ofE))
  | 0, q, hq, hsz => by
    have hge : (indices.toList.zip (openedRows.toList.map (·.toList))).length ≤ q := by
      simp [Array.length_toList, hsz]; omega
    simp [zipQueriesE32, List.drop_eq_nil_of_le hge]
  | rem + 1, q, hq, hsz => by
    unfold zipQueriesE32
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatE).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatE, arrayToListE32Rows_eq]
    rw [zipQueriesE32_eq indices openedRows rem (q + 1) (by omega) hsz]
    have hqL : q < (indices.toList.zip (openedRows.toList.map (·.toList))).length := by
      simp [Array.length_toList, hsz]; exact hq1
    rw [List.drop_eq_getElem_cons hqL, List.map_cons]
    simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList, Array.toList_map]

private theorem parentNodeE32_eq (dims : List Dimensions) (h : Nat)
    (node : Pruned.Node GoldilocksExt3 Digest) (sib : Digest) (belowSib : List (Nat × List Digest)) :
    parentNodeE32 dims h (ofNodeE32 node) sib belowSib =
      ofNodeE32 (node.parent (ext3HasherSep .v6Batch) dims h sib belowSib) := by
  unfold parentNodeE32 Pruned.Node.parent ofNodeE32
  dsimp only
  rw [merkleParent32_ext3_eq, injectE32_eq, addSibling32_eq]

private theorem ascendE32Fuel_eq (dims : List Dimensions) (h : Nat) :
    ∀ (fuel : Nat) (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (supplied : List Digest),
      nodes.length ≤ fuel →
      ascendE32Fuel dims h fuel (nodes.map ofNodeE32) supplied =
        (Pruned.ascend (ext3HasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeE32, p.2)
  | _, [], supplied, _ => by simp [ascendE32Fuel, Pruned.ascend]
  | 0, _ :: _, _, hle => by simp at hle
  | fuel + 1, [node], supplied, _ => by
    simp only [List.map_cons, List.map_nil]
    unfold ascendE32Fuel Pruned.ascend
    cases supplied with
    | nil => rfl
    | cons sib sup1 =>
      simp [pure, parentNodeE32_eq]
  | fuel + 1, node :: next :: rest, supplied, hle => by
    simp only [List.map_cons]
    conv => lhs; unfold ascendE32Fuel
    conv => rhs; unfold Pruned.ascend
    dsimp only
    have hidx : (ofNodeE32 node).index = node.index := rfl
    have hidx2 : (ofNodeE32 next).index = next.index := rfl
    have hdig : (ofNodeE32 node).digest = node.digest := rfl
    have hdig2 : (ofNodeE32 next).digest = next.digest := rfl
    have hbel2 : (ofNodeE32 next).below = next.below := rfl
    rw [hidx, hidx2]
    by_cases hpar : node.index / 2 = next.index / 2
    · simp only [hpar, beq_self_eq_true, ↓reduceIte, bind, Option.bind, pure]
      rw [ascendE32Fuel_eq dims h fuel rest supplied (by simp at hle; omega)]
      cases Pruned.ascend (ext3HasherSep .v6Batch) dims h rest supplied with
      | none => rfl
      | some ps =>
        rcases ps with ⟨parents, sup'⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
          List.cons.injEq, and_true, hdig, hdig2, hbel2]
        rw [addSibling32_eq]
        exact parentNodeE32_eq dims h node next.digest _
    · have hb : (node.index / 2 == next.index / 2) = false := beq_false_of_ne hpar
      simp only [hpar, hb, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
      cases supplied with
      | nil => rfl
      | cons sib sup1 =>
        dsimp only
        have hih := ascendE32Fuel_eq dims h fuel (next :: rest) sup1 (by simp at hle; omega)
        simp only [List.map_cons] at hih
        rw [hih]
        cases Pruned.ascend (ext3HasherSep .v6Batch) dims h (next :: rest) sup1 with
        | none => rfl
        | some ps =>
          rcases ps with ⟨parents, sup2⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
            List.cons.injEq, and_true]
          exact parentNodeE32_eq dims h node sib []

private theorem walkE32_eq (dims : List Dimensions) :
    ∀ (h : Nat) (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (supplied : List Digest),
      walkE32 dims h (nodes.map ofNodeE32) supplied =
        (Pruned.walk (ext3HasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeE32, p.2)
  | 0, _, _ => rfl
  | h + 1, nodes, supplied => by
    unfold walkE32 Pruned.walk
    rw [List.length_map, ascendE32Fuel_eq dims h nodes.length nodes supplied (Nat.le_refl _)]
    cases Pruned.ascend (ext3HasherSep .v6Batch) dims h nodes supplied with
    | none => rfl
    | some ps =>
      rcases ps with ⟨parents, sup'⟩
      simp only [Option.map_some, bind, Option.bind]
      exact walkE32_eq dims h parents sup'

private theorem flattenBelowE32_eq (nodes : List (Pruned.Node GoldilocksExt3 Digest)) :
    flattenBelowE32 (nodes.map ofNodeE32) = nodes.flatMap (·.below) := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, flattenBelowE32, List.flatMap_cons, ofNodeE32]
    rw [ih]

private theorem verifyOpeningsE32Loop_iff (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array GoldilocksExt3)))
    (found : List (Nat × List Digest)) (hdims : dims.size ≠ 0) (hsz : openedRows.size = indices.size) :
    ∀ (rem q : Nat), q + rem = indices.size →
      (verifyOpeningsE32Loop root dims.toList (Merkle.maxLogHeight dims.toList) indices
          (openedRows.map ofMatE) found q rem = true ↔
        ∀ k, q ≤ k → (hk : k < indices.size) →
          ∃ revPath, found.lookup indices[k] = some revPath ∧
            Merkle.verifyOpening (ext3HasherSep .v6Batch) root dims indices[k]
              (openedRows[k]'(by omega)) revPath.reverse = true)
  | 0, q, hq => by
    simp only [verifyOpeningsE32Loop, true_iff]; intro k h1 hk; omega
  | rem + 1, q, hq => by
    unfold verifyOpeningsE32Loop
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatE).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatE, arrayToListE32Rows_eq, lookupPath32_eq]
    cases hlu : found.lookup indices[q] with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨rp, hrp, _⟩ := hall q (Nat.le_refl _) hq1
      rw [hlu] at hrp; cases hrp
    | some revPath =>
      dsimp only
      have hopen :
          (widthsMatchE32 dims.toList (openedRows[q].map (Array.map ofE)).toList &&
            revPath.reverse.length == Merkle.maxLogHeight dims.toList &&
            decide (indices[q] < 2 ^ Merkle.maxLogHeight dims.toList) &&
            digestBeq (climbE32 dims.toList (openedRows[q].map (Array.map ofE)).toList
              (Merkle.maxLogHeight dims.toList) indices[q]
              (groupDigestE32 dims.toList (openedRows[q].map (Array.map ofE)).toList
                (Merkle.maxLogHeight dims.toList)) revPath.reverse) root) =
          Merkle.verifyOpening (ext3HasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse := by
        unfold Merkle.verifyOpening
        have hdne : (dims.size != 0) = true := bne_iff_ne.mpr hdims
        simp only [hdne, Bool.true_and, Array.toList_map, widthsMatchE32_eq, groupDigestE32_eq,
          climbE32_eq, digestBeq_eq]
      rw [hopen]
      by_cases hok : Merkle.verifyOpening (ext3HasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse = true
      · simp only [hok, ↓reduceIte]
        rw [verifyOpeningsE32Loop_iff root dims indices openedRows found hdims hsz rem (q + 1) (by omega)]
        constructor
        · intro hrest k hk1 hk2
          by_cases hkq : k = q
          · subst hkq; exact ⟨revPath, hlu, hok⟩
          · exact hrest k (by omega) hk2
        · intro hall k hk1 hk2; exact hall k (by omega) hk2
      · simp only [hok, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        obtain ⟨rp, hrp, hv⟩ := hall q (Nat.le_refl _) hq1
        rw [hlu, Option.some.injEq] at hrp; subst hrp
        exact hok hv

private theorem verifyFriMmcs32_eq (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array GoldilocksExt3)))
    (proof : PrunedPaths Digest) :
    verifyFriMmcs32 root dims indices (openedRows.map ofMatE) proof =
      v6FriMmcs.verifyMultiBatch root dims indices openedRows proof := by
  unfold verifyFriMmcs32 v6FriMmcs prunedMmcs restorePaths
  dsimp only
  simp only [Array.size_map, arrayToListDims_eq, arrayToListDigest_eq]
  have hem : dims.isEmpty = (dims.size == 0) := by
    unfold Array.isEmpty; rfl
  by_cases hbad : (dims.size == 0 || openedRows.size != indices.size) = true
  · have hbad2 : (dims.isEmpty || openedRows.size != indices.size) = true := by rw [hem]; exact hbad
    simp [hbad, hbad2]
  · have hbadF : (dims.size == 0 || openedRows.size != indices.size) = false := Bool.eq_false_iff.mpr hbad
    have hbad2F : (dims.isEmpty || openedRows.size != indices.size) = false := by rw [hem]; exact hbadF
    simp only [hbadF, hbad2F, Bool.false_eq_true, ↓reduceIte]
    have hdims : dims.size ≠ 0 := by
      intro h0; apply hbad; simp [h0]
    have hsz : openedRows.size = indices.size := by
      by_cases h : openedRows.size = indices.size
      · exact h
      · exfalso; apply hbad; simp [bne_iff_ne, h]
    rw [dimsMaxLogHeight_eq, zipQueriesE32_eq indices openedRows indices.size 0 (Nat.zero_add _) hsz,
      List.drop_zero, makeLeavesE32_eq, walkE32_eq]
    cases Pruned.walk (ext3HasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
        (Pruned.leaves (ext3HasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
          (indices.toList.zip (openedRows.toList.map (·.toList)))) proof.siblingHashes.toList with
    | none => simp
    | some ns =>
      rcases ns with ⟨nodes, sup⟩
      cases sup with
      | cons _ _ => simp
      | nil =>
        simp only [Option.map_some, flattenBelowE32_eq]
        generalize nodes.flatMap (·.below) = found
        apply Bool.eq_iff_iff.mpr
        rw [verifyOpeningsE32Loop_iff root dims indices openedRows found hdims hsz indices.size 0 (Nat.zero_add _)]
        cases hmap : indices.mapM (fun index => (found.lookup index).map List.reverse) with
        | none =>
          simp only [Bool.false_eq_true, iff_false]
          intro hall
          have his : (indices.mapM (fun index => (found.lookup index).map List.reverse)).isSome := by
            rw [array_mapM_option_isSome]
            intro i hi
            obtain ⟨rp, hrp, _⟩ := hall i (Nat.zero_le _) hi
            simp [hrp]
          rw [hmap] at his; cases his
        | some paths =>
          obtain ⟨hpsz, hpget⟩ := (array_mapM_option_eq_some _ indices paths).mp hmap
          unfold Merkle.verifyOpenings
          simp only [hsz, hpsz, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
          constructor
          · intro hall q hq
            obtain ⟨rp, hrp, hv⟩ := hall q (Nat.zero_le _) hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            rw [hrp, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
            simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
              Array.getElem?_eq_getElem hq3, ← hpq]
            exact hv
          · intro hall q _ hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            cases hlu : found.lookup indices[q] with
            | none => rw [hlu, Array.getElem?_eq_getElem hq3] at hpq; cases hpq
            | some rp =>
              rw [hlu, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
              have hv := hall q hq
              simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
                Array.getElem?_eq_getElem hq3, ← hpq] at hv
              exact ⟨rp, rfl, hv⟩

/-! ### 10.9 Monomorphic Multi-Arity Tensor-Batched FRI Verifier -/

private theorem pushLoop_eq_ofFn_aux {α : Type} {n : Nat} (f : Fin n → α)
    (loop : Nat → Nat → Array α → Array α)
    (h0 : ∀ i acc, loop i 0 acc = acc)
    (hs : ∀ i rem acc (hi : i < n), loop i (rem + 1) acc = loop (i + 1) rem (acc.push (f ⟨i, hi⟩))) :
    ∀ (rem i : Nat) (acc : Array α), i + rem = n →
      (loop i rem acc).toList = acc.toList ++ (Array.ofFn f).toList.drop i
  | 0, i, acc, h => by
    have hge : (Array.ofFn f).toList.length ≤ i := by simp; omega
    rw [h0, List.drop_eq_nil_of_le hge, List.append_nil]
  | rem + 1, i, acc, h => by
    have hi : i < n := by omega
    rw [hs i rem acc hi, pushLoop_eq_ofFn_aux f loop h0 hs rem (i + 1) _ (by omega)]
    have hiL : i < (Array.ofFn f).toList.length := by simp; exact hi
    rw [List.drop_eq_getElem_cons hiL]
    simp only [Array.getElem_toList, Array.getElem_ofFn, Array.toList_push,
      List.append_assoc, List.singleton_append]

private theorem pushLoop_eq_ofFn {α : Type} {n : Nat} (f : Fin n → α)
    (loop : Nat → Nat → Array α → Array α)
    (h0 : ∀ i acc, loop i 0 acc = acc)
    (hs : ∀ i rem acc (hi : i < n), loop i (rem + 1) acc = loop (i + 1) rem (acc.push (f ⟨i, hi⟩)))
    (c : Nat) :
    loop 0 n (Array.emptyWithCapacity c) = Array.ofFn f := by
  apply Array.toList_inj.mp
  rw [pushLoop_eq_ofFn_aux f loop h0 hs n 0 _ (Nat.zero_add n), List.drop_zero]
  simp [Array.emptyWithCapacity]

private theorem array_map_ofFn {α β : Type} {n : Nat} (g : α → β) (f : Fin n → α) :
    (Array.ofFn f).map g = Array.ofFn (fun i => g (f i)) := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp

private theorem allRangeLoop_eq_aux {n : Nat} (P : Nat → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem, i < n → loop i (rem + 1) = (if P i then loop (i + 1) rem else false)) :
    ∀ (rem i : Nat), i + rem = n → loop i rem = (List.range' i rem 1).all P
  | 0, i, _ => by rw [h0]; rfl
  | rem + 1, i, h => by
    rw [hs i rem (by omega), List.range'_succ, List.all_cons, allRangeLoop_eq_aux P loop h0 hs rem (i + 1) (by omega)]
    cases P i <;> rfl

theorem allRangeLoop_eq {n : Nat} (P : Nat → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem, i < n → loop i (rem + 1) = (if P i then loop (i + 1) rem else false)) :
    loop 0 n = (List.range n).all P := by
  rw [allRangeLoop_eq_aux P loop h0 hs n 0 (Nat.zero_add n), ← List.range_eq_range']

private theorem allArrayLoop_eq_aux {α : Type} (xs : Array α) (P : α → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem (hi : i < xs.size), loop i (rem + 1) = (if P xs[i] then loop (i + 1) rem else false)) :
    ∀ (rem i : Nat), i + rem = xs.size → loop i rem = (xs.toList.drop i).all P
  | 0, i, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    rw [h0, List.drop_eq_nil_of_le hge]; rfl
  | rem + 1, i, h => by
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    rw [hs i rem hi, List.drop_eq_getElem_cons hiL, List.all_cons,
      allArrayLoop_eq_aux xs P loop h0 hs rem (i + 1) (by omega)]
    simp only [Array.getElem_toList]
    cases P xs[i] <;> rfl

theorem allArrayLoop_eq {α : Type} (xs : Array α) (P : α → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem (hi : i < xs.size), loop i (rem + 1) = (if P xs[i] then loop (i + 1) rem else false)) :
    loop 0 xs.size = xs.all P := by
  rw [allArrayLoop_eq_aux xs P loop h0 hs xs.size 0 (Nat.zero_add _), List.drop_zero,
    ← Array.all_toList]

private theorem reverseBitsLen32_eq (x bits : Nat) :
    reverseBitsLen32 x bits = reverseBitsLen x bits := by
  have hgo : ∀ b v acc, reverseBitsLen32.go b v acc = reverseBitsLen.go b v acc := by
    intro b; induction b with
    | zero => intros; rfl
    | succ b ih => intros; unfold reverseBitsLen32.go reverseBitsLen.go; exact ih _ _
  exact hgo bits x 0

private theorem reverseBitsLen32_go_lt :
    ∀ (b v acc : Nat), reverseBitsLen32.go b v acc < (acc + 1) * 2 ^ b
  | 0, _, acc => by unfold reverseBitsLen32.go; simp
  | b + 1, v, acc => by
    unfold reverseBitsLen32.go
    have ih := reverseBitsLen32_go_lt b (v / 2) (2 * acc + v % 2)
    have hmod : v % 2 ≤ 1 := by omega
    have hmul : (2 * acc + v % 2 + 1) * 2 ^ b ≤ (acc + 1) * 2 ^ (b + 1) := by
      rw [Nat.pow_succ]
      have h1 : (acc + 1) * (2 ^ b * 2) = (2 * acc + 2) * 2 ^ b := by
        rw [Nat.mul_comm (2 ^ b) 2, ← Nat.mul_assoc]; congr 1; omega
      rw [h1]
      exact Nat.mul_le_mul_right (2 ^ b) (by omega)
    omega

private theorem reverseBitsLen32_lt (x b : Nat) : reverseBitsLen32 x b < 2 ^ b := by
  unfold reverseBitsLen32
  simpa using reverseBitsLen32_go_lt b x 0

private theorem domainPoint32_eq {n j : Nat} (hn : n ≤ 32) (hj : j ≤ n) (index : Nat) :
    domainPoint32 n j index = ofG (Fri.domainPoint (F := Goldilocks) n j index) := by
  unfold domainPoint32 Fri.domainPoint
  have hpow1 : 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : j ≤ 32)) (by decide)
  have hpow2 : reverseBitsLen32 index (n - j) < 2 ^ 64 :=
    Nat.lt_trans (reverseBitsLen32_lt index (n - j))
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : n - j ≤ 32)) (by decide))
  rw [F32.twoAdicGenerator_eq, F32.pow_ofG _ hpow1, F32.pow_ofG _ hpow2, reverseBitsLen32_eq]
  rfl

private theorem cosetPoint32_eq {n j : Nat} (hn : n ≤ 32) (hj : j ≤ n) (index : Nat) :
    cosetPoint32 n j index = ofE (Fri.cosetPoint (F := Goldilocks) (EF := GoldilocksExt3) n j index) := by
  unfold cosetPoint32 Fri.cosetPoint
  rw [domainPoint32_eq hn hj index, ← ofG_generator, F32.mul_ofG, E32.embed_ofG]
  rfl

private theorem hornerLoop32_eq (coeffs : Array GoldilocksExt3) (x : GoldilocksExt3) :
    ∀ (i : Nat) (acc : GoldilocksExt3), i ≤ coeffs.size →
      hornerLoop32 (coeffs.map ofE) (ofE x) i (ofE acc) =
        ofE ((coeffs.toList.take i).foldr (fun coeff a => a * x + coeff) acc)
  | 0, _, _ => rfl
  | i + 1, acc, hi => by
    unfold hornerLoop32
    dsimp only
    have hlt : i < coeffs.size := by omega
    have hltM : i < (coeffs.map ofE).size := by simpa using hlt
    have hltL : i < coeffs.toList.length := by simpa using hlt
    rw [array_getD_lt _ _ hltM, Array.getElem_map, E32.mul_ofE, E32.add_ofE]
    have hstep := hornerLoop32_eq coeffs x i (acc * x + coeffs[i]) (by omega)
    change hornerLoop32 (coeffs.map ofE) (ofE x) i (ofE (acc * x + coeffs[i])) = _
    rw [hstep, List.take_succ_eq_append_getElem hltL, List.foldr_append]
    rfl

private theorem horner32_eq (coeffs : Array GoldilocksExt3) (x : GoldilocksExt3) :
    horner32 (coeffs.map ofE) (ofE x) = ofE (horner coeffs x) := by
  unfold horner32 horner
  simp only [Array.size_map, ← ofE_zero]
  rw [hornerLoop32_eq coeffs x coeffs.size GoldilocksExt3.zero (Nat.le_refl _)]
  have htake : coeffs.toList.take coeffs.size = coeffs.toList :=
    List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _)
  rw [htake, Array.foldr_toList]
  rfl

/-! #### Claim Embeddings, Shape, Schedule, and Tensor Batching -/

def ofPointOpening (p : PointOpening GoldilocksExt3) : PointOpening E32 where
  point := ofE p.point
  values := p.values.map ofE

def ofMatrixOpening (m : MatrixOpening GoldilocksExt3) : MatrixOpening E32 where
  logDegree := m.logDegree
  points := m.points.map ofPointOpening

def ofCommitmentOpening (c : CommitmentOpening GoldilocksExt3 Digest) :
    CommitmentOpening E32 Digest where
  commitment := c.commitment
  matrices := c.matrices.map ofMatrixOpening

private def ofTensorSchedule (s : TensorSchedule GoldilocksExt3) : TensorSchedule E32 where
  colChallenges := s.colChallenges.map ofE
  openChallenges := s.openChallenges.map ofE
  colWeights := s.colWeights.map ofE
  openWeights := s.openWeights.map ofE

private def ofTensorChallenges (c : TensorChallenges GoldilocksExt3) : TensorChallenges E32 where
  schedule := ofTensorSchedule c.schedule
  betas := c.betas.map ofE
  powOk := c.powOk
  indices := c.indices

private def ofQueryResultMulti (q : QueryResultMulti GoldilocksExt3) : QueryResultMulti E32 where
  ok := q.ok
  rows := q.rows.map (Array.map ofE)

private theorem claimedWidth32_eq (m : MatrixOpening GoldilocksExt3) :
    claimedWidth32 (ofMatrixOpening m) = claimedWidth m := by
  unfold claimedWidth32 claimedWidth ofMatrixOpening
  dsimp only
  simp only [Array.size_map]
  by_cases h0 : 0 < m.points.size
  · simp [h0, ofPointOpening]
  · simp [h0]

private theorem matsShape32_eq (ms : Array (MatrixOpening GoldilocksExt3)) :
    ∀ (rem i : Nat), i + rem = ms.size →
      matsShape32 (ms.map ofMatrixOpening) i rem =
        (ms.toList.drop i).map fun m => ⟨m.logDegree, claimedWidth m, m.points.size⟩
  | 0, i, h => by
    have hge : ms.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [matsShape32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold matsShape32
    have hi : i < ms.size := by omega
    have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
    have hiL : i < ms.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [matsShape32_eq ms rem (i + 1) (by omega), List.drop_eq_getElem_cons hiL, List.map_cons,
      claimedWidth32_eq]
    simp [ofMatrixOpening]

private theorem claimShape32Loop_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat), i + rem = claims.size →
      claimShape32Loop (claims.map ofCommitmentOpening) i rem =
        (claims.toList.drop i).map fun c => c.matrices.toList.map fun m =>
          ⟨m.logDegree, claimedWidth m, m.points.size⟩
  | 0, i, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [claimShape32Loop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold claimShape32Loop
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [claimShape32Loop_eq claims rem (i + 1) (by omega), List.drop_eq_getElem_cons hiL,
      List.map_cons]
    simp only [ofCommitmentOpening, Array.size_map, Array.getElem_toList]
    rw [matsShape32_eq claims[i].matrices claims[i].matrices.size 0 (Nat.zero_add _), List.drop_zero]

theorem claimShape32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    claimShape32 (claims.map ofCommitmentOpening) = claimShape claims := by
  unfold claimShape32 claimShape
  simp only [Array.size_map]
  rw [claimShape32Loop_eq claims claims.size 0 (Nat.zero_add _), List.drop_zero]

private theorem widthsUniformPoints_eq (ps : Array (PointOpening GoldilocksExt3)) (w : Nat) :
    widthsUniformPoints (ps.map ofPointOpening) w 0 ps.size =
      ps.all (fun p => p.values.size == w) :=
  allArrayLoop_eq ps (fun p => p.values.size == w) (widthsUniformPoints (ps.map ofPointOpening) w)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold widthsUniformPoints
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map, ofPointOpening])

private theorem widthsUniformMats_eq (ms : Array (MatrixOpening GoldilocksExt3)) :
    widthsUniformMats (ms.map ofMatrixOpening) 0 ms.size =
      ms.all (fun m => m.points.all (fun p => p.values.size == claimedWidth m)) :=
  allArrayLoop_eq ms (fun m => m.points.all (fun p => p.values.size == claimedWidth m))
    (widthsUniformMats (ms.map ofMatrixOpening)) (fun _ => rfl) (fun i rem hi => by
      have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
      conv => lhs; unfold widthsUniformMats
      simp only [hiM, ↓reduceDIte, Array.getElem_map, claimedWidth32_eq]
      dsimp only [ofMatrixOpening]
      simp only [Array.size_map, widthsUniformPoints_eq])

private theorem widthsUniform32Loop_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    widthsUniform32Loop (claims.map ofCommitmentOpening) 0 claims.size = widthsUniform claims :=
  allArrayLoop_eq claims
    (fun c => c.matrices.all fun m => m.points.all fun p => p.values.size == claimedWidth m)
    (widthsUniform32Loop (claims.map ofCommitmentOpening)) (fun _ => rfl) (fun i rem hi => by
      have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
      conv => lhs; unfold widthsUniform32Loop
      simp only [hiM, ↓reduceDIte, Array.getElem_map]
      dsimp only [ofCommitmentOpening]
      simp only [Array.size_map, widthsUniformMats_eq])

private theorem collectCommitments32_toList (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat) (acc : Array Digest), i + rem = claims.size →
      (collectCommitments32 (claims.map ofCommitmentOpening) i rem acc).toList =
        acc.toList ++ (claims.toList.drop i).map (·.commitment)
  | 0, i, acc, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectCommitments32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectCommitments32
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofCommitmentOpening]
    rw [collectCommitments32_toList claims rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      List.map_cons, Array.toList_push, List.append_assoc, List.singleton_append]
    rfl

private theorem collectCommitments32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    collectCommitments32 (claims.map ofCommitmentOpening) 0 claims.size
        (Array.emptyWithCapacity claims.size) =
      claims.map (·.commitment) := by
  apply Array.toList_inj.mp
  rw [collectCommitments32_toList claims claims.size 0 _ (Nat.zero_add _), List.drop_zero,
    Array.toList_map]
  simp [Array.emptyWithCapacity]

private theorem collectPointsOfPts_toList (ps : Array (PointOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ps.size →
      (collectPointsOfPts (ps.map ofPointOpening) i rem acc).toList =
        acc.toList ++ ((ps.toList.drop i).map (·.point)).map ofE
  | 0, i, acc, h => by
    have hge : ps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectPointsOfPts, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectPointsOfPts
    have hi : i < ps.size := by omega
    have hiM : i < (ps.map ofPointOpening).size := by simpa using hi
    have hiL : i < ps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofPointOpening]
    rw [collectPointsOfPts_toList ps rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      List.map_cons, List.map_cons, Array.toList_push, List.append_assoc, List.singleton_append]
    rfl

private theorem collectPointsOfMats_toList (ms : Array (MatrixOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ms.size →
      (collectPointsOfMats (ms.map ofMatrixOpening) i rem acc).toList =
        acc.toList ++ ((ms.toList.drop i).flatMap fun m => m.points.toList.map (·.point)).map ofE
  | 0, i, acc, h => by
    have hge : ms.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectPointsOfMats, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectPointsOfMats
    have hi : i < ms.size := by omega
    have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
    have hiL : i < ms.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofMatrixOpening]
    simp only [Array.size_map]
    rw [collectPointsOfMats_toList ms rem (i + 1) _ (by omega),
      collectPointsOfPts_toList ms[i].points ms[i].points.size 0 _ (Nat.zero_add _), List.drop_zero,
      List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append, List.append_assoc]
    rfl

private theorem collectClaimPoints32_toList (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = claims.size →
      (collectClaimPoints32 (claims.map ofCommitmentOpening) i rem acc).toList =
        acc.toList ++ ((claims.toList.drop i).flatMap fun c =>
          c.matrices.toList.flatMap fun m => m.points.toList.map (·.point)).map ofE
  | 0, i, acc, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectClaimPoints32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectClaimPoints32
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofCommitmentOpening]
    simp only [Array.size_map]
    rw [collectClaimPoints32_toList claims rem (i + 1) _ (by omega),
      collectPointsOfMats_toList claims[i].matrices claims[i].matrices.size 0 _ (Nat.zero_add _),
      List.drop_zero, List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append,
      List.append_assoc]
    rfl

private theorem collectClaimPoints32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    collectClaimPoints32 (claims.map ofCommitmentOpening) 0 claims.size #[] =
      (claimPoints claims).map ofE := by
  apply Array.toList_inj.mp
  rw [collectClaimPoints32_toList claims claims.size 0 #[] (Nat.zero_add _), List.drop_zero,
    Array.toList_empty, List.nil_append, claimPoints, Array.toList_map, List.toList_toArray]

private theorem pushE32Arr_toList (src : Array E32) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = src.size →
      (pushE32Arr src i rem acc).toList = acc.toList ++ src.toList.drop i
  | 0, i, acc, h => by
    have hge : src.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushE32Arr, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold pushE32Arr
    have hi : i < src.size := by omega
    have hiL : i < src.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [pushE32Arr_toList src rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      Array.toList_push, List.append_assoc, List.singleton_append]
    rfl

private theorem collectValuesOfPts_toList (ps : Array (PointOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ps.size →
      (collectValuesOfPts (ps.map ofPointOpening) i rem acc).toList =
        acc.toList ++ ((ps.toList.drop i).flatMap (·.values.toList)).map ofE
  | 0, i, acc, h => by
    have hge : ps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectValuesOfPts, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectValuesOfPts
    have hi : i < ps.size := by omega
    have hiM : i < (ps.map ofPointOpening).size := by simpa using hi
    have hiL : i < ps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofPointOpening]
    simp only [Array.size_map]
    rw [collectValuesOfPts_toList ps rem (i + 1) _ (by omega),
      pushE32Arr_toList (ps[i].values.map ofE) ps[i].values.size 0 _ (by simp),
      List.drop_zero, Array.toList_map, List.drop_eq_getElem_cons hiL, List.flatMap_cons,
      List.map_append, List.append_assoc]
    rfl

private theorem collectValuesOfMats_toList (ms : Array (MatrixOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ms.size →
      (collectValuesOfMats (ms.map ofMatrixOpening) i rem acc).toList =
        acc.toList ++ ((ms.toList.drop i).flatMap fun m => m.points.toList.flatMap (·.values.toList)).map ofE
  | 0, i, acc, h => by
    have hge : ms.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectValuesOfMats, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectValuesOfMats
    have hi : i < ms.size := by omega
    have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
    have hiL : i < ms.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofMatrixOpening]
    simp only [Array.size_map]
    rw [collectValuesOfMats_toList ms rem (i + 1) _ (by omega),
      collectValuesOfPts_toList ms[i].points ms[i].points.size 0 _ (Nat.zero_add _), List.drop_zero,
      List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append, List.append_assoc]
    rfl

private theorem collectClaimValues32_toList (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = claims.size →
      (collectClaimValues32 (claims.map ofCommitmentOpening) i rem acc).toList =
        acc.toList ++ ((claims.toList.drop i).flatMap fun c =>
          c.matrices.toList.flatMap fun m => m.points.toList.flatMap (·.values.toList)).map ofE
  | 0, i, acc, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectClaimValues32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectClaimValues32
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofCommitmentOpening]
    simp only [Array.size_map]
    rw [collectClaimValues32_toList claims rem (i + 1) _ (by omega),
      collectValuesOfMats_toList claims[i].matrices claims[i].matrices.size 0 _ (Nat.zero_add _),
      List.drop_zero, List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append,
      List.append_assoc]
    rfl

private theorem collectClaimValues32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    collectClaimValues32 (claims.map ofCommitmentOpening) 0 claims.size #[] =
      (claimValues claims).map ofE := by
  apply Array.toList_inj.mp
  rw [collectClaimValues32_toList claims claims.size 0 #[] (Nat.zero_add _), List.drop_zero,
    Array.toList_empty, List.nil_append, claimValues, Array.toList_map, List.toList_toArray]

private theorem flattenShape32_eq (shape : ClaimShape) :
    flattenShape32 shape = shape.flatten := by
  induction shape with
  | nil => rfl
  | cons ms rest ih => unfold flattenShape32; rw [List.flatten_cons, ih]

private theorem replicatePointRef_eq (p : PointRef) :
    ∀ n : Nat, replicatePointRef p n = List.replicate n p
  | 0 => rfl
  | n + 1 => by unfold replicatePointRef; rw [List.replicate_succ, replicatePointRef_eq p n]

private theorem pointRefsMats32_eq (logBlowup batch : Nat) :
    ∀ (mat : Nat) (ms : List MatrixShape),
      pointRefsMats32 logBlowup batch mat ms =
        (ms.zipIdx mat).flatMap fun (m, matrix) =>
          List.replicate m.numPoints ⟨batch, matrix, m.logDegree + logBlowup, m.width⟩
  | _, [] => rfl
  | mat, m :: rest => by
    unfold pointRefsMats32
    rw [List.zipIdx_cons, List.flatMap_cons, replicatePointRef_eq, pointRefsMats32_eq logBlowup batch (mat + 1) rest]

private theorem pointRefsLoop32_eq (logBlowup : Nat) :
    ∀ (batch : Nat) (shape : ClaimShape),
      pointRefsLoop32 logBlowup batch shape =
        (shape.zipIdx batch).flatMap fun (mats, b) =>
          mats.zipIdx.flatMap fun (m, matrix) =>
            List.replicate m.numPoints ⟨b, matrix, m.logDegree + logBlowup, m.width⟩
  | _, [] => rfl
  | batch, mats :: rest => by
    unfold pointRefsLoop32
    rw [List.zipIdx_cons, List.flatMap_cons, pointRefsMats32_eq logBlowup batch 0 mats,
      pointRefsLoop32_eq logBlowup (batch + 1) rest]

private theorem pointRefs32_eq (logBlowup : Nat) (shape : ClaimShape) :
    pointRefs32 logBlowup shape = pointRefs logBlowup shape :=
  pointRefsLoop32_eq logBlowup 0 shape

private theorem claimCount32_eq (logBlowup : Nat) (shape : ClaimShape) :
    claimCount32 (pointRefs logBlowup shape) = (claimRefs logBlowup shape).length := by
  unfold claimRefs
  rw [List.length_map, List.length_zipIdx]
  generalize pointRefs logBlowup shape = ps
  have haux : ∀ (l : List PointRef) (k : Nat),
      claimCount32 l = ((l.zipIdx k).flatMap fun (p, pointIdx) =>
        (List.range p.width).map fun col => (p, pointIdx, col)).length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro k
      unfold claimCount32
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
        List.length_range, ih (k + 1)]
  exact haux ps 0

private theorem openingRefsGo32_eq :
    ∀ (ps : List PointRef) (pi vs : Nat),
      openingRefsGo32 ps pi vs = openingRefs.go ps pi vs
  | [], _, _ => rfl
  | p :: ps, pi, vs => by
    unfold openingRefsGo32 openingRefs.go
    rw [openingRefsGo32_eq ps (pi + 1) (vs + p.width)]

private theorem openingRefs32_eq (logBlowup : Nat) (shape : ClaimShape) :
    openingRefs32 logBlowup shape = openingRefs logBlowup shape := by
  unfold openingRefs32 openingRefs
  rw [pointRefs32_eq, openingRefsGo32_eq]

private theorem filterLevelOpenings_eq (n j : Nat) (os : List OpeningRef) :
    filterLevelOpenings n j os = os.filter (fun o => o.logHeight + j == n) := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    unfold filterLevelOpenings
    rw [List.filter_cons]
    cases (o.logHeight + j == n) <;> simp [ih]

private theorem logMaxHeightMats_eq (logBlowup : Nat) (ms : List MatrixShape) :
    logMaxHeightMats logBlowup ms = (ms.map fun m => m.logDegree + logBlowup).foldr max 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => unfold logMaxHeightMats; simp only [List.map_cons, List.foldr_cons, ih]

theorem logMaxHeight32_eq (logBlowup : Nat) (shape : ClaimShape) :
    logMaxHeight32 logBlowup shape = logMaxHeight logBlowup shape := by
  unfold logMaxHeight32 logMaxHeight
  rw [flattenShape32_eq, logMaxHeightMats_eq]

private theorem maxWidthMats_eq (ms : List MatrixShape) :
    maxWidthMats ms = (ms.map (·.width)).foldr max 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => unfold maxWidthMats; simp only [List.map_cons, List.foldr_cons, ih]

theorem maxWidth32_eq (shape : ClaimShape) :
    maxWidth32 shape = maxWidth shape := by
  unfold maxWidth32 maxWidth
  rw [flattenShape32_eq, maxWidthMats_eq]

private theorem countHeightPts_eq (h : Nat) (ps : List PointRef) :
    countHeightPts h ps = (ps.filter fun q => q.logHeight == h).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold countHeightPts
    rw [List.filter_cons, ih]
    cases (p.logHeight == h) <;> simp [Nat.add_comm]

private theorem maxOpeningsPtsLoop_eq (all : List PointRef) (ps : List PointRef) :
    maxOpeningsPtsLoop all ps =
      (ps.map fun p => (all.filter fun q => q.logHeight == p.logHeight).length).foldr max 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold maxOpeningsPtsLoop
    rw [List.map_cons, List.foldr_cons, countHeightPts_eq, ih]

theorem maxOpeningsPerHeight32_eq (logBlowup : Nat) (shape : ClaimShape) :
    maxOpeningsPerHeight32 logBlowup shape = maxOpeningsPerHeight logBlowup shape := by
  unfold maxOpeningsPerHeight32 maxOpeningsPerHeight
  rw [pointRefs32_eq, maxOpeningsPtsLoop_eq]

private theorem insertDesc32_eq (x : Nat) (xs : List Nat) :
    insertDesc32 x xs = insertDesc x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => unfold insertDesc32 insertDesc; rw [ih]

private theorem distinctLogHeightsMats_eq (logBlowup : Nat) (ms : List MatrixShape) :
    distinctLogHeightsMats logBlowup ms =
      (ms.map fun m => m.logDegree + logBlowup).foldr insertDesc [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold distinctLogHeightsMats
    rw [List.map_cons, List.foldr_cons, insertDesc32_eq, ih]

private theorem foldScheduleFrom32_eq (logFinal maxArity : Nat) :
    ∀ (fuel h : Nat) (pending : List Nat),
      foldScheduleFrom32 logFinal maxArity fuel h pending =
        foldScheduleFrom logFinal maxArity fuel h pending
  | 0, _, _ => rfl
  | fuel + 1, h, pending => by
    unfold foldScheduleFrom32 foldScheduleFrom
    by_cases hle : h ≤ logFinal
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hla : ∀ o, logArityForRound32 h o logFinal maxArity =
          logArityForRound h o logFinal maxArity := fun _ => rfl
      cases pending with
      | nil =>
        simp only [List.head?_nil, hla, List.tail_nil]
        exact congrArg (_ :: ·) (foldScheduleFrom32_eq logFinal maxArity fuel _ [])
      | cons x xs =>
        simp only [List.head?_cons, List.tail_cons, Option.some.injEq, hla]
        by_cases hx : x = h - logArityForRound h (some x) logFinal maxArity
        · have hb : (x == h - logArityForRound h (some x) logFinal maxArity) = true := beq_iff_eq.mpr hx
          simp only [hb, ↓reduceIte]
          split
          · exact congrArg (_ :: ·) (foldScheduleFrom32_eq logFinal maxArity fuel _ xs)
          · contradiction
        · have hb : (x == h - logArityForRound h (some x) logFinal maxArity) = false := beq_false_of_ne hx
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          split
          · contradiction
          · exact congrArg (_ :: ·) (foldScheduleFrom32_eq logFinal maxArity fuel _ (x :: xs))

private theorem scheduleOfShape32_eq (params : FriParams) (shape : ClaimShape) :
    scheduleOfShape32 params shape = scheduleOfShape params shape := by
  unfold scheduleOfShape32 scheduleOfShape distinctLogHeights foldSchedule
  rw [flattenShape32_eq, distinctLogHeightsMats_eq]
  cases (shape.flatten.map fun m => m.logDegree + params.logBlowup).foldr insertDesc [] with
  | nil => rfl
  | cons tallest rest => exact foldScheduleFrom32_eq _ _ _ _ _

private theorem cumLogArity32_eq :
    ∀ (arities : List Nat) (i : Nat), cumLogArity32 arities i = cumLogArity arities i
  | [], 0 => rfl
  | _ :: _, 0 => rfl
  | [], _ + 1 => by simp [cumLogArity32, cumLogArity]
  | a :: as, i + 1 => by
    unfold cumLogArity32
    rw [cumLogArity_cons_succ, cumLogArity32_eq as i]

private theorem sumNatList_eq (xs : List Nat) : sumNatList xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => unfold sumNatList; rw [List.sum_cons, ih]

private theorem aritiesBoundsOk32_eq (m : Nat) (arities : List Nat) :
    aritiesBoundsOk32 m arities = arities.all (fun a => decide (1 ≤ a ∧ a ≤ m)) := by
  induction arities with
  | nil => rfl
  | cons a as ih =>
    unfold aritiesBoundsOk32
    rw [List.all_cons, ih]
    by_cases h1 : 1 ≤ a <;> by_cases h2 : a ≤ m <;> simp [h1, h2]

private theorem hitsRoundBoundary_eq (arities : List Nat) (h n : Nat) :
    ∀ (rem r : Nat),
      hitsRoundBoundary arities h n r rem =
        (List.range' r rem 1).any (fun idx => h + cumLogArity arities idx == n)
  | 0, _ => rfl
  | rem + 1, r => by
    unfold hitsRoundBoundary
    rw [List.range'_succ, List.any_cons, cumLogArity32_eq, hitsRoundBoundary_eq arities h n rem (r + 1)]
    cases (h + cumLogArity arities r == n) <;> rfl

private theorem allMatsHitBoundary_eq (logBlowup n : Nat) (arities : List Nat) (ms : List MatrixShape) :
    allMatsHitBoundary logBlowup n arities ms =
      ms.all (fun m => (List.range (arities.length + 1)).any fun r =>
        m.logDegree + logBlowup + cumLogArity arities r == n) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold allMatsHitBoundary
    rw [List.all_cons, hitsRoundBoundary_eq, ← List.range_eq_range', ih]
    cases ((List.range (arities.length + 1)).any fun r => m.logDegree + logBlowup + cumLogArity arities r == n) <;> rfl

private theorem scheduleValid32_eq (params : FriParams) (shape : ClaimShape) (arities : List Nat) :
    scheduleValid32 params shape arities = scheduleValid params shape arities := by
  unfold scheduleValid32 scheduleValid
  dsimp only
  rw [logMaxHeight32_eq, aritiesBoundsOk32_eq, sumNatList_eq, flattenShape32_eq, allMatsHitBoundary_eq]
  rfl

theorem tensorNumChallenges32_eq {c : Nat} (hc : c < 2 ^ 64) :
    tensorNumChallenges32 c = tensorNumChallenges c := by
  unfold tensorNumChallenges32 tensorNumChallenges
  by_cases h : c ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]; rw [natLog2_eq (by omega)]

private theorem mapMulE32_eq (r : GoldilocksExt3) (ws : List GoldilocksExt3) :
    mapMulE32 (ofE r) (ws.map ofE) = (ws.map fun w => r * w).map ofE := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, mapMulE32, E32.mul_ofE, ih]; rfl

private theorem takeListE32_eq :
    ∀ (n : Nat) (xs : List E32), takeListE32 n xs = xs.take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by unfold takeListE32; rw [List.take_succ_cons, takeListE32_eq n xs]

private theorem tensorWeightsFold_eq (len : Nat) :
    ∀ (chals acc : List GoldilocksExt3),
      tensorWeightsFold len (chals.map ofE) (acc.map ofE) =
        (chals.foldl (tensorStep len) acc).map ofE
  | [], _ => rfl
  | r :: rs, acc => by
    simp only [List.map_cons, tensorWeightsFold, List.foldl_cons]
    rw [mapMulE32_eq, ← List.map_append, takeListE32_eq, ← List.map_take]
    exact tensorWeightsFold_eq len rs (tensorStep len acc r)

private theorem tensorWeights32_eq (chals : List GoldilocksExt3) (len : Nat) :
    tensorWeights32 (chals.map ofE) len = (tensorWeights chals.toArray len).map ofE := by
  unfold tensorWeights32 tensorWeights tensorWeightsList
  by_cases h0 : len = 0
  · subst h0; simp
  · have hb : (len == 0) = false := beq_false_of_ne h0
    simp only [h0, hb, Bool.false_eq_true, ↓reduceIte]
    have h1 : [E32.one] = ([1] : List GoldilocksExt3).map ofE := by rw [List.map_singleton]; exact congrArg (· :: []) ofE_one.symm
    rw [h1, tensorWeightsFold_eq]
    apply Array.toList_inj.mp
    simp

private theorem sampleExtMany32_eq :
    ∀ (n : Nat) (s : ChallengerState),
      let (rs, s') := sampleExtMany32 n s
      let (rsS, sS) := sampleExtMany challenger3V6Single n s
      rs = rsS.map ofE ∧ s' = sS
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, s => by
    unfold sampleExtMany32 sampleExtMany
    dsimp only
    have h1 := chalSampleExt3_eq s
    cases hr1 : chalSampleExt3 s with
    | mk r s1 =>
      cases hr1S : challenger3V6Single.sampleExt s with
      | mk rS s1S =>
        rw [hr1, hr1S] at h1
        rcases h1 with ⟨rfl, rfl⟩
        have h2 := sampleExtMany32_eq n s1
        cases hr2 : sampleExtMany32 n s1 with
        | mk rs s2 =>
          cases hr2S : sampleExtMany challenger3V6Single n s1 with
          | mk rsS s2S =>
            rw [hr2, hr2S] at h2
            rcases h2 with ⟨rfl, rfl⟩
            simp only [hr1S, hr2S]
            exact ⟨rfl, trivial⟩

private theorem sampleTensorSchedule32_eq (s : ChallengerState) {maxW maxO : Nat}
    (hW : maxW < 2 ^ 64) (hO : maxO < 2 ^ 64) :
    let (sc, s') := sampleTensorSchedule32 s maxW maxO
    let (scS, sS) := TensorSchedule.sample challenger3V6Single s maxW maxO
    sc = ofTensorSchedule scS ∧ s' = sS := by
  unfold sampleTensorSchedule32 TensorSchedule.sample
  dsimp only
  rw [tensorNumChallenges32_eq hW, tensorNumChallenges32_eq hO]
  have h1 := sampleExtMany32_eq (tensorNumChallenges maxW) s
  generalize he1 : sampleExtMany32 (tensorNumChallenges maxW) s = p1 at h1 ⊢
  generalize he1S : sampleExtMany challenger3V6Single (tensorNumChallenges maxW) s = p1S at h1 ⊢
  rcases p1 with ⟨cc, s1⟩; rcases p1S with ⟨ccS, s1S⟩
  rcases h1 with ⟨hcc, hs1⟩; subst hcc; subst hs1
  have h2 := sampleExtMany32_eq (tensorNumChallenges maxO) s1
  generalize he2 : sampleExtMany32 (tensorNumChallenges maxO) s1 = p2 at h2 ⊢
  generalize he2S : sampleExtMany challenger3V6Single (tensorNumChallenges maxO) s1 = p2S at h2 ⊢
  rcases p2 with ⟨oc, s2⟩; rcases p2S with ⟨ocS, s2S⟩
  rcases h2 with ⟨hoc, hs2⟩; subst hoc; subst hs2
  refine ⟨?_, rfl⟩
  dsimp only [ofTensorSchedule]
  rw [tensorWeights32_eq ccS maxW, tensorWeights32_eq ocS maxO]
  congr 1 <;> (apply Array.toList_inj.mp; simp)

theorem observeAll_append (s : ChallengerState)
    (xs ys : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    challenger3V6Single.observeAll s (xs ++ ys) =
      challenger3V6Single.observeAll (challenger3V6Single.observeAll s xs) ys := by
  simp [Challenger.observeAll, List.foldl_append]

theorem observeE32Array_eq (xs : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = xs.size →
      observeE32Array (xs.map ofE) i rem s =
        challenger3V6Single.observeAll s ((xs.toList.drop i).map .ext)
  | 0, i, s, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeE32Array, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeE32Array
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofE).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, chalObserveExt_eq]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    exact observeE32Array_eq xs rem (i + 1) _ (by omega)

private theorem observeArities32_eq :
    ∀ (arities : List Nat) (s : ChallengerState),
      (∀ a ∈ arities, a < 2 ^ 64) →
      observeArities32 arities s =
        challenger3V6Single.observeAll s (arities.map fun a => .base (fieldOfNat a))
  | [], s, _ => rfl
  | a :: as, s, hb => by
    unfold observeArities32
    have ha : a < 2 ^ 64 := hb a List.mem_cons_self
    rw [chalObserveNat_eq s ha, observeArities32_eq as _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    simp [Challenger.observeAll, Cryptix.CertiFRI.Stark.observeNat]

private theorem commitPhase32_eq (commitPowBits : Nat) (commits : Array Digest)
    (witnesses : Array Goldilocks) :
    ∀ (rounds : Nat) (s : ChallengerState),
      let r := commitPhase32 commitPowBits commits (witnesses.map ofG) rounds s
      let rS := commitPhase challenger3V6Single commitPowBits commits witnesses rounds s
      r.1 = rS.1.map ofE ∧ r.2.1 = rS.2.1 ∧ r.2.2 = rS.2.2
  | 0, _ => by simp [commitPhase32, commitPhase]
  | i + 1, s => by
    unfold commitPhase32 commitPhase
    dsimp only
    have hprev := commitPhase32_eq commitPowBits commits witnesses i s
    generalize hp : commitPhase32 commitPowBits commits (witnesses.map ofG) i s = prev at hprev ⊢
    generalize hpS : commitPhase challenger3V6Single commitPowBits commits witnesses i s = prevS at hprev ⊢
    rcases prev with ⟨betas, ok, s0⟩; rcases prevS with ⟨betasS, okS, s0S⟩
    rcases hprev with ⟨hb, hok, hs0⟩
    rw [hb, hok, hs0]
    dsimp only
    rw [chalObserveDigest_eq]
    have hw : (witnesses.map ofG).getD i F32.zero = ofG (witnesses.getD i 0) := by
      by_cases hi : i < witnesses.size
      · have hiM : i < (witnesses.map ofG).size := by simpa using hi
        rw [array_getD_lt _ _ hiM, array_getD_lt _ _ hi, Array.getElem_map]
      · have hiM : ¬ (i < (witnesses.map ofG).size) := by simpa using hi
        rw [array_getD_ge _ _ hiM, array_getD_ge _ _ hi]
        exact ofG_zero.symm
    rw [hw, chalCheckWitness_eq]
    generalize hcw : challenger3V6Single.checkWitness _ commitPowBits (witnesses.getD i 0) = pw
    rcases pw with ⟨pok, s2⟩
    have hse := chalSampleExt3_eq s2
    generalize hse1 : chalSampleExt3 s2 = b1 at hse ⊢
    generalize hse2 : challenger3V6Single.sampleExt s2 = b2 at hse ⊢
    rcases b1 with ⟨beta, s3⟩; rcases b2 with ⟨betaS, s3S⟩
    rcases hse with ⟨hbeta, hs3⟩
    rw [hbeta, hs3]
    refine ⟨?_, rfl, rfl⟩
    apply Array.toList_inj.mp; simp

private theorem transcriptFromTensorMulti32_eq (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (arities : List Nat) (values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hW : maxWidth shape < 2 ^ 64)
    (hO : maxOpeningsPerHeight params.logBlowup shape < 2 ^ 64)
    (hA : ∀ a ∈ arities, a < 2 ^ 64) :
    transcriptFromTensorMulti32 s params shape arities (values.map ofE) (ofFriProof proof) =
      ofTensorChallenges (transcriptFromTensorMulti challenger3V6Single s params shape arities values proof) := by
  unfold transcriptFromTensorMulti32 transcriptFromTensorMulti transcriptTailTensorMulti
  dsimp only [ofFriProof]
  simp only [Array.size_map, logMaxHeight32_eq, maxWidth32_eq, maxOpeningsPerHeight32_eq]
  rw [observeE32Array_eq values values.size 0 s (Nat.zero_add _), List.drop_zero]
  generalize challenger3V6Single.observeAll s (values.toList.map .ext) = s0
  have hsc := sampleTensorSchedule32_eq s0 hW hO
  generalize hs1 : sampleTensorSchedule32 s0 (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape) = sc1 at hsc ⊢
  generalize hs2 : TensorSchedule.sample challenger3V6Single s0 (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape) = sc2 at hsc ⊢
  rcases sc1 with ⟨sched, s1⟩; rcases sc2 with ⟨schedS, s1S⟩
  rcases hsc with ⟨hsched, hs1eq⟩; rw [hsched, hs1eq]
  have hcp := commitPhase32_eq params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses arities.length s1S
  generalize hc1 : commitPhase32 params.commitPowBits proof.commitPhaseCommits (proof.commitPowWitnesses.map ofG) arities.length s1S = cp1 at hcp ⊢
  generalize hc2 : commitPhase challenger3V6Single params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses arities.length s1S = cp2 at hcp ⊢
  rcases cp1 with ⟨betas, cOk, s2⟩; rcases cp2 with ⟨betasS, cOkS, s2S⟩
  rcases hcp with ⟨hbetas, hcok, hs2eq⟩; rw [hbetas, hcok, hs2eq]
  rw [observeE32Array_eq proof.finalPoly proof.finalPoly.size 0 s2S (Nat.zero_add _), List.drop_zero,
    observeArities32_eq arities _ hA, ← observeAll_append]
  have hcw := chalCheckWitness_eq
    (challenger3V6Single.observeAll s2S (finalMessageMulti arities proof.finalPoly))
    params.queryPowBits proof.queryPowWitness
  dsimp only [finalMessageMulti] at hcw ⊢
  rw [hcw]
  generalize challenger3V6Single.checkWitness _ params.queryPowBits proof.queryPowWitness = qp
  rcases qp with ⟨qOk, s4⟩
  dsimp only [ofTensorChallenges]
  congr 1
  apply Array.toList_inj.mp
  rw [chalSampleIndices_eq]
  simp [Array.emptyWithCapacity]

/-! #### Query Arithmetic, Multi-Arity Folding & Main FRI Equivalence -/

theorem array_map_getD_ofE (xs : Array GoldilocksExt3) (i : Nat) :
    (xs.map ofE).getD i E32.zero = ofE (xs.getD i 0) := by
  by_cases hi : i < xs.size
  · have hiM : i < (xs.map ofE).size := by simpa using hi
    rw [array_getD_lt _ _ hiM, array_getD_lt _ _ hi, Array.getElem_map]
  · have hiM : ¬ (i < (xs.map ofE).size) := by simpa using hi
    rw [array_getD_ge _ _ hiM, array_getD_ge _ _ hi]
    exact ofE_zero.symm

theorem array_map_getD_ofG (xs : Array Goldilocks) (i : Nat) :
    (xs.map ofG).getD i F32.zero = ofG (xs.getD i 0) := by
  by_cases hi : i < xs.size
  · have hiM : i < (xs.map ofG).size := by simpa using hi
    rw [array_getD_lt _ _ hiM, array_getD_lt _ _ hi, Array.getElem_map]
  · have hiM : ¬ (i < (xs.map ofG).size) := by simpa using hi
    rw [array_getD_ge _ _ hiM, array_getD_ge _ _ hi]
    exact ofG_zero.symm

private theorem tensorColAccLoop_eq (colWeights values : Array GoldilocksExt3)
    (opened : Array Goldilocks) (o : OpeningRef) :
    ∀ (rem c : Nat) (acc : GoldilocksExt3), c + rem = min o.width opened.size →
      tensorColAccLoop (colWeights.map ofE) (values.map ofE) (opened.map ofG) o.valueStart c rem (ofE acc) =
        ofE ((List.range' c rem 1).foldl (fun a k =>
          a + colWeights.getD k 0 * ((claimedRow values o).getD k 0 - ExtensionOps.embed (opened.getD k 0))) acc)
  | 0, _, _, _ => rfl
  | rem + 1, c, acc, h => by
    unfold tensorColAccLoop
    dsimp only
    rw [List.range'_succ, List.foldl_cons, array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofG,
      E32.embed_ofG, E32.sub_ofE, E32.mul_ofE, E32.add_ofE]
    have hc : c < o.width := by omega
    have hcl : (claimedRow values o).getD c 0 = values.getD (o.valueStart + c) 0 := by
      unfold claimedRow
      rw [array_getD_lt _ _ (by simp [hc]), Array.getElem_ofFn]
    rw [hcl]
    exact tensorColAccLoop_eq colWeights values opened o rem (c + 1) _ (by omega)

private theorem openedRow_queryRows (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t batch mat : Nat) :
    openedRow (queryRows proof t) batch mat =
      match proof.inputOpenings[batch]? with
      | some bo => (bo.openedValues.getD t #[]).getD mat #[]
      | none => #[] := by
  unfold openedRow queryRows
  by_cases hb : batch < proof.inputOpenings.size
  · have hbM : batch < (proof.inputOpenings.map fun o => o.openedValues.getD t #[]).size := by simpa using hb
    rw [Array.getElem?_eq_getElem hb, array_getD_lt _ _ hbM, Array.getElem_map]
  · have hbM : ¬ (batch < (proof.inputOpenings.map fun o => o.openedValues.getD t #[]).size) := by simpa using hb
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hb), array_getD_ge _ _ hbM]
    rw [array_getD_ge _ _ (by simp)]

private theorem reducedOpeningOpsLoop_eq (sched : TensorSchedule GoldilocksExt3)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t : Nat) (x : GoldilocksExt3) :
    ∀ (ops : List OpeningRef) (oIdx : Nat) (acc : GoldilocksExt3),
      reducedOpeningOpsLoop (ofTensorSchedule sched) (points.map ofE) (values.map ofE)
          (ofFriProof proof) t (ofE x) ops oIdx (ofE acc) =
        ofE (((ops.zipIdx oIdx).map fun (o, idx) =>
          (idx, points.getD o.pointIdx 0, claimedRow values o,
            openedRow (queryRows proof t) o.batch o.matrix)).foldl
          (fun a (idx, z, cl, op) =>
            a + tensorOpeningTerm sched.colWeights (sched.openWeights.getD idx 0) z x cl op) acc)
  | [], _, _ => rfl
  | o :: rest, oIdx, acc => by
    conv => lhs; unfold reducedOpeningOpsLoop
    dsimp only
    rw [List.zipIdx_cons, List.map_cons, List.foldl_cons, openedRow_queryRows]
    have hop :
        (if hb : o.batch < (ofFriProof proof).inputOpenings.size then
           ((ofFriProof proof).inputOpenings[o.batch].openedValues.getD t MatF32.empty).rows.getD o.matrix #[]
         else #[]) =
        (match proof.inputOpenings[o.batch]? with
         | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
         | none => #[]).map ofG := by
      dsimp only [ofFriProof]
      by_cases hb : o.batch < proof.inputOpenings.size
      · have hbM : o.batch < (proof.inputOpenings.map ofBatchOpening).size := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hb]
        dsimp only [ofBatchOpening]
        by_cases ht : t < proof.inputOpenings[o.batch].openedValues.size
        · have htM : t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size := by simpa using ht
          rw [array_getD_lt _ _ ht, array_getD_lt _ _ htM, Array.getElem_map]
          dsimp only [ofMatF]
          by_cases hm : o.matrix < proof.inputOpenings[o.batch].openedValues[t].size
          · have hmM : o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size := by simpa using hm
            rw [array_getD_lt _ _ hm, array_getD_lt _ _ hmM, Array.getElem_map]
          · have hmM : ¬ (o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size) := by simpa using hm
            rw [array_getD_ge _ _ hm, array_getD_ge _ _ hmM]; simp
        · have htM : ¬ (t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size) := by simpa using ht
          rw [array_getD_ge _ _ ht, array_getD_ge _ _ htM]
          dsimp only [MatF32.empty]
          rw [array_getD_ge _ _ (by simp), array_getD_ge _ _ (by simp)]; simp
      · have hbM : ¬ (o.batch < (proof.inputOpenings.map ofBatchOpening).size) := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hb), Array.map_empty]
    have hcw : (ofTensorSchedule sched).colWeights = sched.colWeights.map ofE := rfl
    have how : (ofTensorSchedule sched).openWeights = sched.openWeights.map ofE := rfl
    rw [hop, hcw, how, Array.size_map, array_map_getD_ofE, array_map_getD_ofE,
      ← ofE_zero, tensorColAccLoop_eq sched.colWeights values _ o _ 0 GoldilocksExt3.zero (Nat.zero_add _),
      ← List.range_eq_range', E32.sub_ofE, E32.inv_ofE, E32.mul_ofE, E32.mul_ofE, E32.add_ofE]
    have hclsz : (claimedRow values o).size = o.width := by simp [claimedRow]
    have hterm :
        acc.add (((sched.openWeights.getD oIdx 0).mul
          ((List.range (min o.width (match proof.inputOpenings[o.batch]? with
            | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
            | none => #[]).size)).foldl
            (fun a k => a + sched.colWeights.getD k 0 *
              ((claimedRow values o).getD k 0 - ExtensionOps.embed
                ((match proof.inputOpenings[o.batch]? with
                  | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
                  | none => #[]).getD k 0))) GoldilocksExt3.zero)).mul
          ((points.getD o.pointIdx 0).sub x).inv) =
        acc + tensorOpeningTerm sched.colWeights (sched.openWeights.getD oIdx 0)
          (points.getD o.pointIdx 0) x (claimedRow values o)
          (match proof.inputOpenings[o.batch]? with
            | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
            | none => #[]) := by
      unfold tensorOpeningTerm tensorColAcc; rw [hclsz]; rfl
    rw [hterm]
    exact reducedOpeningOpsLoop_eq sched points values proof t x rest (oIdx + 1) _

private theorem buildLevelArr32_eq (logBlowup n : Nat) (shape : ClaimShape) (arities : List Nat) :
    buildLevelArr32 logBlowup n shape arities 0 (arities.length + 1)
        (Array.emptyWithCapacity (arities.length + 1)) =
      Array.ofFn (n := arities.length + 1) fun r =>
        levelOpenings logBlowup shape n (cumLogArity arities r.val) :=
  pushLoop_eq_ofFn _ (buildLevelArr32 logBlowup n shape arities) (fun _ _ => rfl)
    (fun r rem acc _ => by
      conv => lhs; unfold buildLevelArr32
      dsimp only
      rw [cumLogArity32_eq, openingRefs32_eq, filterLevelOpenings_eq]; rfl) _

private theorem buildReducedOpenings32_eq (n : Nat) (arities : List Nat)
    (levelArr : Array (List OpeningRef)) (sched : TensorSchedule GoldilocksExt3)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t index : Nat) (hn : n ≤ 32) (hsum : arities.sum ≤ n) :
    buildReducedOpenings32 n arities levelArr (ofTensorSchedule sched)
        (points.map ofE) (values.map ofE) (ofFriProof proof) t index 0 (arities.length + 1)
        (Array.emptyWithCapacity (arities.length + 1)) =
      (reducedOpeningsTensorMulti (F := Goldilocks) n arities (fun r => levelArr.getD r [])
        sched points values (queryRows proof t) index).map ofE := by
  rw [reducedOpeningsTensorMulti, array_map_ofFn]
  exact pushLoop_eq_ofFn _ (buildReducedOpenings32 n arities levelArr (ofTensorSchedule sched)
      (points.map ofE) (values.map ofE) (ofFriProof proof) t index)
    (fun _ _ => rfl) (fun r rem acc _ => by
      conv => lhs; unfold buildReducedOpenings32
      dsimp only
      have hcum : cumLogArity arities r ≤ n := Nat.le_trans (cumLogArity_le_sum arities r) hsum
      rw [cumLogArity32_eq, cosetPoint32_eq hn hcum, ← ofE_zero,
        reducedOpeningOpsLoop_eq sched points values proof t _ (levelArr.getD r []) 0 GoldilocksExt3.zero]
      rfl) _

private theorem foldRow32_eq (beta : GoldilocksExt3) (x : Goldilocks) (e0 e1 : GoldilocksExt3) :
    foldRow32 (ofE beta) (ofG x) (ofE e0) (ofE e1) = ofE (foldRow beta x e0 e1) := by
  unfold foldRow32 foldRow
  rw [F32.neg_ofG, F32.sub_ofG, E32.embed_ofG, E32.embed_ofG, E32.inv_ofE, E32.sub_ofE,
    E32.sub_ofE, E32.mul_ofE, E32.mul_ofE, E32.add_ofE]
  rfl

private theorem placeRowMulti32_eq (arity : Nat) (folded : GoldilocksExt3)
    (siblings : Array GoldilocksExt3) (indexInGroup : Nat) :
    placeRowMulti32 arity (ofE folded) (siblings.map ofE) indexInGroup =
      (placeRowMulti arity folded siblings indexInGroup).map ofE := by
  unfold placeRowMulti32 placeRowMulti
  rw [array_map_ofFn]
  exact pushLoop_eq_ofFn _ (placeRowMultiLoop arity (ofE folded) (siblings.map ofE) indexInGroup)
    (fun _ _ => rfl) (fun j rem acc _ => by
      conv => lhs; unfold placeRowMultiLoop
      dsimp only
      by_cases he : j = indexInGroup
      · simp [he]
      · have hb : (j == indexInGroup) = false := beq_false_of_ne he
        simp only [he, hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : j < indexInGroup
        · simp only [hlt, ↓reduceIte, array_map_getD_ofE]
        · simp only [hlt, ↓reduceIte, array_map_getD_ofE]) _

private theorem foldRowMulti32_eq (n : Nat) (hn : n ≤ 32) :
    ∀ (a curLevel groupIdx : Nat) (beta : GoldilocksExt3) (evals : Array GoldilocksExt3),
      curLevel + a ≤ n →
      foldRowMulti32 n a curLevel groupIdx (ofE beta) (evals.map ofE) =
        ofE (foldRowMulti (F := Goldilocks) n a curLevel groupIdx beta evals)
  | 0, _, _, _, evals, _ => by
    unfold foldRowMulti32 foldRowMulti
    exact array_map_getD_ofE evals 0
  | a + 1, curLevel, groupIdx, beta, evals, hle => by
    unfold foldRowMulti32 foldRowMulti
    dsimp only
    have hstep :
        foldRowStepLoop n curLevel groupIdx a (ofE beta) (evals.map ofE) 0 (2 ^ a)
            (Array.emptyWithCapacity (2 ^ a)) =
          (Array.ofFn (n := 2 ^ a) fun r =>
            foldRow beta (domainPoint (F := Goldilocks) n curLevel (2 * (groupIdx * 2 ^ a + r.val)))
              (evals.getD (2 * r.val) 0) (evals.getD (2 * r.val + 1) 0)).map ofE := by
      rw [array_map_ofFn]
      exact pushLoop_eq_ofFn _ (foldRowStepLoop n curLevel groupIdx a (ofE beta) (evals.map ofE))
        (fun _ _ => rfl) (fun r rem acc _ => by
          conv => lhs; unfold foldRowStepLoop
          dsimp only
          rw [domainPoint32_eq hn (by omega), array_map_getD_ofE, array_map_getD_ofE, foldRow32_eq]) _
    rw [hstep, E32.mul_ofE]
    exact foldRowMulti32_eq n hn a (curLevel + 1) groupIdx (beta * beta) _ (by omega)

private theorem siblingsMulti32_eq
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (i t : Nat) :
    siblingsMulti32 (ofFriProof proof) i t = (siblingsMulti proof i t).map ofE := by
  unfold siblingsMulti32 siblingsMulti ofFriProof
  dsimp only
  by_cases hi : i < proof.commitPhaseOpenings.size
  · have hiM : i < (proof.commitPhaseOpenings.map ofCommitPhaseStep).size := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hi]
    dsimp only [ofCommitPhaseStep]
    by_cases ht : t < proof.commitPhaseOpenings[i].siblingValues.size
    · have htM : t < (proof.commitPhaseOpenings[i].siblingValues.map (Array.map ofE)).size := by simpa using ht
      rw [array_getD_lt _ _ ht, array_getD_lt _ _ htM, Array.getElem_map]
    · have htM : ¬ (t < (proof.commitPhaseOpenings[i].siblingValues.map (Array.map ofE)).size) := by simpa using ht
      rw [array_getD_ge _ _ ht, array_getD_ge _ _ htM]; simp
  · have hiM : ¬ (i < (proof.commitPhaseOpenings.map ofCommitPhaseStep).size) := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hi), Array.map_empty]

private theorem foldChainMulti32_eq (n : Nat) (arities : List Nat) (ros : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (betas : Array GoldilocksExt3) (t index : Nat) (hn : n ≤ 32) (hsum : arities.sum ≤ n) :
    ∀ k : Nat, k ≤ arities.length →
      let r := foldChainMulti32 n arities (ros.map ofE) (ofFriProof proof) (betas.map ofE) t index k
      let rS := foldChainMulti (F := Goldilocks) n arities ros (fun i => siblingsMulti proof i t) betas index k
      r.1 = ofE rS.1 ∧ r.2 = rS.2.map (Array.map ofE)
  | 0, _ => ⟨array_map_getD_ofE ros 0, rfl⟩
  | i + 1, hi => by
    unfold foldChainMulti32 foldChainMulti
    dsimp only
    have hprev := foldChainMulti32_eq n arities ros proof betas t index hn hsum i (by omega)
    generalize hp : foldChainMulti32 n arities (ros.map ofE) (ofFriProof proof) (betas.map ofE) t index i = prev at hprev ⊢
    generalize hpS : foldChainMulti (F := Goldilocks) n arities ros (fun j => siblingsMulti proof j t) betas index i = prevS at hprev ⊢
    rcases prev with ⟨pv, pr⟩; rcases prevS with ⟨pvS, prS⟩
    rcases hprev with ⟨hpv, hpr⟩; rw [hpv, hpr]
    dsimp only
    rw [listGetDNat_eq]
    have hiL : i < arities.length := by omega
    have hget : arities.getD i 1 = arities[i] := by simp [List.getD, hiL]
    have hcum : cumLogArity arities i + arities.getD i 1 ≤ n := by
      rw [hget, ← cumLogArity_succ arities hiL]
      exact Nat.le_trans (cumLogArity_le_sum arities (i + 1)) hsum
    rw [cumLogArity32_eq, siblingsMulti32_eq, placeRowMulti32_eq, array_map_getD_ofE,
      foldRowMulti32_eq n hn _ _ _ _ _ hcum, E32.powTwo_ofE, array_map_getD_ofE,
      E32.mul_ofE, E32.add_ofE]
    refine ⟨rfl, ?_⟩
    simp [List.map_append]

private theorem openingWidthsOkLoop_eq
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t : Nat) (os : List OpeningRef) :
    openingWidthsOkLoop (ofFriProof proof) t os =
      os.all (fun o => (openedRow (queryRows proof t) o.batch o.matrix).size == o.width) := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    conv => lhs; unfold openingWidthsOkLoop
    dsimp only
    rw [List.all_cons, openedRow_queryRows]
    have hsz :
        (if hb : o.batch < (ofFriProof proof).inputOpenings.size then
           ((ofFriProof proof).inputOpenings[o.batch].openedValues.getD t MatF32.empty).rows.getD o.matrix #[]
         else #[]).size =
        (match proof.inputOpenings[o.batch]? with
         | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
         | none => #[]).size := by
      dsimp only [ofFriProof]
      by_cases hb : o.batch < proof.inputOpenings.size
      · have hbM : o.batch < (proof.inputOpenings.map ofBatchOpening).size := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hb]
        dsimp only [ofBatchOpening]
        by_cases ht : t < proof.inputOpenings[o.batch].openedValues.size
        · have htM : t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size := by simpa using ht
          rw [array_getD_lt _ _ ht, array_getD_lt _ _ htM, Array.getElem_map]
          dsimp only [ofMatF]
          by_cases hm : o.matrix < proof.inputOpenings[o.batch].openedValues[t].size
          · have hmM : o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size := by simpa using hm
            rw [array_getD_lt _ _ hm, array_getD_lt _ _ hmM, Array.getElem_map, Array.size_map]
          · have hmM : ¬ (o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size) := by simpa using hm
            rw [array_getD_ge _ _ hm, array_getD_ge _ _ hmM]
            rfl
        · have htM : ¬ (t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size) := by simpa using ht
          rw [array_getD_ge _ _ ht, array_getD_ge _ _ htM]
          dsimp only [MatF32.empty]
          rw [array_getD_ge _ _ (by simp), array_getD_ge _ _ (by simp)]
          rfl
      · have hbM : ¬ (o.batch < (proof.inputOpenings.map ofBatchOpening).size) := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hb)]
        rfl
    rw [hsz, ih]
    cases ((match proof.inputOpenings[o.batch]? with
      | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
      | none => #[]).size == o.width) <;> rfl

private theorem pointsDistinctLoop_eq (n index : Nat) (points : Array GoldilocksExt3) (hn : n ≤ 32) :
    ∀ (ps : List PointRef) (pointIdx : Nat),
      pointsDistinctLoop n index (points.map ofE) ps pointIdx =
        (ps.zipIdx pointIdx).all fun (p, idx) =>
          !(points.getD idx 0 -
            cosetPoint (F := Goldilocks) n (n - p.logHeight) (index >>> (n - p.logHeight)) == 0)
  | [], _ => rfl
  | p :: rest, pointIdx => by
    unfold pointsDistinctLoop
    dsimp only
    rw [List.zipIdx_cons, List.all_cons, array_map_getD_ofE, cosetPoint32_eq hn (Nat.sub_le _ _),
      E32.sub_ofE, ← ofE_zero, E32.beq_ofE, pointsDistinctLoop_eq n index points hn rest (pointIdx + 1)]
    cases (points.getD pointIdx 0 - cosetPoint (F := Goldilocks) n (n - p.logHeight) (index >>> (n - p.logHeight)) == 0) <;> rfl

private theorem checkQueryTensorMulti32_eq (params : FriParams) (shape : ClaimShape)
    (arities : List Nat) (levelArr : Array (List OpeningRef))
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) (t index : Nat)
    (hn : logMaxHeight params.logBlowup shape ≤ 32)
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape) :
    checkQueryTensorMulti32 params shape arities levelArr (points.map ofE) (values.map ofE)
        (ofFriProof proof) (ofTensorChallenges ch) t index =
      ofQueryResultMulti (checkQueryTensorMulti (F := Goldilocks) params shape arities
        (fun r => levelArr.getD r []) points values proof ch t index) := by
  unfold checkQueryTensorMulti32 checkQueryTensorMulti
  dsimp only [ofTensorChallenges, ofQueryResultMulti]
  rw [logMaxHeight32_eq, buildReducedOpenings32_eq _ arities levelArr ch.schedule points values proof t index hn hsum]
  have hfc := foldChainMulti32_eq (logMaxHeight params.logBlowup shape) arities
    (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities
      (fun r => levelArr.getD r []) ch.schedule points values (queryRows proof t) index)
    proof ch.betas t index hn hsum arities.length (Nat.le_refl _)
  generalize hfc1 : foldChainMulti32 (logMaxHeight params.logBlowup shape) arities _ (ofFriProof proof)
    (ch.betas.map ofE) t index arities.length = ch1 at hfc ⊢
  generalize hfc2 : foldChainMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities _
    (fun i => siblingsMulti proof i t) ch.betas index arities.length = ch2 at hfc ⊢
  rcases ch1 with ⟨cv, cr⟩; rcases ch2 with ⟨cvS, crS⟩
  rcases hfc with ⟨hcv, hcr⟩; rw [hcv, hcr]
  have hfp : (ofFriProof proof).finalPoly = proof.finalPoly.map ofE := rfl
  rw [openingRefs32_eq, openingWidthsOkLoop_eq, pointRefs32_eq, pointsDistinctLoop_eq _ _ _ hn,
    array_map_getD_ofE, ← ofE_zero, E32.beq_ofE, sumNatList_eq, domainPoint32_eq hn hsum,
    E32.embed_ofG, hfp, horner32_eq, E32.beq_ofE]
  rfl

private theorem batchDimsLoop_toList (logBlowup : Nat) :
    ∀ (ms : List MatrixShape) (acc : Array Dimensions),
      (batchDimsLoop logBlowup ms acc).toList =
        acc.toList ++ ms.map fun m => ⟨m.width, m.logDegree + logBlowup⟩
  | [], acc => by simp [batchDimsLoop]
  | m :: ms, acc => by
    unfold batchDimsLoop
    rw [batchDimsLoop_toList logBlowup ms _, Array.toList_push, List.map_cons,
      List.append_assoc, List.singleton_append]

private theorem batchDimsLoop_eq (logBlowup : Nat) (ms : List MatrixShape) :
    batchDimsLoop logBlowup ms #[] = batchDims logBlowup ms := by
  apply Array.toList_inj.mp
  rw [batchDimsLoop_toList, Array.toList_empty, List.nil_append, batchDims, List.toList_toArray]

private theorem shiftIndicesLoop_eq (indices : Array Nat) (shift numQueries : Nat) :
    shiftIndicesLoop indices shift 0 numQueries (Array.emptyWithCapacity numQueries) =
      Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> shift :=
  pushLoop_eq_ofFn _ (shiftIndicesLoop indices shift) (fun _ _ => rfl) (fun _ _ _ _ => rfl) _

private theorem inputChecksLoop32_eq (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest)))
    (indices : Array Nat) :
    inputChecksLoop32 params shape (logMaxHeight params.logBlowup shape) commitments
        (inputOpenings.map ofBatchOpening) indices 0 shape.length =
      inputChecks v6InputMmcs params shape commitments inputOpenings indices := by
  have hdef : inputChecks v6InputMmcs params shape commitments inputOpenings indices =
      (List.range shape.length).all (fun b =>
        if h1 : b < commitments.size then
          if h2 : b < inputOpenings.size then
            let dims := batchDims params.logBlowup (shape.getD b [])
            v6InputMmcs.verifyMultiBatch commitments[b] dims
              (Array.ofFn (n := params.numQueries) fun t =>
                indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape - Merkle.maxLogHeight dims.toList))
              inputOpenings[b].openedValues inputOpenings[b].openingProof
          else false
        else false) := by
    unfold inputChecks
    dsimp only
    congr 1; funext b
    by_cases h1 : b < commitments.size
    · rw [Array.getElem?_eq_getElem h1]
      by_cases h2 : b < inputOpenings.size
      · have hget : @GetElem?.getElem? (Array (BatchOpening Goldilocks v6InputMmcs.MultiProof)) Nat _ _ _ inputOpenings b =
            some inputOpenings[b] :=
          Array.getElem?_eq_getElem (xs := (inputOpenings : Array (BatchOpening Goldilocks v6InputMmcs.MultiProof))) h2
        rw [hget]; simp [h1, h2]
      · have hget : @GetElem?.getElem? (Array (BatchOpening Goldilocks v6InputMmcs.MultiProof)) Nat _ _ _ inputOpenings b =
            none :=
          Array.getElem?_eq_none (xs := (inputOpenings : Array (BatchOpening Goldilocks v6InputMmcs.MultiProof))) (Nat.le_of_not_lt h2)
        rw [hget]; simp [h1, h2]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h1)]; simp [h1]
  rw [hdef]
  refine allRangeLoop_eq _
    (inputChecksLoop32 params shape (logMaxHeight params.logBlowup shape) commitments
      (inputOpenings.map ofBatchOpening) indices)
    (fun _ => rfl) (fun b rem _ => ?_)
  conv => lhs; unfold inputChecksLoop32
  dsimp only
  by_cases h1 : b < commitments.size
  · by_cases h2 : b < inputOpenings.size
    · have hbM : b < (inputOpenings.map ofBatchOpening).size := by simpa using h2
      simp only [h1, h2, hbM, ↓reduceDIte, Array.getElem_map, ofBatchOpening,
        listGetDMatShapes_eq, batchDimsLoop_eq, arrayToListDims_eq, dimsMaxLogHeight_eq,
        shiftIndicesLoop_eq, verifyInputMmcs32_eq]
    · simp [h1, h2]
  · simp [h1]

private theorem collectRoundRows_eq (results : Array (QueryResultMulti GoldilocksExt3))
    (round numQueries : Nat) :
    collectRoundRows (results.map ofQueryResultMulti) round 0 numQueries
        (Array.emptyWithCapacity numQueries) =
      (Array.ofFn (n := numQueries) fun t =>
        #[((results.map (·.rows)).getD t.val []).getD round #[]]).map ofMatE := by
  rw [array_map_ofFn]
  exact pushLoop_eq_ofFn _ (collectRoundRows (results.map ofQueryResultMulti) round)
    (fun _ _ => rfl) (fun t rem acc _ => by
      conv => lhs; unfold collectRoundRows
      dsimp only [ofMatE]
      congr 1; congr 1
      rw [listGetDE32Arr_eq]
      have hrow : ((results.map ofQueryResultMulti).getD t { ok := false, rows := [] }).rows.getD round #[] =
          (((results.map (·.rows)).getD t []).getD round #[]).map ofE := by
        by_cases ht : t < results.size
        · have ht1 : t < (results.map ofQueryResultMulti).size := by simpa using ht
          have ht2 : t < (results.map (·.rows)).size := by simpa using ht
          rw [array_getD_lt _ _ ht1, array_getD_lt _ _ ht2, Array.getElem_map, Array.getElem_map]
          dsimp only [ofQueryResultMulti]
          by_cases hr : round < results[t].rows.length
          · simp [List.getD, hr]
          · simp [List.getD, hr]
        · have ht1 : ¬ (t < (results.map ofQueryResultMulti).size) := by simpa using ht
          have ht2 : ¬ (t < (results.map (·.rows)).size) := by simpa using ht
          rw [array_getD_ge _ _ ht1, array_getD_ge _ _ ht2]
          simp [List.getD]
      rw [hrow]
      congr 1; apply Array.toList_inj.mp; simp) _

private theorem commitChecksMultiLoop32_eq (numQueries n : Nat) (arities : List Nat)
    (commits : Array Digest) (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))
    (indices : Array Nat) (results : Array (QueryResultMulti GoldilocksExt3)) :
    commitChecksMultiLoop32 numQueries n arities commits (openings.map ofCommitPhaseStep) indices
        (results.map ofQueryResultMulti) 0 arities.length =
      commitChecksMulti v6FriMmcs numQueries n arities commits openings indices
        (results.map (·.rows)) := by
  have hdef : commitChecksMulti v6FriMmcs numQueries n arities commits openings indices
        (results.map (·.rows)) =
      (List.range arities.length).all (fun i =>
        if h1 : i < commits.size then
          if h2 : i < openings.size then
            let a := arities.getD i 1
            let cumNext := cumLogArity arities (i + 1)
            v6FriMmcs.verifyMultiBatch commits[i] #[⟨2 ^ a, n - cumNext⟩]
              (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> cumNext)
              (Array.ofFn (n := numQueries) fun t => #[((results.map (·.rows)).getD t.val []).getD i #[]])
              openings[i].openingProof
          else false
        else false) := by
    unfold commitChecksMulti
    dsimp only
    congr 1; funext i
    by_cases h1 : i < commits.size
    · rw [Array.getElem?_eq_getElem h1]
      by_cases h2 : i < openings.size
      · have hget : @GetElem?.getElem? (Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof)) Nat _ _ _ openings i =
            some openings[i] :=
          Array.getElem?_eq_getElem (xs := (openings : Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof))) h2
        rw [hget]; simp [h1, h2]
      · have hget : @GetElem?.getElem? (Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof)) Nat _ _ _ openings i =
            none :=
          Array.getElem?_eq_none (xs := (openings : Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof))) (Nat.le_of_not_lt h2)
        rw [hget]; simp [h1, h2]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h1)]; simp [h1]
  rw [hdef]
  refine allRangeLoop_eq _
    (commitChecksMultiLoop32 numQueries n arities commits (openings.map ofCommitPhaseStep) indices
      (results.map ofQueryResultMulti))
    (fun _ => rfl) (fun i rem _ => ?_)
  conv => lhs; unfold commitChecksMultiLoop32
  dsimp only
  by_cases h1 : i < commits.size
  · by_cases h2 : i < openings.size
    · have hiM : i < (openings.map ofCommitPhaseStep).size := by simpa using h2
      simp only [h1, h2, hiM, ↓reduceDIte, Array.getElem_map, ofCommitPhaseStep,
        listGetDNat_eq, cumLogArity32_eq, shiftIndicesLoop_eq,
        collectRoundRows_eq, verifyFriMmcs32_eq]
    · simp [h1, h2]
  · simp [h1]

private theorem friMatsOk_eq (logBlowup logFinal : Nat) (ms : List MatrixShape) :
    friMatsOk logBlowup logFinal ms =
      ms.all (fun m => m.numPoints != 0 && decide (logFinal ≤ m.logDegree + logBlowup)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold friMatsOk
    rw [List.all_cons, ih]
    cases (m.numPoints != 0 && decide (logFinal ≤ m.logDegree + logBlowup)) <;> rfl

private theorem allSibSizesOk_eq (sibs : Array (Array GoldilocksExt3)) (want : Nat) :
    allSibSizesOk (sibs.map (Array.map ofE)) want 0 sibs.size = sibs.all (·.size == want) :=
  allArrayLoop_eq sibs (·.size == want) (allSibSizesOk (sibs.map (Array.map ofE)) want)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold allSibSizesOk
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map])

private theorem commitOpeningsShapeOk_eq (arities : List Nat) (numQueries : Nat)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    commitOpeningsShapeOk arities numQueries (openings.map ofCommitPhaseStep) 0 arities.length =
      (List.range arities.length).all (fun i =>
        match openings[i]? with
        | some o =>
          let a := arities.getD i 1
          o.logArity == a && o.siblingValues.size == numQueries &&
            o.siblingValues.all (·.size == 2 ^ a - 1)
        | none => false) :=
  allRangeLoop_eq _ (commitOpeningsShapeOk arities numQueries (openings.map ofCommitPhaseStep))
    (fun _ => rfl) (fun i rem _ => by
      conv => lhs; unfold commitOpeningsShapeOk
      dsimp only
      by_cases hi : i < openings.size
      · simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hi,
          ofCommitPhaseStep, listGetDNat_eq, allSibSizesOk_eq]
      · simp [Array.size_map, hi])

private theorem allOpenedMatCountsOk_eq (vals : Array (Array (Array Goldilocks))) (want : Nat) :
    allOpenedMatCountsOk (vals.map ofMatF) want 0 vals.size =
      vals.all (·.size == want) :=
  allArrayLoop_eq vals (·.size == want)
    (allOpenedMatCountsOk (vals.map ofMatF) want)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold allOpenedMatCountsOk
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map, ofMatF])

private theorem inputOpeningsShapeOk_eq (shape : ClaimShape) (numQueries : Nat)
    (openings : Array (BatchOpening Goldilocks (PrunedPaths Digest))) :
    inputOpeningsShapeOk shape numQueries (openings.map ofBatchOpening) 0 shape.length =
      (List.range shape.length).all (fun b =>
        match openings[b]? with
        | some o => o.openedValues.size == numQueries && o.openedValues.all (·.size == (shape.getD b []).length)
        | none => false) :=
  allRangeLoop_eq _ (inputOpeningsShapeOk shape numQueries (openings.map ofBatchOpening))
    (fun _ => rfl) (fun b rem _ => by
      conv => lhs; unfold inputOpeningsShapeOk
      by_cases hb : b < openings.size
      · simp only [Array.size_map, hb, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hb,
          ofBatchOpening, listGetDMatShapes_eq, allOpenedMatCountsOk_eq]
      · simp [Array.size_map, hb])

private theorem shapeOkMultiArity32_eq (arities : List Nat) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    shapeOkMultiArity32 arities params shape commitments (points.map ofE) (values.map ofE)
        (ofFriProof proof) =
      shapeOkMultiArity (F := Goldilocks) arities params shape commitments points values proof := by
  unfold shapeOkMultiArity32 shapeOkMultiArity
  dsimp only [ofFriProof]
  have hd1 : decide (logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) =
      decide (logMaxHeight params.logBlowup shape ≤ 32) := rfl
  have hd2 : (fun m : MatrixShape => m.numPoints != 0 && decide (params.logFinalHeight ≤ m.logDegree + params.logBlowup)) =
      (fun m : MatrixShape => m.numPoints != 0 && decide (params.logBlowup + params.logFinalPolyLen ≤ m.logDegree + params.logBlowup)) := rfl
  have hd3 : params.finalPolyLen = 2 ^ params.logFinalPolyLen := rfl
  simp only [Array.size_map, logMaxHeight32_eq, flattenShape32_eq, pointRefs32_eq, claimCount32_eq,
    friMatsOk_eq, scheduleValid32_eq, commitOpeningsShapeOk_eq, inputOpeningsShapeOk_eq,
    hd1, hd2, hd3, Bool.and_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  congr 1
  · congr 1; funext i; cases proof.commitPhaseOpenings[i]? <;> rfl
  · congr 1; congr 1; congr 1; funext b; cases proof.inputOpenings[b]? <;> rfl

theorem verifyClaimsFromTensorMultiArity32_eq (s : ChallengerState) (params : FriParams)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hW : maxWidth (claimShape claims) < 2 ^ 64)
    (hO : maxOpeningsPerHeight params.logBlowup (claimShape claims) < 2 ^ 64)
    (hM : params.maxLogArity < 2 ^ 64) :
    verifyClaimsFromTensorMultiArity32 s params (claims.map ofCommitmentOpening) (ofFriProof proof) =
      Fri.verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single s params claims proof := by
  unfold verifyClaimsFromTensorMultiArity32 Fri.verifyClaimsFromTensorMultiArity
    Fri.verifyFromTensorMultiArity Fri.verifyFromTensorWithSchedule
  simp only [Array.size_map, widthsUniform32Loop_eq]
  cases widthsUniform claims with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      claimShape32_eq, collectCommitments32_eq, collectClaimPoints32_eq, collectClaimValues32_eq,
      scheduleOfShape32_eq, shapeOkMultiArity32_eq]
    cases hsh : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params (claimShape claims))
        params (claimShape claims) (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof with
    | false =>
      have hshR : shapeOkMultiArity (F := Goldilocks)
          (InputProof := v6InputMmcs.MultiProof) (CommitProof := v6FriMmcs.MultiProof)
          (scheduleOfShape params (claimShape claims)) params (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof = false := hsh
      rw [hshR]; rfl
    | true =>
      have hshR : shapeOkMultiArity (F := Goldilocks)
          (InputProof := v6InputMmcs.MultiProof) (CommitProof := v6FriMmcs.MultiProof)
          (scheduleOfShape params (claimShape claims)) params (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof = true := hsh
      rw [hshR]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hsh' := hsh
      unfold shapeOkMultiArity at hsh'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh'
      have hn : logMaxHeight params.logBlowup (claimShape claims) ≤ 32 := hsh'.1.1.1.1.1.1.1.1.1.1.1.2
      have hsv : scheduleValid params (claimShape claims) (scheduleOfShape params (claimShape claims)) = true :=
        hsh'.1.1.1.1.1.1.1.1.1.1.2
      unfold scheduleValid at hsv
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsv
      have hA : ∀ a ∈ scheduleOfShape params (claimShape claims), a < 2 ^ 64 := by
        intro a ha; have := (hsv.1.1 a ha).2; omega
      have hsum : (scheduleOfShape params (claimShape claims)).sum ≤ logMaxHeight params.logBlowup (claimShape claims) := by
        omega
      unfold verifyWithTensorMulti
      rw [transcriptFromTensorMulti32_eq s params (claimShape claims) _ (claimValues claims) proof hW hO hA,
        logMaxHeight32_eq, buildLevelArr32_eq]
      let ch := transcriptFromTensorMulti challenger3V6Single s params (claimShape claims)
          (scheduleOfShape params (claimShape claims)) (claimValues claims) proof
      let levelArr := Array.ofFn (n := (scheduleOfShape params (claimShape claims)).length + 1) fun r =>
          levelOpenings params.logBlowup (claimShape claims) (logMaxHeight params.logBlowup (claimShape claims))
            (cumLogArity (scheduleOfShape params (claimShape claims)) r.val)
      have hres :
          checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries) =
            (Array.ofFn (n := params.numQueries) fun t =>
              checkQueryTensorMulti (F := Goldilocks) params (claimShape claims)
                (scheduleOfShape params (claimShape claims)) (fun r => levelArr.getD r [])
                (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)).map
              ofQueryResultMulti := by
        rw [array_map_ofFn]
        exact pushLoop_eq_ofFn _
          (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
            levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
            (ofFriProof proof) (ofTensorChallenges ch))
          (fun _ _ => rfl) (fun t rem acc _ => by
            conv => lhs; unfold checkAllQueriesLoop
            have hind : (ofTensorChallenges ch).indices = ch.indices := rfl
            rw [hind, checkQueryTensorMulti32_eq params (claimShape claims) _ levelArr _ _ proof ch t _ hn hsum]) _
      change
        ((ofTensorChallenges ch).powOk && (ofTensorChallenges ch).indices.size == params.numQueries &&
          indicesBoundLoop (ofTensorChallenges ch).indices (2 ^ logMaxHeight params.logBlowup (claimShape claims)) 0 params.numQueries &&
          inputChecksLoop32 params (claimShape claims) (logMaxHeight params.logBlowup (claimShape claims))
            (claims.map (·.commitment)) (ofFriProof proof).inputOpenings (ofTensorChallenges ch).indices 0 (claimShape claims).length &&
          allQueriesOkLoop
            (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries)) 0
            (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries)).size &&
          commitChecksMultiLoop32 params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
            (scheduleOfShape params (claimShape claims)) (ofFriProof proof).commitPhaseCommits
            (ofFriProof proof).commitPhaseOpenings (ofTensorChallenges ch).indices
            (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries)) 0 (scheduleOfShape params (claimShape claims)).length) =
        (ch.powOk && ch.indices.size == params.numQueries &&
          (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims))) &&
          inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment)) proof.inputOpenings ch.indices &&
          (Array.ofFn (n := params.numQueries) fun t =>
            checkQueryTensorMulti (F := Goldilocks) params (claimShape claims)
              (scheduleOfShape params (claimShape claims)) (fun r => levelArr.getD r [])
              (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)).all (·.ok) &&
          commitChecksMulti v6FriMmcs params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
            (scheduleOfShape params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
            ((Array.ofFn (n := params.numQueries) fun t =>
              checkQueryTensorMulti (F := Goldilocks) params (claimShape claims)
                (scheduleOfShape params (claimShape claims)) (fun r => levelArr.getD r [])
                (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)).map (·.rows)))
      rw [hres]
      dsimp only [ofTensorChallenges, ofFriProof]
      simp only [Array.size_map]
      have hib : indicesBoundLoop ch.indices (2 ^ logMaxHeight params.logBlowup (claimShape claims)) 0 params.numQueries =
          (List.range params.numQueries).all fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims)) :=
        allRangeLoop_eq _ (indicesBoundLoop ch.indices (2 ^ logMaxHeight params.logBlowup (claimShape claims)))
          (fun _ => rfl) (fun t rem _ => by
            conv => lhs; unfold indicesBoundLoop
            by_cases hlt : ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims)
            · simp only [hlt, ↓reduceIte, decide_true]
            · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true])
      have haok : ∀ (rs : Array (QueryResultMulti GoldilocksExt3)),
          allQueriesOkLoop (rs.map ofQueryResultMulti) 0 rs.size = rs.all (·.ok) := fun rs =>
        allArrayLoop_eq rs (·.ok) (allQueriesOkLoop (rs.map ofQueryResultMulti))
          (fun _ => rfl) (fun i rem hi => by
            have hiM : i < (rs.map ofQueryResultMulti).size := by simpa using hi
            conv => lhs; unfold allQueriesOkLoop
            simp only [hiM, ↓reduceDIte, Array.getElem_map, ofQueryResultMulti])
      rw [hib, inputChecksLoop32_eq, haok, commitChecksMultiLoop32_eq]


end Proofs

end Ix.Cert.MultiStark.OuterCompiled
