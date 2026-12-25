import Ix.Cert.IxVMBridge.Defs
import Ix.Cert.MultiStark.PinnedVerifier

set_option autoImplicit false

/-! # Row, ROM-entry and lookup budgets of the sharded traces of a batch

`shardTraces sys pre t n` has one trace of `2 ^ k` rows per pair `q` of `shardPairs pre`
whose circuit is below `n`, `k` the log height the header records for it. This file bounds the
quantities of the sharded statement (`Ix.Cert.IxVMBridge.Sharded`) on these traces by the
budgets the verifier checks on the headers of the batch.

* `shardedRows_shardTraces_le`: the rows of the traces are at most the sum of `2 ^ k` over the
  pairs; `pairsRows_le_of_batchRowsOk` bounds that sum by `2 ^ 39` under Ix's row policy
  (`Pinned.batchRowsOk`), also weighted by `Pinned.keyCircuitRowWeight`.
* `extractRomEntries_length_le`, `extractWidthROMSharded_length_le`: a ROM trace of `H` rows
  holds at most `lanes · H` entries; `romEntries_romShardsOf_le` bounds the entries of the ROM
  read off the ROM slice of the traces by `2 ^ 39` when each ROM width's lane count is at most
  the row weight of its key circuit, and `romEntries_romShardsOf_forall₂` gives the per-width
  form.
* `shardedBudget_shardTraces_le`, `lookupRowsBudget_lt`, `shardedBudget_shardTraces_lt`: the
  lookup budget of the traces is at most `1 + preambleRows` with the lookup weight, which the
  key's lookup-row budget bounds, and that budget is below `2 ^ 63`.

The regrouping behind all bounds (`sum_range'_sum_ite`, `sum_shardPairs`): summing over the
circuits `ci` in a range the pairs with circuit `ci` sums over the pairs whose circuit is in the
range, and summing over the pairs sums over the headers, each by `shardRows`/`headerRows`.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned (batchRowsOk batchRowsOkWithCap batchRowsOkWithCap_max
  batchRowsOkWithCap_spec shardRows keyCircuitRowWeight lookupRowsBudget itemsBudget
  roundBudget roundBudget_eq)

/-! ## Sums of lists of naturals -/

section ListSums

variable {α β : Type*}

theorem sum_map_mono {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_map_add_fun (l : List α) (f g : α → ℕ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_le_length_mul {l : List α} {f : α → ℕ} {c : ℕ} (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    omega

theorem sum_map_filter_eq_sum_map_ite (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem sum_map_flatMap (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_map_zipIdx_fst (l : List α) (H : α → ℕ) (k : ℕ) :
    ((l.zipIdx k).map fun e => H e.1).sum = (l.map H).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons, ih]

/-- Summing, over the indices `ci` of `range' s m`, the values of the elements with index
`ci` sums the values of the elements whose index lies in `[s, s + m)`. -/
theorem sum_range'_sum_ite (l : List α) (g f : α → ℕ) (s m : ℕ) :
    ((List.range' s m).map fun ci => (l.map fun a => if g a = ci then f a else 0).sum).sum =
      (l.map fun a => if s ≤ g a ∧ g a < s + m then f a else 0).sum := by
  induction m generalizing s with
  | zero =>
    have : ∀ a ∈ l, (if s ≤ g a ∧ g a < s + 0 then f a else 0) = 0 := fun a _ => by
      split_ifs <;> omega
    rw [List.map_congr_left this]
    simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, ← sum_map_add_fun]
    congr 1
    apply List.map_congr_left
    intro a _
    split_ifs <;> omega

theorem sum_zipWith_mono {H K : α → β → ℕ} (h : ∀ a b, H a b ≤ K a b) :
    ∀ (as : List α) (bs : List β), (List.zipWith H as bs).sum ≤ (List.zipWith K as bs).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    exact Nat.add_le_add (h a b) (sum_zipWith_mono h as bs)

/-- A sum over `ws` zipped with the values `T ci` of a range `ci ∈ range' s m` is bounded by
the sum of `G ci` over the range when every term is bounded by `G` at its index. -/
theorem sum_zipWith_range'_le {γ : Type*} (H : α → γ → ℕ) (T : ℕ → γ) (G : ℕ → ℕ) :
    ∀ (ws : List α) (s m : ℕ),
      (∀ j (hj : j < ws.length), j < m → H ws[j] (T (s + j)) ≤ G (s + j)) →
      (List.zipWith H ws ((List.range' s m).map T)).sum ≤ ((List.range' s m).map G).sum
  | [], s, m, _ => by simp
  | w :: ws, s, 0, _ => by simp
  | w :: ws, s, m + 1, h => by
    rw [List.range'_succ, List.map_cons, List.zipWith_cons_cons, List.map_cons, List.sum_cons,
      List.sum_cons]
    apply Nat.add_le_add
    · have h0 := h 0 (by simp) (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      exact h0
    · apply sum_zipWith_range'_le H T G ws (s + 1) m
      intro j hj hjm
      have hh := h (j + 1) (by simp; omega) (by omega)
      have e : s + (j + 1) = s + 1 + j := by omega
      rw [e] at hh
      simp only [List.getElem_cons_succ] at hh
      exact hh

theorem forall₂_of_sum_zipWith_le (H : α → β → ℕ) (B : ℕ) :
    ∀ (ws : List α) (ts : List β), ws.length = ts.length →
      (List.zipWith H ws ts).sum ≤ B → List.Forall₂ (fun w t => H w t ≤ B) ws ts
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | w :: ws, t :: ts, hl, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons] at h
    exact List.Forall₂.cons (by omega)
      (forall₂_of_sum_zipWith_le H B ws ts (by simpa using hl) (by omega))

end ListSums

/-! ## Rows of sharded traces -/

section Rows

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem shardedRows_append (l l' : List (List (CircuitTrace F))) :
    shardedRows (l ++ l') = shardedRows l + shardedRows l' := by
  simp [shardedRows, List.sum_append]

omit [Field F] [DecidableEq F] in
theorem shardedRows_take_le (l : List (List (CircuitTrace F))) (m : ℕ) :
    shardedRows (l.take m) ≤ shardedRows l := by
  conv_rhs => rw [← List.take_append_drop m l]
  rw [shardedRows_append]
  omega

omit [Field F] [DecidableEq F] in
theorem shardedRows_drop_le (l : List (List (CircuitTrace F))) (m : ℕ) :
    shardedRows (l.drop m) ≤ shardedRows l := by
  conv_rhs => rw [← List.take_append_drop m l]
  rw [shardedRows_append]
  omega

theorem shardedRows_fnShardsOf_le {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (traces : List (List (CircuitTrace F))) :
    shardedRows (fnShardsOf callableId plan traces) ≤ shardedRows traces :=
  shardedRows_take_le _ _

end Rows

/-! ## The traces of a batch, circuit by circuit -/

section ShardTraces

variable (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
  (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)

/-- `shardTraces` as a map over `range' 0 n`. -/
theorem shardTraces_eq (n : ℕ) :
    shardTraces sys pre t n = (List.range' 0 n).map fun ci =>
      ((shardPairs pre).filter fun q => q.2.2.1 == ci).map fun q =>
        tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q) := by
  rw [shardTraces, List.range_eq_range']

theorem length_shardTraces (n : ℕ) : (shardTraces sys pre t n).length = n := by
  simp [shardTraces]

/-- The circuits from `D` on: `shardTraces` dropped by `D` is the map over `range' D (n - D)`,
entry `j` the traces of circuit `D + j`. -/
theorem shardTraces_drop (n D : ℕ) :
    (shardTraces sys pre t n).drop D = (List.range' D (n - D)).map fun ci =>
      ((shardPairs pre).filter fun q => q.2.2.1 == ci).map fun q =>
        tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q) := by
  rw [shardTraces_eq, ← List.map_drop, List.drop_range']
  simp only [Nat.zero_add, Nat.mul_one]

/-- The traces of circuit `ci`, each of its height times `c`, sum to the heights `2 ^ k` times
`c` of the pairs whose circuit is `ci`. -/
theorem sum_height_mul_shardTraces (ci c : ℕ) :
    ((((shardPairs pre).filter fun q => q.2.2.1 == ci).map fun q =>
        tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0)
          (t q)).map fun tr => tr.height * c).sum =
      ((shardPairs pre).map fun q =>
        if q.2.2.1 = ci then 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * c else 0).sum := by
  rw [List.map_map, sum_map_filter_eq_sum_map_ite]
  congr 1
  apply List.map_congr_left
  intro q _
  by_cases hq : q.2.2.1 = ci <;> simp [hq, tableTrace]

/-- **The rows of the traces of a batch** are at most the sum of the trace heights `2 ^ k` of
the pairs of `shardPairs`. -/
theorem shardedRows_shardTraces_le (n : ℕ) :
    shardedRows (shardTraces sys pre t n) ≤
      ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0).sum := by
  have h : shardedRows (shardTraces sys pre t n) =
      ((List.range' 0 n).map fun ci => ((shardPairs pre).map fun q =>
        if q.2.2.1 = ci then 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * 1 else 0).sum).sum := by
    rw [shardedRows, shardTraces_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ci _
    simp only [Function.comp_apply, totalRows]
    rw [← sum_height_mul_shardTraces sys pre t ci 1]
    simp [Function.comp_def]
  rw [h, sum_range'_sum_ite (shardPairs pre) (fun q => q.2.2.1)
    (fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * 1)]
  exact sum_map_mono fun q _ => by split <;> simp

/-- **Summing over the pairs sums over the headers**: the sum over `shardPairs pre` of
`2 ^ k · W ci` is the sum over the headers of the sum over their active circuits. -/
theorem sum_shardPairs (W : ℕ → ℕ) :
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * W q.2.2.1).sum =
      (pre.headers.toList.map fun h =>
        ((activeIndices h.active).zipIdx.map fun p =>
          2 ^ h.logDegrees.getD p.2 0 * W p.1).sum).sum := by
  unfold shardPairs
  rw [sum_map_flatMap]
  refine Eq.trans ?_ (sum_map_zipIdx_fst _ _ 0)
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [List.map_map, Function.comp_def]

end ShardTraces

/-! ## Ix's row policy -/

section RowPolicy

open Cryptix.CertiFRI.P3.Wire (Key)

theorem one_le_keyCircuitRowWeight (c : Cryptix.CertiFRI.P3.Wire.KeyCircuit) :
    1 ≤ keyCircuitRowWeight c := by
  unfold keyCircuitRowWeight
  split
  · dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · exact le_rfl
  · exact le_rfl

/-- **The weighted rows of the pairs under an explicit row cap `rowCap ≤ 2 ^ 39`**:
`batchRowsOkWithCap rowCap` bounds `rowCap ≤ 2 ^ 39` and bounds the sum over the pairs of `2 ^ k`
times the row weight of the key circuit by `rowCap`. -/
theorem pairsRowsWeighted_le_of_batchRowsOkWithCap {rowCap : Nat} (key : Key)
    (pre : BatchPreamble Goldilocks Digest)
    (h : batchRowsOkWithCap rowCap key pre = true) :
    rowCap ≤ 2 ^ 39 ∧
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
      keyCircuitRowWeight (key.circuits.getD q.2.2.1 default)).sum ≤ rowCap := by
  obtain ⟨hcap, hsum⟩ := batchRowsOkWithCap_spec h
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [hmax] at hcap
  rw [sum_shardPairs pre fun ci => keyCircuitRowWeight (key.circuits.getD ci default)]
  exact ⟨hcap, hsum⟩

/-- **The rows of the pairs under an explicit row cap `rowCap`**: `batchRowsOkWithCap rowCap`
bounds the sum over the pairs of `2 ^ k` by `rowCap` (every row weight is at least `1`). -/
theorem pairsRows_le_of_batchRowsOkWithCap {rowCap : Nat} (key : Key)
    (pre : BatchPreamble Goldilocks Digest)
    (h : batchRowsOkWithCap rowCap key pre = true) :
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0).sum ≤ rowCap := by
  refine le_trans (sum_map_mono fun q _ => ?_)
    (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre h).2
  exact Nat.le_mul_of_pos_right _ (one_le_keyCircuitRowWeight _)

/-- The rows of the traces of a batch under `batchRowsOkWithCap rowCap` are at most `rowCap`. -/
theorem shardedRows_shardTraces_le_of_batchRowsOkWithCap {rowCap : Nat} (key : Key)
    (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks) (n : ℕ)
    (h : batchRowsOkWithCap rowCap key pre = true) :
    shardedRows (shardTraces sys pre t n) ≤ rowCap :=
  (shardedRows_shardTraces_le sys pre t n).trans (pairsRows_le_of_batchRowsOkWithCap key pre h)

/-- **The weighted rows of the pairs under Ix's row policy**: `batchRowsOk` bounds the sum over
the pairs of `2 ^ k` times the row weight of the key circuit by `2 ^ 39`. -/
theorem pairsRowsWeighted_le_of_batchRowsOk (key : Key) (pre : BatchPreamble Goldilocks Digest)
    (h : batchRowsOk key pre = true) :
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
      keyCircuitRowWeight (key.circuits.getD q.2.2.1 default)).sum ≤ 2 ^ 39 := by
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [← hmax]
  exact (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre
    ((batchRowsOkWithCap_max key pre).trans h)).2

/-- **The rows of the pairs under Ix's row policy**: `batchRowsOk` bounds the sum over the pairs
of `2 ^ k` by `2 ^ 39` (every row weight is at least `1`). -/
theorem pairsRows_le_of_batchRowsOk (key : Key) (pre : BatchPreamble Goldilocks Digest)
    (h : batchRowsOk key pre = true) :
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0).sum ≤ 2 ^ 39 := by
  refine le_trans (sum_map_mono fun q _ => ?_) (pairsRowsWeighted_le_of_batchRowsOk key pre h)
  exact Nat.le_mul_of_pos_right _ (one_le_keyCircuitRowWeight _)

/-- The rows of the traces of a batch under Ix's row policy are at most `2 ^ 39`. -/
theorem shardedRows_shardTraces_le_of_batchRowsOk (key : Key)
    (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks) (n : ℕ)
    (h : batchRowsOk key pre = true) :
    shardedRows (shardTraces sys pre t n) ≤ 2 ^ 39 :=
  (shardedRows_shardTraces_le sys pre t n).trans (pairsRows_le_of_batchRowsOk key pre h)

end RowPolicy

/-! ## ROM entries -/

section RomEntries

variable {F : Type} [Field F] [DecidableEq F]

/-- **A ROM trace of `H` rows holds at most `lanes · H` entries**: at most one per row in the
scalar layout, at most `K` (the active lanes) per row in a `K`-lane layout. -/
theorem extractRomEntries_length_le (w : ℕ) (layout : RomLayout) (tr : CircuitTrace F) :
    (extractRomEntries w layout tr).length ≤ romLayoutLanes layout w * tr.height := by
  have hK := romLayoutLanes_pos layout w
  unfold extractRomEntries klaneRomEntries
  split_ifs with h
  · unfold scalarRomTraceEntries
    rw [List.length_flatMap, List.map_map]
    have hb := sum_map_le_length_mul (l := List.range tr.height)
      (f := (fun row => (scalarRomRowEntries w row).length) ∘ tr.mainRow) (c := 1)
      (fun r _ => by
        simp only [Function.comp_apply, scalarRomRowEntries]
        split <;> simp)
    simp only [List.length_range, Nat.mul_one] at hb
    calc _ ≤ tr.height := hb
      _ = 1 * tr.height := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  · unfold vecTraceEntries
    rw [List.length_flatMap, List.map_map]
    have hb := sum_map_le_length_mul (l := List.range tr.height)
      (f := (fun row => (vecRowEntries w (romLayoutLanes layout w) row).length) ∘ tr.mainRow)
      (c := romLayoutLanes layout w)
      (fun r _ => by
        simp only [Function.comp_apply, vecRowEntries, vecRowActiveCount, List.length_map,
          List.length_range]
        exact (List.length_filter_le _ _).trans (by simp))
    simp only [List.length_range] at hb
    rw [Nat.mul_comm]
    exact hb

/-- The entries of the ROM read off sharded ROM traces, width by width. -/
theorem extractWidthROMSharded_length_eq (romWidths : List ℕ) (layout : RomLayout)
    (romTrs : List (List (CircuitTrace F))) :
    (extractWidthROMSharded romWidths layout romTrs).entries.length =
      (List.zipWith (fun w trs => (trs.flatMap (extractRomEntries w layout)).length)
        romWidths romTrs).sum := by
  simp only [extractWidthROMSharded, List.length_flatten, List.map_zipWith]

/-- **The entries of the ROM read off sharded ROM traces** are at most the lanes of each width
times the heights of its traces. -/
theorem extractWidthROMSharded_length_le (romWidths : List ℕ) (layout : RomLayout)
    (romTrs : List (List (CircuitTrace F))) :
    (extractWidthROMSharded romWidths layout romTrs).entries.length ≤
      (List.zipWith (fun w trs => (trs.map fun tr => romLayoutLanes layout w * tr.height).sum)
        romWidths romTrs).sum := by
  rw [extractWidthROMSharded_length_eq]
  refine sum_zipWith_mono (fun w trs => ?_) _ _
  rw [List.length_flatMap]
  exact sum_map_mono fun tr _ => extractRomEntries_length_le w layout tr

end RomEntries

section RomBudget

open Cryptix.CertiFRI.P3.Wire (Key)

variable (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
  (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)

/-- **The ROM entries of the circuits from `D` on under an explicit row cap `rowCap ≤ 2 ^ 39`**:
when each ROM width has at most as many lanes as its key circuit's row weight, the ROM read off
`(shardTraces sys pre t n).drop D` has at most `rowCap` entries. -/
theorem romEntries_shardTraces_drop_le_withCap {rowCap : Nat} (key : Key) (n D : ℕ)
    (romWidths : List ℕ) (layout : RomLayout)
    (hw : ∀ j (hj : j < romWidths.length), D + j < n →
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD (D + j) default))
    (hrows : batchRowsOkWithCap rowCap key pre = true) :
    (extractWidthROMSharded romWidths layout
      ((shardTraces sys pre t n).drop D)).entries.length ≤ rowCap := by
  refine (extractWidthROMSharded_length_le _ _ _).trans ?_
  rw [shardTraces_drop]
  refine (sum_zipWith_range'_le _ _ (fun ci => ((shardPairs pre).map fun q =>
      if q.2.2.1 = ci then 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        keyCircuitRowWeight (key.circuits.getD q.2.2.1 default) else 0).sum)
    romWidths D (n - D) ?_).trans ?_
  · intro j hj hjm
    have hwj := hw j hj (by omega)
    rw [List.map_map, sum_map_filter_eq_sum_map_ite]
    apply sum_map_mono
    intro q _
    by_cases hq : q.2.2.1 = D + j
    · rw [ite_eq_left (by simpa using hq), ite_eq_left hq]
      simp only [Function.comp_apply, tableTrace]
      rw [hq, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hwj
    · simp [hq]
  · rw [sum_range'_sum_ite (shardPairs pre) (fun q => q.2.2.1)
      (fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        keyCircuitRowWeight (key.circuits.getD q.2.2.1 default))]
    refine (sum_map_mono fun q _ => ?_).trans
      (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre hrows).2
    split <;> simp

/-- **The ROM entries of the ROM slice under an explicit row cap `rowCap ≤ 2 ^ 39`**. -/
theorem romEntries_romShardsOf_le_withCap {rowCap : Nat} {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (plan : Grouping.Plan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD ((lowerPlanFunctionsOrdered callableId plan).length
          + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOkWithCap rowCap key pre = true) :
    (extractWidthROMSharded romWidths layout
      (romShardsOf callableId plan fixedMaps logBlowup
        (shardTraces sys pre t n))).entries.length ≤ rowCap := by
  unfold romShardsOf
  exact romEntries_shardTraces_drop_le_withCap sys pre t key n _ romWidths layout
    (fun j hj _ => hw j hj) hrows

/-- **The ROM entries per width under `batchRowsOkWithCap rowCap`**: since `rowCap ≤ 2 ^ 39`,
every ROM width's entries plus one are below any `p > 2 ^ 39 + 1`. -/
theorem romEntries_romShardsOf_forall₂_withCap {rowCap : Nat} {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (plan : Grouping.Plan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout) (p : ℕ)
    (hp : 2 ^ 39 + 1 < p)
    (hn : n = (lowerPlanFunctionsOrdered callableId plan).length
      + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + romWidths.length)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD ((lowerPlanFunctionsOrdered callableId plan).length
          + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOkWithCap rowCap key pre = true) :
    List.Forall₂ (fun w trs => (trs.flatMap (extractRomEntries w layout)).length + 1 < p)
      romWidths (romShardsOf callableId plan fixedMaps logBlowup (shardTraces sys pre t n)) := by
  have hcap := (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre hrows).1
  have hall := (romEntries_romShardsOf_le_withCap sys pre t callableId plan fixedMaps logBlowup
    key n romWidths layout hw hrows).trans hcap
  rw [extractWidthROMSharded_length_eq] at hall
  have hlen : romWidths.length =
      (romShardsOf callableId plan fixedMaps logBlowup (shardTraces sys pre t n)).length := by
    simp only [romShardsOf, List.length_drop, length_shardTraces]
    omega
  exact (forall₂_of_sum_zipWith_le _ _ _ _ hlen hall).imp fun _ _ h =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_right h 1) hp

/-- **The ROM entries of the circuits from `D` on under Ix's row policy**: when the ROM width
`romWidths[j]`, read off the traces of circuit `D + j`, has at most as many lanes as the row
weight of key circuit `D + j`, the ROM read off `(shardTraces sys pre t n).drop D` has at most
`2 ^ 39` entries. -/
theorem romEntries_shardTraces_drop_le (key : Key) (n D : ℕ) (romWidths : List ℕ)
    (layout : RomLayout)
    (hw : ∀ j (hj : j < romWidths.length), D + j < n →
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD (D + j) default))
    (hrows : batchRowsOk key pre = true) :
    (extractWidthROMSharded romWidths layout
      ((shardTraces sys pre t n).drop D)).entries.length ≤ 2 ^ 39 := by
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [← hmax]
  exact romEntries_shardTraces_drop_le_withCap sys pre t key n D romWidths layout hw
    ((batchRowsOkWithCap_max key pre).trans hrows)

/-- **The ROM entries of the ROM slice under Ix's row policy**. The ROM slice `romShardsOf` of
the traces is their `drop` by the function and fixed-table circuit counts `nFn + nTbl`, so
entry `j` lists the traces of circuit `nFn + nTbl + j`; when each ROM width has at most as many
lanes as the row weight of its key circuit, the ROM read off it has at most `2 ^ 39` entries. -/
theorem romEntries_romShardsOf_le {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (plan : Grouping.Plan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD ((lowerPlanFunctionsOrdered callableId plan).length
          + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOk key pre = true) :
    (extractWidthROMSharded romWidths layout
      (romShardsOf callableId plan fixedMaps logBlowup
        (shardTraces sys pre t n))).entries.length ≤ 2 ^ 39 := by
  unfold romShardsOf
  exact romEntries_shardTraces_drop_le sys pre t key n _ romWidths layout
    (fun j hj _ => hw j hj) hrows

/-- **The ROM entries per width**: when the traces cover exactly the function, fixed-table and
ROM circuits (`n = nFn + nTbl + romWidths.length`), every ROM width's entries plus one are
below any `p > 2 ^ 39 + 1`. -/
theorem romEntries_romShardsOf_forall₂ {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (plan : Grouping.Plan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout) (p : ℕ)
    (hp : 2 ^ 39 + 1 < p)
    (hn : n = (lowerPlanFunctionsOrdered callableId plan).length
      + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + romWidths.length)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD ((lowerPlanFunctionsOrdered callableId plan).length
          + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOk key pre = true) :
    List.Forall₂ (fun w trs => (trs.flatMap (extractRomEntries w layout)).length + 1 < p)
      romWidths (romShardsOf callableId plan fixedMaps logBlowup (shardTraces sys pre t n)) :=
  romEntries_romShardsOf_forall₂_withCap sys pre t callableId plan fixedMaps logBlowup key n
    romWidths layout p hp hn hw ((batchRowsOkWithCap_max key pre).trans hrows)

private theorem zipWith_take_right_self {α β γ : Type*} (f : α → β → γ) :
    ∀ (as : List α) (bs : List β), List.zipWith f as (bs.take as.length) = List.zipWith f as bs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons,
      zipWith_take_right_self f as bs]

/-- **Weighted logical function rows of a sharded vectorized batch under `batchRowsOkWithCap rowCap`**:
when every lowered function circuit `i` has lane count `vplan.lanesOf fnIn[i].name` at most the
key circuit's `keyCircuitRowWeight`, `shardedWeightedRows` across all shards is at most `rowCap`. -/
theorem shardedWeightedRows_shardTraces_le_of_batchRowsOkWithCap {rowCap : Nat}
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id)
    (key : Key) (n : ℕ)
    (hw : ∀ i (hi : i < (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length),
      i < n →
      vplan.lanesOf
        ((Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan)[i]'hi).name ≤
        keyCircuitRowWeight (key.circuits.getD i default))
    (hrows : batchRowsOkWithCap rowCap key pre = true) :
    shardedWeightedRows callableId vplan (shardTraces sys pre t n) ≤ rowCap := by
  unfold shardedWeightedRows vecFnShardsOf
  rw [zipWith_take_right_self, shardTraces_eq]
  refine (sum_zipWith_range'_le _ _ (fun ci => ((shardPairs pre).map fun q =>
      if q.2.2.1 = ci then 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        keyCircuitRowWeight (key.circuits.getD q.2.2.1 default) else 0).sum)
    (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan) 0 n ?_).trans ?_
  · intro j hj hjn
    have hwj := hw j hj hjn
    simp only [Nat.zero_add] at hwj ⊢
    rw [List.map_map, sum_map_filter_eq_sum_map_ite]
    apply sum_map_mono
    intro q _
    by_cases hq : q.2.2.1 = j
    · rw [ite_eq_left (by simpa using hq), ite_eq_left hq]
      simp only [Function.comp_apply, tableTrace]
      rw [hq]
      exact Nat.mul_le_mul_left _ hwj
    · simp [hq]
  · rw [sum_range'_sum_ite (shardPairs pre) (fun q => q.2.2.1)
      (fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        keyCircuitRowWeight (key.circuits.getD q.2.2.1 default))]
    refine (sum_map_mono fun q _ => ?_).trans
      (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre hrows).2
    split <;> simp

/-- **Weighted logical function rows of a sharded vectorized batch under `batchRowsOk`** (`≤ 2 ^ 39`). -/
theorem shardedWeightedRows_shardTraces_le_of_batchRowsOk
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id)
    (key : Key) (n : ℕ)
    (hw : ∀ i (hi : i < (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length),
      i < n →
      vplan.lanesOf
        ((Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan)[i]'hi).name ≤
        keyCircuitRowWeight (key.circuits.getD i default))
    (hrows : batchRowsOk key pre = true) :
    shardedWeightedRows callableId vplan (shardTraces sys pre t n) ≤ 2 ^ 39 := by
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [← hmax]
  exact shardedWeightedRows_shardTraces_le_of_batchRowsOkWithCap sys pre t callableId vplan key n
    hw ((batchRowsOkWithCap_max key pre).trans hrows)

/-- **The ROM entries of the vectorized ROM slice under `batchRowsOkWithCap rowCap`**. -/
theorem romEntries_vecRomShardsOf_le_withCap {rowCap : Nat} {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (vplan : Vectorize.VectorizedPlan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD
          ((Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
            + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOkWithCap rowCap key pre = true) :
    (extractWidthROMSharded romWidths layout
      (vecRomShardsOf callableId vplan fixedMaps logBlowup
        (shardTraces sys pre t n))).entries.length ≤ rowCap := by
  unfold vecRomShardsOf
  exact romEntries_shardTraces_drop_le_withCap sys pre t key n _ romWidths layout
    (fun j hj _ => hw j hj) hrows

/-- **The ROM entries per width for a vectorized system under `batchRowsOkWithCap rowCap`**. -/
theorem romEntries_vecRomShardsOf_forall₂_withCap {rowCap : Nat} {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (vplan : Vectorize.VectorizedPlan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout) (p : ℕ)
    (hp : 2 ^ 39 + 1 < p)
    (hn : n = (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
      + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + romWidths.length)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD
          ((Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
            + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOkWithCap rowCap key pre = true) :
    List.Forall₂ (fun w trs => (trs.flatMap (extractRomEntries w layout)).length + 1 < p)
      romWidths (vecRomShardsOf callableId vplan fixedMaps logBlowup (shardTraces sys pre t n)) := by
  have hcap := (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre hrows).1
  have hall := (romEntries_vecRomShardsOf_le_withCap sys pre t callableId vplan fixedMaps logBlowup
    key n romWidths layout hw hrows).trans hcap
  rw [extractWidthROMSharded_length_eq] at hall
  have hlen : romWidths.length =
      (vecRomShardsOf callableId vplan fixedMaps logBlowup (shardTraces sys pre t n)).length := by
    simp only [vecRomShardsOf, List.length_drop, length_shardTraces]
    omega
  exact (forall₂_of_sum_zipWith_le _ _ _ _ hlen hall).imp fun _ _ h =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_right h 1) hp

/-- **The ROM entries of the vectorized ROM slice under `batchRowsOk`** (`≤ 2 ^ 39`). -/
theorem romEntries_vecRomShardsOf_le {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (vplan : Vectorize.VectorizedPlan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD
          ((Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
            + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOk key pre = true) :
    (extractWidthROMSharded romWidths layout
      (vecRomShardsOf callableId vplan fixedMaps logBlowup
        (shardTraces sys pre t n))).entries.length ≤ 2 ^ 39 := by
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [← hmax]
  exact romEntries_vecRomShardsOf_le_withCap sys pre t callableId vplan fixedMaps logBlowup key n
    romWidths layout hw ((batchRowsOkWithCap_max key pre).trans hrows)

/-- **The ROM entries per width for a vectorized system under `batchRowsOk`**. -/
theorem romEntries_vecRomShardsOf_forall₂ {source : Circuit.System Fp}
    {id : String → Except String Nat} (callableId : String → Nat)
    (vplan : Vectorize.VectorizedPlan source id) (fixedMaps : List FixedMapMeta) (logBlowup : ℕ)
    (key : Key) (n : ℕ) (romWidths : List ℕ) (layout : RomLayout) (p : ℕ)
    (hp : 2 ^ 39 + 1 < p)
    (hn : n = (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
      + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + romWidths.length)
    (hw : ∀ j (hj : j < romWidths.length),
      romLayoutLanes layout romWidths[j] ≤
        keyCircuitRowWeight (key.circuits.getD
          ((Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
            + (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default))
    (hrows : batchRowsOk key pre = true) :
    List.Forall₂ (fun w trs => (trs.flatMap (extractRomEntries w layout)).length + 1 < p)
      romWidths (vecRomShardsOf callableId vplan fixedMaps logBlowup (shardTraces sys pre t n)) :=
  romEntries_vecRomShardsOf_forall₂_withCap sys pre t callableId vplan fixedMaps logBlowup key n
    romWidths layout p hp hn hw ((batchRowsOkWithCap_max key pre).trans hrows)

end RomBudget

/-! ## The lookup budget -/

section LookupBudget

variable (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
  (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)

/-- **The lookup budget of the traces of a batch**: when the lowered circuits have the lookups of
the key's circuits, the budget is at most `1` plus the trace heights times the lookups of the
circuit over the pairs (`preambleRows` with the lookup weight). -/
theorem shardedBudget_shardTraces_le (lowered : List (CompiledCircuit Fp))
    (hlen : ∀ ci (h : ci < lowered.length),
      lowered[ci].lookups.length = (sys.circuits.getD ci default).graph.lookups.size) :
    shardedBudget lowered (shardTraces sys pre t lowered.length) ≤
      1 + Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre := by
  unfold shardedBudget
  apply Nat.add_le_add_left
  rw [shardTraces_eq]
  refine (sum_zipWith_range'_le _ _ (fun ci => ((shardPairs pre).map fun q =>
      if q.2.2.1 = ci then 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        (sys.circuits.getD q.2.2.1 default).graph.lookups.size else 0).sum)
    lowered 0 lowered.length ?_).trans ?_
  · intro j hj _
    rw [Nat.zero_add, sum_height_mul_shardTraces, hlen j hj]
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun q _ => ?_))
    by_cases hq : q.2.2.1 = j <;> simp [hq]
  · rw [sum_range'_sum_ite (shardPairs pre) (fun q => q.2.2.1)
      (fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        (sys.circuits.getD q.2.2.1 default).graph.lookups.size)]
    refine (sum_map_mono (g := fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 *
        (sys.circuits.getD q.2.2.1 default).graph.lookups.size) fun q _ => ?_).trans
      (le_of_eq ?_)
    · split <;> simp
    · unfold Admissible.preambleRows Admissible.headerRows
      exact sum_shardPairs pre fun ci => (sys.circuits.getD ci default).graph.lookups.size

/-- **The lookup-row budget of a key is below `2 ^ 63`** with room for one: it is at most
`itemsBudget = roundBudget / (2 · lenBound)`, at most `roundBudget / 2`. -/
theorem lookupRowsBudget_lt (B : BatchBounds) : lookupRowsBudget sys B + 1 < 2 ^ 63 := by
  have h1 : lookupRowsBudget sys B ≤ itemsBudget sys B := Nat.sub_le _ _
  have h2 : itemsBudget sys B ≤ roundBudget / 2 := by
    unfold itemsBudget
    rcases Nat.eq_zero_or_pos (Admissible.lenBound sys B) with h | h
    · rw [h]; simp
    · exact Nat.div_le_div_left (by omega) (by omega)
  rw [roundBudget_eq] at h2
  have h63 : (2 : ℕ) ^ 63 = 9223372036854775808 := by norm_num
  rw [h63]
  omega

/-- **The lookup budget of the traces of an accepted batch is below `2 ^ 63`**: under the lookup
row budget the verifier checks (`verifyBatchBytesPinned_rowBudget`). -/
theorem shardedBudget_shardTraces_lt (lowered : List (CompiledCircuit Fp))
    (hlen : ∀ ci (h : ci < lowered.length),
      lowered[ci].lookups.length = (sys.circuits.getD ci default).graph.lookups.size)
    (B : BatchBounds)
    (hrows : Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre ≤
      lookupRowsBudget sys B) :
    shardedBudget lowered (shardTraces sys pre t lowered.length) < 2 ^ 63 := by
  have h1 := shardedBudget_shardTraces_le sys pre t lowered hlen
  have h2 := lookupRowsBudget_lt sys B
  omega

end LookupBudget

end Ix.Cert.IxVMBridge
