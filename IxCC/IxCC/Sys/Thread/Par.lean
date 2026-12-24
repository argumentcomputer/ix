import IxCC.Sys.Thread.Model

/-!
# Pure Lean Fork-Join Parallel Combinators & Refinement Proofs (`IxCC.Sys.Thread.Par`)

Kernel-pure, universe-0 (`Type 0`, zero imports beyond `Init` and `IxCC.Sys.Thread.Model`,
zero `sorry`, zero custom axioms) parallel combinator layer for IxCC's C1/C2 shared-nothing
multithreading model:

- **`parMapRange` / `parMap`**: splits `[0, total)` (or an arbitrary `List α`) into `max 1 nThreads`
  disjoint contiguous worker slices and maps `f` independently per slice.
- **`parReduceAssoc`**: contiguous block-partitioned fork-join reduction requiring ONLY
  associativity + identity (preserves exact sequential element order; does NOT require
  commutativity).
- **`parReduce` / `parReduceList` / `parReduceStrided`**: fork-join reductions (both contiguous
  block-partitioned and cyclic/strided `tid, tid + T, ...`) over any associative + commutative
  monoid, proved invariant under arbitrary thread-completion permutations.

### Main Proved Theorems (0 `sorry`, standard axioms only)
1. `chunkIndices_flatMap_eq_range`: contiguous chunks partition `[0, total)` with exact order.
2. `parMapRange_eq_seq` & `parMap_eq_map`: parallel map equals sequential `List.map`.
3. `parReduceAssoc_eq_foldl` & `parReduceAssoc_eq_natFold`: exact equality with sequential
   `List.foldl` and `Nat.fold` for any associative monoid `(op, init)`.
4. `parReduce_eq_foldl`, `parReduce_eq_natFold`, `parReduce_perm_invariant`: exact equality with
   `List.foldl` / `Nat.fold` under ANY thread completion order (`List.Perm`) for any
   associative + commutative monoid.
5. `parReduceStrided_eq_foldl` & `parReduceStrided_eq_natFold`: cyclic strided worker partitioning
   equals sequential `List.foldl` and `Nat.fold` for any associative + commutative monoid.
6. `parReduceList_eq_foldl`: list-based parallel map-reduce equals sequential `List.foldl`.
7. Concrete monoid instances (`natAddMonoid`, `u64AddMonoid`, `u64XorMonoid`) + direct bridge
   `parReduce_forkJoin_bridge` connecting `parReduce` / `parReduceStrided` to
   `IxCC.Sys.Thread.ParSystem.forkJoin_lift_soundness`.
-/

set_option autoImplicit false

namespace IxCC.Sys.Thread.Par

/-! ## Algebraic Monoid Contracts -/

/-- An associative binary operation with two-sided identity `unit`. -/
structure MonoidOp (α : Type) where
  op : α → α → α
  unit : α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left_unit : ∀ a, op unit a = a
  right_unit : ∀ a, op a unit = a

/-- An associative and commutative monoid. -/
structure CommMonoidOp (α : Type) extends MonoidOp α where
  comm : ∀ a b, op a b = op b a

/-- Canonical commutative monoid on `Nat` under `+`. -/
def natAddMonoid : CommMonoidOp Nat where
  op := Nat.add
  unit := 0
  assoc := Nat.add_assoc
  left_unit := Nat.zero_add
  right_unit := Nat.add_zero
  comm := Nat.add_comm

/-- Canonical commutative monoid on `UInt64` under wrapping 64-bit `+` (`ReduceOp.sum`). -/
def u64AddMonoid : CommMonoidOp UInt64 where
  op := (· + ·)
  unit := 0
  assoc := UInt64.add_assoc
  left_unit := UInt64.zero_add
  right_unit := UInt64.add_zero
  comm := UInt64.add_comm

/-- Canonical commutative monoid on `UInt64` under bitwise `^^^` (`ReduceOp.xor`). -/
def u64XorMonoid : CommMonoidOp UInt64 where
  op := (· ^^^ ·)
  unit := 0
  assoc := fun a b c => by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor, BitVec.xor_assoc]
  left_unit := fun a => by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_ofNat, BitVec.zero_xor]
  right_unit := fun a => by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_ofNat, BitVec.xor_zero]
  comm := fun a b => by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor, BitVec.xor_comm]

/-! ## Disjoint Range Partitioning -/

/-- Effective positive thread count (`max 1 nThreads`, defaulting `0` to `1` sequential worker). -/
def effectiveThreads (nThreads : Nat) : Nat :=
  max 1 nThreads

theorem effectiveThreads_pos (nThreads : Nat) : 0 < effectiveThreads nThreads := by
  unfold effectiveThreads
  omega

/-- Inclusive start index of worker `tid`'s contiguous chunk of `[0, total)`. -/
def chunkStart (nThreads total tid : Nat) : Nat :=
  tid * total / effectiveThreads nThreads

/-- Exclusive end index of worker `tid`'s contiguous chunk of `[0, total)`. -/
def chunkEnd (nThreads total tid : Nat) : Nat :=
  (tid + 1) * total / effectiveThreads nThreads

/-- Contiguous half-open interval `(lo, hi)` assigned to worker `tid`. -/
def chunkBounds (nThreads total tid : Nat) : Nat × Nat :=
  (chunkStart nThreads total tid, chunkEnd nThreads total tid)

/-- Exact index list `[lo, ..., hi - 1]` owned by worker `tid`. -/
def chunkIndices (nThreads total tid : Nat) : List Nat :=
  let (lo, hi) := chunkBounds nThreads total tid
  List.range' lo (hi - lo)

theorem chunkStart_le_chunkEnd (nThreads total tid : Nat) :
    chunkStart nThreads total tid ≤ chunkEnd nThreads total tid := by
  apply Nat.div_le_div_right
  rw [Nat.succ_mul]
  omega

theorem chunkStart_le_total (nThreads total tid : Nat)
    (ht : tid ≤ effectiveThreads nThreads) :
    chunkStart nThreads total tid ≤ total := by
  unfold chunkStart
  have hpos := effectiveThreads_pos nThreads
  have hmul : tid * total ≤ effectiveThreads nThreads * total := Nat.mul_le_mul_right total ht
  have hdiv : tid * total / effectiveThreads nThreads ≤
      effectiveThreads nThreads * total / effectiveThreads nThreads :=
    Nat.div_le_div_right hmul
  rwa [Nat.mul_div_cancel_left total hpos] at hdiv

theorem chunkEnd_le_total (nThreads total tid : Nat)
    (ht : tid < effectiveThreads nThreads) :
    chunkEnd nThreads total tid ≤ total :=
  chunkStart_le_total nThreads total (tid + 1) ht

private theorem range'_append_add (s m k : Nat) :
    List.range' s m ++ List.range' (s + m) k = List.range' s (m + k) := by
  induction m generalizing s with
  | zero => simp [List.range']
  | succ m ih =>
      simp only [List.range', List.cons_append, Nat.succ_add]
      congr 1
      have h : s + 1 + m = s + (m + 1) := by omega
      rw [← h]
      exact ih (s + 1)

private theorem range'_zero_eq (n : Nat) : List.range' 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, ← ih]
      have h := range'_append_add 0 n 1
      simpa [List.range'] using h.symm

private theorem chunkIndices_flatMap_prefix (nThreads total : Nat) :
    ∀ k : Nat,
      (List.range k).flatMap (chunkIndices nThreads total) =
        List.range' 0 (k * total / effectiveThreads nThreads)
  | 0 => by simp
  | k + 1 => by
      rw [List.range_succ, List.flatMap_append, chunkIndices_flatMap_prefix nThreads total k]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, chunkIndices, chunkBounds,
        chunkStart, chunkEnd]
      have hle : k * total / effectiveThreads nThreads ≤
          (k + 1) * total / effectiveThreads nThreads :=
        chunkStart_le_chunkEnd nThreads total k
      have h1 := range'_append_add 0 (k * total / effectiveThreads nThreads)
        ((k + 1) * total / effectiveThreads nThreads - k * total / effectiveThreads nThreads)
      simp only [Nat.zero_add] at h1
      rw [h1]
      congr 1
      omega

/-- Contiguous worker chunks partition `[0, total)` in exact ascending order with no gaps
or duplicates. -/
theorem chunkIndices_flatMap_eq_range (nThreads total : Nat) :
    (List.range (effectiveThreads nThreads)).flatMap (chunkIndices nThreads total) =
      List.range total := by
  rw [chunkIndices_flatMap_prefix nThreads total (effectiveThreads nThreads),
    Nat.mul_div_cancel_left total (effectiveThreads_pos nThreads), range'_zero_eq]

/-! ## Pure Parallel Combinators (`parMapRange`, `parMap`, `parReduceAssoc`, `parReduce`, `parReduceStrided`) -/

/-- Execute `f` independently across `max 1 nThreads` disjoint contiguous worker chunks,
returning the per-worker result lists. -/
def parMapRangeChunks {β : Type} (nThreads total : Nat) (f : Nat → β) : List (List β) :=
  (List.range (effectiveThreads nThreads)).map fun tid =>
    (chunkIndices nThreads total tid).map f

/-- Pure fork-join parallel map over `[0, total)` split across `max 1 nThreads` disjoint
contiguous worker slices. -/
def parMapRange {β : Type} (nThreads total : Nat) (f : Nat → β) : List β :=
  (parMapRangeChunks nThreads total f).flatMap id

/-- Pure fork-join parallel map over an arbitrary input list `xs`. -/
def parMap {α β : Type} (nThreads : Nat) (f : α → β) (xs : List α) : List β :=
  (List.range (effectiveThreads nThreads)).flatMap fun tid =>
    let (lo, hi) := chunkBounds nThreads xs.length tid
    ((xs.drop lo).take (hi - lo)).map f

/-- Per-worker contiguous chunk reduction for worker `tid`. -/
def workerChunkReduce {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) (tid : Nat) : α :=
  (chunkIndices nThreads total tid).foldl (fun acc i => op acc (f i)) init

/-- Pure fork-join parallel reduction over `[0, total)` using contiguous chunks.
Requires ONLY an associative monoid `(op, init)` (preserves sequential order). -/
def parReduceAssoc {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) : α :=
  (List.range (effectiveThreads nThreads)).foldl
    (fun acc tid => op acc (workerChunkReduce nThreads total op init f tid)) init

/-- Pure fork-join parallel reduction over `[0, total)` for any associative + commutative monoid. -/
def parReduce {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) : α :=
  parReduceAssoc nThreads total op init f

/-- Pure fork-join parallel reduction over `[0, total)` folding worker partials in an
arbitrary completion schedule order `order : List Nat`. -/
def parReduceWithOrder {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) (order : List Nat) : α :=
  order.foldl (fun acc tid => op acc (workerChunkReduce nThreads total op init f tid)) init

/-- Cyclic/strided indices owned by worker `tid` (`tid, tid + T, tid + 2*T, ... < total`). -/
def stridedIndices (nThreads total tid : Nat) : List Nat :=
  let t := effectiveThreads nThreads
  if tid < total then
    (List.range ((total - tid + t - 1) / t)).map (fun k => tid + k * t)
  else
    []

/-- Per-worker strided reduction for worker `tid`. -/
def workerStridedReduce {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) (tid : Nat) : α :=
  (stridedIndices nThreads total tid).foldl (fun acc i => op acc (f i)) init

/-- Pure fork-join parallel reduction using cyclic/strided work distribution (`i % T == tid`). -/
def parReduceStrided {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) : α :=
  (List.range (effectiveThreads nThreads)).foldl
    (fun acc tid => op acc (workerStridedReduce nThreads total op init f tid)) init

/-- Pure fork-join parallel map-reduce over an arbitrary list `xs`. -/
def parReduceList {α β : Type} (nThreads : Nat) (op : β → β → β) (init : β)
    (f : α → β) (xs : List α) : β :=
  (List.range (effectiveThreads nThreads)).foldl
    (fun acc tid =>
      let (lo, hi) := chunkBounds nThreads xs.length tid
      let slice := (xs.drop lo).take (hi - lo)
      op acc (slice.foldl (fun a x => op a (f x)) init))
    init

/-- Sequential `List.foldl` specification over `[0, total)`. -/
def seqReduceRange {α : Type} (total : Nat) (op : α → α → α) (init : α) (f : Nat → α) : α :=
  (List.range total).foldl (fun acc i => op acc (f i)) init

/-- Sequential `Nat.fold` specification over `[0, total)`. -/
def natFoldReduce {α : Type} (total : Nat) (op : α → α → α) (init : α) (f : Nat → α) : α :=
  Nat.fold total (fun i _ acc => op acc (f i)) init

/-! ## Refinement Proofs: `parMapRange` and `parMap` -/

/-- `parMapRange` equals sequential `(List.range total).map f` for EVERY thread count. -/
theorem parMapRange_eq_seq {β : Type} (nThreads total : Nat) (f : Nat → β) :
    parMapRange nThreads total f = (List.range total).map f := by
  unfold parMapRange parMapRangeChunks
  rw [List.flatMap_map]
  simp only [id_eq]
  rw [← List.map_flatMap, chunkIndices_flatMap_eq_range]

private theorem slice_append_contiguous {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take (c - b) = (xs.drop a).take (c - a) := by
  have h1 : xs.drop b = (xs.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h1]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h2]
  generalize xs.drop a = ys
  generalize b - a = m
  generalize c - b = k
  induction m generalizing ys with
  | zero => simp
  | succ m ih =>
      cases ys with
      | nil => simp
      | cons y rest =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
          exact congrArg (y :: ·) (ih rest)

private theorem list_chunks_flatMap_prefix {α : Type} (nThreads : Nat) (xs : List α) :
    ∀ k : Nat,
      (List.range k).flatMap (fun tid =>
        let (lo, hi) := chunkBounds nThreads xs.length tid
        (xs.drop lo).take (hi - lo)) =
      xs.take (k * xs.length / effectiveThreads nThreads)
  | 0 => by simp
  | k + 1 => by
      rw [List.range_succ, List.flatMap_append, list_chunks_flatMap_prefix nThreads xs k]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, chunkBounds, chunkStart, chunkEnd]
      have hle := chunkStart_le_chunkEnd nThreads xs.length k
      have h0 := slice_append_contiguous xs (a := 0)
        (b := k * xs.length / effectiveThreads nThreads)
        (c := (k + 1) * xs.length / effectiveThreads nThreads)
        (Nat.zero_le _) hle
      simpa using h0

theorem list_chunks_flatMap_eq {α : Type} (nThreads : Nat) (xs : List α) :
    (List.range (effectiveThreads nThreads)).flatMap (fun tid =>
      let (lo, hi) := chunkBounds nThreads xs.length tid
      (xs.drop lo).take (hi - lo)) = xs := by
  rw [list_chunks_flatMap_prefix nThreads xs (effectiveThreads nThreads),
    Nat.mul_div_cancel_left xs.length (effectiveThreads_pos nThreads), List.take_length]

/-- `parMap` equals sequential `xs.map f` for EVERY thread count and list `xs`. -/
theorem parMap_eq_map {α β : Type} (nThreads : Nat) (f : α → β) (xs : List α) :
    parMap nThreads f xs = xs.map f := by
  unfold parMap
  have h : (List.range (effectiveThreads nThreads)).flatMap (fun tid =>
      let (lo, hi) := chunkBounds nThreads xs.length tid
      ((xs.drop lo).take (hi - lo)).map f) =
      ((List.range (effectiveThreads nThreads)).flatMap (fun tid =>
        let (lo, hi) := chunkBounds nThreads xs.length tid
        (xs.drop lo).take (hi - lo))).map f := by
    rw [List.map_flatMap]
  rw [h, list_chunks_flatMap_eq]

/-! ## Refinement Proofs: Associative Monoid (`parReduceAssoc`, `parReduceList`) -/

private theorem foldl_assoc_shift {α β : Type} {op : α → α → α} {init : α}
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hLeft : ∀ a, op init a = a)
    (hRight : ∀ a, op a init = a)
    (f : β → α) (xs : List β) (acc : α) :
    xs.foldl (fun a x => op a (f x)) acc =
      op acc (xs.foldl (fun a x => op a (f x)) init) := by
  induction xs generalizing acc with
  | nil => exact (hRight acc).symm
  | cons x rest ih =>
      simp only [List.foldl_cons, hLeft]
      rw [ih (op acc (f x)), ih (f x), hAssoc]

private theorem foldl_chunks_eq_flatMap {α β : Type} {op : α → α → α} {init : α}
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hLeft : ∀ a, op init a = a)
    (hRight : ∀ a, op a init = a)
    (f : β → α) (chunks : List (List β)) (acc : α) :
    chunks.foldl (fun a c => op a (c.foldl (fun a' x => op a' (f x)) init)) acc =
      (chunks.flatMap id).foldl (fun a x => op a (f x)) acc := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.foldl_cons, List.flatMap_cons, id_eq, List.foldl_append]
      rw [← foldl_assoc_shift hAssoc hLeft hRight f c acc]
      exact ih (c.foldl (fun a' x => op a' (f x)) acc)

/-- Sequential equivalence between `(List.range total).foldl` and `Nat.fold`. -/
theorem seqReduceRange_eq_natFold {α : Type} (total : Nat) (op : α → α → α) (init : α)
    (f : Nat → α) :
    seqReduceRange total op init f = natFoldReduce total op init f := by
  unfold seqReduceRange natFoldReduce
  induction total with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.fold_succ]
      exact congrArg (fun a => op a (f n)) ih

/-- **Associative Parallel Reduction Theorem (`parReduceAssoc_eq_foldl`)**:
for ANY associative monoid `(op, init)` (commutativity NOT required), `parReduceAssoc` equals
sequential `List.foldl` over `List.range total`. -/
theorem parReduceAssoc_eq_foldl {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hLeft : ∀ a, op init a = a)
    (hRight : ∀ a, op a init = a)
    (f : Nat → α) :
    parReduceAssoc nThreads total op init f =
      (List.range total).foldl (fun acc i => op acc (f i)) init := by
  unfold parReduceAssoc workerChunkReduce
  have hmap :
      (List.range (effectiveThreads nThreads)).foldl
        (fun acc tid => op acc ((chunkIndices nThreads total tid).foldl (fun a i => op a (f i)) init))
        init =
      ((List.range (effectiveThreads nThreads)).map (chunkIndices nThreads total)).foldl
        (fun acc c => op acc (c.foldl (fun a i => op a (f i)) init)) init := by
    rw [List.foldl_map]
  rw [hmap, foldl_chunks_eq_flatMap hAssoc hLeft hRight f, List.flatMap_map]
  simp only [id_eq]
  rw [chunkIndices_flatMap_eq_range]

/-- **Associative Parallel Reduction = `Nat.fold` (`parReduceAssoc_eq_natFold`)**:
for ANY associative monoid `(op, init)`, `parReduceAssoc` equals `Nat.fold`. -/
theorem parReduceAssoc_eq_natFold {α : Type} (nThreads total : Nat) (op : α → α → α) (init : α)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hLeft : ∀ a, op init a = a)
    (hRight : ∀ a, op a init = a)
    (f : Nat → α) :
    parReduceAssoc nThreads total op init f =
      Nat.fold total (fun i _ acc => op acc (f i)) init := by
  rw [parReduceAssoc_eq_foldl nThreads total op init hAssoc hLeft hRight f]
  exact seqReduceRange_eq_natFold total op init f

/-- Bundled `MonoidOp` specialization of `parReduceAssoc_eq_foldl`. -/
theorem parReduceAssoc_monoid_eq_foldl {α : Type} (M : MonoidOp α)
    (nThreads total : Nat) (f : Nat → α) :
    parReduceAssoc nThreads total M.op M.unit f =
      (List.range total).foldl (fun acc i => M.op acc (f i)) M.unit :=
  parReduceAssoc_eq_foldl nThreads total M.op M.unit M.assoc M.left_unit M.right_unit f

/-- **List Parallel Map-Reduce Theorem (`parReduceList_eq_foldl`)**:
for ANY associative monoid `(op, init)`, `parReduceList` equals sequential `xs.foldl`. -/
theorem parReduceList_eq_foldl {α β : Type} (nThreads : Nat) (op : β → β → β) (init : β)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hLeft : ∀ a, op init a = a)
    (hRight : ∀ a, op a init = a)
    (f : α → β) (xs : List α) :
    parReduceList nThreads op init f xs = xs.foldl (fun acc x => op acc (f x)) init := by
  unfold parReduceList
  have hmap :
      (List.range (effectiveThreads nThreads)).foldl
        (fun acc tid =>
          let (lo, hi) := chunkBounds nThreads xs.length tid
          op acc (((xs.drop lo).take (hi - lo)).foldl (fun a x => op a (f x)) init))
        init =
      ((List.range (effectiveThreads nThreads)).map (fun tid =>
          let (lo, hi) := chunkBounds nThreads xs.length tid
          (xs.drop lo).take (hi - lo))).foldl
        (fun acc c => op acc (c.foldl (fun a x => op a (f x)) init)) init := by
    rw [List.foldl_map]
  rw [hmap, foldl_chunks_eq_flatMap hAssoc hLeft hRight f, List.flatMap_map]
  simp only [id_eq]
  rw [list_chunks_flatMap_eq]

/-! ## Refinement Proofs: Associative + Commutative Monoid (`parReduce`, Permutation Invariance & `parReduceStrided`) -/

/-- For any associative + commutative binary operation `op`, `foldl` is invariant under
arbitrary list permutations (`List.Perm`). -/
theorem foldl_perm_eq {α β : Type} {op : α → α → α}
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hComm : ∀ a b, op a b = op b a)
    (f : β → α) {xs ys : List β} (hp : xs.Perm ys) (acc : α) :
    xs.foldl (fun a x => op a (f x)) acc = ys.foldl (fun a x => op a (f x)) acc := by
  induction hp generalizing acc with
  | nil => rfl
  | cons x _ ih =>
      simp only [List.foldl_cons]
      exact ih (op acc (f x))
  | swap x y rest =>
      simp only [List.foldl_cons]
      have hsw : op (op acc (f y)) (f x) = op (op acc (f x)) (f y) := by
        rw [hAssoc, hComm (f y) (f x), ← hAssoc]
      rw [hsw]
  | trans _ _ ih1 ih2 =>
      exact (ih1 acc).trans (ih2 acc)

/-- **`parReduce` = `List.foldl` (`parReduce_eq_foldl`)** for any associative + commutative monoid. -/
theorem parReduce_eq_foldl {α : Type} (M : CommMonoidOp α) (nThreads total : Nat) (f : Nat → α) :
    parReduce nThreads total M.op M.unit f =
      (List.range total).foldl (fun acc i => M.op acc (f i)) M.unit :=
  parReduceAssoc_eq_foldl nThreads total M.op M.unit M.assoc M.left_unit M.right_unit f

/-- **`parReduce` = `Nat.fold` (`parReduce_eq_natFold`)** for any associative + commutative monoid. -/
theorem parReduce_eq_natFold {α : Type} (M : CommMonoidOp α) (nThreads total : Nat) (f : Nat → α) :
    parReduce nThreads total M.op M.unit f =
      Nat.fold total (fun i _ acc => M.op acc (f i)) M.unit :=
  parReduceAssoc_eq_natFold nThreads total M.op M.unit M.assoc M.left_unit M.right_unit f

/-- **Schedule / Completion-Order Permutation Invariance (`parReduce_perm_invariant`)**:
combining worker partial reductions in ANY permutation `order` of `List.range (effectiveThreads nThreads)`
produces the EXACT same result as sequential `List.foldl` (and `Nat.fold`). -/
theorem parReduce_perm_invariant {α : Type} (M : CommMonoidOp α) (nThreads total : Nat)
    (f : Nat → α) {order : List Nat}
    (hp : order.Perm (List.range (effectiveThreads nThreads))) :
    parReduceWithOrder nThreads total M.op M.unit f order =
      (List.range total).foldl (fun acc i => M.op acc (f i)) M.unit := by
  unfold parReduceWithOrder
  rw [foldl_perm_eq M.assoc M.comm (workerChunkReduce nThreads total M.op M.unit f) hp M.unit]
  exact parReduce_eq_foldl M nThreads total f

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons]
      rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem stridedIndices_succ_eq (nThreads total tid : Nat)
    (ht : tid < effectiveThreads nThreads) :
    stridedIndices nThreads (total + 1) tid =
      if total % effectiveThreads nThreads = tid then
        stridedIndices nThreads total tid ++ [total]
      else
        stridedIndices nThreads total tid := by
  have htPos : 0 < effectiveThreads nThreads := effectiveThreads_pos nThreads
  unfold stridedIndices
  dsimp only
  generalize effectiveThreads nThreads = t at ht htPos ⊢
  by_cases hmod : total % t = tid
  · simp only [hmod, ↓reduceIte]
    have hlt : tid < total + 1 := by
      have hle : total % t ≤ total := Nat.mod_le total t
      omega
    have hq : total = t * (total / t) + tid := by
      rw [← hmod]
      exact (Nat.div_add_mod total t).symm
    have hdiv : (total + 1 - tid + t - 1) / t = total / t + 1 := by
      have h1 : total + 1 - tid + t - 1 = (total / t + 1) * t := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (total / t) t]
        omega
      rw [h1, Nat.mul_div_cancel _ htPos]
    by_cases hlt0 : tid < total
    · simp only [hlt, hlt0, ↓reduceIte]
      have hdiv0 : (total - tid + t - 1) / t = total / t := by
        have h3 : total - tid + t - 1 = t * (total / t) + (t - 1) := by omega
        have hlt_r : (t - 1) / t = 0 := Nat.div_eq_of_lt (by omega)
        rw [h3, Nat.mul_add_div htPos, hlt_r, Nat.add_zero]
      rw [hdiv, hdiv0, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [Nat.mul_comm (total / t) t]
      omega
    · have heq : tid = total := by omega
      subst heq
      simp only [hlt, hlt0, ↓reduceIte, List.nil_append]
      have hq0 : tid / t = 0 := Nat.div_eq_of_lt ht
      rw [hdiv, hq0]
      simp [List.range_succ]
  · simp only [hmod, ↓reduceIte]
    by_cases hlt0 : tid < total
    · have hlt1 : tid < total + 1 := by omega
      simp only [hlt0, hlt1, ↓reduceIte]
      congr 2
      have hmod_lt : total % t < t := Nat.mod_lt total htPos
      have hq := Nat.div_add_mod total t
      by_cases hgt : tid < total % t
      · have h1 : total - tid + t - 1 = t * (total / t + 1) + (total % t - tid - 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : total + 1 - tid + t - 1 = t * (total / t + 1) + (total % t - tid) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hr1 : (total % t - tid - 1) / t = 0 := Nat.div_eq_of_lt (by omega)
        have hr2 : (total % t - tid) / t = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h2, Nat.mul_add_div htPos, Nat.mul_add_div htPos, hr1, hr2]
      · have hgt' : total % t < tid := by omega
        have hqPos : 1 ≤ total / t := by
          cases hq0 : total / t with
          | zero => rw [hq0, Nat.mul_zero, Nat.zero_add] at hq; omega
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have h1 : total - tid + t - 1 = t * (total / t) + (total % t + t - tid - 1) := by omega
        have h2 : total + 1 - tid + t - 1 = t * (total / t) + (total % t + t - tid) := by omega
        have hr1 : (total % t + t - tid - 1) / t = 0 := Nat.div_eq_of_lt (by omega)
        have hr2 : (total % t + t - tid) / t = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h2, Nat.mul_add_div htPos, Nat.mul_add_div htPos, hr1, hr2]
    · have hnot1 : ¬ tid < total + 1 := by
        intro hlt1
        have heq : tid = total := by omega
        subst heq
        exact hmod (Nat.mod_eq_of_lt ht)
      simp only [hlt0, hnot1, ↓reduceIte]

private theorem flatMap_append_one_perm {α : Type} (l : List Nat) (g : Nat → List α)
    (target : Nat) (x : α) (hmem : target ∈ l) (hnd : l.Nodup) :
    (l.flatMap fun i => if target = i then g i ++ [x] else g i).Perm
      (l.flatMap g ++ [x]) := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hnot, hndRest⟩ := hnd
      simp only [List.flatMap_cons]
      by_cases hta : target = a
      · subst hta
        have hrest : (rest.flatMap fun i => if target = i then g i ++ [x] else g i) =
            rest.flatMap g := by
          apply flatMap_congr
          intro i hi
          have hne : target ≠ i := fun h => hnot (h ▸ hi)
          simp [hne]
        simp only [↓reduceIte, hrest, List.append_assoc]
        exact List.Perm.append_left (g target) List.perm_append_comm
      · have hmemRest : target ∈ rest := by
          rcases List.mem_cons.1 hmem with rfl | hr
          · exact False.elim (hta rfl)
          · exact hr
        simp only [hta, ↓reduceIte, List.append_assoc]
        exact List.Perm.append_left (g a) (ih hmemRest hndRest)

/-- The cyclic strided buckets partition `[0, total)` as an exact permutation of `List.range total`. -/
theorem stridedIndices_flatMap_perm (nThreads total : Nat) :
    ((List.range (effectiveThreads nThreads)).flatMap (stridedIndices nThreads total)).Perm
      (List.range total) := by
  induction total with
  | zero =>
      have h : (List.range (effectiveThreads nThreads)).flatMap (stridedIndices nThreads 0) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro tid _
        simp [stridedIndices]
      rw [h]
      exact List.Perm.refl []
  | succ m ih =>
      have htPos : 0 < effectiveThreads nThreads := effectiveThreads_pos nThreads
      have hcong : (List.range (effectiveThreads nThreads)).flatMap (stridedIndices nThreads (m + 1)) =
          (List.range (effectiveThreads nThreads)).flatMap (fun tid =>
            if m % effectiveThreads nThreads = tid then stridedIndices nThreads m tid ++ [m]
            else stridedIndices nThreads m tid) := by
        apply flatMap_congr
        intro tid htid
        exact stridedIndices_succ_eq nThreads m tid (List.mem_range.mp htid)
      rw [hcong, List.range_succ]
      have hmem : m % effectiveThreads nThreads ∈ List.range (effectiveThreads nThreads) :=
        List.mem_range.mpr (Nat.mod_lt m htPos)
      have h1 := flatMap_append_one_perm (List.range (effectiveThreads nThreads))
        (stridedIndices nThreads m) (m % effectiveThreads nThreads) m hmem List.nodup_range
      exact h1.trans (List.Perm.append_right [m] ih)

/-- **Strided Parallel Reduction = `List.foldl` (`parReduceStrided_eq_foldl`)**:
for ANY associative + commutative monoid `M`, cyclic/strided work distribution
(`tid, tid + T, ...`) computes the exact same value as sequential `List.foldl`. -/
theorem parReduceStrided_eq_foldl {α : Type} (M : CommMonoidOp α)
    (nThreads total : Nat) (f : Nat → α) :
    parReduceStrided nThreads total M.op M.unit f =
      (List.range total).foldl (fun acc i => M.op acc (f i)) M.unit := by
  unfold parReduceStrided workerStridedReduce
  have hmap :
      (List.range (effectiveThreads nThreads)).foldl
        (fun acc tid => M.op acc ((stridedIndices nThreads total tid).foldl (fun a i => M.op a (f i)) M.unit))
        M.unit =
      ((List.range (effectiveThreads nThreads)).map (stridedIndices nThreads total)).foldl
        (fun acc c => M.op acc (c.foldl (fun a i => M.op a (f i)) M.unit)) M.unit := by
    rw [List.foldl_map]
  rw [hmap, foldl_chunks_eq_flatMap M.assoc M.left_unit M.right_unit f, List.flatMap_map]
  simp only [id_eq]
  exact foldl_perm_eq M.assoc M.comm f (stridedIndices_flatMap_perm nThreads total) M.unit

/-- **Strided Parallel Reduction = `Nat.fold` (`parReduceStrided_eq_natFold`)**:
for ANY associative + commutative monoid `M`, cyclic/strided work distribution computes the
exact same value as sequential `Nat.fold`. -/
theorem parReduceStrided_eq_natFold {α : Type} (M : CommMonoidOp α)
    (nThreads total : Nat) (f : Nat → α) :
    parReduceStrided nThreads total M.op M.unit f =
      Nat.fold total (fun i _ acc => M.op acc (f i)) M.unit := by
  rw [parReduceStrided_eq_foldl M nThreads total f]
  exact seqReduceRange_eq_natFold total M.op M.unit f

/-! ## Direct Bridge to `IxCC.Sys.Thread.ParSystem` -/

private theorem foldl_ofFn_eq_range {α : Type} (n : Nat) (op : α → α → α) (init : α)
    (g : Fin n → α) (h : Nat → α) (heq : ∀ i : Fin n, g i = h i.val) :
    (List.ofFn g).foldl op init = (List.range n).foldl (fun acc i => op acc (h i)) init := by
  have hlist : List.ofFn g = (List.range n).map h := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact heq ⟨k, by simp at hk1; exact hk1⟩
  rw [hlist, List.foldl_map]

/-- **Fork-Join `ParSystem` to Sequential `List.foldl` / `Nat.fold` Bridge (`parReduce_forkJoin_bridge`)**:
if an `n`-thread `ParSystem` (`n > 0`) runs isolated workers whose extracted results equal
`workerChunkReduce n total M.op M.unit f i.val`, then ANY completing OS thread interleaving
`sched` reduces to the exact sequential `List.foldl` and `Nat.fold` over `[0, total)`. -/
theorem parReduce_forkJoin_bridge {n : Nat} (hn : 0 < n) {ro : Nat → Prop} {σ α : Type}
    (sys : ParSystem n ro σ) (M : CommMonoidOp α) (total : Nat) (f : Nat → α)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : ParSystem.Completes steps sched)
    (extract : Fin n → σ → Mem → α)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = workerChunkReduce n total M.op M.unit f i.val) :
    let final := sys.runSchedule (sys.initState initMem) sched
    (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem).foldl M.op M.unit =
      Nat.fold total (fun i _ acc => M.op acc (f i)) M.unit := by
  have heff : effectiveThreads n = n := by unfold effectiveThreads; omega
  have h1 := sys.forkJoin_lift_soundness hterm hcomp extract hExtLocal
    (fun g => (List.ofFn g).foldl M.op M.unit)
    (fun i => workerChunkReduce n total M.op M.unit f i.val)
    hSeqSound
  dsimp only at h1 ⊢
  rw [h1]
  rw [foldl_ofFn_eq_range n M.op M.unit _ (workerChunkReduce n total M.op M.unit f) (fun _ => rfl)]
  have hpar := parReduce_eq_natFold M n total f
  unfold parReduce parReduceAssoc at hpar
  rw [heff] at hpar
  exact hpar

end IxCC.Sys.Thread.Par
