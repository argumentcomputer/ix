/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP

/-!
# `IxNN.Softmax`: Batch-Invariant Deterministic `Softmax` (`detMaxF32` + `leftSplit`)

Pure-Lean bit-deterministic per-token-row `Softmax` built strictly over `IxFP`
(zero Mathlib, zero `Float32`, zero x86 `SSE.max`, zero `@[extern]`):

* **Pass 1 (`softmaxMaxF32`):** Maximum `m` via portable IEEE-754-2019 `IxFP.Spec.detMaxF32`
  (`detMaxWord32`, proved bit-identical to `detMaxF32` — NOT x86 `SSE.max`, closing Carbon
  `P0-3.1`!) in a canonical `leftSplit` binary reduction tree matching `B2M16` / `Sys.Thread.Model`.
* **Pass 2 (`softmaxExpsF32`, `softmaxDenomF32`):** Shifted exponentials
  `e_i = IxFP.Transcendental.expf (sub32v s_i m)` (proved `s_i - m ≤ 0` ⇒ zero overflow,
  zero NaN, `e_i ∈ [0, 2]`, and attaining index gives `e_j = 1.0f`) and canonical `leftSplit`
  denominator sum `Z = ∑ e_i` (proved `1.0f ≤ Z ≤ 2 * n`).
* **Pass 3 (`softmaxRowF32`):** Deterministic `div32v e_i Z` pinned identically across all
  batch sizes, chunkings, and thread counts.

Proves:
* `detMaxWord32_eq_detMaxF32`, `detMaxWord32_nanRel_congr`, `detMaxWord32_noSNaN`,
  `detMaxWord32_signed_zero_comm`: exact `P0-3.1` portable `detMaxF32` bridge.
* `softmax_batch_invariant`, `softmax_batch_chunk_invariant`,
  `softmax_batch_partition_invariant`: bit-identical `Array UInt32` and `Bits Format.binary32`
  across ANY batch size `B`, chunking, or multi-thread token partition.
* `softmax_shift_nonpos`: exact rational `s_i - m ≤ 0` (`Domains.softmax_shift_le_zero`) AND
  rounded `F32` `cmp32 (sub32v s_i m) 0 ≠ .gt`, `cmp32 (sub32v s_i m) 0x42B1_7218 ≠ .gt`.
* `softmax_denom_ge_one`: unconditional `1 ≤ Z ≤ 2 * n` and `cmp32 Z 0x3F80_0000 ≠ .lt`
  for ALL finite rows of length `1 ≤ n ≤ 2^24` (NO upper bound on logits required!).
* `softmax_finite_noNaN` & `softmaxBatch_finite_noNaN`: unconditional strict finiteness,
  `y_i ∈ [0, 2]`, non-NaN, non-Inf, and `noSNaN` for ALL finite rows (`1 ≤ n ≤ 2^24`).
-/

namespace IxNN
namespace Softmax

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Bridge

/-! ## Canonical `leftSplit` Binary Reduction Tree (`B2M16`-Aligned) -/

def largestPow2LtAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n => if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc

def leftSplitMid (n : Nat) : Nat := if n ≤ 2 then 1 else largestPow2LtAux n 1 n

private theorem leftSplitMid_spec_aux : ∀ (fuel acc n : Nat),
    0 < acc → acc < n → n ≤ acc * 2 ^ (fuel + 1) →
    (∃ k, largestPow2LtAux fuel acc n = acc * 2 ^ k) ∧
    largestPow2LtAux fuel acc n < n ∧ n ≤ 2 * largestPow2LtAux fuel acc n
  | 0, acc, n, _, hlt, hle => by
      simp only [largestPow2LtAux]; exact ⟨⟨0, by simp⟩, hlt, by simpa [Nat.mul_comm] using hle⟩
  | fuel + 1, acc, n, _, hlt, hle => by
      simp only [largestPow2LtAux]
      by_cases h2 : 2 * acc < n
      · simp only [h2, ↓reduceIte]
        have hle' : n ≤ (2 * acc) * 2 ^ (fuel + 1) := by
          have heq : acc * 2 ^ (fuel + 2) = (2 * acc) * 2 ^ (fuel + 1) := by
            rw [Nat.pow_succ (2 : Nat) (fuel + 1)]; simp [Nat.mul_assoc, Nat.mul_comm]
          exact Nat.le_trans hle (Nat.le_of_eq heq)
        obtain ⟨⟨k, hk⟩, hlt', hle''⟩ := leftSplitMid_spec_aux fuel (2 * acc) n (by omega) h2 hle'
        exact ⟨⟨k + 1, by rw [hk, Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]⟩, hlt', hle''⟩
      · simp only [h2, ↓reduceIte]; exact ⟨⟨0, by simp⟩, hlt, by omega⟩

theorem leftSplitMid_spec {n : Nat} (hn : 2 ≤ n) :
    (∃ k, leftSplitMid n = 2 ^ k) ∧ leftSplitMid n < n ∧ n ≤ 2 * leftSplitMid n := by
  unfold leftSplitMid
  by_cases h2 : n ≤ 2
  · simp only [h2, ↓reduceIte]; exact ⟨⟨0, rfl⟩, by omega, trivial⟩
  · simp only [h2, ↓reduceIte]
    have hlt_pow : ∀ m, m < 2 ^ m := fun m => by
      induction m with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
    have hpow : n ≤ 1 * 2 ^ (n + 1) := by
      rw [Nat.one_mul]; have := hlt_pow n
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : n ≤ n + 1); omega
    obtain ⟨⟨k, hk⟩, hlt, hle⟩ := leftSplitMid_spec_aux n 1 n (by decide) (by omega) hpow
    exact ⟨⟨k, by simpa using hk⟩, hlt, hle⟩

theorem leftSplitMid_pos (n : Nat) : 1 ≤ leftSplitMid n := by
  unfold leftSplitMid
  by_cases h2 : n ≤ 2
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    have haux : ∀ fuel acc, 1 ≤ acc → 1 ≤ largestPow2LtAux fuel acc n := fun fuel => by
      induction fuel with
      | zero => intro acc ha; exact ha
      | succ f ih =>
          intro acc ha; simp only [largestPow2LtAux]; split
          · exact ih (2 * acc) (by omega)
          · exact ha
    exact haux n 1 (by decide)

def leftSplitReduce {α : Type} (op : α → α → α) (zero : α) : Nat → List α → α
  | _, [] => zero | _, [x] => x | 0, x :: _ => x
  | fuel + 1, xs =>
      let mid := leftSplitMid xs.length
      op (leftSplitReduce op zero fuel (xs.take mid)) (leftSplitReduce op zero fuel (xs.drop mid))

def leftSplitFold {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  leftSplitReduce op zero xs.length xs

theorem leftSplitReduce_fuel_indep {α : Type} (op : α → α → α) (zero : α) :
    ∀ (f₁ f₂ : Nat) (xs : List α), xs.length ≤ f₁ → xs.length ≤ f₂ →
      leftSplitReduce op zero f₁ xs = leftSplitReduce op zero f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: b :: rest, h1, h2 => by
      simp only [leftSplitReduce]
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec (by simp : 2 ≤ (a :: b :: rest).length)
      have hmidPos := leftSplitMid_pos (a :: b :: rest).length
      have htLen := List.length_take_of_le (l := a :: b :: rest) (Nat.le_of_lt hmidLt)
      have hdLen : ((a :: b :: rest).drop (leftSplitMid (a :: b :: rest).length)).length =
          (a :: b :: rest).length - leftSplitMid (a :: b :: rest).length := List.length_drop
      rw [leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega),
          leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)]

@[simp] theorem leftSplitFold_nil {α : Type} (op : α → α → α) (zero : α) : leftSplitFold op zero [] = zero := rfl
@[simp] theorem leftSplitFold_singleton {α : Type} (op : α → α → α) (zero : α) (x : α) : leftSplitFold op zero [x] = x := rfl

theorem leftSplitFold_split {α : Type} (op : α → α → α) (zero : α) (xs : List α) (hlen : 2 ≤ xs.length) :
    let mid := leftSplitMid xs.length
    leftSplitFold op zero xs = op (leftSplitFold op zero (xs.take mid)) (leftSplitFold op zero (xs.drop mid)) := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
          have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
          have hmidPos := leftSplitMid_pos (a :: b :: rest').length
          unfold leftSplitFold; simp only [List.length_cons, leftSplitReduce]
          have hlenEq : rest'.length + 1 + 1 = (a :: b :: rest').length := rfl
          have h1 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
            ((a :: b :: rest').take (leftSplitMid (a :: b :: rest').length)).length _
            (by rw [List.length_take_of_le (by simp at hmidLt ⊢; omega)]; simp at hmidLt ⊢; omega) (Nat.le_refl _)
          have h2 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
            ((a :: b :: rest').drop (leftSplitMid (a :: b :: rest').length)).length _
            (by rw [List.length_drop]; simp at hmidPos ⊢; omega) (Nat.le_refl _)
          rw [hlenEq, h1, h2]

/-! ## Portable IEEE-754-2019 `detMaxF32` Word Kernel (`P0-3.1`) & `Softmax` Kernels -/

@[inline] def isNaNWord32 (u : UInt32) : Bool := (u &&& 0x7FFF_FFFF) > 0x7F80_0000

/-- Portable IEEE-754-2019 deterministic `maximum` on `UInt32` (`F32` bits),
proved bit-identical to `IxFP.Spec.detMaxF32` (NOT x86 `SSE.max` — closes Carbon `P0-3.1`). -/
def detMaxWord32 (a b : UInt32) : UInt32 :=
  if isNaNWord32 a || isNaNWord32 b then 0x7FC0_0000
  else match cmp32 a b with
    | .gt => a
    | .lt => b
    | .eq => if (a &&& 0x8000_0000) != 0 then b else a
    | .unordered => 0x7FC0_0000

@[inline] def extractRowF32 (xs : Array UInt32) (d b : Nat) : Array UInt32 := xs.extract (b * d) (b * d + d)
@[inline] def concatRowsF32 (rows : Array (Array UInt32)) : Array UInt32 := rows.foldl (· ++ ·) #[]

/-- Pass 1: Row maximum `m` via portable `detMaxWord32` (`detMaxF32`) in canonical `leftSplit` tree. -/
def softmaxMaxF32 (s : Array UInt32) : UInt32 := leftSplitFold detMaxWord32 0xFF80_0000 s.toList

/-- Pass 2a: Shifted exponentials `e_i = expf (sub32v s_i m)`. -/
def softmaxExpsF32 (s : Array UInt32) (m : UInt32) : Array UInt32 := s.map fun si => expf (sub32v si m)

/-- Pass 2b: Canonical `leftSplit` denominator sum `Z = ∑ e_i`. -/
def softmaxDenomF32 (exps : Array UInt32) : UInt32 := leftSplitFold add32v 0x0000_0000 exps.toList

/-- Canonical deterministic per-row `Softmax` (Pass 1 `detMaxF32` → Pass 2 shifted `expf` + `leftSplit` `Z` → Pass 3 `div32v e_i Z`). -/
def softmaxRowF32 (s : Array UInt32) : Array UInt32 :=
  if s.size == 0 then #[]
  else
    let m := softmaxMaxF32 s
    let exps := softmaxExpsF32 s m
    let z := softmaxDenomF32 exps
    exps.map fun e => div32v e z

@[simp] theorem softmaxRowF32_size (s : Array UInt32) : (softmaxRowF32 s).size = s.size := by
  unfold softmaxRowF32 softmaxExpsF32; split
  · rename_i h; have := beq_iff_eq.mp h; simp; omega
  · simp

/-- Strict per-token-row batch `Softmax` over `B` rows of length `d`. -/
def softmaxBatchF32 (xs : Array UInt32) (B d : Nat) : Array UInt32 :=
  concatRowsF32 (Array.ofFn (n := B) fun b => softmaxRowF32 (extractRowF32 xs d b.val))

/-- Arbitrary multi-thread / dynamic-batching token-partitioned `Softmax`. -/
def softmaxBatchPartitionedF32 (xs : Array UInt32) (d : Nat) : List Nat → Array UInt32
  | [] => #[]
  | b0 :: rest =>
      softmaxBatchF32 (xs.extract 0 (b0 * d)) b0 d ++
      softmaxBatchPartitionedF32 (xs.extract (b0 * d) xs.size) d rest

/-! ## `detMaxWord32` ↔ `IxFP.Spec.detMaxF32` Bridge (`P0-3.1`) -/

private theorem isNaNWord32_eq_isNaN (u : UInt32) : isNaNWord32 u = (fromBits32 u).isNaN := by
  unfold isNaNWord32 Bits.isNaN; rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmod : (u &&& 0x7FFF_FFFF).toNat = u.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and, show (0x7FFF_FFFF : UInt32).toNat = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hbe : (fromBits32 u).bexp = (u.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hfr : (fromBits32 u).frac = u.toNat % 2 ^ 23 := rfl
  have hsplit : u.toNat % 2 ^ 31 = ((u.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + u.toNat % 2 ^ 23 := by omega
  have hlt : u.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have hmax : Format.binary32.maxBExp = 255 := rfl
  have hgt_iff : ((u &&& 0x7FFF_FFFF) > 0x7F80_0000) ↔ ((fromBits32 u).bexp = 255 ∧ (fromBits32 u).frac ≠ 0) := by
    show (0x7F80_0000 < (u &&& 0x7FFF_FFFF)) ↔ _
    rw [UInt32.lt_iff_toNat_lt, hmod, show (0x7F80_0000 : UInt32).toNat = 255 * 2 ^ 23 by decide, hbe, hfr]; omega
  rw [hmax]; by_cases h : (u &&& 0x7FFF_FFFF) > 0x7F80_0000
  · obtain ⟨h1, h2⟩ := hgt_iff.mp h
    simp [h, h1, h2, Value.isNaN]
  · have hn : ¬((fromBits32 u).bexp = 255 ∧ (fromBits32 u).frac ≠ 0) := mt hgt_iff.mpr h
    rw [decide_eq_false h]; split
    · rename_i heq; split
      · rfl
      · rename_i hne; exact absurd ⟨heq, hne⟩ hn
    · rfl

private theorem signMask_cases (x : UInt32) :
    ((x &&& 0x8000_0000) = 0 ∧ (fromBits32 x).sign = false) ∨
    ((x &&& 0x8000_0000) = 0x8000_0000 ∧ (fromBits32 x).sign = true) := by
  have hsg : (fromBits32 x).sign = x.toBitVec.getLsbD 31 := IEEEFloat.Bits.sign_eq_getLsbD (fromBits32 x)
  have hmk : ∀ i : Fin 32, (0x8000_0000 : UInt32).toBitVec.getLsbD i.val = decide (i.val = 31) := by decide
  have hz : ∀ i : Fin 32, (0 : UInt32).toBitVec.getLsbD i.val = false := by decide
  cases hb : x.toBitVec.getLsbD 31
  · left; refine ⟨?_, by rw [hsg, hb]⟩
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hmk ⟨i, hi⟩, hz ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; rw [hb]; rfl
    · simp [h31]
  · right; refine ⟨?_, by rw [hsg, hb]⟩
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hmk ⟨i, hi⟩]
    by_cases h31 : i = 31
    · subst h31; rw [hb]; rfl
    · simp [h31]

private theorem signMask_bne_eq_sign (x : UInt32) : ((x &&& 0x8000_0000) != 0) = (fromBits32 x).sign := by
  rcases signMask_cases x with ⟨h0, hsg⟩ | ⟨h1, hsg⟩
  · simp [h0, hsg]
  · simp [h1, hsg]

/-- **Portable `detMaxF32` Exact Bit Equivalence (`P0-3.1`)**:
`detMaxWord32` computes the exact IEEE-754-2019 `IxFP.Spec.detMaxF32` bit-for-bit. -/
theorem detMaxWord32_eq_detMaxF32 (a b : UInt32) :
    fromBits32 (detMaxWord32 a b) = IxFP.Spec.detMaxF32 (fromBits32 a) (fromBits32 b) := by
  unfold detMaxWord32 IxFP.Spec.detMaxF32 IxFP.Spec.detMax
  have hq : fromBits32 0x7FC0_0000 = canonicalQNaN Format.binary32 := rfl
  have hc : cmp32 a b = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 a) (fromBits32 b) := by
    simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [isNaNWord32_eq_isNaN, isNaNWord32_eq_isNaN, hc, signMask_bne_eq_sign]
  split
  · exact hq
  · cases hc' : IEEEFloat.Spec.cmp Format.binary32 (fromBits32 a) (fromBits32 b)
    · rfl
    · simp only; split <;> rfl
    · rfl
    · exact hq

theorem detMaxWord32_nanRel_congr {a a' b b' : UInt32}
    (ha : NaNRel (fromBits32 a) (fromBits32 a')) (hb : NaNRel (fromBits32 b) (fromBits32 b')) :
    NaNRel (fromBits32 (detMaxWord32 a b)) (fromBits32 (detMaxWord32 a' b')) := by
  rw [detMaxWord32_eq_detMaxF32, detMaxWord32_eq_detMaxF32]; exact NaNRel.detMaxF32_congr ha hb

theorem detMaxWord32_noSNaN (a b : UInt32) : noSNaN (fromBits32 (detMaxWord32 a b)) := by
  rw [detMaxWord32_eq_detMaxF32]; exact NaNRel.detMax_noSNaN Format.binary32_wf _ _

theorem detMaxWord32_signed_zero_comm :
    detMaxWord32 0x8000_0000 0x0000_0000 = detMaxWord32 0x0000_0000 0x8000_0000 ∧
    detMaxWord32 0x8000_0000 0x0000_0000 = 0x0000_0000 := by decide

/-! ## Batch, Chunk, & Multi-Thread Partition Invariance Proofs -/

theorem extractRowF32_size {xs : Array UInt32} {B d b : Nat} (hsz : xs.size = B * d) (hb : b < B) :
    (extractRowF32 xs d b).size = d := by
  unfold extractRowF32; rw [Array.size_extract]
  have hle : b * d + d ≤ B * d := by calc b * d + d = (b + 1) * d := by rw [Nat.succ_mul]
                                       _ ≤ B * d := Nat.mul_le_mul_right d hb
  omega
theorem extractRowF32_self {row : Array UInt32} {d : Nat} (hsz : row.size = d) : extractRowF32 row d 0 = row := by
  unfold extractRowF32; simp only [Nat.zero_mul, Nat.zero_add, ← hsz]; apply Array.ext <;> simp
private theorem list_foldl_append_acc (rs : List (Array UInt32)) (acc : Array UInt32) :
    rs.foldl (· ++ ·) acc = acc ++ rs.foldl (· ++ ·) #[] := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rest ih => simp only [List.foldl_cons]; rw [ih (acc ++ r), ih (#[] ++ r), Array.empty_append, Array.append_assoc]
private theorem array_extract_append_left (a b : Array UInt32) : (a ++ b).extract 0 a.size = a :=
  Array.ext (by simp) fun i _ _ => by rw [Array.getElem_extract, Array.getElem_append_left (by omega)]; simp
private theorem array_extract_append_right (a b : Array UInt32) (lo hi : Nat) (hlo : a.size ≤ lo) (hhi : lo ≤ hi) :
    (a ++ b).extract lo hi = b.extract (lo - a.size) (hi - a.size) :=
  Array.ext (by simp only [Array.size_extract, Array.size_append]; omega) fun i _ _ => by
    rw [Array.getElem_extract, Array.getElem_extract, Array.getElem_append_right (by omega)]; congr 1; omega
private theorem list_foldl_append_extract (rs : List (Array UInt32)) (d b : Nat)
    (h : ∀ r ∈ rs, r.size = d) (hb : b < rs.length) : extractRowF32 (rs.foldl (· ++ ·) #[]) d b = rs[b] := by
  induction rs generalizing b with
  | nil => simp at hb
  | cons r rest ih =>
    simp only [List.foldl_cons]; rw [list_foldl_append_acc, Array.empty_append]
    have hr : r.size = d := h r (List.mem_cons_self ..)
    cases b with
    | zero => unfold extractRowF32; simp only [Nat.zero_mul, Nat.zero_add, ← hr]; exact array_extract_append_left r _
    | succ b' =>
      unfold extractRowF32
      rw [array_extract_append_right r _ ((b' + 1) * d) ((b' + 1) * d + d) (by rw [hr, Nat.succ_mul]; omega) (by omega),
          show (b' + 1) * d - r.size = b' * d by rw [hr, Nat.succ_mul]; omega,
          show (b' + 1) * d + d - r.size = b' * d + d by rw [hr, Nat.succ_mul]; omega]
      exact ih b' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp at hb; omega)
private theorem concatRowsF32_append (rows₁ rows₂ : Array (Array UInt32)) :
    concatRowsF32 (rows₁ ++ rows₂) = concatRowsF32 rows₁ ++ concatRowsF32 rows₂ := by
  unfold concatRowsF32
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_append, List.foldl_append, list_foldl_append_acc]
private theorem extractRowF32_concatRowsF32 (rows : Array (Array UInt32)) (d b : Nat)
    (h : ∀ k (hk : k < rows.size), rows[k].size = d) (hb : b < rows.size) : extractRowF32 (concatRowsF32 rows) d b = rows[b] := by
  unfold concatRowsF32; rw [← Array.foldl_toList]
  have hlist : ∀ r ∈ rows.toList, r.size = d := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr; exact h k (by simpa using hk)
  have hres := list_foldl_append_extract rows.toList d b hlist (by simpa using hb)
  rw [Array.getElem_toList] at hres; exact hres
private theorem ofFn_one {α : Type} (f : Fin 1 → α) : Array.ofFn f = #[f ⟨0, by decide⟩] :=
  Array.ext (by simp) fun i hi _ => by
    have : i = 0 := by simp at hi; omega
    subst this; simp
private theorem ofFn_add {α : Type} (n₁ n₂ : Nat) (f : Fin (n₁ + n₂) → α) :
    Array.ofFn f = Array.ofFn (fun i : Fin n₁ => f ⟨i.val, by omega⟩) ++
      Array.ofFn (fun j : Fin n₂ => f ⟨n₁ + j.val, by omega⟩) :=
  Array.ext (by simp) fun i hi1 _ => by
    simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]
    by_cases hlt : i < n₁
    · rw [Array.getElem_append_left (by simpa using hlt)]; simp
    · rw [Array.getElem_append_right (by simp; omega)]; simp only [Array.size_ofFn, Array.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega

theorem softmaxBatchF32_singleton (row : Array UInt32) (d : Nat) (hsz : row.size = d) :
    softmaxBatchF32 row 1 d = softmaxRowF32 row := by
  unfold softmaxBatchF32 concatRowsF32; rw [ofFn_one, extractRowF32_self hsz]; simp

/-- **Headline `Softmax` Batch-Invariance Theorem (`softmax_batch_invariant`)**:
extracting token `b < B` from ANY `B`-token batch gives bit-identical `Array UInt32` and
`Array (Bits Format.binary32)` to single-token `B = 1` execution. -/
theorem softmax_batch_invariant (xs : Array UInt32) (B d b : Nat) (hsz : xs.size = B * d) (hb : b < B) :
    extractRowF32 (softmaxBatchF32 xs B d) d b = softmaxBatchF32 (extractRowF32 xs d b) 1 d ∧
    extractRowF32 (softmaxBatchF32 xs B d) d b = softmaxRowF32 (extractRowF32 xs d b) ∧
    (extractRowF32 (softmaxBatchF32 xs B d) d b).map fromBits32 =
      (softmaxBatchF32 (extractRowF32 xs d b) 1 d).map fromBits32 := by
  have hall : ∀ k (hk : k < (Array.ofFn (n := B) fun idx => softmaxRowF32 (extractRowF32 xs d idx.val)).size),
      (Array.ofFn (n := B) fun idx => softmaxRowF32 (extractRowF32 xs d idx.val))[k].size = d := fun k hk => by
    simp only [Array.size_ofFn] at hk
    simp only [Array.getElem_ofFn, softmaxRowF32_size, extractRowF32_size hsz hk]
  have hex : extractRowF32 (softmaxBatchF32 xs B d) d b = softmaxRowF32 (extractRowF32 xs d b) := by
    unfold softmaxBatchF32; rw [extractRowF32_concatRowsF32 _ d b hall (by simpa using hb)]; simp
  have h1 : extractRowF32 (softmaxBatchF32 xs B d) d b = softmaxBatchF32 (extractRowF32 xs d b) 1 d := by
    rw [hex, softmaxBatchF32_singleton _ d (extractRowF32_size hsz hb)]
  exact ⟨h1, hex, congrArg (Array.map fromBits32) h1⟩

private theorem extractRowF32_append_left {xs₁ xs₂ : Array UInt32} {B₁ d b : Nat}
    (hsz1 : xs₁.size = B₁ * d) (hb : b < B₁) : extractRowF32 (xs₁ ++ xs₂) d b = extractRowF32 xs₁ d b := by
  unfold extractRowF32
  have hle : b * d + d ≤ xs₁.size := by rw [hsz1]; calc b * d + d = (b + 1) * d := by rw [Nat.succ_mul]
                                                        _ ≤ B₁ * d := Nat.mul_le_mul_right d hb
  exact Array.ext (by simp only [Array.size_extract, Array.size_append]; omega)
    fun i _ hi2 => by rw [Array.getElem_extract, Array.getElem_extract, Array.getElem_append_left (by simp at hi2; omega)]
private theorem extractRowF32_append_right {xs₁ xs₂ : Array UInt32} {B₁ d b : Nat} (hsz1 : xs₁.size = B₁ * d) :
    extractRowF32 (xs₁ ++ xs₂) d (B₁ + b) = extractRowF32 xs₂ d b := by
  unfold extractRowF32
  rw [array_extract_append_right xs₁ xs₂ ((B₁ + b) * d) ((B₁ + b) * d + d) (by rw [hsz1, Nat.add_mul]; omega) (by omega),
      show (B₁ + b) * d - xs₁.size = b * d by rw [hsz1, Nat.add_mul]; omega,
      show (B₁ + b) * d + d - xs₁.size = b * d + d by rw [hsz1, Nat.add_mul]; omega]

theorem softmax_batch_chunk_invariant (xs₁ xs₂ : Array UInt32) (B₁ B₂ d : Nat) (hsz1 : xs₁.size = B₁ * d) :
    softmaxBatchF32 (xs₁ ++ xs₂) (B₁ + B₂) d = softmaxBatchF32 xs₁ B₁ d ++ softmaxBatchF32 xs₂ B₂ d := by
  unfold softmaxBatchF32; rw [ofFn_add B₁ B₂, concatRowsF32_append]; congr 1
  · congr 1; exact Array.ext (by simp) fun i hi1 _ => by
      simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]; rw [extractRowF32_append_left hsz1 hi1]
  · congr 1; exact Array.ext (by simp) fun i _ _ => by
      simp only [Array.getElem_ofFn]; rw [extractRowF32_append_right hsz1]

private theorem array_extract_split (xs : Array UInt32) (k : Nat) (hk : k ≤ xs.size) :
    xs.extract 0 k ++ xs.extract k xs.size = xs :=
  Array.ext (by simp only [Array.size_append, Array.size_extract]; omega) fun i _ _ => by
    by_cases hlt : i < k
    · rw [Array.getElem_append_left (by simp only [Array.size_extract]; omega), Array.getElem_extract]; simp
    · rw [Array.getElem_append_right (by simp only [Array.size_extract]; omega), Array.getElem_extract]
      simp only [Array.size_extract]; congr 1; omega

theorem softmax_batch_partition_invariant (d : Nat) :
    ∀ (splits : List Nat) (xs : Array UInt32), xs.size = splits.sum * d →
      softmaxBatchPartitionedF32 xs d splits = softmaxBatchF32 xs splits.sum d
  | [], xs, _ => by unfold softmaxBatchPartitionedF32 softmaxBatchF32 concatRowsF32; simp
  | b0 :: rest, xs, hsz => by
      simp only [softmaxBatchPartitionedF32, List.sum_cons]
      rw [List.sum_cons, Nat.add_mul] at hsz
      have hle : b0 * d ≤ xs.size := by omega
      have hpSz : (xs.extract 0 (b0 * d)).size = b0 * d := by rw [Array.size_extract]; omega
      have hsSz : (xs.extract (b0 * d) xs.size).size = rest.sum * d := by rw [Array.size_extract]; omega
      rw [softmax_batch_partition_invariant d rest _ hsSz,
          ← softmax_batch_chunk_invariant _ _ b0 rest.sum d hpSz, array_extract_split xs (b0 * d) hle]

/-! ## Compact IEEE-754 `F32` Grid-Rounding & `expf` Non-Positive Bounds -/

abbrev f32Rat (u : UInt32) : Rat := (decode (fromBits32 u)).rat
abbrev f32Finite (u : UInt32) : Prop := (fromBits32 u).isFinite = true

private theorem rat_two_zpow_neg (n : Nat) : (2 : Rat) ^ (-(n : Int)) = ((2 ^ n : Nat) : Rat)⁻¹ := by
  have h : (2 : Rat) ^ (-(n : Int)) * ((2 ^ n : Nat) : Rat) = 1 := by
    rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add, show -(n : Int) + (n : Int) = 0 by omega]; rfl
  have hpos : (0 : Rat) < ((2 ^ n : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos n
  have := congrArg (· * ((2 ^ n : Nat) : Rat)⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.one_mul] at this; exact this
private theorem f32Rat_const_neg (u : UInt32) (s : Bool) (be m k : Nat) (q : Rat)
    (hd : decode (fromBits32 u) = .finite s be m) (hk : ((max be 1 : Nat) : Int) - (127 : Nat) - (23 : Nat) = -(k : Int))
    (hq : (if s then (-1 : Rat) else 1) * (((if be = 0 then m else 2 ^ 23 + m) : Nat) : Rat) * ((2 ^ k : Nat) : Rat)⁻¹ = q) :
    f32Rat u = q := by
  unfold f32Rat; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
  simp only [Option.getD_some, hfb, hbi, hk, rat_two_zpow_neg]; exact hq
private theorem le_maxFinite_of_le_pow127 {q : Rat} (h : q ≤ (2 : Rat) ^ (127 : Int)) : q ≤ Format.binary32.maxFiniteRat :=
  Rat.le_trans h (Grid.pow_emax_le_maxFiniteRat Format.binary32_wf)
private theorem nat_le_maxFinite (n : Nat) (h : n ≤ 2 ^ 127) : (n : Rat) ≤ Format.binary32.maxFiniteRat :=
  le_maxFinite_of_le_pow127 (by rw [show (2 : Rat) ^ (127 : Int) = ((2 ^ 127 : Nat) : Rat) by rw [RatPow.natCast_two_pow]; rfl]; exact_mod_cast h)
private theorem rat_abs_le_iff {x B : Rat} : x.abs ≤ B ↔ -B ≤ x ∧ x ≤ B := by unfold Rat.abs; split <;> constructor <;> intro h <;> grind
private theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs; by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [hx, hy, Rat.mul_nonneg hx hy]
  · have hxy : x * y ≤ 0 := by have := Rat.mul_nonneg hx (show 0 ≤ -y by grind); grind
    by_cases hz : x * y = 0 <;> simp [hx, hy, hz] <;> grind
  · have hxy : x * y ≤ 0 := by have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy; grind
    by_cases hz : x * y = 0 <;> simp [hx, hy, hz] <;> grind
  · have hxy : 0 ≤ x * y := by have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind
    simp [hx, hy, hxy]; grind
private theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]; have := rat_abs_le_iff.mp (Rat.le_refl (a := x.abs)); have := rat_abs_le_iff.mp (Rat.le_refl (a := y.abs)); grind
private theorem rat_mul_abs_le {x y Bx By : Rat} (hx : x.abs ≤ Bx) (hy : y.abs ≤ By) : (x * y).abs ≤ Bx * By := by
  rw [rat_abs_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx (Rat.abs_nonneg (x := y)))
    (Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans (Rat.abs_nonneg (x := x)) hx))
private theorem rat_div_abs_le_of_ge_one {x d : Rat} (hd : 1 ≤ d) : (x / d).abs ≤ x.abs := by
  have hinv_pos : 0 < d⁻¹ := Rat.inv_pos.mpr (by grind)
  have hinv : d⁻¹ ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hinv_pos)
    rw [Rat.one_mul, Rat.mul_inv_cancel d (by grind)] at h1; exact h1
  rw [Rat.div_def, rat_abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hinv_pos)]
  simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hinv (Rat.abs_nonneg (x := x))
private theorem onGrid_maxFinite : OnGrid Format.binary32 Format.binary32.maxFiniteRat :=
  Grid.onGrid_natMul Format.binary32_wf (by decide) (by decide)
private theorem onGrid_nat_pow2 (m : Nat) (Q : Int) (hm : m ≤ 2 ^ 24) (hQ : -149 ≤ Q) :
    OnGrid Format.binary32 ((m : Rat) * (2 : Rat) ^ Q) := Grid.onGrid_natMul Format.binary32_wf hm hQ
private theorem onGrid_nat (m : Nat) (hm : m ≤ 2 ^ 24) : OnGrid Format.binary32 (m : Rat) := by simpa using onGrid_nat_pow2 m 0 hm (by decide)
private theorem onGrid_dyadic (m k : Nat) (q : Rat) (hm : m ≤ 2 ^ 24) (hk : k ≤ 149)
    (hq : (m : Rat) * ((2 ^ k : Nat) : Rat)⁻¹ = q) : OnGrid Format.binary32 q := by
  have h := onGrid_nat_pow2 m (-(k : Int)) hm (by omega); rwa [rat_two_zpow_neg, hq] at h
private theorem rmag_le_of_onGrid {x B : Rat} {neg : Bool} (hx : 0 < x)
    (hB : OnGrid Format.binary32 B) (h : x ≤ B) : Grid.rmag Format.binary32 .nearestEven neg x ≤ B := by
  by_cases heq : x = B
  · subst heq; rw [Grid.rmag_of_onGrid Format.binary32_wf hx hB]; exact Rat.le_refl
  · rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := x) .nearestEven neg with hr | hr
    · rw [hr]; exact Rat.le_trans (Grid.lo_le hx) h
    · rw [hr]; exact Grid.hi_le Format.binary32_wf hx hB (by grind)
private theorem rmag_ge_of_onGrid {x A : Rat} {neg : Bool} (hx : 0 < x)
    (hA : OnGrid Format.binary32 A) (h : A ≤ x) : A ≤ Grid.rmag Format.binary32 .nearestEven neg x := by
  have hlo := Grid.le_lo Format.binary32_wf hx hA h
  have hle_hi : Grid.lo Format.binary32 x ≤ Grid.hi Format.binary32 x :=
    Rat.le_of_lt (by have := Grid.lo_le (f := Format.binary32) hx; have := Grid.lt_hi (f := Format.binary32) hx; grind)
  rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := x) .nearestEven neg with hr | hr <;>
    (rw [hr]; first | exact hlo | exact Rat.le_trans hlo hle_hi)
private theorem finite_f32_core (q : Rat) (zs : Bool) (hq : q.abs ≤ Format.binary32.maxFiniteRat) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ (q = 0 → (decode r).rat = 0) ∧
    (q ≠ 0 → (decode r).rat = Value.signRat (decide (q < 0)) * Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs) := by
  dsimp only [IEEEFloat.Spec.finite]
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]
    have hdec : decode (encode (Value.zero zs : Value Format.binary32)) = .finite zs 0 0 :=
      IEEEFloat.Spec.decode_zero Format.binary32_wf zs
    refine ⟨by unfold Bits.isFinite; rw [hdec]; rfl, ?_, fun h => absurd rfl h⟩
    intro _; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
  · simp only [hq0, ↓reduceIte]
    have hrmag := rmag_le_of_onGrid (neg := decide (q < 0)) (Grid.abs_pos_of_ne hq0) onGrid_maxFinite hq
    obtain ⟨be, m, h1, h2, h3, -⟩ := (Grid.round_cases Format.binary32_wf .nearestEven hq0).2 hrmag
    have hdec : decode (roundBits Format.binary32 .nearestEven q).1 = (round Format.binary32 .nearestEven q).1 := decode_encode (h1 ▸ h2)
    exact ⟨by unfold Bits.isFinite; rw [hdec, h1]; rfl, fun h => False.elim h, fun _ => by unfold Value.rat; rw [hdec, h3]; rfl⟩
private theorem finite_f32_abs_le {q : Rat} {zs : Bool} {B : Rat} (hB : OnGrid Format.binary32 B)
    (hBmax : B ≤ Format.binary32.maxFiniteRat) (hq : q.abs ≤ B) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ (decode r).rat.abs ≤ B := by
  obtain ⟨hfin, hz, hnz⟩ := finite_f32_core q zs (Rat.le_trans hq hBmax); refine ⟨hfin, ?_⟩
  by_cases hq0 : q = 0
  · rw [hz hq0, show (0 : Rat).abs = 0 by unfold Rat.abs; grind]; exact Rat.le_trans (Rat.abs_nonneg (x := q)) hq
  · rw [hnz hq0, Grid.abs_signRat_mul _ (Grid.rmag_nonneg _ _)]; exact rmag_le_of_onGrid (Grid.abs_pos_of_ne hq0) hB hq
private theorem finite_f32_nonneg {q : Rat} {zs : Bool} (hq0 : 0 ≤ q) (hq : q ≤ Format.binary32.maxFiniteRat) :
    0 ≤ (decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1).rat := by
  obtain ⟨_, hz, hnz⟩ := finite_f32_core q zs (by rw [Rat.abs_of_nonneg hq0]; exact hq)
  by_cases h0 : q = 0
  · rw [hz h0]; exact Rat.le_refl
  · rw [hnz h0]; simp only [show ¬(q < 0) by grind, decide_false, Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]; exact Grid.rmag_nonneg _ _
private theorem finite_f32_nonpos {q : Rat} {zs : Bool} (hq0 : q ≤ 0) (hq : q.abs ≤ Format.binary32.maxFiniteRat) :
    (decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1).rat ≤ 0 := by
  obtain ⟨_, hz, hnz⟩ := finite_f32_core q zs hq
  by_cases h0 : q = 0
  · rw [hz h0]; exact Rat.le_refl
  · rw [hnz h0]; simp only [show q < 0 by grind, decide_true, Value.signRat, ↓reduceIte]
    have := Grid.rmag_nonneg (f := Format.binary32) (x := q.abs) .nearestEven true; grind
private theorem finite_f32_ge_onGrid {q A : Rat} {zs : Bool} (hA : OnGrid Format.binary32 A) (hA0 : 0 ≤ A)
    (hAq : A ≤ q) (hq : q ≤ Format.binary32.maxFiniteRat) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ A ≤ (decode r).rat := by
  have hq0 := Rat.le_trans hA0 hAq
  obtain ⟨hfin, hz, hnz⟩ := finite_f32_core q zs (by rw [Rat.abs_of_nonneg hq0]; exact hq); refine ⟨hfin, ?_⟩
  by_cases h0 : q = 0
  · rw [hz h0]; grind
  · rw [hnz h0]; simp only [show ¬(q < 0) by grind, decide_false, Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    have ha := Grid.abs_pos_of_ne h0; rw [Rat.abs_of_nonneg hq0] at ha ⊢; exact rmag_ge_of_onGrid ha hA hAq
private theorem finite_f32_err (q : Rat) (zs : Bool) (hq : q.abs ≤ Format.binary32.maxFiniteRat) :
    ((decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1).rat - q).abs ≤
      q.abs * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) := by
  obtain ⟨_, hz, hnz⟩ := finite_f32_core q zs hq
  by_cases hq0 : q = 0
  · subst hq0; rw [hz rfl, show ((0 : Rat) - 0).abs = 0 by unfold Rat.abs; grind,
      show (0 : Rat).abs = 0 by unfold Rat.abs; grind, Rat.zero_mul, Rat.zero_add]; exact RatPow.two_zpow_nonneg _
  · rw [hnz hq0]; have ha := Grid.abs_pos_of_ne hq0
    have hdiff_eq : (Value.signRat (decide (q < 0)) * Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q).abs =
        (Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q.abs).abs := by
      have hs := Grid.signRat_mul_abs q
      have hf : Value.signRat (decide (q < 0)) * Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q =
          Value.signRat (decide (q < 0)) * (Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q.abs) := by
        conv => lhs; rhs; rw [← hs]
        grind
      rw [hf, rat_abs_mul]; cases decide (q < 0)
      · simp [Value.signRat, show (1 : Rat).abs = 1 by unfold Rat.abs; grind]
      · simp [Value.signRat, show (-1 : Rat).abs = 1 by unfold Rat.abs; grind]
    rw [hdiff_eq]
    have hcell : (Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q.abs).abs ≤
        (2 : Rat) ^ Grid.cellQ Format.binary32 q.abs := by
      have hlo := Grid.lo_le (f := Format.binary32) ha; have hhi := Grid.lt_hi (f := Format.binary32) ha
      have hsub := Grid.hi_sub_lo (f := Format.binary32) (x := q.abs); rw [rat_abs_le_iff]
      rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q.abs) .nearestEven (decide (q < 0)) with hr | hr <;> (rw [hr]; grind)
    have hstep : (2 : Rat) ^ Grid.cellQ Format.binary32 q.abs ≤ q.abs * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) := by
      by_cases he : Format.binary32.emin ≤ floorLog2 q.abs
      · have hqeq : Grid.cellQ Format.binary32 q.abs = floorLog2 q.abs - 23 := by unfold Grid.cellQ; rw [Grid.quantumExp_of_le he]; rfl
        rw [hqeq, show floorLog2 q.abs - 23 = floorLog2 q.abs + (-23 : Int) by omega, RatPow.two_zpow_add]
        have hmul := Rat.mul_le_mul_of_nonneg_right (floorLog2_spec ha).1 (RatPow.two_zpow_nonneg (-23 : Int))
        have hpos := RatPow.two_zpow_nonneg (-149 : Int); grind
      · have hqeq : Grid.cellQ Format.binary32 q.abs = -149 := by unfold Grid.cellQ; rw [Grid.quantumExp_of_lt (by omega)]; rfl
        rw [hqeq]; have hmul := Rat.mul_nonneg (Rat.abs_nonneg (x := q)) (RatPow.two_zpow_nonneg (-23 : Int)); grind
    exact Rat.le_trans hcell hstep

private theorem fromBits32_add32v (a b : UInt32) :
    fromBits32 (add32v a b) = (IEEEFloat.Spec.add x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  simpa [add32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (add32_eq_spec (fromBits32 a) (fromBits32 b))
private theorem fromBits32_sub32v (a b : UInt32) :
    fromBits32 (sub32v a b) = (IEEEFloat.Spec.sub x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  simpa [sub32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (sub32_eq_spec (fromBits32 a) (fromBits32 b))
private theorem fromBits32_mul32v (a b : UInt32) :
    fromBits32 (mul32v a b) = (IEEEFloat.Spec.mul x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  simpa [mul32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (mul32_eq_spec (fromBits32 a) (fromBits32 b))
private theorem fromBits32_div32v (a b : UInt32) :
    fromBits32 (div32v a b) = (IEEEFloat.Spec.div x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  simpa [div32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (div32_eq_spec (fromBits32 a) (fromBits32 b))
private theorem fromBits32_fma32v (x y z : UInt32) :
    fromBits32 (fma32v x y z) = (IEEEFloat.Spec.fma x86Policy Format.binary32 .nearestEven (fromBits32 x) (fromBits32 y) (fromBits32 z)).1 := by
  simpa [fma32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (fma32_eq_spec (fromBits32 x) (fromBits32 y) (fromBits32 z))
private theorem fromBits32_ofInt32 (n : Int) :
    fromBits32 (ofInt32 n).1 = (IEEEFloat.Spec.finite Format.binary32 .nearestEven n false).1 := by
  unfold ofInt32 constsF32
  have h := congrArg Prod.fst (X86Float.Fast.ofIntU_eq good_f32 .nearestEven n)
  rw [IEEEFloat.Ref.ofInt_eq_spec, X86Float.SSE.ofInt_eq_finite] at h
  rw [← h]; apply BitVec.eq_of_toNat_eq
  show (X86Float.Fast.ofIntU Format.binary32 (IEEEFloat.Fast.Consts.of Format.binary32) .nearestEven n).1.toUInt32.toNat = _
  rw [UInt64.toNat_toUInt32, BitVec.toNat_ofNat]; rfl

private theorem add32v_abs_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat a + f32Rat b).abs ≤ B) :
    f32Finite (add32v a b) ∧ (f32Rat (add32v a b)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite ha hb]; exact finite_f32_abs_le hBg hBm hbd
private theorem mul32v_abs_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat a * f32Rat b).abs ≤ B) :
    f32Finite (mul32v a b) ∧ (f32Rat (mul32v a b)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_abs_le hBg hBm hbd
private theorem fma32v_abs_le {x y z : UInt32} {B : Rat} (hx : f32Finite x) (hy : f32Finite y) (hz : f32Finite z)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat x * f32Rat y + f32Rat z).abs ≤ B) :
    f32Finite (fma32v x y z) ∧ (f32Rat (fma32v x y z)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_fma32v, X86Float.SSE.fma_finite hx hy hz]; exact finite_f32_abs_le hBg hBm hbd
private theorem add32v_nonneg {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnn : 0 ≤ f32Rat a + f32Rat b) (hm : f32Rat a + f32Rat b ≤ Format.binary32.maxFiniteRat) : 0 ≤ f32Rat (add32v a b) := by
  unfold f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite ha hb]; exact finite_f32_nonneg hnn hm
private theorem mul32v_nonneg {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnn : 0 ≤ f32Rat a * f32Rat b) (hm : f32Rat a * f32Rat b ≤ Format.binary32.maxFiniteRat) : 0 ≤ f32Rat (mul32v a b) := by
  unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_nonneg hnn hm
private theorem mul32v_nonpos {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnp : f32Rat a * f32Rat b ≤ 0) (hm : (f32Rat a * f32Rat b).abs ≤ Format.binary32.maxFiniteRat) : f32Rat (mul32v a b) ≤ 0 := by
  unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_nonpos hnp hm
private theorem fma32v_nonneg {x y z : UInt32} (hx : f32Finite x) (hy : f32Finite y) (hz : f32Finite z)
    (hnn : 0 ≤ f32Rat x * f32Rat y + f32Rat z) (hm : f32Rat x * f32Rat y + f32Rat z ≤ Format.binary32.maxFiniteRat) :
    0 ≤ f32Rat (fma32v x y z) := by
  unfold f32Rat; rw [fromBits32_fma32v, X86Float.SSE.fma_finite hx hy hz]; exact finite_f32_nonneg hnn hm
private theorem f32Rat_zero : f32Rat 0x0000_0000 = 0 := f32Rat_const_neg _ false 0 0 149 0 (by decide) (by decide) (by grind)
private theorem f32Rat_one : f32Rat 0x3F80_0000 = 1 := f32Rat_const_neg _ false 127 0 23 1 (by decide) (by decide) (by grind)
private theorem f32Rat_half : f32Rat 0x3F00_0000 = (1 : Rat) / 2 := f32Rat_const_neg _ false 126 0 24 _ (by decide) (by decide) (by grind)
private theorem f32Rat_negHalf : f32Rat 0xBF00_0000 = -(1 : Rat) / 2 := f32Rat_const_neg _ true 126 0 24 _ (by decide) (by decide) (by grind)
private theorem f32Finite_iff_bexp (u : UInt32) : f32Finite u ↔ (fromBits32 u).bexp < 255 := by
  unfold f32Finite Bits.isFinite; rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmax : Format.binary32.maxBExp = 255 := rfl; have hlt : (fromBits32 u).bexp < 256 := (fromBits32 u).bexp_lt
  rw [hmax]; split
  · split <;> simp [Value.isFinite] <;> omega
  · simp [Value.isFinite]; omega
private theorem f32_bexp_bound (u : UInt32) (B k : Nat) (q : Rat) (hB1 : 1 ≤ B) (hB : B < 255)
    (hbe : (fromBits32 u).bexp ≤ B) (hk : (B : Int) - 126 = -(k : Int)) (hq : ((2 ^ k : Nat) : Rat)⁻¹ ≤ q) :
    f32Finite u ∧ (f32Rat u).abs ≤ q := by
  have hfin : f32Finite u := (f32Finite_iff_bexp u).mpr (by omega)
  have hne : (fromBits32 u).bexp ≠ Format.binary32.maxBExp := by show _ ≠ 255; omega
  have hdec : decode (fromBits32 u) = .finite (fromBits32 u).sign (fromBits32 u).bexp (fromBits32 u).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]; simp [hne]
  refine ⟨hfin, Rat.le_trans ?_ hq⟩
  unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp; simp only [Option.getD_some]
  rw [Rat.mul_assoc, Grid.abs_signRat_mul _ (Grid.natMul_pow_nonneg _ _)]
  have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
  have hfr : (fromBits32 u).frac < 2 ^ 23 := (fromBits32 u).frac_lt
  have hsig : (if (fromBits32 u).bexp = 0 then (fromBits32 u).frac else 2 ^ Format.binary32.fracBits + (fromBits32 u).frac) ≤ 2 ^ 24 := by
    rw [hfb]; split <;> omega
  have hqE : ((max (fromBits32 u).bexp 1 : Nat) : Int) - Format.binary32.bias - Format.binary32.fracBits ≤ (B : Int) - 150 := by
    rw [hbi, hfb]; omega
  have h1 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hsig) (RatPow.two_zpow_nonneg _))
    (Rat.mul_le_mul_of_nonneg_left (RatPow.two_zpow_le_iff.mpr hqE) Rat.natCast_nonneg)
  rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add, show ((24 : Nat) : Int) + ((B : Int) - 150) = -(k : Int) by omega, rat_two_zpow_neg] at h1
  exact h1
private theorem cmp32_rat_spec {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b) :
    (cmp32 a b = .lt ↔ f32Rat a < f32Rat b) ∧ (cmp32 a b = .gt ↔ f32Rat b < f32Rat a) ∧
    (cmp32 a b = .eq ↔ f32Rat a = f32Rat b) := by
  have hspec : cmp32 a b = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 a) (fromBits32 b) := by
    simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [hspec]; unfold IEEEFloat.Spec.cmp f32Rat; unfold f32Finite Bits.isFinite at ha hb
  cases hda : decode (fromBits32 a) with
  | inf _ => simp [hda, Value.isFinite] at ha | nan _ _ => simp [hda, Value.isFinite] at ha
  | finite sa ba ma =>
    cases hdb : decode (fromBits32 b) with
    | inf _ => simp [hdb, Value.isFinite] at hb | nan _ _ => simp [hdb, Value.isFinite] at hb
    | finite sb bb mb =>
      simp only [Value.isNaN, Bool.false_or, Bool.false_eq_true, ↓reduceIte, show ¬((0 : Int) < 0) from by omega]
      by_cases hlt : (Value.finite sa ba ma : Value Format.binary32).rat < (Value.finite sb bb mb : Value Format.binary32).rat
      · simp [hlt, show ¬((Value.finite sb bb mb : Value Format.binary32).rat < (Value.finite sa ba ma : Value Format.binary32).rat) by grind,
          show (Value.finite sa ba ma : Value Format.binary32).rat ≠ (Value.finite sb bb mb : Value Format.binary32).rat by grind]
      · by_cases hgt : (Value.finite sb bb mb : Value Format.binary32).rat < (Value.finite sa ba ma : Value Format.binary32).rat
        · simp [hlt, hgt, show (Value.finite sa ba ma : Value Format.binary32).rat ≠ (Value.finite sb bb mb : Value Format.binary32).rat by grind]
        · simp only [hlt, hgt, ↓reduceIte]
          exact ⟨Iff.intro (fun h => nomatch h) False.elim,
            Iff.intro (fun h => nomatch h) False.elim,
            Iff.intro (fun _ => by grind) (fun _ => trivial)⟩

private theorem pow2f_nonpos_spec (k : Int) (hlo : -126 ≤ k) (hhi : k ≤ 0) :
    f32Finite (pow2f k) ∧ 0 ≤ f32Rat (pow2f k) ∧ f32Rat (pow2f k) ≤ 1 := by
  unfold pow2f; simp only [show ¬(k < -149) by omega, show ¬(k < -126) by omega, show ¬(k > 127) by omega, ↓reduceIte]
  let e : Nat := (k + 127).toNat
  have hw : (e.toUInt32 <<< 23 : UInt32).toNat = e * 2 ^ 23 := by
    rw [UInt32.toNat_shiftLeft, show e.toUInt32.toNat = e from Nat.mod_eq_of_lt (by omega),
        show (23 : UInt32).toNat % 32 = 23 by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hbe : (fromBits32 (e.toUInt32 <<< 23)).bexp = e := by
    show ((e.toUInt32 <<< 23).toNat / 2 ^ 23) % 2 ^ 8 = e; rw [hw, Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt (by omega)]
  have hfr : (fromBits32 (e.toUInt32 <<< 23)).frac = 0 := by show (e.toUInt32 <<< 23).toNat % 2 ^ 23 = 0; rw [hw, Nat.mul_mod_left]
  have hsg : (fromBits32 (e.toUInt32 <<< 23)).sign = false := by
    show (((e.toUInt32 <<< 23).toNat / 2 ^ 31) % 2 == 1) = false; rw [hw, Nat.div_eq_of_lt (by omega)]; rfl
  have hdec : decode (fromBits32 (e.toUInt32 <<< 23)) = .finite false e 0 := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbe, hfr, hsg]
    simp [show e ≠ Format.binary32.maxBExp by show e ≠ 255; omega]
  refine ⟨by unfold f32Finite Bits.isFinite; rw [hdec]; rfl, ?_, ?_⟩
  · unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]; exact Grid.natMul_pow_nonneg _ _
  · unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
    have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi, show e ≠ 0 by omega, show max e 1 = e by omega]
    show (((2 ^ 23 + 0 : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - (127 : Nat) - (23 : Nat))) ≤ 1
    rw [Nat.add_zero, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]
    exact RatPow.two_zpow_le_iff.mpr (by omega : ((23 : Nat) : Int) + ((e : Int) - (127 : Nat) - (23 : Nat)) ≤ 0)

private theorem ldexpf_nonpos_bounds {er : UInt32} {k : Int} (her : f32Finite er) (hlo : 0 ≤ f32Rat er)
    (hhi : f32Rat er ≤ 2) (hk : k ≤ 0) :
    f32Finite (ldexpf er k) ∧ 0 ≤ f32Rat (ldexpf er k) ∧ f32Rat (ldexpf er k) ≤ 2 := by
  have h2m := nat_le_maxFinite 2 (by decide)
  have hmul_u : ∀ {a b : UInt32}, f32Finite a → 0 ≤ f32Rat a → f32Rat a ≤ 2 → f32Finite b → 0 ≤ f32Rat b → f32Rat b ≤ 1 →
      f32Finite (mul32v a b) ∧ 0 ≤ f32Rat (mul32v a b) ∧ f32Rat (mul32v a b) ≤ 2 := by
    intro a b ha ha0 ha2 hb hb0 hb1
    have hp0 := Rat.mul_nonneg ha0 hb0
    have hp2 : f32Rat a * f32Rat b ≤ 2 := by have := Rat.mul_le_mul_of_nonneg_left hb1 ha0; rw [Rat.mul_one] at this; exact Rat.le_trans this ha2
    have ⟨hf, hba⟩ := mul32v_abs_le ha hb (onGrid_nat 2 (by decide)) h2m (by rw [Rat.abs_of_nonneg hp0]; exact hp2)
    have hnn := mul32v_nonneg ha hb hp0 (Rat.le_trans hp2 h2m)
    exact ⟨hf, hnn, by rw [Rat.abs_of_nonneg hnn] at hba; exact hba⟩
  dsimp only [ldexpf]; split
  · show f32Finite 0x0000_0000 ∧ 0 ≤ f32Rat 0x0000_0000 ∧ f32Rat 0x0000_0000 ≤ 2
    exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by rw [f32Rat_zero]; grind⟩
  · split
    · omega
    · split
      · have ⟨hp1f, hp10, hp11⟩ := pow2f_nonpos_spec (-126) (by omega) (by omega)
        have ⟨hp2f, hp20, hp21⟩ := pow2f_nonpos_spec (k + 126) (by omega) (by omega)
        have ⟨hx1f, hx10, hx12⟩ := hmul_u her hlo hhi hp1f hp10 hp11
        exact hmul_u hx1f hx10 hx12 hp2f hp20 hp21
      · have ⟨hpf, hp0, hp1⟩ := pow2f_nonpos_spec k (by omega) hk
        exact hmul_u her hlo hhi hpf hp0 hp1

private theorem rintfToInt_neg_bounds {y : UInt32} (hy : f32Finite y) (hlo : -151 ≤ f32Rat y) (hhi : f32Rat y ≤ 0) :
    let k := rintfToInt y;
    -152 ≤ k ∧ k ≤ 0 ∧ ((k : Rat) - f32Rat y).abs ≤ (5001 : Rat) / 10000 := by
  rcases signMask_cases y with ⟨_, hsf⟩ | ⟨hs1, _⟩
  · have hz : f32Rat y = 0 := by
      apply Classical.byContradiction; intro hne
      have hsg := IEEEFloat.Spec.sign_eq_of_rat_ne_zero hne; rw [hsf] at hsg; simp [show f32Rat y < 0 by grind] at hsg
    have hy0 : y = 0x0000_0000 := by
      have heq := IEEEFloat.Spec.eq_zero_of_isZero Format.binary32_wf (IEEEFloat.Spec.isZero_of_rat_eq_zero hy hz)
      rw [hsf, show IEEEFloat.Spec.zero Format.binary32 false = fromBits32 0x0000_0000 by decide] at heq
      rw [← toBits32_fromBits32 y, heq]; rfl
    subst hy0; dsimp only; rw [show rintfToInt 0x0000_0000 = 0 by decide, f32Rat_zero]
    exact ⟨by omega, by omega, by unfold Rat.abs; grind⟩
  · unfold rintfToInt; dsimp only
    rw [hs1, show (0x3F00_0000 ||| 0x8000_0000 : UInt32) = 0xBF00_0000 by decide]
    have hbf : f32Finite 0xBF00_0000 := by decide
    have h152m := nat_le_maxFinite 152 (by decide)
    have hsum_abs : (f32Rat y + f32Rat 0xBF00_0000).abs ≤ 152 := by rw [f32Rat_negHalf, rat_abs_le_iff]; grind
    have ⟨hsh_f, hsh_abs⟩ := add32v_abs_le hy hbf (onGrid_nat 152 (by decide)) h152m hsum_abs
    have hsh_err : (f32Rat (add32v y 0xBF00_0000) - (f32Rat y - 1 / 2)).abs ≤ (1 : Rat) / 10000 := by
      have he := finite_f32_err (f32Rat y + f32Rat 0xBF00_0000)
        (IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 y)) (decode (fromBits32 0xBF00_0000)))
        (Rat.le_trans hsum_abs h152m)
      have hr_eq : f32Rat (add32v y 0xBF00_0000) = (decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven (f32Rat y + f32Rat 0xBF00_0000)
          (IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 y)) (decode (fromBits32 0xBF00_0000)))).1).rat := by
        unfold f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite hy hbf]
      rw [hr_eq]; rw [f32Rat_negHalf] at he hsum_abs ⊢
      rw [show f32Rat y + -(1 : Rat) / 2 = f32Rat y - 1 / 2 by grind] at he hsum_abs
      have h2 : (152 : Rat) * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) ≤ (1 : Rat) / 10000 := by
        rw [show (-23 : Int) = -(23 : Nat) by rfl, show (-149 : Int) = -(149 : Nat) by rfl, rat_two_zpow_neg, rat_two_zpow_neg]; grind
      have h3 := Rat.mul_le_mul_of_nonneg_right hsum_abs (RatPow.two_zpow_nonneg (-23 : Int)); grind
    have hsh_lo := (rat_abs_le_iff.mp hsh_abs).1
    have hsh_neg : f32Rat (add32v y 0xBF00_0000) < 0 := by have := rat_abs_le_iff.mp hsh_err; grind
    have hsh_sgn : (fromBits32 (add32v y 0xBF00_0000)).sign = true := by
      rw [IEEEFloat.Spec.sign_eq_of_rat_ne_zero (by grind)]; exact decide_eq_true hsh_neg
    let t : Int := IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 (add32v y 0xBF00_0000)))
    have ht_eq : t = -((-f32Rat (add32v y 0xBF00_0000)).floor) := by
      show IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 (add32v y 0xBF00_0000))) = _
      unfold IEEEFloat.Spec.truncate
      have hds : (decode (fromBits32 (add32v y 0xBF00_0000))).sign = true := by rw [IEEEFloat.Ref.decode_sign]; exact hsh_sgn
      simp [hds, f32Rat]
    have ht_lo : -(152 : Int) ≤ t := by
      rw [ht_eq]; have : (-f32Rat (add32v y 0xBF00_0000)).floor ≤ 152 := by
        exact_mod_cast Rat.le_trans (Rat.floor_le _) (by grind : -f32Rat (add32v y 0xBF00_0000) ≤ (152 : Int))
      omega
    have ht_hi : t ≤ 0 := by rw [ht_eq]; have : (0 : Int) ≤ (-f32Rat (add32v y 0xBF00_0000)).floor := Rat.le_floor_iff.mpr (by grind); omega
    have htoInt : IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63 : Int)) (2 ^ 63 - 1) (fromBits32 (add32v y 0xBF00_0000)) = some t := by
      unfold IEEEFloat.Spec.toInt?; unfold f32Finite Bits.isFinite at hsh_f
      cases hd : decode (fromBits32 (add32v y 0xBF00_0000)) with
      | inf _ => simp [hd, Value.isFinite] at hsh_f | nan _ _ => simp [hd, Value.isFinite] at hsh_f
      | finite s be m =>
        dsimp only; rw [← hd]; split; · rfl
        · exact absurd (show -(2 ^ 63 : Int) ≤ t ∧ t ≤ 2 ^ 63 - 1 by omega) ‹_›
    have hcv := (toInt64Exact32_in_range (fromBits32 (add32v y 0xBF00_0000)) t htoInt).1
    rw [toBits32_fromBits32] at hcv; rw [hcv]
    have hbv : ((BitVec.ofInt 64 t).toNat.toUInt64).toBitVec = BitVec.ofInt 64 t := by
      apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt (BitVec.ofInt 64 t).isLt
    have hbt : (BitVec.ofInt 64 t).toInt = t := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      change (if t % (2 ^ 64 : Int) < ((2 ^ 64 + 1) / 2 : Int) then t % (2 ^ 64 : Int) else t % (2 ^ 64 : Int) - (2 ^ 64 : Int)) = t
      split <;> omega
    rw [hbv, hbt]; refine ⟨ht_lo, ht_hi, ?_⟩
    have hfl1 := Rat.floor_le (-f32Rat (add32v y 0xBF00_0000))
    have hfl2 := Rat.lt_floor_add_one (-f32Rat (add32v y 0xBF00_0000))
    rw [show (t : Rat) = -(((-f32Rat (add32v y 0xBF00_0000)).floor : Int) : Rat) by rw [ht_eq, Rat.intCast_neg], rat_abs_le_iff]
    have := rat_abs_le_iff.mp hsh_err; grind

theorem expf_nonpos_finite_bounds (x : UInt32) (hx : f32Finite x) (hle : f32Rat x ≤ 0) :
    f32Finite (expf x) ∧ 0 ≤ f32Rat (expf x) ∧ f32Rat (expf x) ≤ 2 := by
  dsimp only [expf]; split
  · exfalso; have hle' := UInt32.le_iff_toNat_le.mp (IxFP.Transcendental.Domains.expf_nonpos_not_qnan x hx)
    have hgt' := UInt32.lt_iff_toNat_lt.mp ‹_›; omega
  · split
    · show f32Finite 0x0000_0000 ∧ 0 ≤ f32Rat 0x0000_0000 ∧ f32Rat 0x0000_0000 ≤ 2
      exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by rw [f32Rat_zero]; grind⟩
    · split
      · rename_i _ hgt; exfalso
        have hle0 : cmp32 x 0x0000_0000 ≠ .gt := fun hg => by
          have := (cmp32_rat_spec hx (by decide)).2.1.mp hg; rw [f32Rat_zero] at this; grind
        exact IxFP.Transcendental.Domains.expf_nonpos_not_overflow x hle0 hx (beq_iff_eq.mp hgt)
      · rename_i hnotlo _
        have hlo_f : f32Finite 0xC2CF_F1B5 := by decide
        have hlo_r : f32Rat 0xC2CF_F1B5 = -(13627829 : Rat) / 131072 := f32Rat_const_neg _ true 133 5239221 17 _ (by decide) (by decide) (by grind)
        have hx_ge : -(104 : Rat) ≤ f32Rat x := by
          have := (mt (cmp32_rat_spec hx hlo_f).1.mpr) (fun h => hnotlo (beq_iff_eq.mpr h)); rw [hlo_r] at this; grind
        have hl2_f : f32Finite 0x3FB8_AA3B := by decide
        have hl2_r : f32Rat 0x3FB8_AA3B = (12102203 : Rat) / 8388608 := f32Rat_const_neg _ false 127 3713595 23 _ (by decide) (by decide) (by grind)
        have h151m := nat_le_maxFinite 151 (by decide)
        have hy_abs_ex : (f32Rat x * f32Rat 0x3FB8_AA3B).abs ≤ 151 := by rw [hl2_r, rat_abs_le_iff]; grind
        have ⟨hy_f, hy_abs⟩ := mul32v_abs_le hx hl2_f (onGrid_nat 151 (by decide)) h151m hy_abs_ex
        have hy_hi := mul32v_nonpos hx hl2_f (by rw [hl2_r]; grind) (Rat.le_trans hy_abs_ex h151m)
        have hy_lo := (rat_abs_le_iff.mp hy_abs).1
        have hy_err : (f32Rat (mul32v x 0x3FB8_AA3B) - f32Rat x * f32Rat 0x3FB8_AA3B).abs ≤ (1 : Rat) / 10000 := by
          have he := finite_f32_err (f32Rat x * f32Rat 0x3FB8_AA3B) ((fromBits32 x).sign != (fromBits32 0x3FB8_AA3B).sign) (Rat.le_trans hy_abs_ex h151m)
          have hreq : f32Rat (mul32v x 0x3FB8_AA3B) = (decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven (f32Rat x * f32Rat 0x3FB8_AA3B)
              ((fromBits32 x).sign != (fromBits32 0x3FB8_AA3B).sign)).1).rat := by
            unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite hx hl2_f]
          rw [hreq]
          have h1 : (151 : Rat) * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) ≤ (1 : Rat) / 10000 := by
            rw [show (-23 : Int) = -(23 : Nat) by rfl, show (-149 : Int) = -(149 : Nat) by rfl, rat_two_zpow_neg, rat_two_zpow_neg]; grind
          have h2 := Rat.mul_le_mul_of_nonneg_right hy_abs_ex (RatPow.two_zpow_nonneg (-23 : Int)); grind
        obtain ⟨hkf_lo, hkf_hi, hkf_err⟩ := rintfToInt_neg_bounds hy_f hy_lo hy_hi
        let kf := rintfToInt (mul32v x 0x3FB8_AA3B); let kBits := (ofInt32 kf).1
        have hkb_rep : Representable Format.binary32 (kf : Rat) :=
          representable_int_of_natAbs_le_two_pow Format.binary32_wf (by decide) (by show kf.natAbs ≤ 2 ^ 24; omega)
        have hkb_f : f32Finite kBits := by
          unfold f32Finite; show (fromBits32 (ofInt32 kf).1).isFinite = true
          rw [fromBits32_ofInt32]; exact (finite_f32_core _ false (hkb_rep.onGrid Format.binary32_wf).2).1
        have hkb_r : f32Rat kBits = (kf : Rat) := by
          unfold f32Rat; show (decode (fromBits32 (ofInt32 kf).1)).rat = (kf : Rat)
          rw [fromBits32_ofInt32]; unfold IEEEFloat.Spec.finite
          by_cases hk0 : (kf : Rat) = 0
          · rw [hk0]; simp only [↓reduceIte]
            have hdec : decode (encode (Value.zero false : Value Format.binary32)) = .finite false 0 0 :=
              IEEEFloat.Spec.decode_zero Format.binary32_wf false
            rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
          · simp only [hk0, ↓reduceIte]
            obtain ⟨_, _, h1, h2, -, -⟩ := round_of_representable Format.binary32_wf .nearestEven hkb_rep hk0
            show (decode (encode (round Format.binary32 .nearestEven (kf : Rat)).1)).rat = (kf : Rat)
            rw [decode_encode (h1 ▸ h2)]; unfold Value.rat; rw [round_toRat?_of_representable Format.binary32_wf .nearestEven hkb_rep]; rfl
        have hnhi_f : f32Finite 0xBF31_7200 := by decide
        have hnhi_r : f32Rat 0xBF31_7200 = -(11629056 : Rat) / 16777216 := f32Rat_const_neg _ true 126 3240448 24 _ (by decide) (by decide) (by grind)
        have hnlo_f : f32Finite 0xB5BF_BE8E := by decide
        have hnlo_r : f32Rat 0xB5BF_BE8E = -(12566158 : Rat) / 8796093022208 := f32Rat_const_neg _ true 107 4177550 43 _ (by decide) (by decide) (by grind)
        have h716g := onGrid_dyadic 7 4 ((7 : Rat) / 16) (by decide) (by decide) (by grind)
        have hhalfg := onGrid_dyadic 1 1 ((1 : Rat) / 2) (by decide) (by decide) (by grind)
        have hqtrg := onGrid_dyadic 1 2 ((1 : Rat) / 4) (by decide) (by decide) (by grind)
        have h34g := onGrid_dyadic 3 2 ((3 : Rat) / 4) (by decide) (by decide) (by grind)
        have h32g := onGrid_dyadic 3 1 ((3 : Rat) / 2) (by decide) (by decide) (by grind)
        have h2m := nat_le_maxFinite 2 (by decide)
        have ⟨hr1_f, hr1_b⟩ := fma32v_abs_le hkb_f hnhi_f hx h716g (Rat.le_trans (by grind) h2m) (by
          rw [hkb_r, hnhi_r]; rw [hl2_r] at hy_err
          have h1 := rat_abs_le_iff.mp hkf_err; have h2 := rat_abs_le_iff.mp hy_err; rw [rat_abs_le_iff]
          have hd : (kf : Rat) * (-(11629056 : Rat) / 16777216) + f32Rat x =
              f32Rat x * (1 + ((12102203 : Rat) / 8388608) * (-(11629056 : Rat) / 16777216)) +
              ((kf : Rat) - f32Rat x * ((12102203 : Rat) / 8388608)) * (-(11629056 : Rat) / 16777216) := by grind
          rw [hd]; grind)
        let r := fma32v kBits 0xB5BF_BE8E (fma32v kBits 0xBF31_7200 x)
        have ⟨hr_f, hr_b⟩ := fma32v_abs_le hkb_f hnlo_f hr1_f hhalfg (Rat.le_trans (by grind) h2m) (by
          rw [hkb_r, hnlo_r]
          have hkl : -(152 : Rat) ≤ (kf : Rat) := by have h := Rat.intCast_le_intCast.mpr hkf_lo; rwa [show ((-152 : Int) : Rat) = -(152 : Rat) by decide] at h
          have hkh : (kf : Rat) ≤ 0 := by exact_mod_cast hkf_hi
          have := rat_abs_le_iff.mp hr1_b; rw [rat_abs_le_iff]; grind)
        have ⟨hc7f, hc7r⟩ := f32_bexp_bound 0x3950_0D01 116 10 ((1 : Rat) / 1000) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc6f, hc6r⟩ := f32_bexp_bound 0x3AB6_0B61 118 8 ((1 : Rat) / 200) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc5f, hc5r⟩ := f32_bexp_bound 0x3C08_8889 120 6 ((1 : Rat) / 50) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc4f, hc4r⟩ := f32_bexp_bound 0x3D2A_AAAB 122 4 ((1 : Rat) / 16) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc3f, hc3r⟩ := f32_bexp_bound 0x3E2A_AAAB 124 2 ((1 : Rat) / 4) (by decide) (by decide) (by decide) (by decide) (by grind)
        have hc2f : f32Finite 0x3F00_0000 := by decide
        have h1f : f32Finite 0x3F80_0000 := by decide
        have ⟨hp1f, hp1b⟩ := fma32v_abs_le hr_f hc7f hc6f hqtrg (Rat.le_trans (by grind) h2m) (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hc7r; grind))
        have ⟨hp2f, hp2b⟩ := fma32v_abs_le hr_f hp1f hc5f hqtrg (Rat.le_trans (by grind) h2m) (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hp1b; grind))
        have ⟨hp3f, hp3b⟩ := fma32v_abs_le hr_f hp2f hc4f hqtrg (Rat.le_trans (by grind) h2m) (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hp2b; grind))
        have ⟨hp4f, hp4b⟩ := fma32v_abs_le hr_f hp3f hc3f hhalfg (Rat.le_trans (by grind) h2m) (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hp3b; grind))
        have hp5_ex := rat_mul_abs_le hr_b hp4b
        have ⟨hp5f, hp5b⟩ := fma32v_abs_le hr_f hp4f hc2f h34g (Rat.le_trans (by grind) h2m) (by rw [f32Rat_half, rat_abs_le_iff]; have := rat_abs_le_iff.mp hp5_ex; grind)
        have hp5nn := fma32v_nonneg hr_f hp4f hc2f (by rw [f32Rat_half]; have := rat_abs_le_iff.mp hp5_ex; grind) (Rat.le_trans (by rw [f32Rat_half]; have := rat_abs_le_iff.mp hp5_ex; grind) h2m)
        have ⟨hr2f, hr2b⟩ := mul32v_abs_le hr_f hr_f hqtrg (Rat.le_trans (by grind) h2m) (by have := rat_mul_abs_le hr_b hr_b; grind)
        have hr2nn := mul32v_nonneg hr_f hr_f
          (by by_cases h : 0 ≤ f32Rat r; · exact Rat.mul_nonneg h h
              · have := Rat.mul_nonneg (show 0 ≤ -f32Rat r by grind) (show 0 ≤ -f32Rat r by grind); grind)
          (Rat.le_trans (by have := rat_abs_le_iff.mp (rat_mul_abs_le hr_b hr_b); grind) h2m)
        have ⟨hs1f, hs1b⟩ := add32v_abs_le h1f hr_f h32g (Rat.le_trans (by grind) h2m) (by rw [f32Rat_one, rat_abs_le_iff]; have := rat_abs_le_iff.mp hr_b; grind)
        have hs1nn := add32v_nonneg h1f hr_f (by rw [f32Rat_one]; have := rat_abs_le_iff.mp hr_b; grind) (Rat.le_trans (by rw [f32Rat_one]; have := rat_abs_le_iff.mp hr_b; grind) h2m)
        have her_mul := rat_mul_abs_le hr2b hp5b
        have ⟨herf, herb⟩ := fma32v_abs_le hr2f hp5f hs1f (onGrid_nat 2 (by decide)) h2m (Rat.le_trans (rat_abs_add _ _) (by grind))
        have hernn := fma32v_nonneg hr2f hp5f hs1f (by have := Rat.mul_nonneg hr2nn hp5nn; grind)
          (Rat.le_trans (rat_abs_le_iff.mp (Rat.le_trans (rat_abs_add _ _) (by grind))).2 h2m)
        exact ldexpf_nonpos_bounds herf hernn (by rw [Rat.abs_of_nonneg hernn] at herb; exact herb) hkf_hi

/-! ## Headline Softmax Theorems: `softmax_shift_nonpos`, `softmax_denom_ge_one`, `softmax_finite_noNaN` -/

private theorem detMaxWord32_finite_spec {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b) :
    (detMaxWord32 a b = a ∨ detMaxWord32 a b = b) ∧
    f32Rat a ≤ f32Rat (detMaxWord32 a b) ∧ f32Rat b ≤ f32Rat (detMaxWord32 a b) := by
  have hna : isNaNWord32 a = false := by rw [isNaNWord32_eq_isNaN]; exact Bits.isNaN_eq_false_of_isFinite ha
  have hnb : isNaNWord32 b = false := by rw [isNaNWord32_eq_isNaN]; exact Bits.isNaN_eq_false_of_isFinite hb
  unfold detMaxWord32; simp only [hna, hnb, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have ⟨hlt, hgt, heq⟩ := cmp32_rat_spec ha hb
  cases hc : cmp32 a b with
  | gt => exact ⟨Or.inl rfl, Rat.le_refl, Rat.le_of_lt (hgt.mp hc)⟩
  | lt => exact ⟨Or.inr rfl, Rat.le_of_lt (hlt.mp hc), Rat.le_refl⟩
  | eq =>
      have hr := heq.mp hc
      dsimp only
      split
      · exact ⟨Or.inr rfl, by rw [hr]; exact Rat.le_refl, Rat.le_refl⟩
      · exact ⟨Or.inl rfl, Rat.le_refl, by rw [hr]; exact Rat.le_refl⟩
  | unordered =>
      exfalso
      by_cases h1 : f32Rat a < f32Rat b
      · have := hlt.mpr h1; rw [hc] at this; cases this
      · by_cases h2 : f32Rat b < f32Rat a
        · have := hgt.mpr h2; rw [hc] at this; cases this
        · have := heq.mpr (by grind); rw [hc] at this; cases this

private theorem leftSplitFold_detMax_spec :
    ∀ (n : Nat) (xs : List UInt32), xs.length ≤ n → 1 ≤ xs.length → (∀ u ∈ xs, f32Finite u) →
      leftSplitFold detMaxWord32 0xFF80_0000 xs ∈ xs ∧
      ∀ u ∈ xs, f32Rat u ≤ f32Rat (leftSplitFold detMaxWord32 0xFF80_0000 xs)
  | _, [], _, h1, _ => by simp at h1
  | _, [u], _, _, _ => ⟨List.mem_cons_self .., fun v hv => by simp at hv; subst hv; exact Rat.le_refl⟩
  | 0, _ :: _ :: _, hn, _, _ => by simp at hn
  | n + 1, a :: b :: rest, hn, _, hall => by
      let xs := a :: b :: rest
      have hxsLe : xs.length ≤ n + 1 := hn
      have h2 : 2 ≤ xs.length := by simp [xs]
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec h2
      have hmidPos := leftSplitMid_pos xs.length
      let m := leftSplitMid xs.length
      have htLen : (xs.take m).length = m := List.length_take_of_le (Nat.le_of_lt hmidLt)
      have hdLen : (xs.drop m).length = xs.length - m := List.length_drop
      have ⟨hLm, hLge⟩ := leftSplitFold_detMax_spec n (xs.take m) (by omega) (by omega) (fun u hu => hall u (List.mem_of_mem_take hu))
      have ⟨hRm, hRge⟩ := leftSplitFold_detMax_spec n (xs.drop m) (by omega) (by omega) (fun u hu => hall u (List.mem_of_mem_drop hu))
      have hLf : f32Finite (leftSplitFold detMaxWord32 0xFF80_0000 (xs.take m)) := hall _ (List.mem_of_mem_take hLm)
      have hRf : f32Finite (leftSplitFold detMaxWord32 0xFF80_0000 (xs.drop m)) := hall _ (List.mem_of_mem_drop hRm)
      have ⟨hor, hgeL, hgeR⟩ := detMaxWord32_finite_spec hLf hRf
      rw [leftSplitFold_split detMaxWord32 0xFF80_0000 xs h2]
      refine ⟨hor.elim (fun h => by rw [h]; exact List.mem_of_mem_take hLm) (fun h => by rw [h]; exact List.mem_of_mem_drop hRm), fun u hu => ?_⟩
      have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
      have hu' : u ∈ xs := hu
      rw [hsp, List.mem_append] at hu'
      rcases hu' with h1 | h2'
      · exact Rat.le_trans (hLge u h1) hgeL
      · exact Rat.le_trans (hRge u h2') hgeR

theorem softmaxMaxF32_attained_ge (s : Array UInt32) (hs1 : 1 ≤ s.size) (hfin : ∀ i (hi : i < s.size), f32Finite s[i]) :
    (∃ j : Nat, ∃ hj : j < s.size, s[j] = softmaxMaxF32 s) ∧
    f32Finite (softmaxMaxF32 s) ∧ ∀ i (hi : i < s.size), f32Rat s[i] ≤ f32Rat (softmaxMaxF32 s) := by
  unfold softmaxMaxF32
  have hall : ∀ u ∈ s.toList, f32Finite u := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu; exact hfin i (by simpa using hi)
  have ⟨hmem, hge⟩ := leftSplitFold_detMax_spec s.toList.length s.toList (Nat.le_refl _) (by simpa using hs1) hall
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨j, by simpa using hj, by simpa [Array.getElem_toList] using hjeq⟩, hall _ hmem, fun i hi => ?_⟩
  exact hge s[i] (by rw [← Array.getElem_toList (h := hi)]; exact List.getElem_mem _)

private theorem sub32v_nonpos_cases {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b) (hle : f32Rat a ≤ f32Rat b) :
    ((f32Finite (sub32v a b) ∧ f32Rat (sub32v a b) ≤ 0) ∨ sub32v a b = 0xFF80_0000) ∧
    cmp32 (sub32v a b) 0x0000_0000 ≠ .gt ∧ cmp32 (sub32v a b) 0x42B1_7218 ≠ .gt ∧
    (fromBits32 (sub32v a b)).isNaN = false := by
  have hdiff_np : f32Rat a - f32Rat b ≤ 0 := IxFP.Transcendental.Domains.softmax_shift_le_zero hle
  have hsub : fromBits32 (sub32v a b) = (IEEEFloat.Spec.finite Format.binary32 .nearestEven (f32Rat a - f32Rat b)
      (IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 a))
        (decode (IEEEFloat.Spec.neg Format.binary32 (fromBits32 b))))).1 := by
    rw [fromBits32_sub32v, X86Float.SSE.sub_finite ha hb]
  by_cases hq0 : f32Rat a - f32Rat b = 0
  · have h0 : (f32Rat a - f32Rat b).abs ≤ Format.binary32.maxFiniteRat := by
      rw [hq0]; unfold Rat.abs; exact nat_le_maxFinite 0 (by decide)
    have hf : f32Finite (sub32v a b) := by unfold f32Finite; rw [hsub]; exact (finite_f32_core _ _ h0).1
    have hnp : f32Rat (sub32v a b) ≤ 0 := by unfold f32Rat; rw [hsub]; exact finite_f32_nonpos hdiff_np h0
    have hle0 : cmp32 (sub32v a b) 0x0000_0000 ≠ .gt := fun hg => by
      have := (cmp32_rat_spec hf (by decide)).2.1.mp hg; rw [f32Rat_zero] at this; grind
    exact ⟨Or.inl ⟨hf, hnp⟩, hle0, IxFP.Transcendental.Domains.expf_nonpos_not_overflow _ hle0 hf,
      Bits.isNaN_eq_false_of_isFinite hf⟩
  · have hlt0 : f32Rat a - f32Rat b < 0 := by grind
    have hdecLt : decide (f32Rat a - f32Rat b < 0) = true := decide_eq_true hlt0
    by_cases hrmag : Grid.rmag Format.binary32 .nearestEven (decide (f32Rat a - f32Rat b < 0)) (f32Rat a - f32Rat b).abs ≤
        Format.binary32.maxFiniteRat
    · obtain ⟨be, m, h1, h2, h3, -⟩ := (Grid.round_cases Format.binary32_wf .nearestEven hq0).2 hrmag
      have hdec : decode (fromBits32 (sub32v a b)) = (round Format.binary32 .nearestEven (f32Rat a - f32Rat b)).1 := by
        rw [hsub]; unfold IEEEFloat.Spec.finite; simp only [hq0, ↓reduceIte]; exact decode_encode (h1 ▸ h2)
      have hf : f32Finite (sub32v a b) := by unfold f32Finite Bits.isFinite; rw [hdec, h1]; rfl
      have hnp : f32Rat (sub32v a b) ≤ 0 := by
        unfold f32Rat Value.rat; rw [hdec, h3, hdecLt]; simp only [Option.getD_some, Value.signRat, ↓reduceIte]
        have := Grid.rmag_nonneg (f := Format.binary32) (x := (f32Rat a - f32Rat b).abs) .nearestEven true; grind
      have hle0 : cmp32 (sub32v a b) 0x0000_0000 ≠ .gt := fun hg => by
        have := (cmp32_rat_spec hf (by decide)).2.1.mp hg; rw [f32Rat_zero] at this; grind
      exact ⟨Or.inl ⟨hf, hnp⟩, hle0, IxFP.Transcendental.Domains.expf_nonpos_not_overflow _ hle0 hf,
        Bits.isNaN_eq_false_of_isFinite hf⟩
    · have hgtMax : Format.binary32.maxFiniteRat <
          Grid.rmag Format.binary32 .nearestEven (decide (f32Rat a - f32Rat b < 0)) (f32Rat a - f32Rat b).abs := by grind
      have hinfEq : sub32v a b = 0xFF80_0000 := by
        have hbits : fromBits32 (sub32v a b) = fromBits32 0xFF80_0000 := by
          rw [hsub]; unfold IEEEFloat.Spec.finite; simp only [hq0, ↓reduceIte]
          change encode (round Format.binary32 .nearestEven (f32Rat a - f32Rat b)).1 = fromBits32 0xFF80_0000
          rw [(Grid.round_cases Format.binary32_wf .nearestEven hq0).1 hgtMax, hdecLt]; rfl
        rw [← toBits32_fromBits32 (sub32v a b), hbits]; rfl
      rw [hinfEq]; exact ⟨Or.inr rfl, by decide, by decide, by decide⟩

/-- **Headline Softmax Shift Non-Positivity Theorem (`softmax_shift_nonpos`)**:
for any finite row `s` (`1 ≤ s.size`), every shifted logit `s[i] - m` is non-positive both
rationally (`Domains.softmax_shift_le_zero`) and in IEEE-754 `F32` (`cmp32 ≠ .gt` against
`0.0f` and `expHiBound = 0x42B1_7218`), never overflowing `expf` and never producing NaN. -/
theorem softmax_shift_nonpos (s : Array UInt32) (hs1 : 1 ≤ s.size) (hfin : ∀ i (hi : i < s.size), f32Finite s[i])
    (i : Nat) (hi : i < s.size) :
    let m := softmaxMaxF32 s
    f32Rat s[i] - f32Rat m ≤ 0 ∧
    cmp32 (sub32v s[i] m) 0x0000_0000 ≠ .gt ∧
    cmp32 (sub32v s[i] m) 0x42B1_7218 ≠ .gt ∧
    (fromBits32 (sub32v s[i] m)).isNaN = false := by
  dsimp only
  have ⟨_, hmf, hge⟩ := softmaxMaxF32_attained_ge s hs1 hfin
  have ⟨_, h1, h2, h3⟩ := sub32v_nonpos_cases (hfin i hi) hmf (hge i hi)
  exact ⟨IxFP.Transcendental.Domains.softmax_shift_le_zero (hge i hi), h1, h2, h3⟩

private theorem sub32v_self_eq_zero {m : UInt32} (hm : f32Finite m) : sub32v m m = 0x0000_0000 := by
  have hbits : fromBits32 (sub32v m m) = fromBits32 0x0000_0000 := by
    rw [fromBits32_sub32v, X86Float.SSE.sub_finite hm hm]
    have hdiff : (decode (fromBits32 m)).rat - (decode (fromBits32 m)).rat = 0 := by grind
    rw [hdiff]; unfold IEEEFloat.Spec.finite; simp only [↓reduceIte]
    have hzs : IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven
        (decode (fromBits32 m)) (decode (IEEEFloat.Spec.neg Format.binary32 (fromBits32 m))) = false := by
      unfold IEEEFloat.Spec.sumZeroSign
      rw [IEEEFloat.Ref.decode_sign, IEEEFloat.Ref.decode_sign, IEEEFloat.Spec.sign_neg]
      cases (fromBits32 m).sign <;> simp
    rw [hzs]; rfl
  rw [← toBits32_fromBits32 (sub32v m m), hbits]; rfl

private theorem expf_shift_bounds {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b) (hle : f32Rat a ≤ f32Rat b) :
    f32Finite (expf (sub32v a b)) ∧ 0 ≤ f32Rat (expf (sub32v a b)) ∧ f32Rat (expf (sub32v a b)) ≤ 2 := by
  rcases (sub32v_nonpos_cases ha hb hle).1 with ⟨hf, hnp⟩ | hinf
  · exact expf_nonpos_finite_bounds _ hf hnp
  · rw [hinf, show expf 0xFF80_0000 = 0x0000_0000 by decide]
    exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by rw [f32Rat_zero]; grind⟩

private theorem leftSplitFold_denom_bounds :
    ∀ (n : Nat) (xs : List UInt32), xs.length ≤ n → xs.length ≤ 2 ^ 24 →
      (∀ u ∈ xs, f32Finite u ∧ 0 ≤ f32Rat u ∧ f32Rat u ≤ 2) →
      f32Finite (leftSplitFold add32v 0x0000_0000 xs) ∧
      0 ≤ f32Rat (leftSplitFold add32v 0x0000_0000 xs) ∧
      f32Rat (leftSplitFold add32v 0x0000_0000 xs) ≤ (xs.length : Rat) * 2 ∧
      ((∃ u ∈ xs, 1 ≤ f32Rat u) → 1 ≤ f32Rat (leftSplitFold add32v 0x0000_0000 xs))
  | _, [], _, _, _ => by
      simp only [leftSplitFold_nil]
      exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by simp [f32Rat_zero], fun ⟨_, h, _⟩ => by simp at h⟩
  | _, [u], _, _, hall => by
      have ⟨hf, h0, h2⟩ := hall u (List.mem_cons_self ..)
      refine ⟨hf, h0, by simpa using h2, fun ⟨v, hv, h1⟩ => by simp at hv; subst hv; exact h1⟩
  | 0, _ :: _ :: _, hn, _, _ => by simp at hn
  | n + 1, a :: b :: rest, hn, hmaxN, hall => by
      let xs := a :: b :: rest
      have hxsLe : xs.length ≤ n + 1 := hn
      have hxsMax : xs.length ≤ 2 ^ 24 := hmaxN
      have h2 : 2 ≤ xs.length := by simp [xs]
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec h2
      have hmidPos := leftSplitMid_pos xs.length
      let m := leftSplitMid xs.length
      have htLen : (xs.take m).length = m := List.length_take_of_le (Nat.le_of_lt hmidLt)
      have hdLen : (xs.drop m).length = xs.length - m := List.length_drop
      have ⟨hLf, hL0, hLb, hL1⟩ := leftSplitFold_denom_bounds n (xs.take m) (by omega) (by omega) (fun u hu => hall u (List.mem_of_mem_take hu))
      have ⟨hRf, hR0, hRb, hR1⟩ := leftSplitFold_denom_bounds n (xs.drop m) (by omega) (by omega) (fun u hu => hall u (List.mem_of_mem_drop hu))
      rw [leftSplitFold_split add32v 0x0000_0000 xs h2]
      have hBgrid : OnGrid Format.binary32 ((xs.length : Rat) * 2) := by
        simpa [show (2 : Rat) ^ (1 : Int) = 2 by decide] using onGrid_nat_pow2 xs.length 1 hxsMax (by decide)
      have hBmax : (xs.length : Rat) * 2 ≤ Format.binary32.maxFiniteRat := by
        have h1 : (xs.length : Rat) * 2 = ((xs.length * 2 : Nat) : Rat) := by rw [Rat.natCast_mul]; rfl
        rw [h1]; exact nat_le_maxFinite (xs.length * 2) (by omega)
      have hsumLe : f32Rat (leftSplitFold add32v 0x0000_0000 (xs.take m)) +
          f32Rat (leftSplitFold add32v 0x0000_0000 (xs.drop m)) ≤ (xs.length : Rat) * 2 := by
        have hlenAdd : ((xs.take m).length : Rat) + ((xs.drop m).length : Rat) = (xs.length : Rat) := by
          rw [← Rat.natCast_add, htLen, hdLen, Nat.add_sub_of_le (Nat.le_of_lt hmidLt)]
        grind
      have ⟨hSf, hSabs⟩ := add32v_abs_le hLf hRf hBgrid hBmax (by rw [Rat.abs_of_nonneg (by grind)]; exact hsumLe)
      have hS0 := add32v_nonneg hLf hRf (by grind) (Rat.le_trans hsumLe hBmax)
      rw [Rat.abs_of_nonneg hS0] at hSabs
      refine ⟨hSf, hS0, hSabs, fun ⟨u, hu, hu1⟩ => ?_⟩
      have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
      have hu' : u ∈ xs := hu
      rw [hsp, List.mem_append] at hu'
      have hsumGe1 : 1 ≤ f32Rat (leftSplitFold add32v 0x0000_0000 (xs.take m)) +
          f32Rat (leftSplitFold add32v 0x0000_0000 (xs.drop m)) := by
        rcases hu' with h1 | h2'
        · have := hL1 ⟨u, h1, hu1⟩; grind
        · have := hR1 ⟨u, h2', hu1⟩; grind
      unfold f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite hLf hRf]
      exact (finite_f32_ge_onGrid (onGrid_nat 1 (by decide)) (by decide) hsumGe1 (Rat.le_trans hsumLe hBmax)).2

/-- **Headline Softmax Denominator Lower-Bound Theorem (`softmax_denom_ge_one`)**:
for EVERY finite row `s` with `1 ≤ s.size ≤ 2^24` (NO upper bound on logits!), the canonical
`leftSplit` Softmax denominator `Z = ∑ expf(s_i - m)` is strictly finite and satisfies
`1 ≤ Z ≤ 2 * s.size` and `cmp32 Z 0x3F80_0000 ≠ .lt`. -/
theorem softmax_denom_ge_one (s : Array UInt32) (hs1 : 1 ≤ s.size) (hsMax : s.size ≤ 2 ^ 24)
    (hfin : ∀ i (hi : i < s.size), f32Finite s[i]) :
    let z := softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s))
    f32Finite z ∧ 1 ≤ f32Rat z ∧ f32Rat z ≤ (s.size : Rat) * 2 ∧ cmp32 z 0x3F80_0000 ≠ .lt := by
  dsimp only; unfold softmaxDenomF32 softmaxExpsF32
  have ⟨⟨j, hj, hjeq⟩, hmf, hge⟩ := softmaxMaxF32_attained_ge s hs1 hfin
  have hlen : (s.map fun si => expf (sub32v si (softmaxMaxF32 s))).toList.length = s.size := by simp
  have hall : ∀ u ∈ (s.map fun si => expf (sub32v si (softmaxMaxF32 s))).toList, f32Finite u ∧ 0 ≤ f32Rat u ∧ f32Rat u ≤ 2 := by
    intro u hu; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hi' : i < s.size := by simpa using hi
    simpa [Array.getElem_toList] using expf_shift_bounds (hfin i hi') hmf (hge i hi')
  have ⟨hzf, _, hzle, hz1⟩ := leftSplitFold_denom_bounds s.size _ (by omega) (by omega) hall
  have hex1 : ∃ u ∈ (s.map fun si => expf (sub32v si (softmaxMaxF32 s))).toList, 1 ≤ f32Rat u := by
    refine ⟨expf (sub32v s[j] (softmaxMaxF32 s)), ?_, ?_⟩
    · have hj' : j < (s.map fun si => expf (sub32v si (softmaxMaxF32 s))).toList.length := by simpa using hj
      have hmem := List.getElem_mem hj'; simpa [Array.getElem_toList] using hmem
    · rw [hjeq, sub32v_self_eq_zero hmf, show expf 0x0000_0000 = 0x3F80_0000 by decide, f32Rat_one]; exact Rat.le_refl
  have hge1 := hz1 hex1
  refine ⟨hzf, hge1, by simpa [hlen] using hzle, fun hlt => ?_⟩
  have := (cmp32_rat_spec hzf (by decide)).1.mp hlt; rw [f32Rat_one] at this; grind

/-- **Headline Softmax Finiteness & No-NaN Theorem (`softmax_finite_noNaN`)**:
for EVERY finite row `s` with `1 ≤ s.size ≤ 2^24` (NO upper magnitude bound on logits!),
every output coordinate `y_i = (softmaxRowF32 s)[i]` is strictly finite, lies in `[0, 2]`,
and satisfies `isNaN = false`, `isInf = false`, and `noSNaN`. -/
theorem softmax_finite_noNaN (s : Array UInt32) (hs1 : 1 ≤ s.size) (hsMax : s.size ≤ 2 ^ 24)
    (hfin : ∀ i (hi : i < s.size), f32Finite s[i]) :
    ∀ i (hi : i < (softmaxRowF32 s).size),
      f32Finite (softmaxRowF32 s)[i] ∧ 0 ≤ f32Rat (softmaxRowF32 s)[i] ∧ f32Rat (softmaxRowF32 s)[i] ≤ 2 ∧
      (fromBits32 (softmaxRowF32 s)[i]).isNaN = false ∧ (fromBits32 (softmaxRowF32 s)[i]).isInf = false ∧
      noSNaN (fromBits32 (softmaxRowF32 s)[i]) := by
  intro i hi; have hiS : i < s.size := by simpa [softmaxRowF32_size] using hi
  have ⟨_, hmf, hge⟩ := softmaxMaxF32_attained_ge s hs1 hfin
  have ⟨hzf, hz1, _, _⟩ := softmax_denom_ge_one s hs1 hsMax hfin
  have ⟨hef, he0, he2⟩ := expf_shift_bounds (hfin i hiS) hmf (hge i hiS)
  have hq0 : 0 ≤ f32Rat (expf (sub32v s[i] (softmaxMaxF32 s))) / f32Rat (softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s))) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg he0 (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have hq2 : (f32Rat (expf (sub32v s[i] (softmaxMaxF32 s))) / f32Rat (softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s)))).abs ≤ 2 :=
    Rat.le_trans (rat_div_abs_le_of_ge_one hz1) (by rw [Rat.abs_of_nonneg he0]; exact he2)
  have h2m := nat_le_maxFinite 2 (by decide)
  have ⟨hyf, hyabs⟩ : f32Finite (div32v (expf (sub32v s[i] (softmaxMaxF32 s))) (softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s)))) ∧
      (f32Rat (div32v (expf (sub32v s[i] (softmaxMaxF32 s))) (softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s))))).abs ≤ 2 := by
    unfold f32Finite f32Rat
    rw [fromBits32_div32v, X86Float.SSE.div_finite hef hzf (IEEEFloat.Spec.isZero_of_rat_ne_zero (by unfold f32Rat at hz1; grind))]
    exact finite_f32_abs_le (onGrid_nat 2 (by decide)) h2m hq2
  have hy0 : 0 ≤ f32Rat (div32v (expf (sub32v s[i] (softmaxMaxF32 s))) (softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s)))) := by
    unfold f32Rat
    rw [fromBits32_div32v, X86Float.SSE.div_finite hef hzf (IEEEFloat.Spec.isZero_of_rat_ne_zero (by unfold f32Rat at hz1; grind))]
    exact finite_f32_nonneg hq0 (Rat.le_trans (by rw [← Rat.abs_of_nonneg hq0]; exact hq2) h2m)
  rw [Rat.abs_of_nonneg hy0] at hyabs
  have hsz0 : (s.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hElem : (softmaxRowF32 s)[i] = div32v (expf (sub32v s[i] (softmaxMaxF32 s))) (softmaxDenomF32 (softmaxExpsF32 s (softmaxMaxF32 s))) := by
    unfold softmaxRowF32; simp only [hsz0, Bool.false_eq_true, ↓reduceIte, softmaxExpsF32, Array.getElem_map]
  rw [hElem]
  exact ⟨hyf, hy0, hyabs, Bits.isNaN_eq_false_of_isFinite hyf, Bits.isInf_eq_false_of_isFinite hyf,
    Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite hyf)⟩

end Softmax
end IxNN
