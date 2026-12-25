/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP

/-!
# `IxNN.RMSNorm`: Batch-Invariant Deterministic `RMSNorm` (`K_TILE = 16, C = 256`)

Pure-Lean bit-deterministic per-token-row `RMSNorm` over `IxFP` (zero Mathlib, zero `Float32`,
zero hardware `vrsqrt*`, zero implicit FMA contraction, zero dynamic feature-splitting):
* Canonical `K_TILE = 16, C = 256` sum-of-squares tree (`+0.0f` identity, skipped tail lanes,
  `leftSplit` chunk tree matching `Ix.Address.B2M16` / `Sys.Thread.Model`).
* Pure-Lean `IxFP.Transcendental.rsqrtf (meanSq + eps)` + explicit `mul32v (mul32v x invRms) w`.
* Proves `rmsnorm_batch_invariant`, `rmsnorm_batch_chunk_invariant`,
  `rmsnorm_batch_partition_invariant`, `rmsnorm_arg_ge_eps`, `rsqrtf_pos_finite_bounds`,
  `rmsnorm_finite_noNaN`, and `rmsnorm_finite_noNaN_std`.
-/

namespace IxNN
namespace RMSNorm

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Bridge

/-! ## Canonical Constants & `leftSplit` Reduction Tree (`B2M16`-Aligned) -/

def K_TILE : Nat := 16
def C : Nat := 256
def largestPow2LtAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n => if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc
def leftSplitMid (n : Nat) : Nat := if n ≤ 2 then 1 else largestPow2LtAux n 1 n
private theorem leftSplitMid_spec_aux : ∀ (fuel acc n : Nat),
    0 < acc → acc < n → n ≤ acc * 2 ^ (fuel + 1) →
    (∃ k, largestPow2LtAux fuel acc n = acc * 2 ^ k) ∧
    largestPow2LtAux fuel acc n < n ∧ n ≤ 2 * largestPow2LtAux fuel acc n
  | 0, acc, n, _, hlt, hle => by simp only [largestPow2LtAux]; exact ⟨⟨0, by simp⟩, hlt, by simpa [Nat.mul_comm] using hle⟩
  | fuel + 1, acc, n, _, hlt, hle => by
      simp only [largestPow2LtAux]
      by_cases h2 : 2 * acc < n
      · simp only [h2, ↓reduceIte]
        have hle' : n ≤ (2 * acc) * 2 ^ (fuel + 1) := Nat.le_trans hle (Nat.le_of_eq (by rw [Nat.pow_succ (2 : Nat) (fuel + 1)]; simp [Nat.mul_assoc, Nat.mul_comm]))
        obtain ⟨⟨k, hk⟩, hlt', hle''⟩ := leftSplitMid_spec_aux fuel (2 * acc) n (by omega) h2 hle'
        exact ⟨⟨k + 1, by rw [hk, Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]⟩, hlt', hle''⟩
      · simp only [h2, ↓reduceIte]; exact ⟨⟨0, by simp⟩, hlt, by omega⟩
theorem leftSplitMid_spec {n : Nat} (hn : 2 ≤ n) :
    (∃ k, leftSplitMid n = 2 ^ k) ∧ leftSplitMid n < n ∧ n ≤ 2 * leftSplitMid n := by
  unfold leftSplitMid; by_cases h2 : n ≤ 2
  · simp only [h2, ↓reduceIte]; exact ⟨⟨0, rfl⟩, by omega, trivial⟩
  · simp only [h2, ↓reduceIte]
    have hlt_pow : ∀ m, m < 2 ^ m := fun m => by induction m with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
    have hpow : n ≤ 1 * 2 ^ (n + 1) := by
      rw [Nat.one_mul]; have := hlt_pow n; have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : n ≤ n + 1); omega
    obtain ⟨⟨k, hk⟩, hlt, hle⟩ := leftSplitMid_spec_aux n 1 n (by decide) (by omega) hpow
    exact ⟨⟨k, by simpa using hk⟩, hlt, hle⟩
theorem leftSplitMid_pos (n : Nat) : 1 ≤ leftSplitMid n := by
  unfold leftSplitMid; by_cases h2 : n ≤ 2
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
  | fuel + 1, xs => let mid := leftSplitMid xs.length; op (leftSplitReduce op zero fuel (xs.take mid)) (leftSplitReduce op zero fuel (xs.drop mid))
def leftSplitFold {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α := leftSplitReduce op zero xs.length xs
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
      rw [leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega), leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)]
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
          have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen; have hmidPos := leftSplitMid_pos (a :: b :: rest').length
          unfold leftSplitFold; simp only [List.length_cons, leftSplitReduce]
          have hlenEq : rest'.length + 1 + 1 = (a :: b :: rest').length := rfl
          have h1 := leftSplitReduce_fuel_indep op zero (rest'.length + 1) ((a :: b :: rest').take (leftSplitMid (a :: b :: rest').length)).length _
            (by rw [List.length_take_of_le (by simp at hmidLt ⊢; omega)]; simp at hmidLt ⊢; omega) (Nat.le_refl _)
          have h2 := leftSplitReduce_fuel_indep op zero (rest'.length + 1) ((a :: b :: rest').drop (leftSplitMid (a :: b :: rest').length)).length _
            (by rw [List.length_drop]; simp at hmidPos ⊢; omega) (Nat.le_refl _)
          rw [hlenEq, h1, h2]

/-! ## Canonical `K_TILE = 16, C = 256` `RMSNorm` Kernel Definitions -/

@[inline] def extractRowF32 (xs : Array UInt32) (d b : Nat) : Array UInt32 := xs.extract (b * d) (b * d + d)
@[inline] def concatRowsF32 (rows : Array (Array UInt32)) : Array UInt32 := rows.foldl (· ++ ·) #[]
def laneCount (n lane : Nat) : Nat := if lane < n then (n - 1 - lane) / K_TILE + 1 else 0
def sumSqLaneAux (chunk : Array UInt32) (lane : Nat) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | k + 1, acc =>
      let prev := sumSqLaneAux chunk lane k acc; let idx := lane + k * K_TILE
      if h : idx < chunk.size then add32v prev (mul32v chunk[idx] chunk[idx]) else prev
def sumSqLaneF32 (chunk : Array UInt32) (lane : Nat) : UInt32 := sumSqLaneAux chunk lane (laneCount chunk.size lane) 0x0000_0000
def sumSqChunkKTile16F32 (chunk : Array UInt32) : UInt32 :=
  leftSplitFold add32v 0x0000_0000 ((List.range (min K_TILE chunk.size)).map (sumSqLaneF32 chunk))
def chunkArrayF32 (xs : Array UInt32) (chunkSize : Nat) : List (Array UInt32) :=
  if chunkSize == 0 then []
  else (List.range ((xs.size + chunkSize - 1) / chunkSize)).map fun c =>
    xs.extract (c * chunkSize) (min xs.size ((c + 1) * chunkSize))
def sumSqKTile16C256F32 (x : Array UInt32) : UInt32 :=
  leftSplitFold add32v 0x0000_0000 ((chunkArrayF32 x C).map sumSqChunkKTile16F32)
def rmsnormArgF32 (x : Array UInt32) (eps : UInt32) : UInt32 :=
  add32v (div32v (sumSqKTile16C256F32 x) (ofInt32 x.size).1) eps
def rmsnormRowF32 (x weight : Array UInt32) (eps : UInt32) : Array UInt32 :=
  let d := min x.size weight.size
  if d == 0 then #[]
  else
    let xRow := if x.size == d then x else x.extract 0 d
    let invRms := rsqrtf (rmsnormArgF32 xRow eps)
    Array.ofFn (n := d) fun i => mul32v (mul32v x[i.val] invRms) weight[i.val]
@[simp] theorem rmsnormRowF32_size (x weight : Array UInt32) (eps : UInt32) :
    (rmsnormRowF32 x weight eps).size = min x.size weight.size := by
  unfold rmsnormRowF32; dsimp only; split
  · rename_i h; have := beq_iff_eq.mp h; simp; omega
  · simp
def rmsnormBatchF32 (xs weight : Array UInt32) (eps : UInt32) (B d : Nat) : Array UInt32 :=
  concatRowsF32 (Array.ofFn (n := B) fun b => rmsnormRowF32 (extractRowF32 xs d b.val) weight eps)
def rmsnormBatchPartitionedF32 (xs weight : Array UInt32) (eps : UInt32) (d : Nat) : List Nat → Array UInt32
  | [] => #[]
  | b0 :: rest =>
      rmsnormBatchF32 (xs.extract 0 (b0 * d)) weight eps b0 d ++
      rmsnormBatchPartitionedF32 (xs.extract (b0 * d) xs.size) weight eps d rest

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
  Array.ext (by simp) fun i hi _ => by have h0 : i = 0 := by simp at hi; omega
                                       subst h0; simp
private theorem ofFn_add {α : Type} (n₁ n₂ : Nat) (f : Fin (n₁ + n₂) → α) :
    Array.ofFn f = Array.ofFn (fun i : Fin n₁ => f ⟨i.val, by omega⟩) ++ Array.ofFn (fun j : Fin n₂ => f ⟨n₁ + j.val, by omega⟩) :=
  Array.ext (by simp) fun i hi1 _ => by
    simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]
    by_cases hlt : i < n₁
    · rw [Array.getElem_append_left (by simpa using hlt)]; simp
    · rw [Array.getElem_append_right (by simp; omega)]; simp only [Array.size_ofFn, Array.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega
theorem rmsnormBatchF32_singleton (row weight : Array UInt32) (eps : UInt32) (d : Nat) (hsz : row.size = d) :
    rmsnormBatchF32 row weight eps 1 d = rmsnormRowF32 row weight eps := by
  unfold rmsnormBatchF32 concatRowsF32; rw [ofFn_one, extractRowF32_self hsz]; simp
/-- **Headline `RMSNorm` Batch-Invariance Theorem (`rmsnorm_batch_invariant`)**. -/
theorem rmsnorm_batch_invariant (xs weight : Array UInt32) (eps : UInt32) (B d b : Nat)
    (hszX : xs.size = B * d) (hszW : weight.size = d) (hb : b < B) :
    extractRowF32 (rmsnormBatchF32 xs weight eps B d) d b = rmsnormBatchF32 (extractRowF32 xs d b) weight eps 1 d ∧
    extractRowF32 (rmsnormBatchF32 xs weight eps B d) d b = rmsnormRowF32 (extractRowF32 xs d b) weight eps ∧
    (extractRowF32 (rmsnormBatchF32 xs weight eps B d) d b).map fromBits32 = (rmsnormBatchF32 (extractRowF32 xs d b) weight eps 1 d).map fromBits32 := by
  have hall : ∀ k (hk : k < (Array.ofFn (n := B) fun idx => rmsnormRowF32 (extractRowF32 xs d idx.val) weight eps).size),
      (Array.ofFn (n := B) fun idx => rmsnormRowF32 (extractRowF32 xs d idx.val) weight eps)[k].size = d := fun k hk => by
    simp only [Array.size_ofFn] at hk; simp only [Array.getElem_ofFn, rmsnormRowF32_size, extractRowF32_size hszX hk, hszW, Nat.min_self]
  have hex : extractRowF32 (rmsnormBatchF32 xs weight eps B d) d b = rmsnormRowF32 (extractRowF32 xs d b) weight eps := by
    unfold rmsnormBatchF32; rw [extractRowF32_concatRowsF32 _ d b hall (by simpa using hb)]; simp
  have h1 : extractRowF32 (rmsnormBatchF32 xs weight eps B d) d b = rmsnormBatchF32 (extractRowF32 xs d b) weight eps 1 d := by
    rw [hex, rmsnormBatchF32_singleton _ _ _ d (extractRowF32_size hszX hb)]
  exact ⟨h1, hex, congrArg (Array.map fromBits32) h1⟩
private theorem extractRowF32_append_left {xs₁ xs₂ : Array UInt32} {B₁ d b : Nat} (hsz1 : xs₁.size = B₁ * d) (hb : b < B₁) :
    extractRowF32 (xs₁ ++ xs₂) d b = extractRowF32 xs₁ d b := by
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
theorem rmsnorm_batch_chunk_invariant (xs₁ xs₂ weight : Array UInt32) (eps : UInt32) (B₁ B₂ d : Nat) (hsz1 : xs₁.size = B₁ * d) :
    rmsnormBatchF32 (xs₁ ++ xs₂) weight eps (B₁ + B₂) d = rmsnormBatchF32 xs₁ weight eps B₁ d ++ rmsnormBatchF32 xs₂ weight eps B₂ d := by
  unfold rmsnormBatchF32; rw [ofFn_add B₁ B₂, concatRowsF32_append]; congr 1
  · congr 1; exact Array.ext (by simp) fun i hi1 _ => by simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]; rw [extractRowF32_append_left hsz1 hi1]
  · congr 1; exact Array.ext (by simp) fun i _ _ => by simp only [Array.getElem_ofFn]; rw [extractRowF32_append_right hsz1]
private theorem array_extract_split (xs : Array UInt32) (k : Nat) (hk : k ≤ xs.size) : xs.extract 0 k ++ xs.extract k xs.size = xs :=
  Array.ext (by simp only [Array.size_append, Array.size_extract]; omega) fun i _ _ => by
    by_cases hlt : i < k
    · rw [Array.getElem_append_left (by simp only [Array.size_extract]; omega), Array.getElem_extract]; simp
    · rw [Array.getElem_append_right (by simp only [Array.size_extract]; omega), Array.getElem_extract]; simp only [Array.size_extract]; congr 1; omega
theorem rmsnorm_batch_partition_invariant (weight : Array UInt32) (eps : UInt32) (d : Nat) :
    ∀ (splits : List Nat) (xs : Array UInt32), xs.size = splits.sum * d →
      rmsnormBatchPartitionedF32 xs weight eps d splits = rmsnormBatchF32 xs weight eps splits.sum d
  | [], xs, _ => by unfold rmsnormBatchPartitionedF32 rmsnormBatchF32 concatRowsF32; simp
  | b0 :: rest, xs, hsz => by
      simp only [rmsnormBatchPartitionedF32, List.sum_cons]; rw [List.sum_cons, Nat.add_mul] at hsz
      have hle : b0 * d ≤ xs.size := by omega
      have hpSz : (xs.extract 0 (b0 * d)).size = b0 * d := by rw [Array.size_extract]; omega
      have hsSz : (xs.extract (b0 * d) xs.size).size = rest.sum * d := by rw [Array.size_extract]; omega
      rw [rmsnorm_batch_partition_invariant weight eps d rest _ hsSz, ← rmsnorm_batch_chunk_invariant _ _ weight eps b0 rest.sum d hpSz, array_extract_split xs (b0 * d) hle]

/-! ## Compact IEEE-754 `F32` Grid-Rounding & Relative-Error Toolkit -/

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
private theorem rat_mul_abs_le {x y Bx By : Rat} (hx : x.abs ≤ Bx) (hy : y.abs ≤ By) : (x * y).abs ≤ Bx * By := by
  rw [rat_abs_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx (Rat.abs_nonneg (x := y)))
    (Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans (Rat.abs_nonneg (x := x)) hx))
private theorem rat_mul_sq_bounds {a a1 a2 b b1 b2 : Rat} (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (hal : a1 ≤ a) (hah : a ≤ a2) (hbl : b1 ≤ b) (hbh : b ≤ b2) :
    a1 * (b1 * b1) ≤ a * (b * b) ∧ a * (b * b) ≤ a2 * (b2 * b2) := by
  have ha0 : 0 ≤ a := by grind
  have hb0 : 0 ≤ b := by grind
  have hb20 : 0 ≤ b2 := by grind
  have hsqL := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hbl hb1) (Rat.mul_le_mul_of_nonneg_left hbl hb0)
  have hsqH := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hbh hb0) (Rat.mul_le_mul_of_nonneg_left hbh hb20)
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hal (Rat.mul_nonneg hb1 hb1)) (Rat.mul_le_mul_of_nonneg_left hsqL ha0),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hah (Rat.mul_nonneg hb0 hb0)) (Rat.mul_le_mul_of_nonneg_left hsqH (by grind))⟩
private theorem onGrid_maxFinite : OnGrid Format.binary32 Format.binary32.maxFiniteRat :=
  Grid.onGrid_natMul Format.binary32_wf (by decide) (by decide)
private theorem onGrid_nat_pow2 (m : Nat) (Q : Int) (hm : m ≤ 2 ^ 24) (hQ : -149 ≤ Q) :
    OnGrid Format.binary32 ((m : Rat) * (2 : Rat) ^ Q) := Grid.onGrid_natMul Format.binary32_wf hm hQ
private theorem onGrid_pow2 (Q : Int) (hQ : -149 ≤ Q) : OnGrid Format.binary32 ((2 : Rat) ^ Q) := by
  simpa using onGrid_nat_pow2 1 Q (by decide) hQ
private theorem onGrid_of_f32Finite {u : UInt32} (hu : f32Finite u) :
    OnGrid Format.binary32 (f32Rat u) ∧ (f32Rat u).abs ≤ Format.binary32.maxFiniteRat := by
  have hv := decode_valid (fromBits32 u); unfold f32Finite Bits.isFinite at hu; unfold f32Rat
  cases hd : decode (fromBits32 u) with
  | inf _ => simp [hd, Value.isFinite] at hu | nan _ _ => simp [hd, Value.isFinite] at hu
  | finite s be m => rw [hd] at hv; exact IEEEFloat.Representable.onGrid Format.binary32_wf ⟨.finite s be m, hv, rfl⟩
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
private theorem finite_f32_exact_of_rep {q : Rat} {zs : Bool} (hrep : Representable Format.binary32 q) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ (decode r).rat = q := by
  refine ⟨(finite_f32_core q zs (hrep.onGrid Format.binary32_wf).2).1, ?_⟩
  unfold IEEEFloat.Spec.finite
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]
    have hdec : decode (encode (Value.zero zs : Value Format.binary32)) = .finite zs 0 0 :=
      IEEEFloat.Spec.decode_zero Format.binary32_wf zs
    rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
  · simp only [hq0, ↓reduceIte]
    obtain ⟨_, _, h1, h2, -, -⟩ := round_of_representable Format.binary32_wf .nearestEven hrep hq0
    show (decode (encode (round Format.binary32 .nearestEven q).1)).rat = q
    rw [decode_encode (h1 ▸ h2)]; unfold Value.rat
    rw [round_toRat?_of_representable Format.binary32_wf .nearestEven hrep]; rfl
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
private theorem finite_f32_rel_err {q : Rat} {zs : Bool}
    (hlo : (2 : Rat) ^ (-65 : Int) ≤ q.abs) (hhi : q.abs ≤ Format.binary32.maxFiniteRat) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ ((decode r).rat - q).abs ≤ q.abs * ((1 : Rat) / 4194304) := by
  refine ⟨(finite_f32_core q zs hhi).1, ?_⟩
  have he := finite_f32_err q zs hhi
  have htiny : (2 : Rat) ^ (-149 : Int) ≤ q.abs * (2 : Rat) ^ (-23 : Int) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hlo (RatPow.two_zpow_nonneg (-23))
    rw [← RatPow.two_zpow_add] at h1; exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) h1
  rw [show (-23 : Int) = -(23 : Nat) by rfl, rat_two_zpow_neg 23] at he htiny; grind

private theorem fromBits32_add32v (a b : UInt32) :
    fromBits32 (add32v a b) = (IEEEFloat.Spec.add x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  simpa [add32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (add32_eq_spec (fromBits32 a) (fromBits32 b))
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

private theorem add32v_nonneg_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b)
    (ha0 : 0 ≤ f32Rat a) (hb0 : 0 ≤ f32Rat b) (hBg : OnGrid Format.binary32 B)
    (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : f32Rat a + f32Rat b ≤ B) :
    f32Finite (add32v a b) ∧ 0 ≤ f32Rat (add32v a b) ∧ f32Rat (add32v a b) ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite ha hb]
  have hsum0 : 0 ≤ (decode (fromBits32 a)).rat + (decode (fromBits32 b)).rat := by unfold f32Rat at ha0 hb0; grind
  have h1 := finite_f32_abs_le (zs := IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 a)) (decode (fromBits32 b)))
    hBg hBm (by rw [Rat.abs_of_nonneg hsum0]; exact hbd)
  have hnn := finite_f32_nonneg (zs := IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 a)) (decode (fromBits32 b)))
    hsum0 (Rat.le_trans hbd hBm)
  dsimp only at h1; rw [Rat.abs_of_nonneg hnn] at h1; exact ⟨h1.1, hnn, h1.2⟩
private theorem mul32v_abs_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat a * f32Rat b).abs ≤ B) :
    f32Finite (mul32v a b) ∧ (f32Rat (mul32v a b)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_abs_le hBg hBm hbd
private theorem mul32v_nonneg {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnn : 0 ≤ f32Rat a * f32Rat b) (hm : f32Rat a * f32Rat b ≤ Format.binary32.maxFiniteRat) : 0 ≤ f32Rat (mul32v a b) := by
  unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_nonneg hnn hm
private theorem mul32v_rel_err {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hlo : (2 : Rat) ^ (-65 : Int) ≤ (f32Rat a * f32Rat b).abs)
    (hhi : (f32Rat a * f32Rat b).abs ≤ Format.binary32.maxFiniteRat) :
    f32Finite (mul32v a b) ∧ (f32Rat (mul32v a b) - f32Rat a * f32Rat b).abs ≤ (f32Rat a * f32Rat b).abs * ((1 : Rat) / 4194304) := by
  unfold f32Finite f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_rel_err hlo hhi
private theorem fma32v_rel_err {x y z : UInt32} (hx : f32Finite x) (hy : f32Finite y) (hz : f32Finite z)
    (hlo : (2 : Rat) ^ (-65 : Int) ≤ (f32Rat x * f32Rat y + f32Rat z).abs)
    (hhi : (f32Rat x * f32Rat y + f32Rat z).abs ≤ Format.binary32.maxFiniteRat) :
    f32Finite (fma32v x y z) ∧
    (f32Rat (fma32v x y z) - (f32Rat x * f32Rat y + f32Rat z)).abs ≤ (f32Rat x * f32Rat y + f32Rat z).abs * ((1 : Rat) / 4194304) := by
  unfold f32Finite f32Rat; rw [fromBits32_fma32v, X86Float.SSE.fma_finite hx hy hz]; exact finite_f32_rel_err hlo hhi
private theorem fma32v_abs_err {x y z : UInt32} (hx : f32Finite x) (hy : f32Finite y) (hz : f32Finite z)
    (hhi : (f32Rat x * f32Rat y + f32Rat z).abs ≤ Format.binary32.maxFiniteRat) :
    f32Finite (fma32v x y z) ∧
    (f32Rat (fma32v x y z) - (f32Rat x * f32Rat y + f32Rat z)).abs ≤
      (f32Rat x * f32Rat y + f32Rat z).abs * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) := by
  unfold f32Finite f32Rat; rw [fromBits32_fma32v, X86Float.SSE.fma_finite hx hy hz]
  exact ⟨(finite_f32_core _ _ hhi).1, finite_f32_err _ _ hhi⟩
private theorem finite_post {u : UInt32} (h : f32Finite u) :
    f32Finite u ∧ (fromBits32 u).isNaN = false ∧ (fromBits32 u).isInf = false ∧ noSNaN (fromBits32 u) :=
  ⟨h, Bits.isNaN_eq_false_of_isFinite h, Bits.isInf_eq_false_of_isFinite h, Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite h)⟩
private theorem f32Finite_iff_bexp (u : UInt32) : f32Finite u ↔ (fromBits32 u).bexp < 255 := by
  unfold f32Finite Bits.isFinite; rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmax : Format.binary32.maxBExp = 255 := rfl; have hlt : (fromBits32 u).bexp < 256 := (fromBits32 u).bexp_lt
  rw [hmax]; split
  · split <;> simp [Value.isFinite] <;> omega
  · simp [Value.isFinite]; omega

private theorem f32Rat_zero : f32Rat 0x0000_0000 = 0 := f32Rat_const_neg _ false 0 0 149 0 (by decide) (by decide) (by grind)
private theorem f32Rat_one : f32Rat 0x3F80_0000 = 1 := f32Rat_const_neg _ false 127 0 23 1 (by decide) (by decide) (by grind)
private theorem f32Rat_half : f32Rat 0x3F00_0000 = (1 : Rat) / 2 := f32Rat_const_neg _ false 126 0 24 _ (by decide) (by decide) (by grind)
private theorem f32Rat_negHalf : f32Rat 0xBF00_0000 = -(1 : Rat) / 2 := f32Rat_const_neg _ true 126 0 24 _ (by decide) (by decide) (by grind)
private theorem f32Rat_pow32 : f32Rat 0x4F80_0000 = (2 : Rat) ^ (32 : Int) := by
  unfold f32Rat; rw [show decode (fromBits32 0x4F80_0000) = .finite false 159 0 by decide]
  unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
  simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi,
    show (159 = 0) = False from by decide, show max 159 1 = 159 by decide, Nat.add_zero, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]
  rfl
private theorem f32Rat_pow16 : f32Rat 0x4780_0000 = (2 : Rat) ^ (16 : Int) := by
  rw [f32Rat_const_neg _ false 143 0 7 ((2 ^ 16 : Nat) : Rat) (by decide) (by decide) (by grind), RatPow.natCast_two_pow]; rfl
private theorem f32Rat_powNeg16 : f32Rat 0x3780_0000 = (2 : Rat) ^ (-16 : Int) := by
  rw [f32Rat_const_neg _ false 111 0 39 (((2 ^ 16 : Nat) : Rat)⁻¹) (by decide) (by decide) (by grind)]; exact (rat_two_zpow_neg 16).symm
private theorem f32Rat_powNeg8 : f32Rat 0x3B80_0000 = (2 : Rat) ^ (-8 : Int) := by
  rw [f32Rat_const_neg _ false 119 0 31 (((2 ^ 8 : Nat) : Rat)⁻¹) (by decide) (by decide) (by grind)]; exact (rat_two_zpow_neg 8).symm

/-! ## `sumSqKTile16C256F32`, `meanSq`, and `rmsnorm_arg_ge_eps` -/

private theorem leftSplitFold_add_bound (c : Nat) (Q : Int) (hQ : -149 ≤ Q) :
    ∀ (n : Nat) (xs : List UInt32), xs.length ≤ n → xs.length * c ≤ 2 ^ 24 →
      ((xs.length * c : Nat) : Rat) * (2 : Rat) ^ Q ≤ Format.binary32.maxFiniteRat →
      (∀ u ∈ xs, f32Finite u ∧ 0 ≤ f32Rat u ∧ f32Rat u ≤ (c : Rat) * (2 : Rat) ^ Q) →
      f32Finite (leftSplitFold add32v 0x0000_0000 xs) ∧ 0 ≤ f32Rat (leftSplitFold add32v 0x0000_0000 xs) ∧
      f32Rat (leftSplitFold add32v 0x0000_0000 xs) ≤ ((xs.length * c : Nat) : Rat) * (2 : Rat) ^ Q
  | _, [], _, _, _, _ => by simp only [leftSplitFold_nil]; exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by simp [f32Rat_zero]⟩
  | _, [u], _, _, _, hall => by simpa using hall u (List.mem_cons_self ..)
  | 0, _ :: _ :: _, hlen, _, _, _ => by simp at hlen
  | n + 1, a :: b :: rest, hlen, hmc, hmax, hall => by
      let xs := a :: b :: rest
      have hxsLe : xs.length ≤ n + 1 := hlen
      have hxsMc : xs.length * c ≤ 2 ^ 24 := hmc
      have h2 : 2 ≤ xs.length := by simp [xs]
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec h2
      have hmidPos := leftSplitMid_pos xs.length
      let m := leftSplitMid xs.length
      have htLen : (xs.take m).length = m := List.length_take_of_le (Nat.le_of_lt hmidLt)
      have hdLen : (xs.drop m).length = xs.length - m := List.length_drop
      have htLe : (xs.take m).length ≤ xs.length := by omega
      have hdLe : (xs.drop m).length ≤ xs.length := by omega
      have h1mc : (xs.take m).length * c ≤ 2 ^ 24 := Nat.le_trans (Nat.mul_le_mul_right c htLe) hxsMc
      have h2mc : (xs.drop m).length * c ≤ 2 ^ 24 := Nat.le_trans (Nat.mul_le_mul_right c hdLe) hxsMc
      have h1max : (((xs.take m).length * c : Nat) : Rat) * (2 : Rat) ^ Q ≤ Format.binary32.maxFiniteRat :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right c htLe)) (RatPow.two_zpow_nonneg Q)) hmax
      have h2max : (((xs.drop m).length * c : Nat) : Rat) * (2 : Rat) ^ Q ≤ Format.binary32.maxFiniteRat :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right c hdLe)) (RatPow.two_zpow_nonneg Q)) hmax
      have ⟨hLf, hL0, hLb⟩ := leftSplitFold_add_bound c Q hQ n (xs.take m) (by omega) h1mc h1max (fun u hu => hall u (List.mem_of_mem_take hu))
      have ⟨hRf, hR0, hRb⟩ := leftSplitFold_add_bound c Q hQ n (xs.drop m) (by omega) h2mc h2max (fun u hu => hall u (List.mem_of_mem_drop hu))
      rw [leftSplitFold_split add32v 0x0000_0000 xs h2]
      have hsum_eq : (((xs.take m).length * c : Nat) : Rat) * (2 : Rat) ^ Q +
          (((xs.drop m).length * c : Nat) : Rat) * (2 : Rat) ^ Q = ((xs.length * c : Nat) : Rat) * (2 : Rat) ^ Q := by
        have hnEq : (xs.take m).length * c + (xs.drop m).length * c = xs.length * c := by
          rw [← Nat.add_mul, htLen, hdLen, Nat.add_sub_of_le (Nat.le_of_lt hmidLt)]
        rw [← Rat.add_mul, ← Rat.natCast_add, hnEq]
      exact add32v_nonneg_le hLf hRf hL0 hR0 (onGrid_nat_pow2 (xs.length * c) Q hxsMc hQ) hmax (by grind)

private theorem sumSqLaneAux_bound (chunk : Array UInt32) (lane : Nat) (E : Nat) (hE : E ≤ 50)
    (hch : ∀ i (hi : i < chunk.size), f32Finite chunk[i] ∧ (f32Rat chunk[i]).abs ≤ (2 : Rat) ^ (E : Int)) :
    ∀ (k : Nat), k ≤ 16 →
      f32Finite (sumSqLaneAux chunk lane k 0x0000_0000) ∧ 0 ≤ f32Rat (sumSqLaneAux chunk lane k 0x0000_0000) ∧
      f32Rat (sumSqLaneAux chunk lane k 0x0000_0000) ≤ (k : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int)
  | 0, _ => by simp only [sumSqLaneAux]; exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by simp [f32Rat_zero]⟩
  | k + 1, hk => by
      have ⟨hpf, hp0, hpb⟩ := sumSqLaneAux_bound chunk lane E hE hch k (by omega)
      simp only [sumSqLaneAux]
      have h2E_le : ((k + 1 : Nat) : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) ≤ Format.binary32.maxFiniteRat := by
        apply le_maxFinite_of_le_pow127
        have h1 : ((k + 1 : Nat) : Rat) ≤ (2 : Rat) ^ (5 : Int) := by
          rw [show (2 : Rat) ^ (5 : Int) = ((32 : Nat) : Rat) by decide]; exact_mod_cast (by omega : k + 1 ≤ 32)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (RatPow.two_zpow_nonneg ((2 * E : Nat) : Int))
        rw [← RatPow.two_zpow_add] at h2; exact Rat.le_trans h2 (RatPow.two_zpow_le_iff.mpr (by omega))
      have hk1Eq : ((k + 1 : Nat) : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) =
          (k : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) + (2 : Rat) ^ ((2 * E : Nat) : Int) := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
      split
      · rename_i hidx
        have ⟨hxf, hxb⟩ := hch (lane + k * K_TILE) hidx
        have hsq_nn : 0 ≤ f32Rat chunk[lane + k * K_TILE] * f32Rat chunk[lane + k * K_TILE] := by
          by_cases h : 0 ≤ f32Rat chunk[lane + k * K_TILE]; · exact Rat.mul_nonneg h h
          · have := Rat.mul_nonneg (show 0 ≤ -f32Rat chunk[lane + k * K_TILE] by grind) (show 0 ≤ -f32Rat chunk[lane + k * K_TILE] by grind); grind
        have hsq_bd : (f32Rat chunk[lane + k * K_TILE] * f32Rat chunk[lane + k * K_TILE]).abs ≤ (2 : Rat) ^ ((2 * E : Nat) : Int) := by
          have := rat_mul_abs_le hxb hxb
          rwa [← RatPow.two_zpow_add, show (E : Int) + (E : Int) = ((2 * E : Nat) : Int) by omega] at this
        have h1m : (2 : Rat) ^ ((2 * E : Nat) : Int) ≤ Format.binary32.maxFiniteRat :=
          le_maxFinite_of_le_pow127 (RatPow.two_zpow_le_iff.mpr (by omega))
        have ⟨hsf, hsb⟩ := mul32v_abs_le hxf hxf (onGrid_pow2 ((2 * E : Nat) : Int) (by omega)) h1m hsq_bd
        have hs0 := mul32v_nonneg hxf hxf hsq_nn (Rat.le_trans (rat_abs_le_iff.mp hsq_bd).2 h1m)
        rw [Rat.abs_of_nonneg hs0] at hsb
        exact add32v_nonneg_le hpf hsf hp0 hs0 (onGrid_nat_pow2 (k + 1) ((2 * E : Nat) : Int) (by omega) (by omega)) h2E_le (by rw [hk1Eq]; grind)
      · exact ⟨hpf, hp0, by rw [hk1Eq]; have := RatPow.two_zpow_nonneg ((2 * E : Nat) : Int); grind⟩

private theorem sumSqChunkKTile16F32_bound (chunk : Array UInt32) (hsz : chunk.size ≤ C) (E : Nat) (hE : E ≤ 50)
    (hch : ∀ i (hi : i < chunk.size), f32Finite chunk[i] ∧ (f32Rat chunk[i]).abs ≤ (2 : Rat) ^ (E : Int)) :
    f32Finite (sumSqChunkKTile16F32 chunk) ∧ 0 ≤ f32Rat (sumSqChunkKTile16F32 chunk) ∧
    f32Rat (sumSqChunkKTile16F32 chunk) ≤ (256 : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) := by
  unfold sumSqChunkKTile16F32
  let lanes := (List.range (min K_TILE chunk.size)).map (sumSqLaneF32 chunk)
  have hlen : lanes.length ≤ 16 := by simp [lanes, K_TILE]; omega
  have hmax : ((lanes.length * 16 : Nat) : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) ≤ Format.binary32.maxFiniteRat := by
    apply le_maxFinite_of_le_pow127
    have h1 : ((lanes.length * 16 : Nat) : Rat) ≤ (2 : Rat) ^ (8 : Int) := by
      rw [show (2 : Rat) ^ (8 : Int) = ((256 : Nat) : Rat) by decide]; exact_mod_cast (by omega : lanes.length * 16 ≤ 256)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (RatPow.two_zpow_nonneg ((2 * E : Nat) : Int))
    rw [← RatPow.two_zpow_add] at h2; exact Rat.le_trans h2 (RatPow.two_zpow_le_iff.mpr (by omega))
  have ⟨hf, h0, hb⟩ := leftSplitFold_add_bound 16 ((2 * E : Nat) : Int) (by omega) 16 lanes hlen (by omega) hmax (by
    intro u hu; simp only [lanes, List.mem_map, List.mem_range] at hu; obtain ⟨l, _, rfl⟩ := hu
    have hlc : laneCount chunk.size l ≤ 16 := by unfold laneCount K_TILE C at *; split <;> omega
    have ⟨h1, h2, h3⟩ := sumSqLaneAux_bound chunk l E hE hch (laneCount chunk.size l) hlc
    exact ⟨h1, h2, Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hlc) (RatPow.two_zpow_nonneg _))⟩)
  exact ⟨hf, h0, Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : lanes.length * 16 ≤ 256)) (RatPow.two_zpow_nonneg _))⟩

theorem sumSqKTile16C256F32_bound (x : Array UInt32) (hd1 : 1 ≤ x.size) (hdMax : x.size ≤ 2 ^ 24)
    (E : Nat) (hE : E ≤ 50) (hx : ∀ i (hi : i < x.size), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ (2 : Rat) ^ (E : Int)) :
    f32Finite (sumSqKTile16C256F32 x) ∧ 0 ≤ f32Rat (sumSqKTile16C256F32 x) ∧
    f32Rat (sumSqKTile16C256F32 x) ≤ ((x.size * 256 : Nat) : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) := by
  unfold sumSqKTile16C256F32 chunkArrayF32; simp only [show (C == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  let nChunks := (x.size + C - 1) / C
  let partials := ((List.range nChunks).map fun c => x.extract (c * C) (min x.size ((c + 1) * C))).map sumSqChunkKTile16F32
  have hnLe : nChunks ≤ 2 ^ 16 := by unfold nChunks C; omega
  have hnLeX : nChunks ≤ x.size := by unfold nChunks C; omega
  have hpLen : partials.length = nChunks := by simp [partials]
  have hp256 : partials.length * 256 ≤ 2 ^ 24 := by rw [hpLen]; omega
  have hmax : ((partials.length * 256 : Nat) : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) ≤ Format.binary32.maxFiniteRat := by
    apply le_maxFinite_of_le_pow127
    have h1 : ((partials.length * 256 : Nat) : Rat) ≤ (2 : Rat) ^ (24 : Int) := by
      rw [show (2 : Rat) ^ (24 : Int) = ((2 ^ 24 : Nat) : Rat) by decide]; exact_mod_cast hp256
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (RatPow.two_zpow_nonneg ((2 * E : Nat) : Int))
    rw [← RatPow.two_zpow_add] at h2; exact Rat.le_trans h2 (RatPow.two_zpow_le_iff.mpr (by omega))
  have ⟨hf, h0, hb⟩ := leftSplitFold_add_bound 256 ((2 * E : Nat) : Int) (by omega) nChunks partials (by omega) hp256 hmax (by
    intro u hu; simp only [partials, List.mem_map, List.mem_range] at hu; obtain ⟨ch, ⟨c, _, rfl⟩, rfl⟩ := hu
    exact sumSqChunkKTile16F32_bound _ (by rw [Array.size_extract]; unfold C; omega) E hE
      fun i hi => by rw [Array.getElem_extract]; exact hx _ (by rw [Array.size_extract] at hi; omega))
  exact ⟨hf, h0, Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.mul_le_mul_right 256 (by omega : partials.length ≤ x.size))) (RatPow.two_zpow_nonneg _))⟩

theorem rmsnorm_meanSq_bound (x : Array UInt32) (hd1 : 1 ≤ x.size) (hdMax : x.size ≤ 2 ^ 24)
    (E : Nat) (hE : E ≤ 50) (hx : ∀ i (hi : i < x.size), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ (2 : Rat) ^ (E : Int)) :
    let meanSq := div32v (sumSqKTile16C256F32 x) (ofInt32 x.size).1
    f32Finite meanSq ∧ 0 ≤ f32Rat meanSq ∧ f32Rat meanSq ≤ (2 : Rat) ^ ((2 * E + 8 : Nat) : Int) := by
  dsimp only
  have ⟨hsf, hs0, hsb⟩ := sumSqKTile16C256F32_bound x hd1 hdMax E hE hx
  have hdRep : Representable Format.binary32 ((x.size : Int) : Rat) :=
    representable_int_of_natAbs_le_two_pow Format.binary32_wf (by decide) (by show x.size ≤ 2 ^ 24; omega)
  have hdf : f32Finite (ofInt32 x.size).1 := by unfold f32Finite; rw [fromBits32_ofInt32]; exact (finite_f32_exact_of_rep hdRep).1
  have hdr : f32Rat (ofInt32 x.size).1 = (x.size : Rat) := by unfold f32Rat; rw [fromBits32_ofInt32]; exact (finite_f32_exact_of_rep hdRep).2
  have hdPos : (0 : Rat) < (x.size : Rat) := by exact_mod_cast (by omega : 0 < x.size)
  have hq0 : 0 ≤ f32Rat (sumSqKTile16C256F32 x) / f32Rat (ofInt32 x.size).1 := by
    rw [hdr, Rat.div_def]; exact Rat.mul_nonneg hs0 (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
  have hqLe : f32Rat (sumSqKTile16C256F32 x) / f32Rat (ofInt32 x.size).1 ≤ (2 : Rat) ^ ((2 * E + 8 : Nat) : Int) := by
    rw [hdr, Rat.div_def]
    have hmul := Rat.mul_le_mul_of_nonneg_right hsb (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
    have hsimp : ((x.size * 256 : Nat) : Rat) * (2 : Rat) ^ ((2 * E : Nat) : Int) * (x.size : Rat)⁻¹ =
        (2 : Rat) ^ ((2 * E + 8 : Nat) : Int) := by
      rw [Rat.natCast_mul, show ((256 : Nat) : Rat) = (2 : Rat) ^ (8 : Int) by decide,
          show (x.size : Rat) * (2 : Rat) ^ (8 : Int) * (2 : Rat) ^ ((2 * E : Nat) : Int) * (x.size : Rat)⁻¹ =
            ((x.size : Rat) * (x.size : Rat)⁻¹) * ((2 : Rat) ^ ((2 * E : Nat) : Int) * (2 : Rat) ^ (8 : Int)) by grind,
          Rat.mul_inv_cancel _ (by grind), Rat.one_mul, ← RatPow.two_zpow_add]
      rfl
    rwa [hsimp] at hmul
  have hBmax : (2 : Rat) ^ ((2 * E + 8 : Nat) : Int) ≤ Format.binary32.maxFiniteRat :=
    le_maxFinite_of_le_pow127 (RatPow.two_zpow_le_iff.mpr (by omega))
  have hdNe0 : (decode (fromBits32 (ofInt32 x.size).1)).rat ≠ 0 := by rw [show (decode (fromBits32 (ofInt32 x.size).1)).rat = (x.size : Rat) from hdr]; grind
  unfold f32Finite f32Rat
  rw [fromBits32_div32v, X86Float.SSE.div_finite hsf hdf (IEEEFloat.Spec.isZero_of_rat_ne_zero hdNe0)]
  have h1 := finite_f32_abs_le (zs := (fromBits32 (sumSqKTile16C256F32 x)).sign != (fromBits32 (ofInt32 x.size).1).sign)
    (onGrid_pow2 ((2 * E + 8 : Nat) : Int) (by omega)) hBmax (by rw [Rat.abs_of_nonneg hq0]; exact hqLe)
  have hnn := finite_f32_nonneg (zs := (fromBits32 (sumSqKTile16C256F32 x)).sign != (fromBits32 (ofInt32 x.size).1).sign)
    hq0 (Rat.le_trans hqLe hBmax)
  dsimp only at h1; rw [Rat.abs_of_nonneg hnn] at h1; exact ⟨h1.1, hnn, h1.2⟩

/-- **Headline `RMSNorm` Domain-Discharge Theorem (`rmsnorm_arg_ge_eps`)**:
discharges `≤ 0` and zero checks via `IxFP.Transcendental.Domains.rmsnorm_arg_ge_eps` AND
proves the exact rounded IEEE-754 `F32` bit-level bound `eps ≤ rmsnormArgF32 x eps`, `0 < arg`,
`isFinite`, non-NaN, `sign = false`, and `(arg &&& 0x7FFF_FFFF) ≠ 0`. -/
theorem rmsnorm_arg_ge_eps (x : Array UInt32) (eps : UInt32) (hd1 : 1 ≤ x.size) (hdMax : x.size ≤ 2 ^ 24)
    (E : Nat) (hE : E ≤ 50) (hx : ∀ i (hi : i < x.size), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ (2 : Rat) ^ (E : Int))
    (hepsF : f32Finite eps) (hepsPos : 0 < f32Rat eps) (hepsMax : f32Rat eps ≤ (2 : Rat) ^ (120 : Int)) :
    let arg := rmsnormArgF32 x eps
    f32Finite arg ∧ f32Rat eps ≤ f32Rat arg ∧ 0 < f32Rat arg ∧
    (fromBits32 arg).isNaN = false ∧ (fromBits32 arg).sign = false ∧ ((arg &&& 0x7FFF_FFFF) ≠ 0) := by
  dsimp only; unfold rmsnormArgF32
  have ⟨hmf, hm0, hmb⟩ := rmsnorm_meanSq_bound x hd1 hdMax E hE hx
  have ⟨hRatGe, _⟩ := IxFP.Transcendental.Domains.rmsnorm_arg_ge_eps hm0 hepsPos
  have hsumMax : f32Rat (div32v (sumSqKTile16C256F32 x) (ofInt32 x.size).1) + f32Rat eps ≤ Format.binary32.maxFiniteRat := by
    apply le_maxFinite_of_le_pow127
    have h1 : (2 : Rat) ^ ((2 * E + 8 : Nat) : Int) ≤ (2 : Rat) ^ (120 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
    have h2 : (2 : Rat) ^ (120 : Int) + (2 : Rat) ^ (120 : Int) = (2 : Rat) ^ (121 : Int) := by
      have : (2 : Rat) ^ (121 : Int) = (2 : Rat) ^ (120 : Int) * (2 : Rat) ^ (1 : Int) := RatPow.two_zpow_add 120 1
      rw [this, show (2 : Rat) ^ (1 : Int) = 2 by decide]; grind
    have h3 : (2 : Rat) ^ (121 : Int) ≤ (2 : Rat) ^ (127 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
    grind
  let arg := add32v (div32v (sumSqKTile16C256F32 x) (ofInt32 x.size).1) eps
  have ⟨hargF, hargGe⟩ : f32Finite arg ∧ f32Rat eps ≤ f32Rat arg := by
    unfold f32Finite f32Rat arg; rw [fromBits32_add32v, X86Float.SSE.add_finite hmf hepsF]
    exact finite_f32_ge_onGrid (onGrid_of_f32Finite hepsF).1 (Rat.le_of_lt hepsPos) hRatGe hsumMax
  have hargPos : 0 < f32Rat arg := by grind
  have hargSign : (fromBits32 arg).sign = false := by
    rw [IEEEFloat.Spec.sign_eq_of_rat_ne_zero (by grind)]; exact decide_eq_false (by grind)
  have hargNz : (arg &&& 0x7FFF_FFFF) ≠ 0 := by
    intro h0
    have hmod : arg.toNat % 2 ^ 31 = 0 := by
      have h1 := congrArg UInt32.toNat h0
      rw [UInt32.toNat_and, show (0x7FFF_FFFF : UInt32).toNat = 2 ^ 31 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
    have hbe0 : (fromBits32 arg).bexp = 0 := by show (arg.toNat / 2 ^ 23) % 2 ^ 8 = 0; omega
    have hfr0 : (fromBits32 arg).frac = 0 := by show arg.toNat % 2 ^ 23 = 0; omega
    have hdec : decode (fromBits32 arg) = .finite false 0 0 := by
      rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbe0, hfr0, hargSign]; rfl
    have hz : f32Rat arg = 0 := by unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
    grind
  exact ⟨hargF, hargGe, hargPos, Bits.isNaN_eq_false_of_isFinite hargF, hargSign, hargNz⟩

/-! ## Universal `rsqrtf` Positivity, Finiteness, & 2× Accuracy Bracket -/

private theorem f32_pos_decode {x : UInt32} (hx : f32Finite x) (hpos : 0 < f32Rat x) :
    (fromBits32 x).sign = false ∧ (fromBits32 x).bexp < 255 ∧
    decode (fromBits32 x) = .finite false (fromBits32 x).bexp (fromBits32 x).frac ∧
    (0 < (fromBits32 x).bexp ∨ 0 < (fromBits32 x).frac) := by
  have hsg : (fromBits32 x).sign = false := by
    rw [IEEEFloat.Spec.sign_eq_of_rat_ne_zero (by grind)]; exact decide_eq_false (by grind)
  have hbe : (fromBits32 x).bexp < 255 := (f32Finite_iff_bexp x).mp hx
  have hdec : decode (fromBits32 x) = .finite false (fromBits32 x).bexp (fromBits32 x).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hsg]
    simp [show (fromBits32 x).bexp ≠ Format.binary32.maxBExp by show _ ≠ 255; omega]
  refine ⟨hsg, hbe, hdec, ?_⟩
  by_cases hb0 : (fromBits32 x).bexp = 0
  · right; by_cases hf0 : (fromBits32 x).frac = 0
    · exfalso; rw [hb0, hf0] at hdec
      have hz : f32Rat x = 0 := by unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
      grind
    · omega
  · left; omega

private theorem f32_normal_rat_bounds {u : UInt32} (hsg : (fromBits32 u).sign = false)
    (hlo : 1 ≤ (fromBits32 u).bexp) (hhi : (fromBits32 u).bexp < 255) :
    (2 : Rat) ^ (((fromBits32 u).bexp : Int) - 127) ≤ f32Rat u ∧ f32Rat u < (2 : Rat) ^ (((fromBits32 u).bexp : Int) - 126) := by
  have hdec : decode (fromBits32 u) = .finite false (fromBits32 u).bexp (fromBits32 u).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hsg]
    simp [show (fromBits32 u).bexp ≠ Format.binary32.maxBExp by show _ ≠ 255; omega]
  unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
  simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi,
    show (fromBits32 u).bexp ≠ 0 by omega, show max (fromBits32 u).bexp 1 = (fromBits32 u).bexp by omega]
  have hfr : (fromBits32 u).frac < 2 ^ 23 := (fromBits32 u).frac_lt
  constructor
  · have h1 : ((2 ^ 23 : Nat) : Rat) ≤ ((2 ^ 23 + (fromBits32 u).frac : Nat) : Rat) := by exact_mod_cast (by omega : 2 ^ 23 ≤ 2 ^ 23 + (fromBits32 u).frac)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (RatPow.two_zpow_nonneg (((fromBits32 u).bexp : Int) - (127 : Nat) - (23 : Nat)))
    rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add] at h2
    rwa [show ((23 : Nat) : Int) + (((fromBits32 u).bexp : Int) - (127 : Nat) - (23 : Nat)) = ((fromBits32 u).bexp : Int) - 127 by omega] at h2
  · have h1 : ((2 ^ 23 + (fromBits32 u).frac : Nat) : Rat) < ((2 ^ 24 : Nat) : Rat) := by exact_mod_cast (by omega : 2 ^ 23 + (fromBits32 u).frac < 2 ^ 24)
    have h2 := Rat.mul_lt_mul_of_pos_right h1 (RatPow.two_zpow_pos (((fromBits32 u).bexp : Int) - (127 : Nat) - (23 : Nat)))
    rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add] at h2
    rwa [show ((24 : Nat) : Int) + (((fromBits32 u).bexp : Int) - (127 : Nat) - (23 : Nat)) = ((fromBits32 u).bexp : Int) - 126 by omega] at h2

private theorem f32_bexp_lt2_rat_lt {u : UInt32} (hdec : decode (fromBits32 u) = .finite false (fromBits32 u).bexp (fromBits32 u).frac)
    (hlt : (fromBits32 u).bexp < 2) : f32Rat u < (2 : Rat) ^ (-125 : Int) := by
  unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
  simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi, show max (fromBits32 u).bexp 1 = 1 by omega]
  have hfr : (fromBits32 u).frac < 2 ^ 23 := (fromBits32 u).frac_lt
  have hsig : ((if (fromBits32 u).bexp = 0 then (fromBits32 u).frac else 2 ^ 23 + (fromBits32 u).frac : Nat) : Rat) < ((2 ^ 24 : Nat) : Rat) := by
    split <;> exact_mod_cast (by omega)
  have h2 := Rat.mul_lt_mul_of_pos_right hsig (RatPow.two_zpow_pos (((1 : Nat) : Int) - (127 : Nat) - (23 : Nat)))
  rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add] at h2
  rwa [show ((24 : Nat) : Int) + (((1 : Nat) : Int) - (127 : Nat) - (23 : Nat)) = -125 by omega] at h2

private theorem f32_bexp_range_of_rat {u : UInt32} (hu : f32Finite u)
    (hlo : (2 : Rat) ^ (-125 : Int) ≤ f32Rat u) (hhi : f32Rat u < (2 : Rat) ^ (124 : Int)) :
    (fromBits32 u).sign = false ∧ 2 ≤ (fromBits32 u).bexp ∧ (fromBits32 u).bexp ≤ 250 := by
  have hpos : 0 < f32Rat u := by have := RatPow.two_zpow_pos (-125 : Int); grind
  have ⟨hsg, hbe, hdec, _⟩ := f32_pos_decode hu hpos
  refine ⟨hsg, ?_, ?_⟩
  · by_cases hlt : (fromBits32 u).bexp < 2
    · exfalso; have := f32_bexp_lt2_rat_lt hdec hlt; grind
    · omega
  · by_cases hgt : 250 < (fromBits32 u).bexp
    · exfalso; have := (f32_normal_rat_bounds hsg (by omega) hbe).1
      have : (2 : Rat) ^ (124 : Int) ≤ (2 : Rat) ^ (((fromBits32 u).bexp : Int) - 127) := RatPow.two_zpow_le_iff.mpr (by omega); grind
    · omega

private theorem rsqrtf_scale_exact {x s : UInt32} {sh : Int} (hx : f32Finite x) (hs : f32Finite s)
    (hpos : 0 < f32Rat x) (hsr : f32Rat s = (2 : Rat) ^ sh)
    (hlo : (2 : Rat) ^ (-125 : Int) ≤ f32Rat x * (2 : Rat) ^ sh) (hhi : f32Rat x * (2 : Rat) ^ sh < (2 : Rat) ^ (124 : Int)) :
    f32Finite (mul32v x s) ∧ f32Rat (mul32v x s) = f32Rat x * (2 : Rat) ^ sh := by
  have hrep : Representable Format.binary32 (f32Rat x * (2 : Rat) ^ sh) := by
    have hqPos : 0 < f32Rat x * (2 : Rat) ^ sh := by have := RatPow.two_zpow_pos (-125 : Int); grind
    have hqLe : (f32Rat x * (2 : Rat) ^ sh).abs ≤ Format.binary32.maxFiniteRat := by
      rw [Rat.abs_of_nonneg (Rat.le_of_lt hqPos)]
      exact le_maxFinite_of_le_pow127 (Rat.le_trans (Rat.le_of_lt hhi) (RatPow.two_zpow_le_iff.mpr (by omega)))
    obtain ⟨m, Q, hmq, hm, _⟩ := (Grid.onGrid_iff_natMul Format.binary32_wf hpos).mp (onGrid_of_f32Finite hx).1
    have hQsh : -149 ≤ Q + sh := by
      have hm_lt : (m : Rat) < (2 : Rat) ^ (24 : Int) := by
        rw [show (2 : Rat) ^ (24 : Int) = ((2 ^ 24 : Nat) : Rat) by decide]; exact_mod_cast hm
      have hprod : f32Rat x * (2 : Rat) ^ sh < (2 : Rat) ^ ((24 : Int) + (Q + sh)) := by
        rw [hmq, Rat.mul_assoc, ← RatPow.two_zpow_add Q sh, RatPow.two_zpow_add 24 (Q + sh)]
        exact Rat.mul_lt_mul_of_pos_right hm_lt (RatPow.two_zpow_pos (Q + sh))
      have hltE := RatPow.two_zpow_lt_iff.mp (by grind : (2 : Rat) ^ (-125 : Int) < (2 : Rat) ^ ((24 : Int) + (Q + sh)))
      omega
    have hog : OnGrid Format.binary32 (f32Rat x * (2 : Rat) ^ sh) := by
      rw [hmq, Rat.mul_assoc, ← RatPow.two_zpow_add]
      exact Grid.onGrid_natMul_lt Format.binary32_wf hm (by show -149 ≤ Q + sh; exact hQsh)
    exact IEEEFloat.representable_of_onGrid Format.binary32_wf hog hqLe
  unfold f32Finite f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite hx hs]
  have hrw : (decode (fromBits32 x)).rat * (decode (fromBits32 s)).rat = f32Rat x * (2 : Rat) ^ sh := by
    rw [show (decode (fromBits32 s)).rat = (2 : Rat) ^ sh from hsr]
  rw [hrw]; exact finite_f32_exact_of_rep hrep

private theorem quake_seed_bounds (xn : UInt32) (hsg : (fromBits32 xn).sign = false)
    (hlo : 2 ≤ (fromBits32 xn).bexp) (hhi : (fromBits32 xn).bexp ≤ 250) :
    let y0 := (0x5F37_5A86 : UInt32) - (xn >>> 1)
    f32Finite y0 ∧ 0 < f32Rat y0 ∧
    (1 : Rat) / 2 ≤ f32Rat xn * (f32Rat y0 * f32Rat y0) ∧ f32Rat xn * (f32Rat y0 * f32Rat y0) ≤ (15 : Rat) / 8 := by
  dsimp only; let be := (fromBits32 xn).bexp; let fr := (fromBits32 xn).frac
  have hfr : fr < 2 ^ 23 := (fromBits32 xn).frac_lt
  have hxnNat : xn.toNat = be * 2 ^ 23 + fr := by
    have hsg0 : (xn.toNat / 2 ^ 31) % 2 = 0 := by
      have := beq_eq_false_iff_ne.mp (show (((xn.toNat / 2 ^ 31) % 2 == 1) : Bool) = false from hsg); omega
    have hlt32 : xn.toNat < 2 ^ 32 := xn.toBitVec.isLt
    show xn.toNat = ((xn.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + xn.toNat % 2 ^ 23; omega
  have hshr : (xn >>> 1).toNat = (be / 2) * 2 ^ 23 + (be % 2) * 2 ^ 22 + fr / 2 := by
    rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 by decide, Nat.shiftRight_eq_div_pow, hxnNat]; omega
  let y0 : UInt32 := (0x5F37_5A86 : UInt32) - (xn >>> 1)
  have hy0Nat : y0.toNat = 190 * 2 ^ 23 + 3627654 - ((be / 2) * 2 ^ 23 + (be % 2) * 2 ^ 22 + fr / 2) := by
    have hcm : (0x5F37_5A86 : UInt32).toNat = 190 * 2 ^ 23 + 3627654 := by decide
    have hle : (xn >>> 1) ≤ (0x5F37_5A86 : UInt32) := UInt32.le_iff_toNat_le.mpr (by rw [hcm, hshr]; omega)
    rw [show y0.toNat = (0x5F37_5A86 : UInt32).toNat - (xn >>> 1).toNat from UInt32.toNat_sub_of_le _ _ hle, hcm, hshr]
  have hrat_eq : ∀ (u : UInt32) (eb mf : Nat), u.toNat = eb * 2 ^ 23 + mf → 1 ≤ eb → eb < 255 → mf < 2 ^ 23 →
      f32Finite u ∧ f32Rat u = (((2 ^ 23 + mf : Nat) : Rat)) * (2 : Rat) ^ ((eb : Int) - 150) := fun u eb mf hu heb1 heb2 hmf => by
    have hbu : (fromBits32 u).bexp = eb := by show (u.toNat / 2 ^ 23) % 2 ^ 8 = eb; omega
    have hfu : (fromBits32 u).frac = mf := by show u.toNat % 2 ^ 23 = mf; omega
    have hsu : (fromBits32 u).sign = false := by
      show (((u.toNat / 2 ^ 31) % 2 == 1) : Bool) = false; rw [show (u.toNat / 2 ^ 31) % 2 = 0 by omega]; rfl
    have hdu : decode (fromBits32 u) = .finite false eb mf := by
      rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbu, hfu, hsu]
      simp [show eb ≠ Format.binary32.maxBExp by show eb ≠ 255; omega]
    refine ⟨by unfold f32Finite Bits.isFinite; rw [hdu]; rfl, ?_⟩
    unfold f32Rat; rw [hdu]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
    have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi,
      show eb ≠ 0 by omega, show max eb 1 = eb by omega]
    rw [show ((eb : Int) - (127 : Nat) - (23 : Nat)) = (eb : Int) - 150 by omega]
  have ⟨_, hxnRat⟩ := hrat_eq xn be fr hxnNat (by omega) (by omega) hfr
  have hmul_id : ∀ (a b : Rat) (ea eb : Int), (a * (2 : Rat) ^ ea) * ((b * (2 : Rat) ^ eb) * (b * (2 : Rat) ^ eb)) =
      a * (b * b) * (2 : Rat) ^ (ea + 2 * eb) := fun a b ea eb => by
    rw [show (b * (2 : Rat) ^ eb) * (b * (2 : Rat) ^ eb) = (b * b) * ((2 : Rat) ^ eb * (2 : Rat) ^ eb) by grind,
        ← RatPow.two_zpow_add, show eb + eb = 2 * eb by omega,
        show (a * (2 : Rat) ^ ea) * (b * b * (2 : Rat) ^ (2 * eb)) = (a * (b * b)) * ((2 : Rat) ^ ea * (2 : Rat) ^ (2 * eb)) by grind,
        ← RatPow.two_zpow_add]
  have hcase : ∀ (ey fy a1 a2 b1 b2 k : Nat), y0.toNat = ey * 2 ^ 23 + fy → 1 ≤ ey → ey < 255 → fy < 2 ^ 23 →
      ((be : Int) - 150) + 2 * ((ey : Int) - 150) = -(k : Int) →
      a1 ≤ 2 ^ 23 + fr → 2 ^ 23 + fr ≤ a2 → b1 ≤ 2 ^ 23 + fy → 2 ^ 23 + fy ≤ b2 →
      2 ^ k ≤ 2 * (a1 * (b1 * b1)) → 8 * (a2 * (b2 * b2)) ≤ 15 * 2 ^ k →
      f32Finite y0 ∧ 0 < f32Rat y0 ∧ (1 : Rat) / 2 ≤ f32Rat xn * (f32Rat y0 * f32Rat y0) ∧
        f32Rat xn * (f32Rat y0 * f32Rat y0) ≤ (15 : Rat) / 8 := fun ey fy a1 a2 b1 b2 k hyN hey1 hey2 hfy hk ha1 ha2 hb1 hb2 hL hH => by
    have ⟨hyf, hyr⟩ := hrat_eq y0 ey fy hyN hey1 hey2 hfy
    have hypos : 0 < f32Rat y0 := by rw [hyr]; exact Rat.mul_pos (by exact_mod_cast (by omega : 0 < 2 ^ 23 + fy)) (RatPow.two_zpow_pos _)
    have ⟨hloP, hhiP⟩ := rat_mul_sq_bounds (a := ((2 ^ 23 + fr : Nat) : Rat)) (a1 := (a1 : Rat)) (a2 := (a2 : Rat))
      (b := ((2 ^ 23 + fy : Nat) : Rat)) (b1 := (b1 : Rat)) (b2 := (b2 : Rat))
      Rat.natCast_nonneg Rat.natCast_nonneg (by exact_mod_cast ha1) (by exact_mod_cast ha2) (by exact_mod_cast hb1) (by exact_mod_cast hb2)
    have h2kp : (0 : Rat) < ((2 ^ k : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos k
    have hinv_nn : (0 : Rat) ≤ ((2 ^ k : Nat) : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h2kp)
    have hL' : (1 : Rat) / 2 ≤ (a1 : Rat) * ((b1 : Rat) * (b1 : Rat)) * ((2 ^ k : Nat) : Rat)⁻¹ := by
      have h1 : ((2 ^ k : Nat) : Rat) ≤ (2 : Rat) * ((a1 : Rat) * ((b1 : Rat) * (b1 : Rat))) := by exact_mod_cast hL
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 hinv_nn
      rw [Rat.mul_inv_cancel _ (by grind)] at h2; grind
    have hH' : (a2 : Rat) * ((b2 : Rat) * (b2 : Rat)) * ((2 ^ k : Nat) : Rat)⁻¹ ≤ (15 : Rat) / 8 := by
      have h1 : (8 : Rat) * ((a2 : Rat) * ((b2 : Rat) * (b2 : Rat))) ≤ (15 : Rat) * ((2 ^ k : Nat) : Rat) := by exact_mod_cast hH
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 hinv_nn
      rw [Rat.mul_assoc (15 : Rat), Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h2; grind
    refine ⟨hyf, hypos, ?_, ?_⟩
    · rw [hxnRat, hyr, hmul_id, hk, rat_two_zpow_neg]; exact Rat.le_trans hL' (Rat.mul_le_mul_of_nonneg_right hloP hinv_nn)
    · rw [hxnRat, hyr, hmul_id, hk, rat_two_zpow_neg]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hhiP hinv_nn) hH'
  by_cases hodd : be % 2 = 1
  · exact hcase (189 - be / 2) (2 ^ 22 + 3627654 - fr / 2) (2 ^ 23) (2 ^ 24) 12016262 16210566 71
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · by_cases hnb : fr / 2 ≤ 3627654
    · by_cases hhalf : fr ≤ 2 ^ 22
      · exact hcase (190 - be / 2) (3627654 - fr / 2) (2 ^ 23) 12582912 (2 ^ 23) 12016262 70
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
      · exact hcase (190 - be / 2) (3627654 - fr / 2) (2 ^ 23) 15643917 (2 ^ 23) 9919110 70
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact hcase (189 - be / 2) (2 ^ 23 + 3627654 - fr / 2) 15643918 (2 ^ 24) 16210566 (2 ^ 24) 72
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)

private theorem nr_poly_bounds {t : Rat} (hlo : (1 : Rat) / 2 ≤ t) (hhi : t ≤ (15 : Rat) / 8) :
    (267 : Rat) / 512 ≤ t * (((3 : Rat) / 2 - t / 2) * ((3 : Rat) / 2 - t / 2)) ∧
    t * (((3 : Rat) / 2 - t / 2) * ((3 : Rat) / 2 - t / 2)) ≤ 1 := by
  have hid : t * (((3 : Rat) / 2 - t / 2) * ((3 : Rat) / 2 - t / 2)) = 1 - (4 - t) * ((t - 1) * (t - 1)) / 4 := by grind
  rw [hid]
  have hsq_nn : 0 ≤ (t - 1) * (t - 1) := by
    by_cases h : 0 ≤ t - 1; · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -(t - 1) by grind) (show 0 ≤ -(t - 1) by grind); grind
  refine ⟨?_, by have := Rat.mul_nonneg (show 0 ≤ 4 - t by grind) hsq_nn; grind⟩
  have hmul : ∀ (c d : Rat), 0 ≤ d → 4 - t ≤ c → (t - 1).abs ≤ d → (4 - t) * ((t - 1) * (t - 1)) ≤ c * (d * d) := fun c d hd hc hab => by
    have hsq : (t - 1) * (t - 1) ≤ d * d := by
      have : ((t - 1) * (t - 1)).abs ≤ d * d := rat_mul_abs_le hab hab
      rwa [Rat.abs_of_nonneg hsq_nn] at this
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc hsq_nn) (Rat.mul_le_mul_of_nonneg_left hsq (by grind))
  by_cases h1 : t ≤ 1
  · have := hmul ((7 : Rat) / 2) ((1 : Rat) / 2) (by grind) (by grind) (by rw [rat_abs_le_iff]; grind); grind
  · by_cases h2 : t ≤ (3 : Rat) / 2
    · have := hmul 3 ((1 : Rat) / 2) (by grind) (by grind) (by rw [rat_abs_le_iff]; grind); grind
    · have := hmul ((5 : Rat) / 2) ((7 : Rat) / 8) (by grind) (by grind) (by rw [rat_abs_le_iff]; grind); grind

private theorem sq_rel_bracket {a b x lo hi : Rat} (ha : 0 < a) (hx : 0 < x)
    (herr : (b - a).abs ≤ a * ((1 : Rat) / 4194304))
    (hlo : lo ≤ a * a * x * (((4194303 : Rat) / 4194304) * ((4194303 : Rat) / 4194304)))
    (hhi : a * a * x * (((4194305 : Rat) / 4194304) * ((4194305 : Rat) / 4194304)) ≤ hi) :
    0 < b ∧ lo ≤ b * b * x ∧ b * b * x ≤ hi := by
  have hbL : a * ((4194303 : Rat) / 4194304) ≤ b := by have := rat_abs_le_iff.mp herr; grind
  have hbH : b ≤ a * ((4194305 : Rat) / 4194304) := by have := rat_abs_le_iff.mp herr; grind
  have hbPos : 0 < b := by have := Rat.mul_pos ha (show (0 : Rat) < 4194303 / 4194304 by grind); grind
  have ⟨hsqL, hsqH⟩ := rat_mul_sq_bounds (a := x) (a1 := x) (a2 := x) (Rat.le_of_lt hx)
    (Rat.le_of_lt (Rat.mul_pos ha (by grind))) Rat.le_refl Rat.le_refl hbL hbH
  refine ⟨hbPos, ?_, ?_⟩ <;> grind

private theorem tuckerman_nr_step {xn xhalf y : UInt32} (hxhF : f32Finite xhalf) (hyF : f32Finite y)
    (hxnLo : (2 : Rat) ^ (-125 : Int) ≤ f32Rat xn) (hxnHi : f32Rat xn < (2 : Rat) ^ (124 : Int))
    (hxhEq : f32Rat xhalf = -f32Rat xn / 2) (hyPos : 0 < f32Rat y)
    (htLo : (1 : Rat) / 2 ≤ f32Rat xn * (f32Rat y * f32Rat y)) (htHi : f32Rat xn * (f32Rat y * f32Rat y) ≤ (15 : Rat) / 8) :
    let r := fma32v (mul32v xhalf y) y 0x3F00_0000
    let y' := fma32v y r y
    f32Finite y' ∧ 0 < f32Rat y' ∧ (1 : Rat) / 2 ≤ f32Rat xn * (f32Rat y' * f32Rat y') ∧ f32Rat xn * (f32Rat y' * f32Rat y') ≤ (15 : Rat) / 8 := by
  dsimp only; let t := f32Rat xn * (f32Rat y * f32Rat y)
  have hxnPos : 0 < f32Rat xn := by have := RatPow.two_zpow_pos (-125 : Int); grind
  have hyHi : f32Rat y < (2 : Rat) ^ (63 : Int) := by
    apply Classical.byContradiction; intro hge
    have hySq := (rat_mul_sq_bounds (a := f32Rat xn) (a1 := (2 : Rat) ^ (-125 : Int)) (a2 := f32Rat xn)
      (b := f32Rat y) (b1 := (2 : Rat) ^ (63 : Int)) (b2 := f32Rat y)
      (RatPow.two_zpow_nonneg (-125)) (RatPow.two_zpow_nonneg 63) hxnLo Rat.le_refl (by grind) Rat.le_refl).1
    rw [← RatPow.two_zpow_add, ← RatPow.two_zpow_add, show (-125 : Int) + ((63 : Int) + 63) = 1 by rfl,
        show (2 : Rat) ^ (1 : Int) = 2 by decide] at hySq; grind
  have hyLo : (2 : Rat) ^ (-63 : Int) < f32Rat y := by
    apply Classical.byContradiction; intro hle
    have hlt : f32Rat xn * (f32Rat y * f32Rat y) < (2 : Rat) ^ (124 : Int) * ((2 : Rat) ^ (-63 : Int) * (2 : Rat) ^ (-63 : Int)) := by
      have hsq : f32Rat y * f32Rat y ≤ (2 : Rat) ^ (-63 : Int) * (2 : Rat) ^ (-63 : Int) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hyPos))
          (Rat.mul_le_mul_of_nonneg_left (by grind) (RatPow.two_zpow_nonneg (-63)))
      have h1 := Rat.mul_le_mul_of_nonneg_left hsq (Rat.le_of_lt hxnPos)
      have h2 := Rat.mul_lt_mul_of_pos_right hxnHi (Rat.mul_pos (RatPow.two_zpow_pos (-63)) (RatPow.two_zpow_pos (-63)))
      grind
    rw [← RatPow.two_zpow_add, ← RatPow.two_zpow_add, show (124 : Int) + ((-63 : Int) + -63) = -(2 : Nat) by rfl, rat_two_zpow_neg 2] at hlt; grind
  have hxyPos : 0 < f32Rat xn * f32Rat y := Rat.mul_pos hxnPos hyPos
  have hpExEq : f32Rat xhalf * f32Rat y = -(f32Rat xn * f32Rat y) / 2 := by rw [hxhEq]; grind
  have hpExAbs : (f32Rat xhalf * f32Rat y).abs = f32Rat xn * f32Rat y / 2 := by
    rw [hpExEq, show -(f32Rat xn * f32Rat y) / 2 = -(f32Rat xn * f32Rat y / 2) by grind, Rat.abs_neg, Rat.abs_of_nonneg (by grind)]
  have hxyHi : f32Rat xn * f32Rat y ≤ (2 : Rat) ^ (64 : Int) := by
    have h1 : f32Rat xn * f32Rat y * (2 : Rat) ^ (-63 : Int) ≤ t :=
      Rat.le_of_lt (by rw [show t = f32Rat xn * f32Rat y * f32Rat y by grind]; exact Rat.mul_lt_mul_of_pos_left hyLo hxyPos)
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 htHi) (RatPow.two_zpow_nonneg 63)
    rw [Rat.mul_assoc, ← RatPow.two_zpow_add, show (-63 : Int) + 63 = 0 by rfl, show (2 : Rat) ^ (0 : Int) = 1 by rfl, Rat.mul_one] at h2
    have h3 : (15 : Rat) / 8 * (2 : Rat) ^ (63 : Int) ≤ (2 : Rat) ^ (64 : Int) := by
      rw [show (64 : Int) = 1 + 63 by rfl, RatPow.two_zpow_add, show (2 : Rat) ^ (1 : Int) = 2 by decide]
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (RatPow.two_zpow_nonneg 63)
    exact Rat.le_trans h2 h3
  have hxyLo : (2 : Rat) ^ (-64 : Int) ≤ f32Rat xn * f32Rat y := by
    have h1 : t ≤ f32Rat xn * f32Rat y * (2 : Rat) ^ (63 : Int) :=
      Rat.le_of_lt (by rw [show t = f32Rat xn * f32Rat y * f32Rat y by grind]; exact Rat.mul_lt_mul_of_pos_left hyHi hxyPos)
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans htLo h1) (RatPow.two_zpow_nonneg (-63))
    rw [Rat.mul_assoc, ← RatPow.two_zpow_add, show (63 : Int) + -63 = 0 by rfl, show (2 : Rat) ^ (0 : Int) = 1 by rfl, Rat.mul_one] at h2
    have h3 : (2 : Rat) ^ (-64 : Int) ≤ (1 : Rat) / 2 * (2 : Rat) ^ (-63 : Int) := by
      rw [show (-64 : Int) = -1 + -63 by rfl, RatPow.two_zpow_add, show (-1 : Int) = -(1 : Nat) by rfl, rat_two_zpow_neg 1]
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (RatPow.two_zpow_nonneg (-63))
    exact Rat.le_trans h3 h2
  have hpLo : (2 : Rat) ^ (-65 : Int) ≤ (f32Rat xhalf * f32Rat y).abs := by
    rw [hpExAbs, show (-65 : Int) = -1 + -64 by rfl, RatPow.two_zpow_add, show (-1 : Int) = -(1 : Nat) by rfl, rat_two_zpow_neg 1]; grind
  have hpHi : (f32Rat xhalf * f32Rat y).abs ≤ Format.binary32.maxFiniteRat :=
    le_maxFinite_of_le_pow127 (Rat.le_trans (show (f32Rat xhalf * f32Rat y).abs ≤ (2 : Rat) ^ (64 : Int) by rw [hpExAbs]; grind)
      (RatPow.two_zpow_le_iff.mpr (by omega)))
  let p := mul32v xhalf y
  have ⟨hpF, hpErr⟩ := mul32v_rel_err hxhF hyF hpLo hpHi
  rw [hpExAbs] at hpErr
  have hpy_err : (f32Rat p * f32Rat y - (-t / 2)).abs ≤ (1 : Rat) / 2000000 := by
    have hfac : f32Rat p * f32Rat y - (-t / 2) = (f32Rat p - f32Rat xhalf * f32Rat y) * f32Rat y := by rw [hpExEq]; unfold t; grind
    rw [hfac, rat_abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hyPos)]
    have h1 := Rat.mul_le_mul_of_nonneg_right hpErr (Rat.le_of_lt hyPos)
    rw [show f32Rat xn * f32Rat y / 2 * ((1 : Rat) / 4194304) * f32Rat y = t / 2 * ((1 : Rat) / 4194304) by unfold t; grind] at h1; grind
  have hhf : f32Finite 0x3F00_0000 := by decide
  have hrEx_abs : (f32Rat p * f32Rat y + f32Rat 0x3F00_0000).abs ≤ 1 := by
    rw [f32Rat_half, rat_abs_le_iff]; have := rat_abs_le_iff.mp hpy_err; grind
  have h1m : (1 : Rat) ≤ Format.binary32.maxFiniteRat :=
    le_maxFinite_of_le_pow127 (by rw [show (1 : Rat) = (2 : Rat) ^ (0 : Int) by rfl]; exact RatPow.two_zpow_le_iff.mpr (by omega))
  let r := fma32v p y 0x3F00_0000
  have ⟨hrF, hrAE⟩ := fma32v_abs_err hpF hyF hhf (Rat.le_trans hrEx_abs h1m)
  have hrErr : (f32Rat r - ((1 : Rat) / 2 - t / 2)).abs ≤ (1 : Rat) / 1000000 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hrEx_abs (RatPow.two_zpow_nonneg (-23))
    rw [Rat.one_mul, f32Rat_half] at h1; rw [f32Rat_half] at hrAE
    rw [show (-23 : Int) = -(23 : Nat) by rfl, rat_two_zpow_neg 23] at hrAE h1
    rw [show (-149 : Int) = -(149 : Nat) by rfl, rat_two_zpow_neg 149] at hrAE
    have := rat_abs_le_iff.mp hrAE; have := rat_abs_le_iff.mp hpy_err; rw [rat_abs_le_iff]; grind
  let u := 1 + f32Rat r; have huLo : (1 : Rat) / 2 ≤ u := by unfold u; have := rat_abs_le_iff.mp hrErr; grind
  have huHi : u ≤ (4 : Rat) / 3 := by unfold u; have := rat_abs_le_iff.mp hrErr; grind
  have hy'ExEq : f32Rat y * f32Rat r + f32Rat y = f32Rat y * u := by unfold u; grind
  have hy'ExPos : 0 < f32Rat y * u := Rat.mul_pos hyPos (by grind)
  have hy'LoBd : (2 : Rat) ^ (-65 : Int) ≤ (f32Rat y * f32Rat r + f32Rat y).abs := by
    rw [hy'ExEq, Rat.abs_of_nonneg (Rat.le_of_lt hy'ExPos)]
    refine Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega : (-65 : Int) ≤ -64)) ?_
    rw [show (-64 : Int) = -63 + -1 by rfl, RatPow.two_zpow_add, show (-1 : Int) = -(1 : Nat) by rfl, rat_two_zpow_neg 1]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hyLo) (by grind))
      (Rat.mul_le_mul_of_nonneg_left (by grind : ((2 ^ 1 : Nat) : Rat)⁻¹ ≤ u) (Rat.le_of_lt hyPos))
  have hy'HiBd : (f32Rat y * f32Rat r + f32Rat y).abs ≤ Format.binary32.maxFiniteRat := by
    rw [hy'ExEq, Rat.abs_of_nonneg (Rat.le_of_lt hy'ExPos)]; apply le_maxFinite_of_le_pow127
    have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left huHi (Rat.le_of_lt hyPos)) (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hyHi) (by grind))
    have h2 : (2 : Rat) ^ (63 : Int) * ((4 : Rat) / 3) ≤ (2 : Rat) ^ (64 : Int) := by
      rw [show (64 : Int) = 63 + 1 by rfl, RatPow.two_zpow_add, show (2 : Rat) ^ (1 : Int) = 2 by decide]
      exact Rat.mul_le_mul_of_nonneg_left (by grind) (RatPow.two_zpow_nonneg 63)
    exact Rat.le_trans h1 (Rat.le_trans h2 (RatPow.two_zpow_le_iff.mpr (by omega)))
  let y' := fma32v y r y; have ⟨hy'F, hy'Err⟩ := fma32v_rel_err hyF hrF hyF hy'LoBd hy'HiBd
  rw [hy'ExEq, Rat.abs_of_nonneg (Rat.le_of_lt hy'ExPos)] at hy'Err
  let u0 := (3 : Rat) / 2 - t / 2; have hdiff : -(1 : Rat) / 1000000 ≤ u - u0 ∧ u - u0 ≤ (1 : Rat) / 1000000 := by
    unfold u u0; have := rat_abs_le_iff.mp hrErr; grind
  have huSqLo : u0 * u0 - (1 : Rat) / 200000 ≤ u * u := by
    have h1 := (rat_mul_sq_bounds (a := 1) (a1 := 1) (a2 := 1) (by grind) (by unfold u0; grind) Rat.le_refl Rat.le_refl (by grind : u0 - (1 : Rat) / 1000000 ≤ u) Rat.le_refl).1; unfold u0 at *; grind
  have huSqHi : u * u ≤ u0 * u0 + (1 : Rat) / 200000 := by
    have h1 := (rat_mul_sq_bounds (a := 1) (a1 := 1) (a2 := 1) (by grind) (by grind) Rat.le_refl Rat.le_refl Rat.le_refl (by grind : u ≤ u0 + (1 : Rat) / 1000000)).2; unfold u0 at *; grind
  have ⟨hpolyLo, hpolyHi⟩ := nr_poly_bounds htLo htHi
  have htuLo : (51 : Rat) / 100 ≤ t * (u * u) := by have := Rat.mul_le_mul_of_nonneg_left huSqLo (by grind : 0 ≤ t); grind
  have htuHi : t * (u * u) ≤ (11 : Rat) / 10 := by have := Rat.mul_le_mul_of_nonneg_left huSqHi (by grind : 0 ≤ t); grind
  have ⟨hy'Pos, hL, hH⟩ := sq_rel_bracket hy'ExPos hxnPos hy'Err (lo := (1 : Rat) / 2) (hi := (15 : Rat) / 8)
    (by rw [show (f32Rat y * u) * (f32Rat y * u) * f32Rat xn = t * (u * u) by unfold t; grind]; grind)
    (by rw [show (f32Rat y * u) * (f32Rat y * u) * f32Rat xn = t * (u * u) by unfold t; grind]; grind)
  exact ⟨hy'F, hy'Pos, by grind, by grind⟩

/-- **Universal Positive `rsqrtf` Finiteness & Accuracy Theorem (`rsqrtf_pos_finite_bounds`)**. -/
theorem rsqrtf_pos_finite_bounds (x : UInt32) (hx : f32Finite x) (hpos : 0 < f32Rat x) :
    f32Finite (rsqrtf x) ∧ 0 < f32Rat (rsqrtf x) ∧ (1 : Rat) / 4 ≤ f32Rat (rsqrtf x) * f32Rat (rsqrtf x) * f32Rat x ∧
    f32Rat (rsqrtf x) * f32Rat (rsqrtf x) * f32Rat x ≤ 2 := by
  have ⟨hsg, hbe, hdec, hbeOrFr⟩ := f32_pos_decode hx hpos
  dsimp only [rsqrtf]; split
  · exfalso; have := UInt32.le_iff_toNat_le.mp (IxFP.Transcendental.Domains.expf_nonpos_not_qnan x hx); have := UInt32.lt_iff_toNat_lt.mp ‹_›; omega
  · split
    · rename_i _ h0; exfalso
      have hmod : x.toNat % 2 ^ 31 = 0 := by
        have h1 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
        rw [UInt32.toNat_and, show (0x7FFF_FFFF : UInt32).toNat = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
      have : (fromBits32 x).bexp = 0 := by show (x.toNat / 2 ^ 23) % 2 ^ 8 = 0; omega
      have : (fromBits32 x).frac = 0 := by show x.toNat % 2 ^ 23 = 0; omega
      omega
    · split
      · rename_i _ _ hneg; exfalso; have hne : (x &&& 0x8000_0000) ≠ 0 := bne_iff_ne.mp hneg
        have hbit31 : x.toBitVec.getLsbD 31 = false := (IEEEFloat.Bits.sign_eq_getLsbD (fromBits32 x)).symm.trans hsg
        apply hne; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hmk : ∀ j : Fin 32, (0x8000_0000 : UInt32).toBitVec.getLsbD j.val = decide (j.val = 31) := by decide
        have hz : ∀ j : Fin 32, (0 : UInt32).toBitVec.getLsbD j.val = false := by decide
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hmk ⟨i, hi⟩, hz ⟨i, hi⟩]
        by_cases h31 : i = 31
        · subst h31; rw [hbit31]; rfl
        · simp [h31]
      · split
        · rename_i _ _ _ hinf; exfalso; have h' := beq_iff_eq.mp hinf; subst h'; exact absurd hx (by decide)
        · have hexpEq : ((x >>> 23) &&& 0xFF).toNat = (fromBits32 x).bexp := by
            rw [UInt32.toNat_and, UInt32.toNat_shiftRight, show (23 : UInt32).toNat % 32 = 23 by decide,
                Nat.shiftRight_eq_div_pow, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; rfl
          have hxLo149 : (2 : Rat) ^ (-149 : Int) ≤ f32Rat x := by
            unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
            have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
            simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi]
            have h1 : (1 : Rat) ≤ ((if (fromBits32 x).bexp = 0 then (fromBits32 x).frac else 2 ^ 23 + (fromBits32 x).frac : Nat) : Rat) := by split <;> exact_mod_cast (by omega)
            exact Rat.le_trans (by simpa using RatPow.two_zpow_le_iff.mpr (by omega : (-149 : Int) ≤ ((max (fromBits32 x).bexp 1 : Nat) : Int) - (127 : Nat) - (23 : Nat)))
              (Rat.mul_le_mul_of_nonneg_right h1 (RatPow.two_zpow_nonneg _))
          have hxHi128 : f32Rat x < (2 : Rat) ^ (128 : Int) := by
            by_cases hb0 : (fromBits32 x).bexp = 0
            · have := f32_bexp_lt2_rat_lt hdec (by omega); have : (2 : Rat) ^ (-125 : Int) ≤ (2 : Rat) ^ (128 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind
            · have := (f32_normal_rat_bounds hsg (by omega) hbe).2; have : (2 : Rat) ^ (((fromBits32 x).bexp : Int) - 126) ≤ (2 : Rat) ^ (128 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind
          let exp := (x >>> 23) &&& 0xFF
          have hexp : exp.toNat = (fromBits32 x).bexp := hexpEq
          have h2nat : (2 : UInt32).toNat = 2 := by decide
          have h250nat : (250 : UInt32).toNat = 250 := by decide
          let xn := if exp < 2 then mul32v x 0x4F80_0000 else if exp > 250 then mul32v x 0x3780_0000 else x
          let scaleOut : UInt32 := if exp < 2 then 0x4780_0000 else if exp > 250 then 0x3B80_0000 else 0x3F80_0000
          have hnorm : f32Finite xn ∧ f32Finite scaleOut ∧ 0 < f32Rat scaleOut ∧ (2 : Rat) ^ (-125 : Int) ≤ f32Rat xn ∧
              f32Rat xn < (2 : Rat) ^ (124 : Int) ∧ f32Rat xn = f32Rat x * (f32Rat scaleOut * f32Rat scaleOut) := by
            by_cases hlt2 : exp < 2
            · have hbeLt : (fromBits32 x).bexp < 2 := by have := UInt32.lt_iff_toNat_lt.mp hlt2; omega
              have hlo : (2 : Rat) ^ (-125 : Int) ≤ f32Rat x * (2 : Rat) ^ (32 : Int) := by
                have h1 := Rat.mul_le_mul_of_nonneg_right hxLo149 (RatPow.two_zpow_nonneg 32); rw [← RatPow.two_zpow_add] at h1; exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) h1
              have hhi : f32Rat x * (2 : Rat) ^ (32 : Int) < (2 : Rat) ^ (124 : Int) := by
                have h1 := Rat.mul_lt_mul_of_pos_right (f32_bexp_lt2_rat_lt hdec hbeLt) (RatPow.two_zpow_pos 32); rw [← RatPow.two_zpow_add] at h1
                have : (2 : Rat) ^ ((-125 : Int) + 32) ≤ (2 : Rat) ^ (124 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind
              have ⟨hxf, hxr⟩ := rsqrtf_scale_exact hx (by decide) hpos f32Rat_pow32 hlo hhi; simp only [xn, scaleOut, hlt2, ↓reduceIte]
              exact ⟨hxf, by decide, by rw [f32Rat_pow16]; exact RatPow.two_zpow_pos 16, by rw [hxr]; exact hlo, by rw [hxr]; exact hhi, by rw [hxr, f32Rat_pow16, ← RatPow.two_zpow_add]; rfl⟩
            · by_cases hgt250 : exp > 250
              · have hbeGt : 250 < (fromBits32 x).bexp := by have := UInt32.lt_iff_toNat_lt.mp hgt250; omega
                have hxGe : (2 : Rat) ^ (124 : Int) ≤ f32Rat x := Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) (f32_normal_rat_bounds hsg (by omega) hbe).1
                have hlo : (2 : Rat) ^ (-125 : Int) ≤ f32Rat x * (2 : Rat) ^ (-16 : Int) := by
                  have h1 := Rat.mul_le_mul_of_nonneg_right hxGe (RatPow.two_zpow_nonneg (-16)); rw [← RatPow.two_zpow_add] at h1; exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) h1
                have hhi : f32Rat x * (2 : Rat) ^ (-16 : Int) < (2 : Rat) ^ (124 : Int) := by
                  have h1 := Rat.mul_lt_mul_of_pos_right hxHi128 (RatPow.two_zpow_pos (-16)); rw [← RatPow.two_zpow_add] at h1
                  have : (2 : Rat) ^ ((128 : Int) + -16) ≤ (2 : Rat) ^ (124 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind
                have ⟨hxf, hxr⟩ := rsqrtf_scale_exact hx (by decide) hpos f32Rat_powNeg16 hlo hhi; simp only [xn, scaleOut, hlt2, hgt250, ↓reduceIte]
                exact ⟨hxf, by decide, by rw [f32Rat_powNeg8]; exact RatPow.two_zpow_pos (-8), by rw [hxr]; exact hlo, by rw [hxr]; exact hhi, by rw [hxr, f32Rat_powNeg8, ← RatPow.two_zpow_add]; rfl⟩
              · have hbeLo : 2 ≤ (fromBits32 x).bexp := by have := mt UInt32.lt_iff_toNat_lt.mpr hlt2; omega
                have hbeHi : (fromBits32 x).bexp ≤ 250 := by have := mt UInt32.lt_iff_toNat_lt.mpr hgt250; omega
                have ⟨hxLo, hxHi⟩ := f32_normal_rat_bounds hsg (by omega) hbe; simp only [xn, scaleOut, hlt2, hgt250, ↓reduceIte]
                refine ⟨hx, by decide, by rw [f32Rat_one]; grind, Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) hxLo, ?_, by rw [f32Rat_one]; grind⟩
                have : (2 : Rat) ^ (((fromBits32 x).bexp : Int) - 126) ≤ (2 : Rat) ^ (124 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind
          obtain ⟨hxnF, hscF, hscPos, hxnLo, hxnHi, hxnEq⟩ := hnorm
          have ⟨hxnSg, hxnBeLo, hxnBeHi⟩ := f32_bexp_range_of_rat hxnF hxnLo hxnHi
          have hxh : f32Finite (mul32v xn 0xBF00_0000) ∧ f32Rat (mul32v xn 0xBF00_0000) = -f32Rat xn / 2 := by
            have hnhF : f32Finite 0xBF00_0000 := by decide
            have hxnPos : 0 < f32Rat xn := by have := RatPow.two_zpow_pos (-125); grind
            have hrep : Representable Format.binary32 (-f32Rat xn / 2) := by
              have hne_abs : (-f32Rat xn / 2).abs = f32Rat xn * (2 : Rat) ^ (-1 : Int) := by
                rw [show -f32Rat xn / 2 = -(f32Rat xn / 2) by grind, Rat.abs_neg, Rat.abs_of_nonneg (by grind), show (-1 : Int) = -(1 : Nat) by rfl, rat_two_zpow_neg 1, Rat.div_def]; rfl
              have hmax : (-f32Rat xn / 2).abs ≤ Format.binary32.maxFiniteRat :=
                le_maxFinite_of_le_pow127 (Rat.le_trans (show (-f32Rat xn / 2).abs ≤ (2 : Rat) ^ (124 : Int) by rw [hne_abs, show (-1 : Int) = -(1 : Nat) by rfl, rat_two_zpow_neg 1]; grind) (RatPow.two_zpow_le_iff.mpr (by omega)))
              obtain ⟨m, Q, hmq, hm, _⟩ := (Grid.onGrid_iff_natMul Format.binary32_wf hxnPos).mp (onGrid_of_f32Finite hxnF).1
              have hQge : -148 ≤ Q := by
                have hm_lt : (m : Rat) < (2 : Rat) ^ (24 : Int) := by rw [show (2 : Rat) ^ (24 : Int) = ((2 ^ 24 : Nat) : Rat) by decide]; exact_mod_cast hm
                have hprod : f32Rat xn < (2 : Rat) ^ ((24 : Int) + Q) := by rw [hmq, RatPow.two_zpow_add]; exact Rat.mul_lt_mul_of_pos_right hm_lt (RatPow.two_zpow_pos _)
                have := RatPow.two_zpow_lt_iff.mp (by grind : (2 : Rat) ^ (-125 : Int) < (2 : Rat) ^ ((24 : Int) + Q)); omega
              have hog : OnGrid Format.binary32 (-f32Rat xn / 2) := by
                apply Grid.onGrid_abs.mp; rw [hne_abs, hmq, Rat.mul_assoc, ← RatPow.two_zpow_add]
                exact Grid.onGrid_natMul_lt Format.binary32_wf hm (by show -149 ≤ Q + (-1 : Int); omega)
              exact IEEEFloat.representable_of_onGrid Format.binary32_wf hog hmax
            unfold f32Finite f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite hxnF hnhF]
            have hrw : (decode (fromBits32 xn)).rat * (decode (fromBits32 0xBF00_0000)).rat = -f32Rat xn / 2 := by
              rw [show (decode (fromBits32 0xBF00_0000)).rat = -(1 : Rat) / 2 from f32Rat_negHalf]; unfold f32Rat; grind
            rw [hrw]; exact finite_f32_exact_of_rep hrep
          have ⟨hy0F, hy0Pos, ht0Lo, ht0Hi⟩ := quake_seed_bounds xn hxnSg hxnBeLo hxnBeHi
          have ⟨hy1F, hy1Pos, ht1Lo, ht1Hi⟩ := tuckerman_nr_step hxh.1 hy0F hxnLo hxnHi hxh.2 hy0Pos ht0Lo ht0Hi
          have ⟨hy2F, hy2Pos, ht2Lo, ht2Hi⟩ := tuckerman_nr_step hxh.1 hy1F hxnLo hxnHi hxh.2 hy1Pos ht1Lo ht1Hi
          have ⟨hy3F, hy3Pos, ht3Lo, ht3Hi⟩ := tuckerman_nr_step hxh.1 hy2F hxnLo hxnHi hxh.2 hy2Pos ht2Lo ht2Hi
          let xhalf := mul32v xn 0xBF00_0000; let y0 := (0x5F37_5A86 : UInt32) - (xn >>> 1)
          let y1 := fma32v y0 (fma32v (mul32v xhalf y0) y0 0x3F00_0000) y0
          let y2 := fma32v y1 (fma32v (mul32v xhalf y1) y1 0x3F00_0000) y1
          let y3 := fma32v y2 (fma32v (mul32v xhalf y2) y2 0x3F00_0000) y2; let out := mul32v y3 scaleOut
          have hprodPos : 0 < f32Rat y3 * f32Rat scaleOut := Rat.mul_pos hy3Pos hscPos
          have hprodSqEq : (f32Rat y3 * f32Rat scaleOut) * (f32Rat y3 * f32Rat scaleOut) * f32Rat x = f32Rat xn * (f32Rat y3 * f32Rat y3) := by rw [hxnEq]; grind
          have hprodHi : f32Rat y3 * f32Rat scaleOut < (2 : Rat) ^ (76 : Int) := by
            apply Classical.byContradiction; intro hge
            have h1 := (rat_mul_sq_bounds (a := f32Rat x) (a1 := (2 : Rat) ^ (-149 : Int)) (a2 := f32Rat x)
              (b := f32Rat y3 * f32Rat scaleOut) (b1 := (2 : Rat) ^ (76 : Int)) (b2 := f32Rat y3 * f32Rat scaleOut)
              (RatPow.two_zpow_nonneg (-149)) (RatPow.two_zpow_nonneg 76) hxLo149 Rat.le_refl (by grind) Rat.le_refl).1
            rw [← RatPow.two_zpow_add, ← RatPow.two_zpow_add, show (-149 : Int) + ((76 : Int) + 76) = 3 by rfl, show (2 : Rat) ^ (3 : Int) = 8 by decide] at h1; grind
          have hprodLo : (2 : Rat) ^ (-65 : Int) < f32Rat y3 * f32Rat scaleOut := by
            apply Classical.byContradiction; intro hle
            have hsq : (f32Rat y3 * f32Rat scaleOut) * (f32Rat y3 * f32Rat scaleOut) ≤ (2 : Rat) ^ (-130 : Int) := by
              rw [show (-130 : Int) = -65 + -65 by rfl, RatPow.two_zpow_add]
              exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hprodPos)) (Rat.mul_le_mul_of_nonneg_left (by grind) (RatPow.two_zpow_nonneg (-65)))
            have h1 := Rat.mul_le_mul_of_nonneg_right hsq (Rat.le_of_lt hpos); have h2 := Rat.mul_lt_mul_of_pos_left hxHi128 (RatPow.two_zpow_pos (-130))
            rw [← RatPow.two_zpow_add, show (-130 : Int) + 128 = -(2 : Nat) by rfl, rat_two_zpow_neg 2] at h2; grind
          have hprodMax : (f32Rat y3 * f32Rat scaleOut).abs ≤ Format.binary32.maxFiniteRat := by
            rw [Rat.abs_of_nonneg (Rat.le_of_lt hprodPos)]
            exact le_maxFinite_of_le_pow127 (Rat.le_trans (Rat.le_of_lt hprodHi) (RatPow.two_zpow_le_iff.mpr (by omega)))
          have ⟨houtF, houtErr⟩ := mul32v_rel_err hy3F hscF (by rw [Rat.abs_of_nonneg (Rat.le_of_lt hprodPos)]; exact Rat.le_of_lt hprodLo) hprodMax
          rw [Rat.abs_of_nonneg (Rat.le_of_lt hprodPos)] at houtErr
          have ⟨houtPos, hL, hH⟩ := sq_rel_bracket hprodPos hpos houtErr (lo := (1 : Rat) / 4) (hi := 2) (by rw [hprodSqEq]; grind) (by rw [hprodSqEq]; grind)
          show f32Finite out ∧ 0 < f32Rat out ∧ (1 : Rat) / 4 ≤ f32Rat out * f32Rat out * f32Rat x ∧ f32Rat out * f32Rat out * f32Rat x ≤ 2
          exact ⟨houtF, houtPos, hL, hH⟩

/-! ## Headline End-to-End `RMSNorm` Finiteness & No-NaN Theorems -/

/-- **Headline `RMSNorm` Finiteness & No-NaN Theorem (`rmsnorm_finite_noNaN`)**. -/
theorem rmsnorm_finite_noNaN (x weight : Array UInt32) (eps : UInt32) (d E E_inv : Nat) (M_w : Rat)
    (hszX : x.size = d) (hszW : weight.size = d) (hd1 : 1 ≤ d) (hdMax : d ≤ 2 ^ 24) (hE : E ≤ 50)
    (hx : ∀ i (hi : i < d), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ (2 : Rat) ^ (E : Int))
    (hw : ∀ i (hi : i < d), f32Finite weight[i] ∧ (f32Rat weight[i]).abs ≤ M_w)
    (hepsF : f32Finite eps) (hepsPos : 0 < f32Rat eps) (hepsMax : f32Rat eps ≤ (2 : Rat) ^ (120 : Int))
    (hInvBd : 2 ≤ (2 : Rat) ^ (E_inv : Int) * (2 : Rat) ^ (E_inv : Int) * f32Rat eps)
    (hStep1 : (2 : Rat) ^ ((E + E_inv : Nat) : Int) ≤ Format.binary32.maxFiniteRat)
    (hStep2 : (2 : Rat) ^ ((E + E_inv : Nat) : Int) * M_w ≤ Format.binary32.maxFiniteRat) :
    ∀ i (hi : i < (rmsnormRowF32 x weight eps).size),
      f32Finite (rmsnormRowF32 x weight eps)[i] ∧ (fromBits32 (rmsnormRowF32 x weight eps)[i]).isNaN = false ∧
      (fromBits32 (rmsnormRowF32 x weight eps)[i]).isInf = false ∧ noSNaN (fromBits32 (rmsnormRowF32 x weight eps)[i]) := by
  intro i hi; have hiD : i < d := by rw [rmsnormRowF32_size, hszX, hszW, Nat.min_self] at hi; exact hi
  have ⟨hargF, hargGe, hargPos, _, _, _⟩ := rmsnorm_arg_ge_eps x eps (by omega) (by omega) E hE (fun j hj => hx j (by omega)) hepsF hepsPos hepsMax
  have ⟨hinvF, hinvPos, _, hinvSqLe⟩ := rsqrtf_pos_finite_bounds (rmsnormArgF32 x eps) hargF hargPos
  have hinvLe : f32Rat (rsqrtf (rmsnormArgF32 x eps)) ≤ (2 : Rat) ^ (E_inv : Int) := by
    apply Classical.byContradiction; intro hgt
    have hgt' : (2 : Rat) ^ (E_inv : Int) < f32Rat (rsqrtf (rmsnormArgF32 x eps)) := by grind
    have hsq : (2 : Rat) ^ (E_inv : Int) * (2 : Rat) ^ (E_inv : Int) < f32Rat (rsqrtf (rmsnormArgF32 x eps)) * f32Rat (rsqrtf (rmsnormArgF32 x eps)) := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hgt') (RatPow.two_zpow_nonneg (E_inv : Int)); have := Rat.mul_lt_mul_of_pos_left hgt' hinvPos; grind
    have := Rat.mul_lt_mul_of_pos_right hsq hepsPos
    have := Rat.mul_le_mul_of_nonneg_left hargGe (Rat.mul_nonneg (Rat.le_of_lt hinvPos) (Rat.le_of_lt hinvPos)); grind
  have ⟨hxf, hxb⟩ := hx i hiD; have ⟨hwf, hwb⟩ := hw i hiD
  have hinvAbs : (f32Rat (rsqrtf (rmsnormArgF32 x eps))).abs ≤ (2 : Rat) ^ (E_inv : Int) := by rw [Rat.abs_of_nonneg (Rat.le_of_lt hinvPos)]; exact hinvLe
  have hprod1 : (f32Rat x[i] * f32Rat (rsqrtf (rmsnormArgF32 x eps))).abs ≤ (2 : Rat) ^ ((E + E_inv : Nat) : Int) := by
    have := rat_mul_abs_le hxb hinvAbs; rwa [← RatPow.two_zpow_add, show (E : Int) + (E_inv : Int) = ((E + E_inv : Nat) : Int) by omega] at this
  have ⟨hm1F, hm1B⟩ := mul32v_abs_le hxf hinvF (onGrid_pow2 ((E + E_inv : Nat) : Int) (by omega)) hStep1 hprod1
  have hm2F : f32Finite (mul32v (mul32v x[i] (rsqrtf (rmsnormArgF32 x eps))) weight[i]) :=
    (mul32v_abs_le hm1F hwf onGrid_maxFinite Rat.le_refl (Rat.le_trans (rat_mul_abs_le hm1B hwb) hStep2)).1
  have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hElem : (rmsnormRowF32 x weight eps)[i] = mul32v (mul32v x[i] (rsqrtf (rmsnormArgF32 x eps))) weight[i] := by
    unfold rmsnormRowF32; simp only [hszX, hszW, Nat.min_self, hd0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Array.getElem_ofFn]
  rw [hElem]; exact finite_post hm2F

/-- Standard-ML corollary of `rmsnorm_finite_noNaN`: `|x[i]|, |w[i]| ≤ 2^40`, `2^(-60) ≤ eps ≤ 2^120`. -/
theorem rmsnorm_finite_noNaN_std (x weight : Array UInt32) (eps : UInt32) (d : Nat)
    (hszX : x.size = d) (hszW : weight.size = d) (hd1 : 1 ≤ d) (hdMax : d ≤ 2 ^ 24)
    (hx : ∀ i (hi : i < d), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ (2 : Rat) ^ (40 : Int))
    (hw : ∀ i (hi : i < d), f32Finite weight[i] ∧ (f32Rat weight[i]).abs ≤ (2 : Rat) ^ (40 : Int))
    (hepsF : f32Finite eps) (hepsLo : (2 : Rat) ^ (-60 : Int) ≤ f32Rat eps) (hepsHi : f32Rat eps ≤ (2 : Rat) ^ (120 : Int)) :
    ∀ i (hi : i < (rmsnormRowF32 x weight eps).size),
      f32Finite (rmsnormRowF32 x weight eps)[i] ∧ (fromBits32 (rmsnormRowF32 x weight eps)[i]).isNaN = false ∧
      (fromBits32 (rmsnormRowF32 x weight eps)[i]).isInf = false ∧ noSNaN (fromBits32 (rmsnormRowF32 x weight eps)[i]) := by
  apply rmsnorm_finite_noNaN x weight eps d 40 31 ((2 : Rat) ^ (40 : Int)) hszX hszW hd1 hdMax (by decide)
    hx hw hepsF (by have := RatPow.two_zpow_pos (-60 : Int); grind) hepsHi
  · have h1 := Rat.mul_le_mul_of_nonneg_left hepsLo (Rat.mul_nonneg (RatPow.two_zpow_nonneg 31) (RatPow.two_zpow_nonneg 31))
    have h2 : (2 : Rat) ^ (31 : Int) * (2 : Rat) ^ (31 : Int) * (2 : Rat) ^ (-60 : Int) = (2 : Rat) ^ (2 : Int) := by rw [← RatPow.two_zpow_add, ← RatPow.two_zpow_add]; rfl
    rw [h2, show (2 : Rat) ^ (2 : Int) = 4 by decide] at h1; grind
  · exact le_maxFinite_of_le_pow127 (RatPow.two_zpow_le_iff.mpr (by decide))
  · rw [← RatPow.two_zpow_add]; exact le_maxFinite_of_le_pow127 (RatPow.two_zpow_le_iff.mpr (by decide))

end RMSNorm
end IxNN
