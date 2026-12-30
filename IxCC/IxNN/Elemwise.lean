/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP

/-!
# `IxNN.Elemwise`: Batch-Invariant Elementwise & Activation Kernels

Pure-Lean bit-deterministic row-wise and batch-wise `F32` elementwise and
activation kernels built strictly over `IxFP.Word` and `IxFP.Transcendental.FastNN`
(zero Mathlib, zero `Float32`, zero `libm`, zero `@[extern]`):

* `addResidualF32` / `addResidualBatchF32`: residual vector addition `x + r`.
* `mulElemF32` / `mulElemBatchF32`: Hadamard elementwise product `x * y`.
* `siluRowF32` / `siluBatchF32`: overflow-free, `-∞`-guarded `siluf`.
* `geluRowF32` / `geluBatchF32`: cancellation-free, `-∞`-guarded Hendrycks `geluf`.
* `tanhRowF32` / `tanhBatchF32`: branchless `tanhf`.
* `swigluRowF32` / `swigluBatchF32`: gated activation `siluf(gate) * up`.

Proves:
* `elemwise_batch_invariant`: extracting token `b < B` from any `B`-token batch
  produces bit-identical `Array UInt32` to single-token `B = 1` execution for all 6 kernels.
* `elemwise_batch_chunk_invariant` & `elemwise_binary_batch_chunk_invariant`: arbitrary
  batch chunking produces bit-identical output.
* `addResidual_finite`, `mulElem_finite`, `siluf_finite`, `siluRow_finite`,
  `tanhf_finite`, `tanhRow_finite`, `geluf_finite`, `geluRow_finite`, and
  `swiglu_finite_of_finite`: strict finiteness preservation (`isFinite = true`,
  `isNaN = false`, `isInf = false`, `noSNaN`).
-/

namespace IxNN
namespace Elemwise

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Bridge

/-! ## Row Extraction, Flat Batch Helpers, & Elementwise Kernels -/

@[inline] def extractRowF32 (xs : Array UInt32) (d b : Nat) : Array UInt32 :=
  xs.extract (b * d) (b * d + d)

@[inline] def concatRowsF32 (rows : Array (Array UInt32)) : Array UInt32 :=
  rows.foldl (· ++ ·) #[]

def batchUnaryF32 (rowFn : Array UInt32 → Array UInt32) (xs : Array UInt32) (B d : Nat) : Array UInt32 :=
  concatRowsF32 (Array.ofFn (n := B) fun b => rowFn (extractRowF32 xs d b.val))

def batchBinaryF32 (rowFn : Array UInt32 → Array UInt32 → Array UInt32)
    (xs ys : Array UInt32) (B d : Nat) : Array UInt32 :=
  concatRowsF32 (Array.ofFn (n := B) fun b =>
    rowFn (extractRowF32 xs d b.val) (extractRowF32 ys d b.val))

def addResidualF32 (x r : Array UInt32) : Array UInt32 :=
  Array.ofFn (n := min x.size r.size) fun i => add32v x[i.val] r[i.val]

def mulElemF32 (x y : Array UInt32) : Array UInt32 :=
  Array.ofFn (n := min x.size y.size) fun i => mul32v x[i.val] y[i.val]

def siluRowF32 (x : Array UInt32) : Array UInt32 := x.map siluf
def geluRowF32 (x : Array UInt32) : Array UInt32 := x.map geluf
def tanhRowF32 (x : Array UInt32) : Array UInt32 := x.map tanhf

def swigluRowF32 (gate up : Array UInt32) : Array UInt32 :=
  Array.ofFn (n := min gate.size up.size) fun i => mul32v (siluf gate[i.val]) up[i.val]

def addResidualBatchF32 (xs rs : Array UInt32) (B d : Nat) : Array UInt32 := batchBinaryF32 addResidualF32 xs rs B d
def mulElemBatchF32 (xs ys : Array UInt32) (B d : Nat) : Array UInt32 := batchBinaryF32 mulElemF32 xs ys B d
def siluBatchF32 (xs : Array UInt32) (B d : Nat) : Array UInt32 := batchUnaryF32 siluRowF32 xs B d
def geluBatchF32 (xs : Array UInt32) (B d : Nat) : Array UInt32 := batchUnaryF32 geluRowF32 xs B d
def tanhBatchF32 (xs : Array UInt32) (B d : Nat) : Array UInt32 := batchUnaryF32 tanhRowF32 xs B d
def swigluBatchF32 (gates ups : Array UInt32) (B d : Nat) : Array UInt32 := batchBinaryF32 swigluRowF32 gates ups B d

theorem swigluRowF32_eq_mul_silu (gate up : Array UInt32) :
    swigluRowF32 gate up = mulElemF32 (siluRowF32 gate) up := by
  apply Array.ext
  · simp [swigluRowF32, mulElemF32, siluRowF32]
  · intro i _ _; simp [swigluRowF32, mulElemF32, siluRowF32]

@[simp] theorem addResidualF32_size (x r : Array UInt32) : (addResidualF32 x r).size = min x.size r.size := by simp [addResidualF32]
@[simp] theorem mulElemF32_size (x y : Array UInt32) : (mulElemF32 x y).size = min x.size y.size := by simp [mulElemF32]
@[simp] theorem siluRowF32_size (x : Array UInt32) : (siluRowF32 x).size = x.size := by simp [siluRowF32]
@[simp] theorem geluRowF32_size (x : Array UInt32) : (geluRowF32 x).size = x.size := by simp [geluRowF32]
@[simp] theorem tanhRowF32_size (x : Array UInt32) : (tanhRowF32 x).size = x.size := by simp [tanhRowF32]
@[simp] theorem swigluRowF32_size (gate up : Array UInt32) : (swigluRowF32 gate up).size = min gate.size up.size := by simp [swigluRowF32]

/-! ## Batch & Chunk-Split Invariance Proofs -/

theorem extractRowF32_size {xs : Array UInt32} {B d b : Nat} (hsz : xs.size = B * d) (hb : b < B) :
    (extractRowF32 xs d b).size = d := by
  unfold extractRowF32; rw [Array.size_extract]
  have hle : b * d + d ≤ B * d := by calc b * d + d = (b + 1) * d := by rw [Nat.succ_mul]
                                       _ ≤ B * d := Nat.mul_le_mul_right d hb
  omega
theorem extractRowF32_self {row : Array UInt32} {d : Nat} (hsz : row.size = d) :
    extractRowF32 row d 0 = row := by
  unfold extractRowF32; simp only [Nat.zero_mul, Nat.zero_add, ← hsz]; apply Array.ext <;> simp
private theorem list_foldl_append_acc (rs : List (Array UInt32)) (acc : Array UInt32) :
    rs.foldl (· ++ ·) acc = acc ++ rs.foldl (· ++ ·) #[] := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rest ih => simp only [List.foldl_cons]; rw [ih (acc ++ r), ih (#[] ++ r), Array.empty_append, Array.append_assoc]
private theorem array_extract_append_left (a b : Array UInt32) : (a ++ b).extract 0 a.size = a := by
  apply Array.ext
  · simp
  · intro i _ _; rw [Array.getElem_extract, Array.getElem_append_left (by omega)]; simp
private theorem array_extract_append_right (a b : Array UInt32) (lo hi : Nat) (hlo : a.size ≤ lo) (hhi : lo ≤ hi) :
    (a ++ b).extract lo hi = b.extract (lo - a.size) (hi - a.size) := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i _ _; rw [Array.getElem_extract, Array.getElem_extract, Array.getElem_append_right (by omega)]; congr 1; omega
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
theorem concatRowsF32_append (rows₁ rows₂ : Array (Array UInt32)) :
    concatRowsF32 (rows₁ ++ rows₂) = concatRowsF32 rows₁ ++ concatRowsF32 rows₂ := by
  unfold concatRowsF32
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append, list_foldl_append_acc]
theorem extractRowF32_concatRowsF32 (rows : Array (Array UInt32)) (d b : Nat)
    (h : ∀ k (hk : k < rows.size), rows[k].size = d) (hb : b < rows.size) :
    extractRowF32 (concatRowsF32 rows) d b = rows[b] := by
  unfold concatRowsF32; rw [← Array.foldl_toList]
  have hlist : ∀ r ∈ rows.toList, r.size = d := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr; exact h k (by simpa using hk)
  have hres := list_foldl_append_extract rows.toList d b hlist (by simpa using hb)
  rw [Array.getElem_toList] at hres; exact hres
private theorem ofFn_one {α : Type} (f : Fin 1 → α) : Array.ofFn f = #[f ⟨0, by decide⟩] :=
  Array.ext (by simp) (fun i hi _ => by have : i = 0 := by simp at hi; omega
                                        subst this; simp)
theorem batchUnaryF32_singleton (rowFn : Array UInt32 → Array UInt32) (row : Array UInt32) (d : Nat) (hsz : row.size = d) :
    batchUnaryF32 rowFn row 1 d = rowFn row := by
  unfold batchUnaryF32 concatRowsF32; rw [ofFn_one, extractRowF32_self hsz]; simp
theorem batchBinaryF32_singleton (rowFn : Array UInt32 → Array UInt32 → Array UInt32)
    (row1 row2 : Array UInt32) (d : Nat) (hsz1 : row1.size = d) (hsz2 : row2.size = d) :
    batchBinaryF32 rowFn row1 row2 1 d = rowFn row1 row2 := by
  unfold batchBinaryF32 concatRowsF32; rw [ofFn_one, extractRowF32_self hsz1, extractRowF32_self hsz2]; simp

theorem elemwise_unary_batch_invariant (rowFn : Array UInt32 → Array UInt32) (hRowSize : ∀ r, (rowFn r).size = r.size)
    (xs : Array UInt32) (B d b : Nat) (hsz : xs.size = B * d) (hb : b < B) :
    extractRowF32 (batchUnaryF32 rowFn xs B d) d b = batchUnaryF32 rowFn (extractRowF32 xs d b) 1 d ∧
    extractRowF32 (batchUnaryF32 rowFn xs B d) d b = rowFn (extractRowF32 xs d b) := by
  have hall : ∀ k (hk : k < (Array.ofFn (n := B) fun idx => rowFn (extractRowF32 xs d idx.val)).size),
      (Array.ofFn (n := B) fun idx => rowFn (extractRowF32 xs d idx.val))[k].size = d := by
    intro k hk; simp only [Array.size_ofFn] at hk
    simp only [Array.getElem_ofFn, hRowSize]; exact extractRowF32_size hsz hk
  have hex : extractRowF32 (batchUnaryF32 rowFn xs B d) d b = rowFn (extractRowF32 xs d b) := by
    unfold batchUnaryF32; rw [extractRowF32_concatRowsF32 _ d b hall (by simpa using hb)]; simp
  exact ⟨by rw [hex, batchUnaryF32_singleton rowFn _ d (extractRowF32_size hsz hb)], hex⟩

theorem elemwise_binary_batch_invariant (rowFn : Array UInt32 → Array UInt32 → Array UInt32)
    (hRowSize : ∀ r1 r2, (rowFn r1 r2).size = min r1.size r2.size)
    (xs ys : Array UInt32) (B d b : Nat) (hszX : xs.size = B * d) (hszY : ys.size = B * d) (hb : b < B) :
    extractRowF32 (batchBinaryF32 rowFn xs ys B d) d b =
      batchBinaryF32 rowFn (extractRowF32 xs d b) (extractRowF32 ys d b) 1 d ∧
    extractRowF32 (batchBinaryF32 rowFn xs ys B d) d b = rowFn (extractRowF32 xs d b) (extractRowF32 ys d b) := by
  have hall : ∀ k (hk : k < (Array.ofFn (n := B) fun idx =>
      rowFn (extractRowF32 xs d idx.val) (extractRowF32 ys d idx.val)).size),
      (Array.ofFn (n := B) fun idx => rowFn (extractRowF32 xs d idx.val) (extractRowF32 ys d idx.val))[k].size = d := by
    intro k hk; simp only [Array.size_ofFn] at hk
    simp only [Array.getElem_ofFn, hRowSize, extractRowF32_size hszX hk, extractRowF32_size hszY hk, Nat.min_self]
  have hex : extractRowF32 (batchBinaryF32 rowFn xs ys B d) d b = rowFn (extractRowF32 xs d b) (extractRowF32 ys d b) := by
    unfold batchBinaryF32; rw [extractRowF32_concatRowsF32 _ d b hall (by simpa using hb)]; simp
  exact ⟨by rw [hex, batchBinaryF32_singleton rowFn _ _ d (extractRowF32_size hszX hb) (extractRowF32_size hszY hb)], hex⟩

/-- **Headline Elementwise Batch-Invariance Theorem (`elemwise_batch_invariant`)**. -/
theorem elemwise_batch_invariant (xs ys : Array UInt32) (B d b : Nat)
    (hszX : xs.size = B * d) (hszY : ys.size = B * d) (hb : b < B) :
    extractRowF32 (addResidualBatchF32 xs ys B d) d b =
      addResidualBatchF32 (extractRowF32 xs d b) (extractRowF32 ys d b) 1 d ∧
    extractRowF32 (mulElemBatchF32 xs ys B d) d b =
      mulElemBatchF32 (extractRowF32 xs d b) (extractRowF32 ys d b) 1 d ∧
    extractRowF32 (siluBatchF32 xs B d) d b = siluBatchF32 (extractRowF32 xs d b) 1 d ∧
    extractRowF32 (geluBatchF32 xs B d) d b = geluBatchF32 (extractRowF32 xs d b) 1 d ∧
    extractRowF32 (tanhBatchF32 xs B d) d b = tanhBatchF32 (extractRowF32 xs d b) 1 d ∧
    extractRowF32 (swigluBatchF32 xs ys B d) d b =
      swigluBatchF32 (extractRowF32 xs d b) (extractRowF32 ys d b) 1 d :=
  ⟨(elemwise_binary_batch_invariant addResidualF32 addResidualF32_size xs ys B d b hszX hszY hb).1,
   (elemwise_binary_batch_invariant mulElemF32 mulElemF32_size xs ys B d b hszX hszY hb).1,
   (elemwise_unary_batch_invariant siluRowF32 siluRowF32_size xs B d b hszX hb).1,
   (elemwise_unary_batch_invariant geluRowF32 geluRowF32_size xs B d b hszX hb).1,
   (elemwise_unary_batch_invariant tanhRowF32 tanhRowF32_size xs B d b hszX hb).1,
   (elemwise_binary_batch_invariant swigluRowF32 swigluRowF32_size xs ys B d b hszX hszY hb).1⟩

private theorem extractRowF32_append_left {xs₁ xs₂ : Array UInt32} {B₁ d b : Nat}
    (hsz1 : xs₁.size = B₁ * d) (hb : b < B₁) : extractRowF32 (xs₁ ++ xs₂) d b = extractRowF32 xs₁ d b := by
  unfold extractRowF32
  have hle : b * d + d ≤ xs₁.size := by rw [hsz1]; calc b * d + d = (b + 1) * d := by rw [Nat.succ_mul]
                                                        _ ≤ B₁ * d := Nat.mul_le_mul_right d hb
  exact Array.ext (by simp only [Array.size_extract, Array.size_append]; omega)
    (fun i _ hi2 => by rw [Array.getElem_extract, Array.getElem_extract, Array.getElem_append_left (by simp at hi2; omega)])
private theorem extractRowF32_append_right {xs₁ xs₂ : Array UInt32} {B₁ d b : Nat} (hsz1 : xs₁.size = B₁ * d) :
    extractRowF32 (xs₁ ++ xs₂) d (B₁ + b) = extractRowF32 xs₂ d b := by
  unfold extractRowF32
  rw [array_extract_append_right xs₁ xs₂ ((B₁ + b) * d) ((B₁ + b) * d + d) (by rw [hsz1, Nat.add_mul]; omega) (by omega),
      show (B₁ + b) * d - xs₁.size = b * d by rw [hsz1, Nat.add_mul]; omega,
      show (B₁ + b) * d + d - xs₁.size = b * d + d by rw [hsz1, Nat.add_mul]; omega]
private theorem ofFn_add {α : Type} (n₁ n₂ : Nat) (f : Fin (n₁ + n₂) → α) :
    Array.ofFn f = Array.ofFn (fun i : Fin n₁ => f ⟨i.val, by omega⟩) ++
      Array.ofFn (fun j : Fin n₂ => f ⟨n₁ + j.val, by omega⟩) :=
  Array.ext (by simp) fun i hi1 _ => by
    simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]
    by_cases hlt : i < n₁
    · rw [Array.getElem_append_left (by simpa using hlt)]; simp
    · rw [Array.getElem_append_right (by simp; omega)]; simp only [Array.size_ofFn, Array.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega
theorem elemwise_batch_chunk_invariant (rowFn : Array UInt32 → Array UInt32)
    (xs₁ xs₂ : Array UInt32) (B₁ B₂ d : Nat) (hsz1 : xs₁.size = B₁ * d) :
    batchUnaryF32 rowFn (xs₁ ++ xs₂) (B₁ + B₂) d =
      batchUnaryF32 rowFn xs₁ B₁ d ++ batchUnaryF32 rowFn xs₂ B₂ d := by
  unfold batchUnaryF32; rw [ofFn_add B₁ B₂, concatRowsF32_append]; congr 1
  · congr 1; exact Array.ext (by simp) fun i hi1 _ => by
      simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]; rw [extractRowF32_append_left hsz1 hi1]
  · congr 1; exact Array.ext (by simp) fun i _ _ => by simp only [Array.getElem_ofFn]; rw [extractRowF32_append_right hsz1]
theorem elemwise_binary_batch_chunk_invariant (rowFn : Array UInt32 → Array UInt32 → Array UInt32)
    (xs₁ xs₂ ys₁ ys₂ : Array UInt32) (B₁ B₂ d : Nat) (hszX1 : xs₁.size = B₁ * d) (hszY1 : ys₁.size = B₁ * d) :
    batchBinaryF32 rowFn (xs₁ ++ xs₂) (ys₁ ++ ys₂) (B₁ + B₂) d =
      batchBinaryF32 rowFn xs₁ ys₁ B₁ d ++ batchBinaryF32 rowFn xs₂ ys₂ B₂ d := by
  unfold batchBinaryF32; rw [ofFn_add B₁ B₂, concatRowsF32_append]; congr 1
  · congr 1; exact Array.ext (by simp) fun i hi1 _ => by
      simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn]
      rw [extractRowF32_append_left hszX1 hi1, extractRowF32_append_left hszY1 hi1]
  · congr 1; exact Array.ext (by simp) fun i _ _ => by
      simp only [Array.getElem_ofFn]; rw [extractRowF32_append_right hszX1, extractRowF32_append_right hszY1]

/-! ## Compact IEEE-754 `F32` Grid-Rounding & Finiteness Toolkit -/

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
  rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := x) .nearestEven neg with hr | hr <;> (rw [hr]; first | exact hlo | exact Rat.le_trans hlo hle_hi)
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
private theorem finite_f32_abs_le (q : Rat) (zs : Bool) {B : Rat} (hB : OnGrid Format.binary32 B)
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
  · rw [hnz h0]; simp only [show q < 0 by grind, decide_true, Value.signRat, ↓reduceIte]; have := Grid.rmag_nonneg (f := Format.binary32) (x := q.abs) .nearestEven true; grind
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
    have hdiff_eq : (Value.signRat (decide (q < 0)) *
        Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q).abs =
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
      rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q.abs) .nearestEven (decide (q < 0)) with hr | hr <;>
        (rw [hr]; grind)
    have hstep : (2 : Rat) ^ Grid.cellQ Format.binary32 q.abs ≤ q.abs * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) := by
      by_cases he : Format.binary32.emin ≤ floorLog2 q.abs
      · have hqeq : Grid.cellQ Format.binary32 q.abs = floorLog2 q.abs - 23 := by unfold Grid.cellQ; rw [Grid.quantumExp_of_le he]; rfl
        rw [hqeq, show floorLog2 q.abs - 23 = floorLog2 q.abs + (-23 : Int) by omega, RatPow.two_zpow_add]
        have hmul := Rat.mul_le_mul_of_nonneg_right (floorLog2_spec ha).1 (RatPow.two_zpow_nonneg (-23 : Int))
        have hpos := RatPow.two_zpow_nonneg (-149 : Int); grind
      · have hqeq : Grid.cellQ Format.binary32 q.abs = -149 := by unfold Grid.cellQ; rw [Grid.quantumExp_of_lt (by omega)]; rfl
        rw [hqeq]; have hmul := Rat.mul_nonneg (Rat.abs_nonneg (x := q)) (RatPow.two_zpow_nonneg (-23 : Int)); grind
    exact Rat.le_trans hcell hstep

/-! ## Word-Op Spec Bridges & Compact Rounding Helpers -/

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
  unfold f32Finite f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite ha hb]; exact finite_f32_abs_le _ _ hBg hBm hbd
private theorem sub32v_abs_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat a - f32Rat b).abs ≤ B) :
    f32Finite (sub32v a b) ∧ (f32Rat (sub32v a b)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_sub32v, X86Float.SSE.sub_finite ha hb]; exact finite_f32_abs_le _ _ hBg hBm hbd
private theorem mul32v_abs_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat a * f32Rat b).abs ≤ B) :
    f32Finite (mul32v a b) ∧ (f32Rat (mul32v a b)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_abs_le _ _ hBg hBm hbd
private theorem div32v_abs_le {a b : UInt32} {B : Rat} (ha : f32Finite a) (hb : f32Finite b) (hb0 : f32Rat b ≠ 0)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat a / f32Rat b).abs ≤ B) :
    f32Finite (div32v a b) ∧ (f32Rat (div32v a b)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_div32v, X86Float.SSE.div_finite ha hb (IEEEFloat.Spec.isZero_of_rat_ne_zero hb0)]
  exact finite_f32_abs_le _ _ hBg hBm hbd
private theorem fma32v_abs_le {x y z : UInt32} {B : Rat} (hx : f32Finite x) (hy : f32Finite y) (hz : f32Finite z)
    (hBg : OnGrid Format.binary32 B) (hBm : B ≤ Format.binary32.maxFiniteRat) (hbd : (f32Rat x * f32Rat y + f32Rat z).abs ≤ B) :
    f32Finite (fma32v x y z) ∧ (f32Rat (fma32v x y z)).abs ≤ B := by
  unfold f32Finite f32Rat; rw [fromBits32_fma32v, X86Float.SSE.fma_finite hx hy hz]; exact finite_f32_abs_le _ _ hBg hBm hbd
private theorem mul32v_nonneg {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnn : 0 ≤ f32Rat a * f32Rat b) (hm : f32Rat a * f32Rat b ≤ Format.binary32.maxFiniteRat) : 0 ≤ f32Rat (mul32v a b) := by
  unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_nonneg hnn hm
private theorem mul32v_nonpos {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnp : f32Rat a * f32Rat b ≤ 0) (hm : (f32Rat a * f32Rat b).abs ≤ Format.binary32.maxFiniteRat) : f32Rat (mul32v a b) ≤ 0 := by
  unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite ha hb]; exact finite_f32_nonpos hnp hm
private theorem add32v_nonneg {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hnn : 0 ≤ f32Rat a + f32Rat b) (hm : f32Rat a + f32Rat b ≤ Format.binary32.maxFiniteRat) : 0 ≤ f32Rat (add32v a b) := by
  unfold f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite ha hb]; exact finite_f32_nonneg hnn hm
private theorem fma32v_nonneg {x y z : UInt32} (hx : f32Finite x) (hy : f32Finite y) (hz : f32Finite z)
    (hnn : 0 ≤ f32Rat x * f32Rat y + f32Rat z) (hm : f32Rat x * f32Rat y + f32Rat z ≤ Format.binary32.maxFiniteRat) :
    0 ≤ f32Rat (fma32v x y z) := by
  unfold f32Rat; rw [fromBits32_fma32v, X86Float.SSE.fma_finite hx hy hz]; exact finite_f32_nonneg hnn hm
private theorem finite_post {u : UInt32} (h : f32Finite u) :
    f32Finite u ∧ (fromBits32 u).isNaN = false ∧ (fromBits32 u).isInf = false ∧ noSNaN (fromBits32 u) :=
  ⟨h, Bits.isNaN_eq_false_of_isFinite h, Bits.isInf_eq_false_of_isFinite h,
    Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite h)⟩

private theorem f32Rat_zero : f32Rat 0x0000_0000 = 0 := f32Rat_const_neg _ false 0 0 149 0 (by decide) (by decide) (by grind)
private theorem f32Rat_one : f32Rat 0x3F80_0000 = 1 := f32Rat_const_neg _ false 127 0 23 1 (by decide) (by decide) (by grind)
private theorem f32Rat_half : f32Rat 0x3F00_0000 = (1 : Rat) / 2 := f32Rat_const_neg _ false 126 0 24 _ (by decide) (by decide) (by grind)
private theorem f32Rat_negHalf : f32Rat 0xBF00_0000 = -(1 : Rat) / 2 := f32Rat_const_neg _ true 126 0 24 _ (by decide) (by decide) (by grind)
private theorem f32Rat_two : f32Rat 0x4000_0000 = 2 := f32Rat_const_neg _ false 128 0 22 2 (by decide) (by decide) (by grind)
private theorem f32Rat_negTwo : f32Rat 0xC000_0000 = -2 := f32Rat_const_neg _ true 128 0 22 (-2) (by decide) (by decide) (by grind)

private theorem add32v_one_ge_one {p : UInt32} (hp : f32Finite p) (hp0 : 0 ≤ f32Rat p) (hp2 : f32Rat p ≤ 2) :
    f32Finite (add32v 0x3F80_0000 p) ∧ 1 ≤ f32Rat (add32v 0x3F80_0000 p) := by
  have h1f : f32Finite 0x3F80_0000 := by decide
  have h1r : (decode (fromBits32 0x3F80_0000)).rat = 1 := f32Rat_one
  unfold f32Finite f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite h1f hp]
  exact finite_f32_ge_onGrid (onGrid_nat 1 (by decide)) (by decide) (by rw [h1r]; unfold f32Rat at hp0; grind)
    (Rat.le_trans (by rw [h1r]; unfold f32Rat at hp2; grind) (nat_le_maxFinite 3 (by decide)))

/-! ## Scalar & Row Finiteness: `addResidual` and `mulElem` -/

theorem add32v_finite_of_bound {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hsum : (f32Rat a + f32Rat b).abs ≤ Format.binary32.maxFiniteRat) : f32Finite (add32v a b) :=
  (add32v_abs_le ha hb onGrid_maxFinite Rat.le_refl hsum).1

theorem mul32v_finite_of_bound {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b)
    (hprod : (f32Rat a * f32Rat b).abs ≤ Format.binary32.maxFiniteRat) : f32Finite (mul32v a b) :=
  (mul32v_abs_le ha hb onGrid_maxFinite Rat.le_refl hprod).1

/-- **Residual Addition Finiteness Preservation (`addResidual_finite`)**. -/
theorem addResidual_finite (x r : Array UInt32) (M_x M_r : Rat)
    (hx : ∀ i (hi : i < x.size), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ M_x)
    (hr : ∀ i (hi : i < r.size), f32Finite r[i] ∧ (f32Rat r[i]).abs ≤ M_r)
    (hbound : M_x + M_r ≤ Format.binary32.maxFiniteRat) :
    ∀ i (hi : i < (addResidualF32 x r).size),
      f32Finite (addResidualF32 x r)[i] ∧ (fromBits32 (addResidualF32 x r)[i]).isNaN = false ∧
      (fromBits32 (addResidualF32 x r)[i]).isInf = false ∧ noSNaN (fromBits32 (addResidualF32 x r)[i]) := by
  intro i hi; simp only [addResidualF32_size] at hi
  have ⟨hfx, hbx⟩ := hx i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  have ⟨hfr, hbr⟩ := hr i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
  exact finite_post (by simpa [addResidualF32] using add32v_finite_of_bound hfx hfr (Rat.le_trans (rat_abs_add _ _) (Rat.le_trans (by grind) hbound)))

/-- Elementwise product finiteness preservation (`mulElem_finite`). -/
theorem mulElem_finite (x y : Array UInt32) (M_x M_y : Rat)
    (hx : ∀ i (hi : i < x.size), f32Finite x[i] ∧ (f32Rat x[i]).abs ≤ M_x)
    (hy : ∀ i (hi : i < y.size), f32Finite y[i] ∧ (f32Rat y[i]).abs ≤ M_y)
    (hbound : M_x * M_y ≤ Format.binary32.maxFiniteRat) :
    ∀ i (hi : i < (mulElemF32 x y).size),
      f32Finite (mulElemF32 x y)[i] ∧ (fromBits32 (mulElemF32 x y)[i]).isNaN = false ∧
      (fromBits32 (mulElemF32 x y)[i]).isInf = false ∧ noSNaN (fromBits32 (mulElemF32 x y)[i]) := by
  intro i hi; simp only [mulElemF32_size] at hi
  have ⟨hfx, hbx⟩ := hx i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  have ⟨hfy, hby⟩ := hy i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
  exact finite_post (by simpa [mulElemF32] using mul32v_finite_of_bound hfx hfy (Rat.le_trans (rat_mul_abs_le hbx hby) hbound))

/-! ## `expf`, `siluf`, `tanhf`, `geluf`, and `SwiGLU` Finiteness Proofs -/

private theorem f32Finite_iff_bexp (u : UInt32) : f32Finite u ↔ (fromBits32 u).bexp < 255 := by
  unfold f32Finite Bits.isFinite; rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmax : Format.binary32.maxBExp = 255 := rfl; have hlt : (fromBits32 u).bexp < 256 := (fromBits32 u).bexp_lt
  rw [hmax]; split
  · rename_i heq; split <;> simp [Value.isFinite] <;> omega
  · rename_i hne; simp [Value.isFinite]; omega

private theorem f32Rat_abs_le_of_bexp (u : UInt32) (B : Nat) (hB1 : 1 ≤ B) (hB : B < 255)
    (hbe : (fromBits32 u).bexp ≤ B) : f32Finite u ∧ (f32Rat u).abs ≤ (2 : Rat) ^ ((B : Int) - 126) := by
  have hfin : f32Finite u := (f32Finite_iff_bexp u).mpr (by omega)
  have hne : (fromBits32 u).bexp ≠ Format.binary32.maxBExp := by show _ ≠ 255; omega
  have hdec : decode (fromBits32 u) = .finite (fromBits32 u).sign (fromBits32 u).bexp (fromBits32 u).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]; simp [hne]
  refine ⟨hfin, ?_⟩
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
  rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add] at h1
  simpa [show (24 : Int) + ((B : Int) - 150) = (B : Int) - 126 by omega] using h1

private theorem f32_bexp_bound (u : UInt32) (B k : Nat) (q : Rat) (hB1 : 1 ≤ B) (hB : B < 255)
    (hbe : (fromBits32 u).bexp ≤ B) (hk : (B : Int) - 126 = -(k : Int)) (hq : ((2 ^ k : Nat) : Rat)⁻¹ ≤ q) :
    f32Finite u ∧ (f32Rat u).abs ≤ q := by
  have ⟨hf, hb⟩ := f32Rat_abs_le_of_bexp u B hB1 hB hbe
  rw [hk, rat_two_zpow_neg] at hb; exact ⟨hf, Rat.le_trans hb hq⟩

private theorem abs_le_inf_of_f32Finite {u : UInt32} (hu : f32Finite u) : ¬ ((u &&& 0x7FFF_FFFF) > 0x7F80_0000) := by
  have hle := UInt32.le_iff_toNat_le.mp (IxFP.Transcendental.Domains.expf_nonpos_not_qnan u hu)
  intro hgt; have := UInt32.lt_iff_toNat_lt.mp hgt; omega

private theorem cmp32_rat_lt {a b : UInt32} (ha : f32Finite a) (hb : f32Finite b) : cmp32 a b = .lt ↔ f32Rat a < f32Rat b := by
  have hspec : cmp32 a b = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 a) (fromBits32 b) := by
    simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [hspec]; unfold IEEEFloat.Spec.cmp f32Rat; unfold f32Finite Bits.isFinite at ha hb
  cases hda : decode (fromBits32 a) with
  | inf _ => simp [hda, Value.isFinite] at ha
  | nan _ _ => simp [hda, Value.isFinite] at ha
  | finite sa ba ma =>
    cases hdb : decode (fromBits32 b) with
    | inf _ => simp [hdb, Value.isFinite] at hb
    | nan _ _ => simp [hdb, Value.isFinite] at hb
    | finite sb bb mb =>
      simp only [Value.isNaN, Bool.false_or, Bool.false_eq_true, ↓reduceIte, show ¬((0 : Int) < 0) from by omega]
      split <;> (try split) <;> simp_all

private theorem pow2f_nonpos_spec (k : Int) (hlo : -126 ≤ k) (hhi : k ≤ 0) :
    f32Finite (pow2f k) ∧ 0 ≤ f32Rat (pow2f k) ∧ f32Rat (pow2f k) ≤ 1 := by
  unfold pow2f
  simp only [show ¬(k < -149) by omega, show ¬(k < -126) by omega, show ¬(k > 127) by omega, ↓reduceIte]
  let e : Nat := (k + 127).toNat
  have he1 : 1 ≤ e := by omega
  have he2 : e ≤ 127 := by omega
  have hw : (e.toUInt32 <<< 23 : UInt32).toNat = e * 2 ^ 23 := by
    rw [UInt32.toNat_shiftLeft]
    have hm : e.toUInt32.toNat = e := by show e % 2 ^ 32 = e; exact Nat.mod_eq_of_lt (by omega)
    have hsh : (23 : UInt32).toNat % 32 = 23 := by decide
    rw [hm, hsh, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hbe : (fromBits32 (e.toUInt32 <<< 23)).bexp = e := by
    show ((e.toUInt32 <<< 23).toNat / 2 ^ 23) % 2 ^ 8 = e
    rw [hw, Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt (by omega)]
  have hfr : (fromBits32 (e.toUInt32 <<< 23)).frac = 0 := by
    show (e.toUInt32 <<< 23).toNat % 2 ^ 23 = 0; rw [hw, Nat.mul_mod_left]
  have hsg : (fromBits32 (e.toUInt32 <<< 23)).sign = false := by
    show (((e.toUInt32 <<< 23).toNat / 2 ^ 31) % 2 == 1) = false
    rw [hw, Nat.div_eq_of_lt (by omega)]; rfl
  have hdec : decode (fromBits32 (e.toUInt32 <<< 23)) = .finite false e 0 := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbe, hfr, hsg]
    simp [show e ≠ Format.binary32.maxBExp by show e ≠ 255; omega]
  refine ⟨by unfold f32Finite Bits.isFinite; rw [hdec]; rfl, ?_, ?_⟩
  · unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]; exact Grid.natMul_pow_nonneg _ _
  · unfold f32Rat; rw [hdec]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
    have hfb : Format.binary32.fracBits = 23 := rfl; have hbi : Format.binary32.bias = 127 := rfl
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hbi,
      show e ≠ 0 by omega, show max e 1 = e by omega]
    show (((2 ^ 23 + 0 : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - (127 : Nat) - (23 : Nat))) ≤ 1
    rw [Nat.add_zero, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]
    exact RatPow.two_zpow_le_iff.mpr (by omega : (23 : Int) + ((e : Int) - (127 : Nat) - (23 : Nat)) ≤ 0)

private theorem ldexpf_nonpos_bounds {er : UInt32} {k : Int}
    (her : f32Finite er) (hlo : 0 ≤ f32Rat er) (hhi : f32Rat er ≤ 2) (hk : k ≤ 0) :
    f32Finite (ldexpf er k) ∧ 0 ≤ f32Rat (ldexpf er k) ∧ f32Rat (ldexpf er k) ≤ 2 := by
  have h2m := nat_le_maxFinite 2 (by decide)
  have hmul_u : ∀ {a b : UInt32}, f32Finite a → 0 ≤ f32Rat a → f32Rat a ≤ 2 →
      f32Finite b → 0 ≤ f32Rat b → f32Rat b ≤ 1 →
      f32Finite (mul32v a b) ∧ 0 ≤ f32Rat (mul32v a b) ∧ f32Rat (mul32v a b) ≤ 2 := by
    intro a b ha ha0 ha2 hb hb0 hb1
    have hp0 := Rat.mul_nonneg ha0 hb0
    have hp2 : f32Rat a * f32Rat b ≤ 2 := by
      have := Rat.mul_le_mul_of_nonneg_left hb1 ha0; rw [Rat.mul_one] at this; exact Rat.le_trans this ha2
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

private theorem rintfToInt_neg_bounds {y : UInt32} (hy : f32Finite y)
    (hlo : -151 ≤ f32Rat y) (hhi : f32Rat y ≤ 0) :
    let k := rintfToInt y;
    -152 ≤ k ∧ k ≤ 0 ∧ ((k : Rat) - f32Rat y).abs ≤ (5001 : Rat) / 10000 := by
  rcases signMask_cases y with ⟨_, hsf⟩ | ⟨hs1, _⟩
  · have hz : f32Rat y = 0 := by
      apply Classical.byContradiction; intro hne
      have hsg := IEEEFloat.Spec.sign_eq_of_rat_ne_zero hne; rw [hsf] at hsg
      have hlt : f32Rat y < 0 := by grind
      simp [hlt] at hsg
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
      have hr_eq : f32Rat (add32v y 0xBF00_0000) =
          (decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven (f32Rat y + f32Rat 0xBF00_0000)
            (IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 y)) (decode (fromBits32 0xBF00_0000)))).1).rat := by
        unfold f32Rat; rw [fromBits32_add32v, X86Float.SSE.add_finite hy hbf]
      rw [hr_eq]; rw [f32Rat_negHalf] at he hsum_abs ⊢
      have h1 : f32Rat y + -(1 : Rat) / 2 = f32Rat y - 1 / 2 := by grind
      rw [h1] at he hsum_abs
      have h2 : (152 : Rat) * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) ≤ (1 : Rat) / 10000 := by
        rw [show (-23 : Int) = -(23 : Nat) by rfl, show (-149 : Int) = -(149 : Nat) by rfl,
            rat_two_zpow_neg, rat_two_zpow_neg]; grind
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
      rw [ht_eq]
      have : (-f32Rat (add32v y 0xBF00_0000)).floor ≤ 152 := by
        exact_mod_cast Rat.le_trans (Rat.floor_le _) (by grind : -f32Rat (add32v y 0xBF00_0000) ≤ (152 : Int))
      omega
    have ht_hi : t ≤ 0 := by
      rw [ht_eq]; have : (0 : Int) ≤ (-f32Rat (add32v y 0xBF00_0000)).floor := Rat.le_floor_iff.mpr (by grind); omega
    have htoInt : IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63 : Int)) (2 ^ 63 - 1)
        (fromBits32 (add32v y 0xBF00_0000)) = some t := by
      unfold IEEEFloat.Spec.toInt?; unfold f32Finite Bits.isFinite at hsh_f
      cases hd : decode (fromBits32 (add32v y 0xBF00_0000)) with
      | inf _ => simp [hd, Value.isFinite] at hsh_f
      | nan _ _ => simp [hd, Value.isFinite] at hsh_f
      | finite s be m =>
        dsimp only; rw [← hd]; split
        · rfl
        · exact absurd (show -(2 ^ 63 : Int) ≤ t ∧ t ≤ 2 ^ 63 - 1 by omega) ‹_›
    have hcv := (toInt64Exact32_in_range (fromBits32 (add32v y 0xBF00_0000)) t htoInt).1
    rw [toBits32_fromBits32] at hcv; rw [hcv]
    have hbv : ((BitVec.ofInt 64 t).toNat.toUInt64).toBitVec = BitVec.ofInt 64 t := by
      apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt (BitVec.ofInt 64 t).isLt
    have hbt : (BitVec.ofInt 64 t).toInt = t := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      change (if t % (2 ^ 64 : Int) < ((2 ^ 64 + 1) / 2 : Int) then t % (2 ^ 64 : Int) else t % (2 ^ 64 : Int) - (2 ^ 64 : Int)) = t
      split <;> omega
    rw [hbv, hbt]
    refine ⟨ht_lo, ht_hi, ?_⟩
    have hfl1 := Rat.floor_le (-f32Rat (add32v y 0xBF00_0000))
    have hfl2 := Rat.lt_floor_add_one (-f32Rat (add32v y 0xBF00_0000))
    rw [show (t : Rat) = -(((-f32Rat (add32v y 0xBF00_0000)).floor : Int) : Rat) by rw [ht_eq, Rat.intCast_neg],
        rat_abs_le_iff]
    have := rat_abs_le_iff.mp hsh_err; grind

/-- **Non-Positive `expf` Finiteness & Range Theorem (`expf_nonpos_finite_bounds`)**:
for EVERY finite `F32` `x` with `x ≤ 0`, `expf x` is strictly finite and lies in `[0, 2]`. -/
theorem expf_nonpos_finite_bounds (x : UInt32) (hx : f32Finite x) (hle : f32Rat x ≤ 0) :
    f32Finite (expf x) ∧ 0 ≤ f32Rat (expf x) ∧ f32Rat (expf x) ≤ 2 := by
  dsimp only [expf]; split
  · exact absurd ‹_› (abs_le_inf_of_f32Finite hx)
  · split
    · show f32Finite 0x0000_0000 ∧ 0 ≤ f32Rat 0x0000_0000 ∧ f32Rat 0x0000_0000 ≤ 2
      exact ⟨by decide, by rw [f32Rat_zero]; exact Rat.le_refl, by rw [f32Rat_zero]; grind⟩
    · split
      · rename_i _ hgt; exfalso
        have hle0 : cmp32 x 0x0000_0000 ≠ .gt := by
          intro hg
          have hsp : cmp32 x 0x0000_0000 = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 x) (fromBits32 0x0000_0000) := by
            simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 x) (fromBits32 0x0000_0000)
          rw [hsp] at hg; unfold IEEEFloat.Spec.cmp at hg
          have hfx := hx; unfold f32Finite Bits.isFinite at hfx
          cases hdx : decode (fromBits32 x) with
          | inf _ => simp [hdx, Value.isFinite] at hfx | nan _ _ => simp [hdx, Value.isFinite] at hfx
          | finite sx bx mx =>
            rw [hdx, show decode (fromBits32 0x0000_0000) = .finite false 0 0 by decide] at hg
            simp only [Value.isNaN, Bool.false_or, Bool.false_eq_true, ↓reduceIte, show ¬((0 : Int) < 0) from by omega] at hg
            have hr0 : (Value.finite false 0 0 : Value Format.binary32).rat = 0 := by unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
            have hrx : (Value.finite sx bx mx : Value Format.binary32).rat ≤ 0 := by unfold f32Rat at hle; rw [hdx] at hle; exact hle
            rw [hr0] at hg; by_cases h1 : (Value.finite sx bx mx : Value Format.binary32).rat < 0 <;>
              simp [h1, show ¬((0 : Rat) < (Value.finite sx bx mx : Value Format.binary32).rat) by grind] at hg
        exact IxFP.Transcendental.Domains.expf_nonpos_not_overflow x hle0 hx (beq_iff_eq.mp hgt)
      · rename_i hnotlo _
        have hlo_f : f32Finite 0xC2CF_F1B5 := by decide
        have hlo_r : f32Rat 0xC2CF_F1B5 = -(13627829 : Rat) / 131072 :=
          f32Rat_const_neg _ true 133 5239221 17 _ (by decide) (by decide) (by grind)
        have hx_ge : -(104 : Rat) ≤ f32Rat x := by
          have := (mt (cmp32_rat_lt hx hlo_f).mpr) (fun h => hnotlo (beq_iff_eq.mpr h))
          rw [hlo_r] at this; grind
        have hl2_f : f32Finite 0x3FB8_AA3B := by decide
        have hl2_r : f32Rat 0x3FB8_AA3B = (12102203 : Rat) / 8388608 :=
          f32Rat_const_neg _ false 127 3713595 23 _ (by decide) (by decide) (by grind)
        have h151m := nat_le_maxFinite 151 (by decide)
        have hy_abs_ex : (f32Rat x * f32Rat 0x3FB8_AA3B).abs ≤ 151 := by rw [hl2_r, rat_abs_le_iff]; grind
        have ⟨hy_f, hy_abs⟩ := mul32v_abs_le hx hl2_f (onGrid_nat 151 (by decide)) h151m hy_abs_ex
        have hy_hi := mul32v_nonpos hx hl2_f (by rw [hl2_r]; grind) (Rat.le_trans hy_abs_ex h151m)
        have hy_lo := (rat_abs_le_iff.mp hy_abs).1
        have hy_err : (f32Rat (mul32v x 0x3FB8_AA3B) - f32Rat x * f32Rat 0x3FB8_AA3B).abs ≤ (1 : Rat) / 10000 := by
          have he := finite_f32_err (f32Rat x * f32Rat 0x3FB8_AA3B)
            ((fromBits32 x).sign != (fromBits32 0x3FB8_AA3B).sign) (Rat.le_trans hy_abs_ex h151m)
          have hreq : f32Rat (mul32v x 0x3FB8_AA3B) =
              (decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven (f32Rat x * f32Rat 0x3FB8_AA3B)
                ((fromBits32 x).sign != (fromBits32 0x3FB8_AA3B).sign)).1).rat := by
            unfold f32Rat; rw [fromBits32_mul32v, X86Float.SSE.mul_finite hx hl2_f]
          rw [hreq]
          have h1 : (151 : Rat) * (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-149 : Int) ≤ (1 : Rat) / 10000 := by
            rw [show (-23 : Int) = -(23 : Nat) by rfl, show (-149 : Int) = -(149 : Nat) by rfl,
                rat_two_zpow_neg, rat_two_zpow_neg]; grind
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
            rw [decode_encode (h1 ▸ h2)]; unfold Value.rat
            rw [round_toRat?_of_representable Format.binary32_wf .nearestEven hkb_rep]; rfl
        have hnhi_f : f32Finite 0xBF31_7200 := by decide
        have hnhi_r : f32Rat 0xBF31_7200 = -(11629056 : Rat) / 16777216 :=
          f32Rat_const_neg _ true 126 3240448 24 _ (by decide) (by decide) (by grind)
        have hnlo_f : f32Finite 0xB5BF_BE8E := by decide
        have hnlo_r : f32Rat 0xB5BF_BE8E = -(12566158 : Rat) / 8796093022208 :=
          f32Rat_const_neg _ true 107 4177550 43 _ (by decide) (by decide) (by grind)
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
          have hkl : -(152 : Rat) ≤ (kf : Rat) := by
            have h := Rat.intCast_le_intCast.mpr hkf_lo
            rwa [show ((-152 : Int) : Rat) = -(152 : Rat) by decide] at h
          have hkh : (kf : Rat) ≤ 0 := by exact_mod_cast hkf_hi
          have := rat_abs_le_iff.mp hr1_b; rw [rat_abs_le_iff]; grind)
        have ⟨hc7f, hc7r⟩ := f32_bexp_bound 0x3950_0D01 116 10 ((1 : Rat) / 1000) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc6f, hc6r⟩ := f32_bexp_bound 0x3AB6_0B61 118 8 ((1 : Rat) / 200) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc5f, hc5r⟩ := f32_bexp_bound 0x3C08_8889 120 6 ((1 : Rat) / 50) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc4f, hc4r⟩ := f32_bexp_bound 0x3D2A_AAAB 122 4 ((1 : Rat) / 16) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc3f, hc3r⟩ := f32_bexp_bound 0x3E2A_AAAB 124 2 ((1 : Rat) / 4) (by decide) (by decide) (by decide) (by decide) (by grind)
        have hc2f : f32Finite 0x3F00_0000 := by decide
        have h1f : f32Finite 0x3F80_0000 := by decide
        have ⟨hp1f, hp1b⟩ := fma32v_abs_le hr_f hc7f hc6f hqtrg (Rat.le_trans (by grind) h2m)
          (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hc7r; grind))
        have ⟨hp2f, hp2b⟩ := fma32v_abs_le hr_f hp1f hc5f hqtrg (Rat.le_trans (by grind) h2m)
          (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hp1b; grind))
        have ⟨hp3f, hp3b⟩ := fma32v_abs_le hr_f hp2f hc4f hqtrg (Rat.le_trans (by grind) h2m)
          (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hp2b; grind))
        have ⟨hp4f, hp4b⟩ := fma32v_abs_le hr_f hp3f hc3f hhalfg (Rat.le_trans (by grind) h2m)
          (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hr_b hp3b; grind))
        have hp5_ex := rat_mul_abs_le hr_b hp4b
        have ⟨hp5f, hp5b⟩ := fma32v_abs_le hr_f hp4f hc2f h34g (Rat.le_trans (by grind) h2m)
          (by rw [f32Rat_half, rat_abs_le_iff]; have := rat_abs_le_iff.mp hp5_ex; grind)
        have hp5nn := fma32v_nonneg hr_f hp4f hc2f (by rw [f32Rat_half]; have := rat_abs_le_iff.mp hp5_ex; grind)
          (Rat.le_trans (by rw [f32Rat_half]; have := rat_abs_le_iff.mp hp5_ex; grind) h2m)
        have ⟨hr2f, hr2b⟩ := mul32v_abs_le hr_f hr_f hqtrg (Rat.le_trans (by grind) h2m)
          (by have := rat_mul_abs_le hr_b hr_b; grind)
        have hr2nn := mul32v_nonneg hr_f hr_f
          (by by_cases h : 0 ≤ f32Rat r; · exact Rat.mul_nonneg h h
              · have := Rat.mul_nonneg (show 0 ≤ -f32Rat r by grind) (show 0 ≤ -f32Rat r by grind); grind)
          (Rat.le_trans (by have := rat_abs_le_iff.mp (rat_mul_abs_le hr_b hr_b); grind) h2m)
        have ⟨hs1f, hs1b⟩ := add32v_abs_le h1f hr_f h32g (Rat.le_trans (by grind) h2m)
          (by rw [f32Rat_one, rat_abs_le_iff]; have := rat_abs_le_iff.mp hr_b; grind)
        have hs1nn := add32v_nonneg h1f hr_f (by rw [f32Rat_one]; have := rat_abs_le_iff.mp hr_b; grind)
          (Rat.le_trans (by rw [f32Rat_one]; have := rat_abs_le_iff.mp hr_b; grind) h2m)
        have her_mul := rat_mul_abs_le hr2b hp5b
        have ⟨herf, herb⟩ := fma32v_abs_le hr2f hp5f hs1f (onGrid_nat 2 (by decide)) h2m
          (Rat.le_trans (rat_abs_add _ _) (by grind))
        have hernn := fma32v_nonneg hr2f hp5f hs1f (by have := Rat.mul_nonneg hr2nn hp5nn; grind)
          (Rat.le_trans (rat_abs_le_iff.mp (Rat.le_trans (rat_abs_add _ _) (by grind))).2 h2m)
        exact ldexpf_nonpos_bounds herf hernn (by rw [Rat.abs_of_nonneg hernn] at herb; exact herb) hkf_hi

private theorem clearSign_spec (x : UInt32) (hx : f32Finite x) :
    f32Finite (x &&& 0x7FFF_FFFF) ∧ 0 ≤ f32Rat (x &&& 0x7FFF_FFFF) ∧ f32Rat (x &&& 0x7FFF_FFFF) = (f32Rat x).abs := by
  have hspec := abs32_eq_spec (fromBits32 x); rw [toBits32_fromBits32] at hspec
  have hbe : (fromBits32 (x &&& 0x7FFF_FFFF)).bexp = (fromBits32 x).bexp := by
    show (fromBits32 (abs32 x)).bexp = _; rw [hspec]; exact IEEEFloat.Spec.bexp_abs _
  have hfr : (fromBits32 (x &&& 0x7FFF_FFFF)).frac = (fromBits32 x).frac := by
    show (fromBits32 (abs32 x)).frac = _; rw [hspec]; exact IEEEFloat.Spec.frac_abs _
  have hsg : (fromBits32 (x &&& 0x7FFF_FFFF)).sign = false := by
    show (fromBits32 (abs32 x)).sign = _; rw [hspec]; exact IEEEFloat.Spec.sign_abs _
  have hfin : f32Finite (x &&& 0x7FFF_FFFF) := (f32Finite_iff_bexp _).mpr (by rw [hbe]; exact (f32Finite_iff_bexp x).mp hx)
  have hne : (fromBits32 x).bexp ≠ Format.binary32.maxBExp := by have := (f32Finite_iff_bexp x).mp hx; show _ ≠ 255; omega
  have hdecX : decode (fromBits32 x) = .finite (fromBits32 x).sign (fromBits32 x).bexp (fromBits32 x).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]; simp [hne]
  have hdecA : decode (fromBits32 (x &&& 0x7FFF_FFFF)) = .finite false (fromBits32 x).bexp (fromBits32 x).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbe, hfr, hsg]; simp [hne]
  have hrat : f32Rat (x &&& 0x7FFF_FFFF) = (f32Rat x).abs := by
    unfold f32Rat; rw [hdecX, hdecA]; unfold Value.rat Value.toRat? Value.sig Value.qexp; simp only [Option.getD_some]
    rw [Rat.mul_assoc, Rat.mul_assoc, Grid.abs_signRat_mul _ (Grid.natMul_pow_nonneg _ _)]; simp [Value.signRat]
  exact ⟨hfin, by rw [hrat]; exact Rat.abs_nonneg, hrat⟩

private theorem orSignBit_eq_neg_abs (r : UInt32) : (r ||| 0x8000_0000) = neg32 (abs32 r) := by
  have hbit : ∀ (b : Bool) (i : Fin 32),
      (b || (0x8000_0000 : UInt32).toBitVec.getLsbD i.val) =
        ((b && (0x7FFF_FFFF : UInt32).toBitVec.getLsbD i.val) ^^
          (0x8000_0000 : UInt32).toBitVec.getLsbD i.val) := by decide
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold neg32 abs32
  rw [UInt32.toBitVec_or, UInt32.toBitVec_xor, UInt32.toBitVec_and,
      BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  exact hbit (r.toBitVec.getLsbD i) ⟨i, hi⟩

private theorem neg32_abs32_spec (x : UInt32) (hx : f32Finite x) :
    f32Finite (neg32 (abs32 x)) ∧ f32Rat (neg32 (abs32 x)) = -(f32Rat x).abs := by
  have ⟨haf, _, har⟩ := clearSign_spec x hx
  have hns := neg32_eq_spec (fromBits32 (abs32 x)); rw [toBits32_fromBits32] at hns
  have hbe : (fromBits32 (neg32 (abs32 x))).bexp = (fromBits32 (abs32 x)).bexp := by
    rw [hns]; exact IEEEFloat.Spec.bexp_neg _
  exact ⟨(f32Finite_iff_bexp _).mpr (by rw [hbe]; exact (f32Finite_iff_bexp _).mp haf),
    by unfold f32Rat; rw [hns, IEEEFloat.Spec.rat_neg]; exact congrArg Neg.neg har⟩

private theorem negAbs32_spec (x : UInt32) (hx : f32Finite x) :
    f32Finite ((x &&& 0x7FFF_FFFF) ||| 0x8000_0000) ∧
    f32Rat ((x &&& 0x7FFF_FFFF) ||| 0x8000_0000) ≤ 0 ∧
    f32Rat ((x &&& 0x7FFF_FFFF) ||| 0x8000_0000) = -(f32Rat x).abs := by
  have heq : ((x &&& 0x7FFF_FFFF) ||| 0x8000_0000) = neg32 (abs32 x) := by
    rw [orSignBit_eq_neg_abs]; unfold abs32; congr 1
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [UInt32.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and, Bool.and_assoc]; simp
  have ⟨hf, hr⟩ := neg32_abs32_spec x hx; rw [heq]
  exact ⟨hf, by rw [hr]; have := Rat.abs_nonneg (x := f32Rat x); grind, hr⟩

private theorem orSign_f32Finite (r sign : UInt32) (hr : f32Finite r)
    (hs : sign = 0 ∨ sign = 0x8000_0000) :
    f32Finite (r ||| sign) ∧ (f32Rat (r ||| sign)).abs = (f32Rat r).abs := by
  rcases hs with rfl | rfl
  · rw [UInt32.or_zero]; exact ⟨hr, rfl⟩
  · rw [orSignBit_eq_neg_abs]
    have ⟨hf, hrat⟩ := neg32_abs32_spec r hr
    exact ⟨hf, by rw [hrat, Rat.abs_neg, Rat.abs_of_nonneg (Rat.abs_nonneg (x := f32Rat r))]⟩

private theorem onGrid_two_mul_f32 {x : UInt32} (hx : f32Finite x)
    (hbd : (f32Rat x).abs ≤ (2 : Rat) ^ (126 : Int)) :
    OnGrid Format.binary32 (2 * (f32Rat x).abs) ∧ 2 * (f32Rat x).abs ≤ Format.binary32.maxFiniteRat := by
  have h21 : (2 : Rat) ^ (1 : Int) = 2 := by decide
  refine ⟨?_, le_maxFinite_of_le_pow127 (by
    have hp : (2 : Rat) * (2 : Rat) ^ (126 : Int) = (2 : Rat) ^ (127 : Int) := by
      calc (2 : Rat) * (2 : Rat) ^ (126 : Int) = (2 : Rat) ^ (1 : Int) * (2 : Rat) ^ (126 : Int) := by rw [h21]
        _ = (2 : Rat) ^ ((1 : Int) + 126) := (RatPow.two_zpow_add 1 126).symm
        _ = (2 : Rat) ^ (127 : Int) := rfl
    grind)⟩
  by_cases h0 : (f32Rat x).abs = 0
  · rw [h0, Rat.mul_zero]; exact Grid.onGrid_zero
  · obtain ⟨m, Q, hmq, hm, hQ⟩ := (Grid.onGrid_iff_natMul Format.binary32_wf
      (by have := Rat.abs_nonneg (x := f32Rat x); grind)).mp (Grid.onGrid_abs.mpr (onGrid_of_f32Finite hx).1)
    rw [hmq, show 2 * ((m : Rat) * (2 : Rat) ^ Q) = (m : Rat) * (2 : Rat) ^ (Q + 1) by
      rw [RatPow.two_zpow_add, h21]; grind]
    exact Grid.onGrid_natMul_lt Format.binary32_wf hm (by omega)

/-- **Unconditional `siluf` Finiteness & Magnitude Bound (`siluf_finite_bound`)**. -/
theorem siluf_finite_bound (x : UInt32) (hx : f32Finite x) :
    f32Finite (siluf x) ∧ (f32Rat (siluf x)).abs ≤ 2 * (f32Rat x).abs := by
  dsimp only [siluf]; split
  · exact absurd ‹_› (abs_le_inf_of_f32Finite hx)
  · split
    · rename_i _ h; exfalso; have h' : x = 0xFF80_0000 := beq_iff_eq.mp h; subst h'; exact absurd hx (by decide)
    · split
      · rename_i _ _ h; exfalso; have h' : x = 0x7F80_0000 := beq_iff_eq.mp h; subst h'; exact absurd hx (by decide)
      · let nx := (x &&& 0x7FFF_FFFF) ||| 0x8000_0000
        have ⟨hnxf, hnx_np, hnx_rat⟩ := negAbs32_spec x hx
        have ⟨hpf, hp0, hp2⟩ := expf_nonpos_finite_bounds nx hnxf hnx_np
        have ⟨hdf, hd_ge1⟩ := add32v_one_ge_one hpf hp0 hp2
        have hax_nn : 0 ≤ (f32Rat x).abs := Rat.abs_nonneg
        split
        · show f32Finite (div32v (mul32v x (expf nx)) (add32v 0x3F80_0000 (expf nx))) ∧
            (f32Rat (div32v (mul32v x (expf nx)) (add32v 0x3F80_0000 (expf nx)))).abs ≤ 2 * (f32Rat x).abs
          by_cases hbig : cmp32 nx 0xC2CF_F1B5 == .lt
          · have hp_zero : expf nx = 0x0000_0000 := by
              dsimp only [expf]; split
              · exact absurd ‹_› (abs_le_inf_of_f32Finite hnxf)
              · split; · rfl
                · rename_i hnl; exfalso; exact absurd hbig hnl
            have hp0r : f32Rat (expf nx) = 0 := by rw [hp_zero]; exact f32Rat_zero
            have h0m := nat_le_maxFinite 0 (by decide)
            have ⟨hmf, hmb⟩ := mul32v_abs_le hx hpf Grid.onGrid_zero h0m (by rw [hp0r, Rat.mul_zero]; unfold Rat.abs; grind)
            have hmr0 : f32Rat (mul32v x (expf nx)) = 0 := by have := rat_abs_le_iff.mp hmb; grind
            have ⟨hqf, hqb⟩ := div32v_abs_le hmf hdf (by grind) Grid.onGrid_zero h0m
              (by rw [hmr0, Rat.div_def, Rat.zero_mul]; unfold Rat.abs; grind)
            exact ⟨hqf, by grind⟩
          · have hlo_f : f32Finite 0xC2CF_F1B5 := by decide
            have hlo_r : f32Rat 0xC2CF_F1B5 = -(13627829 : Rat) / 131072 :=
              f32Rat_const_neg _ true 133 5239221 17 _ (by decide) (by decide) (by grind)
            have hge := (mt (cmp32_rat_lt hnxf hlo_f).mpr) (fun h => hbig (beq_iff_eq.mpr h))
            rw [hlo_r] at hge
            have h104 : (104 : Rat) ≤ (2 : Rat) ^ (126 : Int) := by
              rw [show (2 : Rat) ^ (126 : Int) = ((2 ^ 126 : Nat) : Rat) by rw [RatPow.natCast_two_pow]; rfl]
              exact_mod_cast (by decide : 104 ≤ 2 ^ 126)
            have ⟨h2g, h2m⟩ := onGrid_two_mul_f32 hx (by rw [hnx_rat] at hge; grind)
            have ⟨hmf, hmb⟩ := mul32v_abs_le hx hpf h2g h2m
              (by rw [rat_abs_mul, Rat.abs_of_nonneg hp0, Rat.mul_comm 2]; exact Rat.mul_le_mul_of_nonneg_left hp2 hax_nn)
            exact div32v_abs_le hmf hdf (by grind) h2g h2m (Rat.le_trans (rat_div_abs_le_of_ge_one hd_ge1) hmb)
        · show f32Finite (div32v x (add32v 0x3F80_0000 (expf nx))) ∧
            (f32Rat (div32v x (add32v 0x3F80_0000 (expf nx)))).abs ≤ 2 * (f32Rat x).abs
          have ⟨hxg, hxm⟩ := onGrid_of_f32Finite hx
          have ⟨hqf, hqb⟩ := div32v_abs_le hx hdf (by grind) (Grid.onGrid_abs.mpr hxg) hxm (rat_div_abs_le_of_ge_one hd_ge1)
          exact ⟨hqf, by grind⟩

theorem siluf_finite (x : UInt32) (hx : f32Finite x) :
    f32Finite (siluf x) ∧ (fromBits32 (siluf x)).isNaN = false ∧
    (fromBits32 (siluf x)).isInf = false ∧ noSNaN (fromBits32 (siluf x)) :=
  finite_post (siluf_finite_bound x hx).1

theorem siluRow_finite (x : Array UInt32) (hx : ∀ i (hi : i < x.size), f32Finite x[i]) :
    ∀ i (hi : i < (siluRowF32 x).size),
      f32Finite (siluRowF32 x)[i] ∧ (fromBits32 (siluRowF32 x)[i]).isNaN = false ∧
      (fromBits32 (siluRowF32 x)[i]).isInf = false ∧ noSNaN (fromBits32 (siluRowF32 x)[i]) := by
  intro i hi; simp only [siluRowF32_size] at hi; simpa [siluRowF32] using siluf_finite x[i] (hx i hi)

/-- **SwiGLU Finiteness Preservation (`swiglu_finite_of_finite`)**. -/
theorem swiglu_finite_of_finite (gate up : Array UInt32) (M_g M_u : Rat)
    (hg : ∀ i (hi : i < gate.size), f32Finite gate[i] ∧ (f32Rat gate[i]).abs ≤ M_g)
    (hu : ∀ i (hi : i < up.size), f32Finite up[i] ∧ (f32Rat up[i]).abs ≤ M_u)
    (hbound : 2 * M_g * M_u ≤ Format.binary32.maxFiniteRat) :
    ∀ i (hi : i < (swigluRowF32 gate up).size),
      f32Finite (swigluRowF32 gate up)[i] ∧ (fromBits32 (swigluRowF32 gate up)[i]).isNaN = false ∧
      (fromBits32 (swigluRowF32 gate up)[i]).isInf = false ∧ noSNaN (fromBits32 (swigluRowF32 gate up)[i]) := by
  intro i hi; simp only [swigluRowF32_size] at hi
  have ⟨hfg, hbg⟩ := hg i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  have ⟨hfu, hbu⟩ := hu i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
  have ⟨hsf, hsb⟩ := siluf_finite_bound gate[i] hfg
  exact finite_post (by simpa [swigluRowF32] using mul32v_finite_of_bound hsf hfu (Rat.le_trans (rat_mul_abs_le (by grind : (f32Rat (siluf gate[i])).abs ≤ 2 * M_g) hbu) hbound))

/-- **Unconditional `tanhf` Finiteness & Bound (`tanhf_finite_bound`)**. -/
theorem tanhf_finite_bound (x : UInt32) (hx : f32Finite x) :
    f32Finite (tanhf x) ∧ (f32Rat (tanhf x)).abs ≤ 2 := by
  dsimp only [tanhf]
  have hsc : (x &&& 0x8000_0000) = 0 ∨ (x &&& 0x8000_0000) = 0x8000_0000 :=
    (signMask_cases x).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have ⟨haxf, hax0, _⟩ := clearSign_spec x hx
  have h1f : f32Finite 0x3F80_0000 := by decide
  have h1m := nat_le_maxFinite 1 (by decide)
  split
  · exact absurd ‹_› (abs_le_inf_of_f32Finite hx)
  · split
    · show f32Finite (0x3F80_0000 ||| (x &&& 0x8000_0000)) ∧ (f32Rat (0x3F80_0000 ||| (x &&& 0x8000_0000))).abs ≤ 2
      have ⟨hf, ha⟩ := orSign_f32Finite 0x3F80_0000 (x &&& 0x8000_0000) h1f hsc
      exact ⟨hf, by rw [ha, f32Rat_one]; unfold Rat.abs; grind⟩
    · split
      · rename_i _ _ hsm
        let ax := x &&& 0x7FFF_FFFF; let x2 := mul32v ax ax
        show f32Finite (fma32v (mul32v x2 ax) (fma32v x2 (fma32v x2 (fma32v x2 (fma32v x2 0xBC11_371B 0x3CB3_27A4) 0xBD5D_0DD1) 0x3E08_8889) 0xBEAA_AAAB) ax ||| (x &&& 0x8000_0000)) ∧
          (f32Rat (fma32v (mul32v x2 ax) (fma32v x2 (fma32v x2 (fma32v x2 (fma32v x2 0xBC11_371B 0x3CB3_27A4) 0xBD5D_0DD1) 0x3E08_8889) 0xBEAA_AAAB) ax ||| (x &&& 0x8000_0000))).abs ≤ 2
        have hhf : f32Finite 0x3F00_0000 := by decide
        have hax_lt : f32Rat ax < (1 : Rat) / 2 := by rw [← f32Rat_half]; exact (cmp32_rat_lt haxf hhf).mp (beq_iff_eq.mp hsm)
        have hax_b : (f32Rat ax).abs ≤ (1 : Rat) / 2 := by rw [Rat.abs_of_nonneg hax0]; exact Rat.le_of_lt hax_lt
        have hqg := onGrid_dyadic 1 2 ((1 : Rat) / 4) (by decide) (by decide) (by grind)
        have hqm : ((1 : Rat) / 4) ≤ Format.binary32.maxFiniteRat := Rat.le_trans (by grind) h1m
        have ⟨hx2f, hx2b⟩ := mul32v_abs_le haxf haxf hqg hqm (by have := rat_mul_abs_le hax_b hax_b; grind)
        have ⟨hc11f, hc11r⟩ := f32_bexp_bound 0xBC11_371B 120 6 ((1 : Rat) / 50) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc9f, hc9r⟩ := f32_bexp_bound 0x3CB3_27A4 121 5 ((1 : Rat) / 20) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc7f, hc7r⟩ := f32_bexp_bound 0xBD5D_0DD1 122 4 ((1 : Rat) / 10) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc5f, hc5r⟩ := f32_bexp_bound 0x3E08_8889 124 2 ((1 : Rat) / 4) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hc3f, hc3r⟩ := f32_bexp_bound 0xBEAA_AAAB 125 1 ((1 : Rat) / 2) (by decide) (by decide) (by decide) (by decide) (by grind)
        have ⟨hp1f, hp1b⟩ := fma32v_abs_le hx2f hc11f hc9f (onGrid_nat 1 (by decide)) h1m (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hx2b hc11r; grind))
        have ⟨hp2f, hp2b⟩ := fma32v_abs_le hx2f hp1f hc7f (onGrid_nat 1 (by decide)) h1m (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hx2b hp1b; grind))
        have ⟨hp3f, hp3b⟩ := fma32v_abs_le hx2f hp2f hc5f (onGrid_nat 1 (by decide)) h1m (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hx2b hp2b; grind))
        have ⟨hp4f, hp4b⟩ := fma32v_abs_le hx2f hp3f hc3f (onGrid_nat 1 (by decide)) h1m (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hx2b hp3b; grind))
        have ⟨hx3f, hx3b⟩ := mul32v_abs_le hx2f haxf hqg hqm (by have := rat_mul_abs_le hx2b hax_b; grind)
        have ⟨hrf, hrb⟩ := fma32v_abs_le hx3f hp4f haxf (onGrid_nat 1 (by decide)) h1m (Rat.le_trans (rat_abs_add _ _) (by have := rat_mul_abs_le hx3b hp4b; grind))
        have ⟨hof, hoa⟩ := orSign_f32Finite _ (x &&& 0x8000_0000) hrf hsc
        exact ⟨hof, by rw [hoa]; grind⟩
      · rename_i _ hnotge _
        let ax := x &&& 0x7FFF_FFFF; let e := expf (mul32v ax 0xC000_0000)
        show f32Finite (div32v (sub32v 0x3F80_0000 e) (add32v 0x3F80_0000 e) ||| (x &&& 0x8000_0000)) ∧
          (f32Rat (div32v (sub32v 0x3F80_0000 e) (add32v 0x3F80_0000 e) ||| (x &&& 0x8000_0000))).abs ≤ 2
        have h9f : f32Finite 0x4110_0000 := by decide
        have h9r : f32Rat 0x4110_0000 = 9 := f32Rat_const_neg _ false 130 1048576 20 9 (by decide) (by decide) (by grind)
        have hax_lt9 : f32Rat ax < 9 := by
          have hlt : cmp32 ax 0x4110_0000 = .lt := by
            have hne : (cmp32 ax 0x4110_0000 != .lt) = false := Bool.eq_false_iff.mpr hnotge
            cases h : cmp32 ax 0x4110_0000 <;> simp_all
          rw [← h9r]; exact (cmp32_rat_lt haxf h9f).mp hlt
        have hn2f : f32Finite 0xC000_0000 := by decide
        have h18m := nat_le_maxFinite 18 (by decide)
        have ha_abs_ex : (f32Rat ax * f32Rat 0xC000_0000).abs ≤ 18 := by rw [f32Rat_negTwo, rat_abs_le_iff]; grind
        have ⟨haf, _⟩ := mul32v_abs_le haxf hn2f (onGrid_nat 18 (by decide)) h18m ha_abs_ex
        have hanp := mul32v_nonpos haxf hn2f (by rw [f32Rat_negTwo]; grind) (Rat.le_trans ha_abs_ex h18m)
        have ⟨hef, he0, he2⟩ := expf_nonpos_finite_bounds _ haf hanp
        have ⟨hnf, hnb⟩ := sub32v_abs_le h1f hef (onGrid_nat 1 (by decide)) h1m (by rw [f32Rat_one, rat_abs_le_iff]; grind)
        have ⟨hdf, hd_ge1⟩ := add32v_one_ge_one hef he0 he2
        have ⟨hqf, hqb⟩ := div32v_abs_le hnf hdf (by grind) (onGrid_nat 1 (by decide)) h1m
          (Rat.le_trans (rat_div_abs_le_of_ge_one hd_ge1) hnb)
        have ⟨hof, hoa⟩ := orSign_f32Finite _ (x &&& 0x8000_0000) hqf hsc
        exact ⟨hof, by rw [hoa]; grind⟩

theorem tanhf_finite (x : UInt32) (hx : f32Finite x) :
    f32Finite (tanhf x) ∧ (fromBits32 (tanhf x)).isNaN = false ∧
    (fromBits32 (tanhf x)).isInf = false ∧ noSNaN (fromBits32 (tanhf x)) :=
  finite_post (tanhf_finite_bound x hx).1

theorem tanhRow_finite (x : Array UInt32) (hx : ∀ i (hi : i < x.size), f32Finite x[i]) :
    ∀ i (hi : i < (tanhRowF32 x).size),
      f32Finite (tanhRowF32 x)[i] ∧ (fromBits32 (tanhRowF32 x)[i]).isNaN = false ∧
      (fromBits32 (tanhRowF32 x)[i]).isInf = false ∧ noSNaN (fromBits32 (tanhRowF32 x)[i]) := by
  intro i hi; simp only [tanhRowF32_size] at hi; simpa [tanhRowF32] using tanhf_finite x[i] (hx i hi)

private theorem abs_le_16_of_lt_sat {x : UInt32} (h : ¬ ((x &&& 0x7FFF_FFFF) ≥ 0x4160_0000)) : (f32Rat x).abs ≤ 16 := by
  have hlt : (x &&& 0x7FFF_FFFF).toNat < 1096810496 := by
    have hnotle := mt UInt32.le_iff_toNat_le.mpr h
    have hval : (0x4160_0000 : UInt32).toNat = 1096810496 := rfl; rw [hval] at hnotle; omega
  have hmod : (x &&& 0x7FFF_FFFF).toNat = x.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  rw [hmod] at hlt
  have hbe : (fromBits32 x).bexp ≤ 130 := by
    show (x.toNat / 2 ^ 23) % 2 ^ 8 ≤ 130
    have hsplit : x.toNat % 2 ^ 31 = ((x.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + x.toNat % 2 ^ 23 := by omega
    omega
  simpa [show (2 : Rat) ^ (((130 : Nat) : Int) - 126) = 16 by decide] using (f32Rat_abs_le_of_bexp x 130 (by decide) (by decide) hbe).2

private theorem f32Rat_nonneg_of_pos_decode {u : UInt32} {be m : Nat}
    (hd : decode (fromBits32 u) = .finite false be m) : 0 ≤ f32Rat u := by
  unfold f32Rat; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]; exact Grid.natMul_pow_nonneg _ _

/-- **Unconditional `geluf` Finiteness (`geluf_finite`)**. -/
theorem geluf_finite (x : UInt32) (hx : f32Finite x) :
    f32Finite (geluf x) ∧ (fromBits32 (geluf x)).isNaN = false ∧
    (fromBits32 (geluf x)).isInf = false ∧ noSNaN (fromBits32 (geluf x)) := by
  apply finite_post
  have h1f : f32Finite 0x3F80_0000 := by decide
  have ⟨hcf, hcrb⟩ := f32_bexp_bound 0x3D37_2713 122 4 ((1 : Rat) / 16) (by decide) (by decide) (by decide) (by decide) (by grind)
  have hcr0 : 0 ≤ f32Rat 0x3D37_2713 := f32Rat_nonneg_of_pos_decode (be := 122) (m := 3614483) (by decide)
  have ⟨hsf, hsrb⟩ := f32_bexp_bound 0x3F4C_422A 126 0 1 (by decide) (by decide) (by decide) (by decide) (by grind)
  have hsr0 : 0 ≤ f32Rat 0x3F4C_422A := f32Rat_nonneg_of_pos_decode (be := 126) (m := 4997674) (by decide)
  have hu_chain : (f32Rat x).abs ≤ 16 →
      let inner := fma32v 0x3D37_2713 (mul32v x x) 0x3F80_0000
      let u := mul32v 0x3F4C_422A (mul32v x inner)
      f32Finite u ∧ (f32Rat u).abs ≤ 512 ∧ (f32Rat x ≤ 0 → f32Rat u ≤ 0) := by
    intro hx16; dsimp only
    let inner := fma32v 0x3D37_2713 (mul32v x x) 0x3F80_0000
    have h256m := nat_le_maxFinite 256 (by decide); have h32m := nat_le_maxFinite 32 (by decide)
    have h512m := nat_le_maxFinite 512 (by decide)
    have hx2_abs : (f32Rat x * f32Rat x).abs ≤ 256 := by have := rat_mul_abs_le hx16 hx16; grind
    have ⟨hx2f, hx2b⟩ := mul32v_abs_le hx hx (onGrid_nat 256 (by decide)) h256m hx2_abs
    have hx2nn := mul32v_nonneg hx hx
      (by by_cases h : 0 ≤ f32Rat x; · exact Rat.mul_nonneg h h
          · have := Rat.mul_nonneg (show 0 ≤ -f32Rat x by grind) (show 0 ≤ -f32Rat x by grind); grind)
      (Rat.le_trans (rat_abs_le_iff.mp hx2_abs).2 h256m)
    have hin_mul := rat_mul_abs_le hcrb hx2b
    have ⟨hinf, hinb⟩ := fma32v_abs_le hcf hx2f h1f (onGrid_nat 32 (by decide)) h32m
      (Rat.le_trans (rat_abs_add _ _) (by rw [f32Rat_one, show (1 : Rat).abs = 1 by unfold Rat.abs; grind]; grind))
    have hinnn := fma32v_nonneg hcf hx2f h1f (by have := Rat.mul_nonneg hcr0 hx2nn; rw [f32Rat_one]; grind)
      (Rat.le_trans (by have := (rat_abs_le_iff.mp hin_mul).2; rw [f32Rat_one]; grind) h32m)
    have hxi_ex : (f32Rat x * f32Rat inner).abs ≤ 512 := by have := rat_mul_abs_le hx16 hinb; grind
    have ⟨hxif, hxib⟩ := mul32v_abs_le hx hinf (onGrid_nat 512 (by decide)) h512m hxi_ex
    have hu_ex : (f32Rat 0x3F4C_422A * f32Rat (mul32v x inner)).abs ≤ 512 := by have := rat_mul_abs_le hsrb hxib; grind
    have ⟨huf, hub⟩ := mul32v_abs_le hsf hxif (onGrid_nat 512 (by decide)) h512m hu_ex
    refine ⟨huf, hub, fun hxnp => ?_⟩
    have hxin : f32Rat (mul32v x inner) ≤ 0 :=
      mul32v_nonpos hx hinf (by have := Rat.mul_nonneg (show 0 ≤ -f32Rat x by grind) hinnn; grind) (Rat.le_trans hxi_ex h512m)
    exact mul32v_nonpos hsf hxif (by have := Rat.mul_nonneg hsr0 (show 0 ≤ -f32Rat (mul32v x inner) by grind); grind) (Rat.le_trans hu_ex h512m)
  dsimp only [geluf]; split
  · exact absurd ‹_› (abs_le_inf_of_f32Finite hx)
  · split
    · rename_i _ h; exfalso; have h' : x = 0xFF80_0000 := beq_iff_eq.mp h; subst h'; exact absurd hx (by decide)
    · split
      · rename_i _ _ h; exfalso; have h' : x = 0x7F80_0000 := beq_iff_eq.mp h; subst h'; exact absurd hx (by decide)
      · split
        · rename_i _ _ _ hs; split
          · show f32Finite 0x8000_0000; decide
          · rename_i hlt
            let u := mul32v 0x3F4C_422A (mul32v x (fma32v 0x3D37_2713 (mul32v x x) 0x3F80_0000))
            show f32Finite (div32v (mul32v x (expf (mul32v 0x4000_0000 u))) (add32v 0x3F80_0000 (expf (mul32v 0x4000_0000 u))))
            have hx16 := abs_le_16_of_lt_sat hlt
            have hxnp : f32Rat x ≤ 0 := by
              apply Classical.byContradiction; intro hpos
              have hsg : (fromBits32 x).sign = true := by
                rcases signMask_cases x with ⟨h0, _⟩ | ⟨_, hsg⟩
                · rw [h0] at hs; simp at hs
                · exact hsg
              have hsg' := IEEEFloat.Spec.sign_eq_of_rat_ne_zero (by grind : f32Rat x ≠ 0)
              rw [hsg] at hsg'; simp [show ¬(f32Rat x < 0) by grind] at hsg'
            have ⟨huf, hub, hunp⟩ := hu_chain hx16
            have h2f : f32Finite 0x4000_0000 := by decide
            have h1024m := nat_le_maxFinite 1024 (by decide)
            have h2u_ex : (f32Rat 0x4000_0000 * f32Rat u).abs ≤ 1024 := by
              rw [f32Rat_two, rat_abs_mul, show (2 : Rat).abs = 2 by unfold Rat.abs; grind]; grind
            have ⟨h2uf, _⟩ := mul32v_abs_le h2f huf (onGrid_nat 1024 (by decide)) h1024m h2u_ex
            have h2unp := mul32v_nonpos h2f huf (by rw [f32Rat_two]; have := hunp hxnp; grind) (Rat.le_trans h2u_ex h1024m)
            have ⟨hef, he0, he2⟩ := expf_nonpos_finite_bounds _ h2uf h2unp
            have h32m := nat_le_maxFinite 32 (by decide)
            have ⟨hxef, hxeb⟩ := mul32v_abs_le hx hef (onGrid_nat 32 (by decide)) h32m
              (by have := rat_mul_abs_le hx16 (by rw [Rat.abs_of_nonneg he0]; exact he2); grind)
            have ⟨hdf, hd_ge1⟩ := add32v_one_ge_one hef he0 he2
            exact (div32v_abs_le hxef hdf (by grind) (onGrid_nat 32 (by decide)) h32m
              (Rat.le_trans (rat_div_abs_le_of_ge_one hd_ge1) hxeb)).1
        · split
          · exact hx
          · rename_i hlt
            let u := mul32v 0x3F4C_422A (mul32v x (fma32v 0x3D37_2713 (mul32v x x) 0x3F80_0000))
            show f32Finite (mul32v (mul32v 0x3F00_0000 x) (add32v 0x3F80_0000 (tanhf u)))
            have hx16 := abs_le_16_of_lt_sat hlt
            have ⟨huf, _, _⟩ := hu_chain hx16
            have ⟨htf, htb⟩ := tanhf_finite_bound _ huf
            have hhf : f32Finite 0x3F00_0000 := by decide
            have ⟨hhxf, hhxb⟩ := mul32v_abs_le hhf hx (onGrid_nat 8 (by decide)) (nat_le_maxFinite 8 (by decide))
              (by rw [f32Rat_half, rat_abs_mul, show ((1 : Rat) / 2).abs = 1 / 2 by unfold Rat.abs; grind]; grind)
            have ⟨h1tf, h1tb⟩ := add32v_abs_le h1f htf (onGrid_nat 4 (by decide)) (nat_le_maxFinite 4 (by decide))
              (Rat.le_trans (rat_abs_add _ _) (by rw [f32Rat_one, show (1 : Rat).abs = 1 by unfold Rat.abs; grind]; grind))
            exact mul32v_finite_of_bound hhxf h1tf
              (Rat.le_trans (by have := rat_mul_abs_le hhxb h1tb; grind) (nat_le_maxFinite 32 (by decide)))

theorem geluRow_finite (x : Array UInt32) (hx : ∀ i (hi : i < x.size), f32Finite x[i]) :
    ∀ i (hi : i < (geluRowF32 x).size),
      f32Finite (geluRowF32 x)[i] ∧ (fromBits32 (geluRowF32 x)[i]).isNaN = false ∧
      (fromBits32 (geluRowF32 x)[i]).isInf = false ∧ noSNaN (fromBits32 (geluRowF32 x)[i]) := by
  intro i hi; simp only [geluRowF32_size] at hi; simpa [geluRowF32] using geluf_finite x[i] (hx i hi)

end Elemwise
end IxNN
