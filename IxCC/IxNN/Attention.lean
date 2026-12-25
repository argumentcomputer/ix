/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP

/-!
# `IxNN.Attention`: Prefix-Cache-, Chunk-, Batch-, and Split-KV-Invariant Causal Attention

Directly eliminates Horace He et al.'s #1 attention nondeterminism bug (prefix-cache /
chunked-prefill / PagedAttention / Split-KV split boundaries) over `IxFP` (zero Mathlib,
zero `Float32`, zero `libm`, zero x86 `SSE.max`!):

* **Fixed logical `KV_BLOCK = 64` causal grid:** absolute logical key blocks
  `[0..64), [64..128), ..., [64*b .. min(pos+1, 64*(b+1)))`.
* **Unaligned prefix-cache / PagedAttention normalization (`pagedKvFetch`):** fetches
  each key `k` transparently from `prefixCache[k]` (`k < cacheLen`) or
  `newKV[k - cacheLen]` (`k ≥ cacheLen`) — NEVER splitting a logical `KV_BLOCK` at
  `cacheLen` or at physical PagedAttention page boundaries!
* **Per-block deferred-division stats (`AttnBlockStats`):** `(m_k, l_k, acc_k)` using
  portable IEEE-754 `detMaxU32` (proved bit-identical to `IxFP.Spec.detMaxF32`, Carbon
  `P0-3.1`), `FastNN.expf (score - m_k)` (proved `1.0f ≤ l_k ≤ 64.0f`!), and fixed
  `K_TILE = 16` FMA dot products with `-0.0f` (`0x8000_0000`) idle slots (`P1-3.1`).
* **Canonical `leftSplit` online-softmax merge tree (`combineSoftmaxPair` +
  `reduceAttnBlocksLeftSplit`):** merges block stats at fixed logical `leftSplit` tree
  nodes (matching `B2M16` and `IxCC.Sys.Thread.Model`) and divides `acc / l` ONCE at
  the root! Supports aligned power-of-2 Split-KV (`attnTokenSplitKV`).
-/

set_option autoImplicit false

namespace IxNN
namespace Attention

open IEEEFloat X86Float IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Transcendental.Domains

/-! ## Canonical Constants & Portable IEEE-754-2019 `detMaxU32` (`P0-3.1`) -/

def KV_BLOCK : Nat := 64
def K_TILE : Nat := 16
def f32PosZero : UInt32 := 0x0000_0000
def f32NegZero : UInt32 := 0x8000_0000  -- exact IEEE-754 RNE additive identity (P1-3.1)
def f32One : UInt32 := 0x3F80_0000
def f32NegInf : UInt32 := 0xFF80_0000
def f32QNaN : UInt32 := IxFP.Transcendental.fQNaN

abbrev isFiniteF32 (u : UInt32) : Prop := (fromBits32 u).isFinite = true
abbrev ratOf (u : UInt32) : Rat := (decode (fromBits32 u)).rat

/-- Portable IEEE-754-2019 `maximum` (`detMaxF32`, Carbon `P0-3.1`): propagates any NaN
to canonical `+qNaN` `0x7FC0_0000` and orders `+0.0 > -0.0` commutatively. -/
@[inline] def detMaxU32 (a b : UInt32) : UInt32 :=
  if (a &&& 0x7FFF_FFFF) > 0x7F80_0000 || (b &&& 0x7FFF_FFFF) > 0x7F80_0000 then f32QNaN
  else match cmp32 a b with
    | .gt => a
    | .lt => b
    | .eq => if (a &&& 0x8000_0000) != 0 then b else a
    | .unordered => f32QNaN

theorem abs_gt_inf_iff_isNaN (w : UInt32) :
    ((w &&& 0x7FFF_FFFF) > 0x7F80_0000) ↔ (fromBits32 w).isNaN = true := by
  have hmod : (w &&& 0x7FFF_FFFF).toNat = w.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 31
  have hsplit : w.toNat % 2 ^ 31 = ((w.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + w.toNat % 2 ^ 23 := by omega
  have hinf : (0x7F80_0000 : UInt32).toNat = 255 * 2 ^ 23 := rfl
  show (0x7F80_0000 : UInt32) < (w &&& 0x7FFF_FFFF) ↔ (fromBits32 w).isNaN = true
  rw [UInt32.lt_iff_toNat_lt, hinf, hmod, hsplit]
  unfold Bits.isNaN; rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmax : Format.binary32.maxBExp = 255 := rfl
  have hbe : (fromBits32 w).bexp = (w.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hfr : (fromBits32 w).frac = w.toNat % 2 ^ 23 := rfl
  have hblt : (w.toNat / 2 ^ 23) % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  have hflt : w.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  rw [hmax, hbe, hfr]
  split
  · rename_i hbeq; split
    · rename_i hfr0; simp [Value.isNaN, hbeq, hfr0]
    · simp only [Value.isNaN, iff_true]; omega
  · simp only [Value.isNaN, Bool.false_eq_true, iff_false]; omega

theorem sign_mask_eq_ite_sign (a : UInt32) :
    (a &&& 0x8000_0000) = if (fromBits32 a).sign then 0x8000_0000 else 0 := by
  have hlt : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hsign : (fromBits32 a).sign = (a.toNat / 2 ^ 31 % 2 == 1) := rfl
  have hdiv : a.toNat / 2 ^ 31 = 0 ∨ a.toNat / 2 ^ 31 = 1 := by omega
  have hand : (a &&& 0x8000_0000).toNat = if a.toNat / 2 ^ 31 = 0 then 0 else 0x8000_0000 := by
    rw [UInt32.toNat_and]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases hi : i = 31
    · subst hi
      have hx31 : a.toNat.testBit 31 = decide (a.toNat / 2 ^ 31 = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; rcases hdiv with h | h <;> rw [h] <;> decide
      rcases hdiv with h | h <;> simp [h, hx31] <;> decide
    · have h0 : (0x8000_0000 : Nat).testBit i = false := by
        change (2 ^ 31 : Nat).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      split <;> simp [h0]
  rw [hsign]
  rcases hdiv with h0 | h1
  · rw [h0]; exact UInt32.toNat_inj.mp (by rw [hand]; simp [h0])
  · rw [h1]; exact UInt32.toNat_inj.mp (by rw [hand]; simp [h1])

theorem sign_mask_bne_eq_sign (a : UInt32) :
    ((a &&& 0x8000_0000) != 0) = (fromBits32 a).sign := by
  rw [sign_mask_eq_ite_sign]; cases (fromBits32 a).sign <;> rfl

theorem detMaxU32_eq_spec (a b : Bits Format.binary32) :
    fromBits32 (detMaxU32 (toBits32 a) (toBits32 b)) = IxFP.Spec.detMaxF32 a b := by
  unfold detMaxU32 IxFP.Spec.detMaxF32 IxFP.Spec.detMax
  have hDec : ∀ x : Bits Format.binary32,
      decide ((toBits32 x &&& 0x7FFF_FFFF) > 0x7F80_0000) = x.isNaN := fun x => by
    have := abs_gt_inf_iff_isNaN (toBits32 x); rw [fromBits32_toBits32] at this
    cases hx : x.isNaN
    · simp only [hx, Bool.false_eq_true, iff_false] at this; exact decide_eq_false this
    · simp only [hx, iff_true] at this; exact decide_eq_true this
  have hq : fromBits32 f32QNaN = IxFP.Spec.canonicalQNaN Format.binary32 := by decide
  rw [hDec a, hDec b, cmp32_eq_spec, sign_mask_bne_eq_sign, fromBits32_toBits32]
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases IEEEFloat.Spec.cmp Format.binary32 a b
    · exact fromBits32_toBits32 b
    · cases a.sign <;> simp [fromBits32_toBits32]
    · exact fromBits32_toBits32 a
    · exact hq
  all_goals simp [hq]

theorem detMaxU32_finite {a b : UInt32} (ha : isFiniteF32 a) (hb : isFiniteF32 b) :
    let m := detMaxU32 a b
    (m = a ∨ m = b) ∧ isFiniteF32 m ∧ ratOf a ≤ ratOf m ∧ ratOf b ≤ ratOf m := by
  have hga : ¬ ((a &&& 0x7FFF_FFFF) > 0x7F80_0000) := fun h => by
    have := (abs_gt_inf_iff_isNaN a).mp h; rw [Bits.isNaN_eq_false_of_isFinite ha] at this; cases this
  have hgb : ¬ ((b &&& 0x7FFF_FFFF) > 0x7F80_0000) := fun h => by
    have := (abs_gt_inf_iff_isNaN b).mp h; rw [Bits.isNaN_eq_false_of_isFinite hb] at this; cases this
  have hcmp : cmp32 a b = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 a) (fromBits32 b) := by
    simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 a) (fromBits32 b)
  have ha' : (decode (fromBits32 a)).isFinite = true := ha
  have hb' : (decode (fromBits32 b)).isFinite = true := hb
  unfold detMaxU32; dsimp only
  simp only [hga, hgb, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hcmp]
  unfold IEEEFloat.Spec.cmp
  cases hda : decode (fromBits32 a) with
  | nan _ _ => rw [hda] at ha'; simp [Value.isFinite] at ha'
  | inf _ => rw [hda] at ha'; simp [Value.isFinite] at ha'
  | finite sa ba ma =>
    cases hdb : decode (fromBits32 b) with
    | nan _ _ => rw [hdb] at hb'; simp [Value.isFinite] at hb'
    | inf _ => rw [hdb] at hb'; simp [Value.isFinite] at hb'
    | finite sb bb mb =>
      simp only [Value.isNaN, Bool.false_or, Bool.false_eq_true, ↓reduceIte, show ¬ ((0 : Int) < 0) by omega]
      have hra : ratOf a = (Value.finite sa ba ma : Value Format.binary32).rat := by unfold ratOf; rw [hda]
      have hrb : ratOf b = (Value.finite sb bb mb : Value Format.binary32).rat := by unfold ratOf; rw [hdb]
      by_cases hlt : (Value.finite sa ba ma : Value Format.binary32).rat <
          (Value.finite sb bb mb : Value Format.binary32).rat
      · simp only [hlt, ↓reduceIte]
        exact ⟨Or.inr trivial, hb, by rw [hra, hrb]; exact Rat.le_of_lt hlt, Rat.le_refl⟩
      · by_cases hgt : (Value.finite sb bb mb : Value Format.binary32).rat <
            (Value.finite sa ba ma : Value Format.binary32).rat
        · simp only [hlt, hgt, ↓reduceIte]
          exact ⟨Or.inl trivial, ha, Rat.le_refl, by rw [hra, hrb]; exact Rat.le_of_lt hgt⟩
        · have heq : ratOf a = ratOf b := by rw [hra, hrb]; grind
          simp only [hlt, hgt, ↓reduceIte]; split
          · exact ⟨Or.inr rfl, hb, heq ▸ Rat.le_refl, Rat.le_refl⟩
          · exact ⟨Or.inl rfl, ha, Rat.le_refl, heq ▸ Rat.le_refl⟩

/-! ## Canonical `leftSplit` Binary Tree & Aligned Power-of-2 Split-KV Plan -/

def largestPow2LtAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n => if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc

def leftSplitMid (n : Nat) : Nat := if n ≤ 2 then 1 else largestPow2LtAux n 1 n

private theorem largestPow2LtAux_spec : ∀ (fuel acc n : Nat),
    0 < acc → acc < n → n ≤ acc * 2 ^ (fuel + 1) →
    (∃ k, largestPow2LtAux fuel acc n = acc * 2 ^ k) ∧
    largestPow2LtAux fuel acc n < n ∧ n ≤ 2 * largestPow2LtAux fuel acc n
  | 0, acc, n, _, hlt, hle => ⟨⟨0, by simp [largestPow2LtAux]⟩, hlt, by simpa [largestPow2LtAux, Nat.mul_comm] using hle⟩
  | fuel + 1, acc, n, _, hlt, hle => by
    simp only [largestPow2LtAux]
    by_cases h2 : 2 * acc < n
    · simp only [h2, ↓reduceIte]
      have hle' : n ≤ (2 * acc) * 2 ^ (fuel + 1) := by
        have heq : acc * 2 ^ (fuel + 2) = (2 * acc) * 2 ^ (fuel + 1) := by
          rw [Nat.pow_succ (2 : Nat) (fuel + 1)]; simp [Nat.mul_assoc, Nat.mul_comm]
        exact Nat.le_trans hle (Nat.le_of_eq heq)
      obtain ⟨⟨k, hk⟩, hlt', hle''⟩ := largestPow2LtAux_spec fuel (2 * acc) n (by omega) h2 hle'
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
    have hpow : n ≤ 1 * 2 ^ (n + 1) := by rw [Nat.one_mul]; have := hlt_pow n; rw [Nat.pow_succ]; omega
    obtain ⟨⟨k, hk⟩, hlt, hle⟩ := largestPow2LtAux_spec n 1 n (by decide) (by omega) hpow
    exact ⟨⟨k, by simpa using hk⟩, hlt, hle⟩

theorem leftSplitMid_pos (n : Nat) : 1 ≤ leftSplitMid n := by
  unfold leftSplitMid; by_cases h2 : n ≤ 2
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    have haux : ∀ fuel acc, 1 ≤ acc → 1 ≤ largestPow2LtAux fuel acc n := by
      intro fuel; induction fuel with
      | zero => intro acc ha; exact ha
      | succ f ih => intro acc ha; simp only [largestPow2LtAux]; split; exact ih _ (by omega); exact ha
    exact haux n 1 (by decide)

def leftSplitReduce {α : Type} (op : α → α → α) (zero : α) : Nat → List α → α
  | _, [] => zero
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs =>
    let mid := leftSplitMid xs.length
    op (leftSplitReduce op zero fuel (xs.take mid)) (leftSplitReduce op zero fuel (xs.drop mid))

def leftSplitFold {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  leftSplitReduce op zero xs.length xs

@[simp] private theorem leftSplitReduce_singleton {α : Type} (op : α → α → α) (zero : α)
    (fuel : Nat) (x : α) : leftSplitReduce op zero fuel [x] = x := by cases fuel <;> rfl

theorem leftSplitReduce_fuel_indep {α : Type} (op : α → α → α) (zero : α) :
    ∀ (f₁ f₂ : Nat) (xs : List α), xs.length ≤ f₁ → xs.length ≤ f₂ →
      leftSplitReduce op zero f₁ xs = leftSplitReduce op zero f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: b :: rest, h1, h2 => by
    simp only [leftSplitReduce]
    have ⟨_, hmidLt, _⟩ := leftSplitMid_spec (show 2 ≤ (a :: b :: rest).length by simp)
    have hmidPos := leftSplitMid_pos (a :: b :: rest).length
    have htLen : ((a :: b :: rest).take (leftSplitMid (a :: b :: rest).length)).length =
        leftSplitMid (a :: b :: rest).length := List.length_take_of_le (by omega)
    have hdLen : ((a :: b :: rest).drop (leftSplitMid (a :: b :: rest).length)).length =
        (a :: b :: rest).length - leftSplitMid (a :: b :: rest).length := List.length_drop
    rw [leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega),
        leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)]

theorem leftSplitFold_split {α : Type} (op : α → α → α) (zero : α) (xs : List α)
    (hlen : 2 ≤ xs.length) :
    let mid := leftSplitMid xs.length
    leftSplitFold op zero xs =
      op (leftSplitFold op zero (xs.take mid)) (leftSplitFold op zero (xs.drop mid)) := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
      have hmidPos := leftSplitMid_pos (a :: b :: rest').length
      unfold leftSplitFold; simp only [List.length_cons, leftSplitReduce]
      have h1 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
        ((a :: b :: rest').take (leftSplitMid (a :: b :: rest').length)).length _
        (by rw [List.length_take_of_le (by simp at hmidLt ⊢; omega)]; simp at hmidLt ⊢; omega) (Nat.le_refl _)
      have h2 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
        ((a :: b :: rest').drop (leftSplitMid (a :: b :: rest').length)).length _
        (by rw [List.length_drop]; simp at hmidPos ⊢; omega) (Nat.le_refl _)
      have hlen_eq : rest'.length + 1 + 1 = (a :: b :: rest').length := rfl
      rw [hlen_eq, h1, h2]

inductive SplitKVPlan where
  | leaf (lo hi : Nat)
  | branch (left right : SplitKVPlan)
  deriving DecidableEq, Repr, Inhabited

def buildSplitKVPlan : Nat → Nat → Nat → SplitKVPlan
  | 0, lo, hi => .leaf lo hi
  | d + 1, lo, hi =>
    if hi - lo ≤ 1 then .leaf lo hi
    else
      let mid := lo + leftSplitMid (hi - lo)
      .branch (buildSplitKVPlan d lo mid) (buildSplitKVPlan d mid hi)

def evalSplitKVPlan {α : Type} (op : α → α → α) (zero : α) (blocks : Array α) :
    SplitKVPlan → α
  | .leaf lo hi => leftSplitFold op zero ((blocks.toList.drop lo).take (hi - lo))
  | .branch l r => op (evalSplitKVPlan op zero blocks l) (evalSplitKVPlan op zero blocks r)

theorem evalSplitKVPlan_eq_leftSplitFold {α : Type} (op : α → α → α) (zero : α)
    (blocks : Array α) :
    ∀ (depth lo hi : Nat), hi ≤ blocks.size →
      evalSplitKVPlan op zero blocks (buildSplitKVPlan depth lo hi) =
        leftSplitFold op zero ((blocks.toList.drop lo).take (hi - lo))
  | 0, _, _, _ => rfl
  | d + 1, lo, hi, hhi => by
    unfold buildSplitKVPlan
    by_cases h1 : hi - lo ≤ 1
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, ↓reduceIte, evalSplitKVPlan]
      have hge2 : 2 ≤ hi - lo := by omega
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hge2
      have hmidPos := leftSplitMid_pos (hi - lo)
      let mid := lo + leftSplitMid (hi - lo)
      have hSliceLen : ((blocks.toList.drop lo).take (hi - lo)).length = hi - lo := by
        rw [List.length_take, List.length_drop, Array.length_toList]; omega
      rw [evalSplitKVPlan_eq_leftSplitFold op zero blocks d lo mid (by omega),
          evalSplitKVPlan_eq_leftSplitFold op zero blocks d mid hi hhi]
      symm
      rw [leftSplitFold_split op zero ((blocks.toList.drop lo).take (hi - lo)) (by rw [hSliceLen]; exact hge2)]
      rw [hSliceLen, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
      have hEq1 : leftSplitMid (hi - lo) = mid - lo := by omega
      have hEq2 : lo + leftSplitMid (hi - lo) = mid := rfl
      have hEq3 : hi - lo - leftSplitMid (hi - lo) = hi - mid := by omega
      rw [hEq2, hEq3, hEq1]

/-! ## `K_TILE = 16` FMA Dot Product, `pagedKvFetch`, `AttnBlockStats`, & Entrypoints -/

def dotLaneAux (q k : Array UInt32) (headDim : Nat) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    if idx < headDim then
      let nextAcc :=
        if h : idx < q.size ∧ idx < k.size then fma32v (q[idx]'h.1) (k[idx]'h.2) acc
        else acc
      dotLaneAux q k headDim fuel (idx + K_TILE) nextAcc
    else acc

def dotLaneF32 (q k : Array UInt32) (headDim l : Nat) : UInt32 :=
  if l < headDim then dotLaneAux q k headDim ((headDim - 1 - l) / K_TILE + 1) l f32NegZero
  else f32NegZero

def dotF32KTile16 (q k : Array UInt32) (headDim : Nat) : UInt32 :=
  leftSplitFold add32v f32NegZero (List.ofFn (n := K_TILE) fun l => dotLaneF32 q k headDim l.val)

def attnDefaultScale (headDim : Nat) : UInt32 := rsqrtf (ofInt32 (Int.ofNat headDim)).1

@[inline] def fullKvFetch (arr : Array (Array UInt32)) (k : Nat) : Array UInt32 := arr.getD k #[]

/-- Unaligned prefix-cache normalizer: NEVER splits a logical `KV_BLOCK = 64` at `cacheLen`. -/
@[inline] def pagedKvFetch (prefixArr newArr : Array (Array UInt32)) (k : Nat) : Array UInt32 :=
  if k < prefixArr.size then prefixArr.getD k #[] else newArr.getD (k - prefixArr.size) #[]

@[inline] def pagedTableKvFetch (pageSize : Nat) (pages : Array (Array (Array UInt32)))
    (k : Nat) : Array UInt32 :=
  (pages.getD (k / pageSize) #[]).getD (k % pageSize) #[]

/-- Per-block deferred-division softmax stats `(m_k, l_k, acc_k)`. -/
structure AttnBlockStats where
  m : UInt32
  l : UInt32
  acc : Array UInt32
  deriving DecidableEq, Repr, Inhabited

def emptyAttnBlockStats (headDim : Nat) : AttnBlockStats :=
  ⟨f32NegInf, f32PosZero, Array.replicate headDim f32NegZero⟩

def computeAttnBlockStats (fetchK fetchV : Nat → Array UInt32)
    (q : Array UInt32) (scale : UInt32) (kStart kEnd headDim : Nat) : AttnBlockStats :=
  let count := kEnd - kStart
  let scores : Array UInt32 :=
    Array.ofFn (n := count) fun i => mul32v (dotF32KTile16 q (fetchK (kStart + i.val)) headDim) scale
  have hScSz : scores.size = count := Array.size_ofFn
  let mBlock := leftSplitFold detMaxU32 f32NegInf scores.toList
  let weights : Array UInt32 :=
    Array.ofFn (n := count) fun i => expf (sub32v (scores[i.val]'(by omega)) mBlock)
  have hWSz : weights.size = count := Array.size_ofFn
  let lBlock := leftSplitFold add32v f32NegZero weights.toList
  let accBlock : Array UInt32 :=
    Array.ofFn (n := headDim) fun d =>
      leftSplitFold add32v f32NegZero (List.ofFn (n := count) fun i =>
        let vRow := fetchV (kStart + i.val)
        if h : d.val < vRow.size then mul32v (weights[i.val]'(by omega)) (vRow[d.val]'h)
        else f32NegZero)
  ⟨mBlock, lBlock, accBlock⟩

/-- Carbon Pass-2 `P1-5.A` witness: out-of-bounds indices in `dotF32KTile16` and
`computeAttnBlockStats` skip OOB entries / emit `-0.0f`, NEVER flipping `-0.0f` accumulators
to `+0.0f` on short `q`, `k`, or `v` inputs. -/
theorem attention_oob_preserves_negZero :
    dotF32KTile16 #[] #[] 8 = f32NegZero ∧
    dotF32KTile16 #[f32NegZero] #[f32One] 8 = f32NegZero ∧
    (computeAttnBlockStats (fun _ => #[]) (fun _ => #[]) #[] f32One 0 1 4).acc =
      Array.replicate 4 f32NegZero := by decide

/-- Canonical deferred-division online-softmax merge operator (zero division, portable `detMaxU32`). -/
def combineSoftmaxPair (left right : AttnBlockStats) : AttnBlockStats :=
  let mNew := detMaxU32 left.m right.m
  let alphaL := expf (sub32v left.m mNew)
  let alphaR := expf (sub32v right.m mNew)
  let lNew := add32v (mul32v alphaL left.l) (mul32v alphaR right.l)
  let accNew := Array.ofFn (n := left.acc.size) fun d =>
    add32v (mul32v alphaL left.acc[d.val]) (mul32v alphaR (right.acc.getD d.val f32NegZero))
  ⟨mNew, lNew, accNew⟩

def reduceAttnBlocksLeftSplit (headDim : Nat) (blocks : List AttnBlockStats) : AttnBlockStats :=
  leftSplitFold combineSoftmaxPair (emptyAttnBlockStats headDim) blocks

def finalizeAttnStats (stats : AttnBlockStats) : Array UInt32 :=
  stats.acc.map (fun a => div32v a stats.l)

@[inline] def numCausalBlocks (pos : Nat) : Nat := (pos + 1 + KV_BLOCK - 1) / KV_BLOCK

def buildCausalBlockStats (fetchK fetchV : Nat → Array UInt32)
    (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array AttnBlockStats :=
  let kvLen := pos + 1
  Array.ofFn (n := numCausalBlocks pos) fun b =>
    computeAttnBlockStats fetchK fetchV q scale (b.val * KV_BLOCK) (min kvLen ((b.val + 1) * KV_BLOCK)) headDim

def attnTokenWithFetch (fetchK fetchV : Nat → Array UInt32) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  finalizeAttnStats (reduceAttnBlocksLeftSplit headDim (buildCausalBlockStats fetchK fetchV q scale pos headDim).toList)
def attnTokenSplitKVWithFetch (splitKV : Nat) (fetchK fetchV : Nat → Array UInt32) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  let blocks := buildCausalBlockStats fetchK fetchV q scale pos headDim
  finalizeAttnStats (evalSplitKVPlan combineSoftmaxPair (emptyAttnBlockStats headDim) blocks
    (buildSplitKVPlan (Nat.log2 splitKV) 0 blocks.size))
def attnTokenFull (fullK fullV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  attnTokenWithFetch (fullKvFetch fullK) (fullKvFetch fullV) q scale pos headDim
def attnTokenPaged (prefixK prefixV newK newV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  attnTokenWithFetch (pagedKvFetch prefixK newK) (pagedKvFetch prefixV newV) q scale pos headDim
def attnTokenPagedTable (pageSize : Nat) (kPages vPages : Array (Array (Array UInt32))) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  attnTokenWithFetch (pagedTableKvFetch pageSize kPages) (pagedTableKvFetch pageSize vPages) q scale pos headDim
def attnTokenSplitKV (splitKV : Nat) (fullK fullV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  attnTokenSplitKVWithFetch splitKV (fullKvFetch fullK) (fullKvFetch fullV) q scale pos headDim
def attnTokenPagedSplitKV (splitKV : Nat) (prefixK prefixV newK newV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) : Array UInt32 :=
  attnTokenSplitKVWithFetch splitKV (pagedKvFetch prefixK newK) (pagedKvFetch prefixV newV) q scale pos headDim
def attnPrefillFull (fullQ fullK fullV : Array (Array UInt32)) (scale : UInt32) (headDim : Nat) : Array (Array UInt32) :=
  Array.ofFn (n := fullQ.size) fun pos => attnTokenFull fullK fullV fullQ[pos.val] scale pos.val headDim

def attnChunkedPrefillAux (fullQ fullK fullV : Array (Array UInt32)) (scale : UInt32) (headDim : Nat) :
    Nat → List Nat → Array (Array UInt32) → Array (Array UInt32) → Array (Array UInt32) → Array (Array UInt32)
  | _, [], _, _, outAcc => outAcc
  | offset, c :: rest, cacheK, cacheV, outAcc =>
    let chunkQ := fullQ.extract offset (offset + c)
    let chunkK := fullK.extract offset (offset + c)
    let chunkV := fullV.extract offset (offset + c)
    let chunkOut := Array.ofFn (n := chunkQ.size) fun t =>
      attnTokenPaged cacheK cacheV chunkK chunkV chunkQ[t.val] scale (offset + t.val) headDim
    attnChunkedPrefillAux fullQ fullK fullV scale headDim
      (offset + c) rest (cacheK ++ chunkK) (cacheV ++ chunkV) (outAcc ++ chunkOut)

def attnChunkedPrefill (fullQ fullK fullV : Array (Array UInt32)) (scale : UInt32) (headDim : Nat) (chunkLens : List Nat) : Array (Array UInt32) :=
  attnChunkedPrefillAux fullQ fullK fullV scale headDim 0 chunkLens #[] #[] #[]

structure AttnBatchTask where
  prefixK : Array (Array UInt32)
  prefixV : Array (Array UInt32)
  newK : Array (Array UInt32)
  newV : Array (Array UInt32)
  q : Array UInt32
  scale : UInt32
  pos : Nat
  headDim : Nat
  deriving Repr, Inhabited

def attnBatchSplitKV (tasks : Array AttnBatchTask) (splitKV : Nat) : Array (Array UInt32) :=
  Array.ofFn (n := tasks.size) fun b =>
    let t := tasks[b.val]
    attnTokenPagedSplitKV splitKV t.prefixK t.prefixV t.newK t.newV t.q t.scale t.pos t.headDim

/-! ## Core Bit-Exact Invariance Theorems (`prefix_cache`, `chunked_prefill`, `batch_splitKV`) -/

private theorem getD_eq {α : Type} (a : Array α) (d : α) (i : Nat) (hi : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, hi]

theorem computeAttnBlockStats_congr
    {fetchK₁ fetchV₁ fetchK₂ fetchV₂ : Nat → Array UInt32}
    (q : Array UInt32) (scale : UInt32) (kStart kEnd headDim : Nat)
    (hEq : ∀ k, kStart ≤ k → k < kEnd → fetchK₁ k = fetchK₂ k ∧ fetchV₁ k = fetchV₂ k) :
    computeAttnBlockStats fetchK₁ fetchV₁ q scale kStart kEnd headDim =
      computeAttnBlockStats fetchK₂ fetchV₂ q scale kStart kEnd headDim := by
  unfold computeAttnBlockStats
  have hScores : (Array.ofFn (n := kEnd - kStart) fun i =>
      mul32v (dotF32KTile16 q (fetchK₁ (kStart + i.val)) headDim) scale) =
    (Array.ofFn (n := kEnd - kStart) fun i =>
      mul32v (dotF32KTile16 q (fetchK₂ (kStart + i.val)) headDim) scale) := by
    apply Array.ext
    · simp [Array.size_ofFn]
    · intro i hi1 _; simp only [Array.size_ofFn] at hi1
      simp only [Array.getElem_ofFn, (hEq (kStart + i) (by omega) (by omega)).1]
  have hFetchV : ∀ (i : Fin (kEnd - kStart)), fetchV₁ (kStart + i.val) = fetchV₂ (kStart + i.val) :=
    fun i => (hEq (kStart + i.val) (by omega) (by omega)).2
  dsimp only; simp only [hScores, hFetchV]

theorem buildCausalBlockStats_congr
    {fetchK₁ fetchV₁ fetchK₂ fetchV₂ : Nat → Array UInt32}
    (q : Array UInt32) (scale : UInt32) (pos headDim : Nat)
    (hEq : ∀ k, k ≤ pos → fetchK₁ k = fetchK₂ k ∧ fetchV₁ k = fetchV₂ k) :
    buildCausalBlockStats fetchK₁ fetchV₁ q scale pos headDim =
      buildCausalBlockStats fetchK₂ fetchV₂ q scale pos headDim := by
  unfold buildCausalBlockStats; apply Array.ext
  · simp [Array.size_ofFn]
  · intro b hb _; simp only [Array.getElem_ofFn]
    exact computeAttnBlockStats_congr q scale _ _ headDim (fun k _ hk => hEq k (by omega))

theorem attnTokenWithFetch_congr
    {fetchK₁ fetchV₁ fetchK₂ fetchV₂ : Nat → Array UInt32}
    (q : Array UInt32) (scale : UInt32) (pos headDim : Nat)
    (hEq : ∀ k, k ≤ pos → fetchK₁ k = fetchK₂ k ∧ fetchV₁ k = fetchV₂ k) :
    attnTokenWithFetch fetchK₁ fetchV₁ q scale pos headDim =
      attnTokenWithFetch fetchK₂ fetchV₂ q scale pos headDim := by
  unfold attnTokenWithFetch; rw [buildCausalBlockStats_congr q scale pos headDim hEq]

theorem attnTokenSplitKVWithFetch_eq_seq
    (splitKV : Nat) (fetchK fetchV : Nat → Array UInt32)
    (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) :
    attnTokenSplitKVWithFetch splitKV fetchK fetchV q scale pos headDim =
      attnTokenWithFetch fetchK fetchV q scale pos headDim := by
  unfold attnTokenSplitKVWithFetch attnTokenWithFetch reduceAttnBlocksLeftSplit; dsimp only
  rw [evalSplitKVPlan_eq_leftSplitFold _ _ _ _ 0 _ (Nat.le_refl _)]
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp [Array.length_toList])]

private theorem pagedKvFetch_eq_fullKvFetch_append
    (prefixArr newArr fullArr : Array (Array UInt32))
    (hApp : prefixArr ++ newArr = fullArr) (k : Nat) (hk : k < fullArr.size) :
    pagedKvFetch prefixArr newArr k = fullKvFetch fullArr k := by
  unfold pagedKvFetch fullKvFetch
  have hsz : prefixArr.size + newArr.size = fullArr.size := by rw [← Array.size_append, hApp]
  by_cases hlt : k < prefixArr.size
  · simp only [hlt, ↓reduceIte]; rw [getD_eq prefixArr _ k hlt, getD_eq fullArr _ k hk]
    subst hApp; rw [Array.getElem_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    rw [getD_eq newArr _ (k - prefixArr.size) (by omega), getD_eq fullArr _ k hk]
    subst hApp; rw [Array.getElem_append_right (by omega)]

/-- **Theorem 1: Unaligned Prefix-Cache Bit-Exact Invariance (`attn_prefix_cache_invariant`):**
For ANY sequence `(fullK, fullV)`, ANY query at `pos < fullK.size`, and ANY unaligned split
`0 ≤ cacheLen ≤ fullK.size`, `attnTokenPaged` equals `attnTokenFull` **bit-for-bit**! -/
theorem attn_prefix_cache_invariant
    (fullK fullV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32)
    (pos headDim cacheLen : Nat)
    (hSizeEq : fullK.size = fullV.size) (hPos : pos < fullK.size) (hCache : cacheLen ≤ fullK.size) :
    attnTokenPaged (fullK.extract 0 cacheLen) (fullV.extract 0 cacheLen)
      (fullK.extract cacheLen fullK.size) (fullV.extract cacheLen fullV.size)
      q scale pos headDim =
    attnTokenFull fullK fullV q scale pos headDim := by
  have hSplit : ∀ (a : Array (Array UInt32)) (c : Nat), c ≤ a.size →
      a.extract 0 c ++ a.extract c a.size = a := fun a c hc => by
    apply Array.ext
    · simp only [Array.size_append, Array.size_extract]; omega
    · intro i hi1 hi2
      have hsz1 : (a.extract 0 c).size = c := by simp [Array.size_extract]; omega
      by_cases hlt : i < c
      · rw [Array.getElem_append_left (by omega)]; simp [Array.getElem_extract]
      · rw [Array.getElem_append_right (by omega)]
        simp only [Array.getElem_extract, hsz1, show c + (i - c) = i by omega]
  unfold attnTokenPaged attnTokenFull
  exact attnTokenWithFetch_congr q scale pos headDim fun k hk =>
    ⟨pagedKvFetch_eq_fullKvFetch_append _ _ fullK (hSplit fullK cacheLen hCache) k (by omega),
     pagedKvFetch_eq_fullKvFetch_append _ _ fullV (hSplit fullV cacheLen (by omega)) k (by omega)⟩

theorem attn_prefix_cache_invariant_bits
    (fullK fullV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32)
    (pos headDim cacheLen : Nat)
    (hSizeEq : fullK.size = fullV.size) (hPos : pos < fullK.size) (hCache : cacheLen ≤ fullK.size) :
    (attnTokenPaged (fullK.extract 0 cacheLen) (fullV.extract 0 cacheLen)
      (fullK.extract cacheLen fullK.size) (fullV.extract cacheLen fullV.size)
      q scale pos headDim).map fromBits32 =
    (attnTokenFull fullK fullV q scale pos headDim).map fromBits32 := by
  rw [attn_prefix_cache_invariant fullK fullV q scale pos headDim cacheLen hSizeEq hPos hCache]

theorem attn_paged_table_invariant
    (pageSize : Nat) (kPages vPages : Array (Array (Array UInt32)))
    (fullK fullV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat)
    (hK : ∀ k, k ≤ pos → pagedTableKvFetch pageSize kPages k = fullKvFetch fullK k)
    (hV : ∀ k, k ≤ pos → pagedTableKvFetch pageSize vPages k = fullKvFetch fullV k) :
    attnTokenPagedTable pageSize kPages vPages q scale pos headDim =
      attnTokenFull fullK fullV q scale pos headDim :=
  attnTokenWithFetch_congr q scale pos headDim (fun k hk => ⟨hK k hk, hV k hk⟩)

private theorem list_sum_foldl_eq (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (init + a), ih a, Nat.add_assoc]

private theorem extract_append_contiguous {α : Type} (a : Array α) (off c : Nat)
    (h : off + c ≤ a.size) :
    a.extract 0 off ++ a.extract off (off + c) = a.extract 0 (off + c) := by
  apply Array.ext
  · simp only [Array.size_append, Array.size_extract]; omega
  · intro i hi1 hi2
    have hsz1 : (a.extract 0 off).size = off := by simp [Array.size_extract]; omega
    by_cases hlt : i < off
    · rw [Array.getElem_append_left (by omega)]; simp [Array.getElem_extract]
    · rw [Array.getElem_append_right (by omega)]
      simp only [Array.getElem_extract, hsz1, show off + (i - off) = i by omega, Nat.zero_add]

private theorem attnChunkedPrefillAux_eq
    (fullQ fullK fullV : Array (Array UInt32)) (scale : UInt32) (headDim : Nat)
    (hQK : fullQ.size = fullK.size) (hKV : fullK.size = fullV.size) :
    ∀ (chunkLens : List Nat) (offset : Nat) (cacheK cacheV outAcc : Array (Array UInt32)),
      offset + chunkLens.foldl (· + ·) 0 ≤ fullQ.size →
      cacheK = fullK.extract 0 offset → cacheV = fullV.extract 0 offset → outAcc.size = offset →
      (∀ i, i < offset → outAcc.getD i #[] = attnTokenFull fullK fullV (fullQ.getD i #[]) scale i headDim) →
      (attnChunkedPrefillAux fullQ fullK fullV scale headDim offset chunkLens cacheK cacheV outAcc).size =
        offset + chunkLens.foldl (· + ·) 0 ∧
      ∀ i, i < offset + chunkLens.foldl (· + ·) 0 →
        (attnChunkedPrefillAux fullQ fullK fullV scale headDim offset chunkLens cacheK cacheV outAcc).getD i #[] =
          attnTokenFull fullK fullV (fullQ.getD i #[]) scale i headDim
  | [], offset, _, _, outAcc, _, _, _, hsize, hout => by
    simp only [attnChunkedPrefillAux, List.foldl_nil, Nat.add_zero]; exact ⟨hsize, hout⟩
  | c :: rest, offset, cacheK, cacheV, outAcc, hbound, hCK, hCV, hsize, hout => by
    have hsum : (c :: rest).foldl (· + ·) 0 = c + rest.foldl (· + ·) 0 := by
      simp only [List.foldl_cons, Nat.zero_add]; exact list_sum_foldl_eq rest c
    let chunkQ := fullQ.extract offset (offset + c)
    let chunkK := fullK.extract offset (offset + c)
    let chunkV := fullV.extract offset (offset + c)
    have hQSz : chunkQ.size = c := by simp [chunkQ, Array.size_extract]; omega
    let chunkOut := Array.ofFn (n := chunkQ.size) fun t =>
      attnTokenPaged cacheK cacheV chunkK chunkV chunkQ[t.val] scale (offset + t.val) headDim
    have hOutSz : chunkOut.size = c := by simp [chunkOut, Array.size_ofFn, hQSz]
    have hCK' : cacheK ++ chunkK = fullK.extract 0 (offset + c) := by
      rw [hCK]; exact extract_append_contiguous fullK offset c (by omega)
    have hCV' : cacheV ++ chunkV = fullV.extract 0 (offset + c) := by
      rw [hCV]; exact extract_append_contiguous fullV offset c (by omega)
    have hAccSz' : (outAcc ++ chunkOut).size = offset + c := by simp [Array.size_append, hsize, hOutSz]
    have hAcc' : ∀ i, i < offset + c →
        (outAcc ++ chunkOut).getD i #[] = attnTokenFull fullK fullV (fullQ.getD i #[]) scale i headDim := by
      intro i hi
      by_cases hlt : i < offset
      · rw [getD_eq _ _ i (by omega), Array.getElem_append_left (by omega), ← getD_eq outAcc #[] i (by omega)]
        exact hout i hlt
      · rw [getD_eq _ _ i (by omega), Array.getElem_append_right (by omega : outAcc.size ≤ i),
            getD_eq fullQ #[] i (by omega)]
        have hEqOff : offset + (i - outAcc.size) = i := by omega
        simp only [chunkOut, Array.getElem_ofFn, chunkQ, Array.getElem_extract, hEqOff]
        unfold attnTokenPaged attnTokenFull; apply attnTokenWithFetch_congr; intro k hk
        have hkLt : k < (fullK.extract 0 (offset + c)).size := by simp [Array.size_extract]; omega
        rw [pagedKvFetch_eq_fullKvFetch_append cacheK chunkK _ hCK' k hkLt,
            pagedKvFetch_eq_fullKvFetch_append cacheV chunkV _ hCV' k (by simp [Array.size_extract]; omega)]
        unfold fullKvFetch
        rw [getD_eq (fullK.extract 0 (offset + c)) _ k hkLt, getD_eq fullK _ k (by omega),
            getD_eq (fullV.extract 0 (offset + c)) _ k (by simp [Array.size_extract]; omega),
            getD_eq fullV _ k (by omega)]
        simp [Array.getElem_extract]
    have ⟨hsz, hget⟩ := attnChunkedPrefillAux_eq fullQ fullK fullV scale headDim hQK hKV
      rest (offset + c) (cacheK ++ chunkK) (cacheV ++ chunkV) (outAcc ++ chunkOut)
      (by omega) hCK' hCV' hAccSz' hAcc'
    rw [hsum]
    refine ⟨by unfold attnChunkedPrefillAux; dsimp only; rw [hsz]; omega,
            fun i hi => by unfold attnChunkedPrefillAux; exact hget i (by omega)⟩

/-- **Theorem 2: Arbitrary Chunked-Prefill & Decode Bit-Exact Invariance
(`attn_chunked_prefill_invariant`):**
Processing `(fullQ, fullK, fullV)` in ANY chunk partition `[c_0, c_1, ..., c_m]` summing
to `T` produces **bit-identical** outputs at every token position! -/
theorem attn_chunked_prefill_invariant
    (fullQ fullK fullV : Array (Array UInt32)) (scale : UInt32) (headDim : Nat)
    (chunkLens : List Nat) (hQK : fullQ.size = fullK.size) (hKV : fullK.size = fullV.size)
    (hSum : chunkLens.foldl (· + ·) 0 = fullQ.size) :
    attnChunkedPrefill fullQ fullK fullV scale headDim chunkLens =
      attnPrefillFull fullQ fullK fullV scale headDim := by
  have ⟨hsz, hget⟩ := attnChunkedPrefillAux_eq fullQ fullK fullV scale headDim hQK hKV
    chunkLens 0 #[] #[] #[] (by omega) (by simp) (by simp) rfl (fun i hi => by omega)
  unfold attnChunkedPrefill; apply Array.ext
  · rw [hsz]; unfold attnPrefillFull; simp [Array.size_ofFn]; omega
  · intro i hi1 hi2
    have hiQ : i < fullQ.size := by unfold attnPrefillFull at hi2; simp [Array.size_ofFn] at hi2; exact hi2
    have h1 := hget i (by omega)
    rw [getD_eq _ _ i hi1, getD_eq fullQ _ i hiQ] at h1
    rw [h1]; unfold attnPrefillFull at hi2 ⊢; simp only [Array.getElem_ofFn]

/-- **Theorem 3: Batch & Aligned Power-of-2 Split-KV Bit-Exact Invariance
(`attn_batch_splitKV_invariant`):**
Output `b` of `attnBatchSplitKV tasks splitKV` equals `B = 1, SplitKV = 1` **bit-for-bit**! -/
theorem attn_batch_splitKV_invariant
    (tasks : Array AttnBatchTask) (b : Nat) (hb : b < tasks.size) (splitKV : Nat) :
    let batchOut := attnBatchSplitKV tasks splitKV
    let singleOut := attnBatchSplitKV #[tasks[b]] 1
    let t := tasks[b]
    (batchOut[b]'(by simp [batchOut, attnBatchSplitKV, Array.size_ofFn, hb]) =
      singleOut[0]'(by simp [singleOut, attnBatchSplitKV, Array.size_ofFn])) ∧
    (batchOut[b]'(by simp [batchOut, attnBatchSplitKV, Array.size_ofFn, hb]) =
      attnTokenPaged t.prefixK t.prefixV t.newK t.newV t.q t.scale t.pos t.headDim) := by
  have hEq : ∀ (t : AttnBatchTask) (s : Nat),
      attnTokenPagedSplitKV s t.prefixK t.prefixV t.newK t.newV t.q t.scale t.pos t.headDim =
        attnTokenPaged t.prefixK t.prefixV t.newK t.newV t.q t.scale t.pos t.headDim := fun t s =>
    attnTokenSplitKVWithFetch_eq_seq s _ _ t.q t.scale t.pos t.headDim
  refine ⟨?_, ?_⟩
  · unfold attnBatchSplitKV; simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_cons_zero]; rw [hEq, hEq]
  · unfold attnBatchSplitKV; simp only [Array.getElem_ofFn]; exact hEq tasks[b] splitKV

theorem attn_batch_splitKV_prefix_invariant_bits
    (tasks : Array AttnBatchTask) (b : Nat) (hb : b < tasks.size) (splitKV : Nat)
    (fullK fullV : Array (Array UInt32)) (cacheLen : Nat)
    (hSizeEq : fullK.size = fullV.size) (hPos : tasks[b].pos < fullK.size) (hCache : cacheLen ≤ fullK.size)
    (hPK : tasks[b].prefixK = fullK.extract 0 cacheLen)
    (hPV : tasks[b].prefixV = fullV.extract 0 cacheLen)
    (hNK : tasks[b].newK = fullK.extract cacheLen fullK.size)
    (hNV : tasks[b].newV = fullV.extract cacheLen fullV.size) :
    ((attnBatchSplitKV tasks splitKV)[b]'(by simp [attnBatchSplitKV, Array.size_ofFn, hb])).map fromBits32 =
      (attnTokenFull fullK fullV tasks[b].q tasks[b].scale tasks[b].pos tasks[b].headDim).map fromBits32 := by
  rw [(attn_batch_splitKV_invariant tasks b hb splitKV).2, hPK, hPV, hNK, hNV,
      attn_prefix_cache_invariant fullK fullV _ _ _ _ cacheLen hSizeEq hPos hCache]

/-! ## IEEE-754 Grid Interval Arithmetic & Deferred-Division Denominator Bounds (`1.0f ≤ l_k ≤ 64.0f`) -/

section DenomBounds

theorem f32_wf : Format.binary32.WF := by decide
theorem f32_fracBits : Format.binary32.fracBits = 23 := rfl
theorem f32_bias : Format.binary32.bias = 127 := rfl
theorem f32_p : Format.binary32.p = 24 := rfl
theorem f32_maxFiniteRat_ge_pow127 : (2 : Rat) ^ (127 : Int) ≤ Format.binary32.maxFiniteRat :=
  Grid.pow_emax_le_maxFiniteRat f32_wf
theorem onGrid_two_zpow (k : Int) (hk : -149 ≤ k) : OnGrid Format.binary32 ((2 : Rat) ^ k) := by
  simpa using Grid.onGrid_natMul_lt f32_wf (m := 1) (Q := k) (by decide) hk
theorem onGrid_natMul_zpow (m : Nat) (Q : Int) (hm : m < 2 ^ 24) (hQ : -149 ≤ Q) :
    OnGrid Format.binary32 ((m : Rat) * (2 : Rat) ^ Q) :=
  Grid.onGrid_natMul_lt f32_wf (by rw [f32_p]; exact hm) hQ
theorem onGrid_nat_le_pow24 {n : Nat} (hn : n < 2 ^ 24) : OnGrid Format.binary32 (n : Rat) := by
  simpa using Grid.onGrid_natMul_lt f32_wf (m := n) (Q := 0) (by rw [f32_p]; exact hn) (by decide)
theorem two_zpow_mul (a b : Int) : (2 : Rat) ^ a * (2 : Rat) ^ b = (2 : Rat) ^ (a + b) :=
  (RatPow.two_zpow_add a b).symm
theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d := by grind
theorem rat_mul_le_mul_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hac hb)
    (Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_trans ha hac))
theorem zero_valid_f32 (zs : Bool) : (Value.zero zs : Value Format.binary32).Valid := by
  cases zs <;> decide
theorem rat_abs_of_neg {q : Rat} (h : q < 0) : q.abs = -q := by
  have h1 : (-q).abs = -q := Rat.abs_of_nonneg (by grind)
  rwa [Rat.abs_neg] at h1
theorem rat_abs_le_iff {x b : Rat} : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h]; constructor <;> intro h' <;> grind
  · rw [rat_abs_of_neg (by grind)]; constructor <;> intro h' <;> grind
theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  rw [rat_abs_le_iff]
  have ha := rat_abs_le_iff.mp (Rat.le_refl (a := a.abs))
  have hb := rat_abs_le_iff.mp (Rat.le_refl (a := b.abs))
  grind
theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · by_cases ha0 : a = 0
    · subst ha0; simp
    · have hpos := Rat.mul_pos (show 0 < a by grind) (show 0 < -b by grind)
      rw [Rat.mul_neg] at hpos
      rw [Rat.abs_of_nonneg ha, rat_abs_of_neg (by grind), rat_abs_of_neg (by grind), Rat.mul_neg]
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · have hpos := Rat.mul_pos (show 0 < -a by grind) (show 0 < b by grind)
      rw [Rat.neg_mul] at hpos
      rw [rat_abs_of_neg (by grind), Rat.abs_of_nonneg hb, rat_abs_of_neg (by grind), Rat.neg_mul]
  · have hnn := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind)
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hnn
    rw [Rat.abs_of_nonneg hnn, rat_abs_of_neg (show a < 0 by grind), rat_abs_of_neg (show b < 0 by grind),
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
theorem zero_abs_le_pow127 : (0 : Rat).abs ≤ (2 : Rat) ^ (127 : Int) := by
  rw [show (0 : Rat).abs = 0 from rfl]; exact RatPow.two_zpow_nonneg 127
theorem zpow_abs_le_pow127 {k : Int} (hk : k ≤ 127) : ((2 : Rat) ^ k).abs ≤ (2 : Rat) ^ (127 : Int) := by
  rw [Rat.abs_of_nonneg (RatPow.two_zpow_nonneg k)]; exact RatPow.two_zpow_le_iff.mpr hk
theorem neg_zpow_abs_le_pow127 {k : Int} (hk : k ≤ 127) : (-(2 : Rat) ^ k).abs ≤ (2 : Rat) ^ (127 : Int) := by
  rw [Rat.abs_neg]; exact zpow_abs_le_pow127 hk
theorem nat_abs_le_pow127 {n : Nat} (hn : n < 2 ^ 24) : ((n : Rat)).abs ≤ (2 : Rat) ^ (127 : Int) := by
  rw [Rat.abs_of_nonneg (Rat.natCast_nonneg (a := n))]
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hn))
    (RatPow.natCast_two_pow 24 ▸ RatPow.two_zpow_le_iff.mpr (by omega))

theorem rmag_le_of_onGrid {B q : Rat} (hBg : OnGrid Format.binary32 B)
    (hq : 0 < q) (hle : q ≤ B) (rm : RoundingMode) (neg : Bool) :
    Grid.rmag Format.binary32 rm neg q ≤ B := by
  by_cases heq : q = B
  · subst heq; rw [Grid.rmag_of_onGrid f32_wf hq hBg]; exact Rat.le_refl
  · have hlt : q < B := Rat.lt_iff_le_and_ne.mpr ⟨hle, heq⟩
    rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q) rm neg with h | h <;> rw [h]
    · exact Rat.le_trans (Grid.lo_le hq) hle
    · exact Grid.hi_le f32_wf hq hBg hlt

theorem le_rmag_of_onGrid {A q : Rat} (hAg : OnGrid Format.binary32 A) (hApos : 0 < A)
    (hle : A ≤ q) (rm : RoundingMode) (neg : Bool) :
    A ≤ Grid.rmag Format.binary32 rm neg q := by
  have hq : 0 < q := by grind
  have hlo := Grid.le_lo f32_wf hq hAg hle
  rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q) rm neg with h | h <;> rw [h]
  · exact hlo
  · have := Grid.lo_le (f := Format.binary32) hq; have := Grid.lt_hi (f := Format.binary32) hq; grind

/-- Exact positive-magnitude decode formula for `IEEEFloat.Spec.finite` under RNE. -/
theorem spec_finite_pos_rat {q : Rat} (hq : 0 < q)
    (hrm : Grid.rmag Format.binary32 .nearestEven false q ≤ Format.binary32.maxFiniteRat) (zs : Bool) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ (decode r).rat = Grid.rmag Format.binary32 .nearestEven false q := by
  unfold IEEEFloat.Spec.finite
  have hne : q ≠ 0 := by grind
  have hdec : decide (q < 0) = false := decide_eq_false (by grind)
  have habs : q.abs = q := Rat.abs_of_nonneg (Rat.le_of_lt hq)
  simp only [hne, ↓reduceIte]
  obtain ⟨be, m, h1, h2, h3, -⟩ := (Grid.round_cases f32_wf .nearestEven hne).2 (by rw [hdec, habs]; exact hrm)
  have hd : decode (roundBits Format.binary32 .nearestEven q).1 = .finite false be m := by
    rw [roundBits_def]; dsimp only; rw [h1, hdec, decode_encode (by rwa [hdec] at h2)]
  exact ⟨by unfold Bits.isFinite; rw [hd]; rfl,
         by rw [hd]; unfold Value.rat; rw [← hdec, ← h1, h3, hdec, habs]; simp [Value.signRat]⟩

/-- Unified signed grid-interval monotonicity for IEEE-754 RNE `Spec.finite`. -/
theorem spec_finite_interval {A B q : Rat}
    (hAg : OnGrid Format.binary32 A) (hBg : OnGrid Format.binary32 B)
    (hAmax : A.abs ≤ (2 : Rat) ^ (127 : Int)) (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int))
    (hqLo : A ≤ q) (hqHi : q ≤ B) (zs : Bool) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ A ≤ (decode r).rat ∧ (decode r).rat ≤ B := by
  unfold IEEEFloat.Spec.finite
  by_cases hz : q = 0
  · subst hz; simp only [↓reduceIte]
    have hd := decode_encode (zero_valid_f32 zs)
    have hr : (Value.zero zs : Value Format.binary32).rat = 0 := by
      unfold Value.rat Value.zero Value.toRat? Value.sig Value.signRat; simp
    exact ⟨by unfold Bits.isFinite; rw [hd]; rfl, by rw [hd, hr]; exact hqLo, by rw [hd, hr]; exact hqHi⟩
  · simp only [hz, ↓reduceIte]
    have hqAbsLe : q.abs ≤ (2 : Rat) ^ (127 : Int) := by
      have ha := rat_abs_le_iff.mp hAmax; have hb := rat_abs_le_iff.mp hBmax
      rw [rat_abs_le_iff]; grind
    have hrmLe127 := rmag_le_of_onGrid (onGrid_two_zpow 127 (by omega)) (Grid.abs_pos_of_ne hz)
      hqAbsLe .nearestEven (decide (q < 0))
    obtain ⟨be, m, h1, h2, h3, -⟩ :=
      (Grid.round_cases f32_wf .nearestEven hz).2 (Rat.le_trans hrmLe127 f32_maxFiniteRat_ge_pow127)
    have hd : decode (roundBits Format.binary32 .nearestEven q).1 = .finite (decide (q < 0)) be m := by
      rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
    have hfin : (roundBits Format.binary32 .nearestEven q).1.isFinite = true := by
      unfold Bits.isFinite; rw [hd]; rfl
    have hnn := Grid.rmag_nonneg (f := Format.binary32) (x := q.abs) .nearestEven (decide (q < 0))
    by_cases hneg : q < 0
    · have hdec : decide (q < 0) = true := decide_eq_true hneg
      have hrat : (decode (roundBits Format.binary32 .nearestEven q).1).rat =
          -(Grid.rmag Format.binary32 .nearestEven true q.abs) := by
        rw [hd]; unfold Value.rat; rw [← h1, h3, hdec]; simp [Value.signRat]; grind
      have hqAbs : q.abs = -q := rat_abs_of_neg hneg
      have hLo : A ≤ -(Grid.rmag Format.binary32 .nearestEven true q.abs) := by
        have h := rmag_le_of_onGrid (q := q.abs) (Grid.onGrid_neg.mpr hAg)
          (by rw [hqAbs]; grind) (by rw [hqAbs]; grind) .nearestEven true
        grind
      have hHi : -(Grid.rmag Format.binary32 .nearestEven true q.abs) ≤ B := by
        by_cases hBneg : B < 0
        · have h := le_rmag_of_onGrid (q := q.abs) (Grid.onGrid_neg.mpr hBg) (by grind)
            (by rw [hqAbs]; grind) .nearestEven true
          grind
        · grind
      rw [hrat]; exact ⟨hfin, hLo, hHi⟩
    · have hpos : 0 < q := by grind
      have hdec : decide (q < 0) = false := decide_eq_false hneg
      have hrat : (decode (roundBits Format.binary32 .nearestEven q).1).rat =
          Grid.rmag Format.binary32 .nearestEven false q.abs := by
        rw [hd]; unfold Value.rat; rw [← h1, h3, hdec]; simp [Value.signRat]
      have hqAbs : q.abs = q := Rat.abs_of_nonneg (Rat.le_of_lt hpos)
      have hLo : A ≤ Grid.rmag Format.binary32 .nearestEven false q.abs := by
        by_cases hApos : 0 < A
        · exact le_rmag_of_onGrid (q := q.abs) hAg hApos (by rw [hqAbs]; exact hqLo) .nearestEven false
        · grind
      have hHi : Grid.rmag Format.binary32 .nearestEven false q.abs ≤ B :=
        rmag_le_of_onGrid (q := q.abs) hBg (by rw [hqAbs]; exact hpos) (by rw [hqAbs]; exact hqHi) .nearestEven false
      rw [hrat]; exact ⟨hfin, hLo, hHi⟩

theorem spec_finite_err_le {E : Int} (hLo : -126 ≤ E) (hHi : E ≤ 127) {q : Rat}
    (hq : q.abs ≤ (2 : Rat) ^ E) (zs : Bool) :
    ((decode (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1).rat - q).abs ≤
      (2 : Rat) ^ (E - 23) := by
  unfold IEEEFloat.Spec.finite
  by_cases hz : q = 0
  · subst hz; simp only [↓reduceIte]
    have hd := decode_encode (zero_valid_f32 zs)
    have hr : (Value.zero zs : Value Format.binary32).rat = 0 := by
      unfold Value.rat Value.zero Value.toRat? Value.sig Value.signRat; simp
    rw [hd, hr, show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 from rfl]; exact RatPow.two_zpow_nonneg _
  · simp only [hz, ↓reduceIte]
    have hqpos := Grid.abs_pos_of_ne hz
    have hrmLe := rmag_le_of_onGrid (onGrid_two_zpow E (by omega)) hqpos hq .nearestEven (decide (q < 0))
    have hrmMax : Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs ≤ Format.binary32.maxFiniteRat :=
      Rat.le_trans hrmLe (Rat.le_trans (RatPow.two_zpow_le_iff.mpr hHi) f32_maxFiniteRat_ge_pow127)
    obtain ⟨be, m, h1, h2, h3, -⟩ := (Grid.round_cases f32_wf .nearestEven hz).2 hrmMax
    have hd : decode (roundBits Format.binary32 .nearestEven q).1 = .finite (decide (q < 0)) be m := by
      rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
    have hcell : Grid.cellQ Format.binary32 q.abs ≤ E - 23 := by
      unfold Grid.cellQ Format.quantumExp; rw [f32_fracBits]
      have hfl : floorLog2 q.abs ≤ E := by
        have h1' := (floorLog2_spec hqpos).1
        false_or_by_contra; have hge : E + 1 ≤ floorLog2 q.abs := by omega
        have := RatPow.two_zpow_le_iff.mpr hge; have := RatPow.two_zpow_lt_iff.mpr (show E < E + 1 by omega); grind
      have hemin : Format.binary32.emin = -126 := rfl; rw [hemin]; omega
    have hrmErr : (Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q.abs).abs ≤
        (2 : Rat) ^ (E - 23) := by
      have hlo := Grid.lo_le (f := Format.binary32) hqpos; have hhi := Grid.lt_hi (f := Format.binary32) hqpos
      have hsub := Grid.hi_sub_lo (f := Format.binary32) (x := q.abs)
      have hpow : (2 : Rat) ^ Grid.cellQ Format.binary32 q.abs ≤ (2 : Rat) ^ (E - 23) :=
        RatPow.two_zpow_le_iff.mpr hcell
      rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q.abs) .nearestEven (decide (q < 0)) with h | h <;>
        (rw [h, rat_abs_le_iff]; grind)
    have hratEq : (decode (roundBits Format.binary32 .nearestEven q).1).rat - q =
        if q < 0 then -(Grid.rmag Format.binary32 .nearestEven true q.abs - q.abs)
        else (Grid.rmag Format.binary32 .nearestEven false q.abs - q.abs) := by
      rw [hd]; unfold Value.rat; rw [← h1, h3]
      by_cases hneg : q < 0
      · have hdec : decide (q < 0) = true := decide_eq_true hneg
        rw [hdec, rat_abs_of_neg hneg]; simp only [hneg, ↓reduceIte, Value.signRat]; grind
      · have hdec : decide (q < 0) = false := decide_eq_false hneg
        rw [hdec, Rat.abs_of_nonneg (by grind)]; simp only [hneg, ↓reduceIte, Value.signRat]; grind
    rw [hratEq]; split
    · rename_i hneg; rw [Rat.abs_neg]; rwa [decide_eq_true hneg] at hrmErr
    · rename_i hneg; rwa [decide_eq_false hneg] at hrmErr

theorem fromBits32_add32v (a b : UInt32) : fromBits32 (add32v a b) = (IEEEFloat.Spec.add x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  unfold add32v; have h := add32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
theorem fromBits32_sub32v (a b : UInt32) : fromBits32 (sub32v a b) = (IEEEFloat.Spec.sub x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  unfold sub32v; have h := sub32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
theorem fromBits32_mul32v (a b : UInt32) : fromBits32 (mul32v a b) = (IEEEFloat.Spec.mul x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  unfold mul32v; have h := mul32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
theorem fromBits32_fma32v (a b c : UInt32) : fromBits32 (fma32v a b c) = (IEEEFloat.Spec.fma x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b) (fromBits32 c)).1 := by
  unfold fma32v; have h := fma32_eq_spec (fromBits32 a) (fromBits32 b) (fromBits32 c); simp only [toBits32_fromBits32] at h; rw [h]; rfl

theorem add32v_interval {a b : UInt32} {A B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b)
    (hAg : OnGrid Format.binary32 A) (hBg : OnGrid Format.binary32 B)
    (hAmax : A.abs ≤ (2 : Rat) ^ (127 : Int)) (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int))
    (hLo : A ≤ ratOf a + ratOf b) (hHi : ratOf a + ratOf b ≤ B) :
    isFiniteF32 (add32v a b) ∧ A ≤ ratOf (add32v a b) ∧ ratOf (add32v a b) ≤ B := by
  unfold isFiniteF32 ratOf; rw [fromBits32_add32v, SSE.add_finite ha hb]; exact spec_finite_interval hAg hBg hAmax hBmax hLo hHi _
theorem sub32v_interval {a b : UInt32} {A B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b)
    (hAg : OnGrid Format.binary32 A) (hBg : OnGrid Format.binary32 B)
    (hAmax : A.abs ≤ (2 : Rat) ^ (127 : Int)) (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int))
    (hLo : A ≤ ratOf a - ratOf b) (hHi : ratOf a - ratOf b ≤ B) :
    isFiniteF32 (sub32v a b) ∧ A ≤ ratOf (sub32v a b) ∧ ratOf (sub32v a b) ≤ B := by
  unfold isFiniteF32 ratOf; rw [fromBits32_sub32v, SSE.sub_finite ha hb]; exact spec_finite_interval hAg hBg hAmax hBmax hLo hHi _
theorem mul32v_interval {a b : UInt32} {A B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b)
    (hAg : OnGrid Format.binary32 A) (hBg : OnGrid Format.binary32 B)
    (hAmax : A.abs ≤ (2 : Rat) ^ (127 : Int)) (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int))
    (hLo : A ≤ ratOf a * ratOf b) (hHi : ratOf a * ratOf b ≤ B) :
    isFiniteF32 (mul32v a b) ∧ A ≤ ratOf (mul32v a b) ∧ ratOf (mul32v a b) ≤ B := by
  unfold isFiniteF32 ratOf; rw [fromBits32_mul32v, SSE.mul_finite ha hb]; exact spec_finite_interval hAg hBg hAmax hBmax hLo hHi _
theorem fma32v_interval {a b c : UInt32} {A B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hc : isFiniteF32 c)
    (hAg : OnGrid Format.binary32 A) (hBg : OnGrid Format.binary32 B)
    (hAmax : A.abs ≤ (2 : Rat) ^ (127 : Int)) (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int))
    (hLo : A ≤ ratOf a * ratOf b + ratOf c) (hHi : ratOf a * ratOf b + ratOf c ≤ B) :
    isFiniteF32 (fma32v a b c) ∧ A ≤ ratOf (fma32v a b c) ∧ ratOf (fma32v a b c) ≤ B := by
  unfold isFiniteF32 ratOf; rw [fromBits32_fma32v, SSE.fma_finite ha hb hc]; exact spec_finite_interval hAg hBg hAmax hBmax hLo hHi _
theorem add32v_err_le {E : Int} (hLo : -126 ≤ E) (hHi : E ≤ 127) {a b : UInt32}
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a + ratOf b).abs ≤ (2 : Rat) ^ E) :
    (ratOf (add32v a b) - (ratOf a + ratOf b)).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold ratOf; rw [fromBits32_add32v, SSE.add_finite ha hb]; exact spec_finite_err_le hLo hHi h _
theorem mul32v_err_le {E : Int} (hLo : -126 ≤ E) (hHi : E ≤ 127) {a b : UInt32}
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a * ratOf b).abs ≤ (2 : Rat) ^ E) :
    (ratOf (mul32v a b) - ratOf a * ratOf b).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold ratOf; rw [fromBits32_mul32v, SSE.mul_finite ha hb]; exact spec_finite_err_le hLo hHi h _
theorem fma32v_err_le {E : Int} (hLo : -126 ≤ E) (hHi : E ≤ 127) {a b c : UInt32}
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hc : isFiniteF32 c)
    (h : (ratOf a * ratOf b + ratOf c).abs ≤ (2 : Rat) ^ E) :
    (ratOf (fma32v a b c) - (ratOf a * ratOf b + ratOf c)).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold ratOf; rw [fromBits32_fma32v, SSE.fma_finite ha hb hc]; exact spec_finite_err_le hLo hHi h _

theorem ratOf_f32_normal {u : UInt32} {s : Bool} {be m : Nat}
    (hd : decode (fromBits32 u) = .finite s be m) (hbe : 1 ≤ be) :
    isFiniteF32 u ∧
    ratOf u = (if s then -1 else 1) * ((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 150) := by
  refine ⟨by unfold isFiniteF32 Bits.isFinite; rw [hd]; rfl, ?_⟩
  unfold ratOf; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.qexp
  rw [f32_fracBits, f32_bias]
  have hbe0 : be ≠ 0 := by omega
  have hmax : max be 1 = be := by omega
  have hq : ((be : Int) - ((127 : Nat) : Int) - ((23 : Nat) : Int)) = (be : Int) - 150 := by omega
  simp only [Option.getD_some, Value.signRat, hbe0, ↓reduceIte, hmax, hq, Rat.mul_assoc]

theorem ratOf_one_eq : ratOf 0x3F80_0000 = 1 := by
  have ⟨_, h⟩ := ratOf_f32_normal (u := 0x3F80_0000) (s := false) (be := 127) (m := 0) (by decide) (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul, Nat.add_zero] at h
  rw [h, RatPow.natCast_two_pow 23, two_zpow_mul]; rfl

/-- **Exact `expf(±0.0f) = 1.0f`:** guarantees the argmax key contributes exact weight `1.0f`. -/
theorem expf_zero_eq_one :
    expf 0x0000_0000 = 0x3F80_0000 ∧ expf 0x8000_0000 = 0x3F80_0000 := by decide

private theorem sub32v_self_eq_zero {a b : UInt32} (ha : isFiniteF32 a) (hb : isFiniteF32 b)
    (heqRat : ratOf a = ratOf b) :
    sub32v a b = 0x0000_0000 ∨ sub32v a b = 0x8000_0000 := by
  have heq : fromBits32 (sub32v a b) =
      (IEEEFloat.Spec.sub x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
    unfold sub32v; have h := sub32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
  have hsub : fromBits32 (sub32v a b) = encode (Value.zero
      (IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 a))
        (decode (IEEEFloat.Spec.neg Format.binary32 (fromBits32 b))))) := by
    rw [heq, SSE.sub_finite ha hb]; unfold IEEEFloat.Spec.finite
    have h0 : (decode (fromBits32 a)).rat - (decode (fromBits32 b)).rat = 0 := by grind
    simp [h0]
  cases hzs : IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 a))
      (decode (IEEEFloat.Spec.neg Format.binary32 (fromBits32 b)))
  · left; rw [hzs] at hsub
    have h0 : encode (Value.zero false : Value Format.binary32) = fromBits32 0x0000_0000 := by decide
    rw [h0] at hsub; exact congrArg toBits32 hsub
  · right; rw [hzs] at hsub
    have h0 : encode (Value.zero true : Value Format.binary32) = fromBits32 0x8000_0000 := by decide
    rw [h0] at hsub; exact congrArg toBits32 hsub

private theorem leftSplitReduce_weights_bounds :
    ∀ (fuel : Nat) (ws : List UInt32),
      ws.length ≤ fuel → 1 ≤ ws.length → ws.length ≤ 64 →
      (∀ w ∈ ws, isFiniteF32 w ∧ 0 ≤ ratOf w ∧ ratOf w ≤ 1) →
      let s := leftSplitReduce add32v f32NegZero fuel ws
      isFiniteF32 s ∧ 0 ≤ ratOf s ∧ ratOf s ≤ (ws.length : Rat) ∧
      ((∃ w ∈ ws, (1 : Rat) ≤ ratOf w) → (1 : Rat) ≤ ratOf s)
  | _, [], _, h1, _, _ => by simp at h1
  | fuel, [w], _, _, _, hall => by
    have hw := hall w List.mem_cons_self; dsimp only; rw [leftSplitReduce_singleton]
    refine ⟨hw.1, hw.2.1, by simpa using hw.2.2, ?_⟩
    rintro ⟨u, hu, hu1⟩; simp only [List.mem_singleton] at hu; rwa [← hu]
  | 0, _ :: _ :: _, hfuel, _, _, _ => by simp at hfuel
  | fuel + 1, a :: b :: rest, hfuel, _, hle64, hall => by
    let xs := a :: b :: rest
    have hxsLen : xs.length = (a :: b :: rest).length := rfl
    have ⟨_, hmidLt, _⟩ := leftSplitMid_spec (show 2 ≤ xs.length by simp [xs])
    have hmidPos := leftSplitMid_pos xs.length
    let mid := leftSplitMid xs.length
    have htLen : (xs.take mid).length = mid := List.length_take_of_le (by omega)
    have hdLen : (xs.drop mid).length = xs.length - mid := List.length_drop
    have hL := leftSplitReduce_weights_bounds fuel (xs.take mid) (by omega) (by omega) (by omega)
      (fun w hw => hall w (List.mem_of_mem_take hw))
    have hR := leftSplitReduce_weights_bounds fuel (xs.drop mid) (by omega) (by omega) (by omega)
      (fun w hw => hall w (List.mem_of_mem_drop hw))
    dsimp only at hL hR ⊢
    have hSumLe : ratOf (leftSplitReduce add32v f32NegZero fuel (xs.take mid)) +
        ratOf (leftSplitReduce add32v f32NegZero fuel (xs.drop mid)) ≤ (xs.length : Rat) := by
      have hcast : ((xs.take mid).length : Rat) + ((xs.drop mid).length : Rat) = (xs.length : Rat) := by
        rw [← Rat.natCast_add, htLen, hdLen, Nat.add_sub_of_le (by omega)]
      grind
    have hAdd := add32v_interval hL.1 hR.1 Grid.onGrid_zero (onGrid_nat_le_pow24 (n := xs.length) (by omega))
      zero_abs_le_pow127 (nat_abs_le_pow127 (n := xs.length) (by omega)) (by grind) hSumLe
    refine ⟨hAdd.1, hAdd.2.1, hAdd.2.2, ?_⟩
    rintro ⟨w, hw, hw1⟩
    have hSplitMem : w ∈ xs.take mid ∨ w ∈ xs.drop mid := by
      have hsp : xs = xs.take mid ++ xs.drop mid := (List.take_append_drop mid xs).symm
      have hw' : w ∈ xs := hw; rw [hsp, List.mem_append] at hw'; exact hw'
    have hSumGe1 : (1 : Rat) ≤ ratOf (leftSplitReduce add32v f32NegZero fuel (xs.take mid)) +
        ratOf (leftSplitReduce add32v f32NegZero fuel (xs.drop mid)) := by
      rcases hSplitMem with hmL | hmR
      · have := hL.2.2.2 ⟨w, hmL, hw1⟩; grind
      · have := hR.2.2.2 ⟨w, hmR, hw1⟩; grind
    exact (add32v_interval hL.1 hR.1 (onGrid_two_zpow 0 (by omega)) (onGrid_nat_le_pow24 (n := xs.length) (by omega))
      (zpow_abs_le_pow127 (k := 0) (by omega)) (nat_abs_le_pow127 (n := xs.length) (by omega)) hSumGe1 hSumLe).2.1

private theorem leftSplitReduce_detMax_spec :
    ∀ (fuel : Nat) (xs : List UInt32),
      xs.length ≤ fuel → 1 ≤ xs.length → (∀ x ∈ xs, isFiniteF32 x) →
      let m := leftSplitReduce detMaxU32 f32NegInf fuel xs
      m ∈ xs ∧ isFiniteF32 m ∧ ∀ x ∈ xs, ratOf x ≤ ratOf m
  | _, [], _, h1, _ => by simp at h1
  | fuel, [x], _, _, hall => by
    dsimp only; rw [leftSplitReduce_singleton]
    refine ⟨List.mem_cons_self, hall x List.mem_cons_self, fun y hy => ?_⟩
    simp only [List.mem_singleton] at hy; rw [hy]; exact Rat.le_refl
  | 0, _ :: _ :: _, hfuel, _, _ => by simp at hfuel
  | fuel + 1, a :: b :: rest, hfuel, _, hall => by
    let xs := a :: b :: rest
    have hxsLen : xs.length = (a :: b :: rest).length := rfl
    have ⟨_, hmidLt, _⟩ := leftSplitMid_spec (show 2 ≤ xs.length by simp [xs])
    have hmidPos := leftSplitMid_pos xs.length
    let mid := leftSplitMid xs.length
    have htLen : (xs.take mid).length = mid := List.length_take_of_le (by omega)
    have hdLen : (xs.drop mid).length = xs.length - mid := List.length_drop
    have hL := leftSplitReduce_detMax_spec fuel (xs.take mid) (by omega) (by omega)
      (fun x hx => hall x (List.mem_of_mem_take hx))
    have hR := leftSplitReduce_detMax_spec fuel (xs.drop mid) (by omega) (by omega)
      (fun x hx => hall x (List.mem_of_mem_drop hx))
    dsimp only at hL hR ⊢
    have hM := detMaxU32_finite hL.2.1 hR.2.1; dsimp only at hM
    refine ⟨?_, hM.2.1, ?_⟩
    · rcases hM.1 with heq | heq
      · change detMaxU32 _ _ ∈ xs; rw [heq]; exact List.mem_of_mem_take hL.1
      · change detMaxU32 _ _ ∈ xs; rw [heq]; exact List.mem_of_mem_drop hR.1
    · intro x hx
      have hSplit : x ∈ xs.take mid ∨ x ∈ xs.drop mid := by
        have hsp : xs = xs.take mid ++ xs.drop mid := (List.take_append_drop mid xs).symm
        have hx' : x ∈ xs := hx; rw [hsp, List.mem_append] at hx'; exact hx'
      rcases hSplit with h1 | h2
      · exact Rat.le_trans (hL.2.2 x h1) hM.2.2.1
      · exact Rat.le_trans (hR.2.2 x h2) hM.2.2.2

/-- **Per-Block Deferred-Division Denominator Bound (`blockStats_denom_in_1_64_of_expf`):**
For every non-empty `KV_BLOCK` (`1 ≤ count ≤ 64`) of finite scores with bounded span
(`|s_i - s_j| ≤ 2^127`), given `expf` maps finite non-positive inputs into `[0, 1]`
(proved unconditionally as `expf_nonpos_bounds`!), the block denominator `l_k` is strictly
finite and satisfies **`1.0f ≤ l_k ≤ 64.0f`**. -/
theorem blockStats_denom_in_1_64_of_expf
    (fetchK fetchV : Nat → Array UInt32) (q : Array UInt32) (scale : UInt32)
    (kStart kEnd headDim : Nat)
    (hCountPos : 1 ≤ kEnd - kStart) (hCountLe : kEnd - kStart ≤ KV_BLOCK)
    (hScoresFin : ∀ i, i < kEnd - kStart →
      isFiniteF32 (mul32v (dotF32KTile16 q (fetchK (kStart + i)) headDim) scale))
    (hScoreSpan : ∀ i j, i < kEnd - kStart → j < kEnd - kStart →
      (ratOf (mul32v (dotF32KTile16 q (fetchK (kStart + i)) headDim) scale) -
       ratOf (mul32v (dotF32KTile16 q (fetchK (kStart + j)) headDim) scale)).abs ≤ (2 : Rat) ^ (127 : Int))
    (hExpNonpos : ∀ x : UInt32, isFiniteF32 x → ratOf x ≤ 0 →
      isFiniteF32 (expf x) ∧ 0 ≤ ratOf (expf x) ∧ ratOf (expf x) ≤ 1) :
    let st := computeAttnBlockStats fetchK fetchV q scale kStart kEnd headDim
    isFiniteF32 st.l ∧ (1 : Rat) ≤ ratOf st.l ∧ ratOf st.l ≤ 64 := by
  unfold computeAttnBlockStats; dsimp only
  let count := kEnd - kStart
  let scores : Array UInt32 :=
    Array.ofFn (n := count) fun i => mul32v (dotF32KTile16 q (fetchK (kStart + i.val)) headDim) scale
  have hScSz : scores.size = count := Array.size_ofFn
  have hScLen : scores.toList.length = count := by rw [Array.length_toList, hScSz]
  have hScFin : ∀ s ∈ scores.toList, isFiniteF32 s := by
    intro s hs; obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hs
    have hi' : i < count := by omega
    rw [← hEq, Array.getElem_toList]; simp only [scores, Array.getElem_ofFn]; exact hScoresFin i hi'
  let mBlock := leftSplitFold detMaxU32 f32NegInf scores.toList
  have hMax := leftSplitReduce_detMax_spec scores.toList.length scores.toList (Nat.le_refl _) (by omega) hScFin
  dsimp only at hMax
  obtain ⟨jMax, hjMaxLt, hjMaxEq⟩ := List.mem_iff_getElem.mp hMax.1
  have hjMaxLt' : jMax < count := by omega
  have hmEq : mBlock = scores[jMax]'(by omega) := by
    unfold mBlock leftSplitFold; rw [← hjMaxEq, Array.getElem_toList]
  let weights : Array UInt32 :=
    Array.ofFn (n := count) fun i => expf (sub32v (scores[i.val]'(by omega)) mBlock)
  have hWSz : weights.size = count := Array.size_ofFn
  have hWLen : weights.toList.length = count := by rw [Array.length_toList, hWSz]
  have hWAll : ∀ w ∈ weights.toList, isFiniteF32 w ∧ 0 ≤ ratOf w ∧ ratOf w ≤ 1 := by
    intro w hw; obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < count := by omega
    rw [← hEq, Array.getElem_toList]; simp only [weights, Array.getElem_ofFn]
    have hsiMem : scores[i]'(by omega) ∈ scores.toList := Array.mem_toList_iff.mpr (Array.getElem_mem _)
    have hDiff : (ratOf (scores[i]'(by omega)) - ratOf mBlock).abs ≤ (2 : Rat) ^ (127 : Int) := by
      rw [hmEq]; simp only [scores, Array.getElem_ofFn]; exact hScoreSpan i jMax hi' hjMaxLt'
    have hSub := sub32v_interval (hScFin _ hsiMem) hMax.2.1
      (Grid.onGrid_neg.mpr (onGrid_two_zpow 127 (by omega))) Grid.onGrid_zero
      (neg_zpow_abs_le_pow127 (by omega)) zero_abs_le_pow127
      ((rat_abs_le_iff.mp hDiff).1) (by have := hMax.2.2 _ hsiMem; grind)
    exact hExpNonpos _ hSub.1 hSub.2.2
  have hWHasOne : ∃ w ∈ weights.toList, (1 : Rat) ≤ ratOf w := by
    refine ⟨weights[jMax]'(by omega), Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
    simp only [weights, Array.getElem_ofFn]
    have hscFin : isFiniteF32 (scores[jMax]'(by omega)) := hScFin _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))
    have hmFin : isFiniteF32 mBlock := hMax.2.1
    rcases sub32v_self_eq_zero hscFin hmFin (by rw [hmEq]) with h0 | h0 <;> rw [h0]
    · rw [expf_zero_eq_one.1, ratOf_one_eq]; exact Rat.le_refl
    · rw [expf_zero_eq_one.2, ratOf_one_eq]; exact Rat.le_refl
  have hRes := leftSplitReduce_weights_bounds weights.toList.length weights.toList (Nat.le_refl _)
    (by omega) (by unfold KV_BLOCK at hCountLe; omega) hWAll
  dsimp only at hRes
  refine ⟨hRes.1, hRes.2.2.2 hWHasOne, Rat.le_trans hRes.2.2.1 ?_⟩
  rw [hWLen]; exact_mod_cast (show count ≤ 64 by unfold KV_BLOCK at hCountLe; omega)

/-- **Online-Softmax Merge Denominator Preservation (`combineSoftmaxPair_denom_bounds_of_expf`):**
Preserves `1 ≤ l ≤ L1 + L2` inductively across every `combineSoftmaxPair` merge node! -/
theorem combineSoftmaxPair_denom_bounds_of_expf
    (left right : AttnBlockStats) (L1 L2 : Nat)
    (hmL : isFiniteF32 left.m) (hmR : isFiniteF32 right.m)
    (hlL : isFiniteF32 left.l) (hlR : isFiniteF32 right.l)
    (hL1 : (1 : Rat) ≤ ratOf left.l ∧ ratOf left.l ≤ (L1 : Rat))
    (hL2 : (1 : Rat) ≤ ratOf right.l ∧ ratOf right.l ≤ (L2 : Rat))
    (hLsum : L1 + L2 < 2 ^ 24)
    (hMSpan : (ratOf left.m - ratOf right.m).abs ≤ (2 : Rat) ^ (127 : Int))
    (hExpNonpos : ∀ x : UInt32, isFiniteF32 x → ratOf x ≤ 0 →
      isFiniteF32 (expf x) ∧ 0 ≤ ratOf (expf x) ∧ ratOf (expf x) ≤ 1) :
    let merged := combineSoftmaxPair left right
    isFiniteF32 merged.l ∧ (1 : Rat) ≤ ratOf merged.l ∧ ratOf merged.l ≤ ((L1 + L2 : Nat) : Rat) := by
  unfold combineSoftmaxPair; dsimp only
  have hMax := detMaxU32_finite hmL hmR; dsimp only at hMax
  let mNew := detMaxU32 left.m right.m
  have hDiffL : (ratOf left.m - ratOf mNew).abs ≤ (2 : Rat) ^ (127 : Int) := by
    rcases hMax.1 with heq | heq
    · change (ratOf left.m - ratOf (detMaxU32 left.m right.m)).abs ≤ _; rw [heq]
      rw [show ratOf left.m - ratOf left.m = 0 by grind]; exact zero_abs_le_pow127
    · change (ratOf left.m - ratOf (detMaxU32 left.m right.m)).abs ≤ _; rw [heq]; exact hMSpan
  have hDiffR : (ratOf right.m - ratOf mNew).abs ≤ (2 : Rat) ^ (127 : Int) := by
    rcases hMax.1 with heq | heq
    · change (ratOf right.m - ratOf (detMaxU32 left.m right.m)).abs ≤ _; rw [heq]
      rw [show (ratOf right.m - ratOf left.m).abs = (ratOf left.m - ratOf right.m).abs by
        rw [← Rat.abs_neg]; congr 1; grind]; exact hMSpan
    · change (ratOf right.m - ratOf (detMaxU32 left.m right.m)).abs ≤ _; rw [heq]
      rw [show ratOf right.m - ratOf right.m = 0 by grind]; exact zero_abs_le_pow127
  have hSL := sub32v_interval hmL hMax.2.1 (Grid.onGrid_neg.mpr (onGrid_two_zpow 127 (by omega))) Grid.onGrid_zero
    (neg_zpow_abs_le_pow127 (by omega)) zero_abs_le_pow127
    (rat_abs_le_iff.mp hDiffL).1 (by have := hMax.2.2.1; grind)
  have hSR := sub32v_interval hmR hMax.2.1 (Grid.onGrid_neg.mpr (onGrid_two_zpow 127 (by omega))) Grid.onGrid_zero
    (neg_zpow_abs_le_pow127 (by omega)) zero_abs_le_pow127
    (rat_abs_le_iff.mp hDiffR).1 (by have := hMax.2.2.2; grind)
  have hAL := hExpNonpos _ hSL.1 hSL.2.2; have hAR := hExpNonpos _ hSR.1 hSR.2.2
  have hTermL := mul32v_interval hAL.1 hlL Grid.onGrid_zero (onGrid_nat_le_pow24 (n := L1) (by omega))
    zero_abs_le_pow127 (nat_abs_le_pow127 (n := L1) (by omega)) (Rat.mul_nonneg hAL.2.1 (by grind))
    (by have := rat_mul_le_mul_nonneg hAL.2.1 (by grind) hAL.2.2 hL1.2; simpa [Rat.one_mul] using this)
  have hTermR := mul32v_interval hAR.1 hlR Grid.onGrid_zero (onGrid_nat_le_pow24 (n := L2) (by omega))
    zero_abs_le_pow127 (nat_abs_le_pow127 (n := L2) (by omega)) (Rat.mul_nonneg hAR.2.1 (by grind))
    (by have := rat_mul_le_mul_nonneg hAR.2.1 (by grind) hAR.2.2 hL2.2; simpa [Rat.one_mul] using this)
  have hSumLe : ratOf (mul32v (expf (sub32v left.m mNew)) left.l) +
      ratOf (mul32v (expf (sub32v right.m mNew)) right.l) ≤ ((L1 + L2 : Nat) : Rat) := by
    rw [Rat.natCast_add]; exact rat_add_le_add hTermL.2.2 hTermR.2.2
  have hOneGe : (1 : Rat) ≤ ratOf (mul32v (expf (sub32v left.m mNew)) left.l) +
      ratOf (mul32v (expf (sub32v right.m mNew)) right.l) := by
    rcases hMax.1 with heq | heq
    · have hAL1 : expf (sub32v left.m mNew) = 0x3F80_0000 := by
        rcases sub32v_self_eq_zero hmL hMax.2.1 (by change ratOf left.m = ratOf (detMaxU32 left.m right.m); rw [heq])
          with h0 | h0 <;> rw [h0]
        · exact expf_zero_eq_one.1
        · exact expf_zero_eq_one.2
      have hTLGe1 := (mul32v_interval hAL.1 hlL (onGrid_two_zpow 0 (by omega)) (onGrid_nat_le_pow24 (n := L1) (by omega))
        (zpow_abs_le_pow127 (k := 0) (by omega)) (nat_abs_le_pow127 (n := L1) (by omega))
        (by rw [hAL1, ratOf_one_eq, Rat.one_mul]; exact hL1.1)
        (by have := rat_mul_le_mul_nonneg hAL.2.1 (by grind) hAL.2.2 hL1.2; simpa [Rat.one_mul] using this)).2.1
      grind
    · have hAR1 : expf (sub32v right.m mNew) = 0x3F80_0000 := by
        rcases sub32v_self_eq_zero hmR hMax.2.1 (by change ratOf right.m = ratOf (detMaxU32 left.m right.m); rw [heq])
          with h0 | h0 <;> rw [h0]
        · exact expf_zero_eq_one.1
        · exact expf_zero_eq_one.2
      have hTRGe1 := (mul32v_interval hAR.1 hlR (onGrid_two_zpow 0 (by omega)) (onGrid_nat_le_pow24 (n := L2) (by omega))
        (zpow_abs_le_pow127 (k := 0) (by omega)) (nat_abs_le_pow127 (n := L2) (by omega))
        (by rw [hAR1, ratOf_one_eq, Rat.one_mul]; exact hL2.1)
        (by have := rat_mul_le_mul_nonneg hAR.2.1 (by grind) hAR.2.2 hL2.2; simpa [Rat.one_mul] using this)).2.1
      grind
  exact add32v_interval hTermL.1 hTermR.1 (onGrid_two_zpow 0 (by omega)) (onGrid_nat_le_pow24 hLsum)
    (zpow_abs_le_pow127 (k := 0) (by omega)) (nat_abs_le_pow127 hLsum) hOneGe hSumLe

end DenomBounds

end Attention
end IxNN
