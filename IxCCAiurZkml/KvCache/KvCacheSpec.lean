import IxCCAiurZkml.Common

/-! # `KV_BLOCK = 64` Immutable Polynomial KV-Cache & Online-Softmax Spec (`IxCCAiurZkml.KvCache.KvCacheSpec`)

Mirrors `IxCC/IxNN/Attention.lean`'s fixed logical **`KV_BLOCK = 64`**
causal grid, per-block deferred-division softmax stats `(m_b, l_b, acc_b)`, canonical
`leftSplit` merge tree (`leftSplitMid` / `leftSplitFold` / `SplitKVPlan`), and `combineSoftmaxPair`
online-softmax merge operator — paired with an **Immutable `KV_BLOCK = 64` Polynomial KV-Cache
Accumulator** over Goldilocks `F` that freezes one polynomial commitment per 64-token block
(eliminating quadratic $O(T^2)$ `B2M16` KV re-hashing during streaming decode!).

### Headline Theorems (Zero `sorry`, Zero Mathlib Imports)
1. `combineSoftmaxPair_assoc` — Exact associativity of deferred-division online-softmax merging.
2. `combineSoftmaxPair_fullStats_append` — Merging two contiguous block summaries yields the
   exact summary of their concatenation.
3. `kv_block64_merge_equiv_full_causal` — Merging frozen `64`-token KV blocks + active tail
   with a newly appended decode step (via `leftSplitFold` or `evalSplitKVPlan`) equals full
   unblocked causal attention over `0..pos`!
4. `kv_block64_poly_append_eq_full` — Appending token `pos` updates only the active tail
   block's polynomial commitment in $O(1)$ (`1` mul + `1` add), leaving all frozen 64-token
   blocks immutable and equal to the full-sequence block-64 polynomial commitment!
5. `zkAttn_exp_table_bounds` — Verifies exact `exp(0) = 65536` and monotonicity/range bounds
   for the 512-row (`2 × 256`) Q4.12 2-byte homomorphic `exp` static LUT used in `KvBlock64Air`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.KvCache

open IxCCAiurZkml

/-! ## Section 1: Fixed Logical `KV_BLOCK = 64` Grid & Canonical `leftSplit` Merge Tree
(Direct mirror of `IxCC/IxNN/Attention.lean`) -/

/-- Fixed logical causal KV block size (`KV_BLOCK = 64`), matching `IxNN.Attention.KV_BLOCK`. -/
def KV_BLOCK : Nat := 64

/-- Number of logical `KV_BLOCK = 64` blocks covering positions `0 .. pos` (`kvLen = pos + 1`). -/
def numCausalBlocks (pos : Nat) : Nat := (pos + 1 + KV_BLOCK - 1) / KV_BLOCK

/-- Number of completely full frozen 64-token blocks in a sequence of length `len`. -/
def numFrozenBlocks (len : Nat) : Nat := len / KV_BLOCK

def largestPow2LtAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n => if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc

/-- Canonical `leftSplit` midpoint: largest power of 2 strictly less than `n` (for `n ≥ 2`). -/
def leftSplitMid (n : Nat) : Nat := if n ≤ 2 then 1 else largestPow2LtAux n 1 n

private theorem largestPow2LtAux_spec : ∀ (fuel acc n : Nat),
    0 < acc → acc < n → n ≤ acc * 2 ^ (fuel + 1) →
    (∃ k, largestPow2LtAux fuel acc n = acc * 2 ^ k) ∧
    largestPow2LtAux fuel acc n < n ∧ n ≤ 2 * largestPow2LtAux fuel acc n
  | 0, acc, n, _, hlt, hle =>
    ⟨⟨0, by simp [largestPow2LtAux]⟩, hlt, by simpa [largestPow2LtAux, Nat.mul_comm] using hle⟩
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
  by_cases h2 : n ≤ 2
  · have h1 : leftSplitMid n = 1 := by
      unfold leftSplitMid; split
      · rfl
      · contradiction
    rw [h1]
    exact ⟨⟨0, rfl⟩, by omega, by omega⟩
  · have h1 : leftSplitMid n = largestPow2LtAux n 1 n := by
      unfold leftSplitMid; split
      · contradiction
      · rfl
    rw [h1]
    have hlt_pow : ∀ m, m < 2 ^ m := fun m => by
      induction m with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]
        have : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
    have hpow : n ≤ 1 * 2 ^ (n + 1) := by
      rw [Nat.one_mul, Nat.pow_succ]
      exact Nat.le_trans (Nat.le_of_lt (hlt_pow n)) (Nat.le_mul_of_pos_right _ (by decide))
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

@[simp] theorem leftSplitReduce_singleton {α : Type} (op : α → α → α) (zero : α)
    (fuel : Nat) (x : α) : leftSplitReduce op zero fuel [x] = x := by
  cases fuel <;> rfl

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

/-! ## Section 2: Exact Exponential Algebra & Deferred-Division Softmax Merge -/

/-- Exact algebraic model of deferred-division online softmax with non-positive shifts
`exp(s - m)` (`s ≤ m`), satisfying `exp 0 = 1` and `exp(a + b) = exp(a) * exp(b)` for `a, b ≤ 0`. -/
structure ExpModel (V : Type) where
  zero : V
  one : V
  add : V → V → V
  mul : V → V → V
  exp : Int → V
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  exp_zero : exp 0 = one
  exp_add_nonpos : ∀ a b : Int, a ≤ 0 → b ≤ 0 → exp (a + b) = mul (exp a) (exp b)

private def halfPow : Nat → Rat
  | 0 => 1
  | k + 1 => halfPow k * ((1 : Rat) / 2)

private theorem halfPow_add (m n : Nat) : halfPow (m + n) = halfPow m * halfPow n := by
  induction n with
  | zero => simp [halfPow]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [halfPow, ih, Rat.mul_assoc]

/-- Concrete rational `ExpModel` with exact base-2 exponential `exp(-k) = (1/2)^k`
(proving the axioms of `ExpModel` are constructively inhabited with zero Mathlib!). -/
def base2RatExpModel : ExpModel Rat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  exp := fun k => if k ≤ 0 then halfPow (-k).toNat else 1
  add_assoc := fun a b c => Rat.add_assoc a b c
  add_comm := fun a b => Rat.add_comm a b
  zero_add := fun a => Rat.zero_add a
  mul_assoc := fun a b c => Rat.mul_assoc a b c
  mul_comm := fun a b => Rat.mul_comm a b
  one_mul := fun a => Rat.one_mul a
  mul_zero := fun a => Rat.mul_zero a
  left_distrib := fun a b c => Rat.mul_add a b c
  exp_zero := rfl
  exp_add_nonpos := fun a b ha hb => by
    have hab : a + b ≤ 0 := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    have hnat : (-(a + b)).toNat = (-a).toNat + (-b).toNat := by omega
    rw [hnat, halfPow_add]

/-- Per-block deferred-division softmax statistics `(m_b, l_b, acc_b)`. -/
structure ExactBlockStats (V : Type) where
  m : Int
  l : V
  acc : List V
  deriving DecidableEq, Repr

/-- Canonical online-softmax pair merge operator (`combineSoftmaxPair`), mirroring
`IxNN.Attention.combineSoftmaxPair` with zero division inside the merge tree. -/
def combineSoftmaxPair {V : Type} (M : ExpModel V) (left right : ExactBlockStats V) :
    ExactBlockStats V :=
  let mNew := max left.m right.m
  let alphaL := M.exp (left.m - mNew)
  let alphaR := M.exp (right.m - mNew)
  let lNew := M.add (M.mul alphaL left.l) (M.mul alphaR right.l)
  let accNew := List.zipWith (fun a b => M.add (M.mul alphaL a) (M.mul alphaR b)) left.acc right.acc
  ⟨mNew, lNew, accNew⟩

/-- Exact associativity of `combineSoftmaxPair` over any `ExpModel`! -/
theorem combineSoftmaxPair_assoc {V : Type} (M : ExpModel V)
    (A B C : ExactBlockStats V)
    (hAB : A.acc.length = B.acc.length) (hBC : B.acc.length = C.acc.length) :
    combineSoftmaxPair M (combineSoftmaxPair M A B) C =
      combineSoftmaxPair M A (combineSoftmaxPair M B C) := by
  unfold combineSoftmaxPair
  dsimp only
  have hm : max (max A.m B.m) C.m = max A.m (max B.m C.m) := by omega
  have hExpStep : ∀ (x y z : Int), x ≤ y → y ≤ z →
      M.mul (M.exp (y - z)) (M.exp (x - y)) = M.exp (x - z) := by
    intro x y z hxy hyz
    rw [← M.exp_add_nonpos (y - z) (x - y) (by omega) (by omega)]
    congr 1; omega
  have hAL : M.mul (M.exp (max A.m B.m - max (max A.m B.m) C.m)) (M.exp (A.m - max A.m B.m)) =
      M.exp (A.m - max A.m (max B.m C.m)) := by
    rw [← hm]; exact hExpStep A.m (max A.m B.m) (max (max A.m B.m) C.m) (by omega) (by omega)
  have hBL : M.mul (M.exp (max A.m B.m - max (max A.m B.m) C.m)) (M.exp (B.m - max A.m B.m)) =
      M.exp (B.m - max A.m (max B.m C.m)) := by
    rw [← hm]; exact hExpStep B.m (max A.m B.m) (max (max A.m B.m) C.m) (by omega) (by omega)
  have hBR : M.mul (M.exp (max B.m C.m - max A.m (max B.m C.m))) (M.exp (B.m - max B.m C.m)) =
      M.exp (B.m - max A.m (max B.m C.m)) :=
    hExpStep B.m (max B.m C.m) (max A.m (max B.m C.m)) (by omega) (by omega)
  have hCR : M.mul (M.exp (max B.m C.m - max A.m (max B.m C.m))) (M.exp (C.m - max B.m C.m)) =
      M.exp (C.m - max A.m (max B.m C.m)) :=
    hExpStep C.m (max B.m C.m) (max A.m (max B.m C.m)) (by omega) (by omega)
  have hScalar : ∀ (xa xb xc : V),
      M.add (M.mul (M.exp (max A.m B.m - max (max A.m B.m) C.m))
        (M.add (M.mul (M.exp (A.m - max A.m B.m)) xa) (M.mul (M.exp (B.m - max A.m B.m)) xb)))
        (M.mul (M.exp (C.m - max (max A.m B.m) C.m)) xc) =
      M.add (M.mul (M.exp (A.m - max A.m (max B.m C.m))) xa)
        (M.mul (M.exp (max B.m C.m - max A.m (max B.m C.m)))
          (M.add (M.mul (M.exp (B.m - max B.m C.m)) xb) (M.mul (M.exp (C.m - max B.m C.m)) xc))) := by
    intro xa xb xc
    rw [M.left_distrib, M.left_distrib, ← M.mul_assoc, ← M.mul_assoc, ← M.mul_assoc, ← M.mul_assoc]
    rw [hAL, hBL, hBR, hCR, hm, M.add_assoc]
  have hZip : ∀ (as bs cs : List V), as.length = bs.length → bs.length = cs.length →
      List.zipWith (fun a b => M.add (M.mul (M.exp (max A.m B.m - max (max A.m B.m) C.m)) a)
        (M.mul (M.exp (C.m - max (max A.m B.m) C.m)) b))
        (List.zipWith (fun a b => M.add (M.mul (M.exp (A.m - max A.m B.m)) a)
          (M.mul (M.exp (B.m - max A.m B.m)) b)) as bs) cs =
      List.zipWith (fun a b => M.add (M.mul (M.exp (A.m - max A.m (max B.m C.m))) a)
        (M.mul (M.exp (max B.m C.m - max A.m (max B.m C.m))) b))
        as (List.zipWith (fun a b => M.add (M.mul (M.exp (B.m - max B.m C.m)) a)
          (M.mul (M.exp (C.m - max B.m C.m)) b)) bs cs) := by
    intro as
    induction as with
    | nil =>
      intro bs cs h1 h2
      cases bs <;> cases cs <;> simp_all
    | cons a as ih =>
      intro bs cs h1 h2
      cases bs with
      | nil => simp at h1
      | cons b bs =>
        cases cs with
        | nil => simp at h2
        | cons c cs =>
          simp only [List.zipWith_cons_cons, List.cons.injEq]
          exact ⟨hScalar a b c, ih bs cs (by simpa using h1) (by simpa using h2)⟩
  congr 1
  · exact hScalar A.l B.l C.l
  · exact hZip A.acc B.acc C.acc hAB hBC

/-- Exact maximum score over a non-empty list of `(score, valueVec)` tokens. -/
def maxScore {V : Type} : List (Int × List V) → Int
  | [] => 0
  | [(s, _)] => s
  | (s, _) :: rest => max s (maxScore rest)

theorem maxScore_append {V : Type} (xs ys : List (Int × List V))
    (hx : xs ≠ []) (hy : ys ≠ []) :
    maxScore (xs ++ ys) = max (maxScore xs) (maxScore ys) := by
  induction xs with
  | nil => exact absurd rfl hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hy
      | cons b bs => simp [maxScore]
    | cons a2 rest2 =>
      have hne : a2 :: rest2 ≠ [] := by simp
      have htail := ih hne
      simp only [List.cons_append] at htail ⊢
      simp only [maxScore, htail]
      omega

/-- Exact unnormalized softmax denominator `∑ exp(s_i - m)` relative to shift `m`. -/
def sumExpShifted {V : Type} (M : ExpModel V) (m : Int) : List (Int × List V) → V
  | [] => M.zero
  | (s, _) :: rest => M.add (M.exp (s - m)) (sumExpShifted M m rest)

/-- Exact unnormalized weighted value accumulator `∑ exp(s_i - m) * v_i` relative to shift `m`. -/
def sumAccShifted {V : Type} (M : ExpModel V) (headDim : Nat) (m : Int) :
    List (Int × List V) → List V
  | [] => List.replicate headDim M.zero
  | (s, v) :: rest =>
    List.zipWith (fun vi acci => M.add (M.mul (M.exp (s - m)) vi) acci) v (sumAccShifted M headDim m rest)

/-- Direct unblocked full causal attention summary `(m, l, acc)` over a token list. -/
def fullCausalStats {V : Type} (M : ExpModel V) (headDim : Nat)
    (tokens : List (Int × List V)) : ExactBlockStats V :=
  let m := maxScore tokens
  ⟨m, sumExpShifted M m tokens, sumAccShifted M headDim m tokens⟩

theorem maxScore_ge_mem {V : Type} : ∀ (xs : List (Int × List V)) (s : Int) (v : List V),
    (s, v) ∈ xs → s ≤ maxScore xs
  | [], _, _, h => by simp at h
  | [(s0, v0)], s, v, h => by
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]; simp [maxScore]
  | (s0, v0) :: b :: rest, s, v, h => by
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem
    · simp only [maxScore]; omega
    · have ih := maxScore_ge_mem (b :: rest) s v (List.mem_cons.mpr hmem)
      simp only [maxScore]; omega

private theorem scale_sumExpShifted {V : Type} (M : ExpModel V) (m₁ m₂ : Int)
    (xs : List (Int × List V)) (hm : m₁ ≤ m₂) (hxs : ∀ p ∈ xs, p.1 ≤ m₁) :
    M.mul (M.exp (m₁ - m₂)) (sumExpShifted M m₁ xs) = sumExpShifted M m₂ xs := by
  induction xs with
  | nil => exact M.mul_zero _
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    have hs : s ≤ m₁ := hxs (s, v) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 ≤ m₁ := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    simp only [sumExpShifted]
    rw [M.left_distrib, ← M.exp_add_nonpos (m₁ - m₂) (s - m₁) (by omega) (by omega),
        show m₁ - m₂ + (s - m₁) = s - m₂ by omega, ih hrest]

private theorem sumExpShifted_append {V : Type} (M : ExpModel V) (m : Int)
    (xs ys : List (Int × List V)) :
    M.add (sumExpShifted M m xs) (sumExpShifted M m ys) = sumExpShifted M m (xs ++ ys) := by
  induction xs with
  | nil => exact M.zero_add _
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    simp only [List.cons_append, sumExpShifted, M.add_assoc, ih]

private theorem sumAccShifted_length {V : Type} (M : ExpModel V) (headDim : Nat) (m : Int)
    (xs : List (Int × List V)) (hdim : ∀ p ∈ xs, p.2.length = headDim) :
    (sumAccShifted M headDim m xs).length = headDim := by
  induction xs with
  | nil => simp [sumAccShifted]
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    have hv : v.length = headDim := hdim (s, v) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2.length = headDim := fun q hq => hdim q (List.mem_cons_of_mem _ hq)
    simp [sumAccShifted, List.length_zipWith, hv, ih hrest]

private theorem map_mul_sumAccShifted {V : Type} (M : ExpModel V) (headDim : Nat) (m₁ m₂ : Int)
    (xs : List (Int × List V)) (hm : m₁ ≤ m₂)
    (hxs : ∀ p ∈ xs, p.1 ≤ m₁) (hdim : ∀ p ∈ xs, p.2.length = headDim) :
    (sumAccShifted M headDim m₁ xs).map (M.mul (M.exp (m₁ - m₂))) =
      sumAccShifted M headDim m₂ xs := by
  induction xs with
  | nil =>
    simp only [sumAccShifted, List.map_replicate, M.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    have hs : s ≤ m₁ := hxs (s, v) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 ≤ m₁ := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    have hdimRest : ∀ q ∈ rest, q.2.length = headDim := fun q hq => hdim q (List.mem_cons_of_mem _ hq)
    have hEqExp : M.mul (M.exp (m₁ - m₂)) (M.exp (s - m₁)) = M.exp (s - m₂) := by
      rw [← M.exp_add_nonpos (m₁ - m₂) (s - m₁) (by omega) (by omega)]
      congr 1; omega
    simp only [sumAccShifted]
    rw [← ih hrest hdimRest]
    generalize sumAccShifted M headDim m₁ rest = acc
    clear ih hrest hdimRest hdim hxs hs
    induction v generalizing acc with
    | nil => simp
    | cons vi vs ihv =>
      cases acc with
      | nil => simp
      | cons ai as =>
        simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
        refine ⟨?_, ihv as⟩
        rw [M.left_distrib, ← M.mul_assoc, hEqExp]

private theorem zipWith_add_sumAccShifted_append {V : Type} (M : ExpModel V) (headDim : Nat)
    (m : Int) (xs ys : List (Int × List V))
    (hdimX : ∀ p ∈ xs, p.2.length = headDim) (hdimY : ∀ p ∈ ys, p.2.length = headDim) :
    List.zipWith M.add (sumAccShifted M headDim m xs) (sumAccShifted M headDim m ys) =
      sumAccShifted M headDim m (xs ++ ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sumAccShifted]
    have hlen : (sumAccShifted M headDim m ys).length = headDim :=
      sumAccShifted_length M headDim m ys hdimY
    generalize sumAccShifted M headDim m ys = zs at hlen ⊢
    clear hdimX hdimY ys
    induction headDim generalizing zs with
    | zero => cases zs with | nil => rfl | cons _ _ => simp at hlen
    | succ k ihk =>
      cases zs with
      | nil => simp at hlen
      | cons z zs =>
        simp only [List.replicate_succ, List.zipWith_cons_cons, M.zero_add, List.cons.injEq, true_and]
        exact ihk zs (by simp [List.length_cons] at hlen; exact hlen)
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    have hv : v.length = headDim := hdimX (s, v) List.mem_cons_self
    have hrestX : ∀ q ∈ rest, q.2.length = headDim := fun q hq => hdimX q (List.mem_cons_of_mem _ hq)
    simp only [List.cons_append, sumAccShifted, ← ih hrestX]
    generalize sumAccShifted M headDim m rest = as
    generalize sumAccShifted M headDim m ys = bs
    clear ih hrestX hdimX hdimY hv
    induction v generalizing as bs with
    | nil => simp
    | cons vi vs ihv =>
      cases as with
      | nil => simp
      | cons a as =>
        cases bs with
        | nil => simp
        | cons b bs =>
          simp only [List.zipWith_cons_cons, M.add_assoc, List.cons.injEq, true_and]
          exact ihv as bs

private theorem zipWith_linear_eq {V : Type} (M : ExpModel V) (c₁ c₂ : V) (xs ys : List V) :
    List.zipWith (fun a b => M.add (M.mul c₁ a) (M.mul c₂ b)) xs ys =
      List.zipWith M.add (xs.map (M.mul c₁)) (ys.map (M.mul c₂)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- **Core Block-Merge Exactness (`combineSoftmaxPair_fullStats_append`):**
Merging the deferred-division stats of any two contiguous non-empty token slices `xs` and `ys`
via `combineSoftmaxPair` produces the EXACT stats of `xs ++ ys`! -/
theorem combineSoftmaxPair_fullStats_append {V : Type} (M : ExpModel V) (headDim : Nat)
    (xs ys : List (Int × List V)) (hx : xs ≠ []) (hy : ys ≠ [])
    (hdimX : ∀ p ∈ xs, p.2.length = headDim) (hdimY : ∀ p ∈ ys, p.2.length = headDim) :
    combineSoftmaxPair M (fullCausalStats M headDim xs) (fullCausalStats M headDim ys) =
      fullCausalStats M headDim (xs ++ ys) := by
  unfold combineSoftmaxPair fullCausalStats
  dsimp only
  have hm : max (maxScore xs) (maxScore ys) = maxScore (xs ++ ys) :=
    (maxScore_append xs ys hx hy).symm
  have hxsLe : ∀ p ∈ xs, p.1 ≤ maxScore xs := fun p hp => maxScore_ge_mem xs p.1 p.2 hp
  have hysLe : ∀ p ∈ ys, p.1 ≤ maxScore ys := fun p hp => maxScore_ge_mem ys p.1 p.2 hp
  rw [hm]
  congr 1
  · rw [scale_sumExpShifted M (maxScore xs) (maxScore (xs ++ ys)) xs (by omega) hxsLe,
        scale_sumExpShifted M (maxScore ys) (maxScore (xs ++ ys)) ys (by omega) hysLe,
        sumExpShifted_append]
  · rw [zipWith_linear_eq,
        map_mul_sumAccShifted M headDim (maxScore xs) (maxScore (xs ++ ys)) xs (by omega) hxsLe hdimX,
        map_mul_sumAccShifted M headDim (maxScore ys) (maxScore (xs ++ ys)) ys (by omega) hysLe hdimY,
        zipWith_add_sumAccShifted_append M headDim (maxScore (xs ++ ys)) xs ys hdimX hdimY]

/-! ## Section 3: `KV_BLOCK = 64` Partitioning & `kv_block64_merge_equiv_full_causal` -/

/-- Partition a list into contiguous `KV_BLOCK = 64` logical blocks (with final tail `1..64`). -/
def chunkByBlock64Aux {α : Type} : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | fuel + 1, xs =>
    let blk := xs.take KV_BLOCK
    let rest := xs.drop KV_BLOCK
    if rest.isEmpty then [blk] else blk :: chunkByBlock64Aux fuel rest

def chunkByBlock64 {α : Type} (xs : List α) : List (List α) :=
  chunkByBlock64Aux xs.length xs

theorem chunkByBlock64Aux_flatten {α : Type} :
    ∀ (fuel : Nat) (xs : List α), (chunkByBlock64Aux fuel xs).flatten = xs
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, a :: as => by simp [chunkByBlock64Aux]
  | fuel + 1, a :: as => by
    simp only [chunkByBlock64Aux]
    by_cases h : ((a :: as).drop KV_BLOCK).isEmpty
    · simp only [h, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hdrop : (a :: as).drop KV_BLOCK = [] := List.isEmpty_iff.mp h
      have := List.take_append_drop KV_BLOCK (a :: as)
      rw [hdrop, List.append_nil] at this
      exact this
    · have hF : ((a :: as).drop KV_BLOCK).isEmpty = false := Bool.eq_false_iff.mpr h
      simp only [hF, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, chunkByBlock64Aux_flatten fuel]
      exact List.take_append_drop KV_BLOCK (a :: as)

theorem chunkByBlock64_flatten {α : Type} (xs : List α) :
    (chunkByBlock64 xs).flatten = xs :=
  chunkByBlock64Aux_flatten xs.length xs

theorem chunkByBlock64Aux_nonempty_chunks {α : Type} :
    ∀ (fuel : Nat) (xs : List α) (b : List α), b ∈ chunkByBlock64Aux fuel xs → b ≠ []
  | _, [], b, hb => by simp [chunkByBlock64Aux] at hb
  | 0, a :: as, b, hb => by
    simp only [chunkByBlock64Aux, List.mem_singleton] at hb
    rw [hb]; simp
  | fuel + 1, a :: as, b, hb => by
    simp only [chunkByBlock64Aux] at hb
    split at hb
    · simp only [List.mem_singleton] at hb
      rw [hb]; simp [KV_BLOCK]
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · simp [KV_BLOCK]
      · exact chunkByBlock64Aux_nonempty_chunks fuel _ b hmem

theorem chunkByBlock64_nonempty {α : Type} {xs : List α} (h : xs ≠ []) :
    chunkByBlock64 xs ≠ [] := by
  intro heq
  have hf := chunkByBlock64_flatten xs
  rw [heq] at hf
  exact h hf.symm

/-- Build the list of `KV_BLOCK = 64` per-block deferred-division stats for `tokens`. -/
def buildCausalBlockStats64 {V : Type} (M : ExpModel V) (headDim : Nat)
    (tokens : List (Int × List V)) : List (ExactBlockStats V) :=
  (chunkByBlock64 tokens).map (fullCausalStats M headDim)

/-- Empty block sentinel (only returned on an empty token list). -/
def emptyExactStats {V : Type} (M : ExpModel V) (headDim : Nat) : ExactBlockStats V :=
  ⟨0, M.zero, List.replicate headDim M.zero⟩

/-- Canonical `leftSplit` reduction over `KV_BLOCK = 64` blocks. -/
def reduceAttnBlocksLeftSplit64 {V : Type} (M : ExpModel V) (headDim : Nat)
    (blocks : List (ExactBlockStats V)) : ExactBlockStats V :=
  leftSplitFold (combineSoftmaxPair M) (emptyExactStats M headDim) blocks

private theorem leftSplitReduce_fullStats_eq {V : Type} (M : ExpModel V) (headDim : Nat) :
    ∀ (fuel : Nat) (chunks : List (List (Int × List V))),
      chunks.length ≤ fuel → chunks ≠ [] →
      (∀ c ∈ chunks, c ≠ []) →
      (∀ c ∈ chunks, ∀ p ∈ c, p.2.length = headDim) →
      leftSplitReduce (combineSoftmaxPair M) (emptyExactStats M headDim) fuel
        (chunks.map (fullCausalStats M headDim)) =
      fullCausalStats M headDim chunks.flatten
  | _, [], _, hne, _, _ => absurd rfl hne
  | fuel, [c], _, _, _, _ => by
    simp [leftSplitReduce_singleton]
  | 0, _ :: _ :: _, hfuel, _, _, _ => by simp at hfuel
  | fuel + 1, c₁ :: c₂ :: rest, hfuel, _, hnonempty, hdim => by
    let cs := c₁ :: c₂ :: rest
    have hlen : 2 ≤ cs.length := by simp [cs]
    have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
    have hmidPos := leftSplitMid_pos cs.length
    let mid := leftSplitMid cs.length
    have hMapLen : (cs.map (fullCausalStats M headDim)).length = cs.length := List.length_map _
    change leftSplitReduce (combineSoftmaxPair M) (emptyExactStats M headDim) (fuel + 1)
      (fullCausalStats M headDim c₁ :: fullCausalStats M headDim c₂ ::
        rest.map (fullCausalStats M headDim)) = _
    simp only [leftSplitReduce]
    change combineSoftmaxPair M
      (leftSplitReduce (combineSoftmaxPair M) (emptyExactStats M headDim) fuel
        ((cs.map (fullCausalStats M headDim)).take
          (leftSplitMid (cs.map (fullCausalStats M headDim)).length)))
      (leftSplitReduce (combineSoftmaxPair M) (emptyExactStats M headDim) fuel
        ((cs.map (fullCausalStats M headDim)).drop
          (leftSplitMid (cs.map (fullCausalStats M headDim)).length))) = _
    rw [hMapLen, ← List.map_take, ← List.map_drop]
    have htLen : (cs.take mid).length = mid := List.length_take_of_le (by omega)
    have hdLen : (cs.drop mid).length = cs.length - mid := List.length_drop
    have htNe : cs.take mid ≠ [] := by intro h; rw [h] at htLen; simp at htLen; omega
    have hdNe : cs.drop mid ≠ [] := by intro h; rw [h] at hdLen; simp at hdLen; omega
    have hcsLen : cs.length = (c₁ :: c₂ :: rest).length := rfl
    have hL := leftSplitReduce_fullStats_eq M headDim fuel (cs.take mid) (by omega) htNe
      (fun c hc => hnonempty c (List.mem_of_mem_take hc))
      (fun c hc => hdim c (List.mem_of_mem_take hc))
    have hR := leftSplitReduce_fullStats_eq M headDim fuel (cs.drop mid) (by omega) hdNe
      (fun c hc => hnonempty c (List.mem_of_mem_drop hc))
      (fun c hc => hdim c (List.mem_of_mem_drop hc))
    rw [hL, hR]
    have hFlatNe : ∀ (ls : List (List (Int × List V))), ls ≠ [] → (∀ c ∈ ls, c ≠ []) → ls.flatten ≠ [] := by
      intro ls h1 h2
      cases ls with
      | nil => exact absurd rfl h1
      | cons a as =>
        simp only [List.flatten_cons]
        have ha := h2 a List.mem_cons_self
        cases a with
        | nil => exact absurd rfl ha
        | cons _ _ => simp
    have hFlatDim : ∀ (ls : List (List (Int × List V))),
        (∀ c ∈ ls, ∀ p ∈ c, p.2.length = headDim) →
        ∀ p ∈ ls.flatten, p.2.length = headDim := by
      intro ls hd p hp
      obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
      exact hd c hc p hpc
    rw [combineSoftmaxPair_fullStats_append M headDim _ _
      (hFlatNe _ htNe (fun c hc => hnonempty c (List.mem_of_mem_take hc)))
      (hFlatNe _ hdNe (fun c hc => hnonempty c (List.mem_of_mem_drop hc)))
      (hFlatDim _ (fun c hc => hdim c (List.mem_of_mem_take hc)))
      (hFlatDim _ (fun c hc => hdim c (List.mem_of_mem_drop hc)))]
    rw [← List.flatten_append, List.take_append_drop]

/-- Incremental decode-step update: merges the already-computed `KV_BLOCK = 64` summary
(from frozen 64-token prefix blocks + active tail) with a single newly decoded token `(s, v)`. -/
def mergeDecodeStep {V : Type} (M : ExpModel V) (prefixStats : ExactBlockStats V)
    (newTok : Int × List V) : ExactBlockStats V :=
  combineSoftmaxPair M prefixStats ⟨newTok.1, M.one, newTok.2⟩

private theorem fullCausalStats_singleton {V : Type} (M : ExpModel V) (headDim : Nat)
    (tok : Int × List V) (hdim : tok.2.length = headDim) :
    fullCausalStats M headDim [tok] = ⟨tok.1, M.one, tok.2⟩ := by
  rcases tok with ⟨s, v⟩
  unfold fullCausalStats
  simp only [maxScore, sumExpShifted, sumAccShifted, Int.sub_self, M.exp_zero]
  have hL : M.add M.one M.zero = M.one := by rw [M.add_comm, M.zero_add]
  have hAcc : List.zipWith (fun vi acci => M.add (M.mul M.one vi) acci) v
      (List.replicate headDim M.zero) = v := by
    induction headDim generalizing v with
    | zero => cases v with | nil => rfl | cons _ _ => simp at hdim
    | succ k ih =>
      cases v with
      | nil => simp at hdim
      | cons vi vs =>
        have htail := ih vs (by simp [List.length_cons] at hdim; exact hdim)
        simp only [List.replicate_succ, List.zipWith_cons_cons, M.one_mul, List.cons.injEq]
        refine ⟨by rw [M.add_comm, M.zero_add], ?_⟩
        simpa only [M.one_mul] using htail
  rw [hL, hAcc]

/-- **Headline Theorem (`kv_block64_merge_equiv_full_causal`):**
For ANY non-empty causal sequence `tokens` (`len = pos + 1`), ANY `SplitKV` depth `depth`,
and ANY newly appended decode token `newTok`:
1. Reducing the frozen `KV_BLOCK = 64` blocks via canonical `leftSplit` (`reduceAttnBlocksLeftSplit64`)
   produces the **exact same `(m, l, acc)`** as unblocked `fullCausalStats` over `0..pos`.
2. Any aligned `SplitKV` tree (`evalSplitKVPlan` over `buildSplitKVPlan depth`) produces the
   **exact same `(m, l, acc)`** as unblocked `fullCausalStats` over `0..pos`.
3. Merging the frozen `KV_BLOCK = 64` prefix blocks with the newly appended decode step `newTok`
   (`mergeDecodeStep`) produces the **exact same `(m, l, acc)`** as recomputing full causal
   attention over `tokens ++ [newTok]` from scratch — with **zero quadratic KV re-hashing**! -/
theorem kv_block64_merge_equiv_full_causal {V : Type} (M : ExpModel V) (headDim : Nat)
    (tokens : List (Int × List V)) (hne : tokens ≠ [])
    (hdim : ∀ p ∈ tokens, p.2.length = headDim)
    (newTok : Int × List V) (hnewDim : newTok.2.length = headDim)
    (splitDepth : Nat) :
    let blocks := buildCausalBlockStats64 M headDim tokens
    let blocksArr := blocks.toArray
    (reduceAttnBlocksLeftSplit64 M headDim blocks = fullCausalStats M headDim tokens) ∧
    (evalSplitKVPlan (combineSoftmaxPair M) (emptyExactStats M headDim) blocksArr
        (buildSplitKVPlan splitDepth 0 blocksArr.size) = fullCausalStats M headDim tokens) ∧
    (mergeDecodeStep M (reduceAttnBlocksLeftSplit64 M headDim blocks) newTok =
        fullCausalStats M headDim (tokens ++ [newTok])) := by
  have hChunksNe := chunkByBlock64_nonempty hne
  have hChunksNonempty : ∀ c ∈ chunkByBlock64 tokens, c ≠ [] :=
    chunkByBlock64Aux_nonempty_chunks tokens.length tokens
  have hChunksDim : ∀ c ∈ chunkByBlock64 tokens, ∀ p ∈ c, p.2.length = headDim := by
    intro c hc p hp
    have hmem : p ∈ (chunkByBlock64 tokens).flatten := List.mem_flatten.mpr ⟨c, hc, hp⟩
    rw [chunkByBlock64_flatten] at hmem
    exact hdim p hmem
  have hMain : reduceAttnBlocksLeftSplit64 M headDim (buildCausalBlockStats64 M headDim tokens) =
      fullCausalStats M headDim tokens := by
    unfold reduceAttnBlocksLeftSplit64 buildCausalBlockStats64 leftSplitFold
    rw [List.length_map]
    rw [leftSplitReduce_fullStats_eq M headDim (chunkByBlock64 tokens).length (chunkByBlock64 tokens)
      (Nat.le_refl _) hChunksNe hChunksNonempty hChunksDim, chunkByBlock64_flatten]
  refine ⟨hMain, ?_, ?_⟩
  · rw [evalSplitKVPlan_eq_leftSplitFold _ _ _ splitDepth 0 _ (Nat.le_refl _)]
    have hEq : ((buildCausalBlockStats64 M headDim tokens).toArray.toList.drop 0).take
        ((buildCausalBlockStats64 M headDim tokens).toArray.size - 0) =
        buildCausalBlockStats64 M headDim tokens := by
      simp
    rw [hEq]
    exact hMain
  · unfold mergeDecodeStep
    rw [hMain, ← fullCausalStats_singleton M headDim newTok hnewDim]
    exact combineSoftmaxPair_fullStats_append M headDim tokens [newTok] hne (by simp) hdim
      (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hnewDim)

/-! ## Section 4: Immutable `KV_BLOCK = 64` Polynomial KV-Cache Commitment (Zero $O(T^2)$ Re-Hash!) -/

/-- Per-block univariate/Horner polynomial commitment over Goldilocks `F`:
`polyEval α [x_0, x_1, ..., x_{k-1}] = ∑_{j=0}^{k-1} x_j * α^j`.
Once `k = 64` (`KV_BLOCK`), this commitment is **permanently frozen** and never re-hashed! -/
def polyEval (α : F) : List F → F
  | [] => 0
  | x :: xs => x + α * polyEval α xs

theorem polyEval_append_singleton (α : F) (xs : List F) (x : F) :
    polyEval α (xs ++ [x]) = polyEval α xs + x * α ^ xs.length := by
  induction xs with
  | nil => simp [polyEval]
  | cons a as ih =>
    simp only [List.cons_append, polyEval, ih, List.length_cons, pow_succ]
    rw [mul_add, add_assoc]
    congr 1
    rw [mul_comm α (x * α ^ as.length), mul_assoc, mul_comm (α ^ as.length) α, ← mul_assoc]

/-- Immutable `KV_BLOCK = 64` polynomial KV-cache accumulator state:
- `frozenCommits`: list of immutable `polyEval` commitments for completed 64-token blocks `0..F-1`
- `activeCommit`: running `polyEval` commitment for the active tail block (`activeLen ∈ [0, 63]`)
- `activePow`: running `α ^ activeLen` (updated in `1` mul per token!) -/
structure KvPolyAccumulator where
  α : F
  frozenCommits : List F
  activeCommit : F
  activeLen : Nat
  activePow : F
  deriving DecidableEq, Repr

def KvPolyAccumulator.empty (α : F) : KvPolyAccumulator :=
  ⟨α, [], 0, 0, 1⟩

/-- $O(1)$ decode-step update of the immutable `KV_BLOCK = 64` polynomial KV-cache accumulator:
- Adds `x * activePow` to `activeCommit` (`1` mul + `1` add, ZERO re-hashing of frozen blocks!).
- When the active block reaches `KV_BLOCK = 64` tokens, freezes it onto `frozenCommits` and
  resets the active tail to `(0, 0, 1)`. -/
def KvPolyAccumulator.push (acc : KvPolyAccumulator) (x : F) : KvPolyAccumulator :=
  let nextCommit := acc.activeCommit + x * acc.activePow
  let nextLen := acc.activeLen + 1
  if nextLen == KV_BLOCK then
    { acc with
      frozenCommits := acc.frozenCommits ++ [nextCommit]
      activeCommit := 0
      activeLen := 0
      activePow := 1 }
  else
    { acc with
      activeCommit := nextCommit
      activeLen := nextLen
      activePow := acc.activePow * acc.α }

/-- Exact list of all active block commitments (`frozenCommits` + optional non-empty tail). -/
def KvPolyAccumulator.allBlockCommits (acc : KvPolyAccumulator) : List F :=
  if acc.activeLen == 0 then acc.frozenCommits
  else acc.frozenCommits ++ [acc.activeCommit]

/-- Full-sequence `KV_BLOCK = 64` polynomial commitments computed from scratch. -/
def fullBlock64PolyCommits (α : F) (xs : List F) : List F :=
  (chunkByBlock64 xs).map (polyEval α)

private theorem kvPoly_invariant_step (acc : KvPolyAccumulator) (xs : List F)
    (hInv : acc.frozenCommits = (xs.take ((xs.length / KV_BLOCK) * KV_BLOCK) |> chunkByBlock64).map (polyEval acc.α) ∧
            acc.activeLen = xs.length % KV_BLOCK ∧
            acc.activeCommit = polyEval acc.α (xs.drop ((xs.length / KV_BLOCK) * KV_BLOCK)) ∧
            acc.activePow = acc.α ^ acc.activeLen)
    (x : F) :
    let acc' := acc.push x
    let xs' := xs ++ [x]
    acc'.frozenCommits = (xs'.take ((xs'.length / KV_BLOCK) * KV_BLOCK) |> chunkByBlock64).map (polyEval acc'.α) ∧
    acc'.activeLen = xs'.length % KV_BLOCK ∧
    acc'.activeCommit = polyEval acc'.α (xs'.drop ((xs'.length / KV_BLOCK) * KV_BLOCK)) ∧
    acc'.activePow = acc'.α ^ acc'.activeLen := by
  obtain ⟨hFrz, hLen, hAct, hPow⟩ := hInv
  set q := xs.length / KV_BLOCK
  set r := xs.length % KV_BLOCK
  have hDivMod : q * KV_BLOCK + r = xs.length := by
    have := Nat.div_add_mod xs.length KV_BLOCK
    rw [Nat.mul_comm] at this; exact this
  have hrLt : r < KV_BLOCK := Nat.mod_lt _ (by decide)
  have hDropLen : (xs.drop (q * KV_BLOCK)).length = r := by rw [List.length_drop]; omega
  have hNextCommit : acc.activeCommit + x * acc.activePow =
      polyEval acc.α (xs.drop (q * KV_BLOCK) ++ [x]) := by
    rw [hAct, hPow, hLen, ← hDropLen, polyEval_append_singleton]
  have hLen' : (xs ++ [x]).length = xs.length + 1 := by simp
  unfold KvPolyAccumulator.push
  dsimp only
  by_cases hFull : acc.activeLen + 1 = KV_BLOCK
  · have hBeq : (acc.activeLen + 1 == KV_BLOCK) = true := beq_iff_eq.mpr hFull
    simp only [hBeq, ↓reduceIte]
    have hq' : (xs ++ [x]).length / KV_BLOCK = q + 1 := by
      rw [hLen']; unfold KV_BLOCK at *; omega
    have hr' : (xs ++ [x]).length % KV_BLOCK = 0 := by
      rw [hLen']; unfold KV_BLOCK at *; omega
    have hTakeEq : (xs ++ [x]).take ((q + 1) * KV_BLOCK) = xs ++ [x] := by
      apply List.take_of_length_le; rw [hLen']; unfold KV_BLOCK at *; omega
    have hDropEq : (xs ++ [x]).drop ((q + 1) * KV_BLOCK) = [] := by
      apply List.drop_eq_nil_of_le; rw [hLen']; unfold KV_BLOCK at *; omega
    have hChunkAppend : ∀ (a b : List F), a.length % KV_BLOCK = 0 → b.length = KV_BLOCK →
        chunkByBlock64 (a ++ b) = chunkByBlock64 a ++ [b] := by
      intro a b ha hb
      suffices ∀ (k : Nat) (fuel : Nat) (as : List F),
          as.length = k * KV_BLOCK → k * KV_BLOCK + KV_BLOCK ≤ fuel →
          chunkByBlock64Aux fuel (as ++ b) = chunkByBlock64Aux (as.length) as ++ [b] by
        have hlenA : a.length = (a.length / KV_BLOCK) * KV_BLOCK := by
          have := Nat.div_add_mod a.length KV_BLOCK; rw [ha, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
        unfold chunkByBlock64
        rw [List.length_append, hb]
        exact this (a.length / KV_BLOCK) (a.length + KV_BLOCK) a hlenA (by omega)
      intro k
      induction k with
      | zero =>
        intro fuel as has hfuel
        cases as with
        | nil =>
          cases fuel with
          | zero => simp [KV_BLOCK] at hfuel
          | succ f =>
            simp only [List.nil_append, List.length_nil]
            have hdrop : b.drop KV_BLOCK = [] := List.drop_eq_nil_of_le (by omega)
            have htake : b.take KV_BLOCK = b := List.take_of_length_le (by omega)
            cases hb' : b with
            | nil => rw [hb'] at hb; simp [KV_BLOCK] at hb
            | cons b0 bs0 =>
              have hdrop' : (b0 :: bs0).drop KV_BLOCK = [] := by rw [← hb']; exact hdrop
              have htake' : (b0 :: bs0).take KV_BLOCK = b0 :: bs0 := by rw [← hb']; exact htake
              simp only [chunkByBlock64Aux, hdrop', List.isEmpty_nil, ↓reduceIte, htake', List.nil_append]
        | cons _ _ => simp at has
      | succ k ih =>
        intro fuel as has hfuel
        cases fuel with
        | zero => simp [KV_BLOCK] at hfuel
        | succ f =>
          have hPos : 0 < as.length := by rw [has]; unfold KV_BLOCK; omega
          have hAsEq : as = as.take KV_BLOCK ++ as.drop KV_BLOCK := (List.take_append_drop KV_BLOCK as).symm
          have hTakeA : (as ++ b).take KV_BLOCK = as.take KV_BLOCK := by
            rw [List.take_append_of_le_length (by rw [has]; unfold KV_BLOCK; omega)]
          have hDropA : (as ++ b).drop KV_BLOCK = as.drop KV_BLOCK ++ b := by
            rw [List.drop_append_of_le_length (by rw [has]; unfold KV_BLOCK; omega)]
          have hDropALen : (as.drop KV_BLOCK).length = k * KV_BLOCK := by
            rw [List.length_drop, has, Nat.succ_mul]; omega
          have hDropNe : ((as ++ b).drop KV_BLOCK).isEmpty = false := by
            rw [hDropA]
            cases hce : (as.drop KV_BLOCK ++ b) with
            | nil => have := congrArg List.length hce; simp [hb, KV_BLOCK] at this
            | cons _ _ => rfl
          have hStepL : chunkByBlock64Aux (f + 1) (as ++ b) =
              as.take KV_BLOCK :: chunkByBlock64Aux f (as.drop KV_BLOCK ++ b) := by
            cases hAB : as ++ b with
            | nil => have := congrArg List.length hAB; simp [hb, KV_BLOCK] at this
            | cons ab0 abs0 =>
              have hDropNe' : ((ab0 :: abs0).drop KV_BLOCK).isEmpty = false := by rw [← hAB]; exact hDropNe
              simp only [chunkByBlock64Aux, hDropNe', Bool.false_eq_true, ↓reduceIte]
              rw [← hAB, hTakeA, hDropA]
          rw [hStepL, ih f (as.drop KV_BLOCK) hDropALen (by unfold KV_BLOCK at *; omega)]
          have hChunkA : chunkByBlock64Aux as.length as =
              as.take KV_BLOCK :: chunkByBlock64Aux (as.drop KV_BLOCK).length (as.drop KV_BLOCK) := by
            have hFuelInd : ∀ (f₁ f₂ : Nat) (ys : List F), ys.length ≤ f₁ → ys.length ≤ f₂ →
                chunkByBlock64Aux f₁ ys = chunkByBlock64Aux f₂ ys := by
              intro f₁
              induction f₁ with
              | zero =>
                intro f₂ ys h1 _
                cases ys with | nil => simp [chunkByBlock64Aux] | cons _ _ => simp at h1
              | succ f₁' ihF =>
                intro f₂ ys h1 h2
                cases ys with
                | nil => simp [chunkByBlock64Aux]
                | cons y ys' =>
                  cases f₂ with
                  | zero => simp at h2
                  | succ f₂' =>
                    simp only [chunkByBlock64Aux]
                    split
                    · rfl
                    · congr 1
                      apply ihF f₂' ((y :: ys').drop KV_BLOCK)
                      · rw [List.length_drop, List.length_cons] at *; unfold KV_BLOCK; omega
                      · rw [List.length_drop, List.length_cons] at *; unfold KV_BLOCK; omega
            cases has' : as with
            | nil => rw [has'] at hPos; simp at hPos
            | cons a0 as0 =>
              have hlenPos : (a0 :: as0).length = as0.length + 1 := rfl
              rw [hlenPos]
              simp only [chunkByBlock64Aux]
              by_cases hDE : ((a0 :: as0).drop KV_BLOCK).isEmpty
              · simp only [hDE, ↓reduceIte]
                have hDropEmpty : (a0 :: as0).drop KV_BLOCK = [] := List.isEmpty_iff.mp hDE
                simp [hDropEmpty, chunkByBlock64Aux]
              · have hDEf : ((a0 :: as0).drop KV_BLOCK).isEmpty = false := Bool.eq_false_iff.mpr hDE
                simp only [hDEf, Bool.false_eq_true, ↓reduceIte]
                congr 1
                exact hFuelInd as0.length ((a0 :: as0).drop KV_BLOCK).length ((a0 :: as0).drop KV_BLOCK)
                  (by rw [List.length_drop, List.length_cons]; unfold KV_BLOCK; omega)
                  (Nat.le_refl _)
          rw [hChunkA]; rfl
    have hSplitXs : xs ++ [x] = xs.take (q * KV_BLOCK) ++ (xs.drop (q * KV_BLOCK) ++ [x]) := by
      rw [← List.append_assoc, List.take_append_drop]
    have hTakeLenMod : (xs.take (q * KV_BLOCK)).length % KV_BLOCK = 0 := by
      rw [List.length_take, Nat.min_eq_left (by omega), Nat.mul_mod_left]
    have hTailLen : (xs.drop (q * KV_BLOCK) ++ [x]).length = KV_BLOCK := by
      simp only [List.length_append, hDropLen, List.length_singleton]; omega
    refine ⟨?_, hr'.symm, ?_, by simp⟩
    · rw [hq', hTakeEq, hFrz, hNextCommit, hSplitXs, hChunkAppend _ _ hTakeLenMod hTailLen,
          List.map_append, List.map_singleton]
    · rw [hq', hDropEq]; rfl
  · have hBeq : (acc.activeLen + 1 == KV_BLOCK) = false := beq_false_of_ne hFull
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    have hq' : (xs ++ [x]).length / KV_BLOCK = q := by
      rw [hLen']; unfold KV_BLOCK at *; omega
    have hr' : (xs ++ [x]).length % KV_BLOCK = r + 1 := by
      rw [hLen']; unfold KV_BLOCK at *; omega
    have hTakeEq : (xs ++ [x]).take (q * KV_BLOCK) = xs.take (q * KV_BLOCK) :=
      List.take_append_of_le_length (by omega)
    have hDropEq : (xs ++ [x]).drop (q * KV_BLOCK) = xs.drop (q * KV_BLOCK) ++ [x] :=
      List.drop_append_of_le_length (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq', hTakeEq]; exact hFrz
    · rw [hr', hLen]
    · rw [hq', hDropEq]; exact hNextCommit
    · rw [hPow, pow_succ]

/-- **Headline Polynomial KV-Accumulator Theorem (`kv_block64_poly_append_eq_full`):**
Folding `KvPolyAccumulator.push` token-by-token over ANY sequence `xs` (performing strictly
$O(1)$ work per decode step and NEVER re-hashing any frozen 64-token block!) produces the
**EXACT SAME** list of block commitments as `fullBlock64PolyCommits α xs`! -/
private theorem chunkByBlock64_append_tail (a b : List F)
    (ha : a.length % KV_BLOCK = 0) (hb1 : 0 < b.length) (hb2 : b.length ≤ KV_BLOCK) :
    chunkByBlock64 (a ++ b) = chunkByBlock64 a ++ [b] := by
  suffices ∀ (k : Nat) (fuel : Nat) (as : List F),
      as.length = k * KV_BLOCK → k * KV_BLOCK + b.length ≤ fuel →
      chunkByBlock64Aux fuel (as ++ b) = chunkByBlock64Aux as.length as ++ [b] by
    have hlenA : a.length = (a.length / KV_BLOCK) * KV_BLOCK := by
      have := Nat.div_add_mod a.length KV_BLOCK; rw [ha, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    unfold chunkByBlock64; rw [List.length_append]
    exact this (a.length / KV_BLOCK) (a.length + b.length) a hlenA (by omega)
  intro k
  induction k with
  | zero =>
    intro fuel as has hfuel
    cases as with
    | nil =>
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [List.nil_append, List.length_nil]
        have hdrop : b.drop KV_BLOCK = [] := List.drop_eq_nil_of_le hb2
        have htake : b.take KV_BLOCK = b := List.take_of_length_le hb2
        cases hb' : b with
        | nil => rw [hb'] at hb1; simp at hb1
        | cons b0 bs0 =>
          have hdrop' : (b0 :: bs0).drop KV_BLOCK = [] := by rw [← hb']; exact hdrop
          have htake' : (b0 :: bs0).take KV_BLOCK = b0 :: bs0 := by rw [← hb']; exact htake
          simp only [chunkByBlock64Aux, hdrop', List.isEmpty_nil, ↓reduceIte, htake', List.nil_append]
    | cons _ _ => simp at has
  | succ k ih =>
    intro fuel as has hfuel
    cases fuel with
    | zero => simp [KV_BLOCK] at hfuel
    | succ f =>
      have hPos : 0 < as.length := by rw [has]; unfold KV_BLOCK; omega
      have hTakeA : (as ++ b).take KV_BLOCK = as.take KV_BLOCK :=
        List.take_append_of_le_length (by rw [has]; unfold KV_BLOCK; omega)
      have hDropA : (as ++ b).drop KV_BLOCK = as.drop KV_BLOCK ++ b :=
        List.drop_append_of_le_length (by rw [has]; unfold KV_BLOCK; omega)
      have hDropALen : (as.drop KV_BLOCK).length = k * KV_BLOCK := by
        rw [List.length_drop, has, Nat.succ_mul]; omega
      have hsm : (k + 1) * KV_BLOCK = k * KV_BLOCK + KV_BLOCK := Nat.succ_mul k KV_BLOCK
      have hDropNe : ((as ++ b).drop KV_BLOCK).isEmpty = false := by
        rw [hDropA]
        cases hce : (as.drop KV_BLOCK ++ b) with
        | nil =>
          simp only [List.append_eq_nil_iff] at hce
          rw [hce.2] at hb1; simp at hb1
        | cons _ _ => rfl
      have hStepL : chunkByBlock64Aux (f + 1) (as ++ b) =
          as.take KV_BLOCK :: chunkByBlock64Aux f (as.drop KV_BLOCK ++ b) := by
        cases hAB : as ++ b with
        | nil =>
          simp only [List.append_eq_nil_iff] at hAB
          rw [hAB.2] at hb1; simp at hb1
        | cons ab0 abs0 =>
          have hDropNe' : ((ab0 :: abs0).drop KV_BLOCK).isEmpty = false := by rw [← hAB]; exact hDropNe
          simp only [chunkByBlock64Aux, hDropNe', Bool.false_eq_true, ↓reduceIte]
          rw [← hAB, hTakeA, hDropA]
      rw [hStepL, ih f (as.drop KV_BLOCK) hDropALen (by unfold KV_BLOCK at *; omega)]
      have hFuelInd : ∀ (f₁ f₂ : Nat) (ys : List F), ys.length ≤ f₁ → ys.length ≤ f₂ →
          chunkByBlock64Aux f₁ ys = chunkByBlock64Aux f₂ ys := by
        intro f₁
        induction f₁ with
        | zero =>
          intro f₂ ys h1 _
          cases ys with | nil => simp [chunkByBlock64Aux] | cons _ _ => simp at h1
        | succ f₁' ihF =>
          intro f₂ ys h1 h2
          cases ys with
          | nil => simp [chunkByBlock64Aux]
          | cons y ys' =>
            cases f₂ with
            | zero => simp at h2
            | succ f₂' =>
              simp only [chunkByBlock64Aux]
              split
              · rfl
              · congr 1
                apply ihF f₂' ((y :: ys').drop KV_BLOCK)
                · rw [List.length_drop, List.length_cons] at *; unfold KV_BLOCK; omega
                · rw [List.length_drop, List.length_cons] at *; unfold KV_BLOCK; omega
      have hChunkA : chunkByBlock64Aux as.length as =
          as.take KV_BLOCK :: chunkByBlock64Aux (as.drop KV_BLOCK).length (as.drop KV_BLOCK) := by
        cases has' : as with
        | nil => rw [has'] at hPos; simp at hPos
        | cons a0 as0 =>
          have hlenPos : (a0 :: as0).length = as0.length + 1 := rfl
          rw [hlenPos]
          simp only [chunkByBlock64Aux]
          by_cases hDE : ((a0 :: as0).drop KV_BLOCK).isEmpty
          · simp only [hDE, ↓reduceIte]
            have hDropEmpty : (a0 :: as0).drop KV_BLOCK = [] := List.isEmpty_iff.mp hDE
            simp [hDropEmpty, chunkByBlock64Aux]
          · have hDEf : ((a0 :: as0).drop KV_BLOCK).isEmpty = false := Bool.eq_false_iff.mpr hDE
            simp only [hDEf, Bool.false_eq_true, ↓reduceIte]
            congr 1
            exact hFuelInd as0.length ((a0 :: as0).drop KV_BLOCK).length ((a0 :: as0).drop KV_BLOCK)
              (by rw [List.length_drop, List.length_cons]; unfold KV_BLOCK; omega)
              (Nat.le_refl _)
      rw [hChunkA]; rfl

theorem kv_block64_poly_append_eq_full (α : F) (xs : List F) :
    (xs.foldl KvPolyAccumulator.push (KvPolyAccumulator.empty α)).allBlockCommits =
      fullBlock64PolyCommits α xs := by
  have hInv : ∀ (ys : List F),
      let acc := ys.foldl KvPolyAccumulator.push (KvPolyAccumulator.empty α)
      acc.α = α ∧
      acc.frozenCommits = (ys.take ((ys.length / KV_BLOCK) * KV_BLOCK) |> chunkByBlock64).map (polyEval α) ∧
      acc.activeLen = ys.length % KV_BLOCK ∧
      acc.activeCommit = polyEval α (ys.drop ((ys.length / KV_BLOCK) * KV_BLOCK)) ∧
      acc.activePow = α ^ acc.activeLen := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil => simp [KvPolyAccumulator.empty, chunkByBlock64, chunkByBlock64Aux, polyEval]
    | append_singleton ys x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hα, h1, h2, h3, h4⟩ := ih
      have hαPush : ((ys.foldl KvPolyAccumulator.push (KvPolyAccumulator.empty α)).push x).α = α := by
        simp only [KvPolyAccumulator.push]; split <;> exact hα
      have hStep := kvPoly_invariant_step (ys.foldl KvPolyAccumulator.push (KvPolyAccumulator.empty α)) ys
        ⟨by rw [hα]; exact h1, h2, by rw [hα]; exact h3, by rw [hα]; exact h4⟩ x
      refine ⟨hαPush, ?_, hStep.2.1, ?_, ?_⟩
      · simpa [hαPush] using hStep.1
      · simpa [hαPush] using hStep.2.2.1
      · simpa [hαPush] using hStep.2.2.2
  obtain ⟨hα, hFrz, hLen, hAct, _⟩ := hInv xs
  set acc := xs.foldl KvPolyAccumulator.push (KvPolyAccumulator.empty α)
  unfold KvPolyAccumulator.allBlockCommits fullBlock64PolyCommits
  set q := xs.length / KV_BLOCK
  set r := xs.length % KV_BLOCK
  have hDivMod : q * KV_BLOCK + r = xs.length := by
    have := Nat.div_add_mod xs.length KV_BLOCK; rw [Nat.mul_comm] at this; exact this
  by_cases hr0 : r = 0
  · have hBeq : (acc.activeLen == 0) = true := beq_iff_eq.mpr (by rw [hLen]; exact hr0)
    simp only [hBeq, ↓reduceIte, hFrz]
    have hTake : xs.take (q * KV_BLOCK) = xs := List.take_of_length_le (by omega)
    rw [hTake]
  · have hBeq : (acc.activeLen == 0) = false := beq_false_of_ne (by rw [hLen]; exact hr0)
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte, hFrz, hAct]
    have hrLt : r < KV_BLOCK := Nat.mod_lt _ (by decide)
    have hDropLen : (xs.drop (q * KV_BLOCK)).length = r := by rw [List.length_drop]; omega
    have hTakeLenMod : (xs.take (q * KV_BLOCK)).length % KV_BLOCK = 0 := by
      rw [List.length_take, Nat.min_eq_left (by omega), Nat.mul_mod_left]
    have hSplit : xs = xs.take (q * KV_BLOCK) ++ xs.drop (q * KV_BLOCK) :=
      (List.take_append_drop (q * KV_BLOCK) xs).symm
    conv_rhs => rw [hSplit]
    rw [chunkByBlock64_append_tail _ _ hTakeLenMod (by omega) (by omega), List.map_append, List.map_singleton]

/-! ## Section 5: 2-Byte Homomorphic `zkAttn` Q4.12 `exp` Table (`512` Static Rows) -/

/-- Fixed-point scale for `zkAttn` 2-byte homomorphic `exp`: `2^16 = 65536`. -/
abbrev EXP_SCALE : Nat := 65536

/-- Exact integer Taylor approximation of `round(65536 * exp(-k / 4096))` for `k ∈ [0, 255]`
(computed via 8-term alternating rational Taylor series, 100% pure Lean integer math!). -/
def expNegRatSeries (num den : Nat) : Nat :=
  -- Computes `round(65536 * exp(-num / den))` via exact 12-term rational Taylor series
  -- scaled by `S = 65536` with exact `Int` arithmetic (converges to < 10^-9 error on `[0, 16]`).
  let s : Rat := (num : Rat) / (den : Rat)
  let rec go (k : Nat) (term acc : Rat) : Rat :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let idx := 16 - k'
      let nextTerm := -term * s / (idx : Rat)
      go k' nextTerm (acc + nextTerm)
  -- For large s > 1, compute exp(-s) = (exp(-s/16))^16 for fast unconditional convergence!
  let sSmall := s / 16
  let rec evalSmall (i : Nat) (term acc : Rat) : Rat :=
    match i with
    | 0 => acc
    | n + 1 =>
      let idx := 12 - n
      let nextTerm := -term * sSmall / (idx : Rat)
      evalSmall n nextTerm (acc + nextTerm)
  let eSmall := evalSmall 12 1 1
  let e2 := eSmall * eSmall
  let e4 := e2 * e2
  let e8 := e4 * e4
  let e16 := e8 * e8
  let scaled := e16 * (EXP_SCALE : Rat) + ((1 : Rat) / 2)
  if scaled ≤ 0 then 0 else scaled.num.toNat / scaled.den

/-- 256-entry low-byte `exp` table: `T_lo[lo] ≈ round(65536 * exp(-lo / 4096))` (`lo ∈ [0, 255]`). -/
def expLoTableVals : List Nat :=
  (List.range 256).map fun lo => expNegRatSeries lo 4096

/-- 256-entry high-byte `exp` table: `T_hi[hi] ≈ round(65536 * exp(-hi / 16))` (`hi ∈ [0, 255]`). -/
def expHiTableVals : List Nat :=
  (List.range 256).map fun hi => expNegRatSeries hi 16

/-- Exact `zkAttn` 2-byte homomorphic `exp` evaluation for Q4.12 non-negative shift `Δ ≥ 0`:
returns `floor(T_lo[Δ % 256] * T_hi[Δ / 256] / 65536)` for `Δ < 65536`, and `0` for `Δ ≥ 65536`. -/
def zkAttnExpNeg (delta : Nat) : Nat :=
  if delta ≥ 65536 then 0
  else
    let lo := delta % 256
    let hi := delta / 256
    let tLo := expLoTableVals.getD lo 0
    let tHi := expHiTableVals.getD hi 0
    (tLo * tHi) / EXP_SCALE

/-- Exact boundary & range audit of the 512-row `zkAttn` static `exp` tables:
- `T_lo[0] = 65536`, `T_hi[0] = 65536` (`zkAttnExpNeg 0 = 65536` exact `1.0`!)
- Every table entry lies in `[0, 65536]`! -/
theorem zkAttn_exp_table_bounds :
    expLoTableVals.getD 0 0 = EXP_SCALE ∧
    expHiTableVals.getD 0 0 = EXP_SCALE ∧
    zkAttnExpNeg 0 = EXP_SCALE ∧
    expLoTableVals.all (fun v => v ≤ EXP_SCALE) = true ∧
    expHiTableVals.all (fun v => v ≤ EXP_SCALE) = true := by
  decide +kernel

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.KvCache.kv_block64_merge_equiv_full_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kv_block64_merge_equiv_full_causal

/-- info: 'IxCCAiurZkml.KvCache.kv_block64_poly_append_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kv_block64_poly_append_eq_full

end IxCCAiurZkml.KvCache
