import IxCCAiur.Compression.RowBudgetSpec

/-! # Checked `u64` forms of the row budgets (`Refine.StarkVerifier.BoundsRowSpec`)

`RowBudgetSpec` relates the mirror's pinned and unpinned-base row budgets to the program's checked
`u64` computation. This file adds the two facts the refinement of `StarkVerifier::assert_row_budget`
uses besides it:

* `u64BudgetFold_append`: the running sums over the terms of a batch split at the boundary of
  each shard (`StarkVerifier::batch_budget_rows` runs `shard_budget_rows` shard by shard).
* `unpinnedU64_eq`: the checked `u64` form of the lookup-round budget of a key without pinning
  (`StarkVerifier::assert_unpinned_shards`) accepts exactly when the mirror's exact `Nat` form
  (`rowBudgetOk`'s last branch) does. As in the pinned case no range hypothesis is needed: the
  budget is below `2 ^ 64`, so a sum or product that does not fit a `u64` is over it. -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Refine.StarkVerifier

open StarkWire CompressWrapPure RowBudgetSpec

/-- The running sums of a concatenation: the second part starts from the first part's sums, and
the overflow flags multiply. -/
theorem u64BudgetFold_append (xs ys : List (Nat × Nat)) (r l : Nat) :
    u64BudgetFold (xs ++ ys) r l =
      ((u64BudgetFold ys (u64BudgetFold xs r l).1 (u64BudgetFold xs r l).2.1).1,
        (u64BudgetFold ys (u64BudgetFold xs r l).1 (u64BudgetFold xs r l).2.1).2.1,
        (u64BudgetFold xs r l).2.2 *
          (u64BudgetFold ys (u64BudgetFold xs r l).1 (u64BudgetFold xs r l).2.1).2.2) := by
  induction xs generalizing r l with
  | nil => simp [u64BudgetFold]
  | cons t ts ih =>
    simp only [List.cons_append, u64BudgetFold, ih, Nat.mul_assoc]

/-- The lookup-round budget of `StarkVerifier::assert_unpinned_shards` after its first checked
product `pa = rows · lookups` (with its flag): `2^16 · pa` shard items plus
`max(totalClaims, 2^16) + 2^17` fixed items, `β = 2 · items` and `γ = β · effLen` points, both
within `ROUND_BUDGET`, in checked `u64` arithmetic. `1` when it accepts. -/
def unpinnedU64Of (pa : Nat × Nat) (totalClaims effLen : Nat) : Nat :=
  let si := u64MulChecked 65536 pa.1
  let cb := if totalClaims < 65536 then 65536 else totalClaims
  let fi := u64AddChecked cb 131072
  let it := u64AddChecked si.1 fi.1
  let beta := u64MulChecked it.1 2
  let gamma := u64MulChecked beta.1 effLen
  pa.2 * fi.2 * si.2 * it.2 * beta.2 * gamma.2 * (if beta.1 ≤ shardRoundBudget then 1 else 0) *
    (if gamma.1 ≤ shardRoundBudget then 1 else 0)

/-- `StarkVerifier::assert_unpinned_shards` after its query-soundness check, in checked `u64`
arithmetic, for `rows` rows per circuit, `lt` lookups in all, `totalClaims` total claims, and
messages/claims of at most `effLen` elements. `1` when it accepts. -/
def unpinnedU64 (rows lt totalClaims effLen : Nat) : Nat :=
  unpinnedU64Of (u64MulChecked rows lt) totalClaims effLen

private theorem unpinned_inner_lt (X G : Nat) :
    (if X ≤ 13835058045618487300 then 1 else 0) * (if G ≤ 13835058045618487300 then 1 else 0) =
      if (decide (X > 13835058045618487300) || decide (G > 13835058045618487300)) = true then 0 else 1 := by
  by_cases h1 : X ≤ 13835058045618487300 <;> by_cases h2 : G ≤ 13835058045618487300
  · simp [h1, h2, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]
  · have h2' : G > 13835058045618487300 := Nat.lt_of_not_ge h2
    simp [h1, h2, h2']
  · have h1' : X > 13835058045618487300 := Nat.lt_of_not_ge h1
    simp [h1, h2, h1']
  · have h1' : X > 13835058045618487300 := Nat.lt_of_not_ge h1
    simp [h1, h2, h1']

theorem unpinnedU64Of_eq (P totalClaims effLen : Nat) :
    unpinnedU64Of (if P < 2 ^ 64 then (P, 1) else (P % 2 ^ 64, 0)) totalClaims effLen =
      let fixedItems := (if totalClaims < 65536 then 65536 else totalClaims) + 131072
      if (65536 * P + fixedItems) * 2 > shardRoundBudget ||
        (65536 * P + fixedItems) * 2 * effLen > shardRoundBudget then 0 else 1 := by
  have hc : 13835058045618487300 < 2 ^ 64 := by omega
  unfold unpinnedU64Of
  dsimp +zetaHave only
  simp only [shardRoundBudget_eq, u64MulChecked, u64AddChecked]
  generalize (if totalClaims < 65536 then 65536 else totalClaims) = cb
  by_cases hB : (65536 * P + (cb + 131072)) * 2 < 2 ^ 64
  · have hIt : 65536 * P + (cb + 131072) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide)) hB
    have hSi : 65536 * P < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hIt
    have hFi : cb + 131072 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hIt
    have hP : P < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hSi
    simp only [hP, hSi, hFi, hIt, hB, ↓reduceIte, Nat.one_mul]
    by_cases hG : (65536 * P + (cb + 131072)) * 2 * effLen < 2 ^ 64
    · simp only [hG, ↓reduceIte, Nat.one_mul]
      exact unpinned_inner_lt ((65536 * P + (cb + 131072)) * 2)
        ((65536 * P + (cb + 131072)) * 2 * effLen)
    · simp only [hG, ↓reduceIte, Nat.zero_mul]
      have hgtG : (65536 * P + (cb + 131072)) * 2 * effLen > 13835058045618487300 :=
        Nat.lt_of_lt_of_le hc (Nat.le_of_not_lt hG)
      simp [hgtG]
  · have hgt : (65536 * P + (cb + 131072)) * 2 > 13835058045618487300 :=
      Nat.lt_of_lt_of_le hc (Nat.le_of_not_lt hB)
    simp only [hgt, decide_true, Bool.true_or, ↓reduceIte]
    by_cases hP : P < 2 ^ 64
    · by_cases hFi : cb + 131072 < 2 ^ 64
      · by_cases hSi : 65536 * P < 2 ^ 64
        · by_cases hIt : 65536 * P + (cb + 131072) < 2 ^ 64
          · simp [hP, hFi, hSi, hIt, hB]
          · simp [hP, hFi, hSi, hIt]
        · simp [hP, hFi, hSi]
      · simp [hP, hFi]
    · simp [hP]

/-- **The unpinned lookup-round budget in checked `u64` arithmetic is the exact one.** -/
theorem unpinnedU64_eq (rows lt totalClaims effLen : Nat) :
    unpinnedU64 rows lt totalClaims effLen =
      let fixedItems := (if totalClaims < 65536 then 65536 else totalClaims) + 131072
      if (65536 * (rows * lt) + fixedItems) * 2 > shardRoundBudget ||
        (65536 * (rows * lt) + fixedItems) * 2 * effLen > shardRoundBudget then 0 else 1 :=
  unpinnedU64Of_eq (rows * lt) totalClaims effLen

end Refine.StarkVerifier
