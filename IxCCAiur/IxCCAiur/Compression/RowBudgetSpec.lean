import IxCCAiur.Compression.StarkWire
import IxCCAiur.Compression.CompressWrapPure
import Ix.Cert.MultiStark.PinnedVerifier

/-! # The row budgets of the in-circuit verifier (`RowBudgetSpec`)

`CompressWrapPure.rowBudgetOk` mirrors `StarkVerifier::assert_row_budget` with exact `Nat` sums
and products (including Vector C total-claim and max-claim-length accounting). The program computes
the same check in checked `u64` arithmetic: claim count/length statistics (`headers_claims_stats`),
two running `u64` sums over the pairs (shard, active circuit) of the headers (`shard_budget_rows`,
`batch_budget_rows`), then checked sums and checked products for the lookup rounds (`beta`, `gamma`),
and `u64` comparisons with the budgets.

* `u64AddChecked`, `u64MulChecked`, `u64BudgetFold`, `rowBudgetU64Pinned`,
  `rowBudgetU64UnpinnedBase`: that computation.
* `batchBudgetRows_eq`: the mirror's sums are the sums of the terms (`batchBudgetTerms`) the
  program visits, in the program's order.
* `u64BudgetFold_spec`: the checked running sums raise no overflow exactly when the exact sums
  are below `2 ^ 64`, and are then the exact sums.
* `rowBudgetOk_eq_u64` / `rowBudgetOkWithFloor_0_eq_u64`: under pinning, the mirror's `Nat` check
  and the program's checked `u64` check agree on every batch (no range hypothesis is needed: both
  budgets are below `2 ^ 64`, so any overflow is over the budget in both).
* `rowBudgetOk_implies_circuitBudgetOk`: acceptance by `rowBudgetOk` unconditionally implies
  `Ix.Cert.MultiStark.Pinned.circuitBudgetOk` accepts the mirror's sums (since
  `max totalClaims 65536 + 131072 ≥ 196608 = fixedItems` and `effLen ≥ messageLenMax`). -/

namespace RowBudgetSpec

open StarkWire CompressWrapPure

/-- `UInt64::add` with its carry flag: the sum modulo `2 ^ 64`, and `1` when it did not wrap. -/
def u64AddChecked (a b : Nat) : Nat × Nat :=
  if a + b < 2 ^ 64 then (a + b, 1) else ((a + b) % 2 ^ 64, 0)

/-- `StarkVerifier::checked_mul`: the product modulo `2 ^ 64`, and `1` when its high word is zero. -/
def u64MulChecked (a b : Nat) : Nat × Nat :=
  if a * b < 2 ^ 64 then (a * b, 1) else ((a * b) % 2 ^ 64, 0)

/-- The terms `(2 ^ ld, 2 ^ ld · lookups)` of the active circuits of one shard, in order. -/
def shardBudgetTerms : SysCircuitList → NatList → NatList → List (Nat × Nat)
  | .nil, _, _ => []
  | .cons _ _, .nil, _ => []
  | .cons c rest, .cons b arest, lds =>
    if b == 0 then shardBudgetTerms rest arest lds
    else
      match lds with
      | .nil => []
      | .cons ld lrest =>
        (pow2NatExact ld, pow2NatExact ld * sysLookupListLen c.lookups)
          :: shardBudgetTerms rest arest lrest

/-- The terms of every header of a batch, in order. -/
def batchBudgetTerms (circuits : SysCircuitList) : ShardHeaderList → List (Nat × Nat)
  | .nil => []
  | .cons h rest => shardBudgetTerms circuits h.active h.logDegrees ++ batchBudgetTerms circuits rest

/-- The program's running sums: two checked `u64` accumulators and the product of the carry
flags. -/
def u64BudgetFold : List (Nat × Nat) → Nat → Nat → Nat × Nat × Nat
  | [], r, l => (r, l, 1)
  | t :: ts, r, l =>
    let res := u64BudgetFold ts (u64AddChecked r t.1).1 (u64AddChecked l t.2).1
    (res.1, res.2.1, (u64AddChecked r t.1).2 * (u64AddChecked l t.2).2 * res.2.2)

/-- `StarkVerifier::assert_row_budget` under pinning, in checked `u64` arithmetic, for
`totalClaims` total claims and effective max message/claim length `effLen ≥ 3`: `1` when it
accepts. -/
def rowBudgetU64Pinned (totalClaims effLen : Nat) (terms : List (Nat × Nat)) : Nat :=
  let okC := if totalClaims < 2 ^ 64 then 1 else 0
  let tc := totalClaims % 2 ^ 64
  let claimsBound := if tc < 65536 then 65536 else tc
  let fixedItems := u64AddChecked claimsBound 131072
  let f := u64BudgetFold terms 0 0
  let items := u64AddChecked f.2.1 fixedItems.1
  let beta := u64MulChecked items.1 2
  let gamma := u64MulChecked beta.1 effLen
  okC * fixedItems.2 * f.2.2 * items.2 * beta.2 * gamma.2
    * (if f.1 ≤ rowsBudgetNat then 1 else 0)
    * (if beta.1 ≤ shardRoundBudget then 1 else 0)
    * (if gamma.1 ≤ shardRoundBudget then 1 else 0)

/-- `StarkVerifier::assert_row_budget` unpinned base batch check (before the multi-shard check),
in checked `u64` arithmetic: `1` when it accepts. -/
def rowBudgetU64UnpinnedBase (totalClaims effLen : Nat) (terms : List (Nat × Nat)) : Nat :=
  let okC := if totalClaims < 2 ^ 64 then 1 else 0
  let tc := totalClaims % 2 ^ 64
  let claimsBound := if tc < 65536 then 65536 else tc
  let fixedItems := u64AddChecked claimsBound 131072
  let f := u64BudgetFold terms 0 0
  let items := u64AddChecked f.2.1 fixedItems.1
  let beta := u64MulChecked items.1 2
  let gamma := u64MulChecked beta.1 effLen
  okC * fixedItems.2 * f.2.2 * items.2 * beta.2 * gamma.2
    * (if beta.1 ≤ shardRoundBudget then 1 else 0)
    * (if gamma.1 ≤ shardRoundBudget then 1 else 0)

theorem rowsBudgetNat_eq : rowsBudgetNat = 1383505804561848730 := by decide

theorem shardRoundBudget_eq : shardRoundBudget = 13835058045618487300 := by decide

/-- The mirror's sums of one shard are the sums of its terms. -/
theorem shardBudgetRows_eq (circuits : SysCircuitList) (active lds : NatList) :
    shardBudgetRows circuits active lds =
      { fst := ((shardBudgetTerms circuits active lds).map Prod.fst).sum,
        snd := ((shardBudgetTerms circuits active lds).map Prod.snd).sum } := by
  induction circuits generalizing active lds with
  | nil => simp [shardBudgetRows, shardBudgetTerms]
  | cons c rest ih =>
    cases active with
    | nil => simp [shardBudgetRows, shardBudgetTerms]
    | cons b arest =>
      by_cases hb : b = 0
      · simp only [shardBudgetRows, shardBudgetTerms, hb, beq_self_eq_true, ↓reduceIte]
        exact ih arest lds
      · have hb' : (b == 0) = false := by simpa using hb
        cases lds with
        | nil => simp [shardBudgetRows, shardBudgetTerms, hb']
        | cons ld lrest =>
          simp only [shardBudgetRows, shardBudgetTerms, hb', Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, budgetLookupLenAux_eq, Nat.add_zero]
          rw [ih arest lrest]

/-- The mirror's sums of a batch are the sums of its terms. -/
theorem batchBudgetRows_eq (circuits : SysCircuitList) (headers : ShardHeaderList) :
    batchBudgetRows circuits headers =
      { fst := ((batchBudgetTerms circuits headers).map Prod.fst).sum,
        snd := ((batchBudgetTerms circuits headers).map Prod.snd).sum } := by
  induction headers with
  | nil => simp [batchBudgetRows, batchBudgetTerms]
  | cons h rest ih =>
    unfold batchBudgetRows batchBudgetTerms
    rw [shardBudgetRows_eq, ih]
    simp [List.map_append, List.sum_append]

/-- **The checked running sums**: from accumulators below `2 ^ 64`, no step overflows exactly
when both exact sums are below `2 ^ 64`, and the accumulators are then the exact sums. -/
theorem u64BudgetFold_spec (ts : List (Nat × Nat)) (r l : Nat) (hr : r < 2 ^ 64)
    (hl : l < 2 ^ 64) :
    (u64BudgetFold ts r l).2.2 =
        (if r + (ts.map Prod.fst).sum < 2 ^ 64 ∧ l + (ts.map Prod.snd).sum < 2 ^ 64 then 1 else 0) ∧
      ((u64BudgetFold ts r l).2.2 = 1 →
        (u64BudgetFold ts r l).1 = r + (ts.map Prod.fst).sum ∧
          (u64BudgetFold ts r l).2.1 = l + (ts.map Prod.snd).sum) := by
  induction ts generalizing r l with
  | nil => simp [u64BudgetFold, hr, hl]
  | cons t ts ih =>
    obtain ⟨t1, t2⟩ := t
    simp only [u64BudgetFold, List.map_cons, List.sum_cons]
    have hmod : ∀ x : Nat, x % 2 ^ 64 < 2 ^ 64 := fun x => Nat.mod_lt _ (by decide)
    by_cases h1 : r + t1 < 2 ^ 64 <;> by_cases h2 : l + t2 < 2 ^ 64
    · simp only [u64AddChecked, h1, h2, ↓reduceIte, Nat.one_mul]
      obtain ⟨ih1, ih2⟩ := ih (r + t1) (l + t2) h1 h2
      refine ⟨?_, fun h => ?_⟩
      · rw [ih1]
        simp only [Nat.add_assoc]
      · obtain ⟨e1, e2⟩ := ih2 h
        omega
    · simp only [u64AddChecked, h1, h2, ↓reduceIte]
      refine ⟨?_, fun h => by simp at h⟩
      split <;> omega
    · simp only [u64AddChecked, h1, h2, ↓reduceIte]
      refine ⟨?_, fun h => by simp at h⟩
      split <;> omega
    · simp only [u64AddChecked, h1, h2, ↓reduceIte]
      refine ⟨?_, fun h => by simp at h⟩
      split <;> omega

private theorem lookupArgsMax_ge (lks : SysLookupList) (acc : Nat) : acc ≤ lookupArgsMax lks acc := by
  induction lks generalizing acc with
  | nil => simp [lookupArgsMax]
  | cons lk rest ih =>
    unfold lookupArgsMax
    refine Nat.le_trans ?_ (ih _)
    split <;> omega

/-- The longest message is at least the starting value. -/
theorem messageLenMax_ge (circuits : SysCircuitList) (acc : Nat) :
    acc ≤ messageLenMax circuits acc := by
  induction circuits generalizing acc with
  | nil => simp [messageLenMax]
  | cons c rest ih =>
    unfold messageLenMax
    exact Nat.le_trans (lookupArgsMax_ge _ _) (ih _)

theorem claimsStats_snd_ge (claims : U64ListList) (count maxLen : Nat) :
    maxLen ≤ (claimsStats claims count maxLen).snd := by
  induction claims generalizing count maxLen with
  | nil => simp [claimsStats]
  | cons c rest ih =>
    unfold claimsStats
    refine Nat.le_trans ?_ (ih _ _)
    split <;> omega

theorem headersClaimsStats_snd_ge (headers : ShardHeaderList) (count maxLen : Nat) :
    maxLen ≤ (headersClaimsStats headers count maxLen).snd := by
  induction headers generalizing count maxLen with
  | nil => simp [headersClaimsStats]
  | cons h rest ih =>
    unfold headersClaimsStats
    exact Nat.le_trans (claimsStats_snd_ge _ _ _) (ih _ _)

theorem claimsStats_fst_eq (claims : U64ListList) (count maxLen : Nat) :
    (claimsStats claims count maxLen).fst = count + u64ListListLen claims := by
  induction claims generalizing count maxLen with
  | nil => simp [claimsStats, u64ListListLen]
  | cons c rest ih =>
    unfold claimsStats u64ListListLen
    rw [ih]
    omega

/-- Every proved preset's row budget (`rowsBudgetOfPreset lb nq`) is bounded above by the binary
`L = 5` row budget `rowsBudgetNat` (`rowsBudgetNat10 < rowsBudgetNat8 < rowsBudgetNat`). -/
theorem rowsBudgetOfPreset_le_rowsBudgetNat (lb nq : Nat) :
    rowsBudgetOfPreset lb nq ≤ rowsBudgetNat := by
  unfold rowsBudgetOfPreset
  by_cases h2 : (lb == 2) = true
  · simp [h2]
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : (lb == 4) = true
    · simp only [h4, ↓reduceIte]
      by_cases h58 : (nq == 58) = true
      · simp only [h58, ↓reduceIte]; decide
      · simp only [h58, Bool.false_eq_true, ↓reduceIte]
        by_cases h55 : (nq == 55) = true
        · simp only [h55, ↓reduceIte]; decide
        · simp only [h55, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
    · simp only [h4, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _

/-- For the binary inner preset (`logBlowup = 2`), `rowsBudgetOfPreset 2 nq = rowsBudgetNat`. -/
theorem rowsBudgetOfPreset_lb2 (nq : Nat) :
    rowsBudgetOfPreset 2 nq = rowsBudgetNat := rfl

/-- When `sys.params.logBlowup = 2`, `rowBudgetOk sys headers` equals `rowBudgetOkWithFloor 0 sys headers`. -/
theorem rowBudgetOk_eq_floor0_of_lb2 (sys : SysKey) (headers : ShardHeaderList)
    (hlb : sys.params.logBlowup = 2) :
    rowBudgetOk sys headers = rowBudgetOkWithFloor 0 sys headers := by
  unfold rowBudgetOk rowBudgetOkWithFloor
  simp [hlb, rowsBudgetOfPreset]

private theorem rowsBudgetNat_beq_zero : (rowsBudgetNat == 0) = false := by decide

private theorem ite_bool_zero_one_eq_zero {b : Bool} (hb : b = true) :
    (if b = true then 0 else 1) = 0 := by
  simp [hb]

/-- **The mirror agrees with the program's checked `u64` arithmetic** for the binary `L = 5` budget
(`rowBudgetOkWithFloor 0`, matching `StarkVerifier::assert_row_budget`). -/
theorem rowBudgetOkWithFloor_0_eq_u64 (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) :
    rowBudgetOkWithFloor 0 sys headers =
      let cs := headersClaimsStats headers 0 3
      let len := messageLenMax sys.circuits 3
      rowBudgetU64Pinned cs.fst (if len < cs.snd then cs.snd else len)
        (batchBudgetTerms sys.circuits headers) := by
  unfold rowBudgetOkWithFloor rowBudgetU64Pinned
  dsimp +zetaHave only
  simp only [hp, beq_self_eq_true, ↓reduceIte, batchBudgetRows_eq]
  rw [rowsBudgetNat_beq_zero, Bool.false_or]
  simp only [rowsBudgetNat_eq, shardRoundBudget_eq]
  have hlen0 : 3 ≤ messageLenMax sys.circuits 3 := messageLenMax_ge _ _
  have heff : 3 ≤ (if messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
      then (headersClaimsStats headers 0 3).snd else messageLenMax sys.circuits 3) := by
    split <;> omega
  generalize (if messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
      then (headersClaimsStats headers 0 3).snd else messageLenMax sys.circuits 3) = effLen at heff ⊢
  generalize (headersClaimsStats headers 0 3).fst = tc
  generalize batchBudgetTerms sys.circuits headers = ts
  obtain ⟨hok, hval⟩ := u64BudgetFold_spec ts 0 0 (by decide) (by decide)
  simp only [Nat.zero_add] at hok hval
  generalize (ts.map Prod.fst).sum = S1 at hok hval ⊢
  generalize (ts.map Prod.snd).sum = S2 at hok hval ⊢
  generalize u64BudgetFold ts 0 0 = f at hok hval ⊢
  by_cases htc64 : tc < 2 ^ 64
  · have hmod : tc % 2 ^ 64 = tc := Nat.mod_eq_of_lt htc64
    simp only [htc64, ↓reduceIte, hmod, Nat.one_mul]
    have hcb_ge : 65536 ≤ (if tc < 65536 then 65536 else tc) := by split <;> omega
    generalize (if tc < 65536 then 65536 else tc) = cb at hcb_ge ⊢
    by_cases hfi64 : cb + 131072 < 2 ^ 64
    · simp only [u64AddChecked, hfi64, ↓reduceIte, Nat.one_mul]
      by_cases hfit : S1 < 2 ^ 64 ∧ S2 < 2 ^ 64
      · obtain ⟨fr, fl, fo⟩ := f
        dsimp only at hok hval ⊢
        have hok1 : fo = 1 := by simp [hok, hfit]
        obtain ⟨hfr, hfl⟩ := hval hok1
        rw [hok1, hfr, hfl]
        simp only [Nat.one_mul]
        by_cases hi64 : S2 + (cb + 131072) < 2 ^ 64
        · simp only [hi64, ↓reduceIte, Nat.one_mul]
          by_cases hb64 : (S2 + (cb + 131072)) * 2 < 2 ^ 64
          · simp only [u64MulChecked, hb64, ↓reduceIte, Nat.one_mul]
            by_cases hg64 : (S2 + (cb + 131072)) * 2 * effLen < 2 ^ 64
            · simp only [hg64, ↓reduceIte, Nat.one_mul]
              repeat' split
              all_goals (try dsimp only at *)
              all_goals (try simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at *)
              all_goals omega
            · simp only [hg64, ↓reduceIte, Nat.zero_mul]
              apply ite_bool_zero_one_eq_zero
              simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
              exact Or.inr (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_lt hg64))
          · simp only [u64MulChecked, hb64, ↓reduceIte, Nat.zero_mul]
            apply ite_bool_zero_one_eq_zero
            simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
            exact Or.inl (Or.inr (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_lt hb64)))
        · simp only [hi64, ↓reduceIte, Nat.zero_mul]
          apply ite_bool_zero_one_eq_zero
          simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
          exact Or.inl (Or.inr (by omega))
      · have hok0 : f.2.2 = 0 := by simp [hok, hfit]
        rw [hok0]; simp only [Nat.zero_mul]
        apply ite_bool_zero_one_eq_zero
        simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
        by_cases h1 : S1 < 2 ^ 64
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inl (Or.inl (by omega))
    · simp only [u64AddChecked, hfi64, ↓reduceIte, Nat.zero_mul]
      apply ite_bool_zero_one_eq_zero
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
      exact Or.inl (Or.inr (by omega))
  · simp only [htc64, ↓reduceIte, Nat.zero_mul]
    have hcb_ge : 2 ^ 64 ≤ (if tc < 65536 then 65536 else tc) := by split <;> omega
    apply ite_bool_zero_one_eq_zero
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
    exact Or.inl (Or.inr (by omega))

/-- **The mirror agrees with the program's checked `u64` arithmetic** at `logBlowup = 2`. -/
theorem rowBudgetOk_eq_u64 (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) (hlb : sys.params.logBlowup = 2) :
    rowBudgetOk sys headers =
      let cs := headersClaimsStats headers 0 3
      let len := messageLenMax sys.circuits 3
      rowBudgetU64Pinned cs.fst (if len < cs.snd then cs.snd else len)
        (batchBudgetTerms sys.circuits headers) := by
  rw [rowBudgetOk_eq_floor0_of_lb2 sys headers hlb]
  exact rowBudgetOkWithFloor_0_eq_u64 sys headers hp

/-- **Unpinned base batch check in checked `u64` arithmetic agrees with exact `Nat` arithmetic**
when `S1 < 2 ^ 64` (guaranteed by `batchRowsOk`, since `S1 ≤ 2 ^ 39`) and `effLen ≥ 3`. -/
theorem rowBudgetU64UnpinnedBase_eq (totalClaims effLen : Nat) (terms : List (Nat × Nat))
    (hS1 : (terms.map Prod.fst).sum < 2 ^ 64) :
    rowBudgetU64UnpinnedBase totalClaims effLen terms =
      let claimsBound := if totalClaims < 65536 then 65536 else totalClaims
      let fixedItems := claimsBound + 131072
      let beta0 := ((terms.map Prod.snd).sum + fixedItems) * 2
      if beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget then 0 else 1 := by
  unfold rowBudgetU64UnpinnedBase
  dsimp +zetaHave only
  simp only [shardRoundBudget_eq]
  obtain ⟨hok, hval⟩ := u64BudgetFold_spec terms 0 0 (by decide) (by decide)
  simp only [Nat.zero_add] at hok hval
  generalize (terms.map Prod.fst).sum = S1 at hS1 hok hval ⊢
  generalize (terms.map Prod.snd).sum = S2 at hok hval ⊢
  generalize u64BudgetFold terms 0 0 = f at hok hval ⊢
  by_cases htc64 : totalClaims < 2 ^ 64
  · have hmod : totalClaims % 2 ^ 64 = totalClaims := Nat.mod_eq_of_lt htc64
    simp only [htc64, ↓reduceIte, hmod, Nat.one_mul]
    have hcb_ge : 65536 ≤ (if totalClaims < 65536 then 65536 else totalClaims) := by split <;> omega
    generalize (if totalClaims < 65536 then 65536 else totalClaims) = cb at hcb_ge ⊢
    by_cases hfi64 : cb + 131072 < 2 ^ 64
    · simp only [u64AddChecked, hfi64, ↓reduceIte, Nat.one_mul]
      by_cases hS2 : S2 < 2 ^ 64
      · obtain ⟨fr, fl, fo⟩ := f
        dsimp only at hok hval ⊢
        have hok1 : fo = 1 := by simp [hok, hS1, hS2]
        obtain ⟨hfr, hfl⟩ := hval hok1
        rw [hok1, hfr, hfl]
        simp only [Nat.one_mul]
        by_cases hi64 : S2 + (cb + 131072) < 2 ^ 64
        · simp only [hi64, ↓reduceIte, Nat.one_mul]
          by_cases hb64 : (S2 + (cb + 131072)) * 2 < 2 ^ 64
          · simp only [u64MulChecked, hb64, ↓reduceIte, Nat.one_mul]
            by_cases hg64 : (S2 + (cb + 131072)) * 2 * effLen < 2 ^ 64
            · simp only [hg64, ↓reduceIte, Nat.one_mul]
              repeat' split
              all_goals (try dsimp only at *)
              all_goals (try simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at *)
              all_goals omega
            · simp only [hg64, ↓reduceIte, Nat.zero_mul]
              symm; apply ite_bool_zero_one_eq_zero
              simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
              exact Or.inr (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_lt hg64))
          · simp only [u64MulChecked, hb64, ↓reduceIte, Nat.zero_mul]
            symm; apply ite_bool_zero_one_eq_zero
            simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
            exact Or.inl (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_lt hb64))
        · simp only [hi64, ↓reduceIte, Nat.zero_mul]
          symm; apply ite_bool_zero_one_eq_zero
          simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
          exact Or.inl (by omega)
      · have hok0 : f.2.2 = 0 := by simp [hok, hS2]
        rw [hok0]; simp only [Nat.zero_mul]
        symm; apply ite_bool_zero_one_eq_zero
        simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact Or.inl (by omega)
    · simp only [u64AddChecked, hfi64, ↓reduceIte, Nat.zero_mul]
      symm; apply ite_bool_zero_one_eq_zero
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
      exact Or.inl (by omega)
  · simp only [htc64, ↓reduceIte, Nat.zero_mul]
    have hcb_ge : 2 ^ 64 ≤ (if totalClaims < 65536 then 65536 else totalClaims) := by split <;> omega
    symm; apply ite_bool_zero_one_eq_zero
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
    exact Or.inl (by omega)

/-- The mirror's constants are the wrapper's: `rowsBudgetNat` is `Ix.Cert.MultiStark.Pinned.rowsBudget`,
`shardRoundBudget` is `Ix.Cert.MultiStark.Pinned.roundBudget`, and `fixedItemsNat` is the fixed messages
of the Aiur size bounds of any key. -/
theorem constants_eq (k : Cryptix.CertiFRI.P3.Wire.Key) :
    rowsBudgetNat = Ix.Cert.MultiStark.Pinned.rowsBudget ∧
      shardRoundBudget = Ix.Cert.MultiStark.Pinned.roundBudget ∧
      fixedItemsNat = Ix.Cert.MultiStark.Pinned.fixedItems (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k) := by
  refine ⟨by rw [rowsBudgetNat_eq, Ix.Cert.MultiStark.Pinned.rowsBudget_eq],
    by rw [shardRoundBudget_eq, Ix.Cert.MultiStark.Pinned.roundBudget_eq], ?_⟩
  show 196608 = Ix.Cert.MultiStark.MAX_BATCH_SHARDS * Ix.Cert.MultiStark.Pinned.MAX_SHARD_CLAIMS
    + 2 * Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS
  decide

private theorem ite_bool_zero_one_eq_one_iff {b : Bool} :
    (if b = true then 0 else 1) = 1 ↔ b = false := by
  cases b <;> decide

private theorem fixedItemsNat_le_add (n : Nat) :
    fixedItemsNat ≤ (if n < 65536 then 65536 else n) + 131072 := by
  unfold fixedItemsNat; split <;> omega

/-- **The mirror implies the wrapper's in-circuit budget check** for every proved preset:
because `rowsBudgetOfPreset lb nq ≤ rowsBudgetNat`, `max totalClaims 65536 + 131072 ≥ fixedItemsNat`,
and `effLen ≥ messageLenMax`, acceptance by `rowBudgetOk` unconditionally implies
`Ix.Cert.MultiStark.Pinned.circuitBudgetOk` accepts the mirror's row sums. -/
theorem rowBudgetOk_implies_circuitBudgetOk (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) (k : Cryptix.CertiFRI.P3.Wire.Key)
    (s : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
    (hlen : Cryptix.CertiFRI.Stark.Admissible.lenBound s (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k)
      = messageLenMax sys.circuits 3)
    (hok : rowBudgetOk sys headers = 1) :
    Ix.Cert.MultiStark.Pinned.circuitBudgetOk k s (batchBudgetRows sys.circuits headers).fst
      (batchBudgetRows sys.circuits headers).snd = true := by
  obtain ⟨hR, hB, hF⟩ := constants_eq k
  have hcap : rowsBudgetOfPreset sys.params.logBlowup sys.params.numQueries ≤ rowsBudgetNat :=
    rowsBudgetOfPreset_le_rowsBudgetNat _ _
  unfold rowBudgetOk rowBudgetOkWithFloor at hok
  dsimp +zetaHave only at hok
  unfold Ix.Cert.MultiStark.Pinned.circuitBudgetOk
  simp only [hp, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlen, ← hR,
    ← hB, ← hF, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  have hf := ite_bool_zero_one_eq_one_iff.mp hok
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt] at hf
  obtain ⟨⟨⟨_, hrows⟩, _⟩, hgam⟩ := hf
  refine ⟨Nat.le_trans hrows hcap, ?_⟩
  have hlen_le : messageLenMax sys.circuits 3 ≤
      (if messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
       then (headersClaimsStats headers 0 3).snd else messageLenMax sys.circuits 3) := by
    by_cases hlt : messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd <;> simp [hlt] <;> omega
  have hfix_le : fixedItemsNat ≤
      (if (headersClaimsStats headers 0 3).fst < 65536
       then 65536 else (headersClaimsStats headers 0 3).fst) + 131072 :=
    fixedItemsNat_le_add _
  have hmul : ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) *
        (2 * messageLenMax sys.circuits 3) ≤
      ((batchBudgetRows sys.circuits headers).snd +
        ((if (headersClaimsStats headers 0 3).fst < 65536
          then 65536 else (headersClaimsStats headers 0 3).fst) + 131072)) * 2 *
        (if messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
         then (headersClaimsStats headers 0 3).snd else messageLenMax sys.circuits 3) := by
    calc ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) *
            (2 * messageLenMax sys.circuits 3)
        = ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) * 2 *
            messageLenMax sys.circuits 3 := by
          rw [Nat.mul_assoc]
      _ ≤ ((batchBudgetRows sys.circuits headers).snd +
            ((if (headersClaimsStats headers 0 3).fst < 65536
              then 65536 else (headersClaimsStats headers 0 3).fst) + 131072)) * 2 *
            (if messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
             then (headersClaimsStats headers 0 3).snd else messageLenMax sys.circuits 3) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.add_le_add_left hfix_le _)) hlen_le
  exact Nat.le_trans hmul hgam

/-- **The mirror equals the wrapper's in-circuit budget check** at `logBlowup = 2` whenever
total claims are within the `65536` floor and claim lengths do not exceed `messageLenMax`. -/
theorem rowBudgetOk_iff_circuitBudgetOk (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) (hlb : sys.params.logBlowup = 2)
    (k : Cryptix.CertiFRI.P3.Wire.Key)
    (s : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
    (hlen : Cryptix.CertiFRI.Stark.Admissible.lenBound s (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k)
      = messageLenMax sys.circuits 3)
    (htc : (headersClaimsStats headers 0 3).fst ≤ 65536)
    (hml : (headersClaimsStats headers 0 3).snd ≤ messageLenMax sys.circuits 3) :
    rowBudgetOk sys headers = 1 ↔
      Ix.Cert.MultiStark.Pinned.circuitBudgetOk k s (batchBudgetRows sys.circuits headers).fst
        (batchBudgetRows sys.circuits headers).snd = true := by
  obtain ⟨hR, hB, hF⟩ := constants_eq k
  rw [rowBudgetOk_eq_floor0_of_lb2 sys headers hlb]
  unfold rowBudgetOkWithFloor Ix.Cert.MultiStark.Pinned.circuitBudgetOk
  dsimp +zetaHave only
  have hlen3 : 3 ≤ messageLenMax sys.circuits 3 := messageLenMax_ge _ _
  have heff : (if messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
      then (headersClaimsStats headers 0 3).snd else messageLenMax sys.circuits 3) =
      messageLenMax sys.circuits 3 := by
    by_cases hlt : messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd <;> simp [hlt] <;> omega
  have hcb : (if (headersClaimsStats headers 0 3).fst < 65536
      then 65536 else (headersClaimsStats headers 0 3).fst) + 131072 = fixedItemsNat := by
    unfold fixedItemsNat
    by_cases hlt : (headersClaimsStats headers 0 3).fst < 65536
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]; omega
  simp only [hp, beq_self_eq_true, ↓reduceIte, rowsBudgetNat_beq_zero, Bool.false_or, hlen,
    heff, hcb, ← hR, ← hB, ← hF, Bool.and_eq_true, decide_eq_true_eq]
  have hbe : ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) * 2 ≤
      ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) * 2 * messageLenMax sys.circuits 3 :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hassoc : ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) * (2 * messageLenMax sys.circuits 3) =
      ((batchBudgetRows sys.circuits headers).snd + fixedItemsNat) * 2 * messageLenMax sys.circuits 3 :=
    (Nat.mul_assoc _ _ _).symm
  rw [hassoc, ite_bool_zero_one_eq_one_iff]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt]
  constructor
  · intro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩; exact ⟨⟨h1, Nat.le_trans hbe h2⟩, h2⟩

end RowBudgetSpec
