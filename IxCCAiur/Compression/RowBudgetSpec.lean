import IxCCAiur.Compression.StarkWire
import IxCCAiur.Compression.CompressWrapPure
import Ix.Cert.MultiStark.PinnedVerifier

/-! # The row budgets of the in-circuit verifier (`RowBudgetSpec`)

`CompressWrapPure.rowBudgetOk` mirrors `StarkVerifier::assert_row_budget` with exact `Nat` sums
and products. The program computes the same check in checked `u64` arithmetic: two running
`u64` sums over the pairs (shard, active circuit) of the headers, each step's carry turned into
an overflow flag (`shard_budget_rows`, `batch_budget_rows`), then a checked sum and a checked
product for the lookup round, and `u64` comparisons with the budgets.

* `u64AddChecked`, `u64MulChecked`, `u64BudgetFold`, `rowBudgetU64Pinned`: that computation.
* `batchBudgetRows_eq`: the mirror's sums are the sums of the terms (`batchBudgetTerms`) the
  program visits, in the program's order.
* `u64BudgetFold_spec`: the checked running sums raise no overflow exactly when the exact sums
  are below `2 ^ 64`, and are then the exact sums.
* `rowBudgetOk_eq_u64`: under pinning, the mirror's `Nat` check and the program's checked `u64`
  check agree on every batch. No range hypothesis is needed: both budgets are below `2 ^ 64`, so
  a sum or product that does not fit a `u64` is over the budget in both. The program converts each
  term with `UInt64::from_field`, which can yield the term plus `p` but never less; this file
  models the canonical conversion, and any other only raises the sums.
* `rowBudgetOk_iff_circuitBudgetOk`: the constants are those of
  `Ix.Cert.MultiStark.Pinned.circuitBudgetOk`, so under pinning the mirror accepts exactly when the
  wrapper's in-circuit form of the budget check (equal to `Admissible.rowBudgetOk`'s comparisons
  at the key's bounds for an accepted key, `Ix.Cert.MultiStark.Pinned.circuitBudgetOk_iff_rowBudget`)
  accepts the mirror's sums, given that the key's longest message is the same on both sides.

What is not bridged: the decoded key and headers of the two sides. `StarkWire.readSystem` and
`readBatchProof` produce a `SysKey` and a `ShardHeaderList`; the wrapper reads CertiFRI's
`Key` (`decodeKey`, `Key.buildSystem`) and `BatchPreamble` (`decodeBatchPinned`). A lemma that the
two decoders agree on the lookup count and lookup lengths of every circuit and on the activation
bits and log heights of every header would turn `rowBudgetOk_iff_circuitBudgetOk` into a
statement about `Admissible.rowBudgetOk` itself; that correspondence is not proved here. -/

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

/-- `StarkVerifier::assert_row_budget` under pinning, in checked `u64` arithmetic, for messages
of at most `len` elements: `1` when it accepts. -/
def rowBudgetU64Pinned (len : Nat) (terms : List (Nat × Nat)) : Nat :=
  let f := u64BudgetFold terms 0 0
  let items := u64AddChecked f.2.1 fixedItemsNat
  let gamma := u64MulChecked items.1 (2 * len)
  f.2.2 * items.2 * gamma.2 * (if f.1 ≤ rowsBudgetNat then 1 else 0)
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

/-- **The mirror agrees with the program's checked `u64` arithmetic** for the binary `L = 5` budget
(`rowBudgetOkWithFloor 0`, matching `StarkVerifier::assert_row_budget`). -/
theorem rowBudgetOkWithFloor_0_eq_u64 (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) :
    rowBudgetOkWithFloor 0 sys headers =
      rowBudgetU64Pinned (messageLenMax sys.circuits 3) (batchBudgetTerms sys.circuits headers) := by
  unfold rowBudgetOkWithFloor rowBudgetU64Pinned
  dsimp +zetaHave only
  simp only [hp, beq_self_eq_true, ↓reduceIte, batchBudgetRows_eq]
  rw [rowsBudgetNat_beq_zero, Bool.false_or]
  simp only [rowsBudgetNat_eq, shardRoundBudget_eq, fixedItemsNat]
  have hlen : 3 ≤ messageLenMax sys.circuits 3 := messageLenMax_ge _ _
  generalize messageLenMax sys.circuits 3 = len at hlen ⊢
  generalize batchBudgetTerms sys.circuits headers = ts
  obtain ⟨hok, hval⟩ := u64BudgetFold_spec ts 0 0 (by decide) (by decide)
  simp only [Nat.zero_add] at hok hval
  generalize (ts.map Prod.fst).sum = S1 at hok hval ⊢
  generalize (ts.map Prod.snd).sum = S2 at hok hval ⊢
  generalize u64BudgetFold ts 0 0 = f at hok hval ⊢
  have hm : 1 ≤ 2 * len := by omega
  have hge : S2 + 196608 ≤ (S2 + 196608) * (2 * len) := Nat.le_mul_of_pos_right _ hm
  by_cases hfit : S1 < 2 ^ 64 ∧ S2 < 2 ^ 64
  · obtain ⟨fr, fl, fo⟩ := f
    dsimp only at hok hval ⊢
    have hok1 : fo = 1 := by simp [hok, hfit]
    obtain ⟨rfl, rfl⟩ := hval hok1
    subst hok1
    unfold u64AddChecked u64MulChecked
    repeat' split
    all_goals (try dsimp only at *)
    all_goals (try simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at *)
    all_goals omega
  · have hok0 : f.2.2 = 0 := by simp [hok, hfit]
    rw [hok0]
    simp only [Nat.zero_mul]
    split
    · rfl
    · next h =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, not_or, Nat.not_lt] at h
      omega

/-- **The mirror agrees with the program's checked `u64` arithmetic** at `logBlowup = 2`:
under pinning, `rowBudgetOk` accepts exactly when `StarkVerifier::assert_row_budget`, computed
with checked `u64` sums and products, does. -/
theorem rowBudgetOk_eq_u64 (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) (hlb : sys.params.logBlowup = 2) :
    rowBudgetOk sys headers =
      rowBudgetU64Pinned (messageLenMax sys.circuits 3) (batchBudgetTerms sys.circuits headers) := by
  rw [rowBudgetOk_eq_floor0_of_lb2 sys headers hlb]
  exact rowBudgetOkWithFloor_0_eq_u64 sys headers hp

/-- The mirror's constants are the wrapper's: `rowsBudgetNat` is `Ix.Cert.MultiStark.Pinned.rowsBudget`,
`shardRoundBudget` is `Ix.Cert.MultiStark.Pinned.roundBudget`, and `fixedItemsNat` is the fixed messages
of the Aiur size bounds of any key. -/
theorem constants_eq (k : CertiFri.P3.Wire.Key) :
    rowsBudgetNat = Ix.Cert.MultiStark.Pinned.rowsBudget ∧
      shardRoundBudget = Ix.Cert.MultiStark.Pinned.roundBudget ∧
      fixedItemsNat = Ix.Cert.MultiStark.Pinned.fixedItems (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k) := by
  refine ⟨by rw [rowsBudgetNat_eq, Ix.Cert.MultiStark.Pinned.rowsBudget_eq],
    by rw [shardRoundBudget_eq, Ix.Cert.MultiStark.Pinned.roundBudget_eq], ?_⟩
  show 196608 = Ix.Cert.MultiStark.MAX_BATCH_SHARDS * Ix.Cert.MultiStark.Pinned.MAX_SHARD_CLAIMS
    + 2 * Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS
  decide

/-- **The mirror implies the wrapper's in-circuit budget check** for every proved preset:
because `rowsBudgetOfPreset lb nq ≤ rowsBudgetNat`, acceptance by `rowBudgetOk` always implies
`Ix.Cert.MultiStark.Pinned.circuitBudgetOk` accepts the mirror's row sums. -/
theorem rowBudgetOk_implies_circuitBudgetOk (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) (k : CertiFri.P3.Wire.Key)
    (s : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
    (hlen : CertiFri.Stark.Admissible.lenBound s (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k)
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
  split at hok
  · cases hok
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at h
    exact ⟨Nat.le_trans h.1.2 hcap, h.2⟩

/-- **The mirror is the wrapper's in-circuit budget check** at `logBlowup = 2`: under pinning, for
a key whose longest message (at least `3`) is the mirror's, `rowBudgetOk` accepts exactly when
`Ix.Cert.MultiStark.Pinned.circuitBudgetOk` accepts the mirror's row sums. -/
theorem rowBudgetOk_iff_circuitBudgetOk (sys : SysKey) (headers : ShardHeaderList)
    (hp : sys.params.pinning = 1) (hlb : sys.params.logBlowup = 2)
    (k : CertiFri.P3.Wire.Key)
    (s : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
    (hlen : CertiFri.Stark.Admissible.lenBound s (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k)
      = messageLenMax sys.circuits 3) :
    rowBudgetOk sys headers = 1 ↔
      Ix.Cert.MultiStark.Pinned.circuitBudgetOk k s (batchBudgetRows sys.circuits headers).fst
        (batchBudgetRows sys.circuits headers).snd = true := by
  obtain ⟨hR, hB, hF⟩ := constants_eq k
  rw [rowBudgetOk_eq_floor0_of_lb2 sys headers hlb]
  unfold rowBudgetOkWithFloor Ix.Cert.MultiStark.Pinned.circuitBudgetOk
  simp only [hp, beq_self_eq_true, ↓reduceIte, rowsBudgetNat_beq_zero, Bool.false_or, hlen,
    ← hR, ← hB, ← hF, Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    constructor
    · intro h0; cases h0
    · intro ⟨h1, h2⟩; omega
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at h
    exact ⟨fun _ => h, fun _ => rfl⟩

end RowBudgetSpec
