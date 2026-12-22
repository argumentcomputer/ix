import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBudget
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRowSpec

/-! # The row sums of a batch (`Refine.StarkVerifier.BoundsBudgetRows`)

`StarkVerifier::shard_budget_rows` and `StarkVerifier::batch_budget_rows` add `2^ld` and
`2^ld · lookups` over the pairs (shard, active circuit) of the headers in checked `u64` sums; they
compute `RowBudgetSpec.u64BudgetFold` over `RowBudgetSpec.batchBudgetTerms`. Each term is
converted with `UInt64::from_field`, which is exact on the term only when it is below `p`: the
facts `assert_batch_bounds` establishes first (`lookupsCountOk`: fewer than `2^24` lookups per
circuit; `batchRowsOk`: active bits, one log height `≤ 32` per active circuit) make every term
below `2^56`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RowBudgetSpec
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL)

/-- The deployed triple `(rows, lrows, ok)` of running sums. -/
def budgetV (t : Nat × Nat × Nat) : SourceValue F :=
  .tuple [u64V (u64BytesOfNat t.1), u64V (u64BytesOfNat t.2.1), natV t.2.2]

theorem u64AddChecked_fst_lt (a b : Nat) : (u64AddChecked a b).1 < 2 ^ 64 := by
  unfold u64AddChecked; split
  · assumption
  · exact Nat.mod_lt _ (by decide)

theorem u64MulChecked_fst_lt (a b : Nat) : (u64MulChecked a b).1 < 2 ^ 64 := by
  unfold u64MulChecked; split
  · assumption
  · exact Nat.mod_lt _ (by decide)

theorem u64AddChecked_snd_le (a b : Nat) : (u64AddChecked a b).2 ≤ 1 := by
  unfold u64AddChecked; split <;> simp

theorem u64MulChecked_snd_le (a b : Nat) : (u64MulChecked a b).2 ≤ 1 := by
  unfold u64MulChecked; split <;> simp

theorem u64BudgetFold_lt : ∀ (ts : List (Nat × Nat)) (r l : Nat), r < 2 ^ 64 → l < 2 ^ 64 →
    (u64BudgetFold ts r l).1 < 2 ^ 64 ∧ (u64BudgetFold ts r l).2.1 < 2 ^ 64 ∧
      (u64BudgetFold ts r l).2.2 ≤ 1
  | [], r, l, hr, hl => by simp only [u64BudgetFold]; exact ⟨hr, hl, by decide⟩
  | t :: ts, r, l, _, _ => by
    obtain ⟨h1, h2, h3⟩ := u64BudgetFold_lt ts _ _ (u64AddChecked_fst_lt r t.1)
      (u64AddChecked_fst_lt l t.2)
    refine ⟨h1, h2, ?_⟩
    simp only [u64BudgetFold]
    have := u64AddChecked_snd_le r t.1
    have := u64AddChecked_snd_le l t.2
    have := Nat.mul_le_mul (Nat.mul_le_mul ‹(u64AddChecked r t.1).2 ≤ 1›
      ‹(u64AddChecked l t.2).2 ≤ 1›) h3
    simpa using this

theorem u64Nat_ofNat' {n : Nat} (hn : n < 2 ^ 64) : u64Nat (u64BytesOfNat n) = n :=
  u64Nat_ofNat hn

theorem lookupsCountOk_cons {c : SysCircuit} {rest : SysCircuitList}
    (h : lookupsCountOk (.cons c rest) = 1) :
    sysLookupListLen c.lookups < 16777216 ∧ lookupsCountOk rest = 1 := by
  rw [lookupsCountOk] at h
  split at h
  · exact ⟨‹_›, h⟩
  · simp at h

/-- One step of an accepting `shardRowsCheck`: an inactive circuit, or an active one with a log
height of at most `32`. -/
theorem shardRowsCheck_cons_one {wt b : Nat} {Wt A L : NatList}
    (h : (shardRowsCheck (.cons wt Wt) (.cons b A) L).fst = 1) :
    (b = 0 ∧ (shardRowsCheck Wt A L).fst = 1) ∨
      (b = 1 ∧ ∃ ld L1, L = .cons ld L1 ∧ ld ≤ 32 ∧ (shardRowsCheck Wt A L1).fst = 1) := by
  rw [shardRowsCheck.eq_def] at h
  by_cases hb0 : b = 0
  · subst hb0
    left
    simpa using h
  · by_cases hb1 : b = 1
    · subst hb1
      right
      cases L with
      | nil => simp at h
      | cons ld L1 =>
        by_cases hld : ld > 32
        · simp [hld] at h
        · exact ⟨rfl, ld, L1, rfl, by omega, by simpa [hld] using h⟩
    · simp [hb0, hb1] at h

theorem batchRowsOk_cons {Wt : NatList} {hd : ShardHeader} {H : ShardHeaderList} {acc : Nat}
    (h : batchRowsOk Wt (.cons hd H) acc = 1) :
    (shardRowsCheck Wt hd.active hd.logDegrees).fst = 1 ∧
      batchRowsOk Wt H (acc + (shardRowsCheck Wt hd.active hd.logDegrees).snd) = 1 := by
  rw [batchRowsOk] at h
  dsimp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1, h⟩
  · simp at h

theorem natV_mul (a b : Nat) :
    evalBinOp .mul (natV a : SourceValue F) (natV b) = .ok (natV (a * b)) := by
  simp [natV, mul_field]

private theorem circuitRowWeights_cons_ex (c : SysCircuit) (rest : SysCircuitList) :
    ∃ wt, circuitRowWeights (.cons c rest) = .cons wt (circuitRowWeights rest) :=
  ⟨_, by rw [circuitRowWeights]⟩

/-- **`StarkVerifier::shard_budget_rows(circuits, active, lds, rows, lrows)`** is the checked
running sums `u64BudgetFold` over the shard's terms, from words of `rows` and `lrows`. -/
theorem shard_budget_rows_refines (C : SysCircuitList) : ∀ {A L : NatList} {R Lr : U64Bytes}
    {cv av lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h C cv → RepNatList h A av → RepNatList h L lv → U64Ok R → U64Ok Lr →
    lookupsCountOk C = 1 → (shardRowsCheck (circuitRowWeights C) A L).fst = 1 →
    ObsFn W "StarkVerifier::shard_budget_rows" [cv, av, lv, u64V R, u64V Lr] h r h' cs →
    h' = h ∧ r = budgetV (u64BudgetFold (shardBudgetTerms C A L) (u64Nat R) (u64Nat Lr)) := by
  induction C with
  | nil =>
    intro A L R Lr cv av lv r h h' cs hc ha hl hR hL _ _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::shard_budget_rows».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      refine ⟨hh, ?_⟩
      cases A <;>
      simp [shardBudgetTerms, u64BudgetFold, budgetV, u64BytesOfNat_u64Nat hR,
        u64BytesOfNat_u64Nat hL, natV]
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro A L R Lr cv av lv r h h' cs hc ha hl hR hL hlc hsr ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::shard_budget_rows».obs ob with
      ⟨ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, la, rec, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, la, hb, lld, tf, p2, ff1, ca1, len, mul, ff2,
        ca2, rec, hr, m1, m2, hh, -⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha la
      have hb0 : b = 0 := natCast_inj (b := 0) hbc (canon_of_lt (by omega))
        (by simpa using (Value.field.inj hb).symm)
      subst hb0
      obtain ⟨_, hwt⟩ := circuitRowWeights_cons_ex c0 rest0
      rw [hwt] at hsr
      rcases shardRowsCheck_cons_one hsr with ⟨-, hsr1⟩ | ⟨h01, -⟩
      · obtain ⟨hh, rfl⟩ := ih hrest ha1 hl hR hL (lookupsCountOk_cons hlc).2 hsr1 rec
        exact ⟨hh, by simp [shardBudgetTerms]⟩
      · cases h01
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨b, A1, rfl, rfl, hbc, ha1⟩ := natL_cons ha la
      have hbne : b ≠ 0 := by
        rintro rfl
        exact hb (by simp [natV])
      obtain ⟨_, hwt⟩ := circuitRowWeights_cons_ex c0 rest0
      rw [hwt] at hsr
      rcases shardRowsCheck_cons_one hsr with ⟨h00, -⟩ | ⟨rfl, ld0, L1, rfl, hld, hsr1⟩
      · exact absurd h00 hbne
      obtain ⟨ld1, L2, he, rfl, hldc, hl1⟩ := natL_cons hl lld
      cases he
      obtain ⟨-, hlk, -, -, -, -⟩ := circuit_mk hcc
      obtain ⟨hn24, hlc1⟩ := lookupsCountOk_cons hlc
      obtain ⟨rfl, rfl⟩ := u8_to_field tf.erase
      obtain ⟨rfl, rfl⟩ := pow2_refines_b ld0 hldc p2
      have hp : pow2NatExact ld0 ≤ 2 ^ 32 := by
        rw [pow2NatExact_eq]; exact Nat.pow_le_pow_right (by norm_num) hld
      set P := pow2NatExact ld0 with hP
      obtain ⟨-, rfl, rfl⟩ := u64_from_field ff1.erase
      rw [val_natCast (by rw [p_eq]; omega)] at ca1
      obtain ⟨rfl, hca1⟩ := checked_add_refines hR (u64Ok_ofNat P) ca1.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hca1
      obtain ⟨rfl, rfl⟩ := hca1
      rw [lookupsLength_name] at len
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hlk len
      set n := (lookupsL c0.lookups).length with hn
      have hn' : n < 16777216 := by rw [hn, ← sysLookupListLen_toL]; exact hn24
      simp only [natV] at mul
      rw [mul_field] at mul
      cases mul
      have hPn : P * n < 2 ^ 56 := by
        have h1 : P * n ≤ 2 ^ 32 * (16777216 - 1) := Nat.mul_le_mul hp (Nat.le_sub_one_of_lt hn')
        have h2 : 2 ^ 32 * (16777216 - 1) < 2 ^ 56 := by omega
        exact Nat.lt_of_le_of_lt h1 h2
      rw [show ((P : F) * (n : F)) = ((P * n : Nat) : F) by push_cast; rfl] at ff2
      obtain ⟨-, rfl, rfl⟩ := u64_from_field ff2.erase
      rw [val_natCast (by rw [p_eq]; omega)] at ca2
      obtain ⟨rfl, hca2⟩ := checked_add_refines hL (u64Ok_ofNat (P * n)) ca2.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hca2
      obtain ⟨rfl, rfl⟩ := hca2
      rw [u64Nat_ofNat (by omega)] at rec
      rw [u64Nat_ofNat (by omega)] at rec
      obtain ⟨hh', hrec⟩ := ih hrest ha1 hl1 (u64Ok_ofNat _) (u64Ok_ofNat _) hlc1 hsr1 rec
      rw [u64Nat_ofNat (u64AddChecked_fst_lt _ _), u64Nat_ofNat (u64AddChecked_fst_lt _ _)]
        at hrec
      simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hrec
      obtain ⟨rfl, rfl, rfl⟩ := hrec
      rw [natV_mul] at m1
      cases m1
      rw [natV_mul] at m2
      cases m2
      refine ⟨hh.trans hh', ?_⟩
      rw [hr]
      have hbeq : (1 == 0) = false := rfl
      simp only [shardBudgetTerms, hbeq, Bool.false_eq_true, ↓reduceIte, u64BudgetFold, budgetV,
        sysLookupListLen_toL, ← hn, u64Nat_ofNat (show P < 2 ^ 64 by omega),
        u64Nat_ofNat (show P * n < 2 ^ 64 by omega)]
      rfl

/-- **`StarkVerifier::batch_budget_rows(circuits, headers, rows, lrows)`** is the checked running
sums `u64BudgetFold` over the batch's terms, after `assert_batch_bounds`. -/
theorem batch_budget_rows_refines (H : ShardHeaderList) : ∀ {C : SysCircuitList}
    {R Lr : U64Bytes} {acc : Nat} {cv hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h C cv → RepHeaders h H hv → U64Ok R → U64Ok Lr → lookupsCountOk C = 1 →
    batchRowsOk (circuitRowWeights C) H acc = 1 →
    ObsFn W "StarkVerifier::batch_budget_rows" [cv, hv, u64V R, u64V Lr] h r h' cs →
    h' = h ∧ r = budgetV (u64BudgetFold (batchBudgetTerms C H) (u64Nat R) (u64Nat Lr)) := by
  induction H with
  | nil =>
    intro C R Lr acc cv hv r h h' cs hc hh hR hL _ _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_budget_rows».obs ob with
      ⟨ld, hr, hh', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh', by simp [batchBudgetTerms, u64BudgetFold, budgetV, u64BytesOfNat_u64Nat hR,
        u64BytesOfNat_u64Nat hL, natV]⟩
    · obtain ⟨_, _, he, -⟩ := hdrL_cons hh ld
      cases he
  | cons hd0 H0 ih =>
    intro C R Lr acc cv hv r h h' cs hc hh hR hL hlc hbr ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_budget_rows».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, sb, rec, hr, mul, hh', -⟩
    · cases hdrL_nil hh ld
    · obtain ⟨hd, H1, he, ⟨av, cv', lv, kv, hdv, ha, -, hl, -⟩, hH1⟩ := hdrL_cons hh ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hdv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hdv
      obtain ⟨hsr, hbr1⟩ := batchRowsOk_cons hbr
      obtain ⟨rfl, hsb⟩ := shard_budget_rows_refines C hc ha hl hR hL hlc hsr sb
      simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hsb
      obtain ⟨rfl, rfl, rfl⟩ := hsb
      obtain ⟨b1, b2, b3⟩ := u64BudgetFold_lt (shardBudgetTerms C hd0.active hd0.logDegrees)
        _ _ (u64Nat_lt hR) (u64Nat_lt hL)
      obtain ⟨rfl, hrec⟩ := ih hc hH1 (u64Ok_ofNat _) (u64Ok_ofNat _) hlc hbr1 rec
      rw [u64Nat_ofNat b1, u64Nat_ofNat b2] at hrec
      simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hrec
      obtain ⟨rfl, rfl, rfl⟩ := hrec
      rw [natV_mul] at mul
      cases mul
      refine ⟨hh', ?_⟩
      rw [hr]
      simp only [batchBudgetTerms, u64BudgetFold_append, budgetV]

end Refine.StarkVerifier
