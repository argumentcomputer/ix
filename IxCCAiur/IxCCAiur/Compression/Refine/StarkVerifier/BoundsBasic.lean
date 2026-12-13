import IxCCAiur.Compression.Refine.StarkVerifier.BoundsLib
import IxCCAiur.Compression.Refine.StarkVerifier.BatchBasic
import IxCCAiur.Compression.Refine.Transcript.Gl
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # Scalar checks and list comparisons of the batch verifier (`Refine.StarkVerifier.BoundsBasic`)

The word budgets (`budget_le`, `rows_budget_le`), the checked word arithmetic (`checked_add`,
`checked_mul`), `field_max`, `log_degree_ok`, and the list checks `assert_bits`, `count_ones`,
`assert_same_bits`, `assert_same_limbs`, `assert_same_claims`, `assert_same_cap`,
`assert_log_degrees_ok`, `last_acc`, against the mirror (`CompressWrapPure`,
`RowBudgetSpec`). Every derivation leaves the heap unchanged. A checked word sum or product is
`RowBudgetSpec.u64AddChecked` / `u64MulChecked` of the values: the result word and the flag
`1` exactly when no carry out of `2^64` occurred. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.ProofDes (digestsL extsL)

/-! ## Field operations on fields -/

theorem sub_field (a b : F) :
    evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok (.field (a - b)) := rfl
theorem add_field (a b : F) :
    evalBinOp .add (.field a : SourceValue F) (.field b) = .ok (.field (a + b)) := rfl
theorem mul_field (a b : F) :
    evalBinOp .mul (.field a : SourceValue F) (.field b) = .ok (.field (a * b)) := rfl

theorem p_eq : p = 18446744069414584321 := rfl

theorem canon_of_lt {n : Nat} (hn : n < 2 ^ 64 - 2 ^ 32 + 1) : Canon n := by
  unfold Canon; rw [p_eq]; omega

theorem natV_inj {a b : Nat} (ha : Canon a) (hb : Canon b)
    (e : (natV a : SourceValue F) = natV b) : a = b :=
  natCast_inj ha hb (Value.field.inj e)

/-! ## Words -/

/-- `ROUND_BUDGET` as the deployed word. -/
def roundBudgetBytes : U64Bytes := ⟨4, 0, 0, 192, 253, 255, 255, 191⟩

/-- `floor(ROUND_BUDGET / 10)` as the deployed word. -/
def rowsBudgetBytes : U64Bytes := ⟨154, 153, 153, 249, 50, 51, 51, 19⟩

theorem roundBudgetBytes_ok : U64Ok roundBudgetBytes := by unfold U64Ok; decide
theorem rowsBudgetBytes_ok : U64Ok rowsBudgetBytes := by unfold U64Ok; decide

theorem roundBudgetBytes_val : u64Nat roundBudgetBytes = shardRoundBudget := by
  rw [RowBudgetSpec.shardRoundBudget_eq]; rfl

theorem rowsBudgetBytes_val : u64Nat rowsBudgetBytes = rowsBudgetNat := by
  rw [RowBudgetSpec.rowsBudgetNat_eq]; rfl

theorem roundBudgetBytes_v :
    (Value.tuple [.field 4, .field 0, .field 0, .field 192, .field 253, .field 255, .field 255,
      .field 191] : SourceValue F) = u64V roundBudgetBytes := by
  simp [u64V, roundBudgetBytes, natV]

theorem rowsBudgetBytes_v :
    (Value.tuple [.field 154, .field 153, .field 153, .field 249, .field 50, .field 51, .field 51,
      .field 19] : SourceValue F) = u64V rowsBudgetBytes := by
  simp [u64V, rowsBudgetBytes, natV]

theorem le_flag {a b : Nat} :
    (.field (1 - (if a < b then 1 else 0)) : SourceValue F) = natV (if b ≤ a then 1 else 0) := by
  by_cases hab : a < b
  · simp [hab, natV, Nat.not_le.mpr hab]
  · simp [hab, natV, Nat.le_of_not_lt hab]

/-- **`StarkVerifier::budget_le(x)`** is `x ≤ shardRoundBudget`. -/
theorem budget_le_refines {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::budget_le" [u64V x] h r h') :
    h' = h ∧ r = natV (if u64Nat x ≤ shardRoundBudget then 1 else 0) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨m, cs, d, br, esub, hh, hop, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::budget_le».obs ob
  rw [roundBudgetBytes_v] at esub
  obtain ⟨hr, rfl⟩ := u64_sub_with_borrow roundBudgetBytes_ok hx esub.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  obtain ⟨-, rfl⟩ := hr
  rw [sub_field] at hop
  cases hop
  refine ⟨hh, ?_⟩
  rw [le_flag, roundBudgetBytes_val]

/-- **`StarkVerifier::rows_budget_le(x)`** is `x ≤ rowsBudgetNat`. -/
theorem rows_budget_le_refines {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::rows_budget_le" [u64V x] h r h') :
    h' = h ∧ r = natV (if u64Nat x ≤ rowsBudgetNat then 1 else 0) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨m, cs, d, br, esub, hh, hop, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::rows_budget_le».obs ob
  rw [rowsBudgetBytes_v] at esub
  obtain ⟨hr, rfl⟩ := u64_sub_with_borrow rowsBudgetBytes_ok hx esub.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  obtain ⟨-, rfl⟩ := hr
  rw [sub_field] at hop
  cases hop
  refine ⟨hh, ?_⟩
  rw [le_flag, rowsBudgetBytes_val]

/-- **`StarkVerifier::checked_add(a, b)`** is the checked sum `u64AddChecked`. -/
theorem checked_add_refines {a b : U64Bytes} (ha : U64Ok a) (hb : U64Ok b) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "StarkVerifier::checked_add" [u64V a, u64V b] h r h') :
    h' = h ∧ r = .tuple [u64V (u64BytesOfNat (RowBudgetSpec.u64AddChecked (u64Nat a) (u64Nat b)).1),
      natV (RowBudgetSpec.u64AddChecked (u64Nat a) (u64Nat b)).2] := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨m, cs, s, c, v, m2, y, cs2, eadd, hr, eto, hop, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::checked_add».obs ob
  obtain ⟨he, rfl⟩ := u64_add ha hb eadd.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := u8_to_field eto.erase
  subst hr hh
  have la := u64Nat_lt ha
  have lb := u64Nat_lt hb
  refine ⟨rfl, ?_⟩
  simp only [natV] at hop
  rw [sub_field] at hop
  cases hop
  unfold RowBudgetSpec.u64AddChecked
  split
  · next hs =>
    rw [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]
    simp [natV]
  · next hs =>
    rw [show (u64Nat a + u64Nat b) / 2 ^ 64 = 1 by omega]
    simp [natV]

/-- **`StarkVerifier::checked_mul(a, b)`** is the checked product `u64MulChecked`. -/
theorem checked_mul_refines {a b : U64Bytes} (ha : U64Ok a) (hb : U64Ok b) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "StarkVerifier::checked_mul" [u64V a, u64V b] h r h') :
    h' = h ∧ r = .tuple [u64V (u64BytesOfNat (RowBudgetSpec.u64MulChecked (u64Nat a) (u64Nat b)).1),
      natV (RowBudgetSpec.u64MulChecked (u64Nat a) (u64Nat b)).2] := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨m, cs, lo, hi, v, m2, cs2, emul, hr, ez, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::checked_mul».obs ob
  obtain ⟨he, rfl⟩ := u64_mul ha hb emul.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  have la := u64Nat_lt ha
  have lb := u64Nat_lt hb
  have hq : u64Nat a * u64Nat b / 2 ^ 64 < 2 ^ 64 := by
    have := Nat.mul_lt_mul'' la lb
    omega
  obtain ⟨rfl, rfl⟩ := u64_is_zero (u64Ok_ofNat _) ez.erase
  subst hr hh
  refine ⟨rfl, ?_⟩
  rw [u64Nat_ofNat hq]
  unfold RowBudgetSpec.u64MulChecked
  by_cases hs : u64Nat a * u64Nat b < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs]
    split_ifs <;> first | (exfalso; omega) | simp [natV]
  · split_ifs <;> first | (exfalso; omega) | simp [natV]

/-! ## Fields -/

/-- **`StarkVerifier::field_max(a, b)`** on canonical naturals: both are below `2^32` and the
result is `max2Nat a b`. -/
theorem field_max_refines {a b : Nat} (ha : Canon a) (hb : Canon b) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "StarkVerifier::field_max" [natV a, natV b] h r h') :
    h' = h ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ r = natV (max2Nat a b) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨y, x, s, m, cs, elt, hh, hsub, hmul, hadd, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_max».obs ob
  obtain ⟨la, lb, rfl, rfl⟩ := less_than_fields elt.erase
  have va : ((a : F)).val = a := val_natCast ha
  have vb : ((b : F)).val = b := val_natCast hb
  rw [va] at la
  rw [vb] at lb
  simp only [natV] at hsub hadd
  rw [sub_field] at hsub
  cases hsub
  rw [mul_field] at hmul
  cases hmul
  rw [add_field] at hadd
  cases hadd
  refine ⟨hh, la, lb, ?_⟩
  rw [va, vb]
  unfold max2Nat
  by_cases hab : a < b
  · simp [hab, natV]
  · simp [hab, natV]

/-! ## `log_degree_ok` -/

theorem log_degree_arm {ld k : Nat} (hc : Canon ld) (hk : k ≤ 32) {c : F} (hck : c = (k : F))
    {r : SourceValue F} {h h' m : Heap F} {cs : List (Call F)}
    (e : ObsFn W "UInt8::to_field" [natV ld] h (.field c) m cs) (hr : r = .field 1)
    (hh : h' = m) : h' = h ∧ r = natV (if ld ≤ 32 then 1 else 0) := by
  obtain ⟨he, rfl⟩ := u8_to_field e.erase
  subst hck
  have : ld = k := natCast_inj hc (canon_of_lt (by omega)) (Value.field.inj he).symm
  subst this hr hh
  simp [hk, natV]

/-- **`StarkVerifier::log_degree_ok(ld)`** is `ld ≤ 32`. -/
theorem log_degree_ok_refines {ld : Nat} (hc : Canon ld) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::log_degree_ok" [natV ld] h r h') :
    h' = h ∧ r = natV (if ld ≤ 32 then 1 else 0) := by
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::log_degree_ok».obs ob with
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨m, cs, e, hr, hh, -⟩ |
    ⟨v, m, cs, e, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, hr, hh, -⟩
  · exact log_degree_arm hc (k := 0) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 1) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 2) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 3) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 4) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 5) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 6) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 7) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 8) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 9) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 10) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 11) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 12) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 13) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 14) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 15) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 16) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 17) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 18) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 19) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 20) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 21) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 22) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 23) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 24) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 25) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 26) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 27) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 28) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 29) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 30) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 31) (by omega) (by norm_num) e hr hh
  · exact log_degree_arm hc (k := 32) (by omega) (by norm_num) e hr hh
  · obtain ⟨rfl, rfl⟩ := u8_to_field e.erase
    subst hr hh
    have hgt : ¬ ld ≤ 32 := by
      intro hle
      interval_cases ld <;> simp_all [natV]
    simp [hgt, natV]

end Refine.StarkVerifier
