import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBudgetRows
import Ix.Cert.MultiStarkSource.Obs.Sv5Budget

/-! # The row-budget leaf (`Refine.StarkVerifier.BoundsRowBudget`)

`StarkVerifier::assert_unpinned_shards` and `StarkVerifier::assert_row_budget` against the
mirror's `rowBudgetOk`. Under pinning the program's checked `u64` computation is
`RowBudgetSpec.rowBudgetU64Pinned` over the batch's terms (`batch_budget_rows_refines`), which
`RowBudgetSpec.rowBudgetOk_eq_u64` equates with the mirror. Without pinning, a batch of one shard
passes on both sides, and otherwise the program's computation is `unpinnedU64`, which
`unpinnedU64_eq` equates with the mirror's exact form. Every word the program converts with
`UInt64::from_field` is below `2^56` (the key's `u16` counts bound the lookup total and the
longest message), so the conversions are exact. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RowBudgetSpec
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL)

/-! ## Word conversions on naturals -/

theorem val_ofNat_lit (n : Nat) [n.AtLeastTwo] (hn : n < p) : (OfNat.ofNat n : F).val = n := by
  have h : (OfNat.ofNat n : F) = (n : F) := (Nat.cast_ofNat (R := F) (n := n)).symm
  rw [h]
  exact val_natCast hn

theorem from_field_nat {n : Nat} (hn : n < p) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::from_field" [.field (n : F)] h r h') :
    n < 2 ^ 56 ∧ r = u64V (u64BytesOfNat n) ∧ h' = h := by
  obtain ⟨hlt, rfl, rfl⟩ := u64_from_field ev
  rw [val_natCast hn] at hlt ⊢
  exact ⟨hlt, rfl, rfl⟩

theorem from_field_lit (n : Nat) [n.AtLeastTwo] (hn : n < p) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::from_field" [.field (OfNat.ofNat n : F)] h r h') :
    r = u64V (u64BytesOfNat n) ∧ h' = h := by
  obtain ⟨-, rfl, rfl⟩ := u64_from_field ev
  rw [val_ofNat_lit n hn]
  exact ⟨rfl, rfl⟩

theorem checked_add_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {r : SourceValue F}
    {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::checked_add" [u64V (u64BytesOfNat a), u64V (u64BytesOfNat b)]
      h r h') :
    h' = h ∧ r = .tuple [u64V (u64BytesOfNat (u64AddChecked a b).1), natV (u64AddChecked a b).2] := by
  have := checked_add_refines (u64Ok_ofNat a) (u64Ok_ofNat b) ev
  rwa [u64Nat_ofNat ha, u64Nat_ofNat hb] at this

theorem checked_mul_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {r : SourceValue F}
    {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::checked_mul" [u64V (u64BytesOfNat a), u64V (u64BytesOfNat b)]
      h r h') :
    h' = h ∧ r = .tuple [u64V (u64BytesOfNat (u64MulChecked a b).1), natV (u64MulChecked a b).2] := by
  have := checked_mul_refines (u64Ok_ofNat a) (u64Ok_ofNat b) ev
  rwa [u64Nat_ofNat ha, u64Nat_ofNat hb] at this

theorem tuple2_inj {a b c d : SourceValue F} (e : Value.tuple [a, b] = Value.tuple [c, d]) :
    a = c ∧ b = d := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
  exact e

theorem u64_one_V : (Value.tuple [.field 1, .field 0, .field 0, .field 0, .field 0, .field 0,
    .field 0, .field 0] : SourceValue F) = u64V (u64BytesOfNat 1) := by
  simp [u64V, u64BytesOfNat, natV]

theorem u64_zero_V : (Value.tuple [.field 0, .field 0, .field 0, .field 0, .field 0, .field 0,
    .field 0, .field 0] : SourceValue F) = u64V (u64BytesOfNat 0) := by
  simp [u64V, u64BytesOfNat, natV]

/-- A product of `0`/`1` flags that is `1` in the field is `1`. -/
private theorem flag_one' {x : Nat} (hx : x ≤ 1) (e : (natV x : SourceValue F) = .field 1) : x = 1 :=
  natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa using Value.field.inj e)

/-! ## Key facts -/

theorem lookupsTotal_le : ∀ C : SysCircuitList,
    (∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) →
    lookupsTotal C ≤ 2 ^ 16 * (circuitsL C).length
  | .nil, _ => by simp [lookupsTotal]
  | .cons c rest, hl => by
    have h1 := hl c (by simp [circuitsL])
    have h2 := lookupsTotal_le rest (fun c' hm => hl c' (by simp [circuitsL, hm]))
    rw [lookupsTotal_cons, sysLookupListLen_toL]
    simp only [circuitsL, List.length_cons]
    omega

theorem lookupsCountOk_le_one : ∀ C : SysCircuitList, lookupsCountOk C ≤ 1
  | .nil => by simp [lookupsCountOk]
  | .cons c rest => by
    rw [lookupsCountOk]
    split
    · exact lookupsCountOk_le_one rest
    · omega

theorem batchBoundsOk_one {S : SysKey} {H : ShardHeaderList} (h : batchBoundsOk S H = 1) :
    lookupsCountOk S.circuits = 1 ∧ batchRowsOk (circuitRowWeights S.circuits) H 0 = 1 := by
  unfold batchBoundsOk at h
  have hle := lookupsCountOk_le_one S.circuits
  split at h
  · simp at h
  · next hne =>
    split at h
    · simp at h
    · simp only [beq_iff_eq] at hne
      exact ⟨by omega, h⟩

/-! ## Without pinning -/

/-- The rows per circuit at `2^16` shards with `L = 1`, `2^(32 - logBlowup)` for
`logBlowup ∈ 1 ..= 4` (else `0`). -/
def unpinnedRows (lb : Nat) : Nat :=
  if lb == 1 then 2147483648
  else if lb == 2 then 1073741824
  else if lb == 3 then 536870912
  else if lb == 4 then 268435456
  else 0

/-- The mirror's check for a batch of several shards without pinning (`rowBudgetOk`'s last
branch): `128` unique-decoding query bits and the key's lookup rounds within the budget at `2^16`
shards. -/
def unpinnedShardsOk (p : SysParams) (C : SysCircuitList) : Nat :=
  if checkPinningRule p == 0 then 0
  else
    let rows := unpinnedRows p.logBlowup
    if rows == 0 then 0
    else
      let beta := (65536 * (rows * lookupsTotal C + 1) + 131072) * 2
      if beta > shardRoundBudget || beta * messageLenMax C 3 > shardRoundBudget then 0 else 1

theorem rowBudgetOkWithFloor_unpinned (ef : Nat) {S : SysKey} {H : ShardHeaderList}
    (hp : S.params.pinning ≠ 1) (hl : shardHeaderListLen H ≠ 1) :
    rowBudgetOkWithFloor ef S H = unpinnedShardsOk S.params S.circuits := by
  have hp' : (S.params.pinning == 1) = false := by simpa using hp
  have hl' : (shardHeaderListLen H == 1) = false := by simpa using hl
  unfold rowBudgetOkWithFloor unpinnedShardsOk unpinnedRows
  simp only [hp', hl', Bool.false_eq_true, ↓reduceIte]

theorem rowBudgetOk_unpinned {S : SysKey} {H : ShardHeaderList} (hp : S.params.pinning ≠ 1)
    (hl : shardHeaderListLen H ≠ 1) :
    rowBudgetOk S H = unpinnedShardsOk S.params S.circuits :=
  rowBudgetOkWithFloor_unpinned 1 hp hl


/-- The unique-decoding millibits per query of `logBlowup` (`checkPinningRule`). -/
def udOf (lb : Nat) : Nat :=
  if lb == 1 then 415 else if lb == 2 then 678 else if lb == 3 then 830 else 912

theorem natV_add (a b : Nat) :
    evalBinOp .add (natV a : SourceValue F) (natV b) = .ok (natV (a + b)) := by
  simp [natV, add_field]

theorem field_natV (n : Nat) : (Value.field (n : F) : SourceValue F) = natV n := rfl

/-- **`StarkVerifier::assert_unpinned_shards(params, circuits)`** returns `1` and the mirror's
check for several shards without pinning accepts. -/
theorem assert_unpinned_shards_refines {P : SysParams} {C : SysCircuitList}
    {pv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hp : RepSysParams h P pv) (hc : RepSysCircuits h C cv)
    (hnq : P.numQueries < 2 ^ 16) (hqp : P.queryPowBits < 2 ^ 16)
    (hcl : (circuitsL C).length < 2 ^ 16)
    (hlc : ∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) (hla : LookupArgCountsOk C)
    (ob : ObsFn W "StarkVerifier::assert_unpinned_shards" [pv, cv] h r h' cs) :
    r = .field 1 ∧ h' = h ∧ unpinnedShardsOk P C = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, ud, m1, _, _, _, _, _, _, _, lenv, m3, _, rowsv, m4, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpar, seg1, mul1, mul2, add, ltf, hlt1, mlm, seg2, ffr, ltot, fflt, cm1, ca1, ff65, cm2,
    ff131, ca2, ff2, cm3, fflen, cm4, p1, p2, p3, p4, p5, bud1, p6, bud2, p7, hfin, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_unpinned_shards».obs ob
  obtain ⟨hpv, clb, -, -, -, cnq, -, cqp, -⟩ := hp
  rw [hpv] at hpar
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpar
  set lb := P.logBlowup with hlbdef
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) →
      lb = k := fun k hk e =>
    natCast_inj clb (canon_of_lt (by omega)) (Value.field.inj e)
  have s1 : (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ ud = natV (udOf lb) ∧ m1 = h := by
    rcases seg1 with ⟨e, hu, hm, -⟩ | ⟨-, e, hu, hm, -⟩ | ⟨-, -, e, hu, hm, -⟩ |
      ⟨-, -, -, e, hu, hm, -⟩
    · have := arm 1 (by omega) (by simpa using e)
      exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
    · have := arm 2 (by omega) (by simpa using e)
      exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
    · have := arm 3 (by omega) (by simpa using e)
      exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
    · have := arm 4 (by omega) (by simpa using e)
      exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
  obtain ⟨hlb, rfl, rfl⟩ := s1
  have s2 : rowsv = natV (unpinnedRows lb) ∧ m4 = m3 := by
    rcases seg2 with ⟨e, hu, hm, -⟩ | ⟨-, e, hu, hm, -⟩ | ⟨-, -, e, hu, hm, -⟩ |
      ⟨-, -, -, e, hu, hm, -⟩
    · have := arm 1 (by omega) (by simpa using e)
      exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
    · have := arm 2 (by omega) (by simpa using e)
      exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
    · have := arm 3 (by omega) (by simpa using e)
      exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
    · have := arm 4 (by omega) (by simpa using e)
      exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
  obtain ⟨rfl, rfl⟩ := s2
  have hud : udOf lb ≤ 912 := by unfold udOf; split_ifs <;> omega
  have hrows : unpinnedRows lb ≤ 2147483648 ∧ unpinnedRows lb ≠ 0 := by
    unfold unpinnedRows; rcases hlb with e | e | e | e <;> simp [e]
  -- the query-soundness check
  rw [natV_mul] at mul1
  cases mul1
  rw [show (Value.field 1000 : SourceValue F) = natV 1000 by simp [natV], natV_mul] at mul2
  cases mul2
  rw [natV_add] at add
  cases add
  set Q := udOf lb * P.numQueries + 1000 * P.queryPowBits with hQ
  have hQlt : Q < 2 ^ 32 := by
    have := Nat.mul_le_mul hud (Nat.le_of_lt hnq)
    omega
  obtain ⟨-, -, hv, rfl⟩ := less_than_fields ltf.erase
  rw [hlt1, val_ofNat_lit 127999 (by rw [p_eq]; omega),
    val_natCast (by rw [p_eq]; omega)] at hv
  have hQ1 : 127999 < Q := by
    by_contra hn
    simp [hn] at hv
  -- the longest message and the lookup total
  rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at mlm
  obtain ⟨rfl, rfl, hlen⟩ := message_len_max_refines C (by omega) hc hla mlm
  set len := messageLenMax C 3 with hlendef
  obtain ⟨-, rfl, rfl⟩ := from_field_nat (by rw [p_eq]; omega) ffr.erase
  obtain ⟨rfl, rfl⟩ := lookups_total_refines C hc ltot
  have hlt := lookupsTotal_le C hlc
  set LT := lookupsTotal C with hLT
  have hLT32 : LT < 2 ^ 32 := by omega
  obtain ⟨-, rfl, rfl⟩ := from_field_nat (by rw [p_eq]; omega) fflt.erase
  -- the checked products and sums
  obtain ⟨rfl, e1⟩ := checked_mul_nat (by omega) (by omega) cm1.erase
  obtain ⟨rfl, rfl⟩ := tuple2_inj e1
  rw [u64_one_V] at ca1
  obtain ⟨rfl, e2⟩ := checked_add_nat (u64MulChecked_fst_lt _ _) (by omega) ca1.erase
  obtain ⟨rfl, rfl⟩ := tuple2_inj e2
  obtain ⟨rfl, rfl⟩ := from_field_lit 65536 (by rw [p_eq]; omega) ff65.erase
  obtain ⟨rfl, e3⟩ := checked_mul_nat (by omega) (u64AddChecked_fst_lt _ _) cm2.erase
  obtain ⟨rfl, rfl⟩ := tuple2_inj e3
  obtain ⟨rfl, rfl⟩ := from_field_lit 131072 (by rw [p_eq]; omega) ff131.erase
  obtain ⟨rfl, e4⟩ := checked_add_nat (u64MulChecked_fst_lt _ _) (by omega) ca2.erase
  obtain ⟨rfl, rfl⟩ := tuple2_inj e4
  obtain ⟨rfl, rfl⟩ := from_field_lit 2 (by rw [p_eq]; omega) ff2.erase
  obtain ⟨rfl, e5⟩ := checked_mul_nat (u64AddChecked_fst_lt _ _) (by omega) cm3.erase
  obtain ⟨rfl, rfl⟩ := tuple2_inj e5
  unfold natV at fflen
  obtain ⟨-, rfl, rfl⟩ := from_field_nat (by rw [p_eq]; omega) fflen.erase
  obtain ⟨rfl, e6⟩ := checked_mul_nat (u64MulChecked_fst_lt _ _) (by omega) cm4.erase
  obtain ⟨rfl, rfl⟩ := tuple2_inj e6
  obtain ⟨rfl, rfl⟩ := budget_le_refines (u64Ok_ofNat _) bud1.erase
  obtain ⟨rfl, rfl⟩ := budget_le_refines (u64Ok_ofNat _) bud2.erase
  rw [natV_mul] at p1; cases p1
  rw [natV_mul] at p2; cases p2
  rw [natV_mul] at p3; cases p3
  rw [natV_mul] at p4; cases p4
  rw [natV_mul] at p5; cases p5
  rw [natV_mul] at p6; cases p6
  rw [natV_mul] at p7; cases p7
  rw [u64Nat_ofNat (u64MulChecked_fst_lt _ _), u64Nat_ofNat (u64MulChecked_fst_lt _ _)] at hfin
  have hU : unpinnedU64 (unpinnedRows lb) LT len = 1 := by
    refine flag_one' ?_ hfin
    unfold unpinnedU64 unpinnedU64Of
    have hf : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb => by
      have := Nat.mul_le_mul ha hb
      simpa using this
    have hi : ∀ (c : Prop) [Decidable c], (if c then 1 else 0 : Nat) ≤ 1 := fun c _ => by
      split <;> omega
    exact hf _ _ (hf _ _ (hf _ _ (hf _ _ (hf _ _ (hf _ _ (hf _ _ (u64MulChecked_snd_le _ _)
      (u64AddChecked_snd_le _ _)) (u64MulChecked_snd_le _ _)) (u64AddChecked_snd_le _ _))
      (u64MulChecked_snd_le _ _)) (u64MulChecked_snd_le _ _)) (hi _)) (hi _)
  rw [unpinnedU64_eq] at hU
  have hcp : checkPinningRule P = 1 := by
    have hq : ¬ (udOf lb * P.numQueries + 1000 * P.queryPowBits < 128000) := by omega
    unfold udOf at hq
    unfold checkPinningRule
    split
    · rfl
    · simp only [hlbdef] at hq
      dsimp only
      exact ite_eq_right hq
  refine ⟨hr, hh, ?_⟩
  unfold unpinnedShardsOk
  rw [ite_eq_right (by simp [hcp])]
  dsimp only
  rw [ite_eq_right (by simpa using hrows.2)]
  exact hU

/-! ## `assert_row_budget` -/

theorem headersLength_name : «Lists::length<ProofDeserialize::ShardHeader>» =
    (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

/-- **`StarkVerifier::assert_row_budget(sys, headers)`** returns `1` and the mirror's
`rowBudgetOkWithFloor 0` (binary `L = 5` budget) accepts, after `assert_batch_bounds`
(`batchBoundsOk S H = 1`). -/
theorem assert_row_budget_refines {S : SysKey} {H : ShardHeaderList} {sv hv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSys h S sv) (hok : SysOk S)
    (hh : RepHeaders h H hv) (hlen : (headersL H).length < 2 ^ 56)
    (hbb : batchBoundsOk S H = 1)
    (ob : ObsFn W "StarkVerifier::assert_row_budget" [sv, hv] h r h' cs) :
    r = .field 1 ∧ h' = h ∧ rowBudgetOkWithFloor 0 S H = 1 := by
  obtain ⟨pv, tv, cv, ov, iv, hsv, hpv, -, hc, -, -⟩ := hs
  have hp := hpv
  obtain ⟨hpv', clb, -, -, -, cnq, -, cqp, cpin⟩ := hpv
  have hlc1 := (batchBoundsOk_one hbb).1
  have hbr := (batchBoundsOk_one hbb).2
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_row_budget».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsys, len, sub, isz, hr, hh', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsys, len, sub, isz, hne, unp, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _,
      hsys, mlm, bbr, ff196, ca, mul2, fflen, cm, p1, p2, rbl, p3, bl, p4, hfin, hr, hh', -⟩
  · -- no pinning, one shard
    rw [hsv, hpv'] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
    obtain ⟨⟨-, -, -, -, -, -, -, hp0⟩, -, rfl, -, -⟩ := hsys
    have hpin : S.params.pinning = 0 :=
      natCast_inj cpin (canon_of_lt (by omega)) (by simpa using Value.field.inj hp0)
    rw [headersLength_name] at len
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh len
    rw [sub_field] at sub
    cases sub
    obtain ⟨hv, rfl⟩ := fields_is_zero isz.erase
    have h1 : ((headersL H).length : F) = 1 := by
      by_contra hne
      have : ((headersL H).length : F) - 1 ≠ 0 := sub_ne_zero.mpr hne
      simp [this] at hv
    have hn1 : (headersL H).length = 1 :=
      natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa using h1)
    refine ⟨hr, hh', ?_⟩
    unfold rowBudgetOkWithFloor
    simp [hpin, shardHeaderListLen_eq, hn1]
  · -- no pinning, several shards
    rw [hsv, hpv'] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp0⟩, -, rfl, -, -⟩ := hsys
    have hpin : S.params.pinning = 0 :=
      natCast_inj cpin (canon_of_lt (by omega)) (by simpa using Value.field.inj hp0)
    rw [headersLength_name] at len
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh len
    rw [sub_field] at sub
    cases sub
    obtain ⟨rfl, rfl⟩ := fields_is_zero isz.erase
    have hn1 : (headersL H).length ≠ 1 := by
      intro e
      apply hne
      simp [e]
    rw [← hp0, ← hpv'] at unp
    obtain ⟨rfl, rfl, hu⟩ := assert_unpinned_shards_refines hp hc hok.2.2.2.2.1
      hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 hok.lookupCounts hok.lookupArgCounts unp
    refine ⟨rfl, rfl, ?_⟩
    rw [rowBudgetOkWithFloor_unpinned 0 (by omega) (by rw [shardHeaderListLen_eq]; exact hn1)]
    exact hu
  · -- pinning
    rw [hsv, hpv'] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
    obtain ⟨⟨-, -, -, -, -, -, -, hp1⟩, -, rfl, -, -⟩ := hsys
    have hpin : S.params.pinning = 1 :=
      natCast_inj cpin (canon_of_lt (by omega)) (by simpa using Value.field.inj hp1)
    rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at mlm
    obtain ⟨rfl, rfl, hlenm⟩ := message_len_max_refines S.circuits (by omega) hc
      hok.lookupArgCounts mlm
    rw [u64_zero_V] at bbr
    obtain ⟨rfl, hb⟩ := batch_budget_rows_refines H hc hh (u64Ok_ofNat 0) (u64Ok_ofNat 0) hlc1
      hbr bbr
    rw [u64Nat_ofNat (by omega)] at hb
    simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    obtain ⟨f1, f2, f3⟩ := u64BudgetFold_lt (batchBudgetTerms S.circuits H) 0 0 (by omega)
      (by omega)
    obtain ⟨rfl, rfl⟩ := from_field_lit 196608 (by rw [p_eq]; omega) ff196.erase
    obtain ⟨rfl, e1⟩ := checked_add_nat f2 (by omega) ca.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e1
    rw [show (Value.field 2 : SourceValue F) = natV 2 by simp [natV], natV_mul] at mul2
    cases mul2
    unfold natV at fflen
    obtain ⟨-, rfl, rfl⟩ := from_field_nat (by rw [p_eq]; omega) fflen.erase
    obtain ⟨rfl, e2⟩ := checked_mul_nat (u64AddChecked_fst_lt _ _) (by omega) cm.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e2
    obtain ⟨rfl, rfl⟩ := rows_budget_le_refines (u64Ok_ofNat _) rbl.erase
    obtain ⟨rfl, rfl⟩ := budget_le_refines (u64Ok_ofNat _) bl.erase
    rw [natV_mul] at p1; cases p1
    rw [natV_mul] at p2; cases p2
    rw [natV_mul] at p3; cases p3
    rw [natV_mul] at p4; cases p4
    rw [u64Nat_ofNat f1, u64Nat_ofNat (u64MulChecked_fst_lt _ _)] at hfin
    refine ⟨hr, hh', ?_⟩
    rw [rowBudgetOkWithFloor_0_eq_u64 S H hpin]
    refine flag_one' ?_ hfin
    have hf : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb => by
      have := Nat.mul_le_mul ha hb
      simpa using this
    have hi : ∀ (c : Prop) [Decidable c], (if c then 1 else 0 : Nat) ≤ 1 := fun c _ => by
      split <;> omega
    exact hf _ _ (hf _ _ (hf _ _ (hf _ _ f3 (u64AddChecked_snd_le _ _))
      (u64MulChecked_snd_le _ _)) (hi _)) (hi _)

/-- **The row-budget leaf** (`RowBudgetLeaf`). -/
theorem rowBudgetLeaf : RowBudgetLeaf := by
  intro S H sv hv r h h' cs hs hok hh hwf hbb ob _
  exact ⟨ob.heap_extends, fun _ => (assert_row_budget_refines hs hok hh hwf.1 hbb ob).2.2⟩

/-- info: 'Refine.StarkVerifier.rowBudgetLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowBudgetLeaf

end Refine.StarkVerifier
