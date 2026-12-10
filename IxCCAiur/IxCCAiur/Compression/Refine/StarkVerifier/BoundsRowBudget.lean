import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBudgetRows
import Ix.Cert.MultiStarkSource.Obs.Sv5Budget

/-! # The row-budget leaf (`Refine.StarkVerifier.BoundsRowBudget`)

`StarkVerifier::assert_unpinned_shards` and `StarkVerifier::assert_row_budget` against the
mirror's `rowBudgetOkWithFloor 0` (Vector C claim-count and claim-length accounting). Under pinning
the program's checked `u64` computation is `RowBudgetSpec.rowBudgetU64Pinned` over the batch's
terms (`batch_budget_rows_refines`), which `RowBudgetSpec.rowBudgetOkWithFloor_0_eq_u64` equates
with the mirror. Without pinning, the program first runs `RowBudgetSpec.rowBudgetU64UnpinnedBase`
(equated with exact `Nat` arithmetic by `RowBudgetSpec.rowBudgetU64UnpinnedBase_eq`), then passes
on a single shard and otherwise runs `assert_unpinned_shards` (`unpinnedU64`, equated with the
mirror's exact form by `unpinnedU64_eq`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RowBudgetSpec
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL countBound)

/-! ## Word conversions on naturals -/

theorem val_ofNat_lit (n : Nat) [n.AtLeastTwo] (hn : n < p) : (OfNat.ofNat n : F).val = n := by
  have h : (OfNat.ofNat n : F) = (n : F) := (Nat.cast_ofNat (R := F) (n := n)).symm
  rw [h]
  exact val_natCast hn

theorem gl_to_bytes_nat {n : Nat} (hn : n < p) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_to_bytes" [.field (n : F)] h r h') :
    h' = h ∧ r = u64V (u64BytesOfNat n) := by
  obtain ⟨rfl, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines ev
  rw [val_natCast hn]
  exact ⟨rfl, rfl⟩

theorem gl_to_bytes_lit (n : Nat) [n.AtLeastTwo] (hn : n < p) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_to_bytes" [.field (OfNat.ofNat n : F)] h r h') :
    h' = h ∧ r = u64V (u64BytesOfNat n) := by
  obtain ⟨rfl, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines ev
  rw [val_ofNat_lit n hn]
  exact ⟨rfl, rfl⟩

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

private theorem bit_mul_le {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  have := Nat.mul_le_mul ha hb; simpa using this

private theorem ite_bit_le (c : Prop) [Decidable c] : (if c then 1 else 0 : Nat) ≤ 1 := by
  split <;> omega

private theorem mul_eq_one_split {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all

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
shards, with Vector C `totalClaims` and `maxClaimLen` accounting. -/
def unpinnedShardsOk (p : SysParams) (C : SysCircuitList) (totalClaims maxClaimLen : Nat) : Nat :=
  if checkPinningRule p == 0 then 0
  else
    let rows := unpinnedRows p.logBlowup
    if rows == 0 then 0
    else
      let len := messageLenMax C 3
      let effLen := if len < maxClaimLen then maxClaimLen else len
      let claimsBound := if totalClaims < 65536 then 65536 else totalClaims
      let fixedItems := claimsBound + 131072
      let beta := (65536 * (rows * lookupsTotal C) + fixedItems) * 2
      if beta > shardRoundBudget || beta * effLen > shardRoundBudget then 0 else 1

theorem unpinnedShardsOk_effLen (p : SysParams) (C : SysCircuitList) (tc mcl : Nat) :
    let len := messageLenMax C 3
    let effLen := if len < mcl then mcl else len
    unpinnedShardsOk p C tc effLen = unpinnedShardsOk p C tc mcl := by
  unfold unpinnedShardsOk
  dsimp +zetaHave only
  have he : (if messageLenMax C 3 < (if messageLenMax C 3 < mcl then mcl else messageLenMax C 3)
      then (if messageLenMax C 3 < mcl then mcl else messageLenMax C 3)
      else messageLenMax C 3) =
      (if messageLenMax C 3 < mcl then mcl else messageLenMax C 3) := by
    by_cases hlt : messageLenMax C 3 < mcl <;> simp [hlt]
  simp only [he]

theorem rowBudgetOkWithFloor_unpinned (ef : Nat) {S : SysKey} {H : ShardHeaderList}
    (hp : S.params.pinning ≠ 1)
    (hbase :
      let cs := headersClaimsStats H 0 3
      let len := messageLenMax S.circuits 3
      let effLen := if len < cs.snd then cs.snd else len
      let fixedItems := (if cs.fst < 65536 then 65536 else cs.fst) + 131072
      let beta0 := ((batchBudgetRows S.circuits H).snd + fixedItems) * 2
      (beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget) = false)
    (hl : shardHeaderListLen H ≠ 1) :
    rowBudgetOkWithFloor ef S H =
      unpinnedShardsOk S.params S.circuits (headersClaimsStats H 0 3).fst
        (headersClaimsStats H 0 3).snd := by
  have hp' : (S.params.pinning == 1) = false := by simpa using hp
  have hl' : (shardHeaderListLen H == 1) = false := by simpa using hl
  unfold rowBudgetOkWithFloor unpinnedShardsOk unpinnedRows
  dsimp +zetaHave only at hbase ⊢
  simp only [hp', hl', hbase, Bool.false_eq_true, ↓reduceIte]

theorem rowBudgetOk_unpinned {S : SysKey} {H : ShardHeaderList} (hp : S.params.pinning ≠ 1)
    (hbase :
      let cs := headersClaimsStats H 0 3
      let len := messageLenMax S.circuits 3
      let effLen := if len < cs.snd then cs.snd else len
      let fixedItems := (if cs.fst < 65536 then 65536 else cs.fst) + 131072
      let beta0 := ((batchBudgetRows S.circuits H).snd + fixedItems) * 2
      (beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget) = false)
    (hl : shardHeaderListLen H ≠ 1) :
    rowBudgetOk S H =
      unpinnedShardsOk S.params S.circuits (headersClaimsStats H 0 3).fst
        (headersClaimsStats H 0 3).snd :=
  rowBudgetOkWithFloor_unpinned 1 hp hbase hl

/-- The unique-decoding millibits per query of `logBlowup` (`checkPinningRule`). -/
def udOf (lb : Nat) : Nat :=
  if lb == 1 then 415 else if lb == 2 then 678 else if lb == 3 then 830 else 912

theorem natV_add (a b : Nat) :
    evalBinOp .add (natV a : SourceValue F) (natV b) = .ok (natV (a + b)) := by
  simp [natV, add_field]

theorem field_natV (n : Nat) : (Value.field (n : F) : SourceValue F) = natV n := rfl

/-- **`StarkVerifier::assert_unpinned_shards(params, circuits, total_claims, max_claim_len)`**
returns `1` and the mirror's check for several shards without pinning accepts. -/
theorem assert_unpinned_shards_refines {P : SysParams} {C : SysCircuitList}
    {totalClaims maxClaimLen : Nat} {pv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hp : RepSysParams h P pv) (hc : RepSysCircuits h C cv)
    (hnq : P.numQueries < 2 ^ 16) (hqp : P.queryPowBits < 2 ^ 16)
    (hcl : (circuitsL C).length < 2 ^ 16)
    (hlc : ∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) (hla : LookupArgCountsOk C)
    (htc : totalClaims < 2 ^ 64) (hmcl : maxClaimLen < 2 ^ 32)
    (ob : ObsFn W "StarkVerifier::assert_unpinned_shards"
      [pv, cv, u64V (u64BytesOfNat totalClaims), natV maxClaimLen] h r h' cs) :
    r = .field 1 ∧ h' = h ∧ unpinnedShardsOk P C totalClaims maxClaimLen = 1 := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_unpinned_shards».obs ob with
  | run =>
    rename_i hpar seg1 mul1 mul2 add ltf hlt1 mlm fm seg2 gtr ltot gtlt cm1 gt65a cm2
      gt65b umax gt131 ca1 ca2 gt2 cm3 gtlen cm4 p1 p2 p3 p4 p5 bud1 p6 bud2 p7 hfin hr hh _
    obtain ⟨hpv, clb, -, -, -, cnq, -, cqp, -⟩ := hp
    rw [hpv] at hpar
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpar
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpar
    set lb := P.logBlowup with hlbdef
    have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) →
        lb = k := fun k hk e =>
      natCast_inj clb (canon_of_lt (by omega)) (Value.field.inj e)
    have hSeg1 : ∀ {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 m0 ud m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_unpinned_shards».Seg_bkcbjuvi
          (natV lb) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 m0 ud m1 cs1 →
        (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ ud = natV (udOf lb) ∧ m1 = m0 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sg
      cases sg with
      | n1 => rename_i e hu hm _; have := arm 1 (by omega) (by simpa using e)
              exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
      | n2 => rename_i _ e hu hm _; have := arm 2 (by omega) (by simpa using e)
              exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
      | n3 => rename_i _ _ e hu hm _; have := arm 3 (by omega) (by simpa using e)
              exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
      | n4 => rename_i _ _ _ e hu hm _; have := arm 4 (by omega) (by simpa using e)
              exact ⟨by omega, by simp [hu, this, udOf, natV], hm⟩
    obtain ⟨hlb, rfl, rfl⟩ := hSeg1 seg1
    have hud : udOf lb ≤ 912 := by unfold udOf; split_ifs <;> omega
    have hrows : unpinnedRows lb ≤ 2147483648 ∧ unpinnedRows lb ≠ 0 := by
      unfold unpinnedRows; rcases hlb with e | e | e | e <;> simp [e]
    -- query-soundness check
    rw [natV_mul] at mul1; cases mul1
    rw [show (Value.field 1000 : SourceValue F) = natV 1000 by simp [natV], natV_mul] at mul2
    cases mul2
    rw [natV_add] at add; cases add
    set Q := udOf lb * P.numQueries + 1000 * P.queryPowBits with hQ
    have hQlt : Q < 2 ^ 32 := by
      have := Nat.mul_le_mul hud (Nat.le_of_lt hnq); omega
    obtain ⟨-, -, hv, rfl⟩ := less_than_fields ltf.erase
    rw [hlt1, val_ofNat_lit 127999 (by rw [p_eq]; omega),
      val_natCast (by rw [p_eq]; omega)] at hv
    have hQ1 : 127999 < Q := by by_contra hn; simp [hn] at hv
    -- longest message / claim length
    rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at mlm
    obtain ⟨rfl, rfl, hlen⟩ := message_len_max_refines C (by omega) hc hla mlm
    obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
      (canon_of_lt (by omega)) fm.erase
    set effLen := max2Nat (messageLenMax C 3) maxClaimLen with heffDef
    have heffLt : effLen < 2 ^ 32 := by unfold effLen max2Nat; split_ifs <;> omega
    have hSeg2 : ∀ {a0 a1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 m0 rsv m4 cs2},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_unpinned_shards».Seg_qjnwsnii
          a0 a1 (natV lb) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 m0 rsv m4 cs2 →
        rsv = natV (unpinnedRows lb) ∧ m4 = m0 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sg
      cases sg with
      | n1 => rename_i e hu hm _; have := arm 1 (by omega) (by simpa using e)
              exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
      | n2 => rename_i _ e hu hm _; have := arm 2 (by omega) (by simpa using e)
              exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
      | n3 => rename_i _ _ e hu hm _; have := arm 3 (by omega) (by simpa using e)
              exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
      | n4 => rename_i _ _ _ e hu hm _; have := arm 4 (by omega) (by simpa using e)
              exact ⟨by simp [hu, this, unpinnedRows, natV], hm⟩
    obtain ⟨rfl, rfl⟩ := hSeg2 seg2
    -- rows * lookups_total
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_nat (by rw [p_eq]; omega) gtr.erase
    obtain ⟨rfl, rfl⟩ := lookups_total_refines C hc ltot
    have hlt := lookupsTotal_le C hlc
    set LT := lookupsTotal C with hLT
    have hLT32 : LT < 2 ^ 32 := by omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_nat (by rw [p_eq]; omega) gtlt.erase
    obtain ⟨rfl, e1⟩ := checked_mul_nat (by omega) (by omega) cm1.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e1
    -- 65536 * per_shard
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 65536 (by rw [p_eq]; omega) gt65a.erase
    obtain ⟨rfl, e2⟩ := checked_mul_nat (by omega) (u64MulChecked_fst_lt _ _) cm2.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e2
    -- max(total_claims, 65536) + 131072
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 65536 (by rw [p_eq]; omega) gt65b.erase
    obtain ⟨rfl, rfl⟩ := u64_max_nat htc (by omega) umax
    have hcbLt : (if totalClaims < 65536 then 65536 else totalClaims) < 2 ^ 64 := by
      split <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 131072 (by rw [p_eq]; omega) gt131.erase
    obtain ⟨rfl, e3⟩ := checked_add_nat hcbLt (by omega) ca1.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e3
    -- shard_items + fixed_items
    obtain ⟨rfl, e4⟩ := checked_add_nat (u64MulChecked_fst_lt _ _) (u64AddChecked_fst_lt _ _) ca2.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e4
    -- beta = items * 2, gamma = beta * effLen
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 2 (by rw [p_eq]; omega) gt2.erase
    obtain ⟨rfl, e5⟩ := checked_mul_nat (u64AddChecked_fst_lt _ _) (by omega) cm3.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj e5
    unfold natV at gtlen
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_nat (by rw [p_eq]; omega) gtlen.erase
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
    have hU : unpinnedU64 (unpinnedRows lb) LT totalClaims effLen = 1 := by
      refine flag_one' ?_ hfin
      unfold unpinnedU64 unpinnedU64Of
      exact bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le
        (bit_mul_le (u64MulChecked_snd_le _ _) (u64AddChecked_snd_le _ _))
        (u64MulChecked_snd_le _ _)) (u64AddChecked_snd_le _ _))
        (u64MulChecked_snd_le _ _)) (u64MulChecked_snd_le _ _)) (ite_bit_le _)) (ite_bit_le _)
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
    simpa [effLen, max2Nat] using hU

/-! ## `assert_row_budget` -/

theorem headersLength_name : «Lists::length<ProofDeserialize::ShardHeader>» =
    (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

/-- Extracting the exact `Nat` consequences of `rowBudgetU64UnpinnedBase = 1`:
`totalClaims < 2 ^ 64`, the row sum is `< 2 ^ 64`, and both `beta0` and `beta0 * effLen` fit in
`shardRoundBudget`. -/
theorem rowBudgetU64UnpinnedBase_one_spec {totalClaims effLen : Nat} {terms : List (Nat × Nat)}
    (h1 : rowBudgetU64UnpinnedBase totalClaims effLen terms = 1) :
    totalClaims < 2 ^ 64 ∧ (terms.map Prod.fst).sum < 2 ^ 64 ∧
      let claimsBound := if totalClaims < 65536 then 65536 else totalClaims
      let fixedItems := claimsBound + 131072
      let beta0 := ((terms.map Prod.snd).sum + fixedItems) * 2
      (beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget) = false := by
  have h1' := h1
  unfold rowBudgetU64UnpinnedBase at h1'
  dsimp +zetaHave only at h1'
  obtain ⟨h1a, -⟩ := mul_eq_one_split h1'
  obtain ⟨h1b, -⟩ := mul_eq_one_split h1a
  obtain ⟨h1c, -⟩ := mul_eq_one_split h1b
  obtain ⟨h1d, -⟩ := mul_eq_one_split h1c
  obtain ⟨h1e, -⟩ := mul_eq_one_split h1d
  obtain ⟨h1f, hfOk⟩ := mul_eq_one_split h1e
  obtain ⟨hokC, -⟩ := mul_eq_one_split h1f
  have htc : totalClaims < 2 ^ 64 := by
    by_contra hge; simp only [hge, ↓reduceIte] at hokC; cases hokC
  obtain ⟨hspec, -⟩ := u64BudgetFold_spec terms 0 0 (by decide) (by decide)
  rw [hspec] at hfOk
  have hS1 : (terms.map Prod.fst).sum < 2 ^ 64 := by
    by_contra hge; simp only [Nat.zero_add, hge, false_and, ↓reduceIte] at hfOk; cases hfOk
  rw [rowBudgetU64UnpinnedBase_eq totalClaims effLen terms hS1] at h1
  refine ⟨htc, hS1, ?_⟩
  dsimp +zetaHave only at h1 ⊢
  by_contra htrue
  have ht : (((terms.map Prod.snd).sum + ((if totalClaims < 65536 then 65536 else totalClaims) + 131072)) * 2 > shardRoundBudget ||
      ((terms.map Prod.snd).sum + ((if totalClaims < 65536 then 65536 else totalClaims) + 131072)) * 2 * effLen > shardRoundBudget) = true := by
    cases h : (((terms.map Prod.snd).sum + ((if totalClaims < 65536 then 65536 else totalClaims) + 131072)) * 2 > shardRoundBudget ||
      ((terms.map Prod.snd).sum + ((if totalClaims < 65536 then 65536 else totalClaims) + 131072)) * 2 * effLen > shardRoundBudget)
    · exact absurd h htrue
    · rfl
  simp [ht] at h1

/-- **`StarkVerifier::assert_row_budget(sys, headers)`** returns `1` and the mirror's
`rowBudgetOkWithFloor 0` (binary `L = 5` budget + Vector C claim accounting) accepts, after
`assert_batch_bounds` (`batchBoundsOk S H = 1`). -/
theorem assert_row_budget_refines {S : SysKey} {H : ShardHeaderList} {sv hv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSys h S sv) (hok : SysOk S)
    (hh : RepHeaders h H hv) (hlen : (headersL H).length < 2 ^ 56)
    (hcl : ∀ hd ∈ headersL H, ∀ c ∈ hd.claims.toL, c.toL.length < p)
    (hbb : batchBoundsOk S H = 1)
    (ob : ObsFn W "StarkVerifier::assert_row_budget" [sv, hv] h r h' cs) :
    r = .field 1 ∧ h' = h ∧ rowBudgetOkWithFloor 0 S H = 1 := by
  obtain ⟨pv, tv, cv, ov, iv, hsv, hpv, -, hc, -, -⟩ := hs
  have hp := hpv
  obtain ⟨hpv', clb, -, -, -, cnq, -, cqp, cpin⟩ := hpv
  have hlc1 := (batchBoundsOk_one hbb).1
  have hbr := (batchBoundsOk_one hbb).2
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_row_budget».obs ob with
  | n0_n1 =>
    rename_i hsys ehcs mlm fm gt65 umax gt131 cafi bbr caa gt2 cmb1 gteff cmb2
      p1 p2 p3 p4 p5 bud1 p6 bud2 p7 hfin len sub isz hr hh' _
    rw [hsv, hpv'] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
    obtain ⟨⟨-, -, -, -, -, -, -, hp0⟩, -, rfl, -, -⟩ := hsys
    have hpin : S.params.pinning = 0 :=
      natCast_inj cpin (canon_of_lt (by omega)) (by simpa using Value.field.inj hp0)
    rw [u64_zero_V, show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at ehcs
    obtain ⟨rfl, hcsMl, hhcs⟩ := headers_claims_stats_refines H (by omega) (by omega) hh hcl ehcs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hhcs
    obtain ⟨rfl, rfl, rfl⟩ := hhcs
    set cs0 := headersClaimsStats H 0 3
    rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at mlm
    obtain ⟨rfl, rfl, hlenm⟩ := message_len_max_refines S.circuits (by omega) hc
      hok.lookupArgCounts mlm
    obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
      (canon_of_lt (by omega)) fm.erase
    set effLen := max2Nat (messageLenMax S.circuits 3) cs0.snd
    have heffLt : effLen < 2 ^ 32 := by unfold effLen max2Nat; split_ifs <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 65536 (by rw [p_eq]; omega) gt65.erase
    have htcMod : cs0.fst % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    obtain ⟨rfl, rfl⟩ := u64_max_nat htcMod (by omega) umax
    have hcbLt : (if cs0.fst % 2 ^ 64 < 65536 then 65536 else cs0.fst % 2 ^ 64) < 2 ^ 64 := by
      split <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 131072 (by rw [p_eq]; omega) gt131.erase
    obtain ⟨rfl, efi⟩ := checked_add_nat hcbLt (by omega) cafi.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj efi
    rw [u64_zero_V] at bbr
    obtain ⟨rfl, hb⟩ := batch_budget_rows_refines H hc hh (u64Ok_ofNat 0) (u64Ok_ofNat 0) hlc1
      hbr bbr
    rw [u64Nat_ofNat (by omega)] at hb
    simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    obtain ⟨f1, f2, f3⟩ := u64BudgetFold_lt (batchBudgetTerms S.circuits H) 0 0 (by omega) (by omega)
    obtain ⟨rfl, ea⟩ := checked_add_nat f2 (u64AddChecked_fst_lt _ _) caa.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj ea
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 2 (by rw [p_eq]; omega) gt2.erase
    obtain ⟨rfl, eb1⟩ := checked_mul_nat (u64AddChecked_fst_lt _ _) (by omega) cmb1.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj eb1
    unfold natV at gteff
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_nat (by rw [p_eq]; omega) gteff.erase
    obtain ⟨rfl, eb2⟩ := checked_mul_nat (u64MulChecked_fst_lt _ _) (by omega) cmb2.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj eb2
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
    have hBase1 : rowBudgetU64UnpinnedBase cs0.fst effLen (batchBudgetTerms S.circuits H) = 1 := by
      refine flag_one' ?_ hfin
      unfold rowBudgetU64UnpinnedBase
      exact bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le
        (bit_mul_le (ite_bit_le _) (u64AddChecked_snd_le _ _)) f3)
        (u64AddChecked_snd_le _ _)) (u64MulChecked_snd_le _ _))
        (u64MulChecked_snd_le _ _)) (ite_bit_le _)) (ite_bit_le _)
    obtain ⟨-, -, hbase⟩ := rowBudgetU64UnpinnedBase_one_spec hBase1
    rw [headersLength_name] at len
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh len
    rw [sub_field] at sub; cases sub
    obtain ⟨hv', rfl⟩ := fields_is_zero isz.erase
    have h1 : ((headersL H).length : F) = 1 := by
      by_contra hne
      have : ((headersL H).length : F) - 1 ≠ 0 := sub_ne_zero.mpr hne
      simp [this] at hv'
    have hn1 : (headersL H).length = 1 :=
      natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa using h1)
    refine ⟨hr, hh', ?_⟩
    unfold rowBudgetOkWithFloor
    rw [batchBudgetRows_eq]
    dsimp +zetaHave only at hbase ⊢
    simp only [hpin, shardHeaderListLen_eq, hn1, Nat.reduceBEq, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    have hbase' : ((((batchBudgetTerms S.circuits H).map Prod.snd).sum +
        ((if cs0.fst < 65536 then 65536 else cs0.fst) + 131072)) * 2 > shardRoundBudget ||
        (((batchBudgetTerms S.circuits H).map Prod.snd).sum +
        ((if cs0.fst < 65536 then 65536 else cs0.fst) + 131072)) * 2 *
        (if messageLenMax S.circuits 3 < cs0.snd then cs0.snd else messageLenMax S.circuits 3) >
        shardRoundBudget) = false := by
      simpa [effLen, max2Nat] using hbase
    simp only [cs0, hbase', Bool.false_eq_true, ↓reduceIte]
  | n0_other =>
    rename_i hsys ehcs mlm fm gt65 umax gt131 cafi bbr caa gt2 cmb1 gteff cmb2
      p1 p2 p3 p4 p5 bud1 p6 bud2 p7 hfin len sub isz hne unp _
    rw [hsv, hpv'] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp0⟩, -, rfl, -, -⟩ := hsys
    have hpin : S.params.pinning = 0 :=
      natCast_inj cpin (canon_of_lt (by omega)) (by simpa using Value.field.inj hp0)
    rw [u64_zero_V, show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at ehcs
    obtain ⟨rfl, hcsMl, hhcs⟩ := headers_claims_stats_refines H (by omega) (by omega) hh hcl ehcs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hhcs
    obtain ⟨rfl, rfl, rfl⟩ := hhcs
    set cs0 := headersClaimsStats H 0 3
    rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at mlm
    obtain ⟨rfl, rfl, hlenm⟩ := message_len_max_refines S.circuits (by omega) hc
      hok.lookupArgCounts mlm
    obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
      (canon_of_lt (by omega)) fm.erase
    set effLen := max2Nat (messageLenMax S.circuits 3) cs0.snd
    have heffLt : effLen < 2 ^ 32 := by unfold effLen max2Nat; split_ifs <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 65536 (by rw [p_eq]; omega) gt65.erase
    have htcMod : cs0.fst % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    obtain ⟨rfl, rfl⟩ := u64_max_nat htcMod (by omega) umax
    have hcbLt : (if cs0.fst % 2 ^ 64 < 65536 then 65536 else cs0.fst % 2 ^ 64) < 2 ^ 64 := by
      split <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 131072 (by rw [p_eq]; omega) gt131.erase
    obtain ⟨rfl, efi⟩ := checked_add_nat hcbLt (by omega) cafi.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj efi
    rw [u64_zero_V] at bbr
    obtain ⟨rfl, hb⟩ := batch_budget_rows_refines H hc hh (u64Ok_ofNat 0) (u64Ok_ofNat 0) hlc1
      hbr bbr
    rw [u64Nat_ofNat (by omega)] at hb
    simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    obtain ⟨f1, f2, f3⟩ := u64BudgetFold_lt (batchBudgetTerms S.circuits H) 0 0 (by omega) (by omega)
    obtain ⟨rfl, ea⟩ := checked_add_nat f2 (u64AddChecked_fst_lt _ _) caa.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj ea
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 2 (by rw [p_eq]; omega) gt2.erase
    obtain ⟨rfl, eb1⟩ := checked_mul_nat (u64AddChecked_fst_lt _ _) (by omega) cmb1.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj eb1
    unfold natV at gteff
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_nat (by rw [p_eq]; omega) gteff.erase
    obtain ⟨rfl, eb2⟩ := checked_mul_nat (u64MulChecked_fst_lt _ _) (by omega) cmb2.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj eb2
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
    have hBase1 : rowBudgetU64UnpinnedBase cs0.fst effLen (batchBudgetTerms S.circuits H) = 1 := by
      refine flag_one' ?_ hfin
      unfold rowBudgetU64UnpinnedBase
      exact bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le
        (bit_mul_le (ite_bit_le _) (u64AddChecked_snd_le _ _)) f3)
        (u64AddChecked_snd_le _ _)) (u64MulChecked_snd_le _ _))
        (u64MulChecked_snd_le _ _)) (ite_bit_le _)) (ite_bit_le _)
    obtain ⟨htc64, -, hbase⟩ := rowBudgetU64UnpinnedBase_one_spec hBase1
    rw [headersLength_name] at len
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh len
    rw [sub_field] at sub; cases sub
    obtain ⟨rfl, rfl⟩ := fields_is_zero isz.erase
    have hn1 : (headersL H).length ≠ 1 := fun e => hne (by simp [e])
    rw [← hp0, ← hpv', Nat.mod_eq_of_lt htc64] at unp
    obtain ⟨rfl, rfl, hu⟩ := assert_unpinned_shards_refines hp hc hok.2.2.2.2.1
      hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 hok.lookupCounts hok.lookupArgCounts
      htc64 heffLt unp
    refine ⟨rfl, rfl, ?_⟩
    have hbase' :
        let cs := headersClaimsStats H 0 3
        let len := messageLenMax S.circuits 3
        let effLen := if len < cs.snd then cs.snd else len
        let fixedItems := (if cs.fst < 65536 then 65536 else cs.fst) + 131072
        let beta0 := ((batchBudgetRows S.circuits H).snd + fixedItems) * 2
        (beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget) = false := by
      rw [batchBudgetRows_eq]
      simpa [cs0, effLen, max2Nat] using hbase
    rw [rowBudgetOkWithFloor_unpinned 0 (by omega) hbase' (by rw [shardHeaderListLen_eq]; exact hn1)]
    have hu' : unpinnedShardsOk S.params S.circuits cs0.fst
        (if messageLenMax S.circuits 3 < cs0.snd then cs0.snd else messageLenMax S.circuits 3) = 1 := by
      simpa [effLen, max2Nat] using hu
    rw [unpinnedShardsOk_effLen] at hu'
    exact hu'
  | n1 =>
    rename_i hsys ehcs mlm fm gt65 umax gt131 cafi bbr caa gt2 cmb1 gteff cmb2
      p1 p2 p3 p4 p5 rbl p6 bud1 p7 bud2 p8 hfin hr hh' _
    rw [hsv, hpv'] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
    obtain ⟨⟨-, -, -, -, -, -, -, hp1⟩, -, rfl, -, -⟩ := hsys
    have hpin : S.params.pinning = 1 :=
      natCast_inj cpin (canon_of_lt (by omega)) (by simpa using Value.field.inj hp1)
    rw [u64_zero_V, show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at ehcs
    obtain ⟨rfl, hcsMl, hhcs⟩ := headers_claims_stats_refines H (by omega) (by omega) hh hcl ehcs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hhcs
    obtain ⟨rfl, rfl, rfl⟩ := hhcs
    set cs0 := headersClaimsStats H 0 3
    rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at mlm
    obtain ⟨rfl, rfl, hlenm⟩ := message_len_max_refines S.circuits (by omega) hc
      hok.lookupArgCounts mlm
    obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
      (canon_of_lt (by omega)) fm.erase
    set effLen := max2Nat (messageLenMax S.circuits 3) cs0.snd
    have heffLt : effLen < 2 ^ 32 := by unfold effLen max2Nat; split_ifs <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 65536 (by rw [p_eq]; omega) gt65.erase
    have htcMod : cs0.fst % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    obtain ⟨rfl, rfl⟩ := u64_max_nat htcMod (by omega) umax
    have hcbLt : (if cs0.fst % 2 ^ 64 < 65536 then 65536 else cs0.fst % 2 ^ 64) < 2 ^ 64 := by
      split <;> omega
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 131072 (by rw [p_eq]; omega) gt131.erase
    obtain ⟨rfl, efi⟩ := checked_add_nat hcbLt (by omega) cafi.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj efi
    rw [u64_zero_V] at bbr
    obtain ⟨rfl, hb⟩ := batch_budget_rows_refines H hc hh (u64Ok_ofNat 0) (u64Ok_ofNat 0) hlc1
      hbr bbr
    rw [u64Nat_ofNat (by omega)] at hb
    simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    obtain ⟨f1, f2, f3⟩ := u64BudgetFold_lt (batchBudgetTerms S.circuits H) 0 0 (by omega) (by omega)
    obtain ⟨rfl, ea⟩ := checked_add_nat f2 (u64AddChecked_fst_lt _ _) caa.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj ea
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_lit 2 (by rw [p_eq]; omega) gt2.erase
    obtain ⟨rfl, eb1⟩ := checked_mul_nat (u64AddChecked_fst_lt _ _) (by omega) cmb1.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj eb1
    unfold natV at gteff
    obtain ⟨rfl, rfl⟩ := gl_to_bytes_nat (by rw [p_eq]; omega) gteff.erase
    obtain ⟨rfl, eb2⟩ := checked_mul_nat (u64MulChecked_fst_lt _ _) (by omega) cmb2.erase
    obtain ⟨rfl, rfl⟩ := tuple2_inj eb2
    obtain ⟨rfl, rfl⟩ := rows_budget_le_refines (u64Ok_ofNat _) rbl.erase
    obtain ⟨rfl, rfl⟩ := budget_le_refines (u64Ok_ofNat _) bud1.erase
    obtain ⟨rfl, rfl⟩ := budget_le_refines (u64Ok_ofNat _) bud2.erase
    rw [natV_mul] at p1; cases p1
    rw [natV_mul] at p2; cases p2
    rw [natV_mul] at p3; cases p3
    rw [natV_mul] at p4; cases p4
    rw [natV_mul] at p5; cases p5
    rw [natV_mul] at p6; cases p6
    rw [natV_mul] at p7; cases p7
    rw [natV_mul] at p8; cases p8
    rw [u64Nat_ofNat f1, u64Nat_ofNat (u64MulChecked_fst_lt _ _),
      u64Nat_ofNat (u64MulChecked_fst_lt _ _)] at hfin
    refine ⟨hr, hh', ?_⟩
    rw [rowBudgetOkWithFloor_0_eq_u64 S H hpin]
    have hP1 : rowBudgetU64Pinned cs0.fst effLen (batchBudgetTerms S.circuits H) = 1 := by
      refine flag_one' ?_ hfin
      unfold rowBudgetU64Pinned
      exact bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le
        (bit_mul_le (bit_mul_le (ite_bit_le _) (u64AddChecked_snd_le _ _)) f3)
        (u64AddChecked_snd_le _ _)) (u64MulChecked_snd_le _ _))
        (u64MulChecked_snd_le _ _)) (ite_bit_le _)) (ite_bit_le _)) (ite_bit_le _)
    simpa [cs0, effLen, max2Nat] using hP1

/-- **The row-budget leaf** (`RowBudgetLeaf`). -/
theorem rowBudgetLeaf : RowBudgetLeaf := by
  intro S H sv hv r h h' cs hs hok hh hwf hbb ob _
  have hcl : ∀ hd ∈ headersL H, ∀ c ∈ hd.claims.toL, c.toL.length < p := by
    intro hd hm c hc
    have hlt := ((hwf.2 hd hm).2.2.2.1.2 c hc).1
    rw [p_eq]; unfold countBound at hlt; omega
  exact ⟨ob.heap_extends, fun _ => (assert_row_budget_refines hs hok hh hwf.1 hcl hbb ob).2.2⟩

/-- info: 'Refine.StarkVerifier.rowBudgetLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowBudgetLeaf

end Refine.StarkVerifier
