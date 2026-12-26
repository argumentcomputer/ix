import IxCCAiur.Compression.Refine.Aggr.FixedBudgetPaths

/-! # Integer row budget of the fixed verifier

Compare the metadata in the loaded program with the decoded system,
then follow the checked word arithmetic of the shard and batch loops.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedBudget

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier RowBudgetSpec
open FixedDispatch (matchesFunction lookup_of_match)
open Refine.ProofDes (headersL)

/-- Compare the lookup count read from column six with the corresponding
circuit of the decoded system, in execution order. -/
def countCheck (tbl : FlatIxvmTables) : Nat → SysCircuitList → Bool
  | _, .nil => true
  | i, .cons c rest =>
    match tbl.circuits[i]? with
    | none => false
    | some row => row.getD 6 0 == sysLookupListLen c.lookups && countCheck tbl (i+1) rest

theorem counts {s : Source F} {tbl : FlatIxvmTables} (maps : FixedMaps.check s tbl = true)
    (C : SysCircuitList) {i : Nat} (ok : countCheck tbl i C = true) : Counts s i C := by
  induction C generalizing i with
  | nil => exact trivial
  | cons c rest ih =>
    rw [countCheck] at ok
    split at ok
    · contradiction
    next row hi =>
      obtain ⟨eq, tail⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨?_, ih tail⟩
      intro h t out v cs ob pr
      have bound := lt_trans (Array.getElem?_eq_some_iff.mp hi).choose (FixedMaps.count maps)
      have size := (FixedMaps.bounds maps hi).1
      simp only [FixedMaps.check, Bool.and_eq_true] at maps
      obtain ⟨rfl, row', hi', hv⟩ := FixedMaps.read maps.1.1.2 bound ob
      rw [hi] at hi'
      cases hi'
      have six : 6 < row.size := by omega
      rw [hv] at pr
      simp [FixedMaps.circuitV, projectValue, six] at pr
      rw [← beq_iff_eq.mp eq]
      exact ⟨rfl, by simpa [Array.getD_eq_getD_getElem?, six] using pr.symm⟩

def check (s : Source F) (tbl : FlatIxvmTables) (S : SysKey) : Bool :=
  decide (zero s = some (.tuple [.field 0, .field 0, .field 0, .field 0,
    .field 0, .field 0, .field 0, .field 0])) && shared s &&
  matchesFunction s "FixedIxvmKey::shard_budget_rows_fixed" Code.FixedIxvmKey.shard_budget_rows_fixed &&
  matchesFunction s "FixedIxvmKey::batch_budget_rows_fixed" Code.FixedIxvmKey.batch_budget_rows_fixed &&
  matchesFunction s "FixedIxvmKey::assert_row_budget_fixed" Code.FixedIxvmKey.assert_row_budget_fixed &&
  isLiteral (s.world.constant "FixedIxvmKey::CIRCUITS" (Generic.Ty.subst [] .field))
    (sysCircuitListLen S.circuits : F) &&
  isLiteral (s.world.constant "FixedIxvmKey::MSG_LEN" (Generic.Ty.subst [] .field))
    (messageLenMax S.circuits 3 : F) &&
  decide (sysCircuitListLen S.circuits < p) && decide (messageLenMax S.circuits 3 < 2 ^ 32) &&
  S.params.pinning == 1 && S.params.logBlowup == 2 && countCheck tbl 0 S.circuits

end Refine.Aggr.FixedBudget

/-! # Checked sums for a shard of the fixed-key child verifier

The fixed loop reads lookup counts from circuit table column six. Its
active bits and log heights come from the shared shard shape check.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedBudget

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RowBudgetSpec Refine.StarkVerifier

/-- Compute the checked row and lookup totals in execution order, including
the carry flag. Each product is below `2^56` before the field conversion. -/
theorem shard_budget_rows_fixed_refines {s : Source F} (hs : shared s = true)
    (lookup : s.program.sourceFunction? "FixedIxvmKey::shard_budget_rows_fixed" =
      some (FixedDispatch.closureOf Code.FixedIxvmKey.shard_budget_rows_fixed))
    (C : SysCircuitList) : ∀ {i : Nat} {A L : NatList} {R Lr : U64Bytes}
    {av lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Counts s i C → Canon (sysCircuitListLen C) →
    RepNatList h A av → RepNatList h L lv → U64Ok R → U64Ok Lr →
    lookupsCountOk C = 1 → (shardRowsCheck (circuitRowWeights C) A L).fst = 1 →
    ObsFn s.world "FixedIxvmKey::shard_budget_rows_fixed"
      [natV i, natV (sysCircuitListLen C), av, lv, u64V R, u64V Lr] h r h' cs →
    h' = h ∧ r = budgetV (u64BudgetFold (shardBudgetTerms C A L) (u64Nat R) (u64Nat Lr)) := by
  induction C with
  | nil =>
    intro i A L R Lr av lv r h h' cs _ _ _ _ hR hL _ _ ob
    cases Paths.«FixedIxvmKey::shard_budget_rows_fixed».obs lookup ob with
    | n0 _ hr hh _ =>
      subst r
      refine ⟨hh, ?_⟩
      simp [shardBudgetTerms, u64BudgetFold, budgetV, u64BytesOfNat_u64Nat hR,
        u64BytesOfNat_u64Nat hL, natV]
    | other_n0 | other_other =>
      exact absurd natV_zero (by assumption)
  | cons c rest ih =>
    intro i A L R Lr av lv r h h' cs counts size ha hl hR hL hlc hsr ob
    rw [sysCircuitListLen, Nat.add_comm 1] at size ob
    have smaller : Canon (sysCircuitListLen rest) := Nat.lt_of_succ_lt size
    rw [Counts] at counts
    obtain ⟨current, tail⟩ := counts
    have shape : ∃ wt, circuitRowWeights (.cons c rest) = .cons wt (circuitRowWeights rest) :=
      ⟨_, by rw [circuitRowWeights]⟩
    obtain ⟨_, hwt⟩ := shape
    rw [hwt] at hsr
    obtain ⟨hn24, hlc1⟩ := lookupsCountOk_cons hlc
    cases Paths.«FixedIxvmKey::shard_budget_rows_fixed».obs lookup ob with
    | n0 e => exact (SysDes.natV_succ_ne_zero size e).elim
    | other_n0 =>
      rename_i _ la inc dec recur _
      obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha la
      have hb0 : b = 0 := natCast_inj (b := 0) hbc SysDes.canon_zero
        (by simpa using (Value.field.inj hb).symm)
      subst b
      rcases shardRowsCheck_cons_one hsr with ⟨_, hsr1⟩ | ⟨bad, _⟩
      · rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
        obtain ⟨hh, rfl⟩ := ih tail smaller ha1 hl hR hL hlc1 hsr1 recur
        exact ⟨hh, by simp [shardBudgetTerms]⟩
      · cases bad
    | other_other =>
      rename_i _ la hb lld tf p2 key ff1 ca1 proj mul ff2 ca2 inc dec recur hr m1 m2 hh _
      obtain ⟨b, A1, rfl, rfl, _, ha1⟩ := natL_cons ha la
      have hbne : b ≠ 0 := by
        rintro rfl
        exact hb natV_zero
      rcases shardRowsCheck_cons_one hsr with ⟨bad, _⟩ | ⟨rfl, ld, L1, rfl, hld, hsr1⟩
      · exact absurd bad hbne
      obtain ⟨_, _, he, rfl, hldc, hl1⟩ := natL_cons hl lld
      cases he
      obtain ⟨rfl, rfl⟩ := u8_to_field (transfer hs (by decide +kernel) tf).erase
      obtain ⟨rfl, rfl⟩ := pow2_refines_b ld hldc (transfer hs (by decide +kernel) p2)
      obtain ⟨rfl, rfl⟩ := current key proj
      have hp : pow2NatExact ld ≤ 2 ^ 32 := by
        rw [pow2NatExact_eq]
        exact Nat.pow_le_pow_right (by decide) hld
      set P := pow2NatExact ld
      set n := sysLookupListLen c.lookups
      have hPn : P * n < 2 ^ 56 := by
        have h1 : P * n ≤ 2 ^ 32 * (16777216 - 1) :=
          Nat.mul_le_mul hp (Nat.le_sub_one_of_lt hn24)
        exact Nat.lt_of_le_of_lt h1 (by decide)
      obtain ⟨_, rfl, rfl⟩ := u64_from_field (transfer hs (by decide +kernel) ff1).erase
      rw [val_natCast (by rw [p_eq]; omega)] at ca1
      obtain ⟨rfl, hca1⟩ := checked_add_refines hR (u64Ok_ofNat P)
        (transfer hs (by decide +kernel) ca1).erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hca1
      obtain ⟨rfl, rfl⟩ := hca1
      rw [natV_mul] at mul
      cases mul
      obtain ⟨_, rfl, rfl⟩ := u64_from_field (transfer hs (by decide +kernel) ff2).erase
      rw [val_natCast (by rw [p_eq]; omega)] at ca2
      obtain ⟨rfl, hca2⟩ := checked_add_refines hL (u64Ok_ofNat (P * n))
        (transfer hs (by decide +kernel) ca2).erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hca2
      obtain ⟨rfl, rfl⟩ := hca2
      rw [natV_add_one inc, SysDes.natV_sub_one dec,
        u64Nat_ofNat (by omega), u64Nat_ofNat (by omega)] at recur
      obtain ⟨hh', hrec⟩ := ih tail smaller ha1 hl1 (u64Ok_ofNat _) (u64Ok_ofNat _) hlc1 hsr1 recur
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
        u64Nat_ofNat (show P < 2 ^ 64 by omega), u64Nat_ofNat (show P * n < 2 ^ 64 by omega)]
      rfl

/-- info: 'Refine.Aggr.FixedBudget.shard_budget_rows_fixed_refines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shard_budget_rows_fixed_refines

end Refine.Aggr.FixedBudget

/-! # Header shapes for the fixed verifier's row budget

The weighted cap can change when the circuit charges change. The checks
on activation bits and log heights only depend on how many circuits
there are. Both circuit counts are determined by the same key bytes.
-/

set_option autoImplicit false

namespace Refine.Aggr.FixedBudget

open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Refine.ProofDes (headersL)
open private WireBridge.weights_length from IxCCAiur.Compression.WireBridge.FixedBudget

variable {kb : ByteArray} {tbl : FlatIxvmTables} {B : BatchProof}

/-- The decoded key mediates between the populated table and the
system reader. No separate check of their circuit counts is necessary. -/
theorem count_eq (key : FixedChild.checkKey kb = true)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (table : FixedChild.tableFor kb = some tbl) :
    tbl.circuits.size = (sysCircuitListToList (FixedChild.sys kb).circuits).length := by
  obtain ⟨_, k, found, dec, checks⟩ := FixedChild.checkKey_spec.mp key
  rw [table] at found
  cases found
  simp only [FixedChild.keyChecks, Bool.and_eq_true] at checks
  have cover := (fixedWeightsCover_spec checks.1.1.1.2).1
  have rel := readSystem_decodeKey kb dec hk
  rw [cover, LRel.length_eq rel.2.1, Array.length_toList]

private theorem headers_eq (H : ShardHeaderList) : headersL H = shardHeaderListToList H := by
  induction H with
  | nil => rfl
  | cons h rest ih => exact congrArg (List.cons h) ih

/-- Transfer exactly the shape component of the source row check. -/
theorem shapes (facts : FixedBatch.TableFacts tbl B)
    (count : tbl.circuits.size = (sysCircuitListToList (FixedChild.sys kb).circuits).length) :
    ∀ hd ∈ headersL B.headers,
      (shardRowsCheck (circuitRowWeights (FixedChild.sys kb).circuits)
        hd.active hd.logDegrees).fst = 1 := by
  obtain ⟨ws, hw, accepted⟩ := facts.rows
  have len := (WireBridge.weights_length (FixedChild.sys kb).circuits).trans
    (count.symm.trans (fixedRowWeightsWithRom_spec hw).1.symm)
  rw [headers_eq]
  intro hd hm
  exact (shardRowsCheck_fst_of_length len _ _).trans
    (batchRowsOk_shards ws B.headers 0 accepted hd hm)

/-- Each individual claim length fits a field element, even under
the deployed reader's larger count bound. -/
theorem claims (ok : ProofDes.BatchProofOk 1 B) :
    ∀ hd ∈ headersL B.headers, ∀ c ∈ hd.claims.toL, c.toL.length < p := by
  intro hd hm c hc
  have lt := ((ok.1.2 hd hm).2.2.2.1.2 c hc).1
  exact lt_trans lt (by decide)

private theorem lookup_count (C : SysCircuitList)
    (short : ∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) :
    lookupsCountOk C = 1 := by
  induction C with
  | nil => rfl
  | cons c rest ih =>
    have head : sysLookupListLen c.lookups < 16777216 := by
      rw [sysLookupListLen_toL]
      exact lt_trans (short c (by simp [circuitsL])) (by decide)
    simp only [lookupsCountOk, head, ↓reduceIte]
    exact ih (fun d hd => short d (by simp [circuitsL, hd]))

/-- The system reader already bounds each circuit's lookup count. -/
theorem lookups (hk : (readSystem (ofBytes kb.data.toList)).ok = 1) :
    lookupsCountOk (FixedChild.sys kb).circuits = 1 :=
  lookup_count _ (readSystem_extra_ok hk).1.lookupCounts

/-- info: 'Refine.Aggr.FixedBudget.count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_eq

/-- info: 'Refine.Aggr.FixedBudget.shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shapes

/-- info: 'Refine.Aggr.FixedBudget.claims' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms claims

/-- info: 'Refine.Aggr.FixedBudget.lookups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookups

end Refine.Aggr.FixedBudget

/-! # The production row budget of an observed fixed inner verifier

The prepared program reads its message length from the populated key.
The checked word operations account for the headers and claims and rule
out overflow before comparing the three totals with their budgets. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedBudget

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RowBudgetSpec Refine.StarkVerifier
open Refine.ProofDes (headersL)
open private flag_one' bit_mul_le ite_bit_le from IxCCAiur.Compression.Refine.StarkVerifier.BoundsRowBudget

variable {s : Source F} {S : SysKey} {H : ShardHeaderList}
  {h t : Heap F} {hv r : SourceValue F} {cs : List (Call F)}

/-- The fixed circuit uses the binary inner preset. At log blowup two,
its checked row budget equals the production mirror's budget. -/
theorem assert_row_budget_fixed
    (zeroOk : zero s = some (.tuple [.field 0, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0]))
    (msg : s.world.constant "FixedIxvmKey::MSG_LEN" (Aiur.Generic.Ty.subst [] .field) =
      .ok (.literal (messageLenMax S.circuits 3 : F)))
    (lookup : s.program.sourceFunction? "FixedIxvmKey::assert_row_budget_fixed" =
      some (FixedDispatch.closureOf Code.FixedIxvmKey.assert_row_budget_fixed))
    (hs : shared s = true)
    (hpin : S.params.pinning = 1) (hlb : S.params.logBlowup = 2)
    (hlenm : messageLenMax S.circuits 3 < 2 ^ 32)
    (hh : RepHeaders h H hv)
    (hcl : ∀ hd ∈ headersL H, ∀ c ∈ hd.claims.toL, c.toL.length < p)
    (batch : ∀ {a b : Heap F} {v out : SourceValue F} {calls},
      RepHeaders a H v →
      ObsFn s.world "FixedIxvmKey::batch_budget_rows_fixed"
        [v, u64V (u64BytesOfNat 0), u64V (u64BytesOfNat 0)] a out b calls →
      b = a ∧ out = budgetV (u64BudgetFold (batchBudgetTerms S.circuits H) 0 0))
    (ob : ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h r t cs) :
    r = .field 1 ∧ t = h ∧ rowBudgetOk S H = 1 := by
  cases Paths.«FixedIxvmKey::assert_row_budget_fixed».obs zeroOk msg lookup ob with
  | run =>
    rename_i ehcs fm gt65 umax gt131 cafi bbr caa gt2 cmb1 gteff cmb2
      p1 p2 p3 p4 p5 rbl p6 bud1 p7 bud2 p8 hfin hr hh' _
    replace ehcs := transfer hs (by decide +kernel) ehcs
    replace fm := transfer hs (by decide +kernel) fm
    replace gt65 := transfer hs (by decide +kernel) gt65
    replace umax := transfer hs (by decide +kernel) umax
    replace gt131 := transfer hs (by decide +kernel) gt131
    replace cafi := transfer hs (by decide +kernel) cafi
    replace caa := transfer hs (by decide +kernel) caa
    replace gt2 := transfer hs (by decide +kernel) gt2
    replace cmb1 := transfer hs (by decide +kernel) cmb1
    replace gteff := transfer hs (by decide +kernel) gteff
    replace cmb2 := transfer hs (by decide +kernel) cmb2
    replace rbl := transfer hs (by decide +kernel) rbl
    replace bud1 := transfer hs (by decide +kernel) bud1
    replace bud2 := transfer hs (by decide +kernel) bud2
    rw [u64_zero_V, show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at ehcs
    obtain ⟨rfl, hcsMl, hhcs⟩ := headers_claims_stats_refines H (by omega) (by omega) hh hcl ehcs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hhcs
    obtain ⟨rfl, rfl, rfl⟩ := hhcs
    set cs0 := headersClaimsStats H 0 3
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
    obtain ⟨rfl, hb⟩ := batch hh bbr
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
    rw [rowBudgetOk_eq_floor0_of_lb2 S H hlb, rowBudgetOkWithFloor_0_eq_u64 S H hpin]
    have hP1 : rowBudgetU64Pinned cs0.fst effLen (batchBudgetTerms S.circuits H) = 1 := by
      refine flag_one' ?_ hfin
      unfold rowBudgetU64Pinned
      exact bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le (bit_mul_le
        (bit_mul_le (bit_mul_le (ite_bit_le _) (u64AddChecked_snd_le _ _)) f3)
        (u64AddChecked_snd_le _ _)) (u64MulChecked_snd_le _ _))
        (u64MulChecked_snd_le _ _)) (ite_bit_le _)) (ite_bit_le _)) (ite_bit_le _)
    simpa [cs0, effLen, max2Nat] using hP1

/-- info: 'Refine.Aggr.FixedBudget.assert_row_budget_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_row_budget_fixed

end Refine.Aggr.FixedBudget

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedBudget

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier RowBudgetSpec
open FixedDispatch (matchesFunction lookup_of_match)
open Refine.ProofDes (headersL)

/-- The batch loop combines the checked row and lookup totals across all headers. -/
theorem batch {s : Source F} {C : SysCircuitList} (hs : shared s = true)
    (shard : s.program.sourceFunction? "FixedIxvmKey::shard_budget_rows_fixed" =
      some (FixedDispatch.closureOf Code.FixedIxvmKey.shard_budget_rows_fixed))
    (call : s.program.sourceFunction? "FixedIxvmKey::batch_budget_rows_fixed" =
      some (FixedDispatch.closureOf Code.FixedIxvmKey.batch_budget_rows_fixed))
    (literal : s.world.constant "FixedIxvmKey::CIRCUITS" (Generic.Ty.subst [] .field) =
      .ok (.literal (sysCircuitListLen C : F)))
    (countsOk : Counts s 0 C) (canon : Canon (sysCircuitListLen C))
    (hlc : lookupsCountOk C = 1)
    (H : ShardHeaderList) : ∀ {R Lr : U64Bytes} {hv r : SourceValue F} {h t : Heap F}
    {cs : List (Call F)}, RepHeaders h H hv → U64Ok R → U64Ok Lr →
    (∀ hd ∈ headersL H, (shardRowsCheck (circuitRowWeights C) hd.active hd.logDegrees).fst = 1) →
    ObsFn s.world "FixedIxvmKey::batch_budget_rows_fixed" [hv, u64V R, u64V Lr] h r t cs →
    t = h ∧ r = budgetV (u64BudgetFold (batchBudgetTerms C H) (u64Nat R) (u64Nat Lr)) := by
  induction H with
  | nil =>
    intro R Lr hv r h t cs hh hR hL _ ob
    cases Paths.«FixedIxvmKey::batch_budget_rows_fixed».obs literal (lookup := call) ob with
    | Nil _ hr ht _ =>
      subst r
      exact ⟨ht, by simp [batchBudgetTerms, u64BudgetFold, budgetV, u64BytesOfNat_u64Nat hR,
        u64BytesOfNat_u64Nat hL, natV]⟩
    | Cons =>
      rename_i ld _ _ _ _ _ _
      obtain ⟨_, _, he, -⟩ := hdrL_cons hh ld
      cases he
  | cons hd0 H0 ih =>
    intro R Lr hv r h t cs hh hR hL hbr ob
    cases Paths.«FixedIxvmKey::batch_budget_rows_fixed».obs literal (lookup := call) ob with
    | Nil ld _ _ _ => cases hdrL_nil hh ld
    | Cons =>
      rename_i ld sb rec hr mul ht _
      obtain ⟨hd, H1, he, ⟨av, cv', lv, kv, hdv, ha, -, hl, -⟩, hH1⟩ := hdrL_cons hh ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hdv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hdv
      simp only [headersL, List.forall_mem_cons] at hbr
      rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at sb
      obtain ⟨rfl, hsb⟩ := shard_budget_rows_fixed_refines hs shard C countsOk canon
        ha hl hR hL hlc hbr.1 sb
      simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hsb
      obtain ⟨rfl, rfl, rfl⟩ := hsb
      obtain ⟨b1, b2, _⟩ := u64BudgetFold_lt (shardBudgetTerms C hd0.active hd0.logDegrees)
        _ _ (u64Nat_lt hR) (u64Nat_lt hL)
      obtain ⟨rfl, hrec⟩ := ih hH1 (u64Ok_ofNat _) (u64Ok_ofNat _) hbr.2 rec
      rw [u64Nat_ofNat b1, u64Nat_ofNat b2] at hrec
      simp only [budgetV, Value.tuple.injEq, List.cons.injEq, and_true] at hrec
      obtain ⟨rfl, rfl, rfl⟩ := hrec
      rw [natV_mul] at mul
      cases mul
      refine ⟨ht, ?_⟩
      rw [hr]
      simp only [batchBudgetTerms, u64BudgetFold_append, budgetV]

/-- Recover the production integer budget on the parsed headers. -/
theorem result {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof} {h t : Heap F} {hv : SourceValue F} {cs : List (Call F)}
    (ck : check s tbl (FixedChild.sys kb) = true)
    (maps : FixedMaps.check s tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (sys : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (ok : ProofDes.BatchProofOk 1 B) (facts : FixedBatch.TableFacts tbl B)
    (hh : Refine.RepShardHeaderList h B.headers hv)
    (ob : ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (.field 1) t cs) :
    rowBudgetOk (FixedChild.sys kb) B.headers = 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at ck
  obtain ⟨z, hs, sh, ba, bu, clit, mlit, hc, hm, pin, lb, good⟩ := ck
  refine (assert_row_budget_fixed (S := FixedChild.sys kb) z (eq_of_isLiteral mlit)
    (lookup_of_match bu) hs pin lb hm (repHeaders_of_rep hh) (claims ok) ?_ ob).2.2
  intro a b v out calls rep obs
  have res := batch hs (lookup_of_match sh) (lookup_of_match ba) (eq_of_isLiteral clit)
    (counts maps _ good) hc (lookups sys) B.headers rep (u64Ok_ofNat 0) (u64Ok_ofNat 0)
    (shapes facts (count_eq valid sys table)) obs
  rwa [u64Nat_ofNat (by omega)] at res

/-- info: 'Refine.Aggr.FixedBudget.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedBudget

namespace Refine.Aggr.FixedBudget

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr)
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

/-- The populated key fixes the metadata, preset and budget literals.
The system reader runs on the same bytes that produced the tables. -/
def programChecks (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) : Bool :=
  let parsed := readSystem (ofBytes kb.data.toList)
  parsed.ok == 1 && check s tbl parsed.val && FixedPolicy.programChecks s tbl

/-- A fixed leaf now supplies its own integer budget check. Only the
transcript and shard traces and the serialized length limit are needed
for the final weak pinned verification. -/
theorem extract {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {d : Addr64} {idx : Nat} {key dv da ai ad out : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (checks : programChecks s kb tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h d dv) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound) :
    d = b2m16Addr kb.data.toList ∧
    ∃ (cb : ByteArray) (B : BatchProof) (c : U64List) (m t : Heap F) (vc : List (Call F)),
      FixedBatch.ReadFacts cb B ∧ checkClaim idx cb = true ∧
      CompressWrapPure.batchClaims B.headers = .cons c .nil ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      FixedBatch.Steps s B m t vc ∧ vc ⊆ cs ∧ FieldArgsBounded vc callBound ∧
      FixedBatch.TableFacts tbl B ∧
      rowBudgetOk (FixedChild.sys kb) B.headers = 1 ∧
      (FixedBatch.TranscriptAndShards s kb B vc →
       ProofDes.szBatch 1 B < 2 ^ 40 →
       (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
       verifyBatchBytesPinnedWeak kb cb (FixedBatch.encoded B) = true) := by
  simp only [programChecks, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨sys, budget⟩, policy⟩ := checks
  obtain ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, finish⟩ :=
    FixedPolicy.extract policy valid table klen hdv index ob bound
  have inputs := (Bool.and_eq_true_iff.mp policy).2
  simp only [FixedPolicy.sourceChecks, Bool.and_eq_true, and_assoc] at inputs
  have maps := FixedInputs.checked inputs.1
  simp only [FixedLookup.check, Bool.and_eq_true] at maps
  have row : rowBudgetOk (FixedChild.sys kb) B.headers = 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hh, _, _, _, bounds, obBudget, _⟩ := steps
    exact result budget maps.1.1.1.1.1 valid table sys read.batch facts
      (Refine.repShardHeaderList_mono bounds.heap_extends hh) obBudget
  refine ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, row, ?_⟩
  intro other size
  exact finish sys { other with budget := fun _ _ _ => row } size

/-- info: 'Refine.Aggr.FixedBudget.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

end Refine.Aggr.FixedBudget
