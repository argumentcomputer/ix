import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRows
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The batch bounds leaf (`Refine.StarkVerifier.BoundsBatch`)

`shard_rows`, `batch_rows`, `lookups_ok` and `assert_batch_bounds` against `shardRowsCheck`,
`batchRowsOk`, `lookupsCountOk` and `batchBoundsOk`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL)

/-- The lookup counts of a key are `u16` counts (`SystemDeserialize::read_sys_circuit` reads them
with `read_vk_u16`). -/
def LookupCountsOk (S : SysKey) : Prop :=
  ∀ c ∈ circuitsL S.circuits, (lookupsL c.lookups).length < 2 ^ 16

theorem hdrL_nil {h : Heap F} {l : ShardHeaderList} {v : SourceValue F} (hl : RepHeaders h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<ProofDeserialize::ShardHeader>» "Nil" [])) : l = .nil := by
  unfold RepHeaders at hl
  rw [Refine.StarkVerifier.headerNodeEnum_eq] at hl
  exact headers_eq_nil (repList_nil hl ld)

theorem hdrL_cons {h : Heap F} {l : ShardHeaderList} {v x y : SourceValue F}
    (hl : RepHeaders h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<ProofDeserialize::ShardHeader>» "Cons" [x, y])) :
    ∃ hd l', l = .cons hd l' ∧ RepHeader h hd x ∧ RepHeaders h l' y := by
  unfold RepHeaders at hl
  rw [Refine.StarkVerifier.headerNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  obtain ⟨l', rfl, hl'⟩ := headers_eq_cons he
  refine ⟨z, l', rfl, hx, ?_⟩
  unfold RepHeaders
  rw [Refine.StarkVerifier.headerNodeEnum_eq, hl']
  exact ht

/-! ## `shard_rows` -/

/-- **`StarkVerifier::shard_rows(weights, active, lds)`** accepts with the mirror's
`shardRowsCheck`, and returns its sum as a field element; the sum is at most `2^36` per
weight (`w ≤ 16`, `ld ≤ 32`). -/
theorem shard_rows_refines (Wt : NatList) : ∀ {A L : NatList} {wv av lv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, (∀ w ∈ Wt.toL, w ≤ 16) → RepNatList h Wt wv →
    RepNatList h A av → RepNatList h L lv →
    ObsFn W "StarkVerifier::shard_rows" [wv, av, lv] h r h' cs →
    h' = h ∧ (shardRowsCheck Wt A L).fst = 1 ∧ r = .field ((shardRowsCheck Wt A L).snd : F) ∧
      (shardRowsCheck Wt A L).snd ≤ 2 ^ 36 * Wt.toL.length := by
  induction Wt with
  | nil =>
    intro A L wv av lv r h h' cs hw16 hw ha hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::shard_rows».obs ob with
      ⟨lw, la, ll, hr, hh, -⟩ | ⟨_, _, _, _, _, _, lw, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lw, -⟩
    · cases natL_nil ha la
      cases natL_nil hl ll
      subst hr
      exact ⟨hh, by simp [shardRowsCheck], by simp [shardRowsCheck], by simp [shardRowsCheck]⟩
    · obtain ⟨_, _, he, -⟩ := natL_cons hw lw
      cases he
    · obtain ⟨_, _, he, -⟩ := natL_cons hw lw
      cases he
  | cons wt0 W0 ih =>
    intro A L wv av lv r h h' cs hw16 hw ha hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::shard_rows».obs ob with
      ⟨lw, la, ll, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, lw, la, sub, mul, hz, rec⟩ |
      ⟨_, _, _, _, _, _, _, _, _, m1, _, _, _, m2, _, _, _, m3, _, _, lw, la, sub, mul, hz, hne,
        ll, ldo, hldo, tf, p2, mul2, rec, add⟩
    · cases natL_nil hw lw
    · obtain ⟨n1, W1, he, rfl, -, hw1⟩ := natL_cons hw lw
      cases he
      obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha la
      have hb0 : b = 0 := natCast_inj (b := 0) hbc (canon_of_lt (by omega))
        (by simpa using (Value.field.inj hb).symm)
      subst hb0
      have hw16' : ∀ w ∈ W0.toL, w ≤ 16 := fun w hm => hw16 w (by simp [NatList.toL, hm])
      obtain ⟨hh, h1, hr, hle⟩ := ih hw16' hw1 ha1 hl rec
      refine ⟨hh, by simpa [shardRowsCheck] using h1, by simpa [shardRowsCheck] using hr, ?_⟩
      simp only [shardRowsCheck]
      simp [NatList.toL] at hle ⊢
      omega
    · obtain ⟨n1, W1, he, rfl, -, hw1⟩ := natL_cons hw lw
      cases he
      obtain ⟨b, A1, rfl, rfl, hbc, ha1⟩ := natL_cons ha la
      simp only [natV] at sub
      rw [sub_field] at sub
      cases sub
      rw [mul_field] at mul
      cases mul
      have hb1 : b = 1 := by
        rcases mul_eq_zero.mp (Value.field.inj hz) with e | e
        · exfalso
          apply hne
          rw [natCast_inj (b := 0) hbc (canon_of_lt (by omega)) (by simpa using e)]
          simp [natV]
        · exact natCast_inj hbc (canon_of_lt (by omega)) (by simpa using sub_eq_zero.mp e)
      subst hb1
      obtain ⟨ld, L1, rfl, rfl, hldc, hl1⟩ := natL_cons hl ll
      obtain ⟨rfl, rfl⟩ := log_degree_ok_refines hldc ldo.erase
      have hld : ld ≤ 32 := by
        by_contra hgt
        simp only [hgt, ↓reduceIte, natV, Nat.cast_zero] at hldo
        exact zero_ne_one_F (Value.field.inj hldo)
      obtain ⟨rfl, rfl⟩ := u8_to_field tf.erase
      obtain ⟨rfl, rfl⟩ := pow2_refines_b ld hldc p2
      simp only [natV] at mul2
      rw [mul_field] at mul2
      cases mul2
      have hw16' : ∀ w ∈ W0.toL, w ≤ 16 := fun w hm => hw16 w (by simp [NatList.toL, hm])
      obtain ⟨hh, h1, rfl, hle⟩ := ih hw16' hw1 ha1 hl1 rec
      rw [add_field] at add
      cases add
      have hp : pow2NatSmall ld ≤ 2 ^ 32 := by
        rw [pow2NatSmall_eq_pow2NatExact, pow2NatExact_eq]; exact Nat.pow_le_pow_right (by norm_num) hld
      have hw0 : wt0 ≤ 16 := hw16 wt0 (by simp [NatList.toL])
      have hprod := Nat.mul_le_mul hw0 hp
      refine ⟨hh, ?_, ?_, ?_⟩
      · simp [shardRowsCheck, Nat.not_lt.mpr hld, h1]
      · simp [shardRowsCheck, Nat.not_lt.mpr hld, pow2NatSmall_eq_pow2NatExact]
      · simp only [shardRowsCheck]
        simp [Nat.not_lt.mpr hld, NatList.toL] at hle ⊢
        omega

/-! ## `batch_rows` -/

/-- **`StarkVerifier::batch_rows(weights, headers, acc)`** from a running total `acc ≤ 2^39`
makes the mirror's `batchRowsOk` accept. -/
theorem batch_rows_refines (H : ShardHeaderList) : ∀ {Wt : NatList} {acc : Nat}
    {wv hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    (∀ w ∈ Wt.toL, w ≤ 16) → Wt.toL.length < 2 ^ 16 → RepNatList h Wt wv → RepHeaders h H hv →
    acc ≤ maxBatchRows →
    ObsFn W "StarkVerifier::batch_rows" [wv, hv, natV acc] h r h' cs →
    h' = h ∧ batchRowsOk Wt H acc = 1 := by
  induction H with
  | nil =>
    intro Wt acc wv hv r h h' cs hw16 hwl hw hh hacc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_rows».obs ob with
      ⟨ld, hr, hh', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · exact ⟨hh', by simp [batchRowsOk]⟩
    · obtain ⟨_, _, he, -⟩ := hdrL_cons hh ld
      cases he
  | cons hd0 H0 ih =>
    intro Wt acc wv hv r h h' cs hw16 hwl hw hh hacc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_rows».obs ob with
      ⟨ld, hr, hh', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, sr, add, amr, hamr, rec⟩
    · cases hdrL_nil hh ld
    · obtain ⟨hd, H1, he, ⟨av, cv, lv, kv, hdv, ha, -, hl, -⟩, hH1⟩ := hdrL_cons hh ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hdv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hdv
      obtain ⟨rfl, h1, rfl, hle⟩ := shard_rows_refines Wt hw16 hw ha hl sr
      simp only [natV] at add
      rw [add_field] at add
      cases add
      set s := (shardRowsCheck Wt hd0.active hd0.logDegrees).snd with hs
      have hsum : acc + s < 2 ^ 53 := by
        unfold maxBatchRows at hacc
        omega
      rw [show (Value.field ((acc : F) + (s : F)) : SourceValue F) = natV (acc + s) by
        simp [natV]] at amr rec
      obtain ⟨rfl, rfl⟩ := at_most_row_bound_refines (canon_of_lt (by omega)) amr
      have hb : acc + s ≤ maxBatchRows := by
        by_contra hgt
        simp only [hgt, ↓reduceIte, natV, Nat.cast_zero] at hamr
        exact zero_ne_one_F (Value.field.inj hamr)
      obtain ⟨hh'', hrest⟩ := ih hw16 hwl hw hH1 hb rec
      refine ⟨hh'', ?_⟩
      simp [batchRowsOk, h1, ← hs, hb, hrest]

/-! ## `lookups_ok` -/

theorem lookupsLength_name : «Lists::length<SystemDeserialize::SysLookup>» =
    (Instance.mk "Lists::length" [.named "SystemDeserialize::SysLookup" []]).symbol := by
  decide +kernel

theorem sysLookupListLen_toL : ∀ ls : SysLookupList, sysLookupListLen ls = (lookupsL ls).length
  | .nil => rfl
  | .cons _ rest => by
    simp [sysLookupListLen, lookupsL, sysLookupListLen_toL rest]
    omega

/-- **`StarkVerifier::lookups_ok(circuits)`** returns `1` and every circuit has fewer than `2^24`
lookups. -/
theorem lookups_ok_refines (C : SysCircuitList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepSysCircuits h C v →
    (∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) →
    ObsFn W "StarkVerifier::lookups_ok" [v] h r h' cs →
    h' = h ∧ lookupsCountOk C = 1 := by
  induction C with
  | nil =>
    intro v r h h' cs hc _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_ok».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [lookupsCountOk]⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc hlk ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_ok».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, len, gtb, p3, t3, p4, t4, a4, p5, t5, a5, p6, t6, a6, p7, t7, a7, hz, rec⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨-, hl, -, -, -, -⟩ := circuit_mk hcc
      rw [lookupsLength_name] at len
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hl len
      have hn16 := hlk c0 (by simp [circuitsL])
      set n := (lookupsL c0.lookups).length with hn
      obtain ⟨rfl, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines gtb.erase
      rw [val_natCast (canon_of_lt (by omega))] at p3 p4 p5 p6 p7
      obtain ⟨-, -, -, q3, q4, q5, q6, q7⟩ := proj_u64V (u64BytesOfNat n)
      rw [q3] at p3; rw [q4] at p4; rw [q5] at p5; rw [q6] at p6; rw [q7] at p7
      cases p3; cases p4; cases p5; cases p6; cases p7
      obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
      obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
      obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
      obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
      obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
      simp only [natV] at a4 a5 a6 a7
      rw [add_field] at a4; cases a4
      rw [add_field] at a5; cases a5
      rw [add_field] at a6; cases a6
      rw [add_field] at a7; cases a7
      have hlkr : ∀ c ∈ circuitsL rest0, (lookupsL c.lookups).length < 2 ^ 16 :=
        fun c hm => hlk c (by simp [circuitsL, hm])
      obtain ⟨hh, hok⟩ := ih hrest hlkr rec
      refine ⟨hh, ?_⟩
      have ok := u64Ok_ofNat n
      set w := u64BytesOfNat n with hw
      obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := ok
      have hs0 : w.b3 + w.b4 + w.b5 + w.b6 + w.b7 = 0 :=
        nat_eq_zero_of_cast (by omega) (by push_cast; exact Value.field.inj hz)
      have hval : n = w.b0 + 256 * w.b1 + 65536 * w.b2 + 16777216 * w.b3 + 4294967296 * w.b4 +
          1099511627776 * w.b5 + 281474976710656 * w.b6 + 72057594037927936 * w.b7 := by
        simp only [hw, u64BytesOfNat]
        omega
      have hlt : n < 16777216 := by omega
      simp [lookupsCountOk, sysLookupListLen_toL, ← hn, hok, hlt]

/-! ## Weight monotonicity & `assert_batch_bounds` -/

theorem shardRowsCheck_mono : ∀ (Wt1 Wt2 A L : NatList),
    List.Forall₂ (· ≤ ·) Wt1.toL Wt2.toL →
    (shardRowsCheck Wt2 A L).fst = 1 →
    (shardRowsCheck Wt1 A L).fst = 1 ∧ (shardRowsCheck Wt1 A L).snd ≤ (shardRowsCheck Wt2 A L).snd
  | .nil, .nil, A, L, _, h2 => ⟨h2, le_refl _⟩
  | .nil, .cons _ _, _, _, hle, _ => by simp [NatList.toL] at hle
  | .cons _ _, .nil, _, _, hle, _ => by simp [NatList.toL] at hle
  | .cons w1 W1, .cons w2 W2, A, L, hle, h2 => by
    simp only [NatList.toL, List.forall₂_cons] at hle
    obtain ⟨hw, hW⟩ := hle
    cases A with
    | nil => simp [shardRowsCheck] at h2
    | cons b A' =>
      simp only [shardRowsCheck] at h2 ⊢
      split_ifs at h2 ⊢
      · exact shardRowsCheck_mono W1 W2 A' L hW h2
      · cases L with
        | nil => simp at h2
        | cons ld L' =>
          simp only at h2 ⊢
          split_ifs at h2 ⊢
          obtain ⟨hf, hs⟩ := shardRowsCheck_mono W1 W2 A' L' hW h2
          exact ⟨hf, Nat.add_le_add (Nat.mul_le_mul_right _ hw) hs⟩

theorem batchRowsOk_mono : ∀ (Wt1 Wt2 : NatList) (H : ShardHeaderList) (acc1 acc2 : Nat),
    List.Forall₂ (· ≤ ·) Wt1.toL Wt2.toL → acc1 ≤ acc2 →
    batchRowsOk Wt2 H acc2 = 1 → batchRowsOk Wt1 H acc1 = 1
  | _, _, .nil, _, _, _, _, _ => rfl
  | Wt1, Wt2, .cons hd H', acc1, acc2, hle, hacc, h2 => by
    simp only [batchRowsOk] at h2 ⊢
    split_ifs at h2 with hc2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
    obtain ⟨hs1, hsum⟩ := shardRowsCheck_mono Wt1 Wt2 hd.active hd.logDegrees hle hc2.1
    have htot : acc1 + (shardRowsCheck Wt1 hd.active hd.logDegrees).snd ≤
        acc2 + (shardRowsCheck Wt2 hd.active hd.logDegrees).snd := Nat.add_le_add hacc hsum
    have hc1 : ((shardRowsCheck Wt1 hd.active hd.logDegrees).fst == 1 &&
        decide (acc1 + (shardRowsCheck Wt1 hd.active hd.logDegrees).snd ≤ maxBatchRows)) = true := by
      simp [hs1, le_trans htot hc2.2]
    rw [hc1]
    simp only [↓reduceIte]
    exact batchRowsOk_mono Wt1 Wt2 H' _ _ hle htot h2

/-- **`StarkVerifier::assert_batch_bounds(sys, headers)`** returns `1` and the mirror's batch
bounds `batchBoundsOk` accept. -/
theorem assert_batch_bounds_refines {S : SysKey} {H : ShardHeaderList} {sv hv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSys h S sv) (hok : SysOk S)
    (hlc : LookupCountsOk S) (hh : RepHeaders h H hv)
    (ob : ObsFn W "StarkVerifier::assert_batch_bounds" [sv, hv] h r h' cs) :
    r = .field 1 ∧ batchBoundsOk S H = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsys, lok, hlok, crw, br, hr, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_batch_bounds».obs ob
  obtain ⟨pv, tv, cv, ov, iv, hsv, -, -, hc, -, -⟩ := hs
  rw [hsv] at hsys
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
  obtain ⟨rfl, hl1⟩ := lookups_ok_refines S.circuits hc hlc lok
  obtain ⟨ext, hcp1, Wt', hw, hw16, hge⟩ :=
    circuit_row_weights_refines S.circuits hc hlc hok.lookupArgCounts crw
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at br
  have hlen : Wt'.toL.length < 2 ^ 16 := by
    rw [← hge.length_eq, circuitRowWeights_len]
    exact hok.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hb'⟩ := batch_rows_refines H hw16 hlen hw
    (repHeaders_mono ext hh) (by unfold maxBatchRows; omega) br
  have hb := batchRowsOk_mono (circuitRowWeights S.circuits) Wt' H 0 0 hge (le_refl 0) hb'
  exact ⟨hr, by simp [batchBoundsOk, hl1, hcp1, hb]⟩

/-- **The batch-bounds leaf** (`BatchBoundsLeaf`) for keys whose lookup counts are `u16`
counts (`LookupCountsOk`, which `SysOk` does not record). -/
theorem batchBoundsLeaf_of_lookupCounts {S : SysKey} {H : ShardHeaderList}
    {sv hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : RepSys h S sv) (hok : SysOk S) (hlc : LookupCountsOk S) (hh : RepHeaders h H hv)
    (ob : ObsFn W "StarkVerifier::assert_batch_bounds" [sv, hv] h r h' cs) :
    Heap.Extends h h' ∧ (r = .field 1 → batchBoundsOk S H = 1) :=
  ⟨ob.heap_extends, fun _ => (assert_batch_bounds_refines hs hok hlc hh ob).2⟩

/-! ## Unsegmented-ROM single-shard gate (`assert_unsegmented_rom_shards_ok`) -/

private theorem fieldLength_name_bb :
    «Lists::length<Field>» = (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

private theorem headersLength_name_bb :
    «Lists::length<ProofDeserialize::ShardHeader>» =
      (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

private theorem fieldNodeEnum_eq_bb :
    «Lists::Node<Field>» = nodeEnumName .field := by
  decide +kernel

theorem node_is_neg_mult_refines {ns : SysNodeList} {i : Nat}
    {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hns : RepSysNodes h ns v) (hi : Canon i)
    (ob : ObsFn W "StarkVerifier::node_is_neg_mult" [v, natV i] h r h' cs) :
    h' = h ∧ i < (sysNodesL ns).length ∧ r = natV (if nodeIsNegMult ns i then 1 else 0) := by
  have hns' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
      (sysNodesL ns) v := hns
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_neg_mult».obs ob with
    ⟨_, _, _, elu, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, elu, enc, ez, hmul, -⟩ |
    ⟨_, _, _, elu, hneNeg, hneSub, hr, hh, -⟩
  · rw [lookupNode_name] at elu
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
    rw [← sysNodeLookup_get ns i hlt] at hn
    cases hnd : sysNodeLookup ns i with
    | neg a => exact ⟨hh, hlt, by simp [hr, nodeIsNegMult, hnd, natV]⟩
    | _ =>
      rw [hnd] at hn; simp only [RepSysNode] at hn
      try (obtain ⟨hn, -⟩ := hn)
      simp at hn
  · rw [lookupNode_name] at elu
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
    rw [← sysNodeLookup_get ns i hlt] at hn
    cases hnd : sysNodeLookup ns i with
    | sub z b =>
      rw [hnd] at hn
      obtain ⟨heq, hz, -⟩ := hn
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, _, hnc, hcc⟩ := node_const_opt_refines hns hz enc
      obtain ⟨rfl, rfl⟩ := tuple2 hnc
      obtain ⟨rfl, hh⟩ := fields_is_zero ez.erase
      rw [natV, mul_field] at hmul; cases hmul
      refine ⟨hh, hlt, ?_⟩
      unfold nodeIsNegMult; rw [hnd]
      cases hnz : sysNodeLookup ns z with
      | const c =>
        simp only [nodeConst, hnz] at hcc ⊢
        by_cases hc0 : c = 0
        · subst hc0; simp [natV]
        · have hc0F : (c : F) ≠ 0 := fun e => hc0
            (natCast_inj hcc (canon_of_lt (n := 0) (by omega)) (by simpa using e))
          simp [hc0, hc0F, natV]
      | _ => simp [nodeConst, hnz, natV]
    | _ =>
      rw [hnd] at hn; simp only [RepSysNode] at hn
      try (obtain ⟨hn, -⟩ := hn)
      simp at hn
  · rw [lookupNode_name] at elu
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
    rw [← sysNodeLookup_get ns i hlt] at hn
    refine ⟨hh, hlt, ?_⟩
    cases hnd : sysNodeLookup ns i with
    | neg _ => rw [hnd] at hn; exact absurd hn.1 (hneNeg _ rfl)
    | sub _ _ => rw [hnd] at hn; exact absurd hn.1 (hneSub _ rfl)
    | _ => simp [hr, nodeIsNegMult, hnd, natV]

theorem lookup_is_rom_pull_refines {ns : SysNodeList} {lk : SysLookup}
    {vn vl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hns : RepSysNodes h ns vn) (hlk : RepSysLookup h lk vl)
    (hargLen : lk.args.toL.length < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::lookup_is_rom_pull" [vn, vl] h r h' cs) :
    h' = h ∧ r = natV (if lookupIsRomPull ns lk then 1 else 0) := by
  obtain ⟨av, hlv, hm, ha⟩ := hlk
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_is_rom_pull».obs ob with
    ⟨_, _, _, _, hmk, eneg, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmk, eneg, hne0, ld0, ld1, ld2, enc0, enc1, elen3, hadd3, hmul01, hsub2, ez2, hmul2, haddw, hsubl, ezl, hmul3, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hmk, eneg, hne0, ld0, ld1, ld2, hneCons, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, hmk, eneg, hne0, ld0, ld1, hneCons, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, hmk, eneg, hne0, ld0, hneCons, hr, hh, -⟩
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -, hres⟩ := node_is_neg_mult_refines hns hm eneg
    have hnm : nodeIsNegMult ns lk.multNode = false := by
      cases hb : nodeIsNegMult ns lk.multNode
      · rfl
      · rw [hb] at hres; simp [natV] at hres
    exact ⟨hh, by simp [hr, lookupIsRomPull, lookupRomPullWidth, hnm, natV]⟩
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -, hres⟩ := node_is_neg_mult_refines hns hm eneg
    have hnm : nodeIsNegMult ns lk.multNode = true := by
      cases hb : nodeIsNegMult ns lk.multNode
      · rw [hb] at hres; simp [natV] at hres; exact absurd hres hne0
      · rfl
    obtain ⟨a0, r1, hargs0, rfl, ha0c, hr1⟩ := natL_cons ha ld0
    obtain ⟨a1, r2, rfl, rfl, ha1c, hr2⟩ := natL_cons hr1 ld1
    obtain ⟨a2, r3, rfl, rfl, _, hr3⟩ := natL_cons hr2 ld2
    obtain ⟨rfl, _, hnc0, hc0⟩ := node_const_opt_refines hns ha0c enc0
    obtain ⟨rfl, _, hnc1, hc1⟩ := node_const_opt_refines hns ha1c enc1
    obtain ⟨rfl, rfl⟩ := tuple2 hnc0
    obtain ⟨rfl, rfl⟩ := tuple2 hnc1
    rw [fieldLength_name_bb] at elen3
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hr3 elen3
    rw [add_field] at hadd3; cases hadd3
    rw [natV, natV, mul_field] at hmul01; cases hmul01
    rw [sub_field] at hsub2; cases hsub2
    obtain ⟨rfl, rfl⟩ := fields_is_zero ez2.erase
    rw [mul_field] at hmul2; cases hmul2
    rw [natV, add_field] at haddw; cases haddw
    rw [sub_field] at hsubl; cases hsubl
    obtain ⟨rfl, hh⟩ := fields_is_zero ezl.erase
    rw [mul_field] at hmul3; cases hmul3
    refine ⟨hh, ?_⟩
    have hr3len : natListLen r3 = r3.toL.length := by
      have aux : ∀ l : NatList, natListLen l = l.toL.length := fun l => by
        induction l with
        | nil => rfl
        | cons _ t ih => simp [natListLen, NatList.toL, ih]; omega
      exact aux r3
    have hr3lt : r3.toL.length < 2 ^ 16 := by rw [hargs0] at hargLen; simp [NatList.toL] at hargLen; omega
    unfold lookupIsRomPull lookupRomPullWidth
    simp only [hnm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hargs0, hr3len]
    cases hn0 : sysNodeLookup ns a0 <;> cases hn1 : sysNodeLookup ns a1 <;>
      simp only [nodeConst, hn0, hn1, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_zero] at hc0 hc1 ⊢
    case const.const c0 w =>
      have h2eq : ((c0 : F) - 2 = 0) ↔ c0 = 2 := by
        constructor
        · intro h0
          exact natCast_inj hc0 (canon_of_lt (n := 2) (by omega)) (by simpa using sub_eq_zero.mp h0)
        · rintro rfl; simp
      have hweq : ((w : F) + 3 - (3 + (r3.toL.length : F)) = 0) ↔ w + 3 = 3 + r3.toL.length := by
        have heq1 : (w : F) + 3 - (3 + (r3.toL.length : F)) = (w : F) - (r3.toL.length : F) := by ring
        rw [heq1]
        constructor
        · intro h0
          have hw := natCast_inj hc1 (canon_of_lt (by omega)) (sub_eq_zero.mp h0)
          omega
        · intro hw
          have : w = r3.toL.length := by omega
          subst this; simp
      by_cases h2 : c0 = 2 <;> by_cases hw : w + 3 = 3 + r3.toL.length
      · simp [h2, hw, hweq.2 hw, natV]
      · simp [h2, hw, mt hweq.1 hw, natV]
      · simp [h2, hw, mt h2eq.1 h2, natV]
      · simp [h2, hw, mt h2eq.1 h2, natV]
    all_goals simp [natV]
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -, -⟩ := node_is_neg_mult_refines hns hm eneg
    obtain ⟨a0, r1, hargs0, -, -, hr1⟩ := natL_cons ha ld0
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld1
    cases r2 with
    | nil => exact ⟨hh, by simp [hr, lookupIsRomPull, lookupRomPullWidth, hargs0, natV]⟩
    | cons _ _ =>
      rw [fieldNodeEnum_eq_bb] at hneCons
      rcases repList_load hr2 ld2 with ⟨hnil, _⟩ | ⟨_, _, _, _, _, heq, _, _⟩
      · simp [NatList.toL] at hnil
      · exact absurd heq (hneCons _ rfl)
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -, -⟩ := node_is_neg_mult_refines hns hm eneg
    obtain ⟨a0, r1, hargs0, -, -, hr1⟩ := natL_cons ha ld0
    cases r1 with
    | nil => exact ⟨hh, by simp [hr, lookupIsRomPull, lookupRomPullWidth, hargs0, natV]⟩
    | cons _ _ =>
      rw [fieldNodeEnum_eq_bb] at hneCons
      rcases repList_load hr1 ld1 with ⟨hnil, _⟩ | ⟨_, _, _, _, _, heq, _, _⟩
      · simp [NatList.toL] at hnil
      · exact absurd heq (hneCons _ rfl)
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -, -⟩ := node_is_neg_mult_refines hns hm eneg
    cases hargs : lk.args with
    | nil => exact ⟨hh, by simp [hr, lookupIsRomPull, lookupRomPullWidth, hargs, natV]⟩
    | cons _ _ =>
      rw [hargs] at ha
      rw [fieldNodeEnum_eq_bb] at hneCons
      rcases repList_load ha ld0 with ⟨hnil, _⟩ | ⟨_, _, _, _, _, heq, _, _⟩
      · simp [NatList.toL] at hnil
      · exact absurd heq (hneCons _ rfl)

theorem circuit_has_rom_pull_refines (lks : SysLookupList) :
    ∀ {ns : SysNodeList} {vn vl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysNodes h ns vn → RepSysLookups h lks vl →
      (∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16) →
      ObsFn W "StarkVerifier::circuit_has_rom_pull" [vn, vl] h r h' cs →
      h' = h ∧ r = natV (if circuitHasRomPull ns lks then 1 else 0) := by
  induction lks with
  | nil =>
    intro ns vn vl r h h' cs _ hl _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_has_rom_pull».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [hr, circuitHasRomPull, natV]⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro ns vn vl r h h' cs hns hl hlen ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_has_rom_pull».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, ld, e1, hr, hh, -⟩ | ⟨_, _, _, _, _, _, ld, e1, hne1, erec, -⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk, rest, he, hlk, -⟩ := lkL_cons hl ld; cases he
      obtain ⟨rfl, hres⟩ := lookup_is_rom_pull_refines hns hlk (hlen lk0 (by simp [lookupsL])) e1
      have htrue : lookupIsRomPull ns lk0 = true := by
        cases hb : lookupIsRomPull ns lk0
        · rw [hb] at hres; simp [natV] at hres
        · rfl
      exact ⟨hh, by simp [hr, circuitHasRomPull, htrue, natV]⟩
    · obtain ⟨lk, rest, he, hlk, hrest⟩ := lkL_cons hl ld; cases he
      obtain ⟨rfl, hres⟩ := lookup_is_rom_pull_refines hns hlk (hlen lk0 (by simp [lookupsL])) e1
      have hfalse : lookupIsRomPull ns lk0 = false := by
        cases hb : lookupIsRomPull ns lk0
        · rfl
        · rw [hb] at hres; simp [natV] at hres; exact absurd hres hne1
      obtain ⟨hh, hr⟩ := ih hns hrest (fun lk' hm => hlen lk' (by simp [lookupsL, hm])) erec
      exact ⟨hh, by simp [hr, circuitHasRomPull, hfalse]⟩

/-- Unconditional (no `NodesOk` needed!) soundness of `StarkVerifier::node_refs_main` returning `0`:
any accepting derivation returning `0` implies `nodeRefsMainFuel ns fuel i = false` for EVERY fuel. -/
private theorem node_refs_main_zero_le : ∀ (n : Nat) {ns : SysNodeList} {i : Nat}
    {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n → RepSysNodes h ns v → Canon i →
    ObsFn W "StarkVerifier::node_refs_main" [v, natV i] h r h' cs →
    (r = .field 0 ∨ r = .field 1) ∧
      (r = .field 0 → h' = h ∧ ∀ fuel, nodeRefsMainFuel ns fuel i = false)
  | n, ns, i, v, r, h, h', cs, hcs, hns, hi, ob => by
    have hns' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
        (sysNodesL ns) v := hns
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_refs_main».obs ob with
      ⟨_, _, _, _, _, _, _, elu, hsub1, ez1, -⟩ |
      ⟨_, _, _, _, _, _, elu, _, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, csA, csB, elu, ea, hne1, eb, hcalls⟩ |
      ⟨_, _, _, _, _, _, elu, _, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, csA, csB, elu, ea, hne1, eb, hcalls⟩ |
      ⟨_, _, _, _, _, _, elu, _, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, csA, csB, elu, ea, hne1, eb, hcalls⟩ |
      ⟨_, _, _, csA, elu, ea, hcalls⟩ |
      ⟨_, _, _, elu, hneV, hneA, hneS, hneM, hneN, hr, hh, -⟩
    · -- Var
      rw [lookupNode_name] at elu
      obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
      rw [← sysNodeLookup_get ns i hlt] at hn
      cases hnd : sysNodeLookup ns i with
      | var src off idx =>
        rw [hnd] at hn
        obtain ⟨heq, hsrc, -, -⟩ := hn
        simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        rw [natV, sub_field] at hsub1; cases hsub1
        obtain ⟨rfl, hh⟩ := fields_is_zero ez1.erase
        refine ⟨?_, fun hr0 => ⟨hh, fun fuel => ?_⟩⟩
        · by_cases h1 : (src : F) - 1 = 0 <;> simp [h1]
        · cases fuel with
          | zero => rfl
          | succ f =>
            unfold nodeRefsMainFuel; rw [hnd]
            have hne1 : src ≠ 1 := by
              rintro rfl; simp at hr0
            simp [hne1]
      | _ =>
        rw [hnd] at hn; simp only [RepSysNode] at hn
        try (obtain ⟨hn, -⟩ := hn)
        simp at hn
    · -- Add_n1
      exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
    · -- Add_other
      cases n with
      | zero => rw [hcalls] at hcs; simp at hcs
      | succ n' =>
        have hlenA : csA.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        have hlenB : csB.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        rw [lookupNode_name] at elu
        obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
        rw [← sysNodeLookup_get ns i hlt] at hn
        cases hnd : sysNodeLookup ns i with
        | add a b =>
          rw [hnd] at hn
          obtain ⟨heq, ha, hb⟩ := hn
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨hba, hfa⟩ := node_refs_main_zero_le n' hlenA hns ha ea
          obtain ⟨rfl, hfa'⟩ := hfa (hba.resolve_right hne1)
          obtain ⟨hbb, hfb⟩ := node_refs_main_zero_le n' hlenB hns hb eb
          refine ⟨hbb, fun hr0 => ?_⟩
          obtain ⟨hh, hfb'⟩ := hfb hr0
          refine ⟨hh, fun fuel => ?_⟩
          cases fuel with
          | zero => rfl
          | succ f => simp [nodeRefsMainFuel, hnd, hfa' f, hfb' f]
        | _ =>
          rw [hnd] at hn; simp only [RepSysNode] at hn
          try (obtain ⟨hn, -⟩ := hn)
          simp at hn
    · -- Sub_n1
      exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
    · -- Sub_other
      cases n with
      | zero => rw [hcalls] at hcs; simp at hcs
      | succ n' =>
        have hlenA : csA.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        have hlenB : csB.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        rw [lookupNode_name] at elu
        obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
        rw [← sysNodeLookup_get ns i hlt] at hn
        cases hnd : sysNodeLookup ns i with
        | sub a b =>
          rw [hnd] at hn
          obtain ⟨heq, ha, hb⟩ := hn
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨hba, hfa⟩ := node_refs_main_zero_le n' hlenA hns ha ea
          obtain ⟨rfl, hfa'⟩ := hfa (hba.resolve_right hne1)
          obtain ⟨hbb, hfb⟩ := node_refs_main_zero_le n' hlenB hns hb eb
          refine ⟨hbb, fun hr0 => ?_⟩
          obtain ⟨hh, hfb'⟩ := hfb hr0
          refine ⟨hh, fun fuel => ?_⟩
          cases fuel with
          | zero => rfl
          | succ f => simp [nodeRefsMainFuel, hnd, hfa' f, hfb' f]
        | _ =>
          rw [hnd] at hn; simp only [RepSysNode] at hn
          try (obtain ⟨hn, -⟩ := hn)
          simp at hn
    · -- Mul_n1
      exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
    · -- Mul_other
      cases n with
      | zero => rw [hcalls] at hcs; simp at hcs
      | succ n' =>
        have hlenA : csA.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        have hlenB : csB.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        rw [lookupNode_name] at elu
        obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
        rw [← sysNodeLookup_get ns i hlt] at hn
        cases hnd : sysNodeLookup ns i with
        | mul a b =>
          rw [hnd] at hn
          obtain ⟨heq, ha, hb⟩ := hn
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨hba, hfa⟩ := node_refs_main_zero_le n' hlenA hns ha ea
          obtain ⟨rfl, hfa'⟩ := hfa (hba.resolve_right hne1)
          obtain ⟨hbb, hfb⟩ := node_refs_main_zero_le n' hlenB hns hb eb
          refine ⟨hbb, fun hr0 => ?_⟩
          obtain ⟨hh, hfb'⟩ := hfb hr0
          refine ⟨hh, fun fuel => ?_⟩
          cases fuel with
          | zero => rfl
          | succ f => simp [nodeRefsMainFuel, hnd, hfa' f, hfb' f]
        | _ =>
          rw [hnd] at hn; simp only [RepSysNode] at hn
          try (obtain ⟨hn, -⟩ := hn)
          simp at hn
    · -- Neg
      cases n with
      | zero => rw [hcalls] at hcs; simp at hcs
      | succ n' =>
        have hlenA : csA.length ≤ n' := by rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
        rw [lookupNode_name] at elu
        obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
        rw [← sysNodeLookup_get ns i hlt] at hn
        cases hnd : sysNodeLookup ns i with
        | neg a =>
          rw [hnd] at hn
          obtain ⟨heq, ha⟩ := hn
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
          obtain ⟨rfl⟩ := heq
          obtain ⟨hba, hfa⟩ := node_refs_main_zero_le n' hlenA hns ha ea
          refine ⟨hba, fun hr0 => ?_⟩
          obtain ⟨hh, hfa'⟩ := hfa hr0
          refine ⟨hh, fun fuel => ?_⟩
          cases fuel with
          | zero => rfl
          | succ f => simp [nodeRefsMainFuel, hnd, hfa' f]
        | _ =>
          rw [hnd] at hn; simp only [RepSysNode] at hn
          try (obtain ⟨hn, -⟩ := hn)
          simp at hn
    · -- other
      rw [lookupNode_name] at elu
      obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns' elu
      rw [← sysNodeLookup_get ns i hlt] at hn
      refine ⟨.inl hr, fun _ => ⟨hh, fun fuel => ?_⟩⟩
      cases fuel with
      | zero => rfl
      | succ f =>
        cases hnd : sysNodeLookup ns i with
        | var _ _ _ => rw [hnd] at hn; exact absurd hn.1 (hneV _ rfl)
        | add _ _ => rw [hnd] at hn; exact absurd hn.1 (hneA _ rfl)
        | sub _ _ => rw [hnd] at hn; exact absurd hn.1 (hneS _ rfl)
        | mul _ _ => rw [hnd] at hn; exact absurd hn.1 (hneM _ rfl)
        | neg _ => rw [hnd] at hn; exact absurd hn.1 (hneN _ rfl)
        | _ => simp [nodeRefsMainFuel, hnd]

private theorem args_ref_main_zero_refines (args : NatList) :
    ∀ {ns : SysNodeList} {vn va r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysNodes h ns vn → RepNatList h args va →
      ObsFn W "StarkVerifier::args_ref_main" [vn, va] h r h' cs →
      (r = .field 0 ∨ r = .field 1) ∧ (r = .field 0 → h' = h ∧ argsRefMain ns args = false) := by
  induction args with
  | nil =>
    intro ns vn va r h h' cs _ ha ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::args_ref_main».obs ob with
      ⟨_, hr, hh, -⟩ | ⟨_, _, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, ld, -⟩
    · exact ⟨.inl hr, fun _ => ⟨hh, rfl⟩⟩
    · obtain ⟨_, _, he, -⟩ := natL_cons ha ld; cases he
    · obtain ⟨_, _, he, -⟩ := natL_cons ha ld; cases he
  | cons a0 rest0 ih =>
    intro ns vn va r h h' cs hns ha ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::args_ref_main».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, ld, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, ld, e1, hne1, erec, -⟩
    · cases natL_nil ha ld
    · exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
    · obtain ⟨a, rest, he, rfl, hac, hrest⟩ := natL_cons ha ld; cases he
      obtain ⟨hb1, hf1⟩ := node_refs_main_zero_le _ (le_refl _) hns hac e1
      obtain ⟨rfl, hf1'⟩ := hf1 (hb1.resolve_right hne1)
      obtain ⟨hbr, hfr⟩ := ih hns hrest erec
      refine ⟨hbr, fun hr0 => ?_⟩
      obtain ⟨hh, hfr'⟩ := hfr hr0
      exact ⟨hh, by simp [argsRefMain, nodeRefsMain, hf1' _, hfr']⟩

private theorem lookups_ref_main_arg_zero_refines (lks : SysLookupList) :
    ∀ {ns : SysNodeList} {vn vl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysNodes h ns vn → RepSysLookups h lks vl →
      ObsFn W "StarkVerifier::lookups_ref_main_arg" [vn, vl] h r h' cs →
      (r = .field 0 ∨ r = .field 1) ∧
        (r = .field 0 → h' = h ∧ lookupsRefMainArg ns lks = false) := by
  induction lks with
  | nil =>
    intro ns vn vl r h h' cs _ hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_ref_main_arg».obs ob with
      ⟨_, hr, hh, -⟩ | ⟨_, _, _, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, _, ld, -⟩
    · exact ⟨.inl hr, fun _ => ⟨hh, rfl⟩⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro ns vn vl r h h' cs hns hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_ref_main_arg».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, _, ld, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, ld, e1, hne1, erec, -⟩
    · cases lkL_nil hl ld
    · exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
    · obtain ⟨lk, rest, he, ⟨av, hlv, -, ha⟩, hrest⟩ := lkL_cons hl ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨-, rfl⟩ := hlv
      obtain ⟨hb1, hf1⟩ := args_ref_main_zero_refines lk0.args hns ha e1
      obtain ⟨rfl, hf1'⟩ := hf1 (hb1.resolve_right hne1)
      obtain ⟨hbr, hfr⟩ := ih hns hrest erec
      refine ⟨hbr, fun hr0 => ?_⟩
      obtain ⟨hh, hfr'⟩ := hfr hr0
      exact ⟨hh, by simp [lookupsRefMainArg, hf1', hfr']⟩

private theorem circuitMemsegWidth_bit_bb (ns : SysNodeList) :
    ∀ (lks : SysLookupList), (circuitMemsegWidth ns lks).fst = 0 ∨ (circuitMemsegWidth ns lks).fst = 1
  | .nil => .inl rfl
  | .cons lk rest => by
    unfold circuitMemsegWidth; dsimp only
    split_ifs with h
    · exact .inr (by simpa using h)
    · exact circuitMemsegWidth_bit_bb ns rest

private theorem circuit_has_unsegmented_rom_zero_refines {c : SysCircuit}
    {vc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuit h c vc)
    (hargLen : ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::circuit_has_unsegmented_rom" [vc] h r h' cs) :
    (r = .field 0 ∨ r = .field 1) ∧
      (r = .field 0 → h' = h ∧ circuitHasUnsegmentedRom c = false) := by
  obtain ⟨nv, zv, lv, hcv, -, -, -, -, -, cph, -, hns, -, hlks⟩ := hc
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_has_unsegmented_rom».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmk, emem, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk, emem, hne1, erom, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk, emem, hne1, erom, hneR, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmk, emem, hne1, erom, hneR, hnePh, emain, -⟩
  · rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, -, -, -, rfl, -, -, -, -, -⟩ := hmk
    obtain ⟨rfl, hmw, -⟩ := circuit_memseg_width_refines c.nodes c.lookups hns hlks emem
    obtain ⟨hmw1, -⟩ := tuple2 hmw
    have h1 : (circuitMemsegWidth c.nodes c.lookups).fst = 1 := by
      rcases circuitMemsegWidth_bit_bb c.nodes c.lookups with h0 | h1
      · rw [h0] at hmw1; simp [natV] at hmw1
      · exact h1
    exact ⟨.inl hr, fun _ => ⟨hh, by simp [circuitHasUnsegmentedRom, h1]⟩⟩
  · exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
  · rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, -, -, -, rfl, -, -, -, hph0, -⟩ := hmk
    have hph : c.prepHeight = 0 :=
      natCast_inj cph (canon_of_lt (n := 0) (by omega)) (by simpa using Value.field.inj hph0)
    obtain ⟨rfl, -, -⟩ := circuit_memseg_width_refines c.nodes c.lookups hns hlks emem
    obtain ⟨rfl, hrom⟩ := circuit_has_rom_pull_refines c.lookups hns hlks hargLen erom
    have hrf : circuitHasRomPull c.nodes c.lookups = false := by
      cases hb : circuitHasRomPull c.nodes c.lookups
      · rfl
      · rw [hb] at hrom; simp [natV] at hrom; exact absurd hrom hneR
    exact ⟨.inl hr, fun _ => ⟨hh, by simp [circuitHasUnsegmentedRom, hrf, hph]⟩⟩
  · rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, -, -, -, rfl, -, -, -, rfl, -⟩ := hmk
    obtain ⟨rfl, -, -⟩ := circuit_memseg_width_refines c.nodes c.lookups hns hlks emem
    obtain ⟨rfl, hrom⟩ := circuit_has_rom_pull_refines c.lookups hns hlks hargLen erom
    have hrf : circuitHasRomPull c.nodes c.lookups = false := by
      cases hb : circuitHasRomPull c.nodes c.lookups
      · rfl
      · rw [hb] at hrom; simp [natV] at hrom; exact absurd hrom hneR
    obtain ⟨hbm, hfm⟩ := lookups_ref_main_arg_zero_refines c.lookups hns hlks emain
    refine ⟨hbm, fun hr0 => ?_⟩
    obtain ⟨hh, hfm'⟩ := hfm hr0
    exact ⟨hh, by simp [circuitHasUnsegmentedRom, hrf, hfm']⟩

private theorem sys_has_unsegmented_rom_zero_refines (C : SysCircuitList) :
    ∀ {vc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysCircuits h C vc →
      (∀ c ∈ circuitsL C, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16) →
      ObsFn W "StarkVerifier::sys_has_unsegmented_rom" [vc] h r h' cs →
      (r = .field 0 ∨ r = .field 1) ∧
        (r = .field 0 → h' = h ∧ sysHasUnsegmentedRom C = false) := by
  induction C with
  | nil =>
    intro vc r h h' cs hc _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_unsegmented_rom».obs ob with
      ⟨_, hr, hh, -⟩ | ⟨_, _, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, ld, -⟩
    · exact ⟨.inl hr, fun _ => ⟨hh, rfl⟩⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
  | cons c0 rest0 ih =>
    intro vc r h h' cs hc hArgs ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_unsegmented_rom».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, ld, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, ld, e1, hne1, erec, -⟩
    · cases circL_nil hc ld
    · exact ⟨.inr hr, fun h0 => by rw [hr] at h0; exact (zero_ne_one_F (Value.field.inj h0).symm).elim⟩
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      obtain ⟨hb1, hf1⟩ := circuit_has_unsegmented_rom_zero_refines hcc
        (hArgs c0 (by simp [circuitsL])) e1
      obtain ⟨rfl, hf1'⟩ := hf1 (hb1.resolve_right hne1)
      obtain ⟨hbr, hfr⟩ := ih hrest (fun c' hm => hArgs c' (by simp [circuitsL, hm])) erec
      refine ⟨hbr, fun hr0 => ?_⟩
      obtain ⟨hh, hfr'⟩ := hfr hr0
      exact ⟨hh, by simp [sysHasUnsegmentedRom, hf1', hfr']⟩

/-- **`StarkVerifier::assert_unsegmented_rom_shards_ok(circuits, headers)`** refines
`CompressWrapPure.assertUnsegmentedRomShardsOk` unconditionally (no `NodesOk` needed). -/
theorem assert_unsegmented_rom_shards_ok_refines
    {C : SysCircuitList} {H : ShardHeaderList}
    {vc vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuits h C vc) (hh : RepHeaders h H vh)
    (hlen : (headersL H).length < 2 ^ 56)
    (hArgs : ∀ c ∈ circuitsL C, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::assert_unsegmented_rom_shards_ok" [vc, vh] h r h' cs) :
    r = .field 1 ∧ h' = h ∧ assertUnsegmentedRomShardsOk C H = 1 := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_unsegmented_rom_shards_ok».obs ob with
    ⟨_, _, _, _, _, _, elen, hsub, ez, hr, hh', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, elen, hsub, ez, _, esys, h0, hr, hh', -⟩
  · rw [headersLength_name_bb] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh elen
    rw [sub_field] at hsub; cases hsub
    obtain ⟨hv, rfl⟩ := fields_is_zero ez.erase
    have h1 : ((headersL H).length : F) = 1 := by
      by_contra hne
      have : ((headersL H).length : F) - 1 ≠ 0 := sub_ne_zero.mpr hne
      simp [this] at hv
    have hn1 : (headersL H).length = 1 :=
      natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa using h1)
    exact ⟨hr, hh', by unfold assertUnsegmentedRomShardsOk; simp [shardHeaderListLen_eq, hn1]⟩
  · rw [headersLength_name_bb] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh elen
    rw [sub_field] at hsub; cases hsub
    obtain ⟨rfl, rfl⟩ := fields_is_zero ez.erase
    obtain ⟨-, hf⟩ := sys_has_unsegmented_rom_zero_refines C hc hArgs esys
    obtain ⟨rfl, hf'⟩ := hf h0
    exact ⟨hr, hh', by unfold assertUnsegmentedRomShardsOk; split <;> simp [hf']⟩

end Refine.StarkVerifier
