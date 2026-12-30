import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRows
import IxCCAiur.Compression.Refine.SysDes.VkJumpLookup
import IxCCAiur.Compression.WireBridge.UnsegRomMirror
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The batch bounds leaf & admission-parity gates (`Refine.StarkVerifier.BoundsBatch`)

`shard_rows`, `batch_rows`, `lookups_ok`, `assert_batch_bounds`, `assert_no_forbidden_memseg`,
and `assert_unsegmented_rom_shards_ok` against `CompressWrapPure`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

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
  obtain ⟨ext, hcp1, hw, hw16⟩ := circuit_row_weights_refines S.circuits hc hok.circuitOk crw
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at br
  have hlen : (circuitRowWeights S.circuits).toL.length < 2 ^ 16 := by
    rw [circuitRowWeights_len]
    exact hok.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hb⟩ := batch_rows_refines H hw16 hlen hw
    (repHeaders_mono ext hh) (by unfold maxBatchRows; omega) br
  exact ⟨hr, by simp [batchBoundsOk, hl1, hcp1, hb]⟩

/-- **The batch-bounds leaf** (`BatchBoundsLeaf`) for keys whose lookup counts are `u16`
counts (`LookupCountsOk`). -/
theorem batchBoundsLeaf_of_lookupCounts {S : SysKey} {H : ShardHeaderList}
    {sv hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : RepSys h S sv) (hok : SysOk S) (hlc : LookupCountsOk S) (hh : RepHeaders h H hv)
    (ob : ObsFn W "StarkVerifier::assert_batch_bounds" [sv, hv] h r h' cs) :
    Heap.Extends h h' ∧ (r = .field 1 → batchBoundsOk S H = 1) :=
  ⟨ob.heap_extends, fun _ => (assert_batch_bounds_refines hs hok hlc hh ob).2⟩

/-! ## Local helpers for `assert_no_forbidden_memseg` & `assert_unsegmented_rom_shards_ok` -/

private theorem headersLength_name_bb :
    «Lists::length<ProofDeserialize::ShardHeader>» =
      (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

private theorem bit_eq1_bb {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 1 ↔ b = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem bit_ne1_bb {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 1 ↔ b ≠ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem bit_eq0_bb {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 0 ↔ b = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem bit_ne0_bb {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 0 ↔ b ≠ 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem canon16_bb {n : Nat} (h : n < 2 ^ 16) : Canon n :=
  canon_of_lt (by omega)

private theorem bit_sub1_natV_bb {b : Nat} (hb : b ≤ 1) {v : SourceValue F}
    (h : evalBinOp .sub (.field 1 : SourceValue F) (natV b) = .ok v) : v = natV (1 - b) := by
  simp only [natV, sub_field, Except.ok.injEq] at h
  rw [← h, natV]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem bit_or_eq_bb {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (1 - a) * (1 - b) = if a == 1 || b == 1 then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem affAsConst_fst_le_bb (oa : OptAff) : (affAsConst oa).fst ≤ 1 := by
  cases oa with
  | none => simp [affAsConst]
  | some _ ts => cases ts <;> simp [affAsConst]

private theorem fieldLt16_le_one_bb (x : Nat) : fieldLt16 x ≤ 1 := by
  unfold fieldLt16; split <;> omega

private theorem fieldLeU24_le_one_bb (x : Nat) : fieldLeU24 x ≤ 1 := by
  unfold fieldLeU24; split <;> omega

private theorem fieldLeU24_eq_one_iff_bb {x : Nat} : fieldLeU24 x = 1 ↔ x ≤ 16777216 := by
  unfold fieldLeU24; split <;> simp_all

private theorem glIsZero_add_glEq1_le_one_bb {x : Nat} (hx : Canon x) :
    glIsZero x + glEq x 1 ≤ 1 := by
  have h0 := glIsZero_canon_iff hx
  have h1 := glEq_canon_iff hx (canon_of_lt (n := 1) (by omega))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one x) with e1 | e1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one x 1) with e2 | e2
  · omega
  · omega
  · omega
  · have hx0 : x = 0 := h0.mp e1
    have hx1 : x = 1 := h1.mp e2
    omega

private theorem lkL_not_nil_bb {h : Heap F} {l : SysLookupList} {v w : SourceValue F}
    (hl : RepSysLookups h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 0 →
      w ≠ .construct «Lists::Node<SystemDeserialize::SysLookup>» "Nil" vs) :
    ∃ x l', l = .cons x l' := by
  unfold RepSysLookups at hl
  rw [lookupNodeEnum_eq] at hl
  rcases repList_load hl ld with ⟨-, rfl⟩ | ⟨_, _, _, _, he, -, -, -⟩
  · exact absurd rfl (hne [] rfl)
  · cases l with
    | nil => simp [lookupsL] at he
    | cons x l' => exact ⟨x, l', rfl⟩

private theorem circuitMemsegWidth_fst_le_bb (circ : SysCircuit) (affsRev : OptAffList) :
    (circuitMemsegWidth circ affsRev).fst ≤ 1 := by
  unfold circuitMemsegWidth; dsimp only
  split
  · simp
  · split
    · simp
    · split
      · split
        · simp
        · split <;> (split <;> simp)
      · split
        · simp
        · split
          · split <;> simp
          · split <;> simp

private theorem natListLookup_eq_get_bb : ∀ (xs : NatList) {i : Nat} (h : i < xs.toL.length),
    natListLookup xs i = xs.toL[i]'h
  | .nil, _, h => by simp [NatList.toL] at h
  | .cons _ _, 0, _ => rfl
  | .cons _ rest, i + 1, h => by
    have h' : i < rest.toL.length := by simp only [NatList.toL, List.length_cons] at h; omega
    exact natListLookup_eq_get_bb rest h'

/-! ## `VkDigest::prior`, `build_refs_main`, `args_ref_main`, `lookups_ref_main_arg` -/

/-- **`VkDigest::prior(xs, n, child)`** refines `CompressWrapPure.priorNat`. -/
theorem prior_nat_refines {xs : NatList} {n child : Nat} {xv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon n) (hc : Canon child) (hxs : RepNatList h xs xv)
    (ob : ObsFn W "VkDigest::prior" [xv, natV n, natV child] h r h' cs) :
    h' = h ∧ child < n ∧ r = natV (priorNat xs n child) ∧
      (∃ hb : n - 1 - child < xs.toL.length, priorNat xs n child = xs.toL[n - 1 - child]) := by
  obtain ⟨_, _, _, _, _, _, cmp, eq, subOne, subChild, lookup, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«VkDigest::prior».obs ob
  obtain ⟨-, -, hltV, rfl⟩ := less_than_fields cmp.erase
  have hlt : child < n := by
    have hv := flag_one (hltV.symm.trans eq)
    rw [val_natCast hc, val_natCast hn] at hv
    exact hv
  obtain rfl := Refine.VkDigest.subNat (a := n) (b := 1) (by omega) (by simpa [natV] using subOne)
  obtain rfl := Refine.VkDigest.subNat (a := n - 1) (b := child) (by omega) subChild
  have hj : Canon (n - 1 - child) := by unfold Canon at hn ⊢; omega
  obtain ⟨rfl, hb, ⟨rfl, -⟩⟩ := Refine.VkDigest.lookup_jumps 12 (by decide) hj hxs lookup
  have hpr : priorNat xs n child = xs.toL[n - 1 - child] := by
    simp only [priorNat, hlt, ↓reduceIte, natListLookup_eq_get_bb xs hb]
  exact ⟨rfl, hlt, by rw [hpr], ⟨hb, hpr⟩⟩

private def refsMainVal (acc : NatList) (idx : Nat) (nd : SysNode) : Nat :=
  match nd with
  | .var src _ _ => if src == 1 then 1 else 0
  | .add a b | .sub a b | .mul a b =>
    if priorNat acc idx a == 1 || priorNat acc idx b == 1 then 1 else 0
  | .neg a => priorNat acc idx a
  | _ => 0

private theorem buildRefsMain_cons_eq (nd : SysNode) (rest : SysNodeList) (acc : NatList) (idx : Nat) :
    buildRefsMain (.cons nd rest) acc idx = buildRefsMain rest (.cons (refsMainVal acc idx nd) acc) (idx + 1) := by
  cases nd <;> simp [buildRefsMain, refsMainVal]

/-- **`StarkVerifier::build_refs_main(nodes, acc, idx)`** refines `CompressWrapPure.buildRefsMain`. -/
theorem build_refs_main_refines (nodes : SysNodeList) :
    ∀ {acc : NatList} {idx : Nat} {nv accv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      idx + (sysNodesL nodes).length < 2 ^ 16 →
      RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
      RepNatList h acc accv → (∀ b ∈ acc.toL, b ≤ 1) →
      ObsFn W "StarkVerifier::build_refs_main" [nv, accv, natV idx] h r h' cs →
      Heap.Extends h h' ∧ RepNatList h' (buildRefsMain nodes acc idx) r ∧
        (∀ b ∈ (buildRefsMain nodes acc idx).toL, b ≤ 1) := by
  induction nodes with
  | nil =>
    intro acc idx nv accv r h h' cs _ hns _ hacc hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_refs_main».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hacc, hb⟩
    | Cons => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := sysNodeL_cons hns ld; cases he
  | cons nd rest ih =>
    intro acc idx nv accv r h h' cs hbound hns hdag hacc hb ob
    have hidx16 : idx < 2 ^ 16 := by simp [sysNodesL] at hbound; omega
    have hdag0 : NodeDagOk nd := hdag nd (by simp [sysNodesL])
    have hdagR : ∀ n ∈ sysNodesL rest, NodeDagOk n := fun n hm => hdag n (by simp [sysNodesL, hm])
    let rVal : Nat := refsMainVal acc idx nd
    have hSeg : ∀ {e0 e1 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_refs_main».Seg_cgxsixsr
          e0 e1 nv accv (natV idx) m0 vres m1 cs1 →
        RepSysNode m0 nd e0 → RepNatList m0 acc accv →
        m1 = m0 ∧ vres = natV rVal ∧ rVal ≤ 1 := by
      intro e0 e1 m0 vres m1 cs1 sg hnd0 hacc0
      cases sg with
      | Var =>
        rename_i heq hsub ez _
        cases nd with
        | var s o ix =>
          obtain ⟨hv, hsc, -, -⟩ := hnd0
          rw [heq] at hv
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, -, -⟩ := hv
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
          rw [glIsZero_sub_eq_glEq]
          have h1 := glEq_canon_iff hsc (canon_of_lt (n := 1) (by omega))
          have hEq : glEq s 1 = if s == 1 then 1 else 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one s 1) with e | e <;>
              simp [e] at h1 ⊢ <;> simp [h1]
          exact ⟨rfl, by simp [rVal, refsMainVal, hEq], by dsimp only [rVal, refsMainVal]; split <;> omega⟩
        | _ =>
          exfalso; first | (obtain ⟨hv, -⟩ := hnd0; exact ctor_ne (by decide) (hv.symm.trans heq))
                         | exact ctor_ne (by decide) (hnd0.symm.trans heq)
      | Add =>
        rename_i _ heq epa h1a epb h1b hmul h1m _
        cases nd with
        | add a b =>
          obtain ⟨hv, -, -⟩ := hnd0
          rw [heq] at hv
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ha16, hb16⟩ := hdag0
          obtain ⟨rfl, -, rfl, ⟨hba, hea⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb ha16) hacc0 epa
          obtain ⟨rfl, -, rfl, ⟨hbb, heb⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb hb16) hacc0 epb
          have haLe : priorNat acc idx a ≤ 1 := hea ▸ hb _ (List.getElem_mem hba)
          have hbLe : priorNat acc idx b ≤ 1 := heb ▸ hb _ (List.getElem_mem hbb)
          obtain rfl := bit_sub1_natV_bb haLe h1a
          obtain rfl := bit_sub1_natV_bb hbLe h1b
          obtain rfl := byte_mul_natV hmul
          obtain rfl := bit_sub1_natV_bb (bit_mul_le_one (by omega) (by omega)) h1m
          exact ⟨rfl, by simp [rVal, refsMainVal, bit_or_eq_bb haLe hbLe], by dsimp only [rVal, refsMainVal]; split <;> omega⟩
        | _ =>
          exfalso; first | (obtain ⟨hv, -⟩ := hnd0; exact ctor_ne (by decide) (hv.symm.trans heq))
                         | exact ctor_ne (by decide) (hnd0.symm.trans heq)
      | Sub =>
        rename_i _ _ heq epa h1a epb h1b hmul h1m _
        cases nd with
        | sub a b =>
          obtain ⟨hv, -, -⟩ := hnd0
          rw [heq] at hv
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ha16, hb16⟩ := hdag0
          obtain ⟨rfl, -, rfl, ⟨hba, hea⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb ha16) hacc0 epa
          obtain ⟨rfl, -, rfl, ⟨hbb, heb⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb hb16) hacc0 epb
          have haLe : priorNat acc idx a ≤ 1 := hea ▸ hb _ (List.getElem_mem hba)
          have hbLe : priorNat acc idx b ≤ 1 := heb ▸ hb _ (List.getElem_mem hbb)
          obtain rfl := bit_sub1_natV_bb haLe h1a
          obtain rfl := bit_sub1_natV_bb hbLe h1b
          obtain rfl := byte_mul_natV hmul
          obtain rfl := bit_sub1_natV_bb (bit_mul_le_one (by omega) (by omega)) h1m
          exact ⟨rfl, by simp [rVal, refsMainVal, bit_or_eq_bb haLe hbLe], by dsimp only [rVal, refsMainVal]; split <;> omega⟩
        | _ =>
          exfalso; first | (obtain ⟨hv, -⟩ := hnd0; exact ctor_ne (by decide) (hv.symm.trans heq))
                         | exact ctor_ne (by decide) (hnd0.symm.trans heq)
      | Mul =>
        rename_i _ _ _ heq epa h1a epb h1b hmul h1m _
        cases nd with
        | mul a b =>
          obtain ⟨hv, -, -⟩ := hnd0
          rw [heq] at hv
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ha16, hb16⟩ := hdag0
          obtain ⟨rfl, -, rfl, ⟨hba, hea⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb ha16) hacc0 epa
          obtain ⟨rfl, -, rfl, ⟨hbb, heb⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb hb16) hacc0 epb
          have haLe : priorNat acc idx a ≤ 1 := hea ▸ hb _ (List.getElem_mem hba)
          have hbLe : priorNat acc idx b ≤ 1 := heb ▸ hb _ (List.getElem_mem hbb)
          obtain rfl := bit_sub1_natV_bb haLe h1a
          obtain rfl := bit_sub1_natV_bb hbLe h1b
          obtain rfl := byte_mul_natV hmul
          obtain rfl := bit_sub1_natV_bb (bit_mul_le_one (by omega) (by omega)) h1m
          exact ⟨rfl, by simp [rVal, refsMainVal, bit_or_eq_bb haLe hbLe], by dsimp only [rVal, refsMainVal]; split <;> omega⟩
        | _ =>
          exfalso; first | (obtain ⟨hv, -⟩ := hnd0; exact ctor_ne (by decide) (hv.symm.trans heq))
                         | exact ctor_ne (by decide) (hnd0.symm.trans heq)
      | Neg =>
        rename_i _ _ _ _ heq epa _
        cases nd with
        | neg a =>
          obtain ⟨hv, -⟩ := hnd0
          rw [heq] at hv
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          subst hv
          obtain ⟨rfl, -, rfl, ⟨hba, hea⟩⟩ := prior_nat_refines (canon16_bb hidx16) (canon16_bb hdag0) hacc0 epa
          have haLe : priorNat acc idx a ≤ 1 := hea ▸ hb _ (List.getElem_mem hba)
          exact ⟨rfl, rfl, haLe⟩
        | _ =>
          exfalso; first | (obtain ⟨hv, -⟩ := hnd0; exact ctor_ne (by decide) (hv.symm.trans heq))
                         | exact ctor_ne (by decide) (hnd0.symm.trans heq)
      | other =>
        rename_i hnv hna hnsub hnm hnn hr hh _
        cases nd with
        | var s o c => obtain ⟨hv, -⟩ := hnd0; exact (hnv [natV s, natV o, natV c] rfl hv).elim
        | add a b => obtain ⟨hv, -⟩ := hnd0; exact (hna [natV a, natV b] rfl hv).elim
        | sub a b => obtain ⟨hv, -⟩ := hnd0; exact (hnsub [natV a, natV b] rfl hv).elim
        | mul a b => obtain ⟨hv, -⟩ := hnd0; exact (hnm [natV a, natV b] rfl hv).elim
        | neg a => obtain ⟨hv, -⟩ := hnd0; exact (hnn [natV a] rfl hv).elim
        | const _ | pub _ | isFirstRow | isLastRow | isTransition =>
          subst hr hh; exact ⟨rfl, rfl, by simp [rVal, refsMainVal]⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_refs_main».obs ob with
    | Nil => rename_i ld _ _ _; cases sysNodeL_nil hns ld
    | Cons =>
      rename_i ld seg hmCons hadd rec _
      obtain ⟨nd', rest', he, hnd, hrest⟩ := sysNodeL_cons hns ld; cases he
      obtain ⟨hm1, rfl, hrLe⟩ := hSeg seg hnd hacc
      cases hm1
      subst hmCons
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      have eCons := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Cons" [natV rVal, accv])
      have hb1 : ∀ b ∈ (NatList.cons rVal acc).toL, b ≤ 1 := by
        intro b hm; simp only [NatList.toL, List.mem_cons] at hm
        rcases hm with rfl | hm; exact hrLe; exact hb b hm
      obtain ⟨ext, hres, hbRes⟩ := ih (idx := idx + 1) (by simp [sysNodesL] at hbound; omega)
        (repSysNodes_mono eCons hrest) hdagR
        (natL_store_cons (canon_of_lt (by omega)) hacc) hb1 rec
      rw [buildRefsMain_cons_eq]; exact ⟨eCons.trans ext, hres, hbRes⟩

/-- **`StarkVerifier::args_ref_main(refs_rev, nc, args)`** refines `CompressWrapPure.argsRefMain`. -/
theorem args_ref_main_refines (args : NatList) :
    ∀ {refsRev : NatList} {nc : Nat} {rv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      nc < 2 ^ 16 → (∀ a ∈ args.toL, a < 2 ^ 16) →
      RepNatList h refsRev rv → (∀ b ∈ refsRev.toL, b ≤ 1) → RepNatList h args av →
      ObsFn W "StarkVerifier::args_ref_main" [rv, natV nc, av] h r h' cs →
      h' = h ∧ r = natV (argsRefMain refsRev nc args) ∧ argsRefMain refsRev nc args ≤ 1 := by
  induction args with
  | nil =>
    intro refsRev nc rv av r h h' cs _ _ _ _ hargs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::args_ref_main».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨rfl, rfl, by simp [argsRefMain]⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hargs ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hargs ld; cases he
  | cons a0 rest ih =>
    intro refsRev nc rv av r h h' cs hnc ha16 hrv hb hargs ob
    have ha0 : a0 < 2 ^ 16 := ha16 a0 (by simp [NatList.toL])
    have hrest16 : ∀ a ∈ rest.toL, a < 2 ^ 16 := fun a hm => ha16 a (by simp [NatList.toL, hm])
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::args_ref_main».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hargs ld
    | Cons_n1 =>
      rename_i ld ep hr hh _
      obtain ⟨a', rest', he, rfl, -, -⟩ := natL_cons hargs ld; cases he
      obtain ⟨rfl, -, hp1, ⟨hba, hea⟩⟩ := prior_nat_refines (canon16_bb hnc) (canon16_bb ha0) hrv ep
      have h1 : priorNat refsRev nc a0 = 1 :=
        (bit_eq1_bb (hea ▸ hb _ (List.getElem_mem hba))).mp hp1.symm
      subst hr hh
      exact ⟨rfl, by simp [argsRefMain, h1, natV], by simp [argsRefMain, h1]⟩
    | Cons_other =>
      rename_i ld ep hne rec _
      obtain ⟨a', rest', he, rfl, -, hrest⟩ := natL_cons hargs ld; cases he
      obtain ⟨rfl, -, rfl, ⟨hba, hea⟩⟩ := prior_nat_refines (canon16_bb hnc) (canon16_bb ha0) hrv ep
      have hne1 : priorNat refsRev nc a0 ≠ 1 :=
        (bit_ne1_bb (hea ▸ hb _ (List.getElem_mem hba))).mp hne
      obtain ⟨rfl, hr, hle⟩ := ih hnc hrest16 hrv hb hrest rec
      exact ⟨rfl, by simpa [argsRefMain, hne1] using hr, by simpa [argsRefMain, hne1] using hle⟩

/-- **`StarkVerifier::lookups_ref_main_arg(refs_rev, nc, lks)`** refines
`CompressWrapPure.lookupsRefMainArg`. -/
theorem lookups_ref_main_arg_refines (lks : SysLookupList) :
    ∀ {refsRev : NatList} {nc : Nat} {rv lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      nc < 2 ^ 16 → (∀ lk ∈ lookupsL lks, ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
      RepNatList h refsRev rv → (∀ b ∈ refsRev.toL, b ≤ 1) → RepSysLookups h lks lv →
      ObsFn W "StarkVerifier::lookups_ref_main_arg" [rv, natV nc, lv] h r h' cs →
      h' = h ∧ r = natV (lookupsRefMainArg refsRev nc lks) ∧ lookupsRefMainArg refsRev nc lks ≤ 1 := by
  induction lks with
  | nil =>
    intro refsRev nc rv lv r h h' cs _ _ _ _ hlks ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_ref_main_arg».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨rfl, rfl, by simp [lookupsRefMainArg]⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
  | cons lk0 rest ih =>
    intro refsRev nc rv lv r h h' cs hnc hlk16 hrv hb hlks ob
    have ha0 : ∀ a ∈ lk0.args.toL, a < 2 ^ 16 := hlk16 lk0 (by simp [lookupsL])
    have hrest16 : ∀ lk ∈ lookupsL rest, ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
      fun lk hm => hlk16 lk (by simp [lookupsL, hm])
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_ref_main_arg».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hlks ld
    | Cons_n1 =>
      rename_i ld earm hr hh _
      obtain ⟨lk', rest', he, ⟨av, hlv, -, ha⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨-, rfl⟩ := hlv
      obtain ⟨rfl, hr1, hle⟩ := args_ref_main_refines lk0.args hnc ha0 hrv hb ha earm
      have h1 : argsRefMain refsRev nc lk0.args = 1 := (bit_eq1_bb hle).mp hr1.symm
      subst hr hh
      exact ⟨rfl, by simp [lookupsRefMainArg, h1, natV], by simp [lookupsRefMainArg, h1]⟩
    | Cons_other =>
      rename_i ld earm hne rec _
      obtain ⟨lk', rest', he, ⟨av, hlv, -, ha⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨-, rfl⟩ := hlv
      obtain ⟨rfl, rfl, hle⟩ := args_ref_main_refines lk0.args hnc ha0 hrv hb ha earm
      have hne1 : argsRefMain refsRev nc lk0.args ≠ 1 := (bit_ne1_bb hle).mp hne
      obtain ⟨rfl, hr, hleR⟩ := ih hnc hrest16 hrv hb hrest rec
      exact ⟨rfl, by simpa [lookupsRefMainArg, hne1] using hr, by simpa [lookupsRefMainArg, hne1] using hleR⟩

/-! ## `assert_no_forbidden_memseg` (F58 + F59) -/

/-- **`StarkVerifier::circuit_forbidden_memseg_loop(...)`** refines
`CompressWrapPure.circuitForbiddenMemsegLoop`. -/
theorem circuit_forbidden_memseg_loop_refines (lks : SysLookupList) :
    ∀ {nodes : SysNodeList} {nc : Nat} {zeros : NatList} {affsRev : OptAffList}
      {checkDyn hasF : Nat} {facts : BoolFacts}
      {nv zv av lkv fv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      nc < 2 ^ 16 → (optAffsL affsRev).length = nc → checkDyn ≤ 1 → hasF ≤ 1 →
      RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
      RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
      RepOptAffList h affsRev av → RepSysLookups h lks lkv →
      (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
      (hasF = 1 → RepBoolFacts h facts fv) →
      ObsFn W "StarkVerifier::circuit_forbidden_memseg_loop"
        [nv, natV nc, zv, av, lkv, natV checkDyn, natV hasF, fv] h r h' cs →
      Heap.Extends h h' ∧
        r = natV (circuitForbiddenMemsegLoop nodes nc zeros affsRev lks checkDyn hasF facts) ∧
        circuitForbiddenMemsegLoop nodes nc zeros affsRev lks checkDyn hasF facts ≤ 1 := by
  induction lks with
  | nil =>
    intro nodes nc zeros affsRev checkDyn hasF facts nv zv av lkv fv r h h' cs
      _ _ _ _ _ _ _ _ _ hlks _ _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_forbidden_memseg_loop».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl, by simp [circuitForbiddenMemsegLoop]⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_Nil => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_Cons_n1_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_Cons_n1_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_Cons_other_n0 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_Cons_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_Cons_other_other_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
  | cons lk0 rest ih =>
    intro nodes nc zeros affsRev checkDyn hasF facts nv zv av lkv fv r h h' cs
      hnc hlen hcd hhasF hns hdag hzs hz16 hav hlks hlk16 hfacts ob
    have hlk0 := hlk16 lk0 (by simp [lookupsL])
    have hrest16 : ∀ lk ∈ lookupsL rest, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
      fun lk hm => hlk16 lk (by simp [lookupsL, hm])
    have hSegF : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_forbidden_memseg_loop».Seg_ufetcmji
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 nv (natV nc) zv av lkv (natV checkDyn) (natV hasF) fv
          m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        (hasF = 1 → RepBoolFacts m0 facts fv) →
        Heap.Extends m0 m1 ∧
          RepBoolFacts m1 (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) vres := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 vres m1 cs1 sg hns0 hzs0 hav0 hfacts0
      cases sg with
      | n1 =>
        rename_i hf1 hr hh _
        have h1 : hasF = 1 := (bit_eq1_bb hhasF).mp hf1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp only [h1, beq_self_eq_true, ↓reduceIte]; exact hfacts0 h1⟩
      | other =>
        rename_i hfNe ebbf _
        have hne : hasF ≠ 1 := (bit_ne1_bb hhasF).mp hfNe
        obtain ⟨ext, hbf⟩ := build_bool_facts_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebbf
        exact ⟨ext, by simp only [hne, beq_iff_eq, ↓reduceIte]; exact hbf⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_forbidden_memseg_loop».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hlks ld
    | Cons_n1 =>
      rename_i ld epa eac ez0 hm0 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, -⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      have hm := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hm1 : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd = 1 :=
        (bit_eq1_bb (bit_mul_le_one hmcF (glIsZero_le_one _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF hm1
      obtain ⟨ext, hr, hle⟩ := ih hnc hlen hcd hhasF hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts =
          circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn hasF facts := by
        rw [circuitForbiddenMemsegLoop]; simp [h1, h2]
      rw [hcurEq]; exact ⟨ext, hr, hle⟩
    | Cons_other_Nil =>
      rename_i ld epa eac ez0 hm0 hne0 ldA hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      have hnil := natL_nil ha0 ldA
      subst hr hh
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts = 1 := by
        rw [circuitForbiddenMemsegLoop]; dsimp only; rw [hnot0, hnil]; rfl
      rw [hcurEq]; exact ⟨Heap.Extends.refl _, rfl, le_refl 1⟩
    | Cons_other_Cons_n1_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 ldA epa0 eac0 hsub16 ez16 hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨ec0, rfl⟩ := tuple2 et0
      have hc0_1 : (affAsConst (priorAff affsRev nc a0)).fst = 1 :=
        (bit_eq1_bb (affAsConst_fst_le_bb _)).mp ec0.symm
      rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl, natV_glSub] at hsub16; cases hsub16
      obtain ⟨rfl, he16⟩ := fields_is_zero_natV ez16; rw [glIsZero_sub_eq_glEq] at he16
      have h16 : glEq (affAsConst (priorAff affsRev nc a0)).snd 16 = 1 :=
        (bit_eq1_bb (glEq_le_one _ _)).mp he16.symm
      subst hr hh
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts = 1 := by
        rw [circuitForbiddenMemsegLoop]; dsimp only; rw [hnot0, hargsEq]; simp [hc0_1, h16]
      rw [hcurEq]; exact ⟨Heap.Extends.refl _, rfl, le_refl 1⟩
    | Cons_other_Cons_n1_other =>
      rename_i ld epa eac ez0 hm0 hne0 ldA epa0 eac0 hsub16 ez16 hne16 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨ec0, rfl⟩ := tuple2 et0
      have hc0_1 : (affAsConst (priorAff affsRev nc a0)).fst = 1 :=
        (bit_eq1_bb (affAsConst_fst_le_bb _)).mp ec0.symm
      rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl, natV_glSub] at hsub16; cases hsub16
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez16; rw [glIsZero_sub_eq_glEq] at hne16
      have hne16' : glEq (affAsConst (priorAff affsRev nc a0)).snd 16 ≠ 1 :=
        (bit_ne1_bb (glEq_le_one _ _)).mp hne16
      obtain ⟨ext, hr, hle⟩ := ih hnc hlen hcd hhasF hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts =
          circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn hasF facts := by
        rw [circuitForbiddenMemsegLoop]; dsimp only; rw [hnot0, hargsEq]; simp [hc0_1, hne16']
      rw [hcurEq]; exact ⟨ext, hr, hle⟩
    | Cons_other_Cons_other_n0 =>
      rename_i ld epa eac ez0 hm0 hne0 ldA epa0 eac0 hneC0 hcd0 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      have hc0Ne : (affAsConst (priorAff affsRev nc a0)).fst ≠ 1 :=
        (bit_ne1_bb (affAsConst_fst_le_bb _)).mp hneC0
      have hcdEq0 : checkDyn = 0 := (bit_eq0_bb hcd).mp hcd0
      obtain ⟨ext, hr, hle⟩ := ih hnc hlen hcd hhasF hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts =
          circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn hasF facts := by
        rw [circuitForbiddenMemsegLoop]; dsimp only; rw [hnot0, hargsEq]; simp [hc0Ne, hcdEq0]
      rw [hcurEq]; exact ⟨ext, hr, hle⟩
    | Cons_other_Cons_other_other_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 ldA epa0 eac0 hneC0 hcdNe segF enn elt16 hmOk rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      have hc0Ne : (affAsConst (priorAff affsRev nc a0)).fst ≠ 1 :=
        (bit_ne1_bb (affAsConst_fst_le_bb _)).mp hneC0
      have hcdNe0 : checkDyn ≠ 0 := (bit_ne0_bb hcd).mp hcdNe
      obtain ⟨ext1, hbf1⟩ := hSegF segF hns hzs hav hfacts
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc ha0Lt hlen
        (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) hbf1 enn
      obtain ⟨rfl, rfl⟩ := tuple2 etN
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      have hchInv := nodeNonnegUb_inv nodes nc affsRev f2 32 a0
      obtain ⟨rfl, rfl⟩ := field_lt_16_refines (canon_of_lt (by have := hchInv.2; omega)) elt16
      have hm := byte_mul_natV hmOk
      have hm1 : (nodeNonnegUb nodes nc affsRev f2 a0 32).fst *
          fieldLt16 (nodeNonnegUb nodes nc affsRev f2 a0 32).snd = 1 :=
        (bit_eq1_bb (bit_mul_le_one hchInv.1 (fieldLt16_le_one_bb _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hchInv.1 hm1
      have ext12 := ext1.trans ext2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext3, hr, hle⟩ := ih hnc hlen hcd (le_refl 1)
        (repSysNodes_mono ext12 hns) hdag (repNatList_mono ext12 hzs) hz16
        (repOptAffList_mono ext12 hav) (repSysLookups_mono ext12 hrest) hrest16
        (fun _ => repBoolFacts_mono ext2 hbf1) rec
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts =
          circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn 1 f2 := by
        rw [circuitForbiddenMemsegLoop]; dsimp only
        rw [hnot0, hargsEq]; dsimp only
        rw [beq_eq_false_iff_ne.mpr hc0Ne, beq_eq_false_iff_ne.mpr hcdNe0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl]
        simp [h1, h2]
      rw [hcurEq]; exact ⟨ext12.trans ext3, hr, hle⟩
    | Cons_other_Cons_other_other_other =>
      rename_i ld epa eac ez0 hm0 hne0 ldA epa0 eac0 hneC0 hcdNe segF enn elt16 hmOk hneOk hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      have hc0Ne : (affAsConst (priorAff affsRev nc a0)).fst ≠ 1 :=
        (bit_ne1_bb (affAsConst_fst_le_bb _)).mp hneC0
      have hcdNe0 : checkDyn ≠ 0 := (bit_ne0_bb hcd).mp hcdNe
      obtain ⟨ext1, hbf1⟩ := hSegF segF hns hzs hav hfacts
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc ha0Lt hlen
        (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) hbf1 enn
      obtain ⟨rfl, rfl⟩ := tuple2 etN
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      have hchInv := nodeNonnegUb_inv nodes nc affsRev f2 32 a0
      obtain ⟨rfl, rfl⟩ := field_lt_16_refines (canon_of_lt (by have := hchInv.2; omega)) elt16
      obtain rfl := byte_mul_natV hmOk
      have hnotOk : ((nodeNonnegUb nodes nc affsRev f2 a0 32).fst == 1 &&
          fieldLt16 (nodeNonnegUb nodes nc affsRev f2 a0 32).snd == 1) = false := by
        set nn := nodeNonnegUb nodes nc affsRev f2 a0 32
        have hne := (bit_ne1_bb (bit_mul_le_one hchInv.1 (fieldLt16_le_one_bb nn.snd))).mp hneOk
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hchInv.1 with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLt16_le_one_bb nn.snd) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      subst hr hh
      have hcurEq : circuitForbiddenMemsegLoop nodes nc zeros affsRev (.cons lk0 rest) checkDyn hasF facts = 1 := by
        rw [circuitForbiddenMemsegLoop]; dsimp only
        rw [hnot0, hargsEq]; dsimp only
        rw [beq_eq_false_iff_ne.mpr hc0Ne, beq_eq_false_iff_ne.mpr hcdNe0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl, hnotOk]
        rfl
      rw [hcurEq]; exact ⟨ext1.trans ext2, rfl, le_refl 1⟩

private def sysHasCanonRomHit (c : SysCircuit) : Nat :=
  match c.lookups with
  | .nil => 0
  | .cons _ _ => (circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst

private theorem sysHasCanonRom_cons_eq (c : SysCircuit) (rest : SysCircuitList) :
    sysHasCanonRom (.cons c rest) =
      if sysHasCanonRomHit c == 1 then 1 else sysHasCanonRom rest := by
  rw [sysHasCanonRom]; unfold sysHasCanonRomHit; cases c.lookups <;> rfl

/-- **`StarkVerifier::sys_has_canon_rom(circuits)`** refines `CompressWrapPure.sysHasCanonRom`. -/
theorem sys_has_canon_rom_refines (C : SysCircuitList) :
    ∀ {cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysCircuits h C cv → (∀ c ∈ circuitsL C, CircuitOk c) →
      ObsFn W "StarkVerifier::sys_has_canon_rom" [cv] h r h' cs →
      Heap.Extends h h' ∧ r = natV (sysHasCanonRom C) ∧ sysHasCanonRom C ≤ 1 := by
  induction C with
  | nil =>
    intro cv r h h' cs hc _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_canon_rom».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl, by simp [sysHasCanonRom]⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
  | cons c0 rest0 ih =>
    intro cv r h h' cs hc hok ob
    have hok0 : CircuitOk c0 := hok c0 (by simp [circuitsL])
    have hokR : ∀ c ∈ circuitsL rest0, CircuitOk c := fun c hm => hok c (by simp [circuitsL, hm])
    have hSeg : ∀ {nv zv lv c0v restv m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_canon_rom».Seg_qvkmohcm
          nv (natV c0.nodeCount) zv (natV c0.maxDegree) lv (natV c0.lookupGroupSize)
          (natV c0.mainWidth) (natV c0.prepWidth) (natV c0.prepHeight) (natV c0.stage2Width)
          c0v restv cv m0 vres m1 cs1 →
        RepSysCircuit m0 c0 c0v →
        c0v = .construct "SystemDeserialize::SysCircuit" "Mk"
          [nv, natV c0.nodeCount, zv, natV c0.maxDegree, lv, natV c0.lookupGroupSize,
           natV c0.mainWidth, natV c0.prepWidth, natV c0.prepHeight, natV c0.stage2Width] →
        Heap.Extends m0 m1 ∧ vres = natV (sysHasCanonRomHit c0) ∧ sysHasCanonRomHit c0 ≤ 1 := by
      intro nv zv lv c0v restv m0 vres m1 cs1 sg hcc0 hmk0
      have hok0Save := hok0
      obtain ⟨⟨hnc16, hnslen, hdag, -, -, -⟩, -, -, -, -⟩ := hok0
      have hccSave := hcc0
      obtain ⟨nv', zv', lv', hcv, -, -, -, -, -, -, -, hns, -, hlks⟩ := hcc0
      rw [hmk0] at hcv
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcv
      obtain ⟨rfl, rfl, rfl⟩ := hcv
      cases sg with
      | Nil =>
        rename_i ld hr hh _
        have hnil := lkL_nil hlks ld
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp [sysHasCanonRomHit, hnil, natV], by simp [sysHasCanonRomHit, hnil]⟩
      | other =>
        rename_i ld hne hmNil eba emw hr hh _
        obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
        subst hmNil
        have eNil : Heap.Extends m0 (m0 ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
          Heap.Extends.snoc m0 _
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
        obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
          (repSysNodes_mono eNil hns) hdag (repList_store_nil m0) eba
        have hbaLen : (optAffsL (buildAffs c0.nodes .nil 0)).length = c0.nodeCount := by
          rw [buildAffs_len]; simp [optAffsL, hnslen]
        obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hok0Save hbaLen
          (repSysCircuit_mono (eNil.trans ext1) hccSave) hba emw
        obtain ⟨rfl, rfl⟩ := tuple2 etM
        subst hr hh
        have hhit : sysHasCanonRomHit c0 = (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst := by
          unfold sysHasCanonRomHit; rw [hlkEq]
        rw [hhit]
        exact ⟨eNil.trans ext1, rfl, circuitMemsegWidth_fst_le_bb _ _⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_canon_rom».obs ob with
    | Nil => rename_i ld _ _ _; cases circL_nil hc ld
    | Cons_n1 =>
      rename_i ld seg hr hh _
      obtain ⟨c, rest, he, hcc, -⟩ := circL_cons hc ld; cases he
      have hcc0 := hcc
      obtain ⟨nv, zv, lv, hmk, -, -, -, -, -, -, -, -, -, -⟩ := hcc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      obtain ⟨ext1, h1v, hle⟩ := hSeg seg hcc0 rfl
      have h1 : sysHasCanonRomHit c0 = 1 := (bit_eq1_bb hle).mp h1v.symm
      subst hr hh
      rw [sysHasCanonRom_cons_eq]; simp [h1, natV]; exact ext1
    | Cons_other =>
      rename_i ld seg hne rec _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      have hcc0 := hcc
      obtain ⟨nv, zv, lv, hmk, -, -, -, -, -, -, -, -, -, -⟩ := hcc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      obtain ⟨ext1, rfl, hle⟩ := hSeg seg hcc0 rfl
      have hne1 : sysHasCanonRomHit c0 ≠ 1 := (bit_ne1_bb hle).mp hne
      obtain ⟨ext2, hr, hleR⟩ := ih (repSysCircuits_mono ext1 hrest) hokR rec
      rw [sysHasCanonRom_cons_eq]; simp [hne1]
      exact ⟨ext1.trans ext2, hr, hleR⟩

private def sysForbMemsegBad (c : SysCircuit) (checkDyn : Nat) : Nat :=
  match c.lookups with
  | .nil => 0
  | .cons _ _ =>
    let affsRev := buildAffs c.nodes .nil 0
    if (circuitMemsegWidth c affsRev).fst == 1 then 0
    else circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros affsRev c.lookups
      checkDyn 0 emptyBoolFacts

private theorem sysHasForbiddenMemsegLoop_cons_eq (c : SysCircuit) (rest : SysCircuitList) (cd : Nat) :
    sysHasForbiddenMemsegLoop (.cons c rest) cd =
      if sysForbMemsegBad c cd == 1 then 1 else sysHasForbiddenMemsegLoop rest cd := by
  rw [sysHasForbiddenMemsegLoop]; unfold sysForbMemsegBad; cases c.lookups <;> rfl

/-- **`StarkVerifier::sys_has_forbidden_memseg_loop(circuits, check_dyn)`** refines
`CompressWrapPure.sysHasForbiddenMemsegLoop`. -/
theorem sys_has_forbidden_memseg_loop_refines (C : SysCircuitList) :
    ∀ {checkDyn : Nat} {cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      checkDyn ≤ 1 → RepSysCircuits h C cv → (∀ c ∈ circuitsL C, CircuitOk c) →
      ObsFn W "StarkVerifier::sys_has_forbidden_memseg_loop" [cv, natV checkDyn] h r h' cs →
      Heap.Extends h h' ∧ r = natV (sysHasForbiddenMemsegLoop C checkDyn) ∧
        sysHasForbiddenMemsegLoop C checkDyn ≤ 1 := by
  induction C with
  | nil =>
    intro checkDyn cv r h h' cs _ hc _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_forbidden_memseg_loop».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl, by simp [sysHasForbiddenMemsegLoop]⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
  | cons c0 rest0 ih =>
    intro checkDyn cv r h h' cs hcd hc hok ob
    have hok0 : CircuitOk c0 := hok c0 (by simp [circuitsL])
    have hokR : ∀ c ∈ circuitsL rest0, CircuitOk c := fun c hm => hok c (by simp [circuitsL, hm])
    have hSeg : ∀ {nv zv lv c0v restv m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_forbidden_memseg_loop».Seg_grvmgsbs
          nv (natV c0.nodeCount) zv (natV c0.maxDegree) lv (natV c0.lookupGroupSize)
          (natV c0.mainWidth) (natV c0.prepWidth) (natV c0.prepHeight) (natV c0.stage2Width)
          c0v restv cv (natV checkDyn) m0 vres m1 cs1 →
        RepSysCircuit m0 c0 c0v →
        c0v = .construct "SystemDeserialize::SysCircuit" "Mk"
          [nv, natV c0.nodeCount, zv, natV c0.maxDegree, lv, natV c0.lookupGroupSize,
           natV c0.mainWidth, natV c0.prepWidth, natV c0.prepHeight, natV c0.stage2Width] →
        Heap.Extends m0 m1 ∧ vres = natV (sysForbMemsegBad c0 checkDyn) ∧
          sysForbMemsegBad c0 checkDyn ≤ 1 := by
      intro nv zv lv c0v restv m0 vres m1 cs1 sg hcc0 hmk0
      have hok0Save := hok0
      obtain ⟨⟨hnc16, hnslen, hdag, -, hz16, hlk16⟩, -, -, -, -⟩ := hok0
      have hccSave := hcc0
      obtain ⟨nv', zv', lv', hcv, -, -, -, -, -, -, -, hns, hzs, hlks⟩ := hcc0
      rw [hmk0] at hcv
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcv
      obtain ⟨rfl, rfl, rfl⟩ := hcv
      have hbaLen : (optAffsL (buildAffs c0.nodes .nil 0)).length = c0.nodeCount := by
        rw [buildAffs_len]; simp [optAffsL, hnslen]
      cases sg with
      | Nil =>
        rename_i ld hr hh _
        have hnil := lkL_nil hlks ld
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp [sysForbMemsegBad, hnil, natV], by simp [sysForbMemsegBad, hnil]⟩
      | other_n1 =>
        rename_i ld hne hmNil eba emw hr hh _
        obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
        subst hmNil
        have eNil : Heap.Extends m0 (m0 ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
          Heap.Extends.snoc m0 _
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
        obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
          (repSysNodes_mono eNil hns) hdag (repList_store_nil m0) eba
        obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hok0Save hbaLen
          (repSysCircuit_mono (eNil.trans ext1) hccSave) hba emw
        obtain ⟨ef1, -⟩ := tuple2 etM
        have h1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst = 1 :=
          (bit_eq1_bb (circuitMemsegWidth_fst_le_bb _ _)).mp ef1.symm
        subst hr hh
        have hbad : sysForbMemsegBad c0 checkDyn = 0 := by
          unfold sysForbMemsegBad; rw [hlkEq]; simp [h1]
        rw [hbad]; exact ⟨eNil.trans ext1, rfl, by omega⟩
      | other_other =>
        rename_i ld hne hmNil eba emw hneMw eebf eloop _
        obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
        subst hmNil
        have eNil : Heap.Extends m0 (m0 ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
          Heap.Extends.snoc m0 _
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
        obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
          (repSysNodes_mono eNil hns) hdag (repList_store_nil m0) eba
        obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hok0Save hbaLen
          (repSysCircuit_mono (eNil.trans ext1) hccSave) hba emw
        obtain ⟨rfl, -⟩ := tuple2 etM
        have hne1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst ≠ 1 :=
          (bit_ne1_bb (circuitMemsegWidth_fst_le_bb _ _)).mp hneMw
        obtain ⟨ext2, _⟩ := empty_bool_facts_refines eebf
        have ext12 := (eNil.trans ext1).trans ext2
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eloop
        obtain ⟨ext3, hr, hle⟩ := circuit_forbidden_memseg_loop_refines c0.lookups hnc16 hbaLen hcd (by omega)
          (repSysNodes_mono ext12 hns) hdag (repNatList_mono ext12 hzs) hz16
          (repOptAffList_mono ext2 hba) (repSysLookups_mono ext12 hlks) hlk16 (fun h0 => by omega) eloop
        have hbad : sysForbMemsegBad c0 checkDyn =
            circuitForbiddenMemsegLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0)
              c0.lookups checkDyn 0 emptyBoolFacts := by
          unfold sysForbMemsegBad; rw [hlkEq]; simp [hne1]
        rw [hbad]; exact ⟨ext12.trans ext3, hr, hle⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_forbidden_memseg_loop».obs ob with
    | Nil => rename_i ld _ _ _; cases circL_nil hc ld
    | Cons_n1 =>
      rename_i ld seg hr hh _
      obtain ⟨c, rest, he, hcc, -⟩ := circL_cons hc ld; cases he
      have hcc0 := hcc
      obtain ⟨nv, zv, lv, hmk, -, -, -, -, -, -, -, -, -, -⟩ := hcc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      obtain ⟨ext1, h1v, hle⟩ := hSeg seg hcc0 rfl
      have h1 : sysForbMemsegBad c0 checkDyn = 1 := (bit_eq1_bb hle).mp h1v.symm
      subst hr hh
      rw [sysHasForbiddenMemsegLoop_cons_eq]; simp [h1, natV]; exact ext1
    | Cons_other =>
      rename_i ld seg hne rec _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      have hcc0 := hcc
      obtain ⟨nv, zv, lv, hmk, -, -, -, -, -, -, -, -, -, -⟩ := hcc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      obtain ⟨ext1, rfl, hle⟩ := hSeg seg hcc0 rfl
      have hne1 : sysForbMemsegBad c0 checkDyn ≠ 1 := (bit_ne1_bb hle).mp hne
      obtain ⟨ext2, hr, hleR⟩ := ih hcd (repSysCircuits_mono ext1 hrest) hokR rec
      rw [sysHasForbiddenMemsegLoop_cons_eq]; simp [hne1]
      exact ⟨ext1.trans ext2, hr, hleR⟩

/-- **`StarkVerifier::assert_no_forbidden_memseg(circuits)`** refines
`CompressWrapPure.assertNoForbiddenMemseg`. -/
theorem assert_no_forbidden_memseg_refines {C : SysCircuitList} {cv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuits h C cv) (hok : ∀ c ∈ circuitsL C, CircuitOk c)
    (ob : ObsFn W "StarkVerifier::assert_no_forbidden_memseg" [cv] h r h' cs) :
    r = .field 1 ∧ Heap.Extends h h' ∧ assertNoForbiddenMemseg C = 1 := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_no_forbidden_memseg».obs ob
  rename_i ecan eloop h0 hr hh _
  obtain ⟨ext1, rfl, hcanLe⟩ := sys_has_canon_rom_refines C hc hok ecan
  obtain ⟨ext2, rfl, hlpLe⟩ := sys_has_forbidden_memseg_loop_refines C hcanLe
    (repSysCircuits_mono ext1 hc) hok eloop
  have hlp0 : sysHasForbiddenMemsegLoop C (sysHasCanonRom C) = 0 := (bit_eq0_bb hlpLe).mp h0
  subst hr hh
  exact ⟨rfl, ext1.trans ext2, by simp [assertNoForbiddenMemseg, hlp0]⟩

/-! ## Unsegmented-ROM single-shard gate (`assert_unsegmented_rom_shards_ok`) -/

private def chIsBoolOf (chAff : OptAff) (f2 : BoolFacts) : Bool :=
  if (affAsConst chAff).fst == 1 then false
  else match chAff with
    | .some cc ct =>
      let b := affNonnegUb f2 cc ct
      b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
    | .none => false

private theorem circuitUnsegRomLksLoop_cons (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lk0 : SysLookup) (rest : SysLookupList)
    (hasF : Nat) (facts : BoolFacts) (romSendSum : Nat) :
    circuitUnsegRomLksLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts romSendSum =
      match lk0.args with
      | .nil => 1
      | .cons a0 _ =>
        let mc := affAsConst (priorAff affsRev nc lk0.multNode)
        if mc.fst == 1 && glIsZero mc.snd == 1 then
          circuitUnsegRomLksLoop nodes nc zeros affsRev rest hasF facts romSendSum
        else
          let chAff := priorAff affsRev nc a0
          let c0 := affAsConst chAff
          if c0.fst == 1 && glEq c0.snd 2 == 0 then
            circuitUnsegRomLksLoop nodes nc zeros affsRev rest hasF facts romSendSum
          else if mc.fst == 1 && glEq mc.snd 1 == 1 then
            let s1 := romSendSum + 1
            if fieldLeU24 s1 == 1 then
              circuitUnsegRomLksLoop nodes nc zeros affsRev rest hasF facts s1
            else 1
          else
            let lite : NatPair :=
              if hasF == 0 && c0.fst == 1 then
                let fl := buildBoolFactsLite nodes nc zeros affsRev
                let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
                let s1L := romSendSum + nnL.snd
                { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
              else { fst := 0, snd := 0 }
            if lite.fst == 1 then
              circuitUnsegRomLksLoop nodes nc zeros affsRev rest 0 facts lite.snd
            else
              let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
              if chIsBoolOf chAff f2 then
                circuitUnsegRomLksLoop nodes nc zeros affsRev rest 1 f2 romSendSum
              else
                let nn := nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32
                let s1 := romSendSum + nn.snd
                if nn.fst == 1 && fieldLeU24 s1 == 1 then
                  circuitUnsegRomLksLoop nodes nc zeros affsRev rest 1 f2 s1
                else 1 := by
  rw [circuitUnsegRomLksLoop]; dsimp only
  cases lk0.args with
  | nil => rfl
  | cons a0 _ =>
    dsimp only [chIsBoolOf]
    cases priorAff affsRev nc a0 <;> rfl

/-- **`StarkVerifier::circuit_unseg_rom_lks_loop(...)`** refines
`CompressWrapPure.circuitUnsegRomLksLoop`. -/
theorem circuit_unseg_rom_lks_loop_refines (lks : SysLookupList) :
    ∀ {nodes : SysNodeList} {nc : Nat} {zeros : NatList} {affsRev : OptAffList}
      {hasF : Nat} {facts : BoolFacts} {romSendSum : Nat}
      {nv zv av lkv fv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      nc < 2 ^ 16 → (optAffsL affsRev).length = nc → hasF ≤ 1 → romSendSum ≤ 2 ^ 24 →
      RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
      RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
      RepOptAffList h affsRev av → RepSysLookups h lks lkv →
      (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
      (hasF = 1 → RepBoolFacts h facts fv) →
      ObsFn W "StarkVerifier::circuit_unseg_rom_lks_loop"
        [nv, natV nc, zv, av, lkv, natV hasF, fv, natV romSendSum] h r h' cs →
      Heap.Extends h h' ∧
        r = natV (circuitUnsegRomLksLoop nodes nc zeros affsRev lks hasF facts romSendSum) ∧
        circuitUnsegRomLksLoop nodes nc zeros affsRev lks hasF facts romSendSum ≤ 1 := by
  induction lks with
  | nil =>
    intro nodes nc zeros affsRev hasF facts romSendSum nv zv av lkv fv r h h' cs
      _ _ _ _ _ _ _ _ _ hlks _ _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_lks_loop».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl, by simp [circuitUnsegRomLksLoop]⟩
    | Cons_Nil => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_Cons_n1 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_Cons_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_Cons_other_other_n1_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_Cons_other_other_n1_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_Cons_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_Cons_other_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_Cons_other_other_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_Cons_other_other_other_other_other_other => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
  | cons lk0 rest ih =>
    intro nodes nc zeros affsRev hasF facts romSendSum nv zv av lkv fv r h h' cs
      hnc hlen hhasF hsum hns hdag hzs hz16 hav hlks hlk16 hfacts ob
    have hlk0 := hlk16 lk0 (by simp [lookupsL])
    have hrest16 : ∀ lk ∈ lookupsL rest, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
      fun lk hm => hlk16 lk (by simp [lookupsL, hm])
    have hSegLite : ∀ {a1 a2 a3 a4 a5 a6 a8 a9 a10 m0 vres m1 cs1} {chAff : OptAff},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_lks_loop».Seg_niiykrzg
          (natV (affAsConst chAff).fst) a1 a2 a3 a4 a5 a6 (natV lk0.multNode) a8 a9 a10
          nv (natV nc) zv av lkv (natV hasF) fv (natV romSendSum) m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        let lite : NatPair :=
          if hasF == 0 && (affAsConst chAff).fst == 1 then
            let fl := buildBoolFactsLite nodes nc zeros affsRev
            let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
            let s1L := romSendSum + nnL.snd
            { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
          else { fst := 0, snd := 0 }
        Heap.Extends m0 m1 ∧ vres = .tuple [natV lite.fst, natV lite.snd] ∧
          lite.fst ≤ 1 ∧ (lite.fst = 1 → lite.snd ≤ 2 ^ 24) := by
      intro a1 a2 a3 a4 a5 a6 a8 a9 a10 m0 vres m1 cs1 chAff sg hns0 hzs0 hav0
      have hc0F := affAsConst_fst_le_bb chAff
      cases sg with
      | n1 =>
        rename_i hsub hmul1 ebfl enn hadd hr eu24 hmul2 hh _
        obtain rfl := bit_sub1_natV_bb hhasF hsub
        have hm1 := byte_mul_natV hmul1
        have hm1' : (1 - hasF) * (affAsConst chAff).fst = 1 :=
          (bit_eq1_bb (bit_mul_le_one (by omega) hc0F)).mp hm1.symm
        obtain ⟨h1, h2⟩ := bit_mul_eq_one (by omega) hm1'
        have hf0 : hasF = 0 := by omega
        obtain ⟨ext1, hfl⟩ := build_bool_facts_lite_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebfl
        rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
        obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
          (repSysNodes_mono ext1 hns0) hdag (repOptAffList_mono ext1 hav0) hfl enn
        obtain ⟨rfl, rfl⟩ := tuple2 etN
        set fl := buildBoolFactsLite nodes nc zeros affsRev
        set nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
        have hnnInv := nodeNonnegUb_inv nodes nc affsRev fl 32 lk0.multNode
        obtain rfl := byte_add_natV hadd
        have hnnUb : nnL.snd ≤ 2 ^ 24 := hnnInv.2
        obtain ⟨rfl, rfl⟩ := field_le_u24_refines (canon_of_lt (by omega)) eu24
        obtain rfl := byte_mul_natV hmul2
        subst hr hh
        refine ⟨ext1.trans ext2, ?_, ?_, ?_⟩
        · simp [hf0, h2, fl, nnL]
        · simp only [hf0, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact bit_mul_le_one hnnInv.1 (fieldLeU24_le_one_bb _)
        · intro hok1
          simp only [hf0, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hok1 ⊢
          obtain ⟨_, hu1⟩ := bit_mul_eq_one hnnInv.1 hok1
          exact fieldLeU24_eq_one_iff_bb.mp hu1
      | other =>
        rename_i hsub hmul1 hne hr hh _
        obtain rfl := bit_sub1_natV_bb hhasF hsub
        obtain rfl := byte_mul_natV hmul1
        have hnot : (hasF == 0 && (affAsConst chAff).fst == 1) = false := by
          have hne' := (bit_ne1_bb (bit_mul_le_one (by omega) hc0F)).mp hne
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasF with e1 | e1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e2 | e2 <;>
            simp [e1, e2] at hne' ⊢
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp [hnot, natV], by simp [hnot], by simp [hnot]⟩
    have hSegF : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_lks_loop».Seg_yzpfxnfg
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 nv (natV nc) zv av lkv (natV hasF) fv (natV romSendSum)
          m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        (hasF = 1 → RepBoolFacts m0 facts fv) →
        Heap.Extends m0 m1 ∧
          RepBoolFacts m1 (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) vres := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 m0 vres m1 cs1 sg hns0 hzs0 hav0 hfacts0
      cases sg with
      | n1 =>
        rename_i hf1 hr hh _
        have h1 : hasF = 1 := (bit_eq1_bb hhasF).mp hf1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp only [h1, beq_self_eq_true, ↓reduceIte]; exact hfacts0 h1⟩
      | other =>
        rename_i hfNe ebbf _
        have hne : hasF ≠ 1 := (bit_ne1_bb hhasF).mp hfNe
        obtain ⟨ext, hbf⟩ := build_bool_facts_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebbf
        exact ⟨ext, by simp only [hne, beq_iff_eq, ↓reduceIte]; exact hbf⟩
    have hSegBool : ∀ {a0 aL1 aL2 c0v chAffV a4 a5 a6 a7 a8 a9 a10 a11 m0 vres m1 cs1}
        {chAff : OptAff} {f2 : BoolFacts},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_lks_loop».Seg_cggxorel
          a0 aL1 aL2 (natV (affAsConst chAff).fst) c0v chAffV a4 a5 a6 a7 a8 a9 a10 a11
          nv (natV nc) zv av lkv (natV hasF) fv (natV romSendSum) m0 vres m1 cs1 →
        RepBoolFacts m0 f2 a0 → RepOptAff m0 chAff chAffV →
        Heap.Extends m0 m1 ∧ vres = natV (if chIsBoolOf chAff f2 then 1 else 0) := by
      intro a0 aL1 aL2 c0v chAffV a4 a5 a6 a7 a8 a9 a10 a11 m0 vres m1 cs1 chAff f2 sg hf2 hch
      cases sg with
      | n1 =>
        rename_i hc1 hr hh _
        have h1 : (affAsConst chAff).fst = 1 := (bit_eq1_bb (affAsConst_fst_le_bb chAff)).mp hc1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp [chIsBoolOf, h1, natV]⟩
      | other_Some =>
        rename_i hne1 hmk eanu ez0 hsub1 ez1 hadd hmOk _
        have hneC : (affAsConst chAff).fst ≠ 1 := (bit_ne1_bb (affAsConst_fst_le_bb chAff)).mp hne1
        cases chAff with
        | none => exact (ctor_ne (by decide) (hch.symm.trans hmk)).elim
        | some cc ct =>
          obtain ⟨tv, hv, hcc, hct, hctLen⟩ := hch
          rw [hmk] at hv
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ext, etB⟩ := aff_nonneg_ub_refines hcc hctLen hf2 hct eanu
          obtain ⟨rfl, rfl⟩ := tuple2 etB
          have hbInv := affNonnegUb_inv f2 cc ct
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          obtain rfl := byte_add_natV hadd
          obtain rfl := byte_mul_natV hmOk
          refine ⟨ext, ?_⟩
          set b := affNonnegUb f2 cc ct
          have hsumLe := glIsZero_add_glEq1_le_one_bb (canon_of_lt (n := b.snd) (by have := hbInv.2; omega))
          have hEq : b.fst * (glIsZero b.snd + glEq b.snd 1) =
              if b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1) then 1 else 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbInv.1 with e1 | e1 <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one b.snd) with e2 | e2 <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one b.snd 1) with e3 | e3 <;>
              simp [b, e1, e2, e3] at hsumLe ⊢
          simp only [chIsBoolOf, hneC, beq_iff_eq, ↓reduceIte]
          rw [hEq]
      | other_other =>
        rename_i hne1 hneS hr hh _
        have hneC : (affAsConst chAff).fst ≠ 1 := (bit_ne1_bb (affAsConst_fst_le_bb chAff)).mp hne1
        cases chAff with
        | some cc ct => obtain ⟨tv, hv, -⟩ := hch; exact (hneS [natV cc, tv] rfl hv).elim
        | none =>
          subst hr hh
          exact ⟨Heap.Extends.refl _, by simp [chIsBoolOf, hneC, natV]⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_lks_loop».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hlks ld
    | Cons_Nil =>
      rename_i ld ldA hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨-, rfl⟩ := hlv
      have hnil := natL_nil ha0 ldA
      subst hr hh
      rw [circuitUnsegRomLksLoop_cons, hnil]; exact ⟨Heap.Extends.refl _, rfl, le_refl 1⟩
    | Cons_Cons_n1 =>
      rename_i ld ldA epa eac ez0 hm0 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      have hm := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hm1 : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd = 1 :=
        (bit_eq1_bb (bit_mul_le_one hmcF (glIsZero_le_one _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF hm1
      obtain ⟨ext, hr, hle⟩ := ih hnc hlen hhasF hsum hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; simp [h1, h2]; exact ⟨ext, hr, hle⟩
    | Cons_Cons_other_n1 =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      have hm := byte_mul_natV hmC0
      have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
      have hm1 : (affAsConst (priorAff affsRev nc a0)).fst *
          (1 - glEq (affAsConst (priorAff affsRev nc a0)).snd 2) = 1 :=
        (bit_eq1_bb (bit_mul_le_one hc0F (by have := glEq_le_one (affAsConst (priorAff affsRev nc a0)).snd 2; omega))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hc0F hm1
      have h2' : glEq (affAsConst (priorAff affsRev nc a0)).snd 2 = 0 := by
        have := glEq_le_one (affAsConst (priorAff affsRev nc a0)).snd 2; omega
      obtain ⟨ext, hr, hle⟩ := ih hnc hlen hhasF hsum hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only; rw [hnot0]; simp [h1, h2']
      exact ⟨ext, hr, hle⟩
    | Cons_Cons_other_other_n1_n1 =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 hneC0 hsub1 ez1 hm1 hadd eu24 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      obtain rfl := byte_mul_natV hmC0
      have hnotC0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = false := by
        set c0s := (affAsConst (priorAff affsRev nc a0)).snd
        have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
        have hne := (bit_ne1_bb (bit_mul_le_one hc0F (by have := glEq_le_one c0s 2; omega))).mp hneC0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one c0s 2) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      have hm := byte_mul_natV hm1
      have hm1' : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 = 1 :=
        (bit_eq1_bb (bit_mul_le_one hmcF (glEq_le_one _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF hm1'
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      obtain ⟨rfl, hu1⟩ := field_le_u24_refines (canon_of_lt (by omega)) eu24
      have huEq : fieldLeU24 (romSendSum + 1) = 1 := (bit_eq1_bb (fieldLeU24_le_one_bb _)).mp hu1.symm
      have hs1Le : romSendSum + 1 ≤ 2 ^ 24 := fieldLeU24_eq_one_iff_bb.mp huEq
      obtain ⟨ext, hr, hle⟩ := ih hnc hlen hhasF hs1Le hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only
      rw [hnot0, hnotC0]; simp [h1, h2, huEq]; exact ⟨ext, hr, hle⟩
    | Cons_Cons_other_other_n1_other =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 hneC0 hsub1 ez1 hm1 hadd eu24 hneU hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      obtain rfl := byte_mul_natV hmC0
      have hnotC0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = false := by
        set c0s := (affAsConst (priorAff affsRev nc a0)).snd
        have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
        have hne := (bit_ne1_bb (bit_mul_le_one hc0F (by have := glEq_le_one c0s 2; omega))).mp hneC0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one c0s 2) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      have hm := byte_mul_natV hm1
      have hm1' : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 = 1 :=
        (bit_eq1_bb (bit_mul_le_one hmcF (glEq_le_one _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF hm1'
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines (canon_of_lt (by omega)) eu24
      have huNe : fieldLeU24 (romSendSum + 1) ≠ 1 := (bit_ne1_bb (fieldLeU24_le_one_bb _)).mp hneU
      subst hr hh
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only
      rw [hnot0, hnotC0]; simp [h1, h2, huNe, natV]; exact Heap.Extends.refl _
    | Cons_Cons_other_other_other_n1 =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 hneC0 hsub1 ez1 hm1 hne1 segLite rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      obtain rfl := byte_mul_natV hmC0
      have hnotC0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = false := by
        set c0s := (affAsConst (priorAff affsRev nc a0)).snd
        have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
        have hne := (bit_ne1_bb (bit_mul_le_one hc0F (by have := glEq_le_one c0s 2; omega))).mp hneC0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one c0s 2) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨extL, etL, hlLe, hlUb⟩ := hSegLite (chAff := priorAff affsRev nc a0) segLite hns hzs hav
      obtain ⟨eoL, rfl⟩ := tuple2 etL
      set liteV : NatPair :=
        if hasF == 0 && (affAsConst (priorAff affsRev nc a0)).fst == 1 then
          let fl := buildBoolFactsLite nodes nc zeros affsRev
          let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
          let s1L := romSendSum + nnL.snd
          { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
        else { fst := 0, snd := 0 }
      have hl1 : liteV.fst = 1 := (bit_eq1_bb hlLe).mp eoL.symm
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at rec
      obtain ⟨ext3, hr, hle⟩ := ih hnc hlen (by omega) (hlUb hl1)
        (repSysNodes_mono extL hns) hdag (repNatList_mono extL hzs) hz16
        (repOptAffList_mono extL hav) (repSysLookups_mono extL hrest) hrest16
        (fun h => absurd h (by omega)) rec
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only
      rw [hnot0, hnotC0, hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
      change _ ∧ (r = natV (if liteV.fst == 1 then
          circuitUnsegRomLksLoop nodes nc zeros affsRev rest 0 facts liteV.snd else _) ∧
        (if liteV.fst == 1 then
          circuitUnsegRomLksLoop nodes nc zeros affsRev rest 0 facts liteV.snd else _) ≤ 1)
      rw [beq_iff_eq.mpr hl1]; simp only [↓reduceIte]
      exact ⟨extL.trans ext3, hr, hle⟩
    | Cons_Cons_other_other_other_other_n1 =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 hneC0 hsub1 ez1 hm1 hne1 segLite hneLite segF segB rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      obtain rfl := byte_mul_natV hmC0
      have hnotC0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = false := by
        set c0s := (affAsConst (priorAff affsRev nc a0)).snd
        have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
        have hne := (bit_ne1_bb (bit_mul_le_one hc0F (by have := glEq_le_one c0s 2; omega))).mp hneC0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one c0s 2) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨extL, etL, hlLe, -⟩ := hSegLite (chAff := priorAff affsRev nc a0) segLite hns hzs hav
      obtain ⟨rfl, rfl⟩ := tuple2 etL
      set liteV : NatPair :=
        if hasF == 0 && (affAsConst (priorAff affsRev nc a0)).fst == 1 then
          let fl := buildBoolFactsLite nodes nc zeros affsRev
          let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
          let s1L := romSendSum + nnL.snd
          { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
        else { fst := 0, snd := 0 }
      have hlNe : liteV.fst ≠ 1 := (bit_ne1_bb hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegF segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      obtain ⟨ext2, hb1⟩ := hSegBool (chAff := priorAff affsRev nc a0) (f2 := f2) segB hbf1
        (repOptAff_mono ext01 hoa0)
      have hcbT : chIsBoolOf (priorAff affsRev nc a0) f2 = true := by
        cases hb : chIsBoolOf (priorAff affsRev nc a0) f2
        · rw [hb] at hb1; simp [natV] at hb1
        · rfl
      have ext12 := ext01.trans ext2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext3, hr, hle⟩ := ih hnc hlen (le_refl 1) hsum
        (repSysNodes_mono ext12 hns) hdag (repNatList_mono ext12 hzs) hz16
        (repOptAffList_mono ext12 hav) (repSysLookups_mono ext12 hrest) hrest16
        (fun _ => repBoolFacts_mono ext2 hbf1) rec
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only
      rw [hnot0, hnotC0, hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlF : (liteV.fst == 1) = false := beq_eq_false_iff_ne.mpr hlNe
      change _ ∧ (r = natV (if liteV.fst == 1 then _ else _) ∧ (if liteV.fst == 1 then _ else _) ≤ 1)
      rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl, hcbT]
      exact ⟨ext12.trans ext3, hr, hle⟩
    | Cons_Cons_other_other_other_other_other_n1 =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 hneC0 hsub1 ez1 hm1 hne1 segLite hneLite segF segB hneB enn hadd eu24 hmOk rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      obtain rfl := byte_mul_natV hmC0
      have hnotC0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = false := by
        set c0s := (affAsConst (priorAff affsRev nc a0)).snd
        have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
        have hne := (bit_ne1_bb (bit_mul_le_one hc0F (by have := glEq_le_one c0s 2; omega))).mp hneC0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one c0s 2) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨extL, etL, hlLe, -⟩ := hSegLite (chAff := priorAff affsRev nc a0) segLite hns hzs hav
      obtain ⟨rfl, rfl⟩ := tuple2 etL
      set liteV : NatPair :=
        if hasF == 0 && (affAsConst (priorAff affsRev nc a0)).fst == 1 then
          let fl := buildBoolFactsLite nodes nc zeros affsRev
          let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
          let s1L := romSendSum + nnL.snd
          { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
        else { fst := 0, snd := 0 }
      have hlNe : liteV.fst ≠ 1 := (bit_ne1_bb hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegF segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      obtain ⟨ext2, rfl⟩ := hSegBool (chAff := priorAff affsRev nc a0) (f2 := f2) segB hbf1
        (repOptAff_mono ext01 hoa0)
      have hcbF : chIsBoolOf (priorAff affsRev nc a0) f2 = false := by
        cases hb : chIsBoolOf (priorAff affsRev nc a0) f2
        · rfl
        · rw [hb] at hneB; exact (hneB rfl).elim
      have ext12 := ext01.trans ext2
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext3, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
        (repSysNodes_mono ext12 hns) hdag (repOptAffList_mono ext12 hav)
        (repBoolFacts_mono ext2 hbf1) enn
      obtain ⟨rfl, rfl⟩ := tuple2 etN
      have hnnInv := nodeNonnegUb_inv nodes nc affsRev f2 32 lk0.multNode
      obtain rfl := byte_add_natV hadd
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines (canon_of_lt (by have := hnnInv.2; omega)) eu24
      have hm := byte_mul_natV hmOk
      have hm1' : (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).fst *
          fieldLeU24 (romSendSum + (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).snd) = 1 :=
        (bit_eq1_bb (bit_mul_le_one hnnInv.1 (fieldLeU24_le_one_bb _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hnnInv.1 hm1'
      have hs1Le : romSendSum + (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).snd ≤ 2 ^ 24 :=
        fieldLeU24_eq_one_iff_bb.mp h2
      have ext13 := ext12.trans ext3
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext4, hr, hle⟩ := ih hnc hlen (le_refl 1) hs1Le
        (repSysNodes_mono ext13 hns) hdag (repNatList_mono ext13 hzs) hz16
        (repOptAffList_mono ext13 hav) (repSysLookups_mono ext13 hrest) hrest16
        (fun _ => repBoolFacts_mono (ext2.trans ext3) hbf1) rec
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only
      rw [hnot0, hnotC0, hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlF : (liteV.fst == 1) = false := beq_eq_false_iff_ne.mpr hlNe
      change _ ∧ (r = natV (if liteV.fst == 1 then _ else _) ∧ (if liteV.fst == 1 then _ else _) ≤ 1)
      rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl, hcbF]
      simp [h1, h2]; exact ⟨ext13.trans ext4, hr, hle⟩
    | Cons_Cons_other_other_other_other_other_other =>
      rename_i ld ldA epa eac ez0 hm0 hne0 epa0 eac0 hsub2 ez2 h1sub2 hmC0 hneC0 hsub1 ez1 hm1 hne1 segLite hneLite segF segB hneB enn hadd eu24 hmOk hneOk hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons ha0 ldA
      have ha0Lt : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_bb (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0Lt hlen hav epa0
      obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
      obtain ⟨rfl, rfl⟩ := tuple2 et0
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
      obtain rfl := bit_sub1_natV_bb (glEq_le_one _ _) h1sub2
      obtain rfl := byte_mul_natV hmC0
      have hnotC0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = false := by
        set c0s := (affAsConst (priorAff affsRev nc a0)).snd
        have hc0F := affAsConst_fst_le_bb (priorAff affsRev nc a0)
        have hne := (bit_ne1_bb (bit_mul_le_one hc0F (by have := glEq_le_one c0s 2; omega))).mp hneC0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0F with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one c0s 2) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1_bb (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨extL, etL, hlLe, -⟩ := hSegLite (chAff := priorAff affsRev nc a0) segLite hns hzs hav
      obtain ⟨rfl, rfl⟩ := tuple2 etL
      set liteV : NatPair :=
        if hasF == 0 && (affAsConst (priorAff affsRev nc a0)).fst == 1 then
          let fl := buildBoolFactsLite nodes nc zeros affsRev
          let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
          let s1L := romSendSum + nnL.snd
          { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
        else { fst := 0, snd := 0 }
      have hlNe : liteV.fst ≠ 1 := (bit_ne1_bb hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegF segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      obtain ⟨ext2, rfl⟩ := hSegBool (chAff := priorAff affsRev nc a0) (f2 := f2) segB hbf1
        (repOptAff_mono ext01 hoa0)
      have hcbF : chIsBoolOf (priorAff affsRev nc a0) f2 = false := by
        cases hb : chIsBoolOf (priorAff affsRev nc a0) f2
        · rfl
        · rw [hb] at hneB; exact (hneB rfl).elim
      have ext12 := ext01.trans ext2
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext3, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
        (repSysNodes_mono ext12 hns) hdag (repOptAffList_mono ext12 hav)
        (repBoolFacts_mono ext2 hbf1) enn
      obtain ⟨rfl, rfl⟩ := tuple2 etN
      have hnnInv := nodeNonnegUb_inv nodes nc affsRev f2 32 lk0.multNode
      obtain rfl := byte_add_natV hadd
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines (canon_of_lt (by have := hnnInv.2; omega)) eu24
      obtain rfl := byte_mul_natV hmOk
      have hnotOk : ((nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).fst == 1 &&
          fieldLeU24 (romSendSum + (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).snd) == 1) = false := by
        set nn := nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32
        have hne := (bit_ne1_bb (bit_mul_le_one hnnInv.1 (fieldLeU24_le_one_bb (romSendSum + nn.snd)))).mp hneOk
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnnInv.1 with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLeU24_le_one_bb (romSendSum + nn.snd)) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      subst hr hh
      rw [circuitUnsegRomLksLoop_cons, hargsEq]; dsimp only
      rw [hnot0, hnotC0, hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlF : (liteV.fst == 1) = false := beq_eq_false_iff_ne.mpr hlNe
      change _ ∧ (natV 1 = natV (if liteV.fst == 1 then _ else _) ∧ (if liteV.fst == 1 then _ else _) ≤ 1)
      rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl,
        hcbF, hnotOk]
      exact ⟨ext12.trans ext3, rfl, le_refl 1⟩

private theorem circuitHasUnsegmentedRom_cons (c : SysCircuit) {lk0 : SysLookup} {lkr : SysLookupList}
    (hlk : c.lookups = .cons lk0 lkr) :
    circuitHasUnsegmentedRom c =
      let affsRev := buildAffs c.nodes .nil 0
      if (circuitMemsegWidth c affsRev).fst == 1 then false
      else
        let prepMain :=
          if c.prepHeight == 0 then 0
          else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups
        if prepMain == 1 then true
        else if circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros affsRev c.lookups
            1 0 emptyBoolFacts == 1 then true
        else circuitUnsegRomLksLoop c.nodes c.nodeCount c.zeros affsRev c.lookups
          0 emptyBoolFacts 0 == 1 := by
  unfold circuitHasUnsegmentedRom; split
  · rename_i h; rw [hlk] at h; cases h
  · rfl

/-- **`StarkVerifier::circuit_has_unsegmented_rom(circ)`** refines
`CompressWrapPure.circuitHasUnsegmentedRom`. -/
theorem circuit_has_unsegmented_rom_refines {c : SysCircuit} {vc r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hok : CircuitOk c) (hc : RepSysCircuit h c vc)
    (ob : ObsFn W "StarkVerifier::circuit_has_unsegmented_rom" [vc] h r h' cs) :
    Heap.Extends h h' ∧ r = natV (if circuitHasUnsegmentedRom c then 1 else 0) := by
  have hokSave := hok
  obtain ⟨⟨hnc16, hnslen, hdag, -, hz16, hlk16⟩, -, -, -, -⟩ := hok
  have hcSave := hc
  obtain ⟨nv, zv, lv, hcv, -, -, -, -, -, cph, -, hns, hzs, hlks⟩ := hc
  have hbaLen : (optAffsL (buildAffs c.nodes .nil 0)).length = c.nodeCount := by
    rw [buildAffs_len]; simp [optAffsL, hnslen]
  let prepMainVal : Nat :=
    if c.prepHeight == 0 then 0
    else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups
  have hSegPm : ∀ {a0 a1 a2 m0 vres m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_has_unsegmented_rom».Seg_cvgwtgpu
        a0 a1 a2 nv (natV c.nodeCount) zv (natV c.maxDegree) lv (natV c.lookupGroupSize)
        (natV c.mainWidth) (natV c.prepWidth) (natV c.prepHeight) (natV c.stage2Width) vc
        m0 vres m1 cs1 →
      RepSysNodes m0 c.nodes nv → RepSysLookups m0 c.lookups lv →
      Heap.Extends m0 m1 ∧ vres = natV prepMainVal ∧ prepMainVal ≤ 1 := by
    intro a0 a1 a2 m0 vres m1 cs1 sg hns0 hlks0
    cases sg with
    | n0 =>
      rename_i hph0 hr hh _
      have hph : c.prepHeight = 0 :=
        natCast_inj cph (canon_of_lt (by omega)) (Value.field.inj hph0)
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simp [prepMainVal, hph, natV], by simp [prepMainVal, hph]⟩
    | other =>
      rename_i hphNe hmNil ebrm elrm _
      have hphNe0 : c.prepHeight ≠ 0 := fun e => hphNe (by rw [e]; rfl)
      subst hmNil
      have eNil : Heap.Extends m0 (m0 ++ [.construct «Lists::Node<Field>» "Nil" []]) :=
        Heap.Extends.snoc m0 _
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ebrm
      obtain ⟨ext1, hrefs, hbRefs⟩ := build_refs_main_refines c.nodes (acc := .nil) (by omega)
        (repSysNodes_mono eNil hns0) hdag (natL_store_nil m0) (by simp [NatList.toL]) ebrm
      obtain ⟨rfl, rfl, hle⟩ := lookups_ref_main_arg_refines c.lookups hnc16
        (fun lk hm => (hlk16 lk hm).2) hrefs hbRefs
        (repSysLookups_mono (eNil.trans ext1) hlks0) elrm
      exact ⟨eNil.trans ext1, by simp [prepMainVal, hphNe0], by simp [prepMainVal, hphNe0, hle]⟩
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_has_unsegmented_rom».obs ob with
  | Nil =>
    rename_i hmk ld hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    have hnil := lkL_nil hlks ld
    subst hr hh
    exact ⟨Heap.Extends.refl _, by unfold circuitHasUnsegmentedRom; rw [hnil]; rfl⟩
  | other_n1 =>
    rename_i hmk ld hne hmNil eba emw hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hokSave hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hcSave) hba emw
    obtain ⟨ef1, -⟩ := tuple2 etM
    have h1 : (circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst = 1 :=
      (bit_eq1_bb (circuitMemsegWidth_fst_le_bb _ _)).mp ef1.symm
    subst hr hh
    rw [circuitHasUnsegmentedRom_cons c hlkEq]; simp [h1, natV]; exact eNil.trans ext1
  | other_other_n1 =>
    rename_i hmk ld hne hmNil eba emw hneMw segPm hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hokSave hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hcSave) hba emw
    obtain ⟨rfl, -⟩ := tuple2 etM
    have hne1 : (circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1_bb (circuitMemsegWidth_fst_le_bb _ _)).mp hneMw
    have ext10 := eNil.trans ext1
    obtain ⟨ext2, hpm1v, hpmLe⟩ := hSegPm segPm (repSysNodes_mono ext10 hns)
      (repSysLookups_mono ext10 hlks)
    have hpm1 : prepMainVal = 1 := (bit_eq1_bb hpmLe).mp hpm1v.symm
    subst hr hh
    rw [circuitHasUnsegmentedRom_cons c hlkEq]; dsimp only
    have hpm1' : ((if c.prepHeight == 0 then 0 else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups) == 1) = true :=
      beq_iff_eq.mpr hpm1
    simp only [beq_eq_false_iff_ne.mpr hne1, Bool.false_eq_true, ↓reduceIte, hpm1']
    exact ⟨ext10.trans ext2, rfl⟩
  | other_other_other_n1 =>
    rename_i hmk ld hne hmNil eba emw hneMw segPm hnePm eebf1 eforb hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hokSave hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hcSave) hba emw
    obtain ⟨rfl, -⟩ := tuple2 etM
    have hne1 : (circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1_bb (circuitMemsegWidth_fst_le_bb _ _)).mp hneMw
    have ext10 := eNil.trans ext1
    obtain ⟨ext2, rfl, hpmLe⟩ := hSegPm segPm (repSysNodes_mono ext10 hns)
      (repSysLookups_mono ext10 hlks)
    have hpmNe : prepMainVal ≠ 1 := (bit_ne1_bb hpmLe).mp hnePm
    obtain ⟨ext3, _⟩ := empty_bool_facts_refines eebf1
    have ext13 := (ext10.trans ext2).trans ext3
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl,
      show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eforb
    obtain ⟨ext4, hf1v, hfLe⟩ := circuit_forbidden_memseg_loop_refines c.lookups hnc16 hbaLen
      (le_refl 1) (by omega) (repSysNodes_mono ext13 hns) hdag
      (repNatList_mono ext13 hzs) hz16 (repOptAffList_mono (ext2.trans ext3) hba)
      (repSysLookups_mono ext13 hlks) hlk16 (fun h0 => by omega) eforb
    have hf1 : circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
        c.lookups 1 0 emptyBoolFacts = 1 := (bit_eq1_bb hfLe).mp hf1v.symm
    subst hr hh
    rw [circuitHasUnsegmentedRom_cons c hlkEq]; dsimp only
    have hpmF : ((if c.prepHeight == 0 then 0 else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups) == 1) = false :=
      beq_eq_false_iff_ne.mpr hpmNe
    simp only [beq_eq_false_iff_ne.mpr hne1, Bool.false_eq_true, ↓reduceIte, hpmF,
      beq_iff_eq.mpr hf1, natV]
    exact ⟨ext13.trans ext4, rfl⟩
  | other_other_other_other =>
    rename_i hmk ld hne hmNil eba emw hneMw segPm hnePm eebf1 eforb hneF eebf2 elks _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_bb hlks ld hne
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hokSave hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hcSave) hba emw
    obtain ⟨rfl, -⟩ := tuple2 etM
    have hne1 : (circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1_bb (circuitMemsegWidth_fst_le_bb _ _)).mp hneMw
    have ext10 := eNil.trans ext1
    obtain ⟨ext2, rfl, hpmLe⟩ := hSegPm segPm (repSysNodes_mono ext10 hns)
      (repSysLookups_mono ext10 hlks)
    have hpmNe : prepMainVal ≠ 1 := (bit_ne1_bb hpmLe).mp hnePm
    obtain ⟨ext3, _⟩ := empty_bool_facts_refines eebf1
    have ext13 := (ext10.trans ext2).trans ext3
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl,
      show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eforb
    obtain ⟨ext4, rfl, hfLe⟩ := circuit_forbidden_memseg_loop_refines c.lookups hnc16 hbaLen
      (le_refl 1) (by omega) (repSysNodes_mono ext13 hns) hdag
      (repNatList_mono ext13 hzs) hz16 (repOptAffList_mono (ext2.trans ext3) hba)
      (repSysLookups_mono ext13 hlks) hlk16 (fun h0 => by omega) eforb
    have hfNe : circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
        c.lookups 1 0 emptyBoolFacts ≠ 1 := (bit_ne1_bb hfLe).mp hneF
    obtain ⟨ext5, _⟩ := empty_bool_facts_refines eebf2
    have ext15 := (ext13.trans ext4).trans ext5
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at elks
    obtain ⟨ext6, rfl, hlkLe⟩ := circuit_unseg_rom_lks_loop_refines c.lookups hnc16 hbaLen
      (by omega) (by omega) (repSysNodes_mono ext15 hns) hdag
      (repNatList_mono ext15 hzs) hz16 (repOptAffList_mono (((ext2.trans ext3).trans ext4).trans ext5) hba)
      (repSysLookups_mono ext15 hlks) hlk16 (fun h0 => by omega) elks
    refine ⟨ext15.trans ext6, ?_⟩
    rw [circuitHasUnsegmentedRom_cons c hlkEq]; dsimp only
    have hpmF : ((if c.prepHeight == 0 then 0 else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups) == 1) = false :=
      beq_eq_false_iff_ne.mpr hpmNe
    simp only [beq_eq_false_iff_ne.mpr hne1, Bool.false_eq_true, ↓reduceIte, hpmF,
      beq_eq_false_iff_ne.mpr hfNe]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlkLe with e | e <;> simp [e, natV]

/-- **`StarkVerifier::sys_has_unsegmented_rom(circuits)`** refines
`CompressWrapPure.sysHasUnsegmentedRom`. -/
theorem sys_has_unsegmented_rom_refines (C : SysCircuitList) :
    ∀ {vc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysCircuits h C vc → (∀ c ∈ circuitsL C, CircuitOk c) →
      ObsFn W "StarkVerifier::sys_has_unsegmented_rom" [vc] h r h' cs →
      Heap.Extends h h' ∧ r = natV (if sysHasUnsegmentedRom C then 1 else 0) := by
  induction C with
  | nil =>
    intro vc r h h' cs hc _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_unsegmented_rom».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
  | cons c0 rest0 ih =>
    intro vc r h h' cs hc hok ob
    have hok0 : CircuitOk c0 := hok c0 (by simp [circuitsL])
    have hokR : ∀ c ∈ circuitsL rest0, CircuitOk c := fun c hm => hok c (by simp [circuitsL, hm])
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_has_unsegmented_rom».obs ob with
    | Nil => rename_i ld _ _ _; cases circL_nil hc ld
    | Cons_n1 =>
      rename_i ld ec hr hh _
      obtain ⟨c, rest, he, hcc, -⟩ := circL_cons hc ld; cases he
      obtain ⟨ext1, h1v⟩ := circuit_has_unsegmented_rom_refines hok0 hcc ec
      have ht : circuitHasUnsegmentedRom c0 = true := by
        cases hb : circuitHasUnsegmentedRom c0
        · rw [hb] at h1v; simp [natV] at h1v
        · rfl
      subst hr hh
      exact ⟨ext1, by simp [sysHasUnsegmentedRom, ht, natV]⟩
    | Cons_other =>
      rename_i ld ec hne rec _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      obtain ⟨ext1, rfl⟩ := circuit_has_unsegmented_rom_refines hok0 hcc ec
      have hf : circuitHasUnsegmentedRom c0 = false := by
        cases hb : circuitHasUnsegmentedRom c0
        · rfl
        · rw [hb] at hne; exact (hne rfl).elim
      obtain ⟨ext2, hr⟩ := ih (repSysCircuits_mono ext1 hrest) hokR rec
      exact ⟨ext1.trans ext2, by simpa [sysHasUnsegmentedRom, hf] using hr⟩

/-- **`StarkVerifier::assert_unsegmented_rom_shards_ok(circuits, headers)`** refines
`CompressWrapPure.assertUnsegmentedRomShardsOk`. -/
theorem assert_unsegmented_rom_shards_ok_refines
    {C : SysCircuitList} {H : ShardHeaderList}
    {vc vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuits h C vc) (hok : ∀ c ∈ circuitsL C, CircuitOk c)
    (hh : RepHeaders h H vh) (hlen : (headersL H).length < 2 ^ 56)
    (ob : ObsFn W "StarkVerifier::assert_unsegmented_rom_shards_ok" [vc, vh] h r h' cs) :
    r = .field 1 ∧ Heap.Extends h h' ∧ assertUnsegmentedRomShardsOk C H = 1 := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_unsegmented_rom_shards_ok».obs ob with
  | n1 =>
    rename_i elen hsub ez hr hh' _
    rw [headersLength_name_bb] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh elen
    rw [sub_field] at hsub; cases hsub
    obtain ⟨hv, rfl⟩ := fields_is_zero ez.erase
    have h1 : ((headersL H).length : F) = 1 := by
      by_contra hne
      have : ((headersL H).length : F) - 1 ≠ 0 := sub_ne_zero.mpr hne
      simp [this] at hv
    have hn1 : (headersL H).length = 1 :=
      natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa using h1)
    subst hr hh'
    exact ⟨rfl, Heap.Extends.refl _, by unfold assertUnsegmentedRomShardsOk; simp [shardHeaderListLen_eq, hn1]⟩
  | other =>
    rename_i elen hsub ez _ esys h0 hr hh' _
    rw [headersLength_name_bb] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hh elen
    rw [sub_field] at hsub; cases hsub
    obtain ⟨rfl, rfl⟩ := fields_is_zero ez.erase
    obtain ⟨ext, hrSys⟩ := sys_has_unsegmented_rom_refines C hc hok esys
    have hsf : sysHasUnsegmentedRom C = false := by
      cases hb : sysHasUnsegmentedRom C
      · rfl
      · rw [hb, h0] at hrSys; simp [natV] at hrSys
    subst hr hh'
    exact ⟨rfl, ext, by unfold assertUnsegmentedRomShardsOk; split <;> simp [hsf]⟩

/-- **Circuit-to-native unsegmented-ROM single-shard bridge (`D3` §2 item 2b / L14):**
if the decoded key `k` passes the native ⇒ generic differential check `keyUnsegRomMirrorOk k`
and native `Pinned.keyHasUnsegmentedRom k = true`, then any accepting in-circuit
`StarkVerifier::assert_unsegmented_rom_shards_ok` execution forces a single shard
(`(headersL H).length = 1`). -/
theorem assert_unsegmented_rom_shards_ok_single_shard_of_mirror
    {C : SysCircuitList} {k : Cryptix.CertiFRI.P3.Wire.Key} {H : ShardHeaderList}
    {vc vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuits h C vc) (hok : ∀ c ∈ circuitsL C, CircuitOk c)
    (hh : RepHeaders h H vh) (hlen : (headersL H).length < 2 ^ 56)
    (hrel : WireBridge.LRel WireBridge.CircuitRel
      (WireBridge.sysCircuitListToList C) k.circuits.toList)
    (hmir : WireBridge.keyUnsegRomMirrorOk k = true)
    (hnat : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true)
    (ob : ObsFn W "StarkVerifier::assert_unsegmented_rom_shards_ok" [vc, vh] h r h' cs) :
    (headersL H).length = 1 := by
  obtain ⟨-, -, hgate⟩ := assert_unsegmented_rom_shards_ok_refines hc hok hh hlen ob
  have h1 := WireBridge.single_shard_of_keyUnsegRomMirrorOk hrel hmir hnat hgate
  rwa [← shardHeaderListLen_eq]

/-- info: 'Refine.StarkVerifier.assert_unsegmented_rom_shards_ok_single_shard_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_unsegmented_rom_shards_ok_single_shard_of_mirror

end Refine.StarkVerifier
