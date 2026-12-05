import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRows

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

/-! ## `assert_batch_bounds` -/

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
  obtain ⟨ext, hw, hw16⟩ := circuit_row_weights_refines S.circuits hc hlc crw
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at br
  have hlen : (circuitRowWeights S.circuits).toL.length < 2 ^ 16 := by
    rw [circuitRowWeights_len]
    exact hok.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hb⟩ := batch_rows_refines H hw16 hlen hw
    (repHeaders_mono ext hh) (by unfold maxBatchRows; omega) br
  exact ⟨hr, by simp [batchBoundsOk, hl1, hb]⟩

/-- **The batch-bounds leaf** (`BatchBoundsLeaf`) for keys whose lookup counts are `u16`
counts (`LookupCountsOk`, which `SysOk` does not record). -/
theorem batchBoundsLeaf_of_lookupCounts {S : SysKey} {H : ShardHeaderList}
    {sv hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : RepSys h S sv) (hok : SysOk S) (hlc : LookupCountsOk S) (hh : RepHeaders h H hv)
    (ob : ObsFn W "StarkVerifier::assert_batch_bounds" [sv, hv] h r h' cs) :
    Heap.Extends h h' ∧ (r = .field 1 → batchBoundsOk S H = 1) :=
  ⟨ob.heap_extends, fun _ => (assert_batch_bounds_refines hs hok hlc hh ob).2⟩

end Refine.StarkVerifier
