import IxCCAiur.Compression.Refine.StarkVerifier.BoundsWidths
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1

/-! # The row bounds of a batch (`Refine.StarkVerifier.BoundsRows`)

`StarkVerifier::assert_batch_bounds(sys, headers)` checks that every circuit of the key has
fewer than `2^24` lookups (`lookups_ok`) and that the weighted rows of the batch stay at most
`2^39` after every shard (`batch_rows`), each active circuit weighing its lane count
(`circuit_row_weights`, `rom_lanes_of`) times its height `2^ld` (`shard_rows`, `pow2`) and the
running total compared with `2^39` on its canonical bytes (`at_most_row_bound`). Against the
mirror: `lookupsCountOk`, `circuitRowWeights`, `shardRowsCheck`, `batchRowsOk`, and the batch
leaf `batchBoundsOk`.

The field sums are exact: a weight is at most `8`, a height at most `2^32`, a shard has fewer
than `2^16` active circuits (`SysOk`), so a shard's rows are below `2^51` and the running total
below `2^39 + 2^51`, far below the Goldilocks order. The lookup counts are read as field
elements (`Lists::length`), so they are taken below the order (`LookupCountsOk`, which the key
reader gives: they are `u16` counts). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL)

/-! ## `pow2` -/

theorem pow2NatExact_eq : ∀ n : Nat, pow2NatExact n = 2 ^ n
  | 0 => rfl
  | n + 1 => by rw [pow2NatExact, pow2NatExact_eq n, Nat.pow_succ]; ring

/-- **`StarkVerifier::pow2(l)`** is `2^l`. -/
theorem pow2_refines_b : ∀ (l : Nat) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon l → ObsFn W "StarkVerifier::pow2" [natV l] h r h' cs →
    h' = h ∧ r = natV (pow2NatExact l)
  | 0, r, h, h', cs, _, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pow2».obs ob with
      ⟨hx, hr, hh, -⟩ | ⟨y, cs1, v, hne, hsub, rec, hmul, -⟩
    · exact ⟨hh, by simp [hr, pow2NatExact, natV]⟩
    · exact absurd (by simp [natV]) hne
  | l + 1, r, h, h', cs, hc, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pow2».obs ob with
      ⟨hx, hr, hh, -⟩ | ⟨y, cs1, v, hne, hsub, rec, hmul, -⟩
    · exfalso
      have := natCast_inj (b := 0) hc (canon_of_lt (by omega)) (by simpa using Value.field.inj hx)
      omega
    · simp only [natV] at hsub
      rw [sub_field] at hsub
      cases hsub
      rw [show (Value.field (((l + 1 : Nat) : F) - 1) : SourceValue F) = natV l by simp [natV]]
        at rec
      obtain ⟨rfl, rfl⟩ := pow2_refines_b l (canon_of_lt (by unfold Canon at hc; rw [p_eq] at hc; omega)) rec
      simp only [natV] at hmul
      rw [mul_field] at hmul
      cases hmul
      refine ⟨rfl, ?_⟩
      simp [natV, pow2NatExact]

/-! ## `rom_lanes_of` -/

theorem rom_arm {w k : Nat} (hc : Canon w) {c d : F} (hck : c = (k : F))
    (hd : d = ((romLanesOf k : Nat) : F)) {r : SourceValue F} {h h' : Heap F}
    (hx : (natV w : SourceValue F) = .field c) (hr : r = .field d) (hh : h' = h)
    (hk : k ≤ 12) : h' = h ∧ r = natV (romLanesOf w) := by
  subst hck hd
  have : w = k := natCast_inj hc (canon_of_lt (by omega)) (Value.field.inj hx)
  subst this hr
  exact ⟨hh, rfl⟩

/-- **`StarkVerifier::rom_lanes_of(w)`** is `romLanesOf w`. -/
theorem rom_lanes_of_refines {w : Nat} (hc : Canon w) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::rom_lanes_of" [natV w] h r h' cs) :
    h' = h ∧ r = natV (romLanesOf w) := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::rom_lanes_of».obs ob with
    ⟨hx, hr, hh, -⟩ |
    ⟨_, hx, hr, hh, -⟩ |
    ⟨_, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hx, hr, hh, -⟩ |
    ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, hr, hh, -⟩
  · exact rom_arm hc (k := 0) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 1) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 2) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 3) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 4) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 5) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 6) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 7) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 8) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 9) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 10) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 11) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · exact rom_arm hc (k := 12) (by norm_num) (by simp [romLanesOf]) hx hr hh (by decide)
  · subst hr
    have hgt : ¬ w ≤ 12 := by
      intro hle
      interval_cases w <;> simp_all [natV]
    refine ⟨hh, ?_⟩
    have h4 : ¬ w ≤ 4 := by omega
    simp [romLanesOf, hgt, h4, natV]

theorem romLanesOf_le (w : Nat) : romLanesOf w ≤ 8 := by
  unfold romLanesOf; split_ifs <;> omega

theorem romLanesOf_pos (w : Nat) : 1 ≤ romLanesOf w := by
  unfold romLanesOf; split_ifs <;> omega

/-! ## `at_most_row_bound` -/

theorem field_ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (hpq : P ↔ Q) :
    (Value.field (if P then (1 : F) else 0) : SourceValue F) = natV (if Q then 1 else 0) := by
  by_cases hq : Q
  · simp [hq, hpq.mpr hq, natV]
  · have hp : ¬ P := fun p => hq (hpq.mp p)
    simp [hq, hp, natV]

/-- **`StarkVerifier::at_most_row_bound(n)`** on a canonical `n` is `n ≤ 2^39`. -/
theorem at_most_row_bound_refines {n : Nat} (hc : Canon n) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "StarkVerifier::at_most_row_bound" [natV n] h r h' cs) :
    h' = h ∧ r = natV (if n ≤ maxBatchRows then 1 else 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, gtb, p5, t5, p6, t6, a56, p7, t7, a7, iz1, p4, lt, sub, iz2, add, mul, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::at_most_row_bound».obs ob
  obtain ⟨rfl, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines gtb.erase
  rw [val_natCast hc] at p4 p5 p6 p7
  obtain ⟨-, -, -, -, q4, q5, q6, q7⟩ := proj_u64V (u64BytesOfNat n)
  rw [q4] at p4; rw [q5] at p5; rw [q6] at p6; rw [q7] at p7
  cases p4; cases p5; cases p6; cases p7
  obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
  have ok := u64Ok_ofNat n
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := ok
  obtain ⟨rfl, rfl⟩ := u8_less_than o4 (by omega : 128 < 256) (by
    rw [show (Value.field 128 : SourceValue F) = natV 128 by simp [natV]] at lt; exact lt.erase)
  simp only [natV] at a56 a7 sub
  rw [add_field] at a56; cases a56
  rw [add_field] at a7; cases a7
  rw [sub_field] at sub; cases sub
  obtain ⟨rfl, rfl⟩ := fields_is_zero iz1.erase
  obtain ⟨rfl, hh⟩ := fields_is_zero iz2.erase
  refine ⟨hh, ?_⟩
  set w := u64BytesOfNat n with hw
  have hn64 : n < 2 ^ 64 := by unfold Canon at hc; rw [p_eq] at hc; omega
  have hval : n = w.b0 + 256 * w.b1 + 65536 * w.b2 + 16777216 * w.b3 + 4294967296 * w.b4 +
      1099511627776 * w.b5 + 281474976710656 * w.b6 + 72057594037927936 * w.b7 := by
    simp only [hw, u64BytesOfNat]
    omega
  have hA : (((w.b5 : F) + (w.b6 : F) + (w.b7 : F)) = 0) ↔ w.b5 + w.b6 + w.b7 = 0 := by
    constructor
    · intro e
      exact natCast_inj (b := 0) (canon_of_lt (by omega)) (canon_of_lt (by omega))
        (by push_cast; exact e)
    · intro e
      have : ((w.b5 + w.b6 + w.b7 : Nat) : F) = 0 := by rw [e]; simp
      push_cast at this
      exact this
  have hC : ((n : F) - 549755813888 = 0) ↔ n = 549755813888 := by
    rw [sub_eq_zero]
    constructor
    · intro e
      exact natCast_inj hc (canon_of_lt (by omega)) (by simpa using e)
    · intro e
      rw [e]
      simp
  rw [field_ite_iff hA] at mul
  rw [field_ite_iff hC] at add
  simp only [natV] at add mul
  rw [add_field] at add
  cases add
  rw [mul_field] at mul
  cases mul
  have key : (if w.b5 + w.b6 + w.b7 = 0 then 1 else 0) *
      ((if w.b4 < 128 then 1 else 0) + (if n = 549755813888 then 1 else 0)) =
      (if n ≤ maxBatchRows then 1 else 0) := by
    unfold maxBatchRows
    split_ifs <;> omega
  rw [← key]
  simp [natV]

/-! ## `circuit_row_weights` -/

/-- The weight of a circuit: its lane count when it is a vectorized ROM circuit, else `1`. -/
def rowWeight (c : SysCircuit) : Nat :=
  let mw := circuitMemsegWidth c.nodes c.lookups
  if mw.fst == 0 then 1
  else
    let k := romLanesOf mw.snd
    if c.mainWidth == 1 + k * (mw.snd + 2) then k else 1

theorem circuitRowWeights_cons (c : SysCircuit) (rest : SysCircuitList) :
    circuitRowWeights (.cons c rest) = .cons (rowWeight c) (circuitRowWeights rest) := by
  simp [circuitRowWeights, rowWeight]

theorem rowWeight_le (c : SysCircuit) : rowWeight c ≤ 8 := by
  unfold rowWeight
  dsimp only
  have := romLanesOf_le (circuitMemsegWidth c.nodes c.lookups).snd
  split_ifs <;> simp_all

theorem circuitRowWeights_le : ∀ (C : SysCircuitList), ∀ w ∈ (circuitRowWeights C).toL, w ≤ 8
  | .nil => by simp [circuitRowWeights, NatList.toL]
  | .cons c rest => by
    rw [circuitRowWeights_cons]
    intro w hw
    simp only [NatList.toL, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact rowWeight_le c
    · exact circuitRowWeights_le rest w hw

theorem circuitRowWeights_len : ∀ (C : SysCircuitList),
    (circuitRowWeights C).toL.length = (circuitsL C).length
  | .nil => by simp [circuitRowWeights, NatList.toL, circuitsL]
  | .cons c rest => by
    rw [circuitRowWeights_cons]
    simp [NatList.toL, circuitsL, circuitRowWeights_len rest]

theorem circuitMemsegWidth_canon_fst (ns : SysNodeList) (lks : SysLookupList) :
    Canon (circuitMemsegWidth ns lks).fst :=
  canon_of_lt (by have := circuitMemsegWidth_fst_le ns lks; omega)

/-- **`StarkVerifier::circuit_row_weights(circuits)`** holds `circuitRowWeights circuits`, in an
extension of the heap. -/
theorem circuit_row_weights_refines (C : SysCircuitList) : ∀ {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepSysCircuits h C v →
    ObsFn W "StarkVerifier::circuit_row_weights" [v] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (circuitRowWeights C) r := by
  induction C with
  | nil =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
      ⟨ld, hr, hh⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simpa [circuitRowWeights] using natL_store_nil h⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
      ⟨ld, hr, hh⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, m1, _, found, w, xv, m2, _, vo, m3, _, ld, e1, seg, hr, hh,
        rec⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨hn, hl, rfl, -, hmw, -⟩ := circuit_mk hcc
      obtain ⟨rfl, e, hcw⟩ := circuit_memseg_width_refines _ _ hn hl e1
      obtain ⟨rfl, rfl⟩ := tuple2 e
      have hfst := circuitMemsegWidth_fst_le c0.nodes c0.lookups
      have hseg : m2 = m1 ∧ xv = natV (rowWeight c0) := by
        rcases seg with ⟨hf, hr', hh'⟩ |
          ⟨kv, mm1, ccs1, mm2, ccs2, d, y1, y2, y3, hf, rl, a1, mul1, a2, s1, iz, hr', hh'⟩ |
          ⟨kv, mm1, ccs1, vz, mm2, ccs2, d, y1, y2, y3, hf, rl, a1, mul1, a2, s1, iz, hne, hr',
            hh'⟩
        · have h0 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 0 :=
            natCast_inj (b := 0) (circuitMemsegWidth_canon_fst _ _) (canon_of_lt (by omega))
              (by simpa using Value.field.inj hf)
          subst hr'
          exact ⟨hh', by simp [rowWeight, h0, natV]⟩
        · have h1 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 1 := by
            have : (circuitMemsegWidth c0.nodes c0.lookups).fst ≠ 0 := by
              intro e; apply hf; rw [e]; simp [natV]
            omega
          obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hcw rl
          simp only [natV] at a1 mul1 s1
          rw [add_field] at a1; cases a1
          rw [mul_field] at mul1; cases mul1
          rw [add_field] at a2; cases a2
          rw [sub_field] at s1; cases s1
          obtain ⟨hz, rfl⟩ := fields_is_zero iz.erase
          set sw := (circuitMemsegWidth c0.nodes c0.lookups).snd with hsw
          set k := romLanesOf sw with hk
          have heq : (c0.mainWidth : F) - (1 + (k : F) * ((sw : F) + 2)) = 0 := by
            by_contra hne'
            simp only [hne', ↓reduceIte] at hz
            exact zero_ne_one_F (Value.field.inj hz).symm
          subst hr'
          refine ⟨hh', ?_⟩
          unfold rowWeight
          simp only [h1, ← hsw, ← hk]
          by_cases hk1 : k = 1
          · simp [hk1]
          · have hsw12 : sw ≤ 12 := by
              rw [hk] at hk1; unfold romLanesOf at hk1; split_ifs at hk1 <;> omega
            have hk8 : k ≤ 8 := romLanesOf_le sw
            have hnat : c0.mainWidth = 1 + k * (sw + 2) :=
              natCast_inj hmw (canon_of_lt (by
                have := Nat.mul_le_mul hk8 (Nat.add_le_add_right hsw12 2); omega))
                (by push_cast; exact sub_eq_zero.mp heq)
            simp [hnat]
        · have h1 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 1 := by
            have : (circuitMemsegWidth c0.nodes c0.lookups).fst ≠ 0 := by
              intro e; apply hf; rw [e]; simp [natV]
            omega
          obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hcw rl
          simp only [natV] at a1 mul1 s1
          rw [add_field] at a1; cases a1
          rw [mul_field] at mul1; cases mul1
          rw [add_field] at a2; cases a2
          rw [sub_field] at s1; cases s1
          obtain ⟨rfl, rfl⟩ := fields_is_zero iz.erase
          set sw := (circuitMemsegWidth c0.nodes c0.lookups).snd with hsw
          set k := romLanesOf sw with hk
          have hne2 : c0.mainWidth ≠ 1 + k * (sw + 2) := by
            intro e
            apply hne
            have : (c0.mainWidth : F) - (1 + (k : F) * ((sw : F) + 2)) = 0 := by
              rw [e]; push_cast; ring
            simp [this]
          subst hr'
          refine ⟨hh', ?_⟩
          unfold rowWeight
          simp [h1, ← hsw, ← hk, hne2, natV]
      obtain ⟨rfl, rfl⟩ := hseg
      obtain ⟨ext, hrw⟩ := ih hrest rec
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_⟩
      rw [circuitRowWeights_cons]
      exact natL_store_cons (canon_of_lt (by have := rowWeight_le c0; omega)) hrw

end Refine.StarkVerifier
