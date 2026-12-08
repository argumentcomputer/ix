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

The field sums are exact: a weight is at most `16` (`S7-01` + `S7-02`), a height at most `2^32`,
a shard has fewer than `2^16` active circuits (`SysOk`), so a shard's rows are below `2^52` and
the running total below `2^39 + 2^52`, far below the Goldilocks order. The lookup counts are read
as field elements (`Lists::length`), so they are taken below the order (`LookupCountsOk`, which
the key reader gives: they are `u16` counts). -/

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

/-- Every arm of `StarkVerifier::rom_lanes_of` returns a lane count in `1..8` without touching
the heap. -/
theorem rom_lanes_of_range {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::rom_lanes_of" [v] h r h' cs) :
    h' = h ∧ ∃ k, r = natV k ∧ 1 ≤ k ∧ k ≤ 8 := by
  have arm : ∀ (k : Nat), 1 ≤ k → k ≤ 8 → r = .field (k : F) → h' = h →
      h' = h ∧ ∃ k', r = natV k' ∧ 1 ≤ k' ∧ k' ≤ 8 :=
    fun k h1 h8 hr hh => ⟨hh, k, hr, h1, h8⟩
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::rom_lanes_of».obs ob with
    ⟨_, hr, hh, -⟩ | ⟨_, _, hr, hh, -⟩ | ⟨_, _, _, hr, hh, -⟩ | ⟨_, _, _, _, hr, hh, -⟩ |
    ⟨_, _, _, _, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, hh, -⟩
  · exact arm 8 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 8 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 8 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 8 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 8 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 4 (by decide) (by decide) (by simpa using hr) hh
  · exact arm 1 (by decide) (by decide) (by simpa using hr) hh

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

/-! ## `CALL`-channel receive pulls & `circuit_row_weights` (`S7-01` + `S7-02`) -/

/-- Whether a node is a current-row main trace column (`SysNode.var 1 0 _`). -/
def nodeIsMainCur : SysNode → Nat
  | .var 1 0 _ => 1
  | _ => 0

/-- Whether `nodes[id]` is `Neg(Var(1, 0, _))`. -/
def nodeIsNegMainCur (ns : SysNodeList) (id : Nat) : Nat :=
  match sysNodeLookup ns id with
  | .neg inner => nodeIsMainCur (sysNodeLookup ns inner)
  | _ => 0

theorem nodeIsMainCur_le (n : SysNode) : nodeIsMainCur n ≤ 1 := by
  cases n <;> simp [nodeIsMainCur]
  split <;> simp

theorem nodeIsNegMainCur_le (ns : SysNodeList) (id : Nat) : nodeIsNegMainCur ns id ≤ 1 := by
  unfold nodeIsNegMainCur
  cases sysNodeLookup ns id <;> simp [nodeIsMainCur_le]

/-- **`StarkVerifier::node_is_main_cur(nodes, id)`** is `nodeIsMainCur (sysNodeLookup ns id)`. -/
theorem node_is_main_cur_refines {ns : SysNodeList} {i : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSysNodes h ns v) (hi : Canon i)
    (ob : ObsFn W "StarkVerifier::node_is_main_cur" [v, natV i] h r h' cs) :
    h' = h ∧ r = natV (nodeIsMainCur (sysNodeLookup ns i)) := by
  have hs' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
      (sysNodesL ns) v := hs
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_main_cur».obs ob with
    ⟨m1, cs1, xs, xo, xi, xt, yt, m2, cs2, vs, cs3, e1, hsub, iz1, iz2, hmul, -⟩ |
    ⟨w, m1, cs1, e1, hne, hr, hh, -⟩
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    rw [sysNodeLookup_get ns i hlt]
    revert hn
    cases hnd : (sysNodesL ns)[i] with
    | var s o ix =>
      rintro ⟨hv, cs_can, co_can, -⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      simp only [natV] at hsub
      rw [sub_field] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero iz1.erase
      obtain ⟨rfl, rfl⟩ := fields_is_zero iz2.erase
      have h1 : (((s : F) - 1 = 0) ↔ s = 1) := by
        simpa using isZero_sub_canon cs_can (canon_of_lt (n := 1) (by omega))
      have h0 : (((o : F) = 0) ↔ o = 0) := by
        constructor
        · intro e; exact natCast_inj co_can (canon_of_lt (by omega)) (by simpa using e)
        · intro e; rw [e]; simp
      rw [field_ite_iff h1, field_ite_iff h0] at hmul
      simp only [natV] at hmul
      rw [mul_field] at hmul; cases hmul
      refine ⟨rfl, ?_⟩
      by_cases hs1 : s = 1 <;> by_cases ho0 : o = 0 <;> simp [hs1, ho0, nodeIsMainCur, natV]
    | _ =>
      intro hn
      exfalso
      first
      | (obtain ⟨hv, -⟩ := hn; exact ctor_ne (by decide) hv)
      | exact ctor_ne (by decide) hn
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    rw [sysNodeLookup_get ns i hlt]
    subst hr
    revert hn
    cases (sysNodesL ns)[i] with
    | var s o ix =>
      rintro ⟨hv, -⟩
      exact (hne _ rfl (by simpa [sysNodeE] using hv)).elim
    | _ => intros; exact ⟨hh, by simp [nodeIsMainCur, natV]⟩

/-- **`StarkVerifier::node_is_neg_main_cur(nodes, id)`** is `nodeIsNegMainCur ns id`. -/
theorem node_is_neg_main_cur_refines {ns : SysNodeList} {i : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSysNodes h ns v) (hi : Canon i)
    (ob : ObsFn W "StarkVerifier::node_is_neg_main_cur" [v, natV i] h r h' cs) :
    h' = h ∧ r = natV (nodeIsNegMainCur ns i) := by
  have hs' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
      (sysNodesL ns) v := hs
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_neg_main_cur».obs ob with
    ⟨m1, cs1, xi, cs2, e1, e2, -⟩ | ⟨w, m1, cs1, e1, hne, hr, hh, -⟩
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    unfold nodeIsNegMainCur
    rw [sysNodeLookup_get ns i hlt]
    revert hn
    cases (sysNodesL ns)[i] with
    | neg inner =>
      rintro ⟨hv, ci_can⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      subst hv
      exact node_is_main_cur_refines hs ci_can e2
    | _ =>
      intro hn
      exfalso
      first
      | (obtain ⟨hv, -⟩ := hn; exact ctor_ne (by decide) hv)
      | exact ctor_ne (by decide) hn
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    unfold nodeIsNegMainCur
    rw [sysNodeLookup_get ns i hlt]
    subst hr
    revert hn
    cases (sysNodesL ns)[i] with
    | neg inner =>
      rintro ⟨hv, -⟩
      exact (hne _ rfl (by simpa [sysNodeE] using hv)).elim
    | _ => intros; exact ⟨hh, by simp [natV]⟩

theorem lookupIsCallPull_cons (ns : SysNodeList) (lk : SysLookup) (a0 : Nat) (rest : NatList)
    (h : lk.args = .cons a0 rest) :
    lookupIsCallPull ns lk =
      nodeIsNegMainCur ns lk.multNode * (nodeConst (sysNodeLookup ns a0)).fst *
        ((if (nodeConst (sysNodeLookup ns a0)).snd = 1 then 1 else 0) +
         (if (nodeConst (sysNodeLookup ns a0)).snd = 2 then 1 else 0)) := by
  rcases lk with ⟨mid, args⟩
  dsimp only at h
  subst h
  unfold lookupIsCallPull nodeIsNegMainCur
  dsimp only
  cases sysNodeLookup ns a0 with
  | const ch =>
    dsimp only
    cases sysNodeLookup ns mid with
    | neg inner =>
      dsimp only
      unfold nodeIsMainCur
      cases sysNodeLookup ns inner with
      | var s o ix =>
        by_cases h1 : ch = 1
        · subst h1; by_cases hs : s = 1 <;> by_cases ho : o = 0 <;> simp [nodeConst, hs, ho]
        · by_cases h2 : ch = 2
          · subst h2; by_cases hs : s = 1 <;> by_cases ho : o = 0 <;> simp [nodeConst, hs, ho]
          · simp [nodeConst, h1, h2]
      | _ =>
        by_cases h1 : ch = 1
        · subst h1; simp [nodeConst]
        · by_cases h2 : ch = 2
          · subst h2; simp [nodeConst]
          · simp [nodeConst, h1, h2]
    | _ =>
      by_cases h1 : ch = 1
      · subst h1; simp [nodeConst]
      · by_cases h2 : ch = 2
        · subst h2; simp [nodeConst]
        · simp [nodeConst, h1, h2]
  | _ => simp [nodeConst]

theorem lookupIsCallPull_le (ns : SysNodeList) (lk : SysLookup) :
    lookupIsCallPull ns lk ≤ 1 := by
  rcases lk with ⟨mid, args⟩
  unfold lookupIsCallPull
  cases args with
  | nil => simp
  | cons a0 _ =>
    dsimp only
    cases sysNodeLookup ns a0 with
    | const ch =>
      dsimp only
      by_cases hc : (ch == 1 || ch == 2) = true
      · simp only [hc, ↓reduceIte]
        cases sysNodeLookup ns mid with
        | neg inner =>
          dsimp only
          cases sysNodeLookup ns inner with
          | var s o _ => by_cases hs : s = 1 <;> by_cases ho : o = 0 <;> simp [hs, ho]
          | _ => simp
        | _ => simp
      · simp [hc]
    | _ => simp

/-- **`StarkVerifier::lookup_is_call_pull(nodes, lk)`** is `lookupIsCallPull ns lk`. -/
theorem lookup_is_call_pull_refines {ns : SysNodeList} {lk : SysLookup} {nv lv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hn : RepSysNodes h ns nv) (hl : RepSysLookup h lk lv)
    (ob : ObsFn W "StarkVerifier::lookup_is_call_pull" [nv, lv] h r h' cs) :
    h' = h ∧ r = natV (lookupIsCallPull ns lk) := by
  obtain ⟨av, rfl, hmidC, ha⟩ := hl
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_is_call_pull».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hlk, ld, nc, nm, sub1, iz1, sub2, iz2, add1, mul1, hh', mul2, -⟩ |
    ⟨_, _, _, hlk, ld, hne, hr, hh, -⟩
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨rfl, rfl⟩ := hlk
    obtain ⟨a0, l1, he1, rfl, c0, -⟩ := natL_cons ha ld
    obtain ⟨rfl, -, e0, k0⟩ := node_const_opt_refines hn c0 nc
    obtain ⟨rfl, rfl⟩ := tuple2 e0
    obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hn hmidC nm
    simp only [natV] at sub1 sub2 mul1
    rw [sub_field] at sub1; cases sub1
    obtain ⟨rfl, rfl⟩ := fields_is_zero iz1.erase
    rw [sub_field] at sub2; cases sub2
    obtain ⟨rfl, rfl⟩ := fields_is_zero iz2.erase
    have h1 : (((nodeConst (sysNodeLookup ns a0)).snd : F) - 1 = 0) ↔
        (nodeConst (sysNodeLookup ns a0)).snd = 1 := by
      simpa using isZero_sub_canon k0 (canon_of_lt (n := 1) (by omega))
    have h2 : (((nodeConst (sysNodeLookup ns a0)).snd : F) - 2 = 0) ↔
        (nodeConst (sysNodeLookup ns a0)).snd = 2 := by
      simpa using isZero_sub_canon k0 (canon_of_lt (n := 2) (by omega))
    rw [field_ite_iff h1, field_ite_iff h2] at add1
    simp only [natV] at add1
    rw [add_field] at add1; cases add1
    rw [mul_field] at mul1; cases mul1
    rw [mul_field] at mul2; cases mul2
    subst hh'
    refine ⟨rfl, ?_⟩
    rw [lookupIsCallPull_cons ns lk a0 l1 he1]
    simp [natV]
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨-, rfl⟩ := hlk
    have he1 := natL_not_cons ha ld hne
    subst hr
    exact ⟨hh, by simp [lookupIsCallPull, he1, natV]⟩

theorem circuitCallPulls_le_len (ns : SysNodeList) :
    ∀ lks : SysLookupList, circuitCallPulls ns lks ≤ (lookupsL lks).length
  | .nil => by simp [circuitCallPulls, lookupsL]
  | .cons lk rest => by
    simp only [circuitCallPulls, lookupsL, List.length_cons]
    have h1 := lookupIsCallPull_le ns lk
    have h2 := circuitCallPulls_le_len ns rest
    omega

/-- **`StarkVerifier::circuit_call_pulls(nodes, lks)`** is `circuitCallPulls ns lks`. -/
theorem circuit_call_pulls_refines (ns : SysNodeList) (lks : SysLookupList) :
    ∀ {nv lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysNodes h ns nv → RepSysLookups h lks lv →
    ObsFn W "StarkVerifier::circuit_call_pulls" [nv, lv] h r h' cs →
    h' = h ∧ r = natV (circuitCallPulls ns lks) := by
  induction lks with
  | nil =>
    intro nv lv r h h' cs _ hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_call_pulls».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, ld, -⟩
    · subst hr; exact ⟨hh, by simp [circuitCallPulls, natV]⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro nv lv r h h' cs hn hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_call_pulls».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, _, _, _, ld, e1, e2, hadd, -⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk1, rest1, he, hlk, hrest⟩ := lkL_cons hl ld
      cases he
      obtain ⟨rfl, rfl⟩ := lookup_is_call_pull_refines hn hlk e1
      obtain ⟨rfl, rfl⟩ := ih hn hrest e2
      simp only [natV] at hadd
      rw [add_field] at hadd; cases hadd
      exact ⟨rfl, by simp [circuitCallPulls, natV]⟩

private theorem cpw_arm {pulls k : Nat} (hc : Canon pulls) {c d : F}
    (hck : c = (k : F)) (hd : d = ((if k == 0 then 1 else k : Nat) : F))
    {r : SourceValue F} {h h' : Heap F}
    (hx : (natV pulls : SourceValue F) = .field c) (hr : r = .field d) (hh : h' = h)
    (hk : k ≤ 16) : h' = h ∧ pulls ≤ 16 ∧ r = natV (if pulls == 0 then 1 else pulls) := by
  subst hck hd
  have : pulls = k := natCast_inj hc (canon_of_lt (by omega)) (Value.field.inj hx)
  subst this hr
  exact ⟨hh, hk, rfl⟩

/-- **`StarkVerifier::call_pull_weight(pulls)`** when its result is nonzero (`assert_eq!(is_zero(w), 0)`)
forces `pulls ≤ 16` (`S7-02`) and equals `if pulls == 0 then 1 else pulls`. -/
theorem call_pull_weight_nonzero_refines {pulls : Nat} (hc : Canon pulls)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::call_pull_weight" [natV pulls] h r h' cs)
    (hnz : r ≠ .field 0) :
    h' = h ∧ pulls ≤ 16 ∧ r = natV (if pulls == 0 then 1 else pulls) := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::call_pull_weight».obs ob with
    ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ |
    ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ |
    ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ |
    ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ | ⟨hx, hr, hh, -⟩ |
    ⟨hx, hr, hh, -⟩ | ⟨hr, -, -⟩
  · exact cpw_arm hc (k := 0) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 1) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 2) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 3) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 4) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 5) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 6) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 7) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 8) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 9) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 10) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 11) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 12) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 13) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 14) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 15) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact cpw_arm hc (k := 16) (by norm_num) (by norm_num) hx hr hh (by decide)
  · exact (hnz hr).elim

/-! ## `circuit_unseg_rom_width` -/

private theorem fieldLength_name_br :
    «Lists::length<Field>» = (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

private theorem fieldNodeEnum_eq_br :
    «Lists::Node<Field>» = nodeEnumName .field := by
  decide +kernel

private theorem natListLen_eq_toL : ∀ l : NatList, natListLen l = l.toL.length
  | .nil => rfl
  | .cons _ t => by simp [natListLen, NatList.toL, natListLen_eq_toL t]; omega

private theorem lookup_rom_pull_width_seg {ns : SysNodeList} {mid : Nat}
    {e1 e2 e3 r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hns : RepSysNodes h ns e2) (hmid : Canon mid)
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_rom_pull_width».Seg_imqniyuc
      (natV mid) e1 e2 e3 h r h' cs) :
    h' = h ∧ r = natV (if nodeIsNegMult ns mid then 1 else 0) := by
  have hns' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
      (sysNodesL ns) e2 := hns
  rcases seg with
    ⟨_, _, _, elu, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, elu, enc, ez, hmul, -⟩ |
    ⟨_, _, _, elu, hneNeg, hneSub, hr, hh, -⟩
  · rw [lookupNode_name] at elu
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hmid hns' elu
    rw [← sysNodeLookup_get ns mid hlt] at hn
    cases hnd : sysNodeLookup ns mid with
    | neg a => exact ⟨hh, by simp [hr, nodeIsNegMult, hnd, natV]⟩
    | _ =>
      rw [hnd] at hn; simp only [RepSysNode] at hn
      try (obtain ⟨hn, -⟩ := hn)
      simp at hn
  · rw [lookupNode_name] at elu
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hmid hns' elu
    rw [← sysNodeLookup_get ns mid hlt] at hn
    cases hnd : sysNodeLookup ns mid with
    | sub z b =>
      rw [hnd] at hn
      obtain ⟨heq, hz, -⟩ := hn
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, _, hnc, hcc⟩ := node_const_opt_refines hns hz enc
      obtain ⟨rfl, rfl⟩ := tuple2 hnc
      obtain ⟨rfl, hh⟩ := fields_is_zero ez.erase
      rw [natV, mul_field] at hmul; cases hmul
      refine ⟨hh, ?_⟩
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
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hmid hns' elu
    rw [← sysNodeLookup_get ns mid hlt] at hn
    refine ⟨hh, ?_⟩
    cases hnd : sysNodeLookup ns mid with
    | neg _ => rw [hnd] at hn; exact absurd hn.1 (hneNeg _ rfl)
    | sub _ _ => rw [hnd] at hn; exact absurd hn.1 (hneSub _ rfl)
    | _ => simp [hr, nodeIsNegMult, hnd, natV]

theorem lookup_rom_pull_width_refines {ns : SysNodeList} {lk : SysLookup}
    {vn vl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hns : RepSysNodes h ns vn) (hlk : RepSysLookup h lk vl)
    (hargLen : lk.args.toL.length < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::lookup_rom_pull_width" [vn, vl] h r h' cs) :
    h' = h ∧
      r = .tuple [natV (lookupRomPullWidth ns lk).fst, natV (lookupRomPullWidth ns lk).snd] ∧
      Canon (lookupRomPullWidth ns lk).snd := by
  obtain ⟨av, hlv, hm, ha⟩ := hlk
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_rom_pull_width».obs ob with
    ⟨_, _, _, _, hmk, eseg, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmk, eseg, hne0, ld0, ld1, ld2, enc0, enc1, elen3, hadd3, hmul01, hsub2, ez2, hmul2, haddw, hsubl, ezl,
      hmul3, hr, hmulw, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hmk, eseg, hne0, ld0, ld1, ld2, hneCons, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, hmk, eseg, hne0, ld0, ld1, hneCons, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, hmk, eseg, hne0, ld0, hneCons, hr, hh, -⟩
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, hres⟩ := lookup_rom_pull_width_seg hns hm eseg
    have hnm : nodeIsNegMult ns lk.multNode = false := by
      cases hb : nodeIsNegMult ns lk.multNode
      · rfl
      · rw [hb] at hres; simp [natV] at hres
    exact ⟨hh, by simp [hr, lookupRomPullWidth, hnm, natV],
      by simp [lookupRomPullWidth, hnm]; exact canon_of_lt (by omega)⟩
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, hres⟩ := lookup_rom_pull_width_seg hns hm eseg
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
    rw [fieldLength_name_br] at elen3
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hr3 elen3
    rw [add_field] at hadd3; cases hadd3
    rw [natV, natV, mul_field] at hmul01; cases hmul01
    rw [sub_field] at hsub2; cases hsub2
    obtain ⟨rfl, rfl⟩ := fields_is_zero ez2.erase
    rw [mul_field] at hmul2; cases hmul2
    rw [natV, add_field] at haddw; cases haddw
    rw [sub_field] at hsubl; cases hsubl
    obtain ⟨rfl, rfl⟩ := fields_is_zero ezl.erase
    rw [mul_field] at hmul3; cases hmul3
    rw [natV, mul_field] at hmulw; cases hmulw
    subst hr hh
    refine ⟨rfl, ?_⟩
    have hr3len := natListLen_eq_toL r3
    have hr3lt : r3.toL.length < 2 ^ 16 := by
      rw [hargs0] at hargLen; simp [NatList.toL] at hargLen; omega
    unfold lookupRomPullWidth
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
      · refine ⟨?_, by simp [h2, hw, hc1]⟩
        simp [h2, hw, hweq.2 hw, natV]
      · refine ⟨?_, by simp [h2, hw]; exact canon_of_lt (by omega)⟩
        simp [h2, hw, mt hweq.1 hw, natV]
      · refine ⟨?_, by simp [h2, hw]; exact canon_of_lt (by omega)⟩
        simp [h2, hw, mt h2eq.1 h2, natV]
      · refine ⟨?_, by simp [h2, hw]; exact canon_of_lt (by omega)⟩
        simp [h2, hw, mt h2eq.1 h2, natV]
    all_goals exact ⟨by simp [natV], canon_of_lt (by omega)⟩
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -⟩ := lookup_rom_pull_width_seg hns hm eseg
    obtain ⟨a0, r1, hargs0, -, -, hr1⟩ := natL_cons ha ld0
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld1
    cases r2 with
    | nil =>
      exact ⟨hh, by simp [hr, lookupRomPullWidth, hargs0, natV],
        by simp [lookupRomPullWidth, hargs0]; exact canon_of_lt (by omega)⟩
    | cons _ _ =>
      rw [fieldNodeEnum_eq_br] at hneCons
      rcases repList_load hr2 ld2 with ⟨hnil, _⟩ | ⟨_, _, _, _, _, heq, _, _⟩
      · simp [NatList.toL] at hnil
      · exact absurd heq (hneCons _ rfl)
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -⟩ := lookup_rom_pull_width_seg hns hm eseg
    obtain ⟨a0, r1, hargs0, -, -, hr1⟩ := natL_cons ha ld0
    cases r1 with
    | nil =>
      exact ⟨hh, by simp [hr, lookupRomPullWidth, hargs0, natV],
        by simp [lookupRomPullWidth, hargs0]; exact canon_of_lt (by omega)⟩
    | cons _ _ =>
      rw [fieldNodeEnum_eq_br] at hneCons
      rcases repList_load hr1 ld1 with ⟨hnil, _⟩ | ⟨_, _, _, _, _, heq, _, _⟩
      · simp [NatList.toL] at hnil
      · exact absurd heq (hneCons _ rfl)
  · rw [hlv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨rfl, -⟩ := lookup_rom_pull_width_seg hns hm eseg
    cases hargs : lk.args with
    | nil =>
      exact ⟨hh, by simp [hr, lookupRomPullWidth, hargs, natV],
        by simp [lookupRomPullWidth, hargs]; exact canon_of_lt (by omega)⟩
    | cons _ _ =>
      rw [hargs] at ha
      rw [fieldNodeEnum_eq_br] at hneCons
      rcases repList_load ha ld0 with ⟨hnil, _⟩ | ⟨_, _, _, _, _, heq, _, _⟩
      · simp [NatList.toL] at hnil
      · exact absurd heq (hneCons _ rfl)

private theorem lookupRomPullWidth_fst_bit (ns : SysNodeList) (lk : SysLookup) :
    (lookupRomPullWidth ns lk).fst = 0 ∨ (lookupRomPullWidth ns lk).fst = 1 := by
  rcases lk with ⟨mid, args⟩
  unfold lookupRomPullWidth
  by_cases hnm : (!nodeIsNegMult ns mid) = true
  · simp [hnm]
  · simp only [hnm, Bool.false_eq_true, ↓reduceIte]
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, r3⟩⟩⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · dsimp only
      cases sysNodeLookup ns a0 with
      | const c0 =>
        cases sysNodeLookup ns a1 with
        | const w =>
          by_cases hc : (c0 == 2 && w + 3 == 3 + natListLen r3) = true <;> simp [hc]
        | _ => exact .inl rfl
      | _ => exact .inl rfl

theorem circuit_unseg_rom_width_rest_refines (lks : SysLookupList) :
    ∀ {ns : SysNodeList} {w : Nat} {vn vl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepSysNodes h ns vn → RepSysLookups h lks vl → Canon w →
      (∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16) →
      ObsFn W "StarkVerifier::circuit_unseg_rom_width_rest" [vn, vl, natV w] h r h' cs →
      h' = h ∧ r = natV (circuitUnsegRomWidthRest ns lks w) := by
  induction lks with
  | nil =>
    intro ns w vn vl r h h' cs _ hl _ _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_width_rest».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [hr, circuitUnsegRomWidthRest, natV]⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro ns w vn vl r h h' cs hns hl hcw hlen ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_width_rest».obs ob with
      ⟨ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, e1, hsub, ez, hmul, erec, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, e1, hsub, ez, hmul, hne1, hr, hh, -⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk, rest, he, hlk, hrest⟩ := lkL_cons hl ld; cases he
      obtain ⟨rfl, ht, hcw1⟩ := lookup_rom_pull_width_refines hns hlk (hlen lk0 (by simp [lookupsL])) e1
      obtain ⟨rfl, rfl⟩ := tuple2 ht
      rw [natV, natV, sub_field] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero ez.erase
      rw [natV, mul_field] at hmul
      have hboth : (lookupRomPullWidth ns lk0).fst = 1 ∧ (lookupRomPullWidth ns lk0).snd = w := by
        have hm := Value.field.inj (Except.ok.inj hmul)
        rcases lookupRomPullWidth_fst_bit ns lk0 with h0 | h1
        · rw [h0] at hm; simp at hm
        · refine ⟨h1, ?_⟩
          rw [h1] at hm
          by_cases heq : ((lookupRomPullWidth ns lk0).snd : F) - (w : F) = 0
          · exact natCast_inj hcw1 hcw (sub_eq_zero.mp heq)
          · simp [heq] at hm
      obtain ⟨hh, hr⟩ := ih hns hrest hcw (fun lk' hm => hlen lk' (by simp [lookupsL, hm])) erec
      exact ⟨hh, by simp [hr, circuitUnsegRomWidthRest, hboth.1, hboth.2]⟩
    · obtain ⟨lk, rest, he, hlk, _⟩ := lkL_cons hl ld; cases he
      obtain ⟨rfl, ht, hcw1⟩ := lookup_rom_pull_width_refines hns hlk (hlen lk0 (by simp [lookupsL])) e1
      obtain ⟨rfl, rfl⟩ := tuple2 ht
      rw [natV, natV, sub_field] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero ez.erase
      rw [natV, mul_field] at hmul; cases hmul
      have hnot : ¬ ((lookupRomPullWidth ns lk0).fst = 1 ∧ (lookupRomPullWidth ns lk0).snd = w) := by
        rintro ⟨h1, hw⟩
        apply hne1
        simp [h1, hw]
      refine ⟨hh, ?_⟩
      simp only [circuitUnsegRomWidthRest, Bool.and_eq_true, beq_iff_eq, hnot, ↓reduceIte, hr, natV,
        Nat.cast_zero]

theorem circuit_unseg_rom_width_refines {ns : SysNodeList} {lks : SysLookupList}
    {vn vl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hns : RepSysNodes h ns vn) (hl : RepSysLookups h lks vl)
    (hlen : ∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::circuit_unseg_rom_width" [vn, vl] h r h' cs) :
    h' = h ∧
      r = .tuple [natV (circuitUnsegRomWidth ns lks).fst, natV (circuitUnsegRomWidth ns lks).snd] ∧
      Canon (circuitUnsegRomWidth ns lks).snd := by
  cases lks with
  | nil =>
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_width».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [hr, circuitUnsegRomWidth, natV],
        by simp [circuitUnsegRomWidth]; exact canon_of_lt (by omega)⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 =>
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_width».obs ob with
      ⟨ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ld, e1, erest, hr, hmul, hh, -⟩ |
      ⟨_, _, _, _, _, _, ld, e1, hne1, hr, hh, -⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk, rest, he, hlk, hrest⟩ := lkL_cons hl ld; cases he
      obtain ⟨rfl, ht, hcw⟩ := lookup_rom_pull_width_refines hns hlk (hlen lk0 (by simp [lookupsL])) e1
      obtain ⟨hfst, rfl⟩ := tuple2 ht
      have h1 : (lookupRomPullWidth ns lk0).fst = 1 := by
        rcases lookupRomPullWidth_fst_bit ns lk0 with h0 | h1
        · rw [h0] at hfst; simp [natV] at hfst
        · exact h1
      obtain ⟨rfl, rfl⟩ := circuit_unseg_rom_width_rest_refines rest0 hns hrest hcw
        (fun lk' hm => hlen lk' (by simp [lookupsL, hm])) erest
      rw [natV, natV, mul_field] at hmul; cases hmul
      subst hr hh
      have hrestBit : circuitUnsegRomWidthRest ns rest0 (lookupRomPullWidth ns lk0).snd = 0 ∨
          circuitUnsegRomWidthRest ns rest0 (lookupRomPullWidth ns lk0).snd = 1 := by
        have aux : ∀ (l : SysLookupList) (w : Nat),
            circuitUnsegRomWidthRest ns l w = 0 ∨ circuitUnsegRomWidthRest ns l w = 1 := fun l w => by
          induction l with
          | nil => exact .inr rfl
          | cons lk' rest' ih =>
            unfold circuitUnsegRomWidthRest
            dsimp +zetaHave only
            split_ifs
            · exact ih
            · exact .inl rfl
        exact aux rest0 _
      rcases hrestBit with h0 | h1r
      · refine ⟨rfl, ?_, by simp [circuitUnsegRomWidth, h1, h0]; exact canon_of_lt (by omega)⟩
        simp [circuitUnsegRomWidth, h1, h0, natV]
      · refine ⟨rfl, ?_, by simp [circuitUnsegRomWidth, h1, h1r, hcw]⟩
        simp [circuitUnsegRomWidth, h1, h1r, natV]
    · obtain ⟨lk, rest, he, hlk, _⟩ := lkL_cons hl ld; cases he
      obtain ⟨rfl, ht, _⟩ := lookup_rom_pull_width_refines hns hlk (hlen lk0 (by simp [lookupsL])) e1
      obtain ⟨rfl, rfl⟩ := tuple2 ht
      have h0 : (lookupRomPullWidth ns lk0).fst = 0 := by
        rcases lookupRomPullWidth_fst_bit ns lk0 with h0 | h1
        · exact h0
        · exfalso; apply hne1; simp [h1, natV]
      exact ⟨hh, by simp [hr, circuitUnsegRomWidth, h0, natV],
        by simp [circuitUnsegRomWidth, h0]; exact canon_of_lt (by omega)⟩

/-- The logical row weight of a circuit (`S7-01` + unsegmented ROM K-lane weighting), matching
`CompressWrapPure.circuitRowWeights` exactly. -/
def rowWeight (c : SysCircuit) : Nat :=
  let mw := circuitMemsegWidth c.nodes c.lookups
  if mw.fst == 0 then
    if c.prepHeight == 0 then
      let pulls := circuitCallPulls c.nodes c.lookups
      let wFn := if pulls == 0 then 1 else pulls
      let rom := circuitUnsegRomWidth c.nodes c.lookups
      if rom.fst == 1 then
        let k := romLanesOf rom.snd
        if c.mainWidth == 1 + k * (rom.snd + 2) then max k wFn else wFn
      else wFn
    else 1
  else
    let k := romLanesOf mw.snd
    if c.mainWidth == 1 + k * (mw.snd + 2) then k else 1

theorem circuitRowWeights_cons (c : SysCircuit) (rest : SysCircuitList) :
    circuitRowWeights (.cons c rest) = .cons (rowWeight c) (circuitRowWeights rest) := by
  simp [circuitRowWeights, rowWeight]

theorem circuitRowWeights_len : ∀ (C : SysCircuitList),
    (circuitRowWeights C).toL.length = (circuitsL C).length
  | .nil => by simp [circuitRowWeights, NatList.toL, circuitsL]
  | .cons c rest => by
    rw [circuitRowWeights_cons]
    simp [NatList.toL, circuitsL, circuitRowWeights_len rest]

theorem circuitMemsegWidth_canon_fst (ns : SysNodeList) (lks : SysLookupList) :
    Canon (circuitMemsegWidth ns lks).fst :=
  canon_of_lt (by have := circuitMemsegWidth_fst_le ns lks; omega)

/-- **`StarkVerifier::circuit_row_weights(circuits)`** holds a list `Wt'` matching
`circuitRowWeights circuits` (with `circuitCallPullsOk circuits = 1`), in an extension of the heap,
with every weight at most `16` (`S7-01` + `S7-02`). -/
theorem circuit_row_weights_refines (C : SysCircuitList) : ∀ {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepSysCircuits h C v →
    (∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) →
    (∀ c ∈ circuitsL C, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16) →
    ObsFn W "StarkVerifier::circuit_row_weights" [v] h r h' cs →
    Heap.Extends h h' ∧ circuitCallPullsOk C = 1 ∧ ∃ Wt', RepNatList h' Wt' r ∧
      (∀ w ∈ Wt'.toL, w ≤ 16) ∧ List.Forall₂ (· ≤ ·) (circuitRowWeights C).toL Wt'.toL := by
  induction C with
  | nil =>
    intro v r h h' cs hc _ _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
      ⟨ld, hr, hh⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.snoc _ _, rfl, .nil, by simpa [circuitRowWeights] using natL_store_nil h,
        by simp [NatList.toL], by simp [circuitRowWeights, NatList.toL]⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc hlk harg ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
      ⟨ld, hr, hh⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, m1, _, found, w, xv, m2, _, vo, m3, _, ld, e1, seg, hr, hh,
        rec⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨hn, hl, rfl, rfl, hmw, hph⟩ := circuit_mk hcc
      obtain ⟨rfl, e, hcw⟩ := circuit_memseg_width_refines _ _ hn hl e1
      obtain ⟨rfl, rfl⟩ := tuple2 e
      have hfst := circuitMemsegWidth_fst_le c0.nodes c0.lookups
      have hlk0 : (lookupsL c0.lookups).length < 2 ^ 16 := hlk c0 (by simp [circuitsL])
      have harg0 : ∀ lk ∈ lookupsL c0.lookups, lk.args.toL.length < 2 ^ 16 :=
        harg c0 (by simp [circuitsL])
      have hseg : Heap.Extends m1 m2 ∧
          (¬ ((circuitMemsegWidth c0.nodes c0.lookups).fst = 0 ∧ c0.prepHeight = 0 ∧
            circuitCallPulls c0.nodes c0.lookups > 16)) ∧
          ∃ wt0, xv = natV wt0 ∧ rowWeight c0 ≤ wt0 ∧ wt0 ≤ 16 := by
        rcases seg with
          ⟨vp, mp1, csp1, vw, mp2, csp2, vz, mp3, csp3, mp4, csp4, wrom, kv, mp5, csp5, mp6, csp6,
            _, _, _, _, _, hf, hph0, ecp, ecpw, iz, hiz0, eur, erl, a1, mul1, a2, s1, iz2, efmax, -⟩ |
          ⟨vp, mp1, csp1, vw, mp2, csp2, vz, mp3, csp3, mp4, csp4, wrom, kv, mp5, csp5, _, mp6, csp6,
            _, _, _, _, hf, hph0, ecp, ecpw, iz, hiz0, eur, erl, a1, mul1, a2, s1, iz2, hne2, hr', hh', -⟩ |
          ⟨vp, mp1, csp1, vw, mp2, csp2, vz, mp3, csp3, mp4, csp4, _, _, hf, hph0, ecp, ecpw, iz,
            hiz0, eur, hneR, hr', hh', -⟩ |
          ⟨hf, hphne, hr', hh', -⟩ |
          ⟨kv, mm1, ccs1, mm2, ccs2, d, y1, y2, y3, hf, rl, a1, mul1, a2, s1, iz, hr', hh', -⟩ |
          ⟨kv, mm1, ccs1, vz, mm2, ccs2, d, y1, y2, y3, hf, rl, a1, mul1, a2, s1, iz, hne, hr',
            hh', -⟩
        · have h0 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 0 :=
            natCast_inj (b := 0) (circuitMemsegWidth_canon_fst _ _) (canon_of_lt (by omega))
              (by simpa using Value.field.inj hf)
          have hph_zero : c0.prepHeight = 0 :=
            natCast_inj (b := 0) hph (canon_of_lt (by omega))
              (by simpa using Value.field.inj hph0)
          obtain ⟨rfl, rfl⟩ := circuit_call_pulls_refines _ _ hn hl ecp
          have hpLen : circuitCallPulls c0.nodes c0.lookups < 2 ^ 16 :=
            Nat.lt_of_le_of_lt (circuitCallPulls_le_len _ _) hlk0
          have hnz : vw ≠ .field 0 := by
            intro hvw0
            subst hvw0
            obtain ⟨hz, rfl⟩ := fields_is_zero iz.erase
            simp only [↓reduceIte] at hz
            rw [hz] at hiz0
            exact zero_ne_one_F (Value.field.inj hiz0).symm
          obtain ⟨rfl, hple16, rfl⟩ :=
            call_pull_weight_nonzero_refines (canon_of_lt (by omega)) ecpw hnz
          obtain ⟨-, rfl⟩ := fields_is_zero iz.erase
          obtain ⟨rfl, hromt, hcrom⟩ := circuit_unseg_rom_width_refines hn hl harg0 eur
          obtain ⟨hrom1F, rfl⟩ := tuple2 hromt
          have hrom1 : (circuitUnsegRomWidth c0.nodes c0.lookups).fst = 1 := by
            have hbit : (circuitUnsegRomWidth c0.nodes c0.lookups).fst = 0 ∨
                (circuitUnsegRomWidth c0.nodes c0.lookups).fst = 1 := by
              unfold circuitUnsegRomWidth
              cases c0.lookups with
              | nil => exact .inl rfl
              | cons lk' rest' =>
                dsimp only
                split_ifs with h1'
                · exact .inr (by simpa using h1')
                · exact .inl rfl
                · exact .inl rfl
            rcases hbit with h0r | h1r
            · rw [h0r] at hrom1F; simp [natV] at hrom1F
            · exact h1r
          obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hcrom erl
          simp only [natV] at a1 mul1 s1
          rw [add_field] at a1; cases a1
          rw [mul_field] at mul1; cases mul1
          rw [add_field] at a2; cases a2
          rw [sub_field] at s1; cases s1
          obtain ⟨hz, rfl⟩ := fields_is_zero iz2.erase
          set sw := (circuitUnsegRomWidth c0.nodes c0.lookups).snd with hsw
          set k := romLanesOf sw with hk
          set wFn := (if (circuitCallPulls c0.nodes c0.lookups == 0) = true then 1
            else circuitCallPulls c0.nodes c0.lookups) with hwFn
          have heq : (c0.mainWidth : F) - (1 + (k : F) * ((sw : F) + 2)) = 0 := by
            by_contra hne'
            simp only [hne', ↓reduceIte] at hz
            exact zero_ne_one_F (Value.field.inj hz).symm
          have hk8 : k ≤ 8 := romLanesOf_le sw
          have hwFn1 : 1 ≤ wFn := by
            rw [hwFn]; split_ifs with h0'
            · omega
            · simp only [beq_iff_eq] at h0'; omega
          have hwFn16 : wFn ≤ 16 := by rw [hwFn]; split_ifs <;> omega
          obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
            (canon_of_lt (by omega)) efmax.erase
          have hmaxEq : max2Nat k wFn = max k wFn := by unfold max2Nat; split_ifs <;> omega
          refine ⟨Heap.Extends.refl _, by omega, max2Nat k wFn, rfl, ?_, ?_⟩
          · rw [hmaxEq]
            unfold rowWeight
            simp only [h0, hph_zero, hrom1, ← hsw, ← hk, ← hwFn, beq_self_eq_true, ↓reduceIte]
            by_cases hk1 : k = 1
            · rw [hk1]; split_ifs <;> omega
            · have hsw12 : sw ≤ 12 := by
                rw [hk] at hk1; unfold romLanesOf at hk1; split_ifs at hk1 <;> omega
              have hnat : c0.mainWidth = 1 + k * (sw + 2) :=
                natCast_inj hmw (canon_of_lt (by
                  have := Nat.mul_le_mul hk8 (Nat.add_le_add_right hsw12 2); omega))
                  (by push_cast; exact sub_eq_zero.mp heq)
              simp [hnat]
          · rw [hmaxEq]; omega
        · have h0 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 0 :=
            natCast_inj (b := 0) (circuitMemsegWidth_canon_fst _ _) (canon_of_lt (by omega))
              (by simpa using Value.field.inj hf)
          have hph_zero : c0.prepHeight = 0 :=
            natCast_inj (b := 0) hph (canon_of_lt (by omega))
              (by simpa using Value.field.inj hph0)
          obtain ⟨rfl, rfl⟩ := circuit_call_pulls_refines _ _ hn hl ecp
          have hpLen : circuitCallPulls c0.nodes c0.lookups < 2 ^ 16 :=
            Nat.lt_of_le_of_lt (circuitCallPulls_le_len _ _) hlk0
          have hnz : vw ≠ .field 0 := by
            intro hvw0
            subst hvw0
            obtain ⟨hz, rfl⟩ := fields_is_zero iz.erase
            simp only [↓reduceIte] at hz
            rw [hz] at hiz0
            exact zero_ne_one_F (Value.field.inj hiz0).symm
          obtain ⟨rfl, hple16, rfl⟩ :=
            call_pull_weight_nonzero_refines (canon_of_lt (by omega)) ecpw hnz
          obtain ⟨-, rfl⟩ := fields_is_zero iz.erase
          obtain ⟨rfl, hromt, hcrom⟩ := circuit_unseg_rom_width_refines hn hl harg0 eur
          obtain ⟨hrom1F, rfl⟩ := tuple2 hromt
          obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hcrom erl
          simp only [natV] at a1 mul1 s1
          rw [add_field] at a1; cases a1
          rw [mul_field] at mul1; cases mul1
          rw [add_field] at a2; cases a2
          rw [sub_field] at s1; cases s1
          obtain ⟨rfl, rfl⟩ := fields_is_zero iz2.erase
          set sw := (circuitUnsegRomWidth c0.nodes c0.lookups).snd with hsw
          set k := romLanesOf sw with hk
          set wFn := (if (circuitCallPulls c0.nodes c0.lookups == 0) = true then 1
            else circuitCallPulls c0.nodes c0.lookups) with hwFn
          have hne_mw : c0.mainWidth ≠ 1 + k * (sw + 2) := by
            intro e
            apply hne2
            have : (c0.mainWidth : F) - (1 + (k : F) * ((sw : F) + 2)) = 0 := by
              rw [e]; push_cast; ring
            simp [this]
          subst hr' hh'
          refine ⟨Heap.Extends.refl _, by omega, wFn, rfl, ?_, ?_⟩
          · unfold rowWeight
            dsimp +zetaHave only
            by_cases hrom1' : ((circuitUnsegRomWidth c0.nodes c0.lookups).fst == 1) = true
            · simp only [h0, hph_zero, hrom1', ← hsw, ← hk, ← hwFn, beq_self_eq_true, ↓reduceIte]
              have hneB : (c0.mainWidth == 1 + k * (sw + 2)) = false := beq_eq_false_iff_ne.mpr hne_mw
              simp only [hneB, Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_refl wFn
            · simp only [h0, hph_zero, hrom1', ← hwFn, beq_self_eq_true, Bool.false_eq_true,
                ↓reduceIte]
              exact Nat.le_refl wFn
          · rw [hwFn]; split_ifs <;> omega
        · have h0 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 0 :=
            natCast_inj (b := 0) (circuitMemsegWidth_canon_fst _ _) (canon_of_lt (by omega))
              (by simpa using Value.field.inj hf)
          have hph_zero : c0.prepHeight = 0 :=
            natCast_inj (b := 0) hph (canon_of_lt (by omega))
              (by simpa using Value.field.inj hph0)
          obtain ⟨rfl, rfl⟩ := circuit_call_pulls_refines _ _ hn hl ecp
          have hpLen : circuitCallPulls c0.nodes c0.lookups < 2 ^ 16 :=
            Nat.lt_of_le_of_lt (circuitCallPulls_le_len _ _) hlk0
          have hnz : vw ≠ .field 0 := by
            intro hvw0
            subst hvw0
            obtain ⟨hz, rfl⟩ := fields_is_zero iz.erase
            simp only [↓reduceIte] at hz
            rw [hz] at hiz0
            exact zero_ne_one_F (Value.field.inj hiz0).symm
          obtain ⟨rfl, hple16, rfl⟩ :=
            call_pull_weight_nonzero_refines (canon_of_lt (by omega)) ecpw hnz
          obtain ⟨-, rfl⟩ := fields_is_zero iz.erase
          obtain ⟨rfl, hromt, -⟩ := circuit_unseg_rom_width_refines hn hl harg0 eur
          obtain ⟨rfl, rfl⟩ := tuple2 hromt
          have hrom_ne1 : (circuitUnsegRomWidth c0.nodes c0.lookups).fst ≠ 1 := by
            intro h1; apply hneR; simp [h1, natV]
          subst hr' hh'
          refine ⟨Heap.Extends.refl _, by omega, rowWeight c0, ?_, le_refl _, ?_⟩
          · simp [rowWeight, h0, hph_zero, hrom_ne1, natV]
          · simp only [rowWeight, h0, hph_zero, hrom_ne1, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
            split_ifs <;> omega
        · have h0 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 0 :=
            natCast_inj (b := 0) (circuitMemsegWidth_canon_fst _ _) (canon_of_lt (by omega))
              (by simpa using Value.field.inj hf)
          have hph_ne : c0.prepHeight ≠ 0 := by
            intro he0; apply hphne; rw [he0]; simp [natV]
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by omega, rowWeight c0, by simp [rowWeight, h0, hph_ne, natV],
            le_refl _, by simp [rowWeight, h0, hph_ne]⟩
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
          subst hr' hh'
          have hk8 : k ≤ 8 := romLanesOf_le sw
          refine ⟨Heap.Extends.refl _, by omega, rowWeight c0, ?_, le_refl _, ?_⟩
          · unfold rowWeight
            simp only [h1, ← hsw, ← hk]
            by_cases hk1 : k = 1
            · simp [hk1]
            · have hsw12 : sw ≤ 12 := by
                rw [hk] at hk1; unfold romLanesOf at hk1; split_ifs at hk1 <;> omega
              have hnat : c0.mainWidth = 1 + k * (sw + 2) :=
                natCast_inj hmw (canon_of_lt (by
                  have := Nat.mul_le_mul hk8 (Nat.add_le_add_right hsw12 2); omega))
                  (by push_cast; exact sub_eq_zero.mp heq)
              simp [hnat]
          · unfold rowWeight
            simp only [h1, ← hsw, ← hk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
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
          subst hr' hh'
          refine ⟨Heap.Extends.refl _, by omega, rowWeight c0, ?_, le_refl _, ?_⟩
          · unfold rowWeight
            simp [h1, ← hsw, ← hk, hne2, natV]
          · unfold rowWeight
            simp [h1, ← hsw, ← hk, hne2]
      obtain ⟨extSeg, hcp0, wt0, rfl, hge0, hw0le⟩ := hseg
      have hlkr : ∀ c ∈ circuitsL rest0, (lookupsL c.lookups).length < 2 ^ 16 :=
        fun c hm => hlk c (by simp [circuitsL, hm])
      have hargr : ∀ c ∈ circuitsL rest0, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16 :=
        fun c hm => harg c (by simp [circuitsL, hm])
      obtain ⟨ext, hcpRest, WtRest, hrw, hrestLe, hrestGe⟩ :=
        ih (repSysCircuits_mono extSeg hrest) hlkr hargr rec
      subst hr hh
      have hcp : circuitCallPullsOk (.cons c0 rest0) = 1 := by
        unfold circuitCallPullsOk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        rw [ite_eq_right (fun h => hcp0 ⟨h.1.1, h.1.2, h.2⟩)]
        exact hcpRest
      refine ⟨extSeg.trans (ext.trans (Heap.Extends.snoc _ _)), hcp, .cons wt0 WtRest, ?_, ?_, ?_⟩
      · exact natL_store_cons (canon_of_lt (by omega)) hrw
      · intro w hw
        simp only [NatList.toL, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hw0le
        · exact hrestLe w hw
      · rw [circuitRowWeights_cons]
        simp only [NatList.toL]
        exact List.Forall₂.cons hge0 hrestGe

end Refine.StarkVerifier
