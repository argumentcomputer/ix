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

/-- The logical row weight of a circuit (`S7-01`): `romLanesOf w` for `C6` vectorized `<ROM:w>`,
`1` for preprocessed fixed tables, and `max(circuitCallPulls, 1)` (`K` for `K`-lane vectorized
function chips) for non-ROM dynamic circuits. -/
def rowWeight (c : SysCircuit) : Nat :=
  let mw := circuitMemsegWidth c.nodes c.lookups
  if mw.fst == 0 then
    if c.prepHeight == 0 then
      let pulls := circuitCallPulls c.nodes c.lookups
      if pulls == 0 then 1 else pulls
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

/-- **`StarkVerifier::circuit_row_weights(circuits)`** holds `circuitRowWeights circuits`, in an
extension of the heap, and every weight is at most `16` (`S7-01` + `S7-02`). -/
theorem circuit_row_weights_refines (C : SysCircuitList) : ∀ {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepSysCircuits h C v →
    (∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16) →
    ObsFn W "StarkVerifier::circuit_row_weights" [v] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (circuitRowWeights C) r ∧
      (∀ w ∈ (circuitRowWeights C).toL, w ≤ 16) := by
  induction C with
  | nil =>
    intro v r h h' cs hc _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
      ⟨ld, hr, hh⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simpa [circuitRowWeights] using natL_store_nil h,
        by simp [circuitRowWeights, NatList.toL]⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc hlk ob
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
      have hseg : m2 = m1 ∧ xv = natV (rowWeight c0) ∧ rowWeight c0 ≤ 16 := by
        rcases seg with
          ⟨vp, mp1, csp1, vw, mp2, csp2, vz, mp3, csp3, hf, hph0, ecp, ecpw, iz, hiz0, hr', hh', -⟩ |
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
          subst hr' hh'
          refine ⟨rfl, ?_, ?_⟩
          · simp [rowWeight, h0, hph_zero, natV]
          · simp only [rowWeight, h0, hph_zero, beq_self_eq_true, ↓reduceIte]
            split_ifs <;> omega
        · have h0 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 0 :=
            natCast_inj (b := 0) (circuitMemsegWidth_canon_fst _ _) (canon_of_lt (by omega))
              (by simpa using Value.field.inj hf)
          have hph_ne : c0.prepHeight ≠ 0 := by
            intro he0; apply hphne; rw [he0]; simp [natV]
          subst hr'
          exact ⟨hh', by simp [rowWeight, h0, hph_ne, natV],
            by simp [rowWeight, h0, hph_ne]⟩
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
          have hk8 : k ≤ 8 := romLanesOf_le sw
          refine ⟨hh', ?_, ?_⟩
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
          subst hr'
          refine ⟨hh', ?_, ?_⟩
          · unfold rowWeight
            simp [h1, ← hsw, ← hk, hne2, natV]
          · unfold rowWeight
            simp [h1, ← hsw, ← hk, hne2]
      obtain ⟨rfl, rfl, hw0le⟩ := hseg
      have hlkr : ∀ c ∈ circuitsL rest0, (lookupsL c.lookups).length < 2 ^ 16 :=
        fun c hm => hlk c (by simp [circuitsL, hm])
      obtain ⟨ext, hrw, hrestLe⟩ := ih hrest hlkr rec
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
      · rw [circuitRowWeights_cons]
        exact natL_store_cons (canon_of_lt (by omega)) hrw
      · rw [circuitRowWeights_cons]
        intro w hw
        simp only [NatList.toL, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hw0le
        · exact hrestLe w hw

end Refine.StarkVerifier
