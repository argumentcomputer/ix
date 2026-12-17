import IxCCAiur.Compression.Refine.StarkVerifier.BoundsWidths
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsNonneg
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1

/-! # The row bounds of a batch (`Refine.StarkVerifier.BoundsRows`)

Refines `pow2`, `at_most_row_bound`, `node_is_main_cur`, `node_is_neg_main_cur`,
`call_pull_weight`, `circuit_lane_pulls_loop`, `circuit_unseg_rom_loop`, and
`circuit_row_weights` against `CompressWrapPure`. -/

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

/-! ## Local helpers -/

private theorem fieldLength_name_br :
    «Lists::length<Field>» = (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

private theorem lookupLength_name_br :
    «Lists::length<SystemDeserialize::SysLookup>» =
      (Instance.mk "Lists::length" [.named "SystemDeserialize::SysLookup" []]).symbol := by
  decide +kernel

private theorem fieldNode_name_br :
    fieldNodeEnum = «Lists::Node<Field>» := by
  decide +kernel

private theorem natListLen_eq_toL : ∀ l : NatList, natListLen l = l.toL.length
  | .nil => rfl
  | .cons _ t => by simp [natListLen, NatList.toL, natListLen_eq_toL t]; omega

private theorem sysLookupListLen_eq_br : ∀ ls : SysLookupList,
    sysLookupListLen ls = (lookupsL ls).length
  | .nil => rfl
  | .cons _ rest => by simp [sysLookupListLen, lookupsL, sysLookupListLen_eq_br rest]; omega

private theorem affAsConst_fst_le_br (oa : OptAff) : (affAsConst oa).fst ≤ 1 := by
  cases oa with
  | none => simp [affAsConst]
  | some _ ts => cases ts <;> simp [affAsConst]

private theorem bit_sub1_natV_br {b : Nat} (hb : b ≤ 1) {v : SourceValue F}
    (h : evalBinOp .sub (.field 1 : SourceValue F) (natV b) = .ok v) : v = natV (1 - b) := by
  simp only [natV, sub_field, Except.ok.injEq] at h
  rw [← h, natV]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem natL_not_cons_br {h : Heap F} {l : NatList} {v w : SourceValue F}
    (hl : RepNatList h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 2 →
      w ≠ .construct «Lists::Node<Field>» "Cons" vs) : l = .nil := by
  unfold RepNatList at hl
  rcases repList_load hl ld with ⟨he, -⟩ | ⟨_, _, hv, tp, -, hEq, -, -⟩
  · cases l with
    | nil => rfl
    | cons _ _ => simp [NatList.toL] at he
  · rw [fieldNode_name_br] at hEq
    exact absurd hEq (hne [hv, tp] rfl)

private theorem lkL_not_nil_br {h : Heap F} {l : SysLookupList} {v w : SourceValue F}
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

private theorem bit_eq1 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 1 ↔ b = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem bit_ne1 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 1 ↔ b ≠ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem bit_eq0 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 0 ↔ b = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem bit_ne0 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 0 ↔ b ≠ 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [natV]

private theorem fieldLeU24_le_one_br (x : Nat) : fieldLeU24 x ≤ 1 := by
  unfold fieldLeU24; split_ifs <;> omega

private theorem canon16 {n : Nat} (h : n < 2 ^ 16) : Canon n :=
  canon_of_lt (by omega)

private theorem natV_glMul (a b : Nat) :
    evalBinOp .mul (natV a : SourceValue F) (natV b) = .ok (natV (glMul a b)) := by
  simp only [natV, mul_field, Except.ok.injEq, Value.field.injEq, glMul]
  have hgp : glPrime = p := rfl
  rw [hgp, ← Nat.cast_mul, ← ZMod.natCast_mod]

private theorem glIsZero_add_glEq1_le_one {x : Nat} (hx : Canon x) :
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

private theorem glAdd3_eq_len_imp {w len : Nat} (hw : Canon w) (hlen : len < 2 ^ 16)
    (hge : 3 ≤ len) (heq : glEq (glAdd w 3) len = 1) : w = len - 3 := by
  have hp : p = 18446744069414584321 := rfl
  have hgp : glPrime = 18446744069414584321 := rfl
  have h1 : Canon (glAdd w 3) := by unfold Canon glAdd; rw [hp, hgp]; omega
  have h2 : Canon len := canon_of_lt (by omega)
  have hmod : glAdd w 3 = len := (glEq_canon_iff h1 h2).mp heq
  unfold glAdd at hmod
  unfold Canon at hw
  rw [hp] at hw
  rw [hgp] at hmod
  by_cases hlt : w + 3 < 18446744069414584321
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hwrap : (w + 3) % 18446744069414584321 = w + 3 - 18446744069414584321 := by omega
    rw [hwrap] at hmod; omega

/-! ## `rom_lanes_of` bounds -/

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

/-! ## `node_is_main_cur`, `node_is_neg_main_cur`, and `call_pull_weight` -/

theorem nodeIsMainCur_le (ns : SysNodeList) (id : Nat) : nodeIsMainCur ns id ≤ 1 := by
  unfold nodeIsMainCur
  cases sysNodeLookup ns id <;> simp
  split <;> simp

theorem nodeIsNegMainCur_le (ns : SysNodeList) (id : Nat) : nodeIsNegMainCur ns id ≤ 1 := by
  unfold nodeIsNegMainCur
  cases sysNodeLookup ns id <;> simp [nodeIsMainCur_le]

/-- **`StarkVerifier::node_is_main_cur(nodes, id)`** refines `CompressWrapPure.nodeIsMainCur`. -/
theorem node_is_main_cur_refines {ns : SysNodeList} {i : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSysNodes h ns v) (hi : Canon i)
    (ob : ObsFn W "StarkVerifier::node_is_main_cur" [v, natV i] h r h' cs) :
    h' = h ∧ r = natV (nodeIsMainCur ns i) := by
  have hs' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
      (sysNodesL ns) v := hs
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_main_cur».obs ob with
    ⟨m1, cs1, xs, xo, xi, xt, yt, m2, cs2, vs, cs3, e1, hsub, iz1, iz2, hmul, -⟩ |
    ⟨w, m1, cs1, e1, hne, hr, hh, -⟩
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    have hget := sysNodeLookup_get ns i hlt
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
      unfold nodeIsMainCur; rw [hget, hnd]
      by_cases hs1 : s = 1 <;> by_cases ho0 : o = 0 <;> simp [hs1, ho0, natV]
    | _ =>
      intro hn
      exfalso
      first
      | (obtain ⟨hv, -⟩ := hn; exact ctor_ne (by decide) hv)
      | exact ctor_ne (by decide) hn
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    have hget := sysNodeLookup_get ns i hlt
    subst hr
    revert hn
    cases hnd : (sysNodesL ns)[i] with
    | var s o ix =>
      rintro ⟨hv, -⟩
      exact (hne _ rfl (by simpa [sysNodeE] using hv)).elim
    | _ =>
      intro _
      exact ⟨hh, by unfold nodeIsMainCur; rw [hget, hnd]; rfl⟩

/-- **`StarkVerifier::node_is_neg_main_cur(nodes, id)`** refines `CompressWrapPure.nodeIsNegMainCur`. -/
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
    have hget := sysNodeLookup_get ns i hlt
    revert hn
    cases hnd : (sysNodesL ns)[i] with
    | neg inner =>
      rintro ⟨hv, ci_can⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      subst hv
      unfold nodeIsNegMainCur; rw [hget, hnd]
      exact node_is_main_cur_refines hs ci_can e2
    | _ =>
      intro hn
      exfalso
      first
      | (obtain ⟨hv, -⟩ := hn; exact ctor_ne (by decide) hv)
      | exact ctor_ne (by decide) hn
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    have hget := sysNodeLookup_get ns i hlt
    subst hr
    revert hn
    cases hnd : (sysNodesL ns)[i] with
    | neg inner =>
      rintro ⟨hv, -⟩
      exact (hne _ rfl (by simpa [sysNodeE] using hv)).elim
    | _ =>
      intro _
      exact ⟨hh, by unfold nodeIsNegMainCur; rw [hget, hnd]; rfl⟩

private theorem cpw_arm {pulls k : Nat} (hc : Canon pulls) {c d : F} (hck : c = (k : F))
    (hd : d = ((if k == 0 then 1 else k : Nat) : F))
    {r : SourceValue F} {h h' : Heap F}
    (hx : (natV pulls : SourceValue F) = .field c) (hr : r = .field d) (hh : h' = h)
    (hk : k ≤ 16) : h' = h ∧ pulls ≤ 16 ∧ r = natV (callPullWeight pulls) := by
  subst hck hd
  have : pulls = k := natCast_inj hc (canon_of_lt (by omega)) (Value.field.inj hx)
  subst this hr
  refine ⟨hh, hk, ?_⟩
  have hk32 : k ≤ 32 := by omega
  unfold callPullWeight; simp [hk32, natV]

/-- **`StarkVerifier::call_pull_weight(pulls)`** when its result is nonzero forces `pulls ≤ 16`
and equals `callPullWeight pulls`. -/
theorem call_pull_weight_nonzero_refines {pulls : Nat} (hc : Canon pulls)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::call_pull_weight" [natV pulls] h r h' cs)
    (hnz : r ≠ .field 0) :
    h' = h ∧ pulls ≤ 16 ∧ r = natV (callPullWeight pulls) := by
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

theorem callPullWeight_pos_le {pulls : Nat} (h : pulls ≤ 16) :
    1 ≤ callPullWeight pulls ∧ callPullWeight pulls ≤ 16 := by
  have h32 : pulls ≤ 32 := by omega
  unfold callPullWeight; by_cases h0 : pulls = 0 <;> simp [h0, h32]; omega

theorem call_pull_weight_nonzero_of_iz {pulls : Nat} (hc : Canon pulls)
    {v r : SourceValue F} {h h1 h2 : Heap F} {cs1 cs2 : List (Call F)}
    (ob : ObsFn W "StarkVerifier::call_pull_weight" [natV pulls] h v h1 cs1)
    (ez : ObsFn W "Fields::is_zero" [v] h1 r h2 cs2) (hr0 : r = .field 0) :
    h1 = h ∧ h2 = h ∧ pulls ≤ 16 ∧ v = natV (callPullWeight pulls) := by
  have hnz : v ≠ .field 0 := by
    intro h0; subst h0
    obtain ⟨heq, -⟩ := fields_is_zero ez.erase
    rw [hr0] at heq; simp at heq
  obtain ⟨rfl, hle, rfl⟩ := call_pull_weight_nonzero_refines hc ob hnz
  obtain ⟨-, hh2⟩ := fields_is_zero ez.erase
  exact ⟨rfl, hh2, hle, rfl⟩

/-! ## `circuit_lane_pulls_loop` and `circuit_unseg_rom_loop` -/

private def lanePullSkip (affsRev : OptAffList) (nc : Nat) (args : NatList) : Bool :=
  match args with
  | .cons a0 _ =>
    let c0 := affAsConst (priorAff affsRev nc a0)
    c0.fst == 1 && glEq c0.snd 1 == 0 && glEq c0.snd 2 == 0
  | .nil => false

private theorem circuitLanePullsLoop_cons (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lk0 : SysLookup) (rest : SysLookupList)
    (hasF : Nat) (facts : BoolFacts) (pulls sendSum : Nat) :
    circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
      let mc := affAsConst (priorAff affsRev nc lk0.multNode)
      if mc.fst == 1 && glIsZero mc.snd == 1 then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls sendSum
      else if lanePullSkip affsRev nc lk0.args then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls sendSum
      else if mc.fst == 1 && glEq mc.snd 1 == 1 then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls (sendSum + 1)
      else if nodeIsNegMainCur nodes lk0.multNode == 1 then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts (pulls + 1) sendSum
      else
        let lite : NatPair :=
          if hasF == 1 then { fst := 0, snd := 0 }
          else
            let fl := buildBoolFactsLite nodes nc zeros affsRev
            let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
            { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
        if lite.fst == 1 then
          circuitLanePullsLoop nodes nc zeros affsRev rest 0 facts pulls (sendSum + lite.snd)
        else
          let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
          let nn := nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32
          if nn.fst == 1 then
            circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 pulls (sendSum + nn.snd)
          else
            circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 (pulls + 1) sendSum := by
  rw [circuitLanePullsLoop]; dsimp only
  cases lk0.args <;> rfl

/-- **`StarkVerifier::circuit_lane_pulls_loop(...)`** refines `CompressWrapPure.circuitLanePullsLoop`. -/
theorem circuit_lane_pulls_loop_refines (lks : SysLookupList) :
    ∀ {nodes : SysNodeList} {nc : Nat} {zeros : NatList} {affsRev : OptAffList}
      {hasF : Nat} {facts : BoolFacts} {pulls sendSum : Nat}
      {nv zv av lkv fv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      nc < 2 ^ 16 → (optAffsL affsRev).length = nc → hasF ≤ 1 →
      pulls + (lookupsL lks).length < 2 ^ 16 →
      sendSum + (lookupsL lks).length * 2 ^ 24 < 2 ^ 56 →
      RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
      RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
      RepOptAffList h affsRev av → RepSysLookups h lks lkv →
      (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
      (hasF = 1 → RepBoolFacts h facts fv) →
      ObsFn W "StarkVerifier::circuit_lane_pulls_loop"
        [nv, natV nc, zv, av, lkv, natV hasF, fv, natV pulls, natV sendSum] h r h' cs →
      Heap.Extends h h' ∧
        let out := circuitLanePullsLoop nodes nc zeros affsRev lks hasF facts pulls sendSum
        r = .tuple [natV out.fst, natV out.snd] ∧
        out.fst ≤ pulls + (lookupsL lks).length ∧
        out.snd ≤ sendSum + (lookupsL lks).length * 2 ^ 24 := by
  induction lks with
  | nil =>
    intro nodes nc zeros affsRev hasF facts pulls sendSum nv zv av lkv fv r h h' cs
      _ _ _ _ _ _ _ _ _ _ hlks _ _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_lane_pulls_loop».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simp [circuitLanePullsLoop, lookupsL]⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_n1 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_other_other_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_other_other_other_other_other_other => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
  | cons lk0 rest ih =>
    intro nodes nc zeros affsRev hasF facts pulls sendSum nv zv av lkv fv r h h' cs
      hnc hlen hhasF hpulls hsend hns hdag hzs hz16 hav hlks hlk16 hfacts ob
    have hlk0 : lk0.multNode < 2 ^ 16 ∧ ∀ a ∈ lk0.args.toL, a < 2 ^ 16 :=
      hlk16 lk0 (by simp [lookupsL])
    have hrest16 : ∀ lk ∈ lookupsL rest, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
      fun lk hm => hlk16 lk (by simp [lookupsL, hm])
    have hpRest : pulls + (lookupsL rest).length < 2 ^ 16 := by
      simp only [lookupsL, List.length_cons] at hpulls; omega
    have hsRest : sendSum + (lookupsL rest).length * 2 ^ 24 < 2 ^ 56 := by
      have hlenE : (lookupsL (.cons lk0 rest)).length = (lookupsL rest).length + 1 := rfl
      rw [hlenE] at hsend
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) hsend
    let skipB : Bool := lanePullSkip affsRev nc lk0.args
    have hSegSkip : ∀ {e0 e1 e2 e3 e4 e5 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_lane_pulls_loop».Seg_kdapztkr
          e0 e1 e2 e3 e4 e5 nv (natV nc) zv av lkv (natV hasF) fv (natV pulls) (natV sendSum)
          m0 vres m1 cs1 →
        RepOptAffList m0 affsRev av → RepNatList m0 lk0.args e3 →
        m1 = m0 ∧ vres = natV (if skipB then 1 else 0) := by
      intro e0 e1 e2 e3 e4 e5 m0 vres m1 cs1 sg hav0 hargs0
      cases sg with
      | Cons =>
        rename_i ldA epa eac hsub1 ez1 h1sub1 hm1 hsub2 ez2 h1sub2 hm2 _
        obtain ⟨a0, ar, hargsEq, rfl, -, -⟩ := natL_cons hargs0 ldA
        have ha0 : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
        obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc ha0 hlen hav0 epa
        obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
        obtain ⟨rfl, rfl⟩ := tuple2 etC
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at h1sub1
        obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1sub1
        obtain rfl := byte_mul_natV hm1
        rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at h1sub2
        obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1sub2
        obtain rfl := byte_mul_natV hm2
        refine ⟨rfl, ?_⟩
        have hsk : skipB = ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 1 == 0 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) := by
          dsimp only [skipB, lanePullSkip]; rw [hargsEq]
        rw [hsk]
        have hf0 := affAsConst_fst_le_br (priorAff affsRev nc a0)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf0 with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one (affAsConst (priorAff affsRev nc a0)).snd 1) with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one (affAsConst (priorAff affsRev nc a0)).snd 2) with e3 | e3 <;>
          simp [e1, e2, e3, natV]
      | other =>
        rename_i ldA hne hr hh _
        have hnil := natL_not_cons_br hargs0 ldA hne
        subst hr hh
        have hsk : skipB = false := by dsimp only [skipB, lanePullSkip]; rw [hnil]
        exact ⟨rfl, by rw [hsk]; rfl⟩
    let liteV : NatPair :=
      if hasF == 1 then { fst := 0, snd := 0 }
      else
        let fl := buildBoolFactsLite nodes nc zeros affsRev
        let nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
        { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
    have hSegLite : ∀ {a0 a1 a2 a4 a5 a6 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_lane_pulls_loop».Seg_jiuieluc
          a0 a1 a2 (natV lk0.multNode) a4 a5 a6 nv (natV nc) zv av lkv (natV hasF) fv
          (natV pulls) (natV sendSum) m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        Heap.Extends m0 m1 ∧ vres = .tuple [natV liteV.fst, natV liteV.snd] ∧
          liteV.fst ≤ 1 ∧ liteV.snd ≤ 2 ^ 24 := by
      intro a0 a1 a2 a4 a5 a6 m0 vres m1 cs1 sg hns0 hzs0 hav0
      cases sg with
      | n1 =>
        rename_i hf1 hr hh _
        have h1 : hasF = 1 := (bit_eq1 hhasF).mp hf1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp [liteV, h1, natV], by simp [liteV, h1], by simp [liteV, h1]⟩
      | other =>
        rename_i hfNe ebfl enn hr hadd eu24 hmul hh _
        have hne : hasF ≠ 1 := (bit_ne1 hhasF).mp hfNe
        obtain ⟨ext1, hfl⟩ := build_bool_facts_lite_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebfl
        rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
        obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
          (repSysNodes_mono ext1 hns0) hdag (repOptAffList_mono ext1 hav0) hfl enn
        obtain ⟨rfl, rfl⟩ := tuple2 etN
        set fl := buildBoolFactsLite nodes nc zeros affsRev
        set nnL := nodeNonnegUb nodes nc affsRev fl lk0.multNode 32
        have hnnInv := nodeNonnegUb_inv nodes nc affsRev fl 32 lk0.multNode
        obtain rfl := byte_add_natV hadd
        have hsuLt : sendSum + nnL.snd < 2 ^ 56 := by
          have hlenE : (lookupsL (.cons lk0 rest)).length = (lookupsL rest).length + 1 := rfl
          rw [hlenE, Nat.add_mul, Nat.one_mul] at hsend
          have : nnL.snd ≤ 2 ^ 24 := hnnInv.2; omega
        obtain ⟨rfl, rfl⟩ := field_le_u24_refines (canon_of_lt (by omega)) eu24
        obtain rfl := byte_mul_natV hmul
        subst hr hh
        refine ⟨ext1.trans ext2, ?_, ?_, ?_⟩
        · simp [liteV, hne, fl, nnL]
        · simp only [liteV, hne, beq_iff_eq, ↓reduceIte]
          exact bit_mul_le_one hnnInv.1 (fieldLeU24_le_one_br _)
        · simp only [liteV, hne, beq_iff_eq, ↓reduceIte]
          exact hnnInv.2
    have hSegFacts : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 a8 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_lane_pulls_loop».Seg_kvsezswa
          a0 a1 a2 a3 a4 a5 a6 a7 a8 nv (natV nc) zv av lkv (natV hasF) fv (natV pulls) (natV sendSum)
          m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        (hasF = 1 → RepBoolFacts m0 facts fv) →
        Heap.Extends m0 m1 ∧
          RepBoolFacts m1 (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) vres := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 m0 vres m1 cs1 sg hns0 hzs0 hav0 hfacts0
      cases sg with
      | n1 =>
        rename_i hf1 hr hh _
        have h1 : hasF = 1 := (bit_eq1 hhasF).mp hf1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp only [h1, beq_self_eq_true, ↓reduceIte]; exact hfacts0 h1⟩
      | other =>
        rename_i hfNe ebbf _
        have hne : hasF ≠ 1 := (bit_ne1 hhasF).mp hfNe
        obtain ⟨ext, hbf⟩ := build_bool_facts_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebbf
        exact ⟨ext, by simp only [hne, beq_iff_eq, ↓reduceIte]; exact hbf⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_lane_pulls_loop».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hlks ld
    | Cons_n1 =>
      rename_i ld epa eac ez0 hm0 rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      have hm := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hm1 : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd = 1 :=
        (bit_eq1 (bit_mul_le_one hmcF (glIsZero_le_one _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF hm1
      obtain ⟨ext, hr, hp, hs⟩ := ih hnc hlen hhasF hpRest hsRest hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls sendSum := by
        rw [circuitLanePullsLoop_cons]; simp [h1, h2]
      rw [hcurEq]
      refine ⟨ext, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · exact Nat.le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
    | Cons_other_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 segSkip rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne1 := (bit_ne1 (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne1 ⊢
      obtain ⟨rfl, hsk1⟩ := hSegSkip segSkip hav ha0
      have hskipT : skipB = true := by
        cases hb : skipB
        · rw [hb] at hsk1; simp [natV] at hsk1
        · rfl
      obtain ⟨ext, hr, hp, hs⟩ := ih hnc hlen hhasF hpRest hsRest hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls sendSum := by
        rw [circuitLanePullsLoop_cons]; dsimp only
        rw [hnot0, show lanePullSkip affsRev nc lk0.args = skipB from rfl, hskipT]; rfl
      rw [hcurEq]
      refine ⟨ext, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · exact Nat.le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
    | Cons_other_other_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 segSkip hneSk hsub1 ez1 hm1 hadd rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne1 := (bit_ne1 (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne1 ⊢
      obtain ⟨rfl, rfl⟩ := hSegSkip segSkip hav ha0
      have hskipF : skipB = false := by
        cases hb : skipB
        · rfl
        · rw [hb] at hneSk; exact (hneSk rfl).elim
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      have hm1' := byte_mul_natV hm1
      have heq1 : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 = 1 :=
        (bit_eq1 (bit_mul_le_one hmcF (glEq_le_one _ _))).mp hm1'.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF heq1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      have hs1 : sendSum + 1 + (lookupsL rest).length * 2 ^ 24 < 2 ^ 56 := by
        have hlenE : (lookupsL (.cons lk0 rest)).length = (lookupsL rest).length + 1 := rfl
        rw [hlenE, Nat.add_mul, Nat.one_mul] at hsend
        omega
      obtain ⟨ext, hr, hp, hs⟩ := ih hnc hlen hhasF hpRest hs1 hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls (sendSum + 1) := by
        rw [circuitLanePullsLoop_cons]; dsimp only
        rw [hnot0, show lanePullSkip affsRev nc lk0.args = skipB from rfl, hskipF]
        simp [h1, h2]
      rw [hcurEq]
      refine ⟨ext, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · simp only [lookupsL, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | Cons_other_other_other_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 segSkip hneSk hsub1 ez1 hm1 hne1 enm hadd rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := hSegSkip segSkip hav ha0
      have hskipF : skipB = false := by
        cases hb : skipB
        · rfl
        · rw [hb] at hneSk; exact (hneSk rfl).elim
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, hnm1⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmEq : nodeIsNegMainCur nodes lk0.multNode = 1 :=
        (bit_eq1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hnm1.symm
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      have hp1 : pulls + 1 + (lookupsL rest).length < 2 ^ 16 := by simp only [lookupsL, List.length_cons] at hpulls; omega
      obtain ⟨ext, hr, hp, hs⟩ := ih hnc hlen hhasF hp1 hsRest hns hdag hzs hz16 hav hrest hrest16 hfacts rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts (pulls + 1) sendSum := by
        rw [circuitLanePullsLoop_cons]; dsimp only
        rw [hnot0, show lanePullSkip affsRev nc lk0.args = skipB from rfl, hskipF, hnot1]
        simp [hnmEq]
      rw [hcurEq]
      refine ⟨ext, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · exact Nat.le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
    | Cons_other_other_other_other_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 segSkip hneSk hsub1 ez1 hm1 hne1 enm hneNm segLite hadd rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := hSegSkip segSkip hav ha0
      have hskipF : skipB = false := by
        cases hb : skipB
        · rfl
        · rw [hb] at hneSk; exact (hneSk rfl).elim
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmNe : nodeIsNegMainCur nodes lk0.multNode ≠ 1 :=
        (bit_ne1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hneNm
      obtain ⟨extL, etL, hlLe, hlUb⟩ := hSegLite segLite hns hzs hav
      obtain ⟨eoL, rfl⟩ := tuple2 etL
      have hl1 : liteV.fst = 1 := (bit_eq1 hlLe).mp eoL.symm
      obtain rfl := byte_add_natV hadd
      have hsUb : sendSum + liteV.snd + (lookupsL rest).length * 2 ^ 24 < 2 ^ 56 := by
        have hlenE : (lookupsL (.cons lk0 rest)).length = (lookupsL rest).length + 1 := rfl
        rw [hlenE, Nat.add_mul, Nat.one_mul] at hsend
        omega
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at rec
      obtain ⟨ext3, hr, hp, hs⟩ := ih hnc hlen (by omega) hpRest hsUb
        (repSysNodes_mono extL hns) hdag (repNatList_mono extL hzs) hz16
        (repOptAffList_mono extL hav) (repSysLookups_mono extL hrest) hrest16
        (fun h => absurd h (by omega)) rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest 0 facts pulls (sendSum + liteV.snd) := by
        rw [circuitLanePullsLoop_cons]; dsimp only
        have hnmF : (nodeIsNegMainCur nodes lk0.multNode == 1) = false := beq_eq_false_iff_ne.mpr hnmNe
        rw [hnot0, show lanePullSkip affsRev nc lk0.args = skipB from rfl, hskipF, hnot1, hnmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (if liteV.fst == 1 then
            circuitLanePullsLoop nodes nc zeros affsRev rest 0 facts pulls (sendSum + liteV.snd) else _) = _
        rw [beq_iff_eq.mpr hl1]; rfl
      rw [hcurEq]
      refine ⟨extL.trans ext3, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · simp only [lookupsL, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | Cons_other_other_other_other_other_n1 =>
      rename_i ld epa eac ez0 hm0 hne0 segSkip hneSk hsub1 ez1 hm1 hne1 enm hneNm segLite hneLite segF enn hadd rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := hSegSkip segSkip hav ha0
      have hskipF : skipB = false := by
        cases hb : skipB
        · rfl
        · rw [hb] at hneSk; exact (hneSk rfl).elim
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmNe : nodeIsNegMainCur nodes lk0.multNode ≠ 1 :=
        (bit_ne1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hneNm
      obtain ⟨extL, etL, hlLe, -⟩ := hSegLite segLite hns hzs hav
      obtain ⟨rfl, rfl⟩ := tuple2 etL
      have hlNe : liteV.fst ≠ 1 := (bit_ne1 hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegFacts segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
        (repSysNodes_mono ext01 hns) hdag (repOptAffList_mono ext01 hav) hbf1 enn
      obtain ⟨eo1, rfl⟩ := tuple2 etN
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      have hnnInv := nodeNonnegUb_inv nodes nc affsRev f2 32 lk0.multNode
      have hnn1 : (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).fst = 1 :=
        (bit_eq1 hnnInv.1).mp eo1.symm
      obtain rfl := byte_add_natV hadd
      have hsUb : sendSum + (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).snd +
          (lookupsL rest).length * 2 ^ 24 < 2 ^ 56 := by
        have hlenE : (lookupsL (.cons lk0 rest)).length = (lookupsL rest).length + 1 := rfl
        rw [hlenE, Nat.add_mul, Nat.one_mul] at hsend
        have := hnnInv.2; omega
      have ext12 := ext01.trans ext2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext3, hr, hp, hs⟩ := ih hnc hlen (le_refl 1) hpRest hsUb
        (repSysNodes_mono ext12 hns) hdag (repNatList_mono ext12 hzs) hz16
        (repOptAffList_mono ext12 hav) (repSysLookups_mono ext12 hrest) hrest16
        (fun _ => repBoolFacts_mono ext2 hbf1) rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 pulls
            (sendSum + (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).snd) := by
        rw [circuitLanePullsLoop_cons]; dsimp only
        have hnmF : (nodeIsNegMainCur nodes lk0.multNode == 1) = false := beq_eq_false_iff_ne.mpr hnmNe
        rw [hnot0, show lanePullSkip affsRev nc lk0.args = skipB from rfl, hskipF, hnot1, hnmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlF : (liteV.fst == 1) = false := beq_eq_false_iff_ne.mpr hlNe
        change (if liteV.fst == 1 then _ else _) = _
        rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl,
          beq_iff_eq.mpr hnn1]; rfl
      rw [hcurEq]
      refine ⟨ext12.trans ext3, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · have := hnnInv.2; simp only [lookupsL, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | Cons_other_other_other_other_other_other =>
      rename_i ld epa eac ez0 hm0 hne0 segSkip hneSk hsub1 ez1 hm1 hne1 enm hneNm segLite hneLite segF enn hneNn hadd rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, -⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      obtain rfl := byte_mul_natV hm0
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hnot0 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glIsZero_le_one mcs))).mp hne0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := hSegSkip segSkip hav ha0
      have hskipF : skipB = false := by
        cases hb : skipB
        · rfl
        · rw [hb] at hneSk; exact (hneSk rfl).elim
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain rfl := byte_mul_natV hm1
      have hnot1 : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = false := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        have hne := (bit_ne1 (bit_mul_le_one hmcF (glEq_le_one mcs 1))).mp hne1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at hne ⊢
      obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmNe : nodeIsNegMainCur nodes lk0.multNode ≠ 1 :=
        (bit_ne1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hneNm
      obtain ⟨extL, etL, hlLe, -⟩ := hSegLite segLite hns hzs hav
      obtain ⟨rfl, rfl⟩ := tuple2 etL
      have hlNe : liteV.fst ≠ 1 := (bit_ne1 hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegFacts segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
        (repSysNodes_mono ext01 hns) hdag (repOptAffList_mono ext01 hav) hbf1 enn
      obtain ⟨rfl, rfl⟩ := tuple2 etN
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      have hnnInv := nodeNonnegUb_inv nodes nc affsRev f2 32 lk0.multNode
      have hnnNe : (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).fst ≠ 1 :=
        (bit_ne1 hnnInv.1).mp hneNn
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd
      obtain rfl := byte_add_natV hadd
      have hp1 : pulls + 1 + (lookupsL rest).length < 2 ^ 16 := by simp only [lookupsL, List.length_cons] at hpulls; omega
      have ext12 := ext01.trans ext2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext3, hr, hp, hs⟩ := ih hnc hlen (le_refl 1) hp1 hsRest
        (repSysNodes_mono ext12 hns) hdag (repNatList_mono ext12 hzs) hz16
        (repOptAffList_mono ext12 hav) (repSysLookups_mono ext12 hrest) hrest16
        (fun _ => repBoolFacts_mono ext2 hbf1) rec
      have hcurEq : circuitLanePullsLoop nodes nc zeros affsRev (.cons lk0 rest) hasF facts pulls sendSum =
          circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 (pulls + 1) sendSum := by
        rw [circuitLanePullsLoop_cons]; dsimp only
        have hnmF : (nodeIsNegMainCur nodes lk0.multNode == 1) = false := beq_eq_false_iff_ne.mpr hnmNe
        rw [hnot0, show lanePullSkip affsRev nc lk0.args = skipB from rfl, hskipF, hnot1, hnmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlF : (liteV.fst == 1) = false := beq_eq_false_iff_ne.mpr hlNe
        change (if liteV.fst == 1 then _ else _) = _
        rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl,
          beq_eq_false_iff_ne.mpr hnnNe]; rfl
      rw [hcurEq]
      refine ⟨ext12.trans ext3, hr, ?_, ?_⟩
      · simp only [lookupsL, List.length_cons]; omega
      · exact Nat.le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)

private def unsegRomHdr (affsRev : OptAffList) (nc : Nat) (args : NatList) : NatPair :=
  match args with
  | .cons a0 (.cons a1 (.cons _ r3)) =>
    let r0 := affAsConst (priorAff affsRev nc a0)
    let r1 := affAsConst (priorAff affsRev nc a1)
    let len := 3 + natListLen r3
    if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 2 == 1 &&
       glEq (glAdd r1.snd 3) len == 1 then { fst := 1, snd := r1.snd }
    else { fst := 0, snd := 0 }
  | _ => { fst := 0, snd := 0 }

private theorem circuitUnsegRomLoop_cons (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lk0 : SysLookup) (rest : SysLookupList)
    (hasW curW hasF : Nat) (facts : BoolFacts) :
    circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
      let hdr := unsegRomHdr affsRev nc lk0.args
      if hdr.fst == 0 || (hasW == 1 && hdr.snd != curW) then { fst := 0, snd := 0 }
      else
        let mc := affAsConst (priorAff affsRev nc lk0.multNode)
        if mc.fst == 1 && (glIsZero mc.snd == 1 || glEq mc.snd 1 == 1) then { fst := 0, snd := 0 }
        else if nodeIsNegMainCur nodes lk0.multNode == 1 then
          circuitUnsegRomLoop nodes nc zeros affsRev rest 1 hdr.snd hasF facts
        else
          let liteOk : Nat :=
            if hasF == 1 then 0
            else
              let fl := buildBoolFactsLite nodes nc zeros affsRev
              (nodeNonnegUb nodes nc affsRev fl lk0.multNode 32).fst
          if liteOk == 1 then { fst := 0, snd := 0 }
          else
            let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
            let nn := nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32
            if nn.fst == 1 then { fst := 0, snd := 0 }
            else circuitUnsegRomLoop nodes nc zeros affsRev rest 1 hdr.snd 1 f2 := by
  rw [circuitUnsegRomLoop]; dsimp only
  cases lk0.args with
  | nil => rfl
  | cons a0 r1 =>
    cases r1 with
    | nil => rfl
    | cons a1 r2 =>
      cases r2 with
      | nil => rfl
      | cons a2 r3 => rfl

/-- **`StarkVerifier::circuit_unseg_rom_loop(...)`** refines `CompressWrapPure.circuitUnsegRomLoop`. -/
theorem circuit_unseg_rom_loop_refines (lks : SysLookupList) :
    ∀ {nodes : SysNodeList} {nc : Nat} {zeros : NatList} {affsRev : OptAffList}
      {hasW curW hasF : Nat} {facts : BoolFacts}
      {nv zv av lkv fv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
      hasW ≤ 1 → Canon curW → (hasW = 1 → curW < 2 ^ 16) → hasF ≤ 1 →
      RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
      RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
      RepOptAffList h affsRev av → RepSysLookups h lks lkv →
      (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
      (∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16) →
      (hasF = 1 → RepBoolFacts h facts fv) →
      ObsFn W "StarkVerifier::circuit_unseg_rom_loop"
        [nv, natV nc, zv, av, lkv, natV hasW, natV curW, natV hasF, fv] h r h' cs →
      Heap.Extends h h' ∧
        let out := circuitUnsegRomLoop nodes nc zeros affsRev lks hasW curW hasF facts
        r = .tuple [natV out.fst, natV out.snd] ∧
        out.fst ≤ 1 ∧ (out.fst = 1 → out.snd < 2 ^ 16) := by
  induction lks with
  | nil =>
    intro nodes nc zeros affsRev hasW curW hasF facts nv zv av lkv fv r h h' cs
      _ _ hhasW _ hcurW _ _ _ _ _ _ hlks _ _ _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_loop».obs ob with
    | Nil =>
      rename_i _ hr hmul hh _
      obtain rfl := byte_mul_natV hmul
      subst hr hh
      have hmulEq : hasW * curW = if hasW == 1 then curW else 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e | e <;> simp [e]
      refine ⟨Heap.Extends.refl _, ?_, hhasW, fun h1 => ?_⟩
      · simp [circuitUnsegRomLoop, hmulEq]
      · simp only [circuitUnsegRomLoop] at h1 ⊢
        have := hcurW h1; simp [h1]; omega
    | Cons_n0 => rename_i ld _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hlks ld; cases he
    | Cons_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_other_other_other_other_n1 => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
    | Cons_other_other_other_other_other => obtain ⟨_, _, he, -⟩ := lkL_cons hlks ‹_›; cases he
  | cons lk0 rest ih =>
    intro nodes nc zeros affsRev hasW curW hasF facts nv zv av lkv fv r h h' cs
      hnc hlen hhasW hcurWC hcurW hhasF hns hdag hzs hz16 hav hlks hlk16 hargLen hfacts ob
    have hcanon0 : Canon 0 := canon_of_lt (by omega)
    have hcanon1 : Canon 1 := canon_of_lt (by omega)
    have hlk0 : lk0.multNode < 2 ^ 16 ∧ ∀ a ∈ lk0.args.toL, a < 2 ^ 16 :=
      hlk16 lk0 (by simp [lookupsL])
    have harg0 : lk0.args.toL.length < 2 ^ 16 := hargLen lk0 (by simp [lookupsL])
    have hrest16 : ∀ lk ∈ lookupsL rest, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
      fun lk hm => hlk16 lk (by simp [lookupsL, hm])
    have hrestArg : ∀ lk ∈ lookupsL rest, lk.args.toL.length < 2 ^ 16 :=
      fun lk hm => hargLen lk (by simp [lookupsL, hm])
    let hdrV : NatPair := unsegRomHdr affsRev nc lk0.args
    have hSegHdr : ∀ {e0 e1 e2 e3 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_loop».Seg_bidzwlxz
          e0 e1 e2 e3 nv (natV nc) zv av lkv (natV hasW) (natV curW) (natV hasF) fv
          m0 vres m1 cs1 →
        RepOptAffList m0 affsRev av → RepNatList m0 lk0.args e1 →
        m1 = m0 ∧ vres = .tuple [natV hdrV.fst, natV hdrV.snd] ∧
          hdrV.fst ≤ 1 ∧ (hdrV.fst = 1 → hdrV.snd < 2 ^ 16) ∧ Canon hdrV.snd := by
      intro e0 e1 e2 e3 m0 vres m1 cs1 sg hav0 hargs0
      cases sg with
      | Cons_Cons_Cons =>
        rename_i ld1 ld2 ld3 epa0 eac0 epa1 eac1 elen hadd3 hmul01 hsub2 ez2 hmul2
          haddW3 hsubLen ezLen hmulAll hr hmulW hh _
        obtain ⟨a0, r1, hr1Eq, rfl, -, hr1⟩ := natL_cons hargs0 ld1
        obtain ⟨a1, r2, hr2Eq, rfl, -, hr2⟩ := natL_cons hr1 ld2
        obtain ⟨a2, r3, hr3Eq, rfl, -, hr3⟩ := natL_cons hr2 ld3
        have hargsEq : lk0.args = .cons a0 (.cons a1 (.cons a2 r3)) := by rw [hr1Eq, hr2Eq, hr3Eq]
        have ha0 : a0 < 2 ^ 16 := hlk0.2 a0 (by rw [hargsEq]; simp [NatList.toL])
        have ha1 : a1 < 2 ^ 16 := hlk0.2 a1 (by rw [hargsEq]; simp [NatList.toL])
        have hr3Len : 3 + r3.toL.length < 2 ^ 16 := by
          rw [hargsEq] at harg0; simp [NatList.toL] at harg0; omega
        obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0 hlen hav0 epa0
        obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 eac0
        obtain ⟨rfl, rfl⟩ := tuple2 et0
        obtain ⟨rfl, -, hoa1⟩ := prior_aff_refines hnc ha1 hlen hav0 epa1
        obtain ⟨rfl, et1, hc1⟩ := aff_as_const_refines hoa1 eac1
        obtain ⟨rfl, rfl⟩ := tuple2 et1
        rw [fieldLength_name_br] at elen
        obtain ⟨rfl, rfl⟩ := listLength_obs _ hr3 elen
        rw [show (Value.field 3 : SourceValue F) = natV 3 by rfl] at hadd3
        obtain rfl := byte_add_natV hadd3
        obtain rfl := byte_mul_natV hmul01
        rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glSub] at hsub2; cases hsub2
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at hmul2
        obtain rfl := byte_mul_natV hmul2
        rw [show (Value.field 3 : SourceValue F) = natV 3 by rfl, natV_glAdd] at haddW3; cases haddW3
        rw [natV_glSub] at hsubLen; cases hsubLen
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezLen; rw [glIsZero_sub_eq_glEq] at hmulAll
        obtain rfl := byte_mul_natV hmulAll
        obtain rfl := byte_mul_natV hmulW
        subst hr hh
        set p0 := affAsConst (priorAff affsRev nc a0)
        set p1 := affAsConst (priorAff affsRev nc a1)
        set len := 3 + r3.toL.length
        have hokEq : p0.fst * p1.fst * glEq p0.snd 2 * glEq (glAdd p1.snd 3) len =
            if p0.fst == 1 && p1.fst == 1 && glEq p0.snd 2 == 1 &&
               glEq (glAdd p1.snd 3) len == 1 then 1 else 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (affAsConst_fst_le_br (priorAff affsRev nc a0)) with e1 | e1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (affAsConst_fst_le_br (priorAff affsRev nc a1)) with e2 | e2 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one p0.snd 2) with e3 | e3 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one (glAdd p1.snd 3) len) with e4 | e4 <;>
            simp [p0, p1, e1, e2, e3, e4]
        have hhdrEq : hdrV =
            if p0.fst == 1 && p1.fst == 1 && glEq p0.snd 2 == 1 &&
               glEq (glAdd p1.snd 3) len == 1 then { fst := 1, snd := p1.snd }
            else { fst := 0, snd := 0 } := by
          dsimp only [hdrV, unsegRomHdr]; rw [hargsEq]; dsimp only; rw [natListLen_eq_toL]
        rw [hhdrEq]
        by_cases hcond : (p0.fst == 1 && p1.fst == 1 && glEq p0.snd 2 == 1 &&
            glEq (glAdd p1.snd 3) len == 1) = true
        · have hok1 : p0.fst * p1.fst * glEq p0.snd 2 * glEq (glAdd p1.snd 3) len = 1 := by
            rw [hokEq, hcond]; rfl
          have heqLen : glEq (glAdd p1.snd 3) len = 1 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
          have hwEq : p1.snd = len - 3 := glAdd3_eq_len_imp hc1 hr3Len (by omega) heqLen
          refine ⟨rfl, ?_, by simp [hcond], fun _ => by simp [hcond]; omega, by simp [hcond, hc1]⟩
          simp [hcond, hok1]
        · have hok0 : p0.fst * p1.fst * glEq p0.snd 2 * glEq (glAdd p1.snd 3) len = 0 := by
            rw [hokEq]; simp [hcond]
          refine ⟨rfl, ?_, by simp [hcond], fun h => by simp [hcond] at h, by simp [hcond, hcanon0]⟩
          simp [hcond, hok0, natV]
      | Cons_Cons_other =>
        rename_i ld1 ld2 ld3 hne hr hh _
        obtain ⟨a0, r1, hr1Eq, -, -, hr1⟩ := natL_cons hargs0 ld1
        obtain ⟨a1, r2, hr2Eq, -, -, hr2⟩ := natL_cons hr1 ld2
        have hnil := natL_not_cons_br hr2 ld3 hne
        have hargsEq : lk0.args = .cons a0 (.cons a1 .nil) := by rw [hr1Eq, hr2Eq, hnil]
        subst hr hh
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [hdrV, unsegRomHdr, hargsEq, natV, hcanon0]
      | Cons_other =>
        rename_i ld1 ld2 hne hr hh _
        obtain ⟨a0, r1, hr1Eq, -, -, hr1⟩ := natL_cons hargs0 ld1
        have hnil := natL_not_cons_br hr1 ld2 hne
        have hargsEq : lk0.args = .cons a0 .nil := by rw [hr1Eq, hnil]
        subst hr hh
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [hdrV, unsegRomHdr, hargsEq, natV, hcanon0]
      | other =>
        rename_i ld1 hne hr hh _
        have hnil := natL_not_cons_br hargs0 ld1 hne
        subst hr hh
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [hdrV, unsegRomHdr, hnil, natV, hcanon0]
    let liteOkV : Nat :=
      if hasF == 1 then 0
      else (nodeNonnegUb nodes nc affsRev (buildBoolFactsLite nodes nc zeros affsRev) lk0.multNode 32).fst
    have hSegLite : ∀ {a0 a1 a2 a3 a4 a6 a7 a8 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_loop».Seg_pedzqrtp
          a0 a1 a2 a3 a4 (natV lk0.multNode) a6 a7 a8 nv (natV nc) zv av lkv
          (natV hasW) (natV curW) (natV hasF) fv m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        Heap.Extends m0 m1 ∧ vres = natV liteOkV ∧ liteOkV ≤ 1 := by
      intro a0 a1 a2 a3 a4 a6 a7 a8 m0 vres m1 cs1 sg hns0 hzs0 hav0
      cases sg with
      | n1 =>
        rename_i hf1 hr hh _
        have h1 : hasF = 1 := (bit_eq1 hhasF).mp hf1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp [liteOkV, h1, natV], by simp [liteOkV, h1]⟩
      | other =>
        rename_i hfNe ebfl enn hr hh _
        have hne : hasF ≠ 1 := (bit_ne1 hhasF).mp hfNe
        obtain ⟨ext1, hfl⟩ := build_bool_facts_lite_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebfl
        rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
        obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
          (repSysNodes_mono ext1 hns0) hdag (repOptAffList_mono ext1 hav0) hfl enn
        obtain ⟨rfl, -⟩ := tuple2 etN
        subst hr hh
        refine ⟨ext1.trans ext2, by simp [liteOkV, hne], ?_⟩
        simp only [liteOkV, hne, beq_iff_eq, ↓reduceIte]
        exact (nodeNonnegUb_inv nodes nc affsRev (buildBoolFactsLite nodes nc zeros affsRev) 32 lk0.multNode).1
    have hSegFacts : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_loop».Seg_ntufwbyr
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 nv (natV nc) zv av lkv (natV hasW) (natV curW) (natV hasF) fv
          m0 vres m1 cs1 →
        RepSysNodes m0 nodes nv → RepNatList m0 zeros zv → RepOptAffList m0 affsRev av →
        (hasF = 1 → RepBoolFacts m0 facts fv) →
        Heap.Extends m0 m1 ∧
          RepBoolFacts m1 (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) vres := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 vres m1 cs1 sg hns0 hzs0 hav0 hfacts0
      cases sg with
      | n1 =>
        rename_i hf1 hr hh _
        have h1 : hasF = 1 := (bit_eq1 hhasF).mp hf1
        subst hr hh
        exact ⟨Heap.Extends.refl _, by simp only [h1, beq_self_eq_true, ↓reduceIte]; exact hfacts0 h1⟩
      | other =>
        rename_i hfNe ebbf _
        have hne : hasF ≠ 1 := (bit_ne1 hhasF).mp hfNe
        obtain ⟨ext, hbf⟩ := build_bool_facts_refines hnc hlen hns0 hdag hav0 hzs0 hz16 ebbf
        exact ⟨ext, by simp only [hne, beq_iff_eq, ↓reduceIte]; exact hbf⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_unseg_rom_loop».obs ob with
    | Nil => rename_i ld _ _ _ _; cases lkL_nil hlks ld
    | Cons_n0 =>
      rename_i ld segHdr hsubW ezW h1subW hmHW h1subHW hmOk hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, etH, hhfLe, -, hhc⟩ := hSegHdr segHdr hav ha0
      obtain ⟨rfl, rfl⟩ := tuple2 etH
      rw [natV_glSub] at hsubW; cases hsubW
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezW; rw [glIsZero_sub_eq_glEq] at h1subW
      obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1subW
      obtain rfl := byte_mul_natV hmHW
      have hmulLe : hasW * (1 - glEq hdrV.snd curW) ≤ 1 :=
        bit_mul_le_one hhasW (by have := glEq_le_one hdrV.snd curW; omega)
      obtain rfl := bit_sub1_natV_br hmulLe h1subHW
      have hm := byte_mul_natV hmOk
      have hok0 : hdrV.fst * (1 - hasW * (1 - glEq hdrV.snd curW)) = 0 :=
        (bit_eq0 (bit_mul_le_one hhfLe (by omega))).mp hm.symm
      have hcondT : (hdrV.fst == 0 || (hasW == 1 && hdrV.snd != curW)) = true := by
        have heqIff := glEq_canon_iff hhc hcurWC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhfLe with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one hdrV.snd curW) with e3 | e3 <;>
          simp [e1, e2, e3] at hok0 heqIff ⊢
        exact heqIff
      subst hr hh
      have hcurEq : circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
          { fst := 0, snd := 0 } := by
        rw [circuitUnsegRomLoop_cons]; dsimp only
        rw [show unsegRomHdr affsRev nc lk0.args = hdrV from rfl, hcondT]; rfl
      rw [hcurEq]; exact ⟨Heap.Extends.refl _, rfl, by simp, fun h => by simp at h⟩
    | Cons_other_n1 =>
      rename_i ld segHdr hsubW ezW h1subW hmHW h1subHW hmOk hneOk epa eac ez0 hsub1 ez1 hadd01 hmMc hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, etH, hhfLe, -, hhc⟩ := hSegHdr segHdr hav ha0
      obtain ⟨rfl, rfl⟩ := tuple2 etH
      rw [natV_glSub] at hsubW; cases hsubW
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezW; rw [glIsZero_sub_eq_glEq] at h1subW
      obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1subW
      obtain rfl := byte_mul_natV hmHW
      have hmulLe : hasW * (1 - glEq hdrV.snd curW) ≤ 1 :=
        bit_mul_le_one hhasW (by have := glEq_le_one hdrV.snd curW; omega)
      obtain rfl := bit_sub1_natV_br hmulLe h1subHW
      obtain rfl := byte_mul_natV hmOk
      have hokNe0 : hdrV.fst * (1 - hasW * (1 - glEq hdrV.snd curW)) ≠ 0 :=
        (bit_ne0 (bit_mul_le_one hhfLe (by omega))).mp hneOk
      have hcondF : (hdrV.fst == 0 || (hasW == 1 && hdrV.snd != curW)) = false := by
        have heqIff := glEq_canon_iff hhc hcurWC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhfLe with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one hdrV.snd curW) with e3 | e3 <;>
          simp [e1, e2, e3] at hokNe0 heqIff ⊢
        exact heqIff
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, hmcC⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd01
      obtain rfl := byte_add_natV hadd01
      have hsumLe := glIsZero_add_glEq1_le_one hmcC
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      have hm := byte_mul_natV hmMc
      have hm1 : (affAsConst (priorAff affsRev nc lk0.multNode)).fst *
          (glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd +
            glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1) = 1 :=
        (bit_eq1 (bit_mul_le_one hmcF hsumLe)).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one hmcF hm1
      have hor1 : (glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1 ||
          glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1) = true := by
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e2 | e2 <;>
          simp [e1, e2] at h2 ⊢
      subst hr hh
      have hcurEq : circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
          { fst := 0, snd := 0 } := by
        rw [circuitUnsegRomLoop_cons]; dsimp only
        rw [show unsegRomHdr affsRev nc lk0.args = hdrV from rfl, hcondF]; simp [h1, hor1]
      rw [hcurEq]; exact ⟨Heap.Extends.refl _, rfl, by simp, fun h => by simp at h⟩
    | Cons_other_other_n1 =>
      rename_i ld segHdr hsubW ezW h1subW hmHW h1subHW hmOk hneOk epa eac ez0 hsub1 ez1 hadd01 hmMc hneMc enm rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, etH, hhfLe, hhf16, hhc⟩ := hSegHdr segHdr hav ha0
      obtain ⟨rfl, rfl⟩ := tuple2 etH
      rw [natV_glSub] at hsubW; cases hsubW
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezW; rw [glIsZero_sub_eq_glEq] at h1subW
      obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1subW
      obtain rfl := byte_mul_natV hmHW
      have hmulLe : hasW * (1 - glEq hdrV.snd curW) ≤ 1 :=
        bit_mul_le_one hhasW (by have := glEq_le_one hdrV.snd curW; omega)
      obtain rfl := bit_sub1_natV_br hmulLe h1subHW
      obtain rfl := byte_mul_natV hmOk
      have hokNe0 : hdrV.fst * (1 - hasW * (1 - glEq hdrV.snd curW)) ≠ 0 :=
        (bit_ne0 (bit_mul_le_one hhfLe (by omega))).mp hneOk
      have hhf1 : hdrV.fst = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhfLe with e | e
        · simp [e] at hokNe0
        · exact e
      have hcondF : (hdrV.fst == 0 || (hasW == 1 && hdrV.snd != curW)) = false := by
        have heqIff := glEq_canon_iff hhc hcurWC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one hdrV.snd curW) with e3 | e3 <;>
          simp [hhf1, e2, e3] at hokNe0 heqIff ⊢
        exact heqIff
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, hmcC⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd01
      obtain rfl := byte_add_natV hadd01
      have hsumLe := glIsZero_add_glEq1_le_one hmcC
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      obtain rfl := byte_mul_natV hmMc
      have hnotMc : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          (glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1 ||
            glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1)) = false := by
        have hne := (bit_ne1 (bit_mul_le_one hmcF hsumLe)).mp hneMc
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e3 | e3 <;>
          simp [e1, e2, e3] at hsumLe hne ⊢
      obtain ⟨rfl, hnm1⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmEq : nodeIsNegMainCur nodes lk0.multNode = 1 :=
        (bit_eq1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hnm1.symm
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext, hr, ho1, ho16⟩ := ih hnc hlen (le_refl 1) hhc (fun _ => hhf16 hhf1) hhasF
        hns hdag hzs hz16 hav hrest hrest16 hrestArg hfacts rec
      have hcurEq : circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
          circuitUnsegRomLoop nodes nc zeros affsRev rest 1 hdrV.snd hasF facts := by
        rw [circuitUnsegRomLoop_cons]; dsimp only
        rw [show unsegRomHdr affsRev nc lk0.args = hdrV from rfl, hcondF]; simp [hnotMc, hnmEq]
      rw [hcurEq]; exact ⟨ext, hr, ho1, ho16⟩
    | Cons_other_other_other_n1 =>
      rename_i ld segHdr hsubW ezW h1subW hmHW h1subHW hmOk hneOk epa eac ez0 hsub1 ez1 hadd01 hmMc hneMc enm hneNm segLite hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, etH, hhfLe, -, hhc⟩ := hSegHdr segHdr hav ha0
      obtain ⟨rfl, rfl⟩ := tuple2 etH
      rw [natV_glSub] at hsubW; cases hsubW
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezW; rw [glIsZero_sub_eq_glEq] at h1subW
      obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1subW
      obtain rfl := byte_mul_natV hmHW
      have hmulLe : hasW * (1 - glEq hdrV.snd curW) ≤ 1 :=
        bit_mul_le_one hhasW (by have := glEq_le_one hdrV.snd curW; omega)
      obtain rfl := bit_sub1_natV_br hmulLe h1subHW
      obtain rfl := byte_mul_natV hmOk
      have hokNe0 : hdrV.fst * (1 - hasW * (1 - glEq hdrV.snd curW)) ≠ 0 :=
        (bit_ne0 (bit_mul_le_one hhfLe (by omega))).mp hneOk
      have hcondF : (hdrV.fst == 0 || (hasW == 1 && hdrV.snd != curW)) = false := by
        have heqIff := glEq_canon_iff hhc hcurWC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhfLe with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one hdrV.snd curW) with e3 | e3 <;>
          simp [e1, e2, e3] at hokNe0 heqIff ⊢
        exact heqIff
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, hmcC⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd01
      obtain rfl := byte_add_natV hadd01
      have hsumLe := glIsZero_add_glEq1_le_one hmcC
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      obtain rfl := byte_mul_natV hmMc
      have hnotMc : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          (glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1 ||
            glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1)) = false := by
        have hne := (bit_ne1 (bit_mul_le_one hmcF hsumLe)).mp hneMc
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e3 | e3 <;>
          simp [e1, e2, e3] at hsumLe hne ⊢
      obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmNe : nodeIsNegMainCur nodes lk0.multNode ≠ 1 :=
        (bit_ne1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hneNm
      obtain ⟨extL, eoL, hlLe⟩ := hSegLite segLite hns hzs hav
      have hl1 : liteOkV = 1 := (bit_eq1 hlLe).mp eoL.symm
      subst hr hh
      have hcurEq : circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
          { fst := 0, snd := 0 } := by
        rw [circuitUnsegRomLoop_cons]; dsimp only
        have hnmF : (nodeIsNegMainCur nodes lk0.multNode == 1) = false := beq_eq_false_iff_ne.mpr hnmNe
        rw [show unsegRomHdr affsRev nc lk0.args = hdrV from rfl, hcondF, hnotMc, hnmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (if liteOkV == 1 then ({ fst := 0, snd := 0 } : NatPair) else _) = _
        rw [beq_iff_eq.mpr hl1]; rfl
      rw [hcurEq]; exact ⟨extL, rfl, by simp, fun h => by simp at h⟩
    | Cons_other_other_other_other_n1 =>
      rename_i ld segHdr hsubW ezW h1subW hmHW h1subHW hmOk hneOk epa eac ez0 hsub1 ez1 hadd01 hmMc hneMc enm hneNm segLite hneLite segF enn hr hh _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, -⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, etH, hhfLe, -, hhc⟩ := hSegHdr segHdr hav ha0
      obtain ⟨rfl, rfl⟩ := tuple2 etH
      rw [natV_glSub] at hsubW; cases hsubW
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezW; rw [glIsZero_sub_eq_glEq] at h1subW
      obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1subW
      obtain rfl := byte_mul_natV hmHW
      have hmulLe : hasW * (1 - glEq hdrV.snd curW) ≤ 1 :=
        bit_mul_le_one hhasW (by have := glEq_le_one hdrV.snd curW; omega)
      obtain rfl := bit_sub1_natV_br hmulLe h1subHW
      obtain rfl := byte_mul_natV hmOk
      have hokNe0 : hdrV.fst * (1 - hasW * (1 - glEq hdrV.snd curW)) ≠ 0 :=
        (bit_ne0 (bit_mul_le_one hhfLe (by omega))).mp hneOk
      have hcondF : (hdrV.fst == 0 || (hasW == 1 && hdrV.snd != curW)) = false := by
        have heqIff := glEq_canon_iff hhc hcurWC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhfLe with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one hdrV.snd curW) with e3 | e3 <;>
          simp [e1, e2, e3] at hokNe0 heqIff ⊢
        exact heqIff
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, hmcC⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd01
      obtain rfl := byte_add_natV hadd01
      have hsumLe := glIsZero_add_glEq1_le_one hmcC
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      obtain rfl := byte_mul_natV hmMc
      have hnotMc : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          (glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1 ||
            glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1)) = false := by
        have hne := (bit_ne1 (bit_mul_le_one hmcF hsumLe)).mp hneMc
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e3 | e3 <;>
          simp [e1, e2, e3] at hsumLe hne ⊢
      obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmNe : nodeIsNegMainCur nodes lk0.multNode ≠ 1 :=
        (bit_ne1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hneNm
      obtain ⟨extL, rfl, hlLe⟩ := hSegLite segLite hns hzs hav
      have hlNe : liteOkV ≠ 1 := (bit_ne1 hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegFacts segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
        (repSysNodes_mono ext01 hns) hdag (repOptAffList_mono ext01 hav) hbf1 enn
      obtain ⟨eo1, -⟩ := tuple2 etN
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      have hnn1 : (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).fst = 1 :=
        (bit_eq1 (nodeNonnegUb_inv nodes nc affsRev f2 32 lk0.multNode).1).mp eo1.symm
      subst hr hh
      have hcurEq : circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
          { fst := 0, snd := 0 } := by
        rw [circuitUnsegRomLoop_cons]; dsimp only
        have hnmF : (nodeIsNegMainCur nodes lk0.multNode == 1) = false := beq_eq_false_iff_ne.mpr hnmNe
        rw [show unsegRomHdr affsRev nc lk0.args = hdrV from rfl, hcondF, hnotMc, hnmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlF : (liteOkV == 1) = false := beq_eq_false_iff_ne.mpr hlNe
        change (if liteOkV == 1 then _ else _) = _
        rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl,
          beq_iff_eq.mpr hnn1]; rfl
      rw [hcurEq]; exact ⟨ext01.trans ext2, rfl, by simp, fun h => by simp at h⟩
    | Cons_other_other_other_other_other =>
      rename_i ld segHdr hsubW ezW h1subW hmHW h1subHW hmOk hneOk epa eac ez0 hsub1 ez1 hadd01 hmMc hneMc enm hneNm segLite hneLite segF enn hneNn rec _
      obtain ⟨lk', rest', he, ⟨av0, hlv, -, ha0⟩, hrest⟩ := lkL_cons hlks ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨rfl, etH, hhfLe, hhf16, hhc⟩ := hSegHdr segHdr hav ha0
      obtain ⟨rfl, rfl⟩ := tuple2 etH
      rw [natV_glSub] at hsubW; cases hsubW
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezW; rw [glIsZero_sub_eq_glEq] at h1subW
      obtain rfl := bit_sub1_natV_br (glEq_le_one _ _) h1subW
      obtain rfl := byte_mul_natV hmHW
      have hmulLe : hasW * (1 - glEq hdrV.snd curW) ≤ 1 :=
        bit_mul_le_one hhasW (by have := glEq_le_one hdrV.snd curW; omega)
      obtain rfl := bit_sub1_natV_br hmulLe h1subHW
      obtain rfl := byte_mul_natV hmOk
      have hokNe0 : hdrV.fst * (1 - hasW * (1 - glEq hdrV.snd curW)) ≠ 0 :=
        (bit_ne0 (bit_mul_le_one hhfLe (by omega))).mp hneOk
      have hhf1 : hdrV.fst = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhfLe with e | e
        · simp [e] at hokNe0
        · exact e
      have hcondF : (hdrV.fst == 0 || (hasW == 1 && hdrV.snd != curW)) = false := by
        have heqIff := glEq_canon_iff hhc hcurWC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhasW with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one hdrV.snd curW) with e3 | e3 <;>
          simp [hhf1, e2, e3] at hokNe0 heqIff ⊢
        exact heqIff
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hlk0.1 hlen hav epa
      obtain ⟨rfl, etC, hmcC⟩ := aff_as_const_refines hoa eac
      obtain ⟨rfl, rfl⟩ := tuple2 etC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd01
      obtain rfl := byte_add_natV hadd01
      have hsumLe := glIsZero_add_glEq1_le_one hmcC
      have hmcF := affAsConst_fst_le_br (priorAff affsRev nc lk0.multNode)
      obtain rfl := byte_mul_natV hmMc
      have hnotMc : ((affAsConst (priorAff affsRev nc lk0.multNode)).fst == 1 &&
          (glIsZero (affAsConst (priorAff affsRev nc lk0.multNode)).snd == 1 ||
            glEq (affAsConst (priorAff affsRev nc lk0.multNode)).snd 1 == 1)) = false := by
        have hne := (bit_ne1 (bit_mul_le_one hmcF hsumLe)).mp hneMc
        set mcs := (affAsConst (priorAff affsRev nc lk0.multNode)).snd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmcF with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one mcs) with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one mcs 1) with e3 | e3 <;>
          simp [e1, e2, e3] at hsumLe hne ⊢
      obtain ⟨rfl, rfl⟩ := node_is_neg_main_cur_refines hns (canon16 hlk0.1) enm
      have hnmNe : nodeIsNegMainCur nodes lk0.multNode ≠ 1 :=
        (bit_ne1 (nodeIsNegMainCur_le nodes lk0.multNode)).mp hneNm
      obtain ⟨extL, rfl, hlLe⟩ := hSegLite segLite hns hzs hav
      have hlNe : liteOkV ≠ 1 := (bit_ne1 hlLe).mp hneLite
      obtain ⟨ext1, hbf1⟩ := hSegFacts segF (repSysNodes_mono extL hns) (repNatList_mono extL hzs)
        (repOptAffList_mono extL hav) (fun h1 => repBoolFacts_mono extL (hfacts h1))
      have ext01 := extL.trans ext1
      rw [show (Value.field 32 : SourceValue F) = natV 32 by rfl] at enn
      obtain ⟨ext2, etN⟩ := node_nonneg_ub_refines 32 (canon_of_lt (by omega)) hnc hlk0.1 hlen
        (repSysNodes_mono ext01 hns) hdag (repOptAffList_mono ext01 hav) hbf1 enn
      obtain ⟨rfl, -⟩ := tuple2 etN
      set f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
      have hnnNe : (nodeNonnegUb nodes nc affsRev f2 lk0.multNode 32).fst ≠ 1 :=
        (bit_ne1 (nodeNonnegUb_inv nodes nc affsRev f2 32 lk0.multNode).1).mp hneNn
      have ext12 := ext01.trans ext2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext3, hr, ho1, ho16⟩ := ih hnc hlen (le_refl 1) hhc (fun _ => hhf16 hhf1) (le_refl 1)
        (repSysNodes_mono ext12 hns) hdag (repNatList_mono ext12 hzs) hz16
        (repOptAffList_mono ext12 hav) (repSysLookups_mono ext12 hrest) hrest16 hrestArg
        (fun _ => repBoolFacts_mono ext2 hbf1) rec
      have hcurEq : circuitUnsegRomLoop nodes nc zeros affsRev (.cons lk0 rest) hasW curW hasF facts =
          circuitUnsegRomLoop nodes nc zeros affsRev rest 1 hdrV.snd 1 f2 := by
        rw [circuitUnsegRomLoop_cons]; dsimp only
        have hnmF : (nodeIsNegMainCur nodes lk0.multNode == 1) = false := beq_eq_false_iff_ne.mpr hnmNe
        rw [show unsegRomHdr affsRev nc lk0.args = hdrV from rfl, hcondF, hnotMc, hnmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlF : (liteOkV == 1) = false := beq_eq_false_iff_ne.mpr hlNe
        change (if liteOkV == 1 then _ else _) = _
        rw [hlF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev) = f2 from rfl,
          beq_eq_false_iff_ne.mpr hnnNe]; rfl
      rw [hcurEq]; exact ⟨ext12.trans ext3, hr, ho1, ho16⟩

/-! ## `circuit_row_weights` -/

theorem circuitRowWeights_len : ∀ (C : SysCircuitList),
    (circuitRowWeights C).toL.length = (circuitsL C).length
  | .nil => rfl
  | .cons _ rest => by
    unfold circuitRowWeights
    simp [NatList.toL, circuitsL, circuitRowWeights_len rest]

private theorem circuitMemsegWidth_fst_le_br (circ : SysCircuit) (affsRev : OptAffList) :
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

private def circuitRowWeight1 (c : SysCircuit) : Nat :=
  match c.lookups with
  | .nil => 1
  | .cons _ _ =>
    let affsRev := buildAffs c.nodes .nil 0
    let mw := circuitMemsegWidth c affsRev
    if mw.fst == 1 then
      let k := romLanesOf mw.snd
      if sysLookupListLen c.lookups == k + 2 && c.mainWidth == 1 + k * (mw.snd + 2) then k else 1
    else
      let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
      let raw := lp.fst + overflowWeightOf lp.snd
      let wFn := callPullWeight raw
      if c.prepHeight == 0 then
        let ur := circuitUnsegRomLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 0 0 emptyBoolFacts
        if ur.fst == 1 then
          let k := romLanesOf ur.snd
          if sysLookupListLen c.lookups == k && c.mainWidth == 1 + k * (ur.snd + 2) then
            if k < wFn then wFn else k
          else wFn
        else wFn
      else wFn

private theorem circuitRowWeight1_cons (c : SysCircuit) {lk0 : SysLookup} {lkr : SysLookupList}
    (hlk : c.lookups = .cons lk0 lkr) :
    circuitRowWeight1 c =
      let affsRev := buildAffs c.nodes .nil 0
      let mw := circuitMemsegWidth c affsRev
      if mw.fst == 1 then
        let k := romLanesOf mw.snd
        if sysLookupListLen c.lookups == k + 2 && c.mainWidth == 1 + k * (mw.snd + 2) then k else 1
      else
        let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
        let raw := lp.fst + overflowWeightOf lp.snd
        let wFn := callPullWeight raw
        if c.prepHeight == 0 then
          let ur := circuitUnsegRomLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 0 0 emptyBoolFacts
          if ur.fst == 1 then
            let k := romLanesOf ur.snd
            if sysLookupListLen c.lookups == k && c.mainWidth == 1 + k * (ur.snd + 2) then
              if k < wFn then wFn else k
            else wFn
          else wFn
        else wFn := by
  unfold circuitRowWeight1
  split
  · rename_i h; rw [hlk] at h; cases h
  · rfl

private theorem circuitRowWeights_cons_eq (c : SysCircuit) (rest : SysCircuitList) :
    circuitRowWeights (.cons c rest) = .cons (circuitRowWeight1 c) (circuitRowWeights rest) := rfl

private def circuitCallPullOk1 (c : SysCircuit) : Prop :=
  match c.lookups with
  | .nil => True
  | .cons _ _ =>
    let affsRev := buildAffs c.nodes .nil 0
    let mw := circuitMemsegWidth c affsRev
    mw.fst = 1 ∨
      let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
      callPullWeight (lp.fst + overflowWeightOf lp.snd) ≠ 0

private theorem circuitCallPullOk1_cons (c : SysCircuit) {lk0 : SysLookup} {lkr : SysLookupList}
    (hlk : c.lookups = .cons lk0 lkr) :
    circuitCallPullOk1 c ↔
      let affsRev := buildAffs c.nodes .nil 0
      let mw := circuitMemsegWidth c affsRev
      mw.fst = 1 ∨
        let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
        callPullWeight (lp.fst + overflowWeightOf lp.snd) ≠ 0 := by
  unfold circuitCallPullOk1
  split
  · rename_i h; rw [hlk] at h; cases h
  · rfl

private theorem circuit_row_weight_seg_refines {c0 : SysCircuit}
    {nv zv lv c0v restv circv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hok : CircuitOk c0)
    (hcc : RepSysCircuit h c0 c0v)
    (hmk : c0v = .construct "SystemDeserialize::SysCircuit" "Mk"
      [nv, natV c0.nodeCount, zv, natV c0.maxDegree, lv, natV c0.lookupGroupSize,
       natV c0.mainWidth, natV c0.prepWidth, natV c0.prepHeight, natV c0.stage2Width])
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».Seg_wqkhkfqj
      nv (natV c0.nodeCount) zv (natV c0.maxDegree) lv (natV c0.lookupGroupSize)
      (natV c0.mainWidth) (natV c0.prepWidth) (natV c0.prepHeight) (natV c0.stage2Width)
      c0v restv circv h r h' cs) :
    Heap.Extends h h' ∧ r = natV (circuitRowWeight1 c0) ∧ circuitRowWeight1 c0 ≤ 16 ∧
      circuitCallPullOk1 c0 := by
  obtain ⟨⟨hnc16, hnslen, hdag, hzs16, hz16, hlk16⟩, hmw16, hpw16, hlklen16, harglen16⟩ := hok
  have hrepC : RepSysCircuit h c0 c0v := hcc
  obtain ⟨nv', zv', lv', hcv, _, _, _, _, _, cph, _, hns, hzs, hlks⟩ := hcc
  rw [hmk] at hcv
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcv
  obtain ⟨rfl, rfl, rfl⟩ := hcv
  have hbaLen : (optAffsL (buildAffs c0.nodes .nil 0)).length = c0.nodeCount := by
    rw [buildAffs_len]; simp [optAffsL, hnslen]
  have hcircOk : CircuitOk c0 := ⟨⟨hnc16, hnslen, hdag, hzs16, hz16, hlk16⟩, hmw16, hpw16, hlklen16, harglen16⟩
  cases seg with
  | Nil =>
    rename_i ld hr hh _
    have hnil := lkL_nil hlks ld
    subst hr hh
    exact ⟨Heap.Extends.refl _, by unfold circuitRowWeight1; rw [hnil]; rfl,
      by unfold circuitRowWeight1; rw [hnil]; simp, by unfold circuitCallPullOk1; rw [hnil]; trivial⟩
  | other_n1_n1 =>
    rename_i ld hneNil hmNil eba emw erl elen hadd2 hsubL ezL haddW2 hmulKW hadd1 hsubM ezM hmAll hr hh _
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_br hlks ld hneNil
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, hwc⟩ := circuit_memseg_width_refines hcircOk hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hrepC) hba emw
    obtain ⟨ef1, rfl⟩ := tuple2 etM
    have hmw1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst = 1 :=
      (bit_eq1 (circuitMemsegWidth_fst_le_br _ _)).mp ef1.symm
    obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hwc erl
    rw [lookupLength_name_br] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ (repSysLookups_mono (eNil.trans ext1) hlks) elen
    set sw := (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).snd
    set k := romLanesOf sw
    have hk8 : k ≤ 8 := romLanesOf_le sw
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at hadd2
    obtain rfl := byte_add_natV hadd2
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL; rw [glIsZero_sub_eq_glEq] at hmAll
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glAdd] at haddW2; cases haddW2
    rw [natV_glMul] at hmulKW; cases hmulKW
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
    rw [natV_glSub] at hsubM; cases hsubM
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM; rw [glIsZero_sub_eq_glEq] at hmAll
    have hm := byte_mul_natV hmAll
    have hm1 : glEq (lookupsL c0.lookups).length (k + 2) *
        glEq c0.mainWidth (glAdd 1 (glMul k (glAdd sw 2))) = 1 :=
      (bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hm.symm
    obtain ⟨heqL, heqM⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
    have hL : sysLookupListLen c0.lookups = k + 2 := by
      rw [sysLookupListLen_eq_br]
      exact (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp heqL
    subst hr hh
    have hwtEq : circuitRowWeight1 c0 = k := by
      rw [circuitRowWeight1_cons c0 hlkEq]; dsimp only
      simp only [hmw1, beq_self_eq_true, ↓reduceIte, hL, Bool.true_and]
      by_cases hk1 : k = 1
      · simp [hk1, k, sw]
      · have hsw12 : sw ≤ 12 := by
          have : romLanesOf sw ≠ 1 := hk1; unfold romLanesOf at this; split_ifs at this <;> omega
        have hkwLe : k * (sw + 2) ≤ 8 * 14 := Nat.mul_le_mul hk8 (by omega)
        have h12 : glAdd 1 (glMul k (glAdd sw 2)) = 1 + k * (sw + 2) := by
          have hgp : glPrime = 18446744069414584321 := rfl
          unfold glAdd glMul; rw [hgp]
          have h1 : sw + 2 < 18446744069414584321 := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : k * (sw + 2) < 18446744069414584321 := by omega
          rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
        rw [h12] at heqM
        have hM : c0.mainWidth = 1 + k * (sw + 2) :=
          (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp heqM
        simp [hM, k, sw]
    exact ⟨eNil.trans ext1, by rw [hwtEq], by rw [hwtEq]; omega,
      (circuitCallPullOk1_cons c0 hlkEq).mpr (Or.inl hmw1)⟩
  | other_n1_other =>
    rename_i ld hneNil hmNil eba emw erl elen hadd2 hsubL ezL haddW2 hmulKW hadd1 hsubM ezM hmAll hneAll hr hh _
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_br hlks ld hneNil
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, hwc⟩ := circuit_memseg_width_refines hcircOk hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hrepC) hba emw
    obtain ⟨ef1, rfl⟩ := tuple2 etM
    have hmw1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst = 1 :=
      (bit_eq1 (circuitMemsegWidth_fst_le_br _ _)).mp ef1.symm
    obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hwc erl
    rw [lookupLength_name_br] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ (repSysLookups_mono (eNil.trans ext1) hlks) elen
    set sw := (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).snd
    set k := romLanesOf sw
    have hk8 : k ≤ 8 := romLanesOf_le sw
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at hadd2
    obtain rfl := byte_add_natV hadd2
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL; rw [glIsZero_sub_eq_glEq] at hmAll
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glAdd] at haddW2; cases haddW2
    rw [natV_glMul] at hmulKW; cases hmulKW
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
    rw [natV_glSub] at hsubM; cases hsubM
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM; rw [glIsZero_sub_eq_glEq] at hmAll
    obtain rfl := byte_mul_natV hmAll
    have hne1 : glEq (lookupsL c0.lookups).length (k + 2) *
        glEq c0.mainWidth (glAdd 1 (glMul k (glAdd sw 2))) ≠ 1 :=
      (bit_ne1 (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hneAll
    subst hr hh
    have hwtEq : circuitRowWeight1 c0 = 1 := by
      rw [circuitRowWeight1_cons c0 hlkEq]; dsimp only
      simp only [hmw1, beq_self_eq_true, ↓reduceIte]
      by_cases hk1 : k = 1
      · simp [hk1, k, sw]
      · have hsw12 : sw ≤ 12 := by
          have : romLanesOf sw ≠ 1 := hk1; unfold romLanesOf at this; split_ifs at this <;> omega
        have hkwLe : k * (sw + 2) ≤ 8 * 14 := Nat.mul_le_mul hk8 (by omega)
        have h12 : glAdd 1 (glMul k (glAdd sw 2)) = 1 + k * (sw + 2) := by
          have hgp : glPrime = 18446744069414584321 := rfl
          unfold glAdd glMul; rw [hgp]
          have h1 : sw + 2 < 18446744069414584321 := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : k * (sw + 2) < 18446744069414584321 := by omega
          rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
        rw [h12] at hne1
        have hnotBoth : ¬ (sysLookupListLen c0.lookups = k + 2 ∧ c0.mainWidth = 1 + k * (sw + 2)) := by
          rintro ⟨hL, hM⟩
          rw [sysLookupListLen_eq_br] at hL
          have e1 := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr hL
          have e2 := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr hM
          simp [e1, e2] at hne1
        have hbf : (sysLookupListLen c0.lookups == k + 2 && c0.mainWidth == 1 + k * (sw + 2)) = false := by
          by_cases hL : sysLookupListLen c0.lookups = k + 2
          · by_cases hM : c0.mainWidth = 1 + k * (sw + 2)
            · exact (hnotBoth ⟨hL, hM⟩).elim
            · simp [hL, hM]
          · simp [hL]
        simp [hbf, k, sw]
    exact ⟨eNil.trans ext1, by rw [hwtEq]; rfl, by rw [hwtEq]; omega,
      (circuitCallPullOk1_cons c0 hlkEq).mpr (Or.inl hmw1)⟩
  | other_other_n0_n1_n1 =>
    rename_i ld hneNil hmNil eba emw hneMw eebf1 elp eov haddR ecpw ezw hzw0 hph0
      eebf2 eur erl elen hsubL ezL haddW2 hmulKW hadd1 hsubM ezM hmAll efm _
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_br hlks ld hneNil
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hcircOk hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hrepC) hba emw
    obtain ⟨rfl, rfl⟩ := tuple2 etM
    have hmwNe1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1 (circuitMemsegWidth_fst_le_br _ _)).mp hneMw
    obtain ⟨ext2, _⟩ := empty_bool_facts_refines eebf1
    have ext12 := (eNil.trans ext1).trans ext2
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at elp
    obtain ⟨ext3, etLp, hlpP, hlpS⟩ := circuit_lane_pulls_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (by omega) (by omega) (repSysNodes_mono ext12 hns) hdag
      (repNatList_mono ext12 hzs) hz16 (repOptAffList_mono ext2 hba)
      (repSysLookups_mono ext12 hlks) hlk16 (fun h0 => by omega) elp
    obtain ⟨rfl, rfl⟩ := tuple2 etLp
    set lp := circuitLanePullsLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 emptyBoolFacts 0 0
    obtain ⟨rfl, rfl⟩ := overflow_weight_of_refines (by omega) eov
    obtain rfl := byte_add_natV haddR
    have hovLe : overflowWeightOf lp.snd ≤ 2 ^ 16 + 1 := by
      unfold overflowWeightOf; split <;> omega
    have hrawC : Canon (lp.fst + overflowWeightOf lp.snd) := canon_of_lt (by omega)
    obtain ⟨rfl, rfl, hrawLe, rfl⟩ := call_pull_weight_nonzero_of_iz hrawC ecpw ezw hzw0
    have hwFnBounds := callPullWeight_pos_le hrawLe
    have hphEq : c0.prepHeight = 0 :=
      natCast_inj cph (canon_of_lt (by omega)) (Value.field.inj hph0)
    obtain ⟨ext4, _⟩ := empty_bool_facts_refines eebf2
    have ext14 := (ext12.trans ext3).trans ext4
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eur
    obtain ⟨ext5, etUr, hurLe, hur16⟩ := circuit_unseg_rom_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (canon_of_lt (by omega)) (fun h0 => by omega) (by omega)
      (repSysNodes_mono ext14 hns) hdag (repNatList_mono ext14 hzs) hz16
      (repOptAffList_mono ((ext2.trans ext3).trans ext4) hba)
      (repSysLookups_mono ext14 hlks) hlk16 harglen16 (fun h0 => by omega) eur
    obtain ⟨eu1, rfl⟩ := tuple2 etUr
    set ur := circuitUnsegRomLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 0 0 emptyBoolFacts
    have hur1 : ur.fst = 1 := (bit_eq1 hurLe).mp eu1.symm
    have hurLt16 : ur.snd < 2 ^ 16 := hur16 hur1
    obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines (canon16 hurLt16) erl
    rw [lookupLength_name_br] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ (repSysLookups_mono (ext14.trans ext5) hlks) elen
    set k := romLanesOf ur.snd
    have hk8 : k ≤ 8 := romLanesOf_le ur.snd
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL; rw [glIsZero_sub_eq_glEq] at hmAll
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at haddW2
    obtain rfl := byte_add_natV haddW2
    obtain rfl := byte_mul_natV hmulKW
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
    obtain rfl := byte_add_natV hadd1
    rw [natV_glSub] at hsubM; cases hsubM
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM; rw [glIsZero_sub_eq_glEq] at hmAll
    have hm := byte_mul_natV hmAll
    have hm1 : glEq (lookupsL c0.lookups).length k *
        glEq c0.mainWidth (1 + k * (ur.snd + 2)) = 1 :=
      (bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hm.symm
    obtain ⟨heqL, heqM⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
    have hL : sysLookupListLen c0.lookups = k := by
      rw [sysLookupListLen_eq_br]
      exact (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp heqL
    have hkuLe : k * (ur.snd + 2) ≤ 8 * (2 ^ 16 + 2) := Nat.mul_le_mul hk8 (by omega)
    have hM : c0.mainWidth = 1 + k * (ur.snd + 2) :=
      (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp heqM
    obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega)) (canon_of_lt (by omega)) efm.erase
    have hwtEq : circuitRowWeight1 c0 = if k < callPullWeight (lp.fst + overflowWeightOf lp.snd) then
        callPullWeight (lp.fst + overflowWeightOf lp.snd) else k := by
      rw [circuitRowWeight1_cons c0 hlkEq]; dsimp only
      simp [hmwNe1, hphEq, hur1, hL, hM, k, ur, lp]
    refine ⟨ext14.trans ext5, by rw [hwtEq]; rfl, ?_,
      (circuitCallPullOk1_cons c0 hlkEq).mpr (Or.inr (by have := hwFnBounds.1; dsimp only [lp] at this ⊢; omega))⟩
    rw [hwtEq]; split <;> omega
  | other_other_n0_n1_other =>
    rename_i ld hneNil hmNil eba emw hneMw eebf1 elp eov haddR ecpw ezw hzw0 hph0
      eebf2 eur erl elen hsubL ezL haddW2 hmulKW hadd1 hsubM ezM hmAll hneAll hr hh _
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_br hlks ld hneNil
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hcircOk hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hrepC) hba emw
    obtain ⟨rfl, rfl⟩ := tuple2 etM
    have hmwNe1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1 (circuitMemsegWidth_fst_le_br _ _)).mp hneMw
    obtain ⟨ext2, _⟩ := empty_bool_facts_refines eebf1
    have ext12 := (eNil.trans ext1).trans ext2
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at elp
    obtain ⟨ext3, etLp, hlpP, hlpS⟩ := circuit_lane_pulls_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (by omega) (by omega) (repSysNodes_mono ext12 hns) hdag
      (repNatList_mono ext12 hzs) hz16 (repOptAffList_mono ext2 hba)
      (repSysLookups_mono ext12 hlks) hlk16 (fun h0 => by omega) elp
    obtain ⟨rfl, rfl⟩ := tuple2 etLp
    set lp := circuitLanePullsLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 emptyBoolFacts 0 0
    obtain ⟨rfl, rfl⟩ := overflow_weight_of_refines (by omega) eov
    obtain rfl := byte_add_natV haddR
    have hovLe : overflowWeightOf lp.snd ≤ 2 ^ 16 + 1 := by
      unfold overflowWeightOf; split <;> omega
    have hrawC : Canon (lp.fst + overflowWeightOf lp.snd) := canon_of_lt (by omega)
    obtain ⟨rfl, rfl, hrawLe, rfl⟩ := call_pull_weight_nonzero_of_iz hrawC ecpw ezw hzw0
    have hwFnBounds := callPullWeight_pos_le hrawLe
    have hphEq : c0.prepHeight = 0 :=
      natCast_inj cph (canon_of_lt (by omega)) (Value.field.inj hph0)
    obtain ⟨ext4, _⟩ := empty_bool_facts_refines eebf2
    have ext14 := (ext12.trans ext3).trans ext4
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eur
    obtain ⟨ext5, etUr, hurLe, hur16⟩ := circuit_unseg_rom_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (canon_of_lt (by omega)) (fun h0 => by omega) (by omega)
      (repSysNodes_mono ext14 hns) hdag (repNatList_mono ext14 hzs) hz16
      (repOptAffList_mono ((ext2.trans ext3).trans ext4) hba)
      (repSysLookups_mono ext14 hlks) hlk16 harglen16 (fun h0 => by omega) eur
    obtain ⟨eu1, rfl⟩ := tuple2 etUr
    set ur := circuitUnsegRomLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 0 0 emptyBoolFacts
    have hur1 : ur.fst = 1 := (bit_eq1 hurLe).mp eu1.symm
    have hurLt16 : ur.snd < 2 ^ 16 := hur16 hur1
    obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines (canon16 hurLt16) erl
    rw [lookupLength_name_br] at elen
    obtain ⟨rfl, rfl⟩ := listLength_obs _ (repSysLookups_mono (ext14.trans ext5) hlks) elen
    set k := romLanesOf ur.snd
    have hk8 : k ≤ 8 := romLanesOf_le ur.snd
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL; rw [glIsZero_sub_eq_glEq] at hmAll
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at haddW2
    obtain rfl := byte_add_natV haddW2
    obtain rfl := byte_mul_natV hmulKW
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
    obtain rfl := byte_add_natV hadd1
    rw [natV_glSub] at hsubM; cases hsubM
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM; rw [glIsZero_sub_eq_glEq] at hmAll
    obtain rfl := byte_mul_natV hmAll
    have hne1 : glEq (lookupsL c0.lookups).length k *
        glEq c0.mainWidth (1 + k * (ur.snd + 2)) ≠ 1 :=
      (bit_ne1 (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hneAll
    have hkuLe : k * (ur.snd + 2) ≤ 8 * (2 ^ 16 + 2) := Nat.mul_le_mul hk8 (by omega)
    have hbf : (sysLookupListLen c0.lookups == k && c0.mainWidth == 1 + k * (ur.snd + 2)) = false := by
      by_cases hL : sysLookupListLen c0.lookups = k
      · by_cases hM : c0.mainWidth = 1 + k * (ur.snd + 2)
        · exfalso
          rw [sysLookupListLen_eq_br] at hL
          have e1 := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr hL
          have e2 := (glEq_canon_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mpr hM
          simp [e1, e2] at hne1
        · simp [hL, hM]
      · simp [hL]
    subst hr hh
    have hwtEq : circuitRowWeight1 c0 = callPullWeight (lp.fst + overflowWeightOf lp.snd) := by
      rw [circuitRowWeight1_cons c0 hlkEq]; dsimp only
      simp [hmwNe1, hphEq, hur1, hbf, k, ur, lp]
    exact ⟨ext14.trans ext5, by rw [hwtEq], by rw [hwtEq]; exact hwFnBounds.2,
      (circuitCallPullOk1_cons c0 hlkEq).mpr (Or.inr (by have := hwFnBounds.1; dsimp only [lp] at this ⊢; omega))⟩
  | other_other_n0_other =>
    rename_i ld hneNil hmNil eba emw hneMw eebf1 elp eov haddR ecpw ezw hzw0 hph0
      eebf2 eur hneUr hr hh _
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_br hlks ld hneNil
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hcircOk hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hrepC) hba emw
    obtain ⟨rfl, rfl⟩ := tuple2 etM
    have hmwNe1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1 (circuitMemsegWidth_fst_le_br _ _)).mp hneMw
    obtain ⟨ext2, _⟩ := empty_bool_facts_refines eebf1
    have ext12 := (eNil.trans ext1).trans ext2
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at elp
    obtain ⟨ext3, etLp, hlpP, hlpS⟩ := circuit_lane_pulls_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (by omega) (by omega) (repSysNodes_mono ext12 hns) hdag
      (repNatList_mono ext12 hzs) hz16 (repOptAffList_mono ext2 hba)
      (repSysLookups_mono ext12 hlks) hlk16 (fun h0 => by omega) elp
    obtain ⟨rfl, rfl⟩ := tuple2 etLp
    set lp := circuitLanePullsLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 emptyBoolFacts 0 0
    obtain ⟨rfl, rfl⟩ := overflow_weight_of_refines (by omega) eov
    obtain rfl := byte_add_natV haddR
    have hovLe : overflowWeightOf lp.snd ≤ 2 ^ 16 + 1 := by
      unfold overflowWeightOf; split <;> omega
    have hrawC : Canon (lp.fst + overflowWeightOf lp.snd) := canon_of_lt (by omega)
    obtain ⟨rfl, rfl, hrawLe, rfl⟩ := call_pull_weight_nonzero_of_iz hrawC ecpw ezw hzw0
    have hwFnBounds := callPullWeight_pos_le hrawLe
    have hphEq : c0.prepHeight = 0 :=
      natCast_inj cph (canon_of_lt (by omega)) (Value.field.inj hph0)
    obtain ⟨ext4, _⟩ := empty_bool_facts_refines eebf2
    have ext14 := (ext12.trans ext3).trans ext4
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eur
    obtain ⟨ext5, etUr, hurLe, -⟩ := circuit_unseg_rom_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (canon_of_lt (by omega)) (fun h0 => by omega) (by omega)
      (repSysNodes_mono ext14 hns) hdag (repNatList_mono ext14 hzs) hz16
      (repOptAffList_mono ((ext2.trans ext3).trans ext4) hba)
      (repSysLookups_mono ext14 hlks) hlk16 harglen16 (fun h0 => by omega) eur
    obtain ⟨rfl, rfl⟩ := tuple2 etUr
    set ur := circuitUnsegRomLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 0 0 emptyBoolFacts
    have hurNe1 : ur.fst ≠ 1 := (bit_ne1 hurLe).mp hneUr
    subst hr hh
    have hwtEq : circuitRowWeight1 c0 = callPullWeight (lp.fst + overflowWeightOf lp.snd) := by
      rw [circuitRowWeight1_cons c0 hlkEq]; dsimp only
      simp [hmwNe1, hphEq, hurNe1, ur, lp]
    exact ⟨ext14.trans ext5, by rw [hwtEq], by rw [hwtEq]; exact hwFnBounds.2,
      (circuitCallPullOk1_cons c0 hlkEq).mpr (Or.inr (by have := hwFnBounds.1; dsimp only [lp] at this ⊢; omega))⟩
  | other_other_other =>
    rename_i ld hneNil hmNil eba emw hneMw eebf1 elp eov haddR ecpw ezw hzw0 hphNe hr hh _
    obtain ⟨lk0, lkr, hlkEq⟩ := lkL_not_nil_br hlks ld hneNil
    subst hmNil
    have eNil : Heap.Extends h (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []]) :=
      Heap.Extends.snoc h _
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    obtain ⟨ext1, hba⟩ := build_affs_refines c0.nodes (acc := .nil) (by omega) (by simp [optAffsL])
      (repSysNodes_mono eNil hns) hdag (repList_store_nil h) eba
    obtain ⟨rfl, etM, -⟩ := circuit_memseg_width_refines hcircOk hbaLen
      (repSysCircuit_mono (eNil.trans ext1) hrepC) hba emw
    obtain ⟨rfl, rfl⟩ := tuple2 etM
    have hmwNe1 : (circuitMemsegWidth c0 (buildAffs c0.nodes .nil 0)).fst ≠ 1 :=
      (bit_ne1 (circuitMemsegWidth_fst_le_br _ _)).mp hneMw
    obtain ⟨ext2, _⟩ := empty_bool_facts_refines eebf1
    have ext12 := (eNil.trans ext1).trans ext2
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at elp
    obtain ⟨ext3, etLp, hlpP, hlpS⟩ := circuit_lane_pulls_loop_refines c0.lookups hnc16 hbaLen
      (by omega) (by omega) (by omega) (repSysNodes_mono ext12 hns) hdag
      (repNatList_mono ext12 hzs) hz16 (repOptAffList_mono ext2 hba)
      (repSysLookups_mono ext12 hlks) hlk16 (fun h0 => by omega) elp
    obtain ⟨rfl, rfl⟩ := tuple2 etLp
    set lp := circuitLanePullsLoop c0.nodes c0.nodeCount c0.zeros (buildAffs c0.nodes .nil 0) c0.lookups 0 emptyBoolFacts 0 0
    obtain ⟨rfl, rfl⟩ := overflow_weight_of_refines (by omega) eov
    obtain rfl := byte_add_natV haddR
    have hovLe : overflowWeightOf lp.snd ≤ 2 ^ 16 + 1 := by
      unfold overflowWeightOf; split <;> omega
    have hrawC : Canon (lp.fst + overflowWeightOf lp.snd) := canon_of_lt (by omega)
    obtain ⟨rfl, rfl, hrawLe, rfl⟩ := call_pull_weight_nonzero_of_iz hrawC ecpw ezw hzw0
    have hwFnBounds := callPullWeight_pos_le hrawLe
    have hphNe0 : c0.prepHeight ≠ 0 := fun e => hphNe (by rw [e]; rfl)
    subst hr hh
    have hwtEq : circuitRowWeight1 c0 = callPullWeight (lp.fst + overflowWeightOf lp.snd) := by
      rw [circuitRowWeight1_cons c0 hlkEq]; dsimp only
      simp [hmwNe1, hphNe0, lp]
    exact ⟨ext12.trans ext3, by rw [hwtEq], by rw [hwtEq]; exact hwFnBounds.2,
      (circuitCallPullOk1_cons c0 hlkEq).mpr (Or.inr (by have := hwFnBounds.1; dsimp only [lp] at this ⊢; omega))⟩

/-- **`StarkVerifier::circuit_row_weights(circuits)`** refines `CompressWrapPure.circuitRowWeights`
and establishes `CompressWrapPure.circuitCallPullsOk C = 1` with every weight `≤ 16`. -/
theorem circuit_row_weights_refines (C : SysCircuitList) : ∀ {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h C v → (∀ c ∈ circuitsL C, CircuitOk c) →
    ObsFn W "StarkVerifier::circuit_row_weights" [v] h r h' cs →
    Heap.Extends h h' ∧ circuitCallPullsOk C = 1 ∧
      RepNatList h' (circuitRowWeights C) r ∧
      (∀ w ∈ (circuitRowWeights C).toL, w ≤ 16) := by
  induction C with
  | nil =>
    intro v r h h' cs hc _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.snoc _ _, rfl, natL_store_nil h, by simp [circuitRowWeights, NatList.toL]⟩
    | Cons => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc hok ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_row_weights».obs ob with
    | Nil => rename_i ld _ _ _; cases circL_nil hc ld
    | Cons =>
      rename_i ld seg hr hh rec _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      have hcc0 : RepSysCircuit h c0 _ := hcc
      obtain ⟨nv, zv, lv, hmk, -, -, -, -, -, -, -, -, -, -⟩ := hcc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      have hok0 : CircuitOk c0 := hok c0 (by simp [circuitsL])
      have hokR : ∀ c ∈ circuitsL rest0, CircuitOk c := fun c hm => hok c (by simp [circuitsL, hm])
      obtain ⟨ext1, rfl, hw0le, hcp0⟩ := circuit_row_weight_seg_refines hok0 hcc0 rfl seg
      obtain ⟨ext2, hcpR, hrw, hrestLe⟩ := ih (repSysCircuits_mono ext1 hrest) hokR rec
      subst hr hh
      have hcp : circuitCallPullsOk (.cons c0 rest0) = 1 := by
        unfold circuitCallPullsOk
        cases hlk : c0.lookups with
        | nil => exact hcpR
        | cons _ _ =>
          dsimp only
          have h0 := (circuitCallPullOk1_cons c0 hlk).mp hcp0
          rcases h0 with hmw1 | hne0
          · simp [hmw1, hcpR]
          · split
            · exact hcpR
            · rw [hlk] at hne0; simp [hne0, hcpR]
      rw [circuitRowWeights_cons_eq]
      refine ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), hcp,
        natL_store_cons (canon_of_lt (by omega)) hrw, ?_⟩
      intro w hw
      simp only [NatList.toL, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hw0le
      · exact hrestLe w hw

end Refine.StarkVerifier
