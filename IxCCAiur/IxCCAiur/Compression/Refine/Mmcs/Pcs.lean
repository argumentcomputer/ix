import IxCCAiur.Compression.Refine.Mmcs.Hash
import IxCCAiur.Compression.Refine.Mmcs.Lib
import Ix.Cert.MultiStarkSource.Obs.MPcs1
import Ix.Cert.MultiStarkSource.Obs.MPcs2
import Ix.Cert.MultiStarkSource.Obs.MPcs3
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The `Pcs` helpers of the MMCS verifier against the mirror (`Refine.Mmcs.Pcs`)

* `has_height_refines`: `Pcs::has_height` is `CompressWrapPure.hasHeight`;
* `compress_ordered_refines`: `Pcs::compress_ordered` is `compressOrdered`;
* `inject_maybe_refines`: `Pcs::inject_maybe` is `injectMaybe`, which accepts;
* `select_rows_le_refines`: `Pcs::select_rows_le` is `selectRowsLe`;
* `bits_to_num_refines`: `Pcs::bits_to_num` returns the field element of `bitsToNum`;
* `digest_eq_refines`: `StarkHash::digest_eq` is `digestBytesEq`;
* `assert_same_limbs_refines`, `assert_same_claims_refines`: the two assertions accept only
  when the mirror's `assertSameLimbs` / `assertSameClaims` do.

Every natural the mirror compares is canonical (`Canon`, part of the representations), so the
field comparisons of the deployed code (`Fields::is_zero(a - b)`,
`UInt32::less_than_fields(a, b)`) decide the mirror's (`==`, `<`). -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.LeafHash (sub_eval)

theorem canon_zero : Canon 0 := Nat.zero_lt_of_lt (canon_val (0 : F))

theorem natV_inj {a b : Nat} (ha : Canon a) (hb : Canon b) (e : natV a = (natV b : SourceValue F)) :
    a = b :=
  natCast_inj ha hb (Value.field.inj e)

/-- `Fields::is_zero(a - b)` on canonical naturals answers `1` exactly when they are equal. -/
theorem is_zero_sub {a b : Nat} (ha : Canon a) (hb : Canon b) {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hsub : evalBinOp .sub (natV a) (natV b) = .ok v)
    (ev : ObsFn W "Fields::is_zero" [v] h r h' cs) :
    (r = .field 1 ↔ a = b) ∧ h' = h := by
  obtain rfl := sub_eval hsub
  obtain ⟨rfl, rfl⟩ := is_zero ev.erase
  refine ⟨?_, rfl⟩
  by_cases e : a = b
  · subst e; simp
  · have : ((a : F) - (b : F)) ≠ 0 := fun z => e (natCast_inj ha hb (sub_eq_zero.mp z))
    simp only [this, ↓reduceIte, e, iff_false]
    exact fun z => zero_ne_one (Value.field.inj z)

/-- `UInt32::less_than_fields(a, b)` on canonical naturals answers `1` exactly when `a < b`. -/
theorem lt_nat {a b : Nat} (ha : Canon a) (hb : Canon b) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h r h' cs) :
    (r = .field 1 ↔ a < b) ∧ h' = h := by
  obtain ⟨-, -, hiff, -, rfl⟩ := lt_fields ev.erase
  rw [val_natCast ha, val_natCast hb] at hiff
  exact ⟨hiff, rfl⟩

/-! ## `Pcs::has_height` -/

theorem has_height_obs : ∀ (lhs : NatList) {t : Nat} {lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepNatList h lhs lp → Canon t →
    ObsFn W "Pcs::has_height" [lp, natV t] h r h' cs →
    h' = h ∧ r = natV (hasHeight lhs t)
  | .nil, t, lp, r, h, h', cs, hl, ht, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::has_height».obs ev with
      ⟨-, hr, hh, -⟩ | ⟨x, rest, m, cs1, z, ld, -⟩ | ⟨x, rest, zv, m, cs1, z, cs2, ld, -⟩
    · subst hr hh
      exact ⟨rfl, by simp [hasHeight]⟩
    all_goals
      rcases repList_inv hl ld with ⟨-, he⟩ | ⟨_, _, _, _, he, -⟩
      · ctor_absurd he
      · simp [NatList.toL] at he
  | .cons l ls, t, lp, r, h, h', cs, hl, ht, ev => by
    have hl' : RepList fieldNodeEnum RepNat h (l :: ls.toL) lp := hl
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::has_height».obs ev with
      ⟨ld, -⟩ | ⟨x, rest, m, cs1, z, ld, hsub, evz, hr, hh, -⟩ |
      ⟨x, rest, zv, m, cs1, z, cs2, ld, hsub, evz, hz, evr, -⟩
    · rcases repList_inv hl' ld with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · simp at he
      · ctor_absurd he
    · rcases repList_inv hl' ld with ⟨he, -⟩ | ⟨y, ys, hv, tp, he, hw, ⟨rfl, hc⟩, -⟩
      · simp at he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      obtain ⟨hiff, rfl⟩ := is_zero_sub hc ht hsub evz
      subst hr hh
      have e := hiff.mp rfl
      subst e
      exact ⟨rfl, by simp [hasHeight]⟩
    · rcases repList_inv hl' ld with ⟨he, -⟩ | ⟨y, ys, hv, tp, he, hw, ⟨rfl, hc⟩, htl⟩
      · simp at he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      obtain ⟨hiff, rfl⟩ := is_zero_sub hc ht hsub evz
      have hne : l ≠ t := fun e => hz (hiff.mpr e)
      obtain ⟨rfl, hr⟩ := has_height_obs ls htl ht evr
      refine ⟨rfl, ?_⟩
      rw [hr]
      simp [hasHeight, hne]

/-- **`Pcs::has_height(lhs, target)`** is `hasHeight lhs target`, and leaves the heap. -/
theorem has_height_refines {lhs : NatList} {t : Nat} {lp r : SourceValue F} {h h' : Heap F}
    (hl : RepNatList h lhs lp) (ht : Canon t)
    (ev : EvalFn W "Pcs::has_height" [lp, natV t] h r h') :
    h' = h ∧ r = natV (hasHeight lhs t) := by
  obtain ⟨_, ob⟩ := ev.observe
  exact has_height_obs lhs hl ht ob

/-! ## `Pcs::compress_ordered` -/

/-- **`Pcs::compress_ordered(bit, d, s)`** is `compressOrdered bit d s`. -/
theorem compress_ordered_refines {bit : Nat} {d s : DigestBytes} {dp sp r : SourceValue F}
    {h h' : Heap F} (hb : Canon bit) (hd : RepDigestP h d dp) (hs : RepDigestP h s sp)
    (ev : EvalFn W "Pcs::compress_ordered" [natV bit, dp, sp] h r h') :
    Heap.Extends h h' ∧ RepDigestP h' (compressOrdered bit d s) r := by
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::compress_ordered».obs ob with
    ⟨cs1, hz, evc, -⟩ | ⟨cs1, hz, evc, -⟩
  · have e : bit = 0 := natV_inj hb canon_zero (by simpa using hz)
    subst e
    simpa [compressOrdered] using mmcs_compress_refines hd hs evc.erase
  · have e : bit ≠ 0 := by
      rintro rfl
      exact hz (by simp)
    have e' : (bit == 0) = false := by simpa using e
    simp only [compressOrdered, e', Bool.false_eq_true, ↓reduceIte]
    exact mmcs_compress_refines hs hd evc.erase

/-! ## `Pcs::inject_maybe` -/

/-- **`Pcs::inject_maybe(rows, lhs, lh, d)`** on rows of fewer than `2^61` words: the mirror's
`injectMaybe` accepts, and the result points to its digest. -/
theorem inject_maybe_refines {q : U64ListList} {lhs : NatList} {lh : Nat} {d : DigestBytes}
    {rp lp dp r : SourceValue F} {h h' : Heap F}
    (hq : RepU64ListList h q rp) (hl : RepNatList h lhs lp) (ht : Canon lh)
    (native : LeafNative q) (hd : RepDigestP h d dp)
    (ev : EvalFn W "Pcs::inject_maybe" [rp, lp, natV lh, dp] h r h') :
    Heap.Extends h h' ∧ (injectMaybe q lhs lh d).ok = 1 ∧
      RepDigestP h' (injectMaybe q lhs lh d).digest r := by
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::inject_maybe».obs ob with
    ⟨m, cs1, evh, hr, hh, -⟩ | ⟨hv, m, cs1, cs2, lv, m2, cs3, evh, hz, evl, evc, -⟩
  · obtain ⟨rfl, hres⟩ := has_height_obs lhs hl ht evh
    have h0 : hasHeight lhs lh = 0 := by
      have := Value.field.inj hres
      have c : Canon (hasHeight lhs lh) := by
        rcases WireBridge.hasHeight_zero_or_one lhs lh with e | e <;> rw [e]
        · exact canon_zero
        · exact show (1 : Nat) < 18446744069414584321 by norm_num
      exact natCast_inj c canon_zero (by rw [← this]; simp)
    subst hr hh
    simp only [injectMaybe, h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨Heap.Extends.refl _, by simp, hd⟩
  · obtain ⟨rfl, rfl⟩ := has_height_obs lhs hl ht evh
    have h1 : hasHeight lhs lh ≠ 0 := by
      intro e
      rw [e] at hz
      exact hz (by simp)
    obtain ⟨ext1, hok, hld⟩ := leaf_hash_at_refines hq hl ht native evl.erase
    obtain ⟨ext2, hc⟩ := mmcs_compress_refines (repDigestP_mono ext1 hd) hld evc.erase
    have h1' : (hasHeight lhs lh == 0) = false := by simpa using h1
    simp only [injectMaybe, h1', Bool.false_eq_true, ↓reduceIte]
    exact ⟨ext1.trans ext2, hok, hc⟩

/-! ## `Pcs::select_rows_le` -/

theorem select_rows_le_obs (t : Nat) (ht : Canon t) : ∀ (q : U64ListList) {lhs : NatList}
    {rp lp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64ListList h q rp → RepNatList h lhs lp →
    ObsFn W "Pcs::select_rows_le" [rp, lp, natV t] h r h' cs →
    Heap.Extends h h' ∧ RepU64ListList h' (selectRowsLe q lhs t) r
  | q, lhs, rp, lp, r, h, h', cs, hq, hl, ev => by
    have ext := ev.heap_extends
    have hq' : RepList u64ListNodeEnum RepU64List h q.toL rp := hq
    have hl' : RepList fieldNodeEnum RepNat h lhs.toL lp := hl
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::select_rows_le».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨xr, xrr, xl, xlr, m, cs1, cs2, ld, ldl, evlt, evr, -⟩ |
      ⟨xr, xrr, xl, xlr, lt, m, cs1, cs2, ld, ldl, evlt, hlt, ldr, evr, -⟩ |
      ⟨xr, xrr, xl, xlr, lt, m, cs1, rv, tv, m2, cs2, ld, ldl, evlt, hlt, ldr, hne, hr, hh, evr, -⟩
    · rcases repList_inv hq' ld with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · cases q with
        | nil =>
          subst hr hh
          refine ⟨ext, ?_⟩
          show RepList u64ListNodeEnum RepU64List _ [] _
          rw [rowNode_eq]
          exact repList_snoc_nil _
        | cons _ _ => simp [U64ListList.toL] at he
      · ctor_absurd he
    all_goals
      rcases repList_inv hq' ld with ⟨-, he⟩ | ⟨row, rows, hv, tp, he, hw, hrow, hrows⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      rcases repList_inv hl' ldl with ⟨-, he'⟩ | ⟨l, ls, lv, ltp, hel, hwl, ⟨rfl, hc⟩, hls⟩
      · ctor_absurd he'
      obtain ⟨rfl, rfl⟩ := cons_inj hwl
      rcases q with _ | ⟨r0, q⟩
      · simp [U64ListList.toL] at he
      rcases lhs with _ | ⟨l0, lhs⟩
      · simp [NatList.toL] at hel
      simp only [U64ListList.toL, List.cons.injEq] at he
      simp only [NatList.toL, List.cons.injEq] at hel
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := hel
    · -- `target < lh`: the row is skipped
      obtain ⟨hiff, rfl⟩ := lt_nat ht hc evlt
      have hlt' : t < l0 := hiff.mp rfl
      obtain ⟨ext1, hsel⟩ := select_rows_le_obs t ht q hrows hls evr
      refine ⟨ext1, ?_⟩
      simp only [selectRowsLe, hlt', ↓reduceIte]
      exact hsel
    · -- an empty row is skipped
      obtain ⟨hiff, rfl⟩ := lt_nat ht hc evlt
      have hlt' : ¬ t < l0 := fun e => hlt (hiff.mpr e)
      have hr0 : r0 = .nil := by
        rcases repList_inv hrow ldr with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
        · cases r0 with
          | nil => rfl
          | cons _ _ => simp [U64List.toL] at he
        · ctor_absurd he
      subst hr0
      obtain ⟨ext1, hsel⟩ := select_rows_le_obs t ht q hrows hls evr
      refine ⟨ext1, ?_⟩
      simp only [selectRowsLe, hlt', ↓reduceIte]
      exact hsel
    · -- a nonempty row of height at most `target` is kept
      obtain ⟨hiff, rfl⟩ := lt_nat ht hc evlt
      have hlt' : ¬ t < l0 := fun e => hlt (hiff.mpr e)
      have hr0 : r0 ≠ .nil := by
        rintro rfl
        rcases repList_inv hrow ldr with ⟨-, he⟩ | ⟨_, _, _, _, he, -⟩
        · rw [elemNode_eq] at he
          exact hne [] rfl he
        · simp [U64List.toL] at he
      obtain ⟨ext1, hsel⟩ := select_rows_le_obs t ht q hrows hls evr
      subst hr hh
      refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_⟩
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, r0 = .cons x xs := by
        cases r0 with
        | nil => exact absurd rfl hr0
        | cons x xs => exact ⟨x, xs, rfl⟩
      simp only [selectRowsLe, hlt', ↓reduceIte]
      show RepList u64ListNodeEnum RepU64List _ (_ :: _) _
      have := repList_snoc_cons repU64List_mono (E := u64ListNodeEnum) (repU64List_mono ext1 hrow)
        (hsel : RepList u64ListNodeEnum RepU64List _ _ _)
      rw [rowNode_eq] at this ⊢
      exact this

/-- **`Pcs::select_rows_le(rows, lhs, target)`** returns the rows `selectRowsLe q lhs t`, in an
extension of the heap. -/
theorem select_rows_le_refines {q : U64ListList} {lhs : NatList} {t : Nat}
    {rp lp r : SourceValue F} {h h' : Heap F}
    (hq : RepU64ListList h q rp) (hl : RepNatList h lhs lp) (ht : Canon t)
    (ev : EvalFn W "Pcs::select_rows_le" [rp, lp, natV t] h r h') :
    Heap.Extends h h' ∧ RepU64ListList h' (selectRowsLe q lhs t) r := by
  obtain ⟨_, ob⟩ := ev.observe
  exact select_rows_le_obs t ht q hq hl ob

/-! ## `Pcs::bits_to_num` -/

theorem bits_to_num_obs : ∀ (bits : BitList) {bp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepBitList h bits bp →
    ObsFn W "Pcs::bits_to_num" [bp] h r h' cs → h' = h ∧ r = natV (bitsToNum bits)
  | bits, bp, r, h, h', cs, hb, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::bits_to_num».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨xb, xr, y2, y, cs1, ld, evr, hmul, hadd, -⟩
    · rcases repList_inv hb ld with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · cases bits with
        | nil => subst hr hh; exact ⟨rfl, by simp [bitsToNum]⟩
        | cons _ _ => simp [bitsL] at he
      · ctor_absurd he
    · rcases repList_inv hb ld with ⟨-, he⟩ | ⟨b, bs, bv, tp, he, hw, ⟨rfl, -⟩, htl⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      cases bits with
      | nil => simp [bitsL] at he
      | cons b0 rest =>
      simp only [bitsL, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs rest htl evr
      refine ⟨rfl, ?_⟩
      have h2 : y2 = .field (2 * (bitsToNum rest : F)) := by
        have : evalBinOp .mul (.field 2 : SourceValue F) (.field (bitsToNum rest : F)) =
            .ok (.field (2 * (bitsToNum rest : F))) := rfl
        rw [this] at hmul
        exact (Except.ok.inj hmul).symm
      subst h2
      have : evalBinOp .add (.field (b0 : F) : SourceValue F) (.field (2 * (bitsToNum rest : F))) =
          .ok (.field ((b0 : F) + 2 * (bitsToNum rest : F))) := rfl
      rw [this] at hadd
      rw [← (Except.ok.inj hadd)]
      simp only [bitsToNum, natV, Nat.cast_add]
      ring_nf

/-- **`Pcs::bits_to_num(bits)`** returns the field element of `bitsToNum bits`, and leaves the
heap. -/
theorem bits_to_num_refines {bits : BitList} {bp r : SourceValue F} {h h' : Heap F}
    (hb : RepBitList h bits bp) (ev : EvalFn W "Pcs::bits_to_num" [bp] h r h') :
    h' = h ∧ r = natV (bitsToNum bits) := by
  obtain ⟨_, ob⟩ := ev.observe
  exact bits_to_num_obs bits hb ob

/-! ## `StarkHash::digest_eq` -/

theorem mul_field (a b : F) :
    evalBinOp .mul (.field a : SourceValue F) (.field b) = .ok (.field (a * b)) := rfl

/-- **`StarkHash::digest_eq(ap, bp)`** on pointers to the digests `a` and `b` is
`digestBytesEq a b`, and leaves the heap. -/
theorem digest_eq_refines {a b : DigestBytes} {ap bp r : SourceValue F} {h h' : Heap F}
    (ha : RepDigestP h a ap) (hb : RepDigestP h b bp)
    (ev : EvalFn W "StarkHash::digest_eq" [ap, bp] h r h') :
    h' = h ∧ r = natV (digestBytesEq a b) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨va, vb, x1, y4, m3, x2, y3, m2, x3, y2, m1, cs1, p0, q0, cs2, p1, q1, cs3, p2, q2, cs4,
    p3, q3, lda, ldb, pa0, pb0, ev0, pa1, pb1, ev1, mul1, pa2, pb2, ev2, mul2, pa3, pb3, ev3,
    mul3, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkHash::digest_eq».obs ob
  rw [ha.1] at lda
  rw [hb.1] at ldb
  cases lda
  cases ldb
  obtain ⟨a0, a1, a2, a3⟩ := ha.2
  obtain ⟨b0, b1, b2, b3⟩ := hb.2
  simp only [digestV, projectValue] at pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3
  cases pa0; cases pb0; cases pa1; cases pb1; cases pa2; cases pb2; cases pa3; cases pb3
  obtain ⟨rfl, rfl⟩ := u64_eq a0 b0 ev0.erase
  obtain ⟨rfl, rfl⟩ := u64_eq a1 b1 ev1.erase
  obtain ⟨rfl, rfl⟩ := u64_eq a2 b2 ev2.erase
  obtain ⟨rfl, rfl⟩ := u64_eq a3 b3 ev3.erase
  rw [mul_field] at mul1
  cases mul1
  rw [mul_field] at mul2
  cases mul2
  rw [mul_field] at mul3
  cases mul3
  refine ⟨rfl, ?_⟩
  obtain ⟨d0, d1, d2, d3⟩ := a
  obtain ⟨e0, e1, e2, e3⟩ := b
  rw [digestBytesEq_eq]
  by_cases c0 : d0 = e0 <;> by_cases c1 : d1 = e1 <;> by_cases c2 : d2 = e2 <;>
    by_cases c3 : d3 = e3 <;> simp [c0, c1, c2, c3]

/-! ## `StarkVerifier::assert_same_limbs`, `StarkVerifier::assert_same_claims` -/

theorem assert_same_limbs_obs : ∀ (x : U64List) {y : U64List} {a b r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepU64List h x a → RepU64List h y b →
    ObsFn W "StarkVerifier::assert_same_limbs" [a, b] h r h' cs →
    h' = h ∧ assertSameLimbs x y = 1 ∧ r = .field 1
  | x, y, a, b, r, h, h', cs, hx, hy, ev => by
    have hx' : RepList u64NodeEnum RepU64 h x.toL a := hx
    have hy' : RepList u64NodeEnum RepU64 h y.toL b := hy
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_limbs».obs ev with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨xx, xra, yy, yrb, e, m, cs1, cs2, lda, ldb, eveq, he1, evr, -⟩
    · rcases repList_inv hx' lda with ⟨hex, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · rcases repList_inv hy' ldb with ⟨hey, -⟩ | ⟨_, _, _, _, -, he, -⟩
        · cases x with
          | cons _ _ => simp [U64List.toL] at hex
          | nil =>
          cases y with
          | cons _ _ => simp [U64List.toL] at hey
          | nil => exact ⟨hh, rfl, hr⟩
        · ctor_absurd he
      · ctor_absurd he
    · rcases repList_inv hx' lda with ⟨-, he⟩ | ⟨x0, xs, xv, xt, hex, hwx, ⟨rfl, hx0⟩, hxs⟩
      · ctor_absurd he
      rcases repList_inv hy' ldb with ⟨-, he⟩ | ⟨y0, ys, yv, yt, hey, hwy, ⟨rfl, hy0⟩, hys⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hwx
      obtain ⟨rfl, rfl⟩ := cons_inj hwy
      cases x with
      | nil => simp [U64List.toL] at hex
      | cons x1 xr =>
      cases y with
      | nil => simp [U64List.toL] at hey
      | cons y1 yr =>
      simp only [U64List.toL, List.cons.injEq] at hex hey
      obtain ⟨rfl, rfl⟩ := hex
      obtain ⟨rfl, rfl⟩ := hey
      obtain ⟨hres, rfl⟩ := u64_eq hx0 hy0 eveq.erase
      have e01 : x1 = y1 := by
        by_contra c
        simp only [c, ↓reduceIte] at hres
        rw [hres] at he1
        exact zero_ne_one (Value.field.inj he1)
      obtain ⟨hh, hrest, hr⟩ := assert_same_limbs_obs xr hxs hys evr
      refine ⟨hh, ?_, hr⟩
      simp [assertSameLimbs, u64BytesEq_eq, e01, hrest]

/-- **`StarkVerifier::assert_same_limbs(a, b)`** accepts only on equal words. -/
theorem assert_same_limbs_refines {x y : U64List} {a b r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::assert_same_limbs" [a, b] h r h')
    (hx : RepU64List h x a) (hy : RepU64List h y b) :
    h' = h ∧ assertSameLimbs x y = 1 ∧ r = .field 1 := by
  obtain ⟨_, ob⟩ := ev.observe
  exact assert_same_limbs_obs x hx hy ob

theorem assert_same_claims_obs : ∀ (x : U64ListList) {y : U64ListList} {a b r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepU64ListList h x a → RepU64ListList h y b →
    ObsFn W "StarkVerifier::assert_same_claims" [a, b] h r h' cs →
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1
  | x, y, a, b, r, h, h', cs, hx, hy, ev => by
    have hx' : RepList u64ListNodeEnum RepU64List h x.toL a := hx
    have hy' : RepList u64ListNodeEnum RepU64List h y.toL b := hy
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_claims».obs ev with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨xx, xra, yy, yrb, e, m, cs1, cs2, lda, ldb, evl, he1, evr, -⟩
    · rcases repList_inv hx' lda with ⟨hex, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · rcases repList_inv hy' ldb with ⟨hey, -⟩ | ⟨_, _, _, _, -, he, -⟩
        · cases x with
          | cons _ _ => simp [U64ListList.toL] at hex
          | nil =>
          cases y with
          | cons _ _ => simp [U64ListList.toL] at hey
          | nil => exact ⟨hh, rfl, hr⟩
        · ctor_absurd he
      · ctor_absurd he
    · rcases repList_inv hx' lda with ⟨-, he⟩ | ⟨x0, xs, xv, xt, hex, hwx, hx0, hxs⟩
      · ctor_absurd he
      rcases repList_inv hy' ldb with ⟨-, he⟩ | ⟨y0, ys, yv, yt, hey, hwy, hy0, hys⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hwx
      obtain ⟨rfl, rfl⟩ := cons_inj hwy
      cases x with
      | nil => simp [U64ListList.toL] at hex
      | cons x1 xr =>
      cases y with
      | nil => simp [U64ListList.toL] at hey
      | cons y1 yr =>
      simp only [U64ListList.toL, List.cons.injEq] at hex hey
      obtain ⟨rfl, rfl⟩ := hex
      obtain ⟨rfl, rfl⟩ := hey
      obtain ⟨rfl, hl1, -⟩ := assert_same_limbs_obs x1 hx0 hy0 evl
      obtain ⟨hh, hrest, hr⟩ := assert_same_claims_obs xr hxs hys evr
      refine ⟨hh, ?_, hr⟩
      simp [assertSameClaims, hl1, hrest]

/-- **`StarkVerifier::assert_same_claims(a, b)`** accepts only on equal rows. -/
theorem assert_same_claims_refines {a b r : SourceValue F} {h h' : Heap F} {x y : U64ListList}
    (ev : EvalFn W "StarkVerifier::assert_same_claims" [a, b] h r h')
    (hx : RepU64ListList h x a) (hy : RepU64ListList h y b) :
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1 := by
  obtain ⟨_, ob⟩ := ev.observe
  exact assert_same_claims_obs x hx hy ob

end Refine.Mmcs
