import IxVM_A_Refinement.Ingress.B2M16
import IxVM_A_Refinement.Lib.WordHints
import IxVM_A.Obs.IxByteStream
import IxVM_A.Obs.IxVMCompat

/-! # Byte streams read from the host at source level

The bytes are hints (`ixvm.io.read`), each checked as a byte by `UInt8::from_field` or, two at
a time, `UInt8::from_fields`; nothing about their values is assumed. What the circuit fixes is
the shape: `IxByteStream::read_byte_stream(channel, idx, len)` builds a stream of exactly `len`
bytes (`read_byte_stream_spec`), and `IxByteStream::read_finite_byte_stream` range-checks `len`
below `2^32` first (`UInt32::less_than_fields(0, len)`, `lt_fields_zero_spec`), so it returns a
stream of `len < 2^32` bytes (`read_finite_byte_stream_spec`). `IxVMCompat::io_get_info` returns
an arbitrary hint and leaves the heap unchanged (`io_get_info_spec`).

Also re-exports the 64-byte `B2M16` byte-stream and address-value aliases (`bv`, `Stream`,
`digestV`, `proj_digestV`, `digest_eq_of_proj`, `u8_toField`, `address_to_fields_spec`) on
`IxVM.Refinement.Obs.W`.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

namespace IxVM.Refinement.Ingress

open IxVM_A (F)
open IxVM.Refinement.Obs

/-! ## Shared 64-byte value and stream aliases on `Obs.W` -/

abbrev bv (b : UInt8) : SourceValue F := bv64 b

abbrev Stream (h : Heap F) (bytes : List UInt8) (ptr : SourceValue F) : Prop :=
  Stream64 h bytes ptr

theorem Stream.mono {h h' : Heap F} (ext : Heap.Extends h h') {bytes : List UInt8}
    {ptr : SourceValue F} (hs : Stream h bytes ptr) : Stream h' bytes ptr :=
  Stream64.mono ext hs

abbrev stream_inv := @stream64_inv
abbrev stream_nil_snoc := stream64_nil_snoc
abbrev stream_cons_snoc := @stream64_cons_snoc
abbrev loadValue_snoc := loadValue_snoc_ix
abbrev ok_inj := @ok_inj_ix

theorem type_tuple (vs : List (SourceValue F)) :
    (Value.tuple vs).type = .tuple (vs.map Value.type) := by
  simp [Value.type]

abbrev digestV (d : Vector UInt8 64) : SourceValue F :=
  .tuple (IxVM.Refinement.addrCell64 d)

theorem proj_digestV (d : Vector UInt8 64) (i : Nat) (hi : i < 64) :
    projectValue (digestV d) i = .ok (bv d[i]) :=
  IxVM.Refinement.projectValue_addrCell64 d i hi

theorem digest_eq_of_proj {d₁ d₂ : Vector UInt8 64} {v : SourceValue F}
    (hv : v = digestV d₁)
    (h : ∀ i, (hi : i < 64) → projectValue v i = .ok (bv d₂[i])) : d₂ = d₁ := by
  subst hv
  apply Vector.ext
  intro i hi
  exact (bv64_inj (ok_inj_ix ((proj_digestV d₁ i hi).symm.trans (h i hi)))).symm

theorem u8_toField {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::to_field" [x] h r h' cs) : r = x ∧ h' = h :=
  Lib.u8_to_field_spec ev

abbrev address_to_fields_spec := @address_to_fields64_spec

/-- The cast of naturals below `3 * 2^32` into the field is injective. -/
theorem natCast_inj3 {a b : Nat} (ha : a < 3 * 4294967296) (hb : b < 3 * 4294967296)
    (h : (a : F) = (b : F)) : a = b :=
  Aiur.Library.U32.Goldilocks.compatible ha hb h

/-- **`UInt32::less_than_fields(0, x)`** range-checks `x` below `2^32` and tests `0 < x`. -/
theorem lt_fields_zero_spec {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [.field 0, x] h r h' cs) :
    ∃ n : Nat, n < 4294967296 ∧ x = .field (n : F) ∧ r = .field (if 0 < n then 1 else 0) ∧
      h' = h := by
  obtain ⟨a, b, ha, hb, _, hlb, hr, hh⟩ := Lib.less_than_fields_spec ev
  injection ha with ha
  subst ha
  simp only [ZMod.val_zero] at hr
  refine ⟨b.val, hlb, ?_, hr, hh⟩
  rw [hb, ZMod.natCast_zmod_val]

/-! ## `IxByteStream::read_byte_stream` -/

theorem field_ne_of_ne {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (hab : a ≠ b)
    (h : (a : F) = (b : F)) : False :=
  hab (natCast_inj3 (by omega) (by omega) h)

theorem field_eq_lit {n : Nat} (hn : n < 4294967296) {k : Nat} (hk : k < 4) {x : F}
    (hx : x = (k : F)) (h : (.field (n : F) : SourceValue F) = .field x) : n = k := by
  subst hx
  exact natCast_inj3 (by omega) (by omega) (Value.field.inj h)

/-- **`IxByteStream::read_byte_stream(channel, idx, len)`** builds a stream of exactly `len`
bytes. -/
theorem read_byte_stream_spec : ∀ (n : Nat) {ch idx r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, n < 4294967296 →
    ObsFn W "IxByteStream::read_byte_stream" [ch, idx, .field (n : F)] h r h' cs →
    Heap.Extends h h' ∧ ∃ bytes : List UInt8, bytes.length = n ∧ Stream h' bytes r
  | 0, ch, idx, r, h, h', cs, hn, ev => by
    rcases «IxByteStream::read_byte_stream».obs ev with
      ⟨hv14, he19, hm18, -⟩ | ⟨k38, v67, m70, cs78, m90, hne24, -⟩ |
      ⟨k117, k147, v153, m177, cs187, x_u0, x_u1, m237, m259, hne24, -⟩ |
      ⟨k286, k316, v322, k354, v360, m384, cs394, x_u0, x_u1, m444, m466, v478, m481, cs489, m501,
        hne24, -⟩ |
      ⟨k527, k557, v563, k595, v601, k633, v639, m663, cs673, x_u0, x_u1, m706, cs716, x_u2, x_u3,
        v748, m749, cs759, v763, v764, m820, m842, m864, hne24, -⟩
    · subst he19 hm18
      exact ⟨Heap.Extends.snoc _ _, [], rfl, stream_nil_snoc h⟩
    all_goals exact absurd (by simp) hne24
  | 1, ch, idx, r, h, h', cs, hn, ev => by
    rcases «IxByteStream::read_byte_stream».obs ev with
      ⟨hv14, -⟩ | ⟨k38, v67, m70, cs78, m90, hne24, hv28, ty40, he63, hm62, ev80, hm98, -⟩ |
      ⟨k117, k147, v153, m177, cs187, x_u0, x_u1, m237, m259, hne24, hne103, -⟩ |
      ⟨k286, k316, v322, k354, v360, m384, cs394, x_u0, x_u1, m444, m466, v478, m481, cs489, m501,
        hne24, hne103, -⟩ |
      ⟨k527, k557, v563, k595, v601, k633, v639, m663, cs673, x_u0, x_u1, m706, cs716, x_u2, x_u3,
        v748, m749, cs759, v763, v764, m820, m842, m864, hne24, hne103, -⟩
    · exact absurd (field_eq_lit (k := 0) hn (by omega) (by simp) hv14) (by omega)
    · obtain ⟨rfl, hm70, b, hb⟩ := Lib.u8_from_field_spec ev80
      unfold Aiur.Library.RepU8 at hb
      subst m70 hm98 hm62 he63
      rw [hb]
      exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), [b], rfl,
        stream_cons_snoc (stream_nil_snoc h)⟩
    all_goals exact absurd (by simp) hne103
  | 2, ch, idx, r, h, h', cs, hn, ev => by
    rcases «IxByteStream::read_byte_stream».obs ev with
      ⟨hv14, -⟩ | ⟨k38, v67, m70, cs78, m90, hne24, hv28, -⟩ |
      ⟨k117, k147, v153, m177, cs187, x_u0, x_u1, m237, m259, hne24, hne103, hv107, ty119, op174,
        ty149, ev189, he223, hm222, hm245, hm267, -⟩ |
      ⟨k286, k316, v322, k354, v360, m384, cs394, x_u0, x_u1, m444, m466, v478, m481, cs489, m501,
        hne24, hne103, hne272, -⟩ |
      ⟨k527, k557, v563, k595, v601, k633, v639, m663, cs673, x_u0, x_u1, m706, cs716, x_u2, x_u3,
        v748, m749, cs759, v763, v764, m820, m842, m864, hne24, hne103, hne272, -⟩
    · exact absurd (field_eq_lit (k := 0) hn (by omega) (by simp) hv14) (by omega)
    · exact absurd (field_eq_lit (k := 1) hn (by omega) (by simp) hv28) (by omega)
    · obtain ⟨e, hm177, na, nb, hna, hnb, hka, hkb⟩ := KernelLevels.u8FromFields_eval_inv ev189.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      subst m177 hm267 hm245 hm222 he223
      let a := UInt8.ofNatLT na hna
      let b := UInt8.ofNatLT nb hnb
      have ha : (Value.field (na : F) : SourceValue F) = bv a := by simp [bv, bv64, a]
      have hb : (Value.field (nb : F) : SourceValue F) = bv b := by simp [bv, bv64, b]
      rw [hka, hkb, ha, hb]
      exact ⟨((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _),
        [a, b], rfl, stream_cons_snoc (stream_cons_snoc (stream_nil_snoc h))⟩
    all_goals exact absurd (by simp) hne272
  | 3, ch, idx, r, h, h', cs, hn, ev => by
    rcases «IxByteStream::read_byte_stream».obs ev with
      ⟨hv14, -⟩ | ⟨k38, v67, m70, cs78, m90, hne24, hv28, -⟩ |
      ⟨k117, k147, v153, m177, cs187, x_u0, x_u1, m237, m259, hne24, hne103, hv107, -⟩ |
      ⟨k286, k316, v322, k354, v360, m384, cs394, x_u0, x_u1, m444, m466, v478, m481, cs489, m501,
        hne24, hne103, hne272, hv276, ty288, op343, ty318, op381, ty356, ev396, he430, hm429,
        hm452, hm474, ev491, hm509, -⟩ |
      ⟨k527, k557, v563, k595, v601, k633, v639, m663, cs673, x_u0, x_u1, m706, cs716, x_u2, x_u3,
        v748, m749, cs759, v763, v764, m820, m842, m864, hne24, hne103, hne272, hne514, -⟩
    · exact absurd (field_eq_lit (k := 0) hn (by omega) (by simp) hv14) (by omega)
    · exact absurd (field_eq_lit (k := 1) hn (by omega) (by simp) hv28) (by omega)
    · exact absurd (field_eq_lit (k := 2) hn (by omega) (by simp) hv107) (by omega)
    · obtain ⟨e, hm384, na, nb, hna, hnb, hka, hkb⟩ := KernelLevels.u8FromFields_eval_inv ev396.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      subst m384
      obtain ⟨rfl, hm481, c, hc⟩ := Lib.u8_from_field_spec ev491
      unfold Aiur.Library.RepU8 at hc
      subst m481 hm509 hm474 hm452 hm429 he430
      rw [hc]
      let a := UInt8.ofNatLT na hna
      let b := UInt8.ofNatLT nb hnb
      have ha : (Value.field (na : F) : SourceValue F) = bv a := by simp [bv, bv64, a]
      have hb : (Value.field (nb : F) : SourceValue F) = bv b := by simp [bv, bv64, b]
      rw [hka, hkb, ha, hb]
      exact ⟨(((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
        (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _), [a, b, c], rfl,
        stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_nil_snoc h)))⟩
    · exact absurd (by simp) hne514
  | n + 4, ch, idx, r, h, h', cs, hn, ev => by
    rcases «IxByteStream::read_byte_stream».obs ev with
      ⟨hv14, -⟩ | ⟨k38, v67, m70, cs78, m90, hne24, hv28, -⟩ |
      ⟨k117, k147, v153, m177, cs187, x_u0, x_u1, m237, m259, hne24, hne103, hv107, -⟩ |
      ⟨k286, k316, v322, k354, v360, m384, cs394, x_u0, x_u1, m444, m466, v478, m481, cs489, m501,
        hne24, hne103, hne272, hv276, -⟩ |
      ⟨k527, k557, v563, k595, v601, k633, v639, m663, cs673, x_u0, x_u1, m706, cs716, x_u2, x_u3,
        v748, m749, cs759, v763, v764, m820, m842, m864, hne24, hne103, hne272, hne514, ty529,
        op584, ty559, op622, ty597, op660, ty635, ev675, ev718, op785, op800, ev761, he806, hm805,
        hm828, hm850, hm872, -⟩
    · exact absurd (field_eq_lit (k := 0) hn (by omega) (by simp) hv14) (by omega)
    · exact absurd (field_eq_lit (k := 1) hn (by omega) (by simp) hv28) (by omega)
    · exact absurd (field_eq_lit (k := 2) hn (by omega) (by simp) hv107) (by omega)
    · exact absurd (field_eq_lit (k := 3) hn (by omega) (by simp) hv276) (by omega)
    · obtain ⟨e1, hm663, na, nb, hna, hnb, hka, hkb⟩ := KernelLevels.u8FromFields_eval_inv ev675.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e1
      obtain ⟨rfl, rfl⟩ := e1
      subst m663
      obtain ⟨e2, hm706, nc, nd, hnc, hnd, hkc, hkd⟩ := KernelLevels.u8FromFields_eval_inv ev718.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e2
      obtain ⟨rfl, rfl⟩ := e2
      subst m706
      simp only [evalBinOp, Except.ok.injEq] at op800
      subst op800
      rw [show ((n + 4 : Nat) : F) - 4 = ((n : Nat) : F) by push_cast; ring] at ev761
      obtain ⟨ext1, rest, hlen, hrest⟩ := read_byte_stream_spec n (by omega) ev761
      subst hm872 hm850 hm828 hm805 he806
      let a := UInt8.ofNatLT na hna
      let b := UInt8.ofNatLT nb hnb
      let c := UInt8.ofNatLT nc hnc
      let d := UInt8.ofNatLT nd hnd
      have ha : (Value.field (na : F) : SourceValue F) = bv a := by simp [bv, bv64, a]
      have hb : (Value.field (nb : F) : SourceValue F) = bv b := by simp [bv, bv64, b]
      have hc : (Value.field (nc : F) : SourceValue F) = bv c := by simp [bv, bv64, c]
      have hd : (Value.field (nd : F) : SourceValue F) = bv d := by simp [bv, bv64, d]
      rw [hka, hkb, hkc, hkd, ha, hb, hc, hd]
      refine ⟨ext1.trans ((((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
        (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _)), a :: b :: c :: d :: rest,
        by simp [hlen], ?_⟩
      exact stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc hrest)))

/-- **`IxByteStream::read_finite_byte_stream(channel, idx, len)`** returns a stream of `len`
bytes, `len < 2^32`. -/
theorem read_finite_byte_stream_spec {ch idx len r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "IxByteStream::read_finite_byte_stream" [ch, idx, len] h r h' cs) :
    Heap.Extends h h' ∧ ∃ bytes : List UInt8, bytes.length < 4294967296 ∧
      len = .field (bytes.length : F) ∧ Stream h' bytes r := by
  rcases «IxByteStream::read_finite_byte_stream».obs ev with
    ⟨m2, cs13, ev15, he39, hm38, -⟩ | ⟨v1, m2, cs13, cs51, ev15, hne44, ev53, -⟩
  · obtain ⟨n, hn, rfl, hr, hm2⟩ := lt_fields_zero_spec ev15
    subst m2
    have hn0 : n = 0 := by
      by_contra hne
      simp only [show 0 < n by omega, ↓reduceIte] at hr
      exact one_ne_zero (Value.field.inj hr).symm
    subst hn0 he39 hm38
    exact ⟨Heap.Extends.snoc _ _, [], by decide, by simp, stream_nil_snoc h⟩
  · obtain ⟨n, hn, rfl, rfl, hm2⟩ := lt_fields_zero_spec ev15
    subst m2
    obtain ⟨ext1, bytes, hlen, hst⟩ := read_byte_stream_spec n hn ev53
    exact ⟨ext1, bytes, by omega, by rw [hlen], hst⟩

/-- **`IxVMCompat::io_get_info`** returns a hint and leaves the heap unchanged. -/
theorem io_get_info_spec {ch key r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "IxVMCompat::io_get_info" [ch, key] h r h' cs) : h' = h := by
  obtain ⟨k2, v9, m18, cs26, he5, ev28, he37, ty4, -⟩ := «IxVMCompat::io_get_info».obs ev
  obtain ⟨hm18, -⟩ := address_to_fields_spec ev28
  rw [he37, hm18]

end IxVM.Refinement.Ingress
