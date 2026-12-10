import IxCCAiur.Compression.Refine.Transcript.Sample
import IxCCAiur.Compression.Refine.StarkVerifier.BatchRep
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # The transcript's absorption helpers against the mirror (`Refine.StarkVerifier`)

The deployed verifier builds the transcript's input buffer as a byte stream by pushing the
encodings of proof objects in front of a tail (`…_onto`) or appending them (`snoc_…`,
`Lists::concat`). The mirror's `CompressWrapPure` helpers of the same names build the same
`ByteList`. Each lemma takes a stream holding the mirror's tail (`RepBytes`) and the objects in
their representations, and returns a stream holding the mirror's result.

* `concat_stream`: `Lists::concat` on byte streams is `byteListAppend`.
* `b8_onto_refines`, `digest_onto_refines`: eight (thirty-two) bytes in front of a tail are
  `u64BytesOnto` (`digestBytesOnto`).
* `seed_tag_onto_refines`: the 14-byte tag `"multi-stark/v6"` is `v6SeedTagOnto`.
* `limbs_onto_refines`: the words of a list are `u64ListOnto`.
* `cap_onto_refines`, `snoc_cap_refines`: a Merkle cap of at most one digest (the deployed code
  asserts it) is `capOnto` (`snocCap`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open IxVM.Refinement.Ingress (bv load_cell)
open MultiStarkSource.Aggregate.Leaf (Stream stream_cons_snoc stream_nil_snoc)
open MultiStarkSource.Aggregate.Sample (stream_mono stream_cons_inv stream_nil_inv node_eq)
open WireBridge (ofBytes byteListLen_ofBytes)
open Refine.Transcript (ofBytes_append)

/-! ## Lists in the heap -/

/-- A load of a list node: `Nil` for the empty list, `Cons` of the head's and tail's
representations otherwise. -/
theorem repList_load {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {v w : SourceValue F}
    (hr : Aiur.Library.List.RepList e R h xs v) (hl : loadValue h v = .ok w) :
    (xs = [] ∧ w = .construct e "Nil" []) ∨
      ∃ x xs' hv tv, xs = x :: xs' ∧ w = .construct e "Cons" [hv, tv] ∧ R h x hv ∧
        Aiur.Library.List.RepList e R h xs' tv := by
  cases hr with
  | nil cell =>
    rw [load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell headRep tailRep =>
    rw [load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, headRep, tailRep⟩

theorem repList_nil_inv {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {v : SourceValue F}
    (hr : Aiur.Library.List.RepList e R h xs v)
    (hl : loadValue h v = .ok (.construct e "Nil" [])) : xs = [] := by
  rcases repList_load hr hl with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
  · rfl
  · simp at he

theorem repList_cons_inv {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {v hv tv : SourceValue F}
    (hr : Aiur.Library.List.RepList e R h xs v)
    (hl : loadValue h v = .ok (.construct e "Cons" [hv, tv])) :
    ∃ x xs', xs = x :: xs' ∧ R h x hv ∧ Aiur.Library.List.RepList e R h xs' tv := by
  rcases repList_load hr hl with ⟨-, he⟩ | ⟨x, xs', hv', tv', rfl, he, hx, ht⟩
  · simp at he
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, xs', rfl, hx, ht⟩

/-! ## `Lists::concat` on byte streams -/
theorem concat_name : «Lists::concat<Field>» = (Instance.mk "Lists::concat" [Generic.Ty.field]).symbol := by
  decide +kernel

theorem fieldNode_sym : (Instance.mk "Lists::Node" [Generic.Ty.field]).symbol =
    IxVM.Refinement.byteStreamEnum := by
  decide +kernel


theorem concat_stream : ∀ (xs : List UInt8) {ys : List UInt8} {xp yp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Stream h xs xp → Stream h ys yp →
    ObsFn W (Instance.mk "Lists::concat" [Generic.Ty.field]).symbol [xp, yp] h r h' cs →
    Heap.Extends h h' ∧ Stream h' (xs ++ ys) r
  | xs, ys, xp, yp, r, h, h', cs, hx, hy, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::concat».obs (t_T := .field) ob with
      ⟨ld, hr, hh, -⟩ | ⟨v, rest, vp, m, cs1, ld, hr, hh, ev1, -⟩
    · rw [fieldNode_sym] at ld
      obtain rfl := stream_nil_inv hx ld
      subst hr hh
      exact ⟨Heap.Extends.refl _, hy⟩
    · rw [fieldNode_sym] at ld hr hh
      obtain ⟨x, xs', rfl, rfl, hq⟩ := stream_cons_inv hx ld
      obtain ⟨ext1, hs⟩ := concat_stream xs' hq hy ev1
      subst hr hh
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), stream_cons_snoc hs⟩

/-- **`Lists::concat(a, b)`** on byte streams is the mirror's `byteListAppend`. -/
theorem concat_refines {a b : ByteList} {ap bp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ha : RepBytes h a ap) (hb : RepBytes h b bp)
    (ob : ObsFn W «Lists::concat<Field>» [ap, bp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (byteListAppend a b) r := by
  obtain ⟨la, rfl, sa⟩ := ha
  obtain ⟨lb, rfl, sb⟩ := hb
  obtain ⟨ext, s⟩ := concat_stream la sa sb (concat_name ▸ ob)
  exact ⟨ext, la ++ lb, ofBytes_append la lb, s⟩

/-! ## Bytes of a word -/

theorem natV_bv {b : Nat} (hb : b < 256) : natV b = bv (UInt8.ofNat b) :=
  (MultiStarkSource.Aggregate.Leaf.byteV_ofNat hb).symm

theorem proj_u64V (x : U64Bytes) :
    projectValue (u64V x) 0 = .ok (natV x.b0) ∧ projectValue (u64V x) 1 = .ok (natV x.b1) ∧
      projectValue (u64V x) 2 = .ok (natV x.b2) ∧ projectValue (u64V x) 3 = .ok (natV x.b3) ∧
      projectValue (u64V x) 4 = .ok (natV x.b4) ∧ projectValue (u64V x) 5 = .ok (natV x.b5) ∧
      projectValue (u64V x) 6 = .ok (natV x.b6) ∧ projectValue (u64V x) 7 = .ok (natV x.b7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The mirror's `u64BytesOnto` of a word of bytes. -/
theorem u64BytesOnto_ofBytes {x : U64Bytes} (hx : U64Ok x) (t : List UInt8) :
    u64BytesOnto x (ofBytes t) =
      ofBytes (UInt8.ofNat x.b0 :: UInt8.ofNat x.b1 :: UInt8.ofNat x.b2 :: UInt8.ofNat x.b3 ::
        UInt8.ofNat x.b4 :: UInt8.ofNat x.b5 :: UInt8.ofNat x.b6 :: UInt8.ofNat x.b7 :: t) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [u64BytesOnto, ofBytes, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5,
    Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7]

/-- **`StarkVerifier::b8_onto(b, tail)`** is the mirror's `u64BytesOnto`. -/
theorem b8_onto_refines {x : U64Bytes} {t : ByteList} {tp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : U64Ok x) (ht : RepBytes h t tp)
    (ob : ObsFn W "StarkVerifier::b8_onto" [u64V x, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (u64BytesOnto x t) r := by
  obtain ⟨l, rfl, s⟩ := ht
  obtain ⟨v0, m1, v1, m2, v2, m3, v3, m4, v4, m5, v5, m6, v6, m7, v7, hr, hh, p0, hm1, p1, hm2,
    p2, hm3, p3, hm4, p4, hm5, p5, hm6, p6, hm7, p7, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::b8_onto».obs ob
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := proj_u64V x
  rw [q0] at p0; rw [q1] at p1; rw [q2] at p2; rw [q3] at p3
  rw [q4] at p4; rw [q5] at p5; rw [q6] at p6; rw [q7] at p7
  cases p0; cases p1; cases p2; cases p3; cases p4; cases p5; cases p6; cases p7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  rw [natV_bv h0, natV_bv h1, natV_bv h2, natV_bv h3, natV_bv h4, natV_bv h5, natV_bv h6,
    natV_bv h7] at *
  simp only [node_eq] at hr hh hm1 hm2 hm3 hm4 hm5 hm6 hm7
  subst hr hh hm1 hm2 hm3 hm4 hm5 hm6 hm7
  refine ⟨?_, _, (u64BytesOnto_ofBytes ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ l).symm ▸ rfl,
    stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc
      (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc s)))))))⟩
  exact (Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
    ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
      ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))))))

/-! ## Digests and caps -/

theorem load_ptr {h : Heap F} {t : Aiur.Ty} {a : Nat} {v w : SourceValue F} (hc : h[a]? = some v)
    (hl : loadValue h (.ptr t a) = .ok w) : w = v := by
  by_cases typed : v.type = t
  · simp [loadValue, hc, typed, pure, Except.pure, bind, Except.bind] at hl
    exact hl.symm
  · simp [loadValue, hc, typed] at hl

theorem proj_digestV (d : DigestBytes) :
    projectValue (digestV d) 0 = .ok (u64V d.d0) ∧ projectValue (digestV d) 1 = .ok (u64V d.d1) ∧
      projectValue (digestV d) 2 = .ok (u64V d.d2) ∧
      projectValue (digestV d) 3 = .ok (u64V d.d3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`StarkVerifier::digest_onto(d, tail)`** is the mirror's `digestBytesOnto`. -/
theorem digest_onto_refines {d : DigestBytes} {t : ByteList} {tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hd : DigestOk d) (ht : RepBytes h t tp)
    (ob : ObsFn W "StarkVerifier::digest_onto" [digestV d, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (digestBytesOnto d t) r := by
  obtain ⟨cs0, v0, w0, m0, cs1, v1, w1, m1, cs2, v2, w2, m2, cs3, v3, p0, p1, p2, p3, e3, e2, e1,
    e0, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::digest_onto».obs ob
  obtain ⟨q0, q1, q2, q3⟩ := proj_digestV d
  rw [q0] at p0; rw [q1] at p1; rw [q2] at p2; rw [q3] at p3
  cases p0; cases p1; cases p2; cases p3
  obtain ⟨h0, h1, h2, h3⟩ := hd
  obtain ⟨x3, r3⟩ := b8_onto_refines h3 ht e3
  obtain ⟨x2, r2⟩ := b8_onto_refines h2 r3 e2
  obtain ⟨x1, r1⟩ := b8_onto_refines h1 r2 e1
  obtain ⟨x0, r0⟩ := b8_onto_refines h0 r1 e0
  exact ⟨x3.trans (x2.trans (x1.trans x0)), r0⟩

theorem capNode_eq : «Lists::Node<&[[Field; 8]; 4]>» = digNodeEnum := by decide +kernel

/-- **`StarkVerifier::cap_onto(cap, tail)`** is the mirror's `capOnto`: the deployed function
accepts caps of at most one digest and pushes that digest's bytes. -/
theorem cap_onto_refines {cap : DigestBytesList} {t : ByteList} {cp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hc : RepDigestList h cap cp) (ht : RepBytes h t tp)
    (ob : ObsFn W "StarkVerifier::cap_onto" [cp, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (capOnto cap t) r := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::cap_onto».obs ob with
    ⟨ld, hr, hh, -⟩ | ⟨xd, xr, cs1, ve, ld, ldr, ldd, ev, -⟩
  · rw [capNode_eq] at ld
    have e := repList_nil_inv hc ld
    cases cap with
    | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
    | cons d rest => simp [Refine.ProofDes.digestsL] at e
  · rw [capNode_eq] at ld ldr
    obtain ⟨d, ds, he, ⟨hd, t', a, rfl, ha⟩, -⟩ := repList_cons_inv hc ld
    obtain rfl := load_ptr ha ldd
    cases cap with
    | nil => simp [Refine.ProofDes.digestsL] at he
    | cons d' rest =>
      simp only [Refine.ProofDes.digestsL, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact digest_onto_refines hd ht ev

/-! ## Word lists -/

theorem u64Node_eq : «Lists::Node<[Field; 8]>» = u64NodeEnum := by decide +kernel

/-- **`StarkVerifier::limbs_onto(ls, tail)`** is the mirror's `u64ListOnto`. -/
theorem limbs_onto_refines : ∀ (xs : U64List) {t : ByteList} {lp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepU64List h xs lp → RepBytes h t tp →
    ObsFn W "StarkVerifier::limbs_onto" [lp, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (u64ListOnto xs t) r
  | xs, t, lp, tp, r, h, h', cs, hl, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::limbs_onto».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨xl, xr, cs1, v, m, cs2, ld, evr, evb, -⟩
    · rw [u64Node_eq] at ld
      have e := repList_nil_inv hl ld
      cases xs with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [U64List.toL] at e
    · rw [u64Node_eq] at ld
      obtain ⟨x, xs', he, ⟨rfl, hx⟩, hrest⟩ := repList_cons_inv hl ld
      cases xs with
      | nil => simp [U64List.toL] at he
      | cons x' rest =>
        simp only [U64List.toL, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨ext1, r1⟩ := limbs_onto_refines rest hrest ht evr
        obtain ⟨ext2, r2⟩ := b8_onto_refines hx r1 evb
        exact ⟨ext1.trans ext2, r2⟩

/-! ## The seed tag -/

theorem field_lit_bv (n : Nat) (hn : n < 256) :
    (Value.field (n : F) : SourceValue F) = bv (UInt8.ofNat n) :=
  natV_bv hn

/-- **`StarkVerifier::seed_tag_onto(tail)`** is the mirror's `v6SeedTagOnto`. -/
theorem seed_tag_onto_refines {t : ByteList} {tp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ht : RepBytes h t tp)
    (ob : ObsFn W "StarkVerifier::seed_tag_onto" [tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (v6SeedTagOnto t) r := by
  obtain ⟨l, rfl, s⟩ := ht
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, hr, hh, e1, e2, e3, e4, e5, e6,
    e7, e8, e9, e10, e11, e12, e13, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::seed_tag_onto».obs ob
  simp only [node_eq] at hr hh e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  subst hr hh e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  have hb : ∀ b : UInt8, (Value.field (b.toNat : F) : SourceValue F) = bv b := fun _ => rfl
  have tag : v6SeedTagOnto (ofBytes l) =
      ofBytes ([109, 117, 108, 116, 105, 45, 115, 116, 97, 114, 107, 47, 118, 54] ++ l) := by
    simp [v6SeedTagOnto, ofBytes]
  refine ⟨?_, _, tag, ?_⟩
  · exact (Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
      ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
      ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
      ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
      ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))))))))))))
  · have s14 := stream_cons_snoc (x := 109) (stream_cons_snoc (x := 117) (stream_cons_snoc (x := 108)
      (stream_cons_snoc (x := 116) (stream_cons_snoc (x := 105) (stream_cons_snoc (x := 45)
      (stream_cons_snoc (x := 115) (stream_cons_snoc (x := 116) (stream_cons_snoc (x := 97)
      (stream_cons_snoc (x := 114) (stream_cons_snoc (x := 107) (stream_cons_snoc (x := 47)
      (stream_cons_snoc (x := 118) (stream_cons_snoc (x := 54) s)))))))))))))
    exact s14

end Refine.StarkVerifier
