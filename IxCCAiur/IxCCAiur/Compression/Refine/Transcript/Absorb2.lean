import IxCCAiur.Compression.Refine.Transcript.Absorb
import IxCCAiur.Compression.Refine.Transcript.Gl

/-! # Absorbing field elements and appending (`Refine.StarkVerifier`)

The deployed verifier absorbs a field element through `Goldilocks::gl_to_bytes`, the eight
bytes of its canonical value; the mirror writes counts with `u64BytesOfU32` and extension
coordinates with `u64BytesOfNat`. The two agree on counts below `2^32` and on canonical
coordinates.

* `count_onto_refines`: `StarkVerifier::count_onto(n, tail)` is `countOnto`, for `n < 2^32`.
* `accs_onto_refines`: `StarkVerifier::accs_onto(accs, tail)` is `accsOnto`.
* `snoc_b8_refines`, `snoc_cap_refines`: appending a word (a cap's digest) is `snocU64`
  (`snocCap`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open MultiStarkSource.Aggregate.Leaf (Stream stream_nil_snoc)
open MultiStarkSource.Aggregate.Sample (node_eq)
open Refine.Goldilocks (gl_to_bytes_refines u64Ok_u64BytesOfNat)

theorem val_natCast_canon {n : Nat} (hn : Canon n) : ((n : F)).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

theorem u64BytesOfNat_u32 {n : Nat} (hn : n < 2 ^ 32) : u64BytesOfNat n = u64BytesOfU32 n := by
  unfold u64BytesOfNat u64BytesOfU32
  dsimp only
  simp only [StarkWire.byteOf_eq]
  congr 1 <;> omega

/-- **`StarkVerifier::count_onto(n, tail)`** is the mirror's `countOnto` for counts below
`2^32`. -/
theorem count_onto_refines {n : Nat} {t : ByteList} {tp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hn : n < 2 ^ 32) (ht : RepBytes h t tp)
    (ob : ObsFn W "StarkVerifier::count_onto" [natV n, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (countOnto n t) r := by
  obtain ⟨cs1, vb, m, cs2, eg, eb, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::count_onto».obs ob
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_refines eg.erase
  have hc : Canon n := by show _ < 18446744069414584321; omega
  rw [val_natCast_canon hc] at eb
  rw [countOnto, ← u64BytesOfNat_u32 hn]
  exact b8_onto_refines (u64Ok_u64BytesOfNat n) ht eb

theorem extNode_eq : «Lists::Node<[Field; 3]>» = extNodeEnum := by decide +kernel

/-- **`StarkVerifier::accs_onto(accs, tail)`** is the mirror's `accsOnto`. -/
theorem accs_onto_refines : ∀ (es : ExtGlList) {t : ByteList} {ap tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepExtList h es ap → RepBytes h t tp →
    ObsFn W "StarkVerifier::accs_onto" [ap, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (accsOnto es t) r
  | es, t, ap, tp, r, h, h', cs, he, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::accs_onto».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨xe, xr, csA, b0, vA, m1, csB, c0, mA, csC, b1, vB, m2, csD, c1, mB, csE, b2, acc, m3,
        csF, c2, m4, csG, ld, p0, g0, p1, g1, p2, g2, evr, e2, e1, e0, -⟩
    · rw [extNode_eq] at ld
      have e := repList_nil_inv he ld
      cases es with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [Refine.ProofDes.extsL] at e
    · rw [extNode_eq] at ld
      obtain ⟨x, xs', hx, ⟨rfl, k0, k1, k2⟩, hrest⟩ := repList_cons_inv he ld
      cases es with
      | nil => simp [Refine.ProofDes.extsL] at hx
      | cons x' rest =>
        simp only [Refine.ProofDes.extsL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        cases p0; cases p1; cases p2
        obtain ⟨rfl, rfl⟩ := gl_to_bytes_refines g0.erase
        obtain ⟨rfl, rfl⟩ := gl_to_bytes_refines g1.erase
        obtain ⟨rfl, rfl⟩ := gl_to_bytes_refines g2.erase
        rw [val_natCast_canon k0] at e0
        rw [val_natCast_canon k1] at e1
        rw [val_natCast_canon k2] at e2
        obtain ⟨x3, r3⟩ := accs_onto_refines rest hrest ht evr
        obtain ⟨x2, r2⟩ := b8_onto_refines (u64Ok_u64BytesOfNat _) r3 e2
        obtain ⟨x1, r1⟩ := b8_onto_refines (u64Ok_u64BytesOfNat _) r2 e1
        obtain ⟨x0, r0⟩ := b8_onto_refines (u64Ok_u64BytesOfNat _) r1 e0
        exact ⟨x3.trans (x2.trans (x1.trans x0)), r0⟩

theorem repBytes_nil_snoc (h : Heap F) :
    RepBytes (h ++ [.construct «Lists::Node<Field>» "Nil" []]) .nil
      (.ptr (.enum «Lists::Node<Field>») h.length) :=
  ⟨[], rfl, stream_nil_snoc h⟩

/-- **`StarkVerifier::snoc_b8(input, b)`** is the mirror's `snocU64`. -/
theorem snoc_b8_refines {w : U64Bytes} {inp : ByteList} {ip r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hw : U64Ok w) (hi : RepBytes h inp ip)
    (ob : ObsFn W "StarkVerifier::snoc_b8" [ip, u64V w] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (snocU64 inp w) r := by
  obtain ⟨cs1, v, m, cs2, ma, hma, eb, ec, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::snoc_b8».obs ob
  subst hma
  obtain ⟨x1, r1⟩ := b8_onto_refines hw (repBytes_nil_snoc h) eb
  have x0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨x2, r2⟩ := concat_refines ((hi.mono x0).mono x1) r1 ec
  exact ⟨x0.trans (x1.trans x2), r2⟩

/-- **`StarkVerifier::snoc_cap(input, cap)`** is the mirror's `snocCap`: the deployed function
accepts caps of exactly one digest and appends its bytes. -/
theorem snoc_cap_refines {cap : DigestBytesList} {inp : ByteList} {ip cp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hc : RepDigestList h cap cp) (hi : RepBytes h inp ip)
    (ob : ObsFn W "StarkVerifier::snoc_cap" [ip, cp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (snocCap inp cap) r := by
  obtain ⟨xd, xr, cs1, v, m, cs2, vd, ma, ld, ldr, ldd, hma, ed, ec, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::snoc_cap».obs ob
  rw [capNode_eq] at ld ldr
  obtain ⟨d, ds, he, ⟨hd, t', a, rfl, ha⟩, -⟩ := repList_cons_inv hc ld
  obtain rfl := load_ptr ha ldd
  subst hma
  have x0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨x1, r1⟩ := digest_onto_refines hd (repBytes_nil_snoc h) ed
  obtain ⟨x2, r2⟩ := concat_refines ((hi.mono x0).mono x1) r1 ec
  cases cap with
  | nil => simp [Refine.ProofDes.digestsL] at he
  | cons d' rest =>
    simp only [Refine.ProofDes.digestsL, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨x0.trans (x1.trans x2), r2⟩

end Refine.StarkVerifier
