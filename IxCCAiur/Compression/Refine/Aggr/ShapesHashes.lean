import IxCCAiur.Compression.Refine.Aggr.ShapesPreimage
import IxCCAiur.Compression.Refine.Aggr.ShapesDiff
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1

/-! # Canonical Merkle roots of address sets (`Refine.Aggregation`)

The deployed canonical root of a sorted address list hashes every leaf as
`BLAKE3(0x00 ‖ addr)` (`aggr_leaf_hash`), then pairs adjacent nodes as
`BLAKE3(0x01 ‖ left ‖ right)` (`aggr_node_hash`, an odd last node paired with the zero address)
until one node is left. Against the mirror:

* `put_address_refines`: `aggr_put_address` pushes the 32 bytes of an address onto a stream;
* `leaf_hash_refines`, `node_hash_refines`: `aggrLeafHash`, `aggrNodeHash`;
* `leaf_hashes_refines`, `pair_hashes_refines`: `aggrLeafHashes`, `aggrPairHashes`;
* `reduce_hashes_refines`: `aggrReduceHashesFuel` at every fuel at least the list length;
* `canonical_root_refines`: `aggrCanonicalRoot`;
* `assert_strict_sorted_refines`: `aggrAssertStrictSorted`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV stream_cons_snoc stream_nil_snoc)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open WireBridge (ofBytes)

/-- The 32 bytes of an address, in order. -/
def addrBytes (a : Address) : List UInt8 := [a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15], a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23], a[24], a[25], a[26], a[27], a[28], a[29], a[30], a[31]]

theorem addrBytes_length (a : Address) : (addrBytes a).length = 32 := rfl

/-- The mirror lays out an address as its 32 bytes. -/
theorem digestBytesOnto_addrDB (a : Address) (l : List UInt8) :
    digestBytesOnto (addrDB a) (ofBytes l) = ofBytes (addrBytes a ++ l) := rfl

private theorem stream_cons_step {h h1 : Heap F} {l : List UInt8} {b : UInt8} {s : SourceValue F}
    (hs : Stream h l s)
    (hm : h1 = h ++ [.construct Names.«Lists::Node<Field>» "Cons" [byteV b, s]]) :
    Heap.Extends h h1 ∧ Stream h1 (b :: l) (.ptr (.enum Names.«Lists::Node<Field>») h.length) := by
  subst hm
  exact ⟨Heap.Extends.snoc _ _, stream_cons_snoc hs⟩

/-- **`Aggregation::aggr_put_address(addr, rest)`** pushes the 32 bytes of `addr` onto the stream
`rest`, in an extension of the heap. -/
theorem put_address_refines {a : Address} {l : List UInt8} {x s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ha : Aiur.Library.Bytes.RepAddressRef addrTy h a x) (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_put_address" [x, s] h r h' cs) :
    Heap.Extends h h' ∧ Stream h' (addrBytes a ++ l) r := by
  obtain ⟨v, m1, b31, m2, b30, m3, b29, m4, b28, m5, b27, m6, b26, m7, b25, m8, b24, m9, b23, m10, b22, m11, b21, m12, b20, m13, b19, m14, b18, m15, b17, m16, b16, m17, b15, m18, b14, m19, b13, m20, b12, m21, b11, m22, b10, m23, b9, m24, b8, m25, b7, m26, b6, m27, b5, m28, b4, m29, b3, m30, b2, m31, b1, b0, ld, hm1, p31, hm2, p30, hm3, p29, hm4, p28, hm5, p27, hm6, p26, hm7, p25, hm8, p24, hm9, p23, hm10, p22, hm11, p21, hm12, p20, hm13, p19, hm14, p18, hm15, p17, hm16, p16, hm17, p15, hm18, p14, hm19, p13, hm20, p12, hm21, p11, hm22, p10, hm23, p9, hm24, p8, hm25, p7, hm26, p6, hm27, p5, hm28, p4, hm29, p3, hm30, p2, hm31, p1, hr, hh, p0, -⟩ := «Aggregation::aggr_put_address».obs ob
  obtain rfl := IxVM.Refinement.Lib.load_addr ha _ ld
  simp (config := { maxSteps := 4000000 }) only [projectValue, IxVM.Refinement.Lib.addrCell,
    List.getElem?_cons_succ, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
  subst p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
  obtain ⟨e1, s1⟩ := stream_cons_step hs hm1
  obtain ⟨e2, s2⟩ := stream_cons_step s1 hm2
  obtain ⟨e3, s3⟩ := stream_cons_step s2 hm3
  obtain ⟨e4, s4⟩ := stream_cons_step s3 hm4
  obtain ⟨e5, s5⟩ := stream_cons_step s4 hm5
  obtain ⟨e6, s6⟩ := stream_cons_step s5 hm6
  obtain ⟨e7, s7⟩ := stream_cons_step s6 hm7
  obtain ⟨e8, s8⟩ := stream_cons_step s7 hm8
  obtain ⟨e9, s9⟩ := stream_cons_step s8 hm9
  obtain ⟨e10, s10⟩ := stream_cons_step s9 hm10
  obtain ⟨e11, s11⟩ := stream_cons_step s10 hm11
  obtain ⟨e12, s12⟩ := stream_cons_step s11 hm12
  obtain ⟨e13, s13⟩ := stream_cons_step s12 hm13
  obtain ⟨e14, s14⟩ := stream_cons_step s13 hm14
  obtain ⟨e15, s15⟩ := stream_cons_step s14 hm15
  obtain ⟨e16, s16⟩ := stream_cons_step s15 hm16
  obtain ⟨e17, s17⟩ := stream_cons_step s16 hm17
  obtain ⟨e18, s18⟩ := stream_cons_step s17 hm18
  obtain ⟨e19, s19⟩ := stream_cons_step s18 hm19
  obtain ⟨e20, s20⟩ := stream_cons_step s19 hm20
  obtain ⟨e21, s21⟩ := stream_cons_step s20 hm21
  obtain ⟨e22, s22⟩ := stream_cons_step s21 hm22
  obtain ⟨e23, s23⟩ := stream_cons_step s22 hm23
  obtain ⟨e24, s24⟩ := stream_cons_step s23 hm24
  obtain ⟨e25, s25⟩ := stream_cons_step s24 hm25
  obtain ⟨e26, s26⟩ := stream_cons_step s25 hm26
  obtain ⟨e27, s27⟩ := stream_cons_step s26 hm27
  obtain ⟨e28, s28⟩ := stream_cons_step s27 hm28
  obtain ⟨e29, s29⟩ := stream_cons_step s28 hm29
  obtain ⟨e30, s30⟩ := stream_cons_step s29 hm30
  obtain ⟨e31, s31⟩ := stream_cons_step s30 hm31
  obtain ⟨e32, s32⟩ := stream_cons_step s31 hh
  subst hr
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans
    (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans
    (e17.trans (e18.trans (e19.trans (e20.trans (e21.trans (e22.trans (e23.trans (e24.trans
    (e25.trans (e26.trans (e27.trans (e28.trans (e29.trans (e30.trans (e31.trans e32)))))))))))))))))))))))))))))),
    s32⟩

/-- The bytes `BLAKE3` hashes for a leaf and a node. -/
theorem leafBytes_eq (a : Address) :
    (ByteList.cons 0 (digestBytesOnto (addrDB a) .nil) : ByteList) =
      ofBytes (0 :: addrBytes a ++ []) := rfl

theorem nodeBytes_eq (a b : Address) :
    (ByteList.cons 1 (digestBytesOnto (addrDB a) (digestBytesOnto (addrDB b) .nil)) : ByteList) =
      ofBytes (1 :: addrBytes a ++ (addrBytes b ++ [])) := rfl

theorem field_zero_byteV : (Value.field 0 : SourceValue F) = byteV 0 := by simp [byteV]

theorem field_one_byteV : (Value.field 1 : SourceValue F) = byteV 1 := by simp [byteV]

/-- **`Aggregation::aggr_leaf_hash`** is `aggrLeafHash`, in an extension of the heap. -/
theorem leaf_hash_refines {d : DigestBytes} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr h d x)
    (ob : ObsFn W "Aggregation::aggr_leaf_hash" [x] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr h' (aggrLeafHash d) r := by
  obtain ⟨v, m1, cs1, m2, cs2, m3, hm2, pa, hm3, bta, -⟩ := «Aggregation::aggr_leaf_hash».obs ob
  obtain ⟨a, rfl, ha⟩ := hx
  subst hm2
  obtain ⟨e1, hs1⟩ := put_address_refines
    (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy (Heap.Extends.snoc _ _) ha)
    (stream_nil_snoc h) pa
  rw [field_zero_byteV] at hm3
  subst hm3
  obtain ⟨e2, hr⟩ := bytes_to_addr_refines (stream_cons_snoc hs1) (by simp [addrBytes]) bta.erase
  refine ⟨(Heap.Extends.snoc _ _).trans (e1.trans ((Heap.Extends.snoc _ _).trans e2)), ?_⟩
  rw [aggrLeafHash, leafBytes_eq]
  exact hr

/-- The zero address is the mirror's `dummyDigestBytes`. -/
theorem addrDB_zero : addrDB (Vector.replicate 32 0) = dummyDigestBytes := rfl

/-- **`Aggregation::aggr_node_hash`** is `aggrNodeHash`, in an extension of the heap. -/
theorem node_hash_refines {d e : DigestBytes} {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr h d x) (hy : RepAddr h e y)
    (ob : ObsFn W "Aggregation::aggr_node_hash" [x, y] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr h' (aggrNodeHash d e) r := by
  obtain ⟨v, m1, cs1, w, m2, cs2, m3, cs3, m4, hm3, pr, pl, hm4, bta, -⟩ :=
    «Aggregation::aggr_node_hash».obs ob
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  subst hm3
  obtain ⟨e1, hs1⟩ := put_address_refines
    (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy (Heap.Extends.snoc _ _) hb)
    (stream_nil_snoc h) pr
  obtain ⟨e2, hs2⟩ := put_address_refines
    (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy ((Heap.Extends.snoc _ _).trans e1) ha)
    hs1 pl
  rw [field_one_byteV] at hm4
  subst hm4
  obtain ⟨e3, hr⟩ := bytes_to_addr_refines (stream_cons_snoc hs2) (by simp [addrBytes]) bta.erase
  refine ⟨(Heap.Extends.snoc _ _).trans (e1.trans (e2.trans ((Heap.Extends.snoc _ _).trans e3))),
    ?_⟩
  rw [aggrNodeHash, nodeBytes_eq]
  exact hr


theorem repAL_mono {h₁ h₂ : Heap F} {L : List DigestBytes} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepAL h₁ L v) : RepAL h₂ L v :=
  Aiur.Library.List.repList_heapMono₂ addrNodeEnum repAddr_mono ext r

theorem repAL_nil_load {h : Heap F} {p v : SourceValue F} (rep : RepAL h [] p)
    (hl : loadValue h p = .ok v) : v = .construct addrNodeEnum "Nil" [] := by
  cases rep with
  | nil cell =>
    rw [IxVM.Refinement.Lib.load_enum_cell cell] at hl
    injection hl with hv
    exact hv.symm

theorem repAL_store_cons {h : Heap F} {d : DigestBytes} {D : List DigestBytes}
    {v p : SourceValue F} (hd : RepAddr h d v) (hD : RepAL h D p) :
    RepAL (h ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [v, p]]) (d :: D)
      (.ptr (.enum Names.«Lists::Node<&[Field; 32]>») h.length) := by
  rw [addrNode_eq]
  exact IxVM.Refinement.Lib.rep_store_cons repAddr_mono hd hD

theorem repAL_store_nil (h : Heap F) :
    RepAL (h ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []]) []
      (.ptr (.enum Names.«Lists::Node<&[Field; 32]>») h.length) := by
  rw [addrNode_eq]
  exact IxVM.Refinement.Lib.rep_store_nil h

/-- **`Aggregation::aggr_leaf_hashes`** is `aggrLeafHashes`, in an extension of the heap. -/
theorem leaf_hashes_refines : ∀ (L : List DigestBytes) {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepAL h L x →
    ObsFn W "Aggregation::aggr_leaf_hashes" [x] h r h' cs →
    Heap.Extends h h' ∧ RepAL h' (aggrLeafHashes (ofL L)).toL r := by
  intro L
  induction L with
  | nil =>
    intro x r h h' cs hx ob
    rcases «Aggregation::aggr_leaf_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, v1, v2, m1, cs1, m2, cs2, ld, -⟩
    · exact ⟨Heap.Extends.snoc _ _, by simpa [aggrLeafHashes, ofL] using repAL_store_nil h⟩
    · obtain ⟨_, _, he, -, -⟩ := repAL_cons hx ld
      cases he
  | cons d D ih =>
    intro x r h h' cs hx ob
    rcases «Aggregation::aggr_leaf_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, v1, v2, m1, cs1, m2, cs2, ld, rfl, rfl, lh, rec, -⟩
    · cases repAL_nil hx ld
    · obtain ⟨d', D', he, hd, hD⟩ := repAL_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨e1, h1⟩ := leaf_hash_refines hd lh
      obtain ⟨e2, h2⟩ := ih (repAL_mono e1 hD) rec
      refine ⟨e1.trans (e2.trans (Heap.Extends.snoc _ _)), ?_⟩
      simp only [ofL, aggrLeafHashes, toL_cons]
      exact repAL_store_cons (h1.mono e2) h2

theorem leafHashes_length : ∀ L : List DigestBytes,
    (aggrLeafHashes (ofL L)).toL.length = L.length
  | [] => by simp [aggrLeafHashes, ofL]
  | _ :: L => by simp [aggrLeafHashes, ofL, leafHashes_length L]

theorem pairHashes_length : ∀ L : List DigestBytes,
    (aggrPairHashes (ofL L)).toL.length = (L.length + 1) / 2
  | [] => by simp [aggrPairHashes, ofL]
  | [_] => by simp [aggrPairHashes, ofL]
  | _ :: _ :: L => by
    simp only [ofL, aggrPairHashes, toL_cons, List.length_cons]
    rw [pairHashes_length L]
    omega

/-- The zero address the deployed pairing uses for an odd last node. -/
theorem repAddr_zero (h : Heap F) :
    RepAddr (h ++ [.tuple (List.replicate 32 (.field 0))]) dummyDigestBytes
      (.ptr (.tuple (List.map Value.type (List.replicate 32 (Value.field (0 : F) : SourceValue F)))) h.length) := by
  refine ⟨Vector.replicate 32 0, addrDB_zero.symm, h.length, _, ?_, List.getElem?_concat_length, ?_⟩
  · simp [addrTy, Value.type]
  · simp [Aiur.Library.Bytes.RepAddress]

/-- **`Aggregation::aggr_pair_hashes`** is `aggrPairHashes`, in an extension of the heap. -/
theorem pair_hashes_refines : ∀ (n : Nat) (L : List DigestBytes) {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, L.length ≤ n → RepAL h L x →
    ObsFn W "Aggregation::aggr_pair_hashes" [x] h r h' cs →
    Heap.Extends h h' ∧ RepAL h' (aggrPairHashes (ofL L)).toL r := by
  intro n
  induction n with
  | zero =>
    intro L x r h h' cs hn hx ob
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    rcases «Aggregation::aggr_pair_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m1, v, m2, cs1, m3, ld, -⟩ |
      ⟨a, ar, b, br, v1, v2, m1, cs1, m2, cs2, ld, -⟩
    · exact ⟨Heap.Extends.snoc _ _, by simpa [aggrPairHashes, ofL] using repAL_store_nil h⟩
    all_goals
      obtain ⟨_, _, he, -, -⟩ := repAL_cons hx ld
      cases he
  | succ n ih =>
    intro L x r h h' cs hn hx ob
    rcases «Aggregation::aggr_pair_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m1, v, m2, cs1, m3, ld, lr, hm1, rfl, rfl, nh, hm3, -⟩ |
      ⟨a, ar, b, br, v1, v2, m1, cs1, m2, cs2, ld, lr, rfl, rfl, nh, rec, -⟩
    · obtain rfl := repAL_nil hx ld
      exact ⟨Heap.Extends.snoc _ _, by simpa [aggrPairHashes, ofL] using repAL_store_nil h⟩
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx ld
      obtain rfl := repAL_nil hD lr
      subst hm1 hm3
      obtain ⟨e1, h1⟩ := node_hash_refines (hd.mono (Heap.Extends.snoc _ _)) (repAddr_zero h) nh
      refine ⟨(Heap.Extends.snoc _ _).trans (e1.trans ((Heap.Extends.snoc _ _).trans
        (Heap.Extends.snoc _ _))), ?_⟩
      simp only [ofL, aggrPairHashes, toL_cons, toL_nil]
      exact repAL_store_cons (h1.mono (Heap.Extends.snoc _ _)) (repAL_store_nil _)
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx ld
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hD lr
      obtain ⟨e1, h1⟩ := node_hash_refines hd hg nh
      obtain ⟨e2, h2⟩ := ih G (by simp at hn; omega) (repAL_mono e1 hG) rec
      refine ⟨e1.trans (e2.trans (Heap.Extends.snoc _ _)), ?_⟩
      simp only [ofL, aggrPairHashes, toL_cons]
      exact repAL_store_cons (h1.mono e2) h2

private theorem aggrReduceHashesFuel_singleton (n : Nat) (a : DigestBytes) :
    aggrReduceHashesFuel (n + 1) (.cons a .nil) = a := by
  conv_lhs => unfold aggrReduceHashesFuel

private theorem aggrReduceHashesFuel_cons_cons (n : Nat) (a b : DigestBytes) (t : DigestBytesList) :
    aggrReduceHashesFuel (n + 1) (.cons a (.cons b t)) =
      aggrReduceHashesFuel n (aggrPairHashes (.cons a (.cons b t))) := by
  conv_lhs => unfold aggrReduceHashesFuel

/-- **`Aggregation::aggr_reduce_hashes`** on a non-empty list is `aggrReduceHashesFuel` at every
fuel at least the list length, in an extension of the heap. -/
theorem reduce_hashes_refines : ∀ (n : Nat) (L : List DigestBytes) {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, L ≠ [] → L.length ≤ n → RepAL h L x →
    ObsFn W "Aggregation::aggr_reduce_hashes" [x] h r h' cs →
    Heap.Extends h h' ∧ RepAddr h' (aggrReduceHashesFuel n (ofL L)) r := by
  intro n
  induction n with
  | zero =>
    intro L x r h h' cs hne hn
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro L x r h h' cs hne hn hx ob
    rcases «Aggregation::aggr_reduce_hashes».obs ob with
      ⟨root, rest, ld, lr, rfl, rfl, -⟩ | ⟨root, rest, v, cs1, w, m, cs2, ld, lr, hnil, ph, rec, -⟩
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx ld
      obtain rfl := repAL_nil hD lr
      refine ⟨Heap.Extends.refl _, ?_⟩
      rw [ofL, ofL, aggrReduceHashesFuel_singleton]
      exact hd
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx ld
      cases D with
      | nil =>
        have hv := repAL_nil_load hD lr
        rw [← addrNode_eq] at hv
        exact absurd hv (hnil [] rfl)
      | cons g G =>
        have hlen := pairHashes_length (d :: g :: G)
        obtain ⟨e1, h1⟩ := pair_hashes_refines _ (d :: g :: G) le_rfl hx ph
        have hP : (aggrPairHashes (ofL (d :: g :: G))).toL ≠ [] := by
          simp [ofL, aggrPairHashes]
        obtain ⟨e2, h2⟩ := ih _ hP (by simp at hn hlen ⊢; omega) h1 rec
        refine ⟨e1.trans e2, ?_⟩
        simp only [ofL_toL] at h2
        rw [ofL, ofL, aggrReduceHashesFuel_cons_cons]
        exact h2

/-- **`Aggregation::aggr_canonical_root`** on a non-empty list is `aggrCanonicalRoot`, in an
extension of the heap. -/
theorem canonical_root_refines {L : List DigestBytes} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hne : L ≠ []) (hx : RepAL h L x)
    (ob : ObsFn W "Aggregation::aggr_canonical_root" [x] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr h' (aggrCanonicalRoot (ofL L)) r := by
  obtain ⟨cs1, v, m, cs2, lh, rd, -⟩ := «Aggregation::aggr_canonical_root».obs ob
  obtain ⟨e1, h1⟩ := leaf_hashes_refines L hx lh
  have hlen := leafHashes_length L
  have hP : (aggrLeafHashes (ofL L)).toL ≠ [] := by
    intro e; rw [e] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  obtain ⟨e2, h2⟩ := reduce_hashes_refines (L.length + 1) _ hP (by omega) h1 rd
  refine ⟨e1.trans e2, ?_⟩
  simp only [ofL_toL] at h2
  rw [aggrCanonicalRoot, listLen_ofL]
  exact h2

/-- **`Aggregation::aggr_assert_strict_sorted`** is `aggrAssertStrictSorted`; no allocation. -/
theorem assert_strict_sorted_refines : ∀ (L : List DigestBytes) {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepAL h L x →
    ObsFn W "Aggregation::aggr_assert_strict_sorted" [x] h r h' cs →
    aggrAssertStrictSorted (ofL L) = 1 ∧ h' = h := by
  intro L
  induction L with
  | nil =>
    intro x r h h' cs hx ob
    exact ⟨by simp [aggrAssertStrictSorted, ofL], (by
      rcases «Aggregation::aggr_assert_strict_sorted».obs ob with
        ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, ld, -⟩ | ⟨a, ar, b, w, v, m, cs1, cs2, ld, -⟩
      · rfl
      all_goals
        obtain ⟨_, _, he, -, -⟩ := repAL_cons hx ld
        cases he)⟩
  | cons d D ih =>
    intro x r h h' cs hx ob
    rcases «Aggregation::aggr_assert_strict_sorted».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, ld, lr, rfl, rfl, -⟩ |
      ⟨a, ar, b, w, v, m, cs1, cs2, ld, lr, eo, hv, rec, -⟩
    · cases repAL_nil hx ld
    · obtain ⟨d', D', he, -, hD⟩ := repAL_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain rfl := repAL_nil hD lr
      exact ⟨by simp [aggrAssertStrictSorted, ofL], rfl⟩
    · obtain ⟨d', D', he, hd, hD⟩ := repAL_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hD lr
      subst hv
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order_eq_zero ho.symm
      obtain ⟨hrec, rfl⟩ := ih hD rec
      refine ⟨?_, rfl⟩
      unfold aggrAssertStrictSorted
      simp only [ofL, hord]
      exact hrec

end Refine.Aggregation
