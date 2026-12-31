import IxCCAiur.Compression.Refine.Aggr.ShapesPreimage
import IxCCAiur.Compression.Refine.Aggr.ShapesDiff
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1

/-! # Canonical 64-byte `B2M16` Merkle roots of address sets (`Refine.Aggregation`)

The deployed canonical root of a sorted 64-byte `B2M16` address list hashes every leaf as
`B2M16(0x00 ‖ addr)` (`aggr_leaf_hash`, 65 bytes), then pairs adjacent nodes as
`B2M16(0x01 ‖ left ‖ right)` (`aggr_node_hash`, 129 bytes; an odd last node paired with the
64-byte zero address `zeroAddr64`) until one node is left. Against the 64-byte pure mirrors:

* `put_32_refines`, `put_address_refines`: `aggr_put_32` and `aggr_put_address` push 32 / 64
  bytes onto a stream;
* `leaf_hash_refines`, `node_hash_refines`: `aggrLeafHash64`, `aggrNodeHash64`;
* `leaf_hashes_refines`, `pair_hashes_refines`: `aggrLeafHashes64`, `aggrPairHashes64`;
* `reduce_hashes_refines`: `aggrReduceHashes64Fuel` at every fuel at least the list length;
* `canonical_root_refines`: `aggrCanonicalRoot64`;
* `assert_strict_sorted_refines`: `aggrAssertStrictSorted64` (`StrictSorted64`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV stream_cons_snoc stream_nil_snoc)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 repAddr64_mono addr64Ty addr64V zeroAddr64
  projectValue_addr64V b2m16Addr bytes_to_addr_b2m16_refines)
open IxVM.Refinement.Ingress (ok_inj)

/-! ## Pure 64-byte `B2M16` Merkle hash and sorting mirrors -/

/-- 65-byte leaf preimage bytes `0x00 ‖ a` hashed by `aggrLeafHash64`. -/
def aggrLeafBytes64 (a : Addr64) : List UInt8 :=
  0 :: a.toList

/-- 129-byte internal-node preimage bytes `0x01 ‖ l ‖ r` hashed by `aggrNodeHash64`. -/
def aggrNodeBytes64 (l r : Addr64) : List UInt8 :=
  1 :: (l.toList ++ r.toList)

/-- 65-byte `ByteArray` leaf preimage `0x00 ‖ a`. -/
def aggrLeafPreimage64 (a : Addr64) : ByteArray :=
  ⟨(aggrLeafBytes64 a).toArray⟩

/-- 129-byte `ByteArray` internal-node preimage `0x01 ‖ l ‖ r`. -/
def aggrNodePreimage64 (l r : Addr64) : ByteArray :=
  ⟨(aggrNodeBytes64 l r).toArray⟩

theorem aggrLeafBytes64_length (a : Addr64) : (aggrLeafBytes64 a).length = 65 := by
  simp [aggrLeafBytes64]

theorem aggrNodeBytes64_length (l r : Addr64) : (aggrNodeBytes64 l r).length = 129 := by
  simp [aggrNodeBytes64]

theorem aggrLeafPreimage64_size (a : Addr64) : (aggrLeafPreimage64 a).size = 65 := by
  simp [aggrLeafPreimage64, ByteArray.size, aggrLeafBytes64]

theorem aggrNodePreimage64_size (l r : Addr64) : (aggrNodePreimage64 l r).size = 129 := by
  simp [aggrNodePreimage64, ByteArray.size, aggrNodeBytes64]

/-- Canonical 64-byte `B2M16` Merkle leaf hash `B2M16(0x00 ‖ addr)`. -/
def aggrLeafHash64 (a : Addr64) : Addr64 :=
  b2m16Addr (aggrLeafBytes64 a)

/-- Canonical 64-byte `B2M16` Merkle node hash `B2M16(0x01 ‖ left ‖ right)`. -/
def aggrNodeHash64 (l r : Addr64) : Addr64 :=
  b2m16Addr (aggrNodeBytes64 l r)

/-- Hash every leaf address with prefix `0x00` (`Aggregation::aggr_leaf_hashes`). -/
def aggrLeafHashes64 : List Addr64 → List Addr64
  | [] => []
  | a :: rest => aggrLeafHash64 a :: aggrLeafHashes64 rest

/-- Pair adjacent 64-byte Merkle hashes, padding a trailing odd node with `zeroAddr64`
(`Aggregation::aggr_pair_hashes`). -/
def aggrPairHashes64 : List Addr64 → List Addr64
  | [] => []
  | [l] => [aggrNodeHash64 l zeroAddr64]
  | l :: r :: tail => aggrNodeHash64 l r :: aggrPairHashes64 tail

/-- Reduce a non-empty list of 64-byte Merkle hashes to its single root
(`Aggregation::aggr_reduce_hashes`). -/
def aggrReduceHashes64Fuel : Nat → List Addr64 → Addr64
  | 0, [] => zeroAddr64
  | 0, root :: _ => root
  | _ + 1, [] => zeroAddr64
  | _ + 1, [root] => root
  | fuel + 1, a :: b :: rest => aggrReduceHashes64Fuel fuel (aggrPairHashes64 (a :: b :: rest))

/-- Canonical 64-byte Merkle root of a non-empty list of leaves
(`Aggregation::aggr_canonical_root`). -/
def aggrCanonicalRoot64 (leaves : List Addr64) : Addr64 :=
  aggrReduceHashes64Fuel (leaves.length + 1) (aggrLeafHashes64 leaves)

/-- Check strict ascending order on a list of 64-byte `B2M16` addresses
(`Aggregation::aggr_assert_strict_sorted`). -/
def aggrAssertStrictSorted64 : List Addr64 → Nat
  | [] => 1
  | [_] => 1
  | a :: b :: rest =>
    if aggrAddressOrder64 a b = 0 then aggrAssertStrictSorted64 (b :: rest) else 0

theorem aggrAssertStrictSorted64_eq_one_iff : ∀ L : List Addr64,
    aggrAssertStrictSorted64 L = 1 ↔ StrictSorted64 L
  | [] => by simp [aggrAssertStrictSorted64, StrictSorted64]
  | [_] => by simp [aggrAssertStrictSorted64, StrictSorted64]
  | a :: b :: rest => by
    unfold aggrAssertStrictSorted64
    by_cases h0 : aggrAddressOrder64 a b = 0
    · simp only [h0, ↓reduceIte, StrictSorted64]
      rw [aggrAssertStrictSorted64_eq_one_iff (b :: rest)]
      have hlt : addr64Key a < addr64Key b := (aggrAddressOrder64_spec a b).1.mp h0
      constructor
      · intro ⟨hb, hr⟩
        refine ⟨fun x hx => ?_, ⟨hb, hr⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact Nat.lt_trans hlt (hb x hx')
      · exact fun ⟨_, hb, hr⟩ => ⟨hb, hr⟩
    · simp only [h0, ↓reduceIte, StrictSorted64]
      constructor
      · intro h; cases h
      · intro ⟨ha, _⟩
        exact absurd ((aggrAddressOrder64_spec a b).1.mpr (ha b List.mem_cons_self)) h0

theorem leafHashes64_length : ∀ L : List Addr64, (aggrLeafHashes64 L).length = L.length
  | [] => rfl
  | _ :: L => by simp [aggrLeafHashes64, leafHashes64_length L]

theorem pairHashes64_length : ∀ L : List Addr64, (aggrPairHashes64 L).length = (L.length + 1) / 2
  | [] => rfl
  | [_] => by simp [aggrPairHashes64]
  | _ :: _ :: L => by
    simp only [aggrPairHashes64, List.length_cons]
    rw [pairHashes64_length L]
    omega

/-! ## Heap helpers for 64-byte address lists and byte streams -/

private theorem stream_cons_step {h h1 : Heap F} {l : List UInt8} {b : UInt8} {s : SourceValue F}
    (hs : Stream h l s)
    (hm : h1 = h ++ [.construct Names.«Lists::Node<Field>» "Cons" [byteV b, s]]) :
    Heap.Extends h h1 ∧ Stream h1 (b :: l) (.ptr (.enum Names.«Lists::Node<Field>») h.length) := by
  subst hm
  exact ⟨Heap.Extends.snoc _ _, stream_cons_snoc hs⟩

theorem field_zero_byteV : (Value.field 0 : SourceValue F) = byteV 0 := by simp [byteV]

theorem field_one_byteV : (Value.field 1 : SourceValue F) = byteV 1 := by simp [byteV]

theorem repAL64_nil_load {h : Heap F} {p v : SourceValue F} (rep : RepAL64 h [] p)
    (hl : loadValue h p = .ok v) : v = .construct addr64NodeEnum "Nil" [] := by
  cases rep with
  | nil cell =>
    rw [IxVM.Refinement.Lib.load_enum_cell cell] at hl
    injection hl with hv
    exact hv.symm

theorem repAL64_store_cons {h : Heap F} {d : Addr64} {D : List Addr64}
    {v p : SourceValue F} (hd : RepAddr64 h d v) (hD : RepAL64 h D p) :
    RepAL64 (h ++ [.construct Names.«Lists::Node<&[Field; 64]>» "Cons" [v, p]]) (d :: D)
      (.ptr (.enum Names.«Lists::Node<&[Field; 64]>») h.length) := by
  rw [addr64Node_eq]
  exact IxVM.Refinement.Lib.rep_store_cons repAddr64_mono hd hD

theorem repAL64_store_nil (h : Heap F) :
    RepAL64 (h ++ [.construct Names.«Lists::Node<&[Field; 64]>» "Nil" []]) []
      (.ptr (.enum Names.«Lists::Node<&[Field; 64]>») h.length) := by
  rw [addr64Node_eq]
  exact IxVM.Refinement.Lib.rep_store_nil h

/-- The 64-byte zero address the deployed pairing uses for an odd last node. -/
theorem repAddr64_zero (h : Heap F) :
    RepAddr64 (h ++ [.tuple (List.replicate 64 (.field 0))]) zeroAddr64
      (.ptr (.tuple (List.map Value.type (List.replicate 64 (Value.field (0 : F) : SourceValue F))))
        h.length) := by
  refine ⟨h.length, ?_, ?_⟩
  · simp [addr64Ty, Value.type]
  · rw [List.getElem?_concat_length]
    congr 1

/-! ## `aggr_put_32` and `aggr_put_address` -/

/-- **`Aggregation::aggr_put_32(bytes32, rest)`** pushes 32 bytes onto `rest`. -/
theorem put_32_refines {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8}
    {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_put_32"
      [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7,
               byteV b8, byteV b9, byteV b10, byteV b11, byteV b12, byteV b13, byteV b14, byteV b15,
               byteV b16, byteV b17, byteV b18, byteV b19, byteV b20, byteV b21, byteV b22, byteV b23,
               byteV b24, byteV b25, byteV b26, byteV b27, byteV b28, byteV b29, byteV b30, byteV b31],
       s] h r h' cs) :
    Heap.Extends h h' ∧
    Stream h' ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ l) r := by
  obtain ⟨m1, v31, m2, v30, m3, v29, m4, v28, m5, v27, m6, v26, m7, v25, m8, v24,
    m9, v23, m10, v22, m11, v21, m12, v20, m13, v19, m14, v18, m15, v17, m16, v16,
    m17, v15, m18, v14, m19, v13, m20, v12, m21, v11, m22, v10, m23, v9, m24, v8,
    m25, v7, m26, v6, m27, v5, m28, v4, m29, v3, m30, v2, m31, v1, v0,
    hm1, p31, hm2, p30, hm3, p29, hm4, p28, hm5, p27, hm6, p26, hm7, p25, hm8, p24,
    hm9, p23, hm10, p22, hm11, p21, hm12, p20, hm13, p19, hm14, p18, hm15, p17, hm16, p16,
    hm17, p15, hm18, p14, hm19, p13, hm20, p12, hm21, p11, hm22, p10, hm23, p9, hm24, p8,
    hm25, p7, hm26, p6, hm27, p5, hm28, p4, hm29, p3, hm30, p2, hm31, p1, hr, hh, p0, -⟩ :=
    «Aggregation::aggr_put_32».obs ob
  simp (config := { maxSteps := 4000000 }) only [projectValue, List.getElem?_cons_succ,
    List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
  subst p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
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

private theorem addr64_toList_eq (a : Addr64) :
    [a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
     a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15],
     a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23],
     a[24], a[25], a[26], a[27], a[28], a[29], a[30], a[31]] ++
    [a[32], a[33], a[34], a[35], a[36], a[37], a[38], a[39],
     a[40], a[41], a[42], a[43], a[44], a[45], a[46], a[47],
     a[48], a[49], a[50], a[51], a[52], a[53], a[54], a[55],
     a[56], a[57], a[58], a[59], a[60], a[61], a[62], a[63]] = a.toList := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi64 : i < 64 := by simpa using hi2
    rw [Vector.getElem_toList]
    interval_cases i <;> rfl

/-- **`Aggregation::aggr_put_address(addr, rest)`** pushes the 64 bytes of a `B2M16::Address64Ref`
onto the stream `rest`, in an extension of the heap. -/
theorem put_address_refines {a : Addr64} {l : List UInt8} {x s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (ha : RepAddr64 h a x) (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_put_address" [x, s] h r h' cs) :
    Heap.Extends h h' ∧ Stream h' (a.toList ++ l) r := by
  obtain ⟨v,
    b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47,
    b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,
    cs2, vmid, hm, cs1, ld,
    p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47,
    p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63,
    p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
    p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31,
    evHi, evLo, -⟩ := «Aggregation::aggr_put_address».obs ob
  obtain rfl := ok_inj (ha.load.symm.trans ld)
  obtain rfl := ok_inj ((projectValue_addr64V a 0 (by decide)).symm.trans p0)
  obtain rfl := ok_inj ((projectValue_addr64V a 1 (by decide)).symm.trans p1)
  obtain rfl := ok_inj ((projectValue_addr64V a 2 (by decide)).symm.trans p2)
  obtain rfl := ok_inj ((projectValue_addr64V a 3 (by decide)).symm.trans p3)
  obtain rfl := ok_inj ((projectValue_addr64V a 4 (by decide)).symm.trans p4)
  obtain rfl := ok_inj ((projectValue_addr64V a 5 (by decide)).symm.trans p5)
  obtain rfl := ok_inj ((projectValue_addr64V a 6 (by decide)).symm.trans p6)
  obtain rfl := ok_inj ((projectValue_addr64V a 7 (by decide)).symm.trans p7)
  obtain rfl := ok_inj ((projectValue_addr64V a 8 (by decide)).symm.trans p8)
  obtain rfl := ok_inj ((projectValue_addr64V a 9 (by decide)).symm.trans p9)
  obtain rfl := ok_inj ((projectValue_addr64V a 10 (by decide)).symm.trans p10)
  obtain rfl := ok_inj ((projectValue_addr64V a 11 (by decide)).symm.trans p11)
  obtain rfl := ok_inj ((projectValue_addr64V a 12 (by decide)).symm.trans p12)
  obtain rfl := ok_inj ((projectValue_addr64V a 13 (by decide)).symm.trans p13)
  obtain rfl := ok_inj ((projectValue_addr64V a 14 (by decide)).symm.trans p14)
  obtain rfl := ok_inj ((projectValue_addr64V a 15 (by decide)).symm.trans p15)
  obtain rfl := ok_inj ((projectValue_addr64V a 16 (by decide)).symm.trans p16)
  obtain rfl := ok_inj ((projectValue_addr64V a 17 (by decide)).symm.trans p17)
  obtain rfl := ok_inj ((projectValue_addr64V a 18 (by decide)).symm.trans p18)
  obtain rfl := ok_inj ((projectValue_addr64V a 19 (by decide)).symm.trans p19)
  obtain rfl := ok_inj ((projectValue_addr64V a 20 (by decide)).symm.trans p20)
  obtain rfl := ok_inj ((projectValue_addr64V a 21 (by decide)).symm.trans p21)
  obtain rfl := ok_inj ((projectValue_addr64V a 22 (by decide)).symm.trans p22)
  obtain rfl := ok_inj ((projectValue_addr64V a 23 (by decide)).symm.trans p23)
  obtain rfl := ok_inj ((projectValue_addr64V a 24 (by decide)).symm.trans p24)
  obtain rfl := ok_inj ((projectValue_addr64V a 25 (by decide)).symm.trans p25)
  obtain rfl := ok_inj ((projectValue_addr64V a 26 (by decide)).symm.trans p26)
  obtain rfl := ok_inj ((projectValue_addr64V a 27 (by decide)).symm.trans p27)
  obtain rfl := ok_inj ((projectValue_addr64V a 28 (by decide)).symm.trans p28)
  obtain rfl := ok_inj ((projectValue_addr64V a 29 (by decide)).symm.trans p29)
  obtain rfl := ok_inj ((projectValue_addr64V a 30 (by decide)).symm.trans p30)
  obtain rfl := ok_inj ((projectValue_addr64V a 31 (by decide)).symm.trans p31)
  obtain rfl := ok_inj ((projectValue_addr64V a 32 (by decide)).symm.trans p32)
  obtain rfl := ok_inj ((projectValue_addr64V a 33 (by decide)).symm.trans p33)
  obtain rfl := ok_inj ((projectValue_addr64V a 34 (by decide)).symm.trans p34)
  obtain rfl := ok_inj ((projectValue_addr64V a 35 (by decide)).symm.trans p35)
  obtain rfl := ok_inj ((projectValue_addr64V a 36 (by decide)).symm.trans p36)
  obtain rfl := ok_inj ((projectValue_addr64V a 37 (by decide)).symm.trans p37)
  obtain rfl := ok_inj ((projectValue_addr64V a 38 (by decide)).symm.trans p38)
  obtain rfl := ok_inj ((projectValue_addr64V a 39 (by decide)).symm.trans p39)
  obtain rfl := ok_inj ((projectValue_addr64V a 40 (by decide)).symm.trans p40)
  obtain rfl := ok_inj ((projectValue_addr64V a 41 (by decide)).symm.trans p41)
  obtain rfl := ok_inj ((projectValue_addr64V a 42 (by decide)).symm.trans p42)
  obtain rfl := ok_inj ((projectValue_addr64V a 43 (by decide)).symm.trans p43)
  obtain rfl := ok_inj ((projectValue_addr64V a 44 (by decide)).symm.trans p44)
  obtain rfl := ok_inj ((projectValue_addr64V a 45 (by decide)).symm.trans p45)
  obtain rfl := ok_inj ((projectValue_addr64V a 46 (by decide)).symm.trans p46)
  obtain rfl := ok_inj ((projectValue_addr64V a 47 (by decide)).symm.trans p47)
  obtain rfl := ok_inj ((projectValue_addr64V a 48 (by decide)).symm.trans p48)
  obtain rfl := ok_inj ((projectValue_addr64V a 49 (by decide)).symm.trans p49)
  obtain rfl := ok_inj ((projectValue_addr64V a 50 (by decide)).symm.trans p50)
  obtain rfl := ok_inj ((projectValue_addr64V a 51 (by decide)).symm.trans p51)
  obtain rfl := ok_inj ((projectValue_addr64V a 52 (by decide)).symm.trans p52)
  obtain rfl := ok_inj ((projectValue_addr64V a 53 (by decide)).symm.trans p53)
  obtain rfl := ok_inj ((projectValue_addr64V a 54 (by decide)).symm.trans p54)
  obtain rfl := ok_inj ((projectValue_addr64V a 55 (by decide)).symm.trans p55)
  obtain rfl := ok_inj ((projectValue_addr64V a 56 (by decide)).symm.trans p56)
  obtain rfl := ok_inj ((projectValue_addr64V a 57 (by decide)).symm.trans p57)
  obtain rfl := ok_inj ((projectValue_addr64V a 58 (by decide)).symm.trans p58)
  obtain rfl := ok_inj ((projectValue_addr64V a 59 (by decide)).symm.trans p59)
  obtain rfl := ok_inj ((projectValue_addr64V a 60 (by decide)).symm.trans p60)
  obtain rfl := ok_inj ((projectValue_addr64V a 61 (by decide)).symm.trans p61)
  obtain rfl := ok_inj ((projectValue_addr64V a 62 (by decide)).symm.trans p62)
  obtain rfl := ok_inj ((projectValue_addr64V a 63 (by decide)).symm.trans p63)
  obtain ⟨e1, s1⟩ := put_32_refines hs evHi
  obtain ⟨e2, s2⟩ := put_32_refines s1 evLo
  refine ⟨e1.trans e2, ?_⟩
  rw [← List.append_assoc, addr64_toList_eq] at s2
  exact s2

/-! ## Leaf/node hashes, Merkle reduction, and strict sortedness -/

/-- **`Aggregation::aggr_leaf_hash`** is `aggrLeafHash64`, in an extension of the heap. -/
theorem leaf_hash_refines {a : Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x)
    (ob : ObsFn W "Aggregation::aggr_leaf_hash" [x] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (aggrLeafHash64 a) r := by
  obtain ⟨v, m1, cs1, m2, cs2, m3, hm2, pa, hm3, bta, -⟩ := «Aggregation::aggr_leaf_hash».obs ob
  subst hm2
  obtain ⟨e1, hs1⟩ := put_address_refines (hx.mono (Heap.Extends.snoc _ _)) (stream_nil_snoc h) pa
  rw [field_zero_byteV] at hm3
  subst hm3
  obtain ⟨e2, hr⟩ := bytes_to_addr_b2m16_refines (by simp) (stream_cons_snoc hs1) bta
  refine ⟨(Heap.Extends.snoc _ _).trans (e1.trans ((Heap.Extends.snoc _ _).trans e2)), ?_⟩
  simpa [aggrLeafHash64, aggrLeafBytes64] using hr

/-- **`Aggregation::aggr_node_hash`** is `aggrNodeHash64`, in an extension of the heap. -/
theorem node_hash_refines {a b : Addr64} {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x) (hy : RepAddr64 h b y)
    (ob : ObsFn W "Aggregation::aggr_node_hash" [x, y] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (aggrNodeHash64 a b) r := by
  obtain ⟨v, m1, cs1, w, m2, cs2, m3, cs3, m4, hm3, pr, pl, hm4, bta, -⟩ :=
    «Aggregation::aggr_node_hash».obs ob
  subst hm3
  obtain ⟨e1, hs1⟩ := put_address_refines (hy.mono (Heap.Extends.snoc _ _)) (stream_nil_snoc h) pr
  obtain ⟨e2, hs2⟩ := put_address_refines (hx.mono ((Heap.Extends.snoc _ _).trans e1)) hs1 pl
  rw [field_one_byteV] at hm4
  subst hm4
  obtain ⟨e3, hr⟩ := bytes_to_addr_b2m16_refines (by simp) (stream_cons_snoc hs2) bta
  refine ⟨(Heap.Extends.snoc _ _).trans (e1.trans (e2.trans ((Heap.Extends.snoc _ _).trans e3))),
    ?_⟩
  simpa [aggrNodeHash64, aggrNodeBytes64] using hr

/-- **`Aggregation::aggr_leaf_hashes`** is `aggrLeafHashes64`, in an extension of the heap. -/
theorem leaf_hashes_refines : ∀ (L : List Addr64) {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepAL64 h L x →
    ObsFn W "Aggregation::aggr_leaf_hashes" [x] h r h' cs →
    Heap.Extends h h' ∧ RepAL64 h' (aggrLeafHashes64 L) r := by
  intro L
  induction L with
  | nil =>
    intro x r h h' cs hx ob
    rcases «Aggregation::aggr_leaf_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, v1, v2, m1, cs1, m2, cs2, ld, -⟩
    · exact ⟨Heap.Extends.snoc _ _, by simpa [aggrLeafHashes64] using repAL64_store_nil h⟩
    · obtain ⟨_, _, he, -, -⟩ := repAL64_cons hx ld
      cases he
  | cons d D ih =>
    intro x r h h' cs hx ob
    rcases «Aggregation::aggr_leaf_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, v1, v2, m1, cs1, m2, cs2, ld, rfl, rfl, lh, rec, -⟩
    · cases repAL64_nil hx ld
    · obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨e1, h1⟩ := leaf_hash_refines hd lh
      obtain ⟨e2, h2⟩ := ih (repAL64_mono e1 hD) rec
      refine ⟨e1.trans (e2.trans (Heap.Extends.snoc _ _)), ?_⟩
      simp only [aggrLeafHashes64]
      exact repAL64_store_cons (h1.mono e2) h2

/-- **`Aggregation::aggr_pair_hashes`** is `aggrPairHashes64`, in an extension of the heap. -/
theorem pair_hashes_refines : ∀ (n : Nat) (L : List Addr64) {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, L.length ≤ n → RepAL64 h L x →
    ObsFn W "Aggregation::aggr_pair_hashes" [x] h r h' cs →
    Heap.Extends h h' ∧ RepAL64 h' (aggrPairHashes64 L) r := by
  intro n
  induction n with
  | zero =>
    intro L x r h h' cs hn hx ob
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    rcases «Aggregation::aggr_pair_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m1, v, m2, cs1, m3, ld, -⟩ |
      ⟨a, ar, b, br, v1, v2, m1, cs1, m2, cs2, ld, -⟩
    · exact ⟨Heap.Extends.snoc _ _, by simpa [aggrPairHashes64] using repAL64_store_nil h⟩
    all_goals
      obtain ⟨_, _, he, -, -⟩ := repAL64_cons hx ld
      cases he
  | succ n ih =>
    intro L x r h h' cs hn hx ob
    rcases «Aggregation::aggr_pair_hashes».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m1, v, m2, cs1, m3, ld, lr, hm1, rfl, rfl, nh, hm3, -⟩ |
      ⟨a, ar, b, br, v1, v2, m1, cs1, m2, cs2, ld, lr, rfl, rfl, nh, rec, -⟩
    · obtain rfl := repAL64_nil hx ld
      exact ⟨Heap.Extends.snoc _ _, by simpa [aggrPairHashes64] using repAL64_store_nil h⟩
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx ld
      obtain rfl := repAL64_nil hD lr
      subst hm1 hm3
      obtain ⟨e1, h1⟩ := node_hash_refines (hd.mono (Heap.Extends.snoc _ _)) (repAddr64_zero h) nh
      refine ⟨(Heap.Extends.snoc _ _).trans (e1.trans ((Heap.Extends.snoc _ _).trans
        (Heap.Extends.snoc _ _))), ?_⟩
      simp only [aggrPairHashes64]
      exact repAL64_store_cons (h1.mono (Heap.Extends.snoc _ _)) (repAL64_store_nil _)
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx ld
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hD lr
      obtain ⟨e1, h1⟩ := node_hash_refines hd hg nh
      obtain ⟨e2, h2⟩ := ih G (by simp at hn; omega) (repAL64_mono e1 hG) rec
      refine ⟨e1.trans (e2.trans (Heap.Extends.snoc _ _)), ?_⟩
      simp only [aggrPairHashes64]
      exact repAL64_store_cons (h1.mono e2) h2

private theorem aggrReduceHashes64Fuel_singleton (n : Nat) (a : Addr64) :
    aggrReduceHashes64Fuel (n + 1) [a] = a := rfl

private theorem aggrReduceHashes64Fuel_cons_cons (n : Nat) (a b : Addr64) (t : List Addr64) :
    aggrReduceHashes64Fuel (n + 1) (a :: b :: t) =
      aggrReduceHashes64Fuel n (aggrPairHashes64 (a :: b :: t)) := rfl

/-- **`Aggregation::aggr_reduce_hashes`** on a non-empty list is `aggrReduceHashes64Fuel` at
every fuel at least the list length, in an extension of the heap. -/
theorem reduce_hashes_refines : ∀ (n : Nat) (L : List Addr64) {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, L ≠ [] → L.length ≤ n → RepAL64 h L x →
    ObsFn W "Aggregation::aggr_reduce_hashes" [x] h r h' cs →
    Heap.Extends h h' ∧ RepAddr64 h' (aggrReduceHashes64Fuel n L) r := by
  intro n
  induction n with
  | zero =>
    intro L x r h h' cs hne hn
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro L x r h h' cs hne hn hx ob
    rcases «Aggregation::aggr_reduce_hashes».obs ob with
      ⟨root, rest, ld, lr, rfl, rfl, -⟩ | ⟨root, rest, v, cs1, w, m, cs2, ld, lr, hnil, ph, rec, -⟩
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx ld
      obtain rfl := repAL64_nil hD lr
      refine ⟨Heap.Extends.refl _, ?_⟩
      rw [aggrReduceHashes64Fuel_singleton]
      exact hd
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx ld
      cases D with
      | nil =>
        have hv := repAL64_nil_load hD lr
        rw [← addr64Node_eq] at hv
        exact absurd hv (hnil [] rfl)
      | cons g G =>
        have hlen := pairHashes64_length (d :: g :: G)
        obtain ⟨e1, h1⟩ := pair_hashes_refines _ (d :: g :: G) le_rfl hx ph
        have hP : aggrPairHashes64 (d :: g :: G) ≠ [] := by
          simp [aggrPairHashes64]
        obtain ⟨e2, h2⟩ := ih _ hP (by simp at hn hlen ⊢; omega) h1 rec
        refine ⟨e1.trans e2, ?_⟩
        rw [aggrReduceHashes64Fuel_cons_cons]
        exact h2

/-- **`Aggregation::aggr_canonical_root`** on a non-empty list is `aggrCanonicalRoot64`, in an
extension of the heap. -/
theorem canonical_root_refines {L : List Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hne : L ≠ []) (hx : RepAL64 h L x)
    (ob : ObsFn W "Aggregation::aggr_canonical_root" [x] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (aggrCanonicalRoot64 L) r := by
  obtain ⟨cs1, v, m, cs2, lh, rd, -⟩ := «Aggregation::aggr_canonical_root».obs ob
  obtain ⟨e1, h1⟩ := leaf_hashes_refines L hx lh
  have hlen := leafHashes64_length L
  have hP : aggrLeafHashes64 L ≠ [] := by
    intro e; rw [e] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  obtain ⟨e2, h2⟩ := reduce_hashes_refines (L.length + 1) _ hP (by omega) h1 rd
  exact ⟨e1.trans e2, h2⟩

/-- **`Aggregation::aggr_assert_strict_sorted`** is `aggrAssertStrictSorted64`; no allocation. -/
theorem assert_strict_sorted_refines : ∀ (L : List Addr64) {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepAL64 h L x →
    ObsFn W "Aggregation::aggr_assert_strict_sorted" [x] h r h' cs →
    aggrAssertStrictSorted64 L = 1 ∧ h' = h := by
  intro L
  induction L with
  | nil =>
    intro x r h h' cs hx ob
    exact ⟨rfl, (by
      rcases «Aggregation::aggr_assert_strict_sorted».obs ob with
        ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, ld, -⟩ | ⟨a, ar, b, w, v, m, cs1, cs2, ld, -⟩
      · rfl
      all_goals
        obtain ⟨_, _, he, -, -⟩ := repAL64_cons hx ld
        cases he)⟩
  | cons d D ih =>
    intro x r h h' cs hx ob
    rcases «Aggregation::aggr_assert_strict_sorted».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, ld, lr, rfl, rfl, -⟩ |
      ⟨a, ar, b, w, v, m, cs1, cs2, ld, lr, eo, hv, rec, -⟩
    · cases repAL64_nil hx ld
    · obtain ⟨d', D', he, -, hD⟩ := repAL64_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain rfl := repAL64_nil hD lr
      exact ⟨rfl, rfl⟩
    · obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hD lr
      subst hv
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order64_eq_zero ho.symm
      obtain ⟨hrec, rfl⟩ := ih hD rec
      refine ⟨?_, rfl⟩
      unfold aggrAssertStrictSorted64
      simp only [hord, ↓reduceIte]
      exact hrec

/-- info: 'Refine.Aggregation.put_address_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms put_address_refines

/-- info: 'Refine.Aggregation.leaf_hash_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_hash_refines

/-- info: 'Refine.Aggregation.node_hash_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms node_hash_refines

/-- info: 'Refine.Aggregation.canonical_root_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_root_refines

/-- info: 'Refine.Aggregation.assert_strict_sorted_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_strict_sorted_refines

end Refine.Aggregation
