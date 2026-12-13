import IxCCAiur.Compression.Refine.Aggr.ShapesHashes
import IxCCAiur.Compression.Refine.Pcs.OpenLib

/-! # Canonical address trees (`Refine.Aggregation`)

`Aggregation::aggr_load_canonical_tree(root)` reads hinted bytes from IO channel 5, parses an
Ixon `0xE2` tree body (`aggr_parse_tree_body`: tag `0` a leaf address, `1` padding, `2` a node of
two subtrees), and checks that nothing is left over, that there is at least one leaf, that the
leaves are strictly sorted and that their canonical Merkle root is `root`.
`load_canonical_tree_refines`: the bytes read are a tree on which the mirror's
`aggrCheckCanonicalTree root` accepts, and the result represents its leaves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_mono stream_nil_inv)
open WireBridge (ofBytes)

/-- The element type of address lists. -/
abbrev addrElemTy : Aiur.Generic.Ty := .ptr (.array .field 32)

theorem concat_name : Names.«Lists::concat<&[Field; 32]>» =
    (Aiur.Generic.Instance.mk "Lists::concat" [addrElemTy]).symbol := by decide +kernel

/-- The functions `Lists::is_empty` reaches at address lists. -/
def isEmptyNames : List String := [Names.«Lists::is_empty<&[Field; 32]>»]

theorem isEmpty_agree : Agree W IxVM_A.source.world (· ∈ isEmptyNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

theorem isEmpty_name : Names.«Lists::is_empty<&[Field; 32]>» =
    (Aiur.Generic.Instance.mk "Lists::is_empty" [addrElemTy]).symbol := by decide +kernel

private theorem addrNodeSym_eq :
    (Aiur.Generic.Instance.mk "Lists::Node" [addrElemTy]).symbol =
      Names.«Lists::Node<&[Field; 32]>» := by decide +kernel

/-- **`Lists::is_empty`** on an address list. -/
theorem is_empty_addr {L : List DigestBytes} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL h L x)
    (ob : ObsFn W Names.«Lists::is_empty<&[Field; 32]>» [x] h r h' cs) :
    r = .field (if L.isEmpty then 1 else 0) ∧ h' = h := by
  rw [isEmpty_name] at ob
  rcases MultiStarkSource.Aggregate.Obs.«Lists::is_empty».obs ob with
    ⟨ld, rfl, rfl, -⟩ | ⟨_, _, ld, rfl, rfl, -⟩
  · rw [addrNodeSym_eq] at ld
    obtain rfl := repAL_nil hx ld
    exact ⟨rfl, rfl⟩
  · rw [addrNodeSym_eq] at ld
    obtain ⟨_, _, rfl, -, -⟩ := repAL_cons hx ld
    exact ⟨rfl, rfl⟩

theorem digestBytesListAppend_ofL : ∀ A B : List DigestBytes,
    digestBytesListAppend (ofL A) (ofL B) = ofL (A ++ B)
  | [], _ => by simp [digestBytesListAppend, ofL]
  | a :: A, B => by simp [digestBytesListAppend, ofL, digestBytesListAppend_ofL A B]

theorem byteListLen_ofBytes : ∀ l : List UInt8, byteListLen (ofBytes l) = l.length
  | [] => rfl
  | b :: l => by
    simp only [WireBridge.ofBytes, byteListLen, byteListLen_ofBytes l, List.length_cons]
    omega

/-- **`Aggregation::aggr_parse_tree_body`** on a stream is `aggrParseTreeBodyFuel` at every fuel
above the stream length, in an extension of the heap. -/
theorem parse_tree_body_refines : ∀ (n : Nat) (l : List UInt8) {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, l.length < n → Stream h l s →
    ObsFn W "Aggregation::aggr_parse_tree_body" [s] h r h' cs →
    Heap.Extends h h' ∧ ∃ (L : List DigestBytes) (l' : List UInt8) (lv rest : SourceValue F),
      aggrParseTreeBodyFuel n (ofBytes l) = ⟨1, ofL L, ofBytes l'⟩ ∧ r = .tuple [lv, rest] ∧
      RepAL h' L lv ∧ Stream h' l' rest ∧ l'.length < l.length := by
  intro n
  induction n with
  | zero => intro l s r h h' cs hn; omega
  | succ n ih =>
    intro l s r h h' cs hn hs ob
    rcases «Aggregation::aggr_parse_tree_body».obs ob with
      ⟨m1, cs1, tag, rest, m2, cs2, m3, cs3, addr, stop, m4, m5, rb, tf, ra, rfl, hm4, hm5, rfl,
        -⟩ |
      ⟨m1, cs1, tag, rest, m2, cs2, m3, rb, tf, rfl, hm3, rfl, -⟩ |
      ⟨m1, cs1, tag, rest, m2, cs2, m3, cs3, left, s2, m4, cs4, right, stop, v, m5, cs5, rb, tf,
        pl, pr, rfl, cc, rfl, -⟩
    · obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨he, rfl, -⟩ := to_field_refines tf
      have hb : b.toNat = 0 := byte_of_to_field (by decide) he (by simp)
      obtain ⟨e3, -, a, l2, addr', rest', hrd, hv3, hra, hs2, hlen⟩ := read_address_refines hl1 ra
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
      obtain ⟨rfl, rfl⟩ := hv3
      subst hm5 hm4
      refine ⟨e3.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)), [addrDB a], l2,
        _, _, ?_, rfl, repAL_store_cons (hra.mono (Heap.Extends.snoc _ _)) (repAL_store_nil _),
        stream_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hs2,
        by simp; omega⟩
      simp [aggrParseTreeBodyFuel, readU8_ofBytes_cons, hb, hrd, ofL]
    · obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨he, rfl, -⟩ := to_field_refines tf
      have hb : b.toNat = 1 := byte_of_to_field (by decide) he (by simp)
      subst hm3
      refine ⟨Heap.Extends.snoc _ _, [], l1, _, _, ?_, rfl, repAL_store_nil _,
        stream_mono (Heap.Extends.snoc _ _) hl1, by simp⟩
      simp [aggrParseTreeBodyFuel, readU8_ofBytes_cons, hb, ofL]
    · obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨he, rfl, -⟩ := to_field_refines tf
      have hb : b.toNat = 2 := byte_of_to_field (by decide) he (by simp)
      obtain ⟨e1, A, l2, lv1, s2', hp1, hv1, hA, hs2, hlen1⟩ :=
        ih l1 (by simp at hn; omega) hl1 pl
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
      obtain ⟨rfl, rfl⟩ := hv1
      obtain ⟨e2, B, l3, lv2, s3', hp2, hv2, hB, hs3, hlen2⟩ :=
        ih l2 (by simp at hn; omega) hs2 pr
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv2
      obtain ⟨rfl, rfl⟩ := hv2
      rw [concat_name] at cc
      have hAB := Refine.Pcs.concat_spec (t := addrElemTy) repAddr_mono cc (repAL_mono e2 hA) hB
      refine ⟨e1.trans (e2.trans cc.heap_extends), A ++ B, l3, _, _, ?_, rfl, hAB,
        stream_mono cc.heap_extends hs3, by simp; omega⟩
      simp [aggrParseTreeBodyFuel, readU8_ofBytes_cons, hb, hp1, hp2, digestBytesListAppend_ofL]

/-- **`Aggregation::aggr_load_canonical_tree(root)`** on a represented root: the bytes it reads
form a tree on which `aggrCheckCanonicalTree root` accepts, and the result represents its
leaves. -/
theorem load_canonical_tree_refines (rbs : ReadByteStreamLeaf) {d : DigestBytes}
    {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepAddr h d x)
    (ob : ObsFn W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List DigestBytes),
      aggrCheckCanonicalTree d (ofBytes tb) = ⟨1, ofL L, .nil⟩ ∧ RepAL h' L r := by
  obtain ⟨v0, k, v1, m1, cs1, idx, len, vs, m2, cs2, m3, cs3, tag, body, vt, m4, cs4, m5, cs5,
    leaves, stop, ve, m6, cs6, vss, m7, cs7, vroot, m8, cs8, veq, m9, cs9, ld, atf, -, -, ev, rb,
    tf, e226, pt, lstop, ie, e0, ss, cr, ae, e1, rfl, rfl, rfl⟩ :=
    «Aggregation::aggr_load_canonical_tree».obs ob
  have eA := atf.heap_extends
  obtain ⟨e2, l, -, hs⟩ := rbs ev (hb.mono fun x hx => by simp [hx])
  obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
  have hb226 : b.toNat = 226 := byte_of_to_field (by decide) rfl (by rw [e226]; simp)
  obtain ⟨e5, L, l', lv, rest, hpar, hv, hL, hrest, -⟩ :=
    parse_tree_body_refines (l1.length + 1) l1 (by omega) hl1 pt
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := stream_nil_inv hrest lstop
  obtain ⟨hve, rfl⟩ := is_empty_addr hL ie
  have hne : L ≠ [] := by
    intro hL0; subst hL0; rw [e0] at hve; simp at hve
  obtain ⟨hsort, rfl⟩ := assert_strict_sorted_refines L hL ss
  obtain ⟨e8, hroot⟩ := canonical_root_refines hne hL cr
  obtain ⟨hreq, rfl⟩ := address_eq_refines hroot (hx.mono (eA.trans (e2.trans (e5.trans e8)))) ae
  subst hreq
  have heq := eq_one_of_natV (digestBytesEq_01 _ _) e1
  refine ⟨eA.trans (e2.trans (e5.trans e8)), b :: l1, L, ?_, repAL_mono e8 hL⟩
  obtain ⟨g, G, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [ofL] at hsort heq hpar ⊢
  unfold aggrCheckCanonicalTree
  rw [readU8_ofBytes_cons]
  simp [hb226, byteListLen_ofBytes, hpar, hsort, heq, WireBridge.ofBytes]

end Refine.Aggregation
