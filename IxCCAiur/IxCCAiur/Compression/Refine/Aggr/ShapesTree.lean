import IxCCAiur.Compression.Refine.Aggr.ShapesHashes
import IxCCAiur.Compression.Refine.Pcs.OpenLib

/-! # Canonical 64-byte `B2M16` address trees (`Refine.Aggregation`)

`Aggregation::aggr_load_canonical_tree(root)` reads hinted bytes from IO channel 5, parses an
Ixon `0xE2` tree body (`aggr_parse_tree_body`: tag `0` a 64-byte leaf address, `1` padding,
`2` a node of two subtrees), and checks that nothing is left over, that there is at least one
leaf, that the leaves are strictly sorted, and that their canonical 64-byte `B2M16` Merkle root
is `root`.

* `is_empty_addr`: `Lists::is_empty` on a 64-byte address list (`RepAL64`);
* `parse_tree_body_refines`: `aggr_parse_tree_body` refines `aggrParseTreeBody64Fuel`;
* `load_canonical_tree_refines`: the bytes read are a tree on which
  `aggrCheckCanonicalTree64 root` accepts, and the result represents its leaves (`RepAL64`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono stream_nil_inv)
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 repAddr64_mono readAddr64 address64_eq_refines)

/-- The element type of 64-byte `B2M16` address lists. -/
abbrev addr64ElemTy : Aiur.Generic.Ty := .ptr (.array .field 64)

theorem concat64_name : Names.«Lists::concat<&[Field; 64]>» =
    (Aiur.Generic.Instance.mk "Lists::concat" [addr64ElemTy]).symbol := by decide +kernel

theorem isEmpty64_name : Names.«Lists::is_empty<&[Field; 64]>» =
    (Aiur.Generic.Instance.mk "Lists::is_empty" [addr64ElemTy]).symbol := by decide +kernel

private theorem addr64NodeSym_eq :
    (Aiur.Generic.Instance.mk "Lists::Node" [addr64ElemTy]).symbol =
      Names.«Lists::Node<&[Field; 64]>» := by decide +kernel

/-- **`Lists::is_empty`** on a 64-byte `B2M16` address list. -/
theorem is_empty_addr {L : List Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL64 h L x)
    (ob : ObsFn W Names.«Lists::is_empty<&[Field; 64]>» [x] h r h' cs) :
    r = .field (if L.isEmpty then 1 else 0) ∧ h' = h := by
  rw [isEmpty64_name] at ob
  rcases MultiStarkSource.Aggregate.Obs.«Lists::is_empty».obs ob with
    ⟨ld, rfl, rfl, -⟩ | ⟨_, _, ld, rfl, rfl, -⟩
  · rw [addr64NodeSym_eq] at ld
    obtain rfl := repAL64_nil hx ld
    exact ⟨rfl, rfl⟩
  · rw [addr64NodeSym_eq] at ld
    obtain ⟨_, _, rfl, -, -⟩ := repAL64_cons hx ld
    exact ⟨rfl, rfl⟩

/-- Result of parsing a 64-byte `B2M16` address list from a `ByteList`. -/
structure ParseAddr64List where
  ok : Nat
  val : List Addr64
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte fuel parser for an Ixon `0xE2` tree body (`Aggregation::aggr_parse_tree_body`).
Tags: `0` = 64-byte leaf address, `1` = padding (empty), `2` = binary node. -/
def aggrParseTreeBody64Fuel : Nat → ByteList → ParseAddr64List
  | 0, _ => ⟨0, [], .nil⟩
  | fuel + 1, s =>
    let rt := readU8 s
    if rt.ok == 0 then ⟨0, [], .nil⟩
    else if rt.val == 0 then
      match readAddr64 rt.rest with
      | none => ⟨0, [], .nil⟩
      | some (a, rest) => ⟨1, [a], rest⟩
    else if rt.val == 1 then
      ⟨1, [], rt.rest⟩
    else if rt.val == 2 then
      let rl := aggrParseTreeBody64Fuel fuel rt.rest
      if rl.ok == 0 then ⟨0, [], .nil⟩
      else
        let rr := aggrParseTreeBody64Fuel fuel rl.rest
        if rr.ok == 0 then ⟨0, [], .nil⟩
        else ⟨1, rl.val ++ rr.val, rr.rest⟩
    else
      ⟨0, [], .nil⟩

/-- Verify a serialized Ixon `0xE2` canonical 64-byte tree against `root`
(`Aggregation::aggr_load_canonical_tree`). -/
def aggrCheckCanonicalTree64 (root : Addr64) (treeBytes : ByteList) : ParseAddr64List :=
  let bad : ParseAddr64List := ⟨0, [], .nil⟩
  let rt := readU8 treeBytes
  if rt.ok == 0 || rt.val != 226 then bad
  else
    let rb := aggrParseTreeBody64Fuel (byteListLen rt.rest + 1) rt.rest
    if rb.ok == 0 then bad
    else
      match rb.rest with
      | .cons _ _ => bad
      | .nil =>
        match rb.val with
        | [] => bad
        | _ :: _ =>
          if aggrAssertStrictSorted64 rb.val == 0 then bad
          else if aggrCanonicalRoot64 rb.val != root then bad
          else ⟨1, rb.val, .nil⟩

/-- Extract the leaf list parsed from serialized Ixon `0xE2` tree bytes (or `[]` on failure). -/
def aggrTreeBytesLeaves64 (treeBytes : ByteList) : List Addr64 :=
  let rt := readU8 treeBytes
  if rt.ok == 0 || rt.val != 226 then []
  else
    let rb := aggrParseTreeBody64Fuel (byteListLen rt.rest + 1) rt.rest
    if rb.ok == 0 then []
    else
      match rb.rest with
      | .cons _ _ => []
      | .nil => rb.val

theorem aggrCheckCanonicalTree64_val_eq_leaves {root : Addr64} {bs : ByteList}
    (hok : (aggrCheckCanonicalTree64 root bs).ok = 1) :
    (aggrCheckCanonicalTree64 root bs).val = aggrTreeBytesLeaves64 bs := by
  unfold aggrCheckCanonicalTree64 at hok ⊢
  unfold aggrTreeBytesLeaves64
  dsimp only at hok ⊢
  by_cases h1 : ((readU8 bs).ok == 0 || (readU8 bs).val != 226) = true
  · simp [h1] at hok
  · simp only [h1] at hok ⊢
    by_cases h2 : ((aggrParseTreeBody64Fuel (byteListLen (readU8 bs).rest + 1)
        (readU8 bs).rest).ok == 0) = true
    · simp [h2] at hok
    · simp only [h2] at hok ⊢
      cases hrest : (aggrParseTreeBody64Fuel (byteListLen (readU8 bs).rest + 1)
          (readU8 bs).rest).rest with
      | cons _ _ => simp [hrest] at hok
      | nil =>
        simp only [hrest] at hok ⊢
        cases hval : (aggrParseTreeBody64Fuel (byteListLen (readU8 bs).rest + 1)
            (readU8 bs).rest).val with
        | nil => simp [hval] at hok
        | cons g G =>
          simp only [hval] at hok ⊢
          by_cases h3 : (aggrAssertStrictSorted64 (g :: G) == 0) = true
          · simp [h3] at hok
          · simp only [h3] at hok ⊢
            by_cases h4 : (aggrCanonicalRoot64 (g :: G) != root) = true
            · simp [h4] at hok
            · simp [h4]

/-- Pure soundness of `aggrCheckCanonicalTree64`: accepted trees are non-empty, strictly sorted,
and reproduce `root` via `aggrCanonicalRoot64`. -/
theorem aggrCheckCanonicalTree64_sound {root : Addr64} {bs : ByteList}
    (hok : (aggrCheckCanonicalTree64 root bs).ok = 1) :
    let L := (aggrCheckCanonicalTree64 root bs).val
    L ≠ [] ∧ StrictSorted64 L ∧ aggrCanonicalRoot64 L = root := by
  unfold aggrCheckCanonicalTree64 at hok ⊢
  dsimp only at hok ⊢
  by_cases h1 : ((readU8 bs).ok == 0 || (readU8 bs).val != 226) = true
  · simp [h1] at hok
  · simp only [h1] at hok ⊢
    by_cases h2 : ((aggrParseTreeBody64Fuel (byteListLen (readU8 bs).rest + 1)
        (readU8 bs).rest).ok == 0) = true
    · simp [h2] at hok
    · simp only [h2] at hok ⊢
      cases hrest : (aggrParseTreeBody64Fuel (byteListLen (readU8 bs).rest + 1)
          (readU8 bs).rest).rest with
      | cons _ _ => simp [hrest] at hok
      | nil =>
        simp only [hrest] at hok ⊢
        cases hval : (aggrParseTreeBody64Fuel (byteListLen (readU8 bs).rest + 1)
            (readU8 bs).rest).val with
        | nil => simp [hval] at hok
        | cons g G =>
          simp only [hval] at hok ⊢
          by_cases hsort : aggrAssertStrictSorted64 (g :: G) = 0
          · simp [hsort] at hok
          · have hsf : (aggrAssertStrictSorted64 (g :: G) == 0) = false := beq_false_of_ne hsort
            simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            by_cases hrt : aggrCanonicalRoot64 (g :: G) = root
            · have hrtf : (aggrCanonicalRoot64 (g :: G) != root) = false := by simp [hrt]
              simp only [hrtf, Bool.false_eq_true, ↓reduceIte]
              have hsort1 : aggrAssertStrictSorted64 (g :: G) = 1 := by
                have h01 : ∀ L : List Addr64,
                    aggrAssertStrictSorted64 L = 0 ∨ aggrAssertStrictSorted64 L = 1 := by
                  intro L
                  induction L with
                  | nil => exact .inr rfl
                  | cons a rest ih =>
                    cases rest with
                    | nil => exact .inr rfl
                    | cons b tl =>
                      unfold aggrAssertStrictSorted64
                      split_ifs
                      · exact ih
                      · exact .inl rfl
                exact (h01 (g :: G)).resolve_left hsort
              exact ⟨by simp, (aggrAssertStrictSorted64_eq_one_iff _).mp hsort1, hrt⟩
            · have hrtf : (aggrCanonicalRoot64 (g :: G) != root) = true := bne_iff_ne.mpr hrt
              simp [hrtf] at hok

theorem byteListLen_ofBytes : ∀ l : List UInt8, byteListLen (ofBytes l) = l.length
  | [] => rfl
  | b :: l => by
    simp only [WireBridge.ofBytes, byteListLen, byteListLen_ofBytes l, List.length_cons]
    omega

/-- **`Aggregation::aggr_parse_tree_body`** on a stream is `aggrParseTreeBody64Fuel` at every
fuel above the stream length, in an extension of the heap. -/
theorem parse_tree_body_refines : ∀ (n : Nat) (l : List UInt8) {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, l.length < n → Stream h l s →
    ObsFn W "Aggregation::aggr_parse_tree_body" [s] h r h' cs →
    Heap.Extends h h' ∧ ∃ (L : List Addr64) (l' : List UInt8) (lv rest : SourceValue F),
      aggrParseTreeBody64Fuel n (ofBytes l) = ⟨1, L, ofBytes l'⟩ ∧ r = .tuple [lv, rest] ∧
      RepAL64 h' L lv ∧ Stream h' l' rest ∧ l'.length < l.length := by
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
      obtain ⟨e3, a, l2, addr', rest', hrd, hv3, hra, hs2, hlen⟩ := read_address_refines hl1 ra
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
      obtain ⟨rfl, rfl⟩ := hv3
      subst hm5 hm4
      refine ⟨e3.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)), [a], l2,
        _, _, ?_, rfl, repAL64_store_cons (hra.mono (Heap.Extends.snoc _ _)) (repAL64_store_nil _),
        stream_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hs2,
        by simp; omega⟩
      simp [aggrParseTreeBody64Fuel, readU8_ofBytes_cons, hb, hrd]
    · obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨he, rfl, -⟩ := to_field_refines tf
      have hb : b.toNat = 1 := byte_of_to_field (by decide) he (by simp)
      subst hm3
      refine ⟨Heap.Extends.snoc _ _, [], l1, _, _, ?_, rfl, repAL64_store_nil _,
        stream_mono (Heap.Extends.snoc _ _) hl1, by simp⟩
      simp [aggrParseTreeBody64Fuel, readU8_ofBytes_cons, hb]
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
      rw [concat64_name] at cc
      have hAB := Refine.Pcs.concat_spec (t := addr64ElemTy) repAddr64_mono cc
        (repAL64_mono e2 hA) hB
      refine ⟨e1.trans (e2.trans cc.heap_extends), A ++ B, l3, _, _, ?_, rfl, hAB,
        stream_mono cc.heap_extends hs3, by simp; omega⟩
      simp [aggrParseTreeBody64Fuel, readU8_ofBytes_cons, hb, hp1, hp2]

/-- **`Aggregation::aggr_load_canonical_tree(root)`** on a represented 64-byte root: the bytes
it reads form a tree on which `aggrCheckCanonicalTree64 root` accepts, and the result represents
its leaves (`RepAL64`). -/
theorem load_canonical_tree_refines (rbs : ReadByteStreamLeaf) {d : Addr64}
    {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepAddr64 h d x)
    (ob : ObsFn W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckCanonicalTree64 d (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r := by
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
  obtain ⟨hreq, rfl⟩ := address64_eq_refines hroot (hx.mono (eA.trans (e2.trans (e5.trans e8)))) ae
  have heq : aggrCanonicalRoot64 L = d := by
    by_contra hne'
    rw [hreq] at e1
    simp [hne'] at e1
  refine ⟨eA.trans (e2.trans (e5.trans e8)), b :: l1, L, ?_, repAL64_mono e8 hL⟩
  obtain ⟨g, G, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold aggrCheckCanonicalTree64
  rw [readU8_ofBytes_cons]
  simp [hb226, byteListLen_ofBytes, hpar, hsort, heq, WireBridge.ofBytes]

/-- info: 'Refine.Aggregation.parse_tree_body_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parse_tree_body_refines

/-- info: 'Refine.Aggregation.load_canonical_tree_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_canonical_tree_refines

end Refine.Aggregation
