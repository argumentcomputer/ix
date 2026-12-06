import IxCCAiur.Compression.Refine.SysDes.Leaves

/-! # The constraint nodes of a circuit (`Refine.SysDes.Nodes`)

`SystemDeserialize::read_nodes_n(s, n, node_idx)` reads `n` expression nodes, each a tag byte
and its operands: a constant (`u16` or canonical field element), a public input, the three row
selectors, a binary or unary operation on earlier nodes (`less_than_fields` asserts each operand
below `node_idx`), or a variable of one of the six columns. Its mirror is `readSysNodesN`;
`read_nodes_n_obs` relates them on the bytes of the stream, one tag per path of the deployed
function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<SystemDeserialize::SysNode>»)

/-- What `read_nodes_n_obs` states for `c` nodes. -/
def NodesSpec (c : Nat) : Prop :=
  ∀ {idx : Nat} {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + c < 65536 → Stream h l s →
    ObsFn W "SystemDeserialize::read_nodes_n" [s, natV c, natV idx] h r h' cs →
    Heap.Extends h h' ∧ ∃ ns l' nv q,
      readSysNodesN (ofBytes l) c idx = { ok := 1, val := ns, rest := ofBytes l' } ∧
      r = .tuple [nv, q] ∧ RepSysNodeList h' ns nv ∧ Stream h' l' q

/-- One node followed by `c` more. -/
theorem nodes_step {c idx : Nat} (ih : NodesSpec c) (hlt : idx + (c + 1) < 65536)
    {l l2 : List UInt8} {node : SysNode} {nodeV s2 v1 v2 rest s3 r : SourceValue F}
    {h m m' h' : Heap F} {cs : List (Call F)}
    (hmir : readOneSysNode (ofBytes l) idx = { ok := 1, val := node, rest := ofBytes l2 })
    (hrep : RepSysNode m node nodeV) (ext : Heap.Extends h m) (hs2 : Stream m l2 s2)
    (hsub : evalBinOp .sub (natV (c + 1)) (.field 1 : SourceValue F) = .ok v1)
    (hadd : evalBinOp .add (natV idx) (.field 1 : SourceValue F) = .ok v2)
    (erec : ObsFn W "SystemDeserialize::read_nodes_n" [s2, v1, v2] m (.tuple [rest, s3]) m' cs)
    (hr : r = .tuple [.ptr (.enum «Lists::Node<SystemDeserialize::SysNode>») m'.length, s3])
    (hh : h' = m' ++ [.construct «Lists::Node<SystemDeserialize::SysNode>» "Cons" [nodeV, rest]]) :
    Heap.Extends h h' ∧ ∃ ns l' nv q,
      readSysNodesN (ofBytes l) (c + 1) idx = { ok := 1, val := ns, rest := ofBytes l' } ∧
      r = .tuple [nv, q] ∧ RepSysNodeList h' ns nv ∧ Stream h' l' q := by
  obtain rfl := natV_sub_one hsub
  obtain rfl := natV_add_one hadd
  obtain ⟨ext2, ns, l', nv, q, hmir2, hrr, hrep2, hq⟩ := ih (by omega) hs2 erec
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
  obtain ⟨rfl, rfl⟩ := hrr
  subst hr hh
  refine ⟨ext.trans (ext2.trans (Heap.Extends.snoc _ _)), .cons node ns, l', _, _, ?_, rfl, ?_,
    stream_mono (Heap.Extends.snoc _ _) hq⟩
  · simp [readSysNodesN, hmir, hmir2]
  · unfold RepSysNodeList at hrep2 ⊢
    rw [sysNodeNodeEnum_eq] at hrep2 ⊢
    exact repList_cons_snoc repSysNode_mono (repSysNode_mono ext2 hrep) hrep2

/-- The tag byte of a node. -/
theorem tag_eq {b : UInt8} {t : Nat} (ht : t < 256)
    (h : (.field (t : F) : SourceValue F) = byteV b) : b.toNat = t :=
  byte_eq_of_field ht (Value.field.inj h)

theorem canonU16 (b0 b1 : UInt8) : Canon (u16 b0 b1) := canon_of_lt65536 (u16_lt b0 b1)

theorem lt_idx {a idx : Nat} (ha : Canon a) (hidx : idx < 65536) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV idx] h r h' cs) (hr : r = .field 1) :
    a < idx ∧ h' = h :=
  lessThanFields_one ha (canon_of_lt65536 hidx) ev hr

/-- **`read_nodes_n(s, c, idx)`** reads `c` nodes numbered from `idx`: the mirror's
`readSysNodesN`. -/
theorem read_nodes_n_obs : ∀ c, NodesSpec c := by
  intro c
  induction c with
  | zero =>
    intro idx l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_nodes_n».obs ev with
      ⟨m, _, h2, h3, h4, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩
    · subst h3 h4
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readSysNodesN], h2, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepSysNodeList
      rw [sysNodeNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    all_goals exact absurd (by simp) h1
  | succ c ih =>
    intro idx l s r h h' cs hlt hs ev
    have hc : Canon (c + 1) := canon_of_lt65536 (by omega)
    have hidx : idx < 65536 := by omega
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_nodes_n».obs ev with
      ⟨m, h1, _, _, _, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8, _⟩ |
      ⟨m1, _, xi1, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8, _⟩ |
      ⟨m1, _, xi1, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8, _⟩ |
      ⟨m1, _, xi1, m2, _, xa, xi2, m3, _, xb, xi3, va, m5, _, vb, m6, _, m7, _, v1, v2, xrest, xi4,
        m8, _, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ |
      ⟨m1, _, xi1, m2, _, xa, xi2, m3, _, xb, xi3, va, m5, _, vb, m6, _, m7, _, v1, v2, xrest, xi4,
        m8, _, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ |
      ⟨m1, _, xi1, m2, _, xa, xi2, m3, _, xb, xi3, va, m5, _, vb, m6, _, m7, _, v1, v2, xrest, xi4,
        m8, _, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ |
      ⟨m1, _, xi1, m2, _, xa, xi2, va, m3, _, m4, _, v1, v2, xrest, xi3, m5, _, h2, h3, h4, h5, h6,
        h7, h8, h9, h10, h11, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    -- tag 0: a `u16` constant
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 0) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .const (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨rfl, canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    -- tag 1: a canonical field constant
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 1) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l2, rfl, hlt8, rfl, q2⟩ := read_field_step q1 h3
      exact nodes_step ih hlt (node := .const (le8 b0 b1 b2 b3 b4 b5 b6 b7))
        (by simp [readOneSysNode, readU8_cons, hb, readGlCanonical_bytes _ hlt8])
        ⟨rfl, canon_of_order hlt8⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    -- tag 2: a public input
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 2) (by omega) (by simpa using hx)
      obtain ⟨rfl, b', l2, rfl, rfl, q2⟩ := vk_tag_step q1 h3
      exact nodes_step ih hlt (node := .pub b'.toNat)
        (by simp [readOneSysNode, readU8_cons, hb])
        ⟨rfl, canon_of_lt32 (by have := b'.toNat_lt; omega)⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7
        (h9.trans h8)
    -- tags 3, 4, 5: the row selectors
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 3) (by omega) (by simpa using hx)
      exact nodes_step ih hlt (node := .isFirstRow) (by simp [readOneSysNode, readU8_cons, hb])
        ⟨rfl, trivial⟩ (Heap.Extends.refl _) q1 h3 h4 h5 h6 (h8.trans h7)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 4) (by omega) (by simpa using hx)
      exact nodes_step ih hlt (node := .isLastRow) (by simp [readOneSysNode, readU8_cons, hb])
        ⟨rfl, trivial⟩ (Heap.Extends.refl _) q1 h3 h4 h5 h6 (h8.trans h7)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 5) (by omega) (by simpa using hx)
      exact nodes_step ih hlt (node := .isTransition) (by simp [readOneSysNode, readU8_cons, hb])
        ⟨rfl, trivial⟩ (Heap.Extends.refl _) q1 h3 h4 h5 h6 (h8.trans h7)
    -- tags 6, 7, 8: binary operations on earlier nodes
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 6) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨rfl, c0, c1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h4
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h5 h6
      obtain ⟨hb', rfl⟩ := lt_idx (canonU16 c0 c1) hidx h7 h8
      exact nodes_step ih hlt (node := .add (u16 a0 a1) (u16 c0 c1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha, hb'])
        ⟨rfl, canonU16 a0 a1, canonU16 c0 c1⟩ (Heap.Extends.refl _) q3 h9 h10 h11 h12
        (h14.trans h13)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 7) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨rfl, c0, c1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h4
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h5 h6
      obtain ⟨hb', rfl⟩ := lt_idx (canonU16 c0 c1) hidx h7 h8
      exact nodes_step ih hlt (node := .sub (u16 a0 a1) (u16 c0 c1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha, hb'])
        ⟨rfl, canonU16 a0 a1, canonU16 c0 c1⟩ (Heap.Extends.refl _) q3 h9 h10 h11 h12
        (h14.trans h13)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 8) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨rfl, c0, c1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h4
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h5 h6
      obtain ⟨hb', rfl⟩ := lt_idx (canonU16 c0 c1) hidx h7 h8
      exact nodes_step ih hlt (node := .mul (u16 a0 a1) (u16 c0 c1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha, hb'])
        ⟨rfl, canonU16 a0 a1, canonU16 c0 c1⟩ (Heap.Extends.refl _) q3 h9 h10 h11 h12
        (h14.trans h13)
    -- tag 9: negation of an earlier node
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 9) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h4 h5
      exact nodes_step ih hlt (node := .neg (u16 a0 a1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha])
        ⟨rfl, canonU16 a0 a1⟩ (Heap.Extends.refl _) q2 h6 h7 h8 h9 (h11.trans h10)
    -- tags 10 … 15: variables of the six columns
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 10) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .var 0 0 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 11) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .var 0 1 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 12) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .var 1 0 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 13) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .var 1 1 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 14) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .var 2 0 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 15) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt (node := .var 2 1 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)

end Refine.SysDes
