import IxCCAiur.Compression.Refine.SysDes.Leaves

/-! # The constraint nodes of a circuit (`Refine.SysDes.Nodes`)

`SystemDeserialize::read_nodes_n(s, n, node_idx, pw, mw)` reads `n` expression nodes, each a tag
byte and its operands: a constant (`u16` or canonical field element `> 0xFFFF`), a public input
(`< 12`), the three row selectors, a binary or unary operation on earlier nodes (`less_than_fields`
asserts each operand below `node_idx`), or a variable of one of the six columns (checking `< pw`
on preprocessed columns and `< mw` on main columns; stage-2 columns `< s2w` are checked in
`node_deg`). Its mirror is `readSysNodesN`; `read_nodes_n_obs` relates them on the bytes of the
stream, one tag per path of the deployed function, and additionally exports the Vector D node
read bounds (`NodeReadBoundsOk`) and canonical `ConstBig > 0xFFFF` stream predicate
(`NodesConstBigOk`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<SystemDeserialize::SysNode>»)

/-- Public-input and stage-0/1 column bounds checked during `SystemDeserialize::read_nodes_n`
(Vector D): `Public < 12`, `Var(0, _, col) < pw`, `Var(1, _, col) < mw`. -/
def NodeReadBoundsOk (pw mw : Nat) : SysNode → Prop
  | .pub idx => idx < 12
  | .var 0 _ col => col < pw
  | .var 1 _ col => col < mw
  | _ => True

/-- Every tag-1 (`ConstBig`) node in the `c`-node prefix from `l` to `l'` encodes a value
strictly exceeding `0xFFFF` (`65535`). -/
def NodesConstBigOk : List UInt8 → Nat → List UInt8 → Prop
  | l, 0, l' => l = l'
  | b :: rest, c + 1, l' =>
    match b.toNat with
    | 0 => ∃ b0 b1 r, rest = b0 :: b1 :: r ∧ NodesConstBigOk r c l'
    | 1 => ∃ b0 b1 b2 b3 b4 b5 b6 b7 r,
        rest = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r ∧
        65535 < le8 b0 b1 b2 b3 b4 b5 b6 b7 ∧ NodesConstBigOk r c l'
    | 2 => ∃ b0 r, rest = b0 :: r ∧ NodesConstBigOk r c l'
    | 3 | 4 | 5 => NodesConstBigOk rest c l'
    | 6 | 7 | 8 => ∃ a0 a1 b0 b1 r, rest = a0 :: a1 :: b0 :: b1 :: r ∧ NodesConstBigOk r c l'
    | 9 | 10 | 11 | 12 | 13 | 14 | 15 => ∃ b0 b1 r, rest = b0 :: b1 :: r ∧ NodesConstBigOk r c l'
    | _ => False
  | [], _ + 1, _ => False

/-- What `read_nodes_n_obs` states for `c` nodes. -/
def NodesSpec (c : Nat) : Prop :=
  ∀ {idx pw mw : Nat} {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + c < 65536 → Canon pw → Canon mw → Stream h l s →
    ObsFn W "SystemDeserialize::read_nodes_n" [s, natV c, natV idx, natV pw, natV mw] h r h' cs →
    Heap.Extends h h' ∧ ∃ ns l' nv q,
      readSysNodesN (ofBytes l) c idx = { ok := 1, val := ns, rest := ofBytes l' } ∧
      (∀ nd ∈ ns.toL, NodeReadBoundsOk pw mw nd) ∧
      NodesConstBigOk l c l' ∧
      r = .tuple [nv, q] ∧ RepSysNodeList h' ns nv ∧ Stream h' l' q

/-- One node followed by `c` more. -/
theorem nodes_step {c idx pw mw : Nat} (ih : NodesSpec c) (hlt : idx + (c + 1) < 65536)
    (hpw : Canon pw) (hmw : Canon mw)
    {l l2 : List UInt8} {node : SysNode} {nodeV s2 v1 v2 rest s3 r : SourceValue F}
    {h m m' h' : Heap F} {cs : List (Call F)}
    (hmir : readOneSysNode (ofBytes l) idx = { ok := 1, val := node, rest := ofBytes l2 })
    (hbnd : NodeReadBoundsOk pw mw node)
    (hcbStep : ∀ l', NodesConstBigOk l2 c l' → NodesConstBigOk l (c + 1) l')
    (hrep : RepSysNode m node nodeV) (ext : Heap.Extends h m) (hs2 : Stream m l2 s2)
    (hsub : evalBinOp .sub (natV (c + 1)) (.field 1 : SourceValue F) = .ok v1)
    (hadd : evalBinOp .add (natV idx) (.field 1 : SourceValue F) = .ok v2)
    (erec : ObsFn W "SystemDeserialize::read_nodes_n" [s2, v1, v2, natV pw, natV mw] m
      (.tuple [rest, s3]) m' cs)
    (hr : r = .tuple [.ptr (.enum «Lists::Node<SystemDeserialize::SysNode>») m'.length, s3])
    (hh : h' = m' ++ [.construct «Lists::Node<SystemDeserialize::SysNode>» "Cons" [nodeV, rest]]) :
    Heap.Extends h h' ∧ ∃ ns l' nv q,
      readSysNodesN (ofBytes l) (c + 1) idx = { ok := 1, val := ns, rest := ofBytes l' } ∧
      (∀ nd ∈ ns.toL, NodeReadBoundsOk pw mw nd) ∧
      NodesConstBigOk l (c + 1) l' ∧
      r = .tuple [nv, q] ∧ RepSysNodeList h' ns nv ∧ Stream h' l' q := by
  obtain rfl := natV_sub_one hsub
  obtain rfl := natV_add_one hadd
  obtain ⟨ext2, ns, l', nv, q, hmir2, hbnds, hcb2, hrr, hrep2, hq⟩ := ih (by omega) hpw hmw hs2 erec
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
  obtain ⟨rfl, rfl⟩ := hrr
  subst hr hh
  refine ⟨ext.trans (ext2.trans (Heap.Extends.snoc _ _)), .cons node ns, l', _, _, ?_, ?_,
    hcbStep l' hcb2, rfl, ?_, stream_mono (Heap.Extends.snoc _ _) hq⟩
  · simp [readSysNodesN, hmir, hmir2]
  · intro nd hnd
    simp only [SysNodeList.toL, List.mem_cons] at hnd
    rcases hnd with rfl | hnd
    · exact hbnd
    · exact hbnds nd hnd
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

/-- **`read_nodes_n(s, c, idx, pw, mw)`** reads `c` nodes numbered from `idx`: the mirror's
`readSysNodesN`, plus Vector D node bounds and canonical `ConstBig > 0xFFFF`. -/
theorem read_nodes_n_obs : ∀ c, NodesSpec c := by
  intro c
  induction c with
  | zero =>
    intro idx pw mw l s r h h' cs _ _ _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_nodes_n».obs ev with
      ⟨m, _, h2, h3, h4, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩ |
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
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩
    · subst h3 h4
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readSysNodesN],
        by simp [SysNodeList.toL], rfl, h2, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepSysNodeList
      rw [sysNodeNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    all_goals exact absurd (by simp) h1
  | succ c ih =>
    intro idx pw mw l s r h h' cs hlt hpw hmw hs ev
    have hc : Canon (c + 1) := canon_of_lt65536 (by omega)
    have hidx : idx < 65536 := by omega
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_nodes_n».obs ev with
      ⟨m, h1, _, _, _, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, va, m2b, _, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, hlt1,
        hlt2, h4, h5, h6, h7, h8, h9, _⟩ |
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
      ⟨m1, _, xi1, m2, _, xc, xi2, va, m2b, _, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, hlt1,
        hlt2, h4, h5, h6, h7, h8, h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, va, m2b, _, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, hlt1,
        hlt2, h4, h5, h6, h7, h8, h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, va, m2b, _, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, hlt1,
        hlt2, h4, h5, h6, h7, h8, h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, va, m2b, _, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, hlt1,
        hlt2, h4, h5, h6, h7, h8, h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩ |
      ⟨m1, _, xi1, m2, _, xc, xi2, m3, _, v1, v2, xrest, xi3, m4, _, h2, h3, h4, h5, h6, h7, h8,
        h9, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    -- tag 0: a `u16` constant
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 0) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt hpw hmw (node := .const (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    -- tag 1: a canonical field constant (`> 0xFFFF`)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 1) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l2, rfl, hbig, hlt8, rfl, q2⟩ :=
        read_field_step_big q1 h3
      exact nodes_step ih hlt hpw hmw (node := .const (le8 b0 b1 b2 b3 b4 b5 b6 b7))
        (by simp [readOneSysNode, readU8_cons, hb, readGlCanonical_bytes _ hlt8])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using And.intro hbig hr)
        ⟨rfl, canon_of_order hlt8⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    -- tag 2: a public input (`< 12`)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 2) (by omega) (by simpa using hx)
      obtain ⟨rfl, b', l2, rfl, rfl, q2⟩ := vk_tag_step q1 h3
      have hb'c : Canon b'.toNat := canon_of_lt32 (by have := b'.toNat_lt; omega)
      rw [show (Value.field 12 : SourceValue F) = natV 12 by simp [natV]] at hlt1
      obtain ⟨hpubLt, rfl⟩ := lessThanFields_one hb'c (canon_of_lt32 (by omega)) hlt1 hlt2
      exact nodes_step ih hlt hpw hmw (node := .pub b'.toNat)
        (by simp [readOneSysNode, readU8_cons, hb])
        hpubLt (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, hb'c⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    -- tags 3, 4, 5: the row selectors
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 3) (by omega) (by simpa using hx)
      exact nodes_step ih hlt hpw hmw (node := .isFirstRow)
        (by simp [readOneSysNode, readU8_cons, hb])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, trivial⟩ (Heap.Extends.refl _) q1 h3 h4 h5 h6 (h8.trans h7)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 4) (by omega) (by simpa using hx)
      exact nodes_step ih hlt hpw hmw (node := .isLastRow)
        (by simp [readOneSysNode, readU8_cons, hb])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, trivial⟩ (Heap.Extends.refl _) q1 h3 h4 h5 h6 (h8.trans h7)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 5) (by omega) (by simpa using hx)
      exact nodes_step ih hlt hpw hmw (node := .isTransition)
        (by simp [readOneSysNode, readU8_cons, hb])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, trivial⟩ (Heap.Extends.refl _) q1 h3 h4 h5 h6 (h8.trans h7)
    -- tags 6, 7, 8: binary operations on earlier nodes
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 6) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨rfl, c0, c1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h4
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h5 h6
      obtain ⟨hb', rfl⟩ := lt_idx (canonU16 c0 c1) hidx h7 h8
      exact nodes_step ih hlt hpw hmw (node := .add (u16 a0 a1) (u16 c0 c1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha, hb'])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, canonU16 a0 a1, canonU16 c0 c1⟩ (Heap.Extends.refl _) q3 h9 h10 h11 h12
        (h14.trans h13)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 7) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨rfl, c0, c1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h4
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h5 h6
      obtain ⟨hb', rfl⟩ := lt_idx (canonU16 c0 c1) hidx h7 h8
      exact nodes_step ih hlt hpw hmw (node := .sub (u16 a0 a1) (u16 c0 c1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha, hb'])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, canonU16 a0 a1, canonU16 c0 c1⟩ (Heap.Extends.refl _) q3 h9 h10 h11 h12
        (h14.trans h13)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 8) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨rfl, c0, c1, l3, rfl, rfl, q3⟩ := vk_u16_step q2 h4
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h5 h6
      obtain ⟨hb', rfl⟩ := lt_idx (canonU16 c0 c1) hidx h7 h8
      exact nodes_step ih hlt hpw hmw (node := .mul (u16 a0 a1) (u16 c0 c1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha, hb'])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, canonU16 a0 a1, canonU16 c0 c1⟩ (Heap.Extends.refl _) q3 h9 h10 h11 h12
        (h14.trans h13)
    -- tag 9: negation of an earlier node
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 9) (by omega) (by simpa using hx)
      obtain ⟨rfl, a0, a1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨ha, rfl⟩ := lt_idx (canonU16 a0 a1) hidx h4 h5
      exact nodes_step ih hlt hpw hmw (node := .neg (u16 a0 a1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes, ha])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨rfl, canonU16 a0 a1⟩ (Heap.Extends.refl _) q2 h6 h7 h8 h9 (h11.trans h10)
    -- tags 10 … 13: preprocessed (`< pw`) and main (`< mw`) column variables
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 10) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨hcol, rfl⟩ := lessThanFields_one (canonU16 b0 b1) hpw hlt1 hlt2
      exact nodes_step ih hlt hpw hmw (node := .var 0 0 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        hcol (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 11) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨hcol, rfl⟩ := lessThanFields_one (canonU16 b0 b1) hpw hlt1 hlt2
      exact nodes_step ih hlt hpw hmw (node := .var 0 1 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        hcol (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 12) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨hcol, rfl⟩ := lessThanFields_one (canonU16 b0 b1) hmw hlt1 hlt2
      exact nodes_step ih hlt hpw hmw (node := .var 1 0 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        hcol (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 13) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      obtain ⟨hcol, rfl⟩ := lessThanFields_one (canonU16 b0 b1) hmw hlt1 hlt2
      exact nodes_step ih hlt hpw hmw (node := .var 1 1 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        hcol (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    -- tags 14, 15: stage-2 column variables (bounded `< s2w` in `node_deg`)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 14) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt hpw hmw (node := .var 2 0 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)
    · obtain ⟨rfl, b, l1, rfl, hx, q1⟩ := vk_tag_step hs h2
      have hb := tag_eq (t := 15) (by omega) (by simpa using hx)
      obtain ⟨rfl, b0, b1, l2, rfl, rfl, q2⟩ := vk_u16_step q1 h3
      exact nodes_step ih hlt hpw hmw (node := .var 2 1 (u16 b0 b1))
        (by simp [readOneSysNode, readU8_cons, hb, readU16LE_bytes])
        trivial (fun l' hr => by simpa [NodesConstBigOk, hb] using hr)
        ⟨by simp [sysNodeV, natV], canon_of_lt32 (by omega), canon_of_lt32 (by omega),
          canonU16 b0 b1⟩ (Heap.Extends.refl _) q2 h4 h5 h6 h7 (h9.trans h8)

end Refine.SysDes
