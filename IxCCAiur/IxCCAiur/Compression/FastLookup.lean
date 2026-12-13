import IxCCAiur.Compression.CompressWrapPure

/-!
# Cheaper compiled implementations for the compression verifiers

`CompressWrapPure.sysNodeLookup`, `StarkWire.vkGet` and `CompressWrapPure.extGlListLookup`
walk a list from its head for every index, which costs `O(n)` rows per lookup once compiled.
This module gives each an indexed implementation (a skew-binary random-access list or a Braun
trie) and an equation theorem `f xs i = (T.ofList xs).get i`. Supplying that theorem as the
equation of `f` (an entry of `equationOverrides` in the `ix-compile` equations sidecar) makes
IxCC compile `f` through the indexed structure, which is built once per distinct list and read in
`O(log n)` rows per lookup for a table of `n` entries.
`blake3HashBytesWithCv_eq_blocksL` likewise replaces the per-byte fuel count of the BLAKE3
block loop with a per-block one, and `v6MerkleLeafHashChecked_eq_words` hashes MMCS leaf rows
word by word instead of through their byte serialisation.
The definitions in `StarkWire` / `CompressWrapPure` and their refinement proofs are unchanged.
-/

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace CompressionFastLookup

/-! Skew-binary random-access lists for the AIR node table and the reversed degree prefixes.
A list is a spine of perfect binary trees whose sizes are skew binary weights (`2^k - 1`).
`push` allocates at most one tree node and one spine cell, so building the list of every prefix
of a list costs `O(n)` cells (a Braun trie's `cons` copies a whole `O(log n)` path), and `get`
reaches an entry through at most logarithmically many spine cells and tree levels. -/

private theorem getD_app_left {α : Type} {l l' : List α} {i : Nat} {d : α} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_right {α : Type} {l l' : List α} {i : Nat} {d : α} (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

inductive NodeTree where
  | tip
  | node (v : SysNode) (l r : NodeTree)

/-- Element `i` of a perfect tree of `w` elements in preorder (root, then the left subtree, then
the right subtree, each of `w / 2` elements). -/
@[circuit_noinline]
def NodeTree.get : Nat → NodeTree → Nat → SysNode
  | _, .tip, _ => (.const 0)
  | _, .node v _ _, 0 => v
  | w, .node _ l r, i + 1 =>
    let c := w / 2
    if i < c then NodeTree.get c l i else NodeTree.get c r (i - c)
termination_by structural _ t => t

inductive NodeSkew where
  | nil
  | cons (w : Nat) (t : NodeTree) (rest : NodeSkew)

@[circuit_noinline]
def NodeSkew.get : NodeSkew → Nat → SysNode
  | .nil, _ => (.const 0)
  | .cons w t rest, i => if i < w then NodeTree.get w t i else NodeSkew.get rest (i - w)

/-- Merges the two leading trees under `x` when they have equal size, else starts a new
one-element tree; either way at most one tree node and one spine cell are allocated. -/
def NodeSkew.push (x : SysNode) (s : NodeSkew) : NodeSkew :=
  match s with
  | .cons w1 t1 (.cons w2 t2 rest) =>
    if w1 == w2 then .cons (w1 + w2 + 1) (.node x t1 t2) rest
    else .cons 1 (.node x .tip .tip) s
  | _ => .cons 1 (.node x .tip .tip) s

@[circuit_noinline]
def NodeSkew.ofList : SysNodeList → NodeSkew
  | .nil => .nil
  | .cons x xs => NodeSkew.push x (NodeSkew.ofList xs)

/-! Refinement: a well-formed list of trees denotes the concatenation of their preorders. -/

def NodeTree.elems : NodeTree → List SysNode
  | .tip => []
  | .node v l r => v :: (l.elems ++ r.elems)

def NodeTree.Perfect : NodeTree → Nat → Prop
  | .tip, w => w = 0
  | .node _ l r, w => ∃ c, w = c + c + 1 ∧ l.Perfect c ∧ r.Perfect c

theorem NodeTree.length_elems : ∀ (t : NodeTree) (w : Nat), t.Perfect w → t.elems.length = w
  | .tip, _, h => by simp_all [NodeTree.Perfect, NodeTree.elems]
  | .node _ l r, _, ⟨c, hw, hl, hr⟩ => by
    simp [NodeTree.elems, l.length_elems c hl, r.length_elems c hr, hw]

theorem NodeTree.get_eq : ∀ (t : NodeTree) (w i : Nat), t.Perfect w → i < w →
    NodeTree.get w t i = t.elems.getD i (.const 0)
  | .tip, _, _, h, hi => by simp [NodeTree.Perfect] at h; omega
  | .node v _ _, _, 0, _, _ => by simp [NodeTree.get, NodeTree.elems]
  | .node _ l r, w, i + 1, ⟨c, hw, hl, hr⟩, hi => by
    have hc : w / 2 = c := by omega
    have hll := l.length_elems c hl
    simp only [NodeTree.get, hc, NodeTree.elems, List.getD_cons_succ]
    by_cases h : i < c
    · simp only [h, ↓reduceIte]
      rw [l.get_eq c i hl h, getD_app_left (by omega)]
    · simp only [h, ↓reduceIte]
      rw [r.get_eq c (i - c) hr (by omega), getD_app_right (by omega),
        hll]

def NodeSkew.elems : NodeSkew → List SysNode
  | .nil => []
  | .cons _ t rest => t.elems ++ rest.elems

def NodeSkew.Wf : NodeSkew → Prop
  | .nil => True
  | .cons w t rest => t.Perfect w ∧ rest.Wf

theorem NodeSkew.get_eq : ∀ (s : NodeSkew) (i : Nat), s.Wf → s.get i = s.elems.getD i (.const 0)
  | .nil, _, _ => by simp [NodeSkew.get, NodeSkew.elems]
  | .cons w t rest, i, ⟨ht, hr⟩ => by
    have hl := t.length_elems w ht
    simp only [NodeSkew.get, NodeSkew.elems]
    by_cases h : i < w
    · simp only [h, ↓reduceIte]
      rw [t.get_eq w i ht h, getD_app_left (by omega)]
    · simp only [h, ↓reduceIte]
      rw [rest.get_eq (i - w) hr, getD_app_right (by omega), hl]

theorem NodeSkew.push_spec (x : SysNode) (s : NodeSkew) (h : s.Wf) :
    (NodeSkew.push x s).Wf ∧ (NodeSkew.push x s).elems = x :: s.elems := by
  have leaf : (NodeTree.node x .tip .tip).Perfect 1 := ⟨0, rfl, rfl, rfl⟩
  unfold NodeSkew.push
  split
  · rename_i w1 t1 w2 t2 rest
    obtain ⟨h1, h2, hr⟩ := h
    by_cases he : w1 = w2
    · subst he
      simp only [beq_self_eq_true, ite_true]
      exact ⟨⟨⟨w1, rfl, h1, h2⟩, hr⟩, by simp [NodeSkew.elems, NodeTree.elems]⟩
    · have hb : (w1 == w2) = false := by simp [he]
      simp only [hb]
      exact ⟨⟨leaf, h1, h2, hr⟩, by simp [NodeSkew.elems, NodeTree.elems]⟩
  · exact ⟨⟨leaf, h⟩, by simp [NodeSkew.elems, NodeTree.elems]⟩

def NodeSkew.model : SysNodeList → List SysNode
  | .nil => []
  | .cons x xs => x :: NodeSkew.model xs

theorem NodeSkew.ofList_spec (xs : SysNodeList) :
    (NodeSkew.ofList xs).Wf ∧ (NodeSkew.ofList xs).elems = NodeSkew.model xs := by
  induction xs with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    have h := NodeSkew.push_spec x _ ih.1
    exact ⟨h.1, by rw [NodeSkew.ofList, h.2, ih.2]; rfl⟩

theorem NodeSkew.get_ofList (xs : SysNodeList) (i : Nat) :
    (NodeSkew.ofList xs).get i = CompressWrapPure.sysNodeLookup xs i := by
  rw [NodeSkew.get_eq _ _ (NodeSkew.ofList_spec xs).1, (NodeSkew.ofList_spec xs).2]
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp only [NodeSkew.model, List.getD_cons_zero, CompressWrapPure.sysNodeLookup]
    | succ k => simp only [NodeSkew.model, List.getD_cons_succ, ih, CompressWrapPure.sysNodeLookup]

theorem sysNodeLookup_eq_trie (nodes : SysNodeList) (i : Nat) :
    CompressWrapPure.sysNodeLookup nodes i = (NodeSkew.ofList nodes).get i :=
  (NodeSkew.get_ofList nodes i).symm

inductive NatTree where
  | tip
  | node (v : Nat) (l r : NatTree)

/-- Element `i` of a perfect tree of `w` elements in preorder (root, then the left subtree, then
the right subtree, each of `w / 2` elements). -/
@[circuit_noinline]
def NatTree.get : Nat → NatTree → Nat → Nat
  | _, .tip, _ => 0
  | _, .node v _ _, 0 => v
  | w, .node _ l r, i + 1 =>
    let c := w / 2
    if i < c then NatTree.get c l i else NatTree.get c r (i - c)
termination_by structural _ t => t

inductive NatSkew where
  | nil
  | cons (w : Nat) (t : NatTree) (rest : NatSkew)

@[circuit_noinline]
def NatSkew.get : NatSkew → Nat → Nat
  | .nil, _ => 0
  | .cons w t rest, i => if i < w then NatTree.get w t i else NatSkew.get rest (i - w)

/-- Merges the two leading trees under `x` when they have equal size, else starts a new
one-element tree; either way at most one tree node and one spine cell are allocated. -/
def NatSkew.push (x : Nat) (s : NatSkew) : NatSkew :=
  match s with
  | .cons w1 t1 (.cons w2 t2 rest) =>
    if w1 == w2 then .cons (w1 + w2 + 1) (.node x t1 t2) rest
    else .cons 1 (.node x .tip .tip) s
  | _ => .cons 1 (.node x .tip .tip) s

@[circuit_noinline]
def NatSkew.ofList : NatList → NatSkew
  | .nil => .nil
  | .cons x xs => NatSkew.push x (NatSkew.ofList xs)

/-! Refinement: a well-formed list of trees denotes the concatenation of their preorders. -/

def NatTree.elems : NatTree → List Nat
  | .tip => []
  | .node v l r => v :: (l.elems ++ r.elems)

def NatTree.Perfect : NatTree → Nat → Prop
  | .tip, w => w = 0
  | .node _ l r, w => ∃ c, w = c + c + 1 ∧ l.Perfect c ∧ r.Perfect c

theorem NatTree.length_elems : ∀ (t : NatTree) (w : Nat), t.Perfect w → t.elems.length = w
  | .tip, _, h => by simp_all [NatTree.Perfect, NatTree.elems]
  | .node _ l r, _, ⟨c, hw, hl, hr⟩ => by
    simp [NatTree.elems, l.length_elems c hl, r.length_elems c hr, hw]

theorem NatTree.get_eq : ∀ (t : NatTree) (w i : Nat), t.Perfect w → i < w →
    NatTree.get w t i = t.elems.getD i 0
  | .tip, _, _, h, hi => by simp [NatTree.Perfect] at h; omega
  | .node v _ _, _, 0, _, _ => by simp [NatTree.get, NatTree.elems]
  | .node _ l r, w, i + 1, ⟨c, hw, hl, hr⟩, hi => by
    have hc : w / 2 = c := by omega
    have hll := l.length_elems c hl
    simp only [NatTree.get, hc, NatTree.elems, List.getD_cons_succ]
    by_cases h : i < c
    · simp only [h, ↓reduceIte]
      rw [l.get_eq c i hl h, getD_app_left (by omega)]
    · simp only [h, ↓reduceIte]
      rw [r.get_eq c (i - c) hr (by omega), getD_app_right (by omega),
        hll]

def NatSkew.elems : NatSkew → List Nat
  | .nil => []
  | .cons _ t rest => t.elems ++ rest.elems

def NatSkew.Wf : NatSkew → Prop
  | .nil => True
  | .cons w t rest => t.Perfect w ∧ rest.Wf

theorem NatSkew.get_eq : ∀ (s : NatSkew) (i : Nat), s.Wf → s.get i = s.elems.getD i 0
  | .nil, _, _ => by simp [NatSkew.get, NatSkew.elems]
  | .cons w t rest, i, ⟨ht, hr⟩ => by
    have hl := t.length_elems w ht
    simp only [NatSkew.get, NatSkew.elems]
    by_cases h : i < w
    · simp only [h, ↓reduceIte]
      rw [t.get_eq w i ht h, getD_app_left (by omega)]
    · simp only [h, ↓reduceIte]
      rw [rest.get_eq (i - w) hr, getD_app_right (by omega), hl]

theorem NatSkew.push_spec (x : Nat) (s : NatSkew) (h : s.Wf) :
    (NatSkew.push x s).Wf ∧ (NatSkew.push x s).elems = x :: s.elems := by
  have leaf : (NatTree.node x .tip .tip).Perfect 1 := ⟨0, rfl, rfl, rfl⟩
  unfold NatSkew.push
  split
  · rename_i w1 t1 w2 t2 rest
    obtain ⟨h1, h2, hr⟩ := h
    by_cases he : w1 = w2
    · subst he
      simp only [beq_self_eq_true, ite_true]
      exact ⟨⟨⟨w1, rfl, h1, h2⟩, hr⟩, by simp [NatSkew.elems, NatTree.elems]⟩
    · have hb : (w1 == w2) = false := by simp [he]
      simp only [hb]
      exact ⟨⟨leaf, h1, h2, hr⟩, by simp [NatSkew.elems, NatTree.elems]⟩
  · exact ⟨⟨leaf, h⟩, by simp [NatSkew.elems, NatTree.elems]⟩

def NatSkew.model : NatList → List Nat
  | .nil => []
  | .cons x xs => x :: NatSkew.model xs

theorem NatSkew.ofList_spec (xs : NatList) :
    (NatSkew.ofList xs).Wf ∧ (NatSkew.ofList xs).elems = NatSkew.model xs := by
  induction xs with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    have h := NatSkew.push_spec x _ ih.1
    exact ⟨h.1, by rw [NatSkew.ofList, h.2, ih.2]; rfl⟩

theorem NatSkew.get_ofList (xs : NatList) (i : Nat) :
    (NatSkew.ofList xs).get i = StarkWire.vkGet xs i := by
  rw [NatSkew.get_eq _ _ (NatSkew.ofList_spec xs).1, (NatSkew.ofList_spec xs).2]
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp only [NatSkew.model, List.getD_cons_zero, StarkWire.vkGet]
    | succ k => simp only [NatSkew.model, List.getD_cons_succ, ih, StarkWire.vkGet]

theorem vkGet_eq_trie (ds : NatList) (i : Nat) :
    StarkWire.vkGet ds i = (NatSkew.ofList ds).get i :=
  (NatSkew.get_ofList ds i).symm

private theorem beq_false_of_ne {a : Nat} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hb : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-! An indexed Braun trie for the opened-value lists. Index `0` sits at the root; index `i + 1`
descends left at `i / 2` when `i` is even and right otherwise. -/

inductive ExtTrie where
  | leaf
  | node (v : ExtGl) (l r : ExtTrie)

@[circuit_noinline]
def ExtTrie.get : ExtTrie → Nat → ExtGl
  | .leaf, _ => extZero
  | .node v _ _, 0 => v
  | .node _ l r, i + 1 =>
    match Nat.beq (i % 2) 0 with
    | true => ExtTrie.get l (i / 2)
    | false => ExtTrie.get r (i / 2)

@[circuit_noinline]
def ExtTrie.cons (x : ExtGl) : ExtTrie → ExtTrie
  | .leaf => .node x .leaf .leaf
  | .node v l r => .node x (ExtTrie.cons v r) l

@[circuit_noinline]
def ExtTrie.ofList : ExtGlList → ExtTrie
  | .nil => .leaf
  | .cons x xs => ExtTrie.cons x (ExtTrie.ofList xs)

theorem ExtTrie.get_cons_zero (x : ExtGl) (t : ExtTrie) : (ExtTrie.cons x t).get 0 = x := by
  cases t <;> rfl

theorem ExtTrie.get_cons_succ (x : ExtGl) (t : ExtTrie) (i : Nat) :
    (ExtTrie.cons x t).get (i + 1) = t.get i := by
  induction t generalizing x i with
  | leaf =>
    show (match Nat.beq (i % 2) 0 with
      | true => ExtTrie.get .leaf (i / 2) | false => ExtTrie.get .leaf (i / 2)) = ExtTrie.get .leaf i
    cases Nat.beq (i % 2) 0 <;> rfl
  | node v l r _ ihr =>
    show (match Nat.beq (i % 2) 0 with
      | true => (ExtTrie.cons v r).get (i / 2) | false => l.get (i / 2)) =
      (ExtTrie.node v l r).get i
    cases i with
    | zero => simp [ExtTrie.get_cons_zero, ExtTrie.get]
    | succ k =>
      by_cases hk : k % 2 = 0
      · have h1 : Nat.beq ((k + 1) % 2) 0 = false := beq_false_of_ne (by omega)
        have h2 : (k + 1) / 2 = k / 2 := by omega
        have h3 : Nat.beq (k % 2) 0 = true := by rw [hk]; rfl
        simp only [h1, h2, ExtTrie.get, h3]
      · have h1 : Nat.beq ((k + 1) % 2) 0 = true := by
          rw [show (k + 1) % 2 = 0 by omega]; rfl
        have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
        have h3 : Nat.beq (k % 2) 0 = false := beq_false_of_ne hk
        simp only [h1, h2, ihr, ExtTrie.get, h3]

theorem ExtTrie.get_ofList (xs : ExtGlList) (i : Nat) :
    (ExtTrie.ofList xs).get i = CompressWrapPure.extGlListLookup xs i := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [ExtTrie.ofList, ExtTrie.get_cons_zero, CompressWrapPure.extGlListLookup]
    | succ k => simp [ExtTrie.ofList, ExtTrie.get_cons_succ, ih, CompressWrapPure.extGlListLookup]

theorem extGlListLookup_eq_trie (xs : ExtGlList) (i : Nat) :
    CompressWrapPure.extGlListLookup xs i = (ExtTrie.ofList xs).get i :=
  (ExtTrie.get_ofList xs i).symm

/-! The BLAKE3 block loop takes a fuel bound only for termination. `blake3HashBytesWithCv`
computes it as `byteListLen bytes + 1`, one row per input byte. `blake3HashBlocksL` uses a
list as its fuel instead and drops one cons per block, so passing `.cons 0 bytes` gives the
same bound while walking one node per 64-byte block. -/

@[circuit_noinline]
def blake3HashBlocksL (keyCv : Digest32) (baseFlag : UInt32) :
    ByteList → ByteList → Nat → UInt32 → UInt32 → Digest32 → LayerStack → LayerStack
  | .nil, _, _, _, _, _, layer => layer
  | .cons _ fuel, input, blockNo, ctrLo, ctrHi, cv, layer =>
    let taken := takeBlock64 input
    let empty := match taken.rest with | .nil => 1 | .cons _ _ => 0
    let at15 := if blockNo == 15 then 1 else 0
    let startFlag := if blockNo == 0 then 1 else 0
    let endFlag := if empty == 1 || at15 == 1 then 2 else 0
    let isChunk0 := if ctrLo.toNat == 0 && ctrHi.toNat == 0 then 1 else 0
    let rootFlag := if empty == 1 && isChunk0 == 1 then 8 else 0
    let flags := u32AddFast baseFlag (u32OfNatMod (startFlag + endFlag + rootFlag))
    let digest := blake3Compress cv taken.block ctrLo ctrHi (u32OfNatMod taken.len) flags
    if empty == 1 then
      .push layer digest
    else if at15 == 1 then
      let nextLo := u32AddFast ctrLo (u32Lit 1)
      let nextHi := if nextLo.toNat == 0 then u32AddFast ctrHi (u32Lit 1) else ctrHi
      blake3HashBlocksL keyCv baseFlag fuel taken.rest 0 nextLo nextHi keyCv (.push layer digest)
    else
      blake3HashBlocksL keyCv baseFlag fuel taken.rest (blockNo + 1) ctrLo ctrHi digest layer
termination_by structural fuel => fuel

theorem blake3HashBlocksL_eq_fuel (keyCv : Digest32) (baseFlag : UInt32) (fuel input : ByteList)
    (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack) :
    blake3HashBlocksL keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer =
      blake3HashBlocksFuel keyCv baseFlag (byteListLen fuel) input blockNo ctrLo ctrHi cv layer := by
  induction fuel generalizing input blockNo ctrLo ctrHi cv layer with
  | nil => simp [blake3HashBlocksL, byteListLen, blake3HashBlocksFuel]
  | cons b fuel ih =>
    rw [blake3HashBlocksL, byteListLen, Nat.add_comm 1 (byteListLen fuel), blake3HashBlocksFuel]
    simp only [ih]
    rfl

/-- The equation through which `blake3HashBytesWithCv` compiles to `blake3HashBlocksL`. -/
theorem blake3HashBytesWithCv_eq_blocksL (keyCv : Digest32) (baseFlag : UInt32) (bytes : ByteList) :
    blake3HashBytesWithCv keyCv baseFlag bytes =
      let layer := blake3HashBlocksL keyCv baseFlag (.cons 0 bytes) bytes 0 (u32Lit 0) (u32Lit 0)
        keyCv .nil
      blake3CompressLayerFuel keyCv baseFlag (layerStackDepth layer + 1) layer := by
  simp only [blake3HashBytesWithCv, blake3HashBlocksL_eq_fuel, byteListLen, Nat.add_comm]

/-! `sysNodeHasS2` shares one alternative between `add`, `sub` and `mul`. Inlined into each arm,
its child lookups merge into sends whose enable sums selectors of all three arms, which the
tiling export's boolean-enable certificates cannot decide. Routing the shared alternative
through one non-inlined function leaves a single send whose enable is the sum of the three
constructor selectors, a one-hot sum. -/

@[circuit_noinline]
def sysBinHasS2 (s2s : NatList) (idx a b : Nat) : Nat :=
  if vkPrior s2s idx a == 1 || vkPrior s2s idx b == 1 then 1 else 0

def sysNodeHasS2Split (nd : SysNode) (s2s : NatList) (idx : Nat) : Nat :=
  match nd with
  | .var s _ _ => if s == 2 then 1 else 0
  | .add a b => sysBinHasS2 s2s idx a b
  | .sub a b => sysBinHasS2 s2s idx a b
  | .mul a b => sysBinHasS2 s2s idx a b
  | .neg a => vkPrior s2s idx a
  | _ => 0

theorem sysNodeHasS2_eq_split (nd : SysNode) (s2s : NatList) (idx : Nat) :
    sysNodeHasS2 nd s2s idx = sysNodeHasS2Split nd s2s idx := by
  cases nd <;> rfl

/-! Word-level MMCS leaf hash. `v6MerkleLeafHashChecked` serialises every opened `u64` into eight
byte cells and then re-packs them into BLAKE3 message words. Since every `u64` is exactly two
little-endian `UInt32` words and the byte stream is 8-byte aligned, the 64-byte blocks can be
read straight from the rows: `U64Cursor` walks the rows, and each block takes eight `u64`s.
`v6MerkleLeafHashChecked_eq_words` is the equation through which `v6MerkleLeafHashChecked`
compiles to this loop. -/

/-- The next `u64` of a row stream (`found = 1`) and the stream after it; `found = 0` once the
stream is exhausted. -/
structure U64Cursor where
  found : Nat
  x : U64Bytes
  row : U64List
  rows : U64ListList
  deriving BEq, DecidableEq, Repr

/-- The first `u64` of `row` followed by `rows`, skipping empty rows. -/
@[circuit_noinline]
def u64CursorNext (row : U64List) (rows : U64ListList) : U64Cursor :=
  match row with
  | .cons x rest => { found := 1, x := x, row := rest, rows := rows }
  | .nil =>
    match rows with
    | .nil => { found := 0, x := u64Zero, row := .nil, rows := .nil }
    | .cons r rest => u64CursorNext r rest
termination_by structural rows

/-- `u64CursorNext` with its first step inlined, so that a call is made only at a row's end. -/
@[circuit_inline]
def u64CursorStep (row : U64List) (rows : U64ListList) : U64Cursor :=
  match row with
  | .cons x rest => { found := 1, x := x, row := rest, rows := rows }
  | .nil => u64CursorNext .nil rows

theorem u64CursorStep_eq (row : U64List) (rows : U64ListList) :
    u64CursorStep row rows = u64CursorNext row rows := by
  cases row with
  | nil => rfl
  | cons x rest => simp [u64CursorStep, u64CursorNext]

/-- The two little-endian message words of the cursor's `u64` (zero once exhausted). -/
structure U64WordsOut where
  lo : UInt32
  hi : UInt32
  got : Nat
  next : U64Cursor
  deriving BEq, DecidableEq, Repr

/-- The bytes are read as `c.x.bi` rather than through a `let x := c.x`: IxCC's ingress mode
check infers the type of every subterm with the kernel, and under that `let` checking the
`byteWord4_lt` bounds exhausts its fuel. -/
@[circuit_noinline]
def takeU64Words (c : U64Cursor) : U64WordsOut :=
  if c.found == 1 then
    { lo := u32OfNatSmall
          (c.x.b0 % 256 + c.x.b1 % 256 * 256 + c.x.b2 % 256 * 65536 + c.x.b3 % 256 * 16777216)
          (byteWord4_lt c.x.b0 c.x.b1 c.x.b2 c.x.b3)
      hi := u32OfNatSmall
          (c.x.b4 % 256 + c.x.b5 % 256 * 256 + c.x.b6 % 256 * 65536 + c.x.b7 % 256 * 16777216)
          (byteWord4_lt c.x.b4 c.x.b5 c.x.b6 c.x.b7)
      got := 8
      next := u64CursorStep c.row c.rows }
  else
    { lo := u32Lit 0, hi := u32Lit 0, got := 0, next := c }

/-- Result of reading up to eight `u64`s into one `Block16`. -/
structure U64BlockOut where
  block : Block16
  len : Nat
  rest : U64Cursor
  deriving BEq, DecidableEq, Repr

/-- Read up to eight `u64`s (16 LE `UInt32` words, zero-padded) from `c`. -/
@[circuit_noinline]
def takeU64Block (c : U64Cursor) : U64BlockOut :=
  let t0 := takeU64Words c;       let t1 := takeU64Words t0.next
  let t2 := takeU64Words t1.next; let t3 := takeU64Words t2.next
  let t4 := takeU64Words t3.next; let t5 := takeU64Words t4.next
  let t6 := takeU64Words t5.next; let t7 := takeU64Words t6.next
  { block :=
      { m0 := t0.lo, m1 := t0.hi, m2 := t1.lo, m3 := t1.hi
        m4 := t2.lo, m5 := t2.hi, m6 := t3.lo, m7 := t3.hi
        m8 := t4.lo, m9 := t4.hi, m10 := t5.lo, m11 := t5.hi
        m12 := t6.lo, m13 := t6.hi, m14 := t7.lo, m15 := t7.hi }
    len := t0.got + t1.got + t2.got + t3.got + t4.got + t5.got + t6.got + t7.got
    rest := t7.next }

/-- `blake3HashBlocksFuel` over a `u64` row stream instead of its byte serialisation. -/
@[circuit_noinline]
def blake3HashU64Blocks (keyCv : Digest32) (baseFlag : UInt32) :
    Nat → U64Cursor → Nat → UInt32 → UInt32 → Digest32 → LayerStack → LayerStack
  | 0, _, _, _, _, _, layer => layer
  | fuel + 1, input, blockNo, ctrLo, ctrHi, cv, layer =>
    let taken := takeU64Block input
    let empty := if taken.rest.found == 1 then 0 else 1
    let at15 := if blockNo == 15 then 1 else 0
    let startFlag := if blockNo == 0 then 1 else 0
    let endFlag := if empty == 1 || at15 == 1 then 2 else 0
    let isChunk0 := if ctrLo.toNat == 0 && ctrHi.toNat == 0 then 1 else 0
    let rootFlag := if empty == 1 && isChunk0 == 1 then 8 else 0
    let flags := u32AddFast baseFlag (u32OfNatMod (startFlag + endFlag + rootFlag))
    let digest := blake3Compress cv taken.block ctrLo ctrHi (u32OfNatMod taken.len) flags
    if empty == 1 then
      .push layer digest
    else if at15 == 1 then
      let nextLo := u32AddFast ctrLo (u32Lit 1)
      let nextHi := if nextLo.toNat == 0 then u32AddFast ctrHi (u32Lit 1) else ctrHi
      blake3HashU64Blocks keyCv baseFlag fuel taken.rest 0 nextLo nextHi keyCv (.push layer digest)
    else
      blake3HashU64Blocks keyCv baseFlag fuel taken.rest (blockNo + 1) ctrLo ctrHi digest layer
termination_by structural fuel => fuel

/-- Canonicity of every `u64` of the rows (as `flattenRowsChecked.ok`) and their number. -/
structure RowsCheckOut where
  ok : Nat
  count : Nat
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def rowCheckCount (row : U64List) : RowsCheckOut :=
  match row with
  | .nil => { ok := 1, count := 0 }
  | .cons x rest =>
    let r := rowCheckCount rest
    { ok := if glLtPBytes x == 1 && r.ok == 1 then 1 else 0, count := r.count + 1 }
termination_by structural row

@[circuit_noinline]
def rowsCheckCount (rows : U64ListList) : RowsCheckOut :=
  match rows with
  | .nil => { ok := 1, count := 0 }
  | .cons r rest =>
    let t := rowsCheckCount rest
    let rr := rowCheckCount r
    { ok := if rr.ok == 1 && t.ok == 1 then 1 else 0, count := rr.count + t.count }
termination_by structural rows

/-! Refinement: the cursor denotes the byte stream `flattenRowsChecked` builds. -/

/-- The bytes still to be read from `c`. -/
def cursorBytes (c : U64Cursor) : ByteList :=
  if c.found == 1 then u64BytesOnto c.x (u64ListOnto c.row (flattenRowsChecked c.rows).bytes)
  else .nil

/-- The bytes still to be read once the low word of `c`'s `u64` is taken. -/
def cursorMid (c : U64Cursor) : ByteList :=
  if c.found == 1 then
    .cons c.x.b4 (.cons c.x.b5 (.cons c.x.b6 (.cons c.x.b7
      (u64ListOnto c.row (flattenRowsChecked c.rows).bytes))))
  else .nil

/-- Half of `(takeU64Words c).got`: the bytes in each of its two words. -/
def cursorHalf (c : U64Cursor) : Nat := if c.found == 1 then 4 else 0

theorem flattenRowChecked_bytes (row : U64List) (tail : ByteList) :
    (flattenRowChecked row tail).bytes = u64ListOnto row tail := by
  induction row with
  | nil => simp [flattenRowChecked, u64ListOnto]
  | cons x rest ih => simp [flattenRowChecked, u64ListOnto, ih]

theorem flattenRowsChecked_bytes_cons (r : U64List) (rest : U64ListList) :
    (flattenRowsChecked (.cons r rest)).bytes =
      u64ListOnto r (flattenRowsChecked rest).bytes := by
  simp [flattenRowsChecked, flattenRowChecked_bytes]

theorem cursorBytes_next (row : U64List) (rows : U64ListList) :
    cursorBytes (u64CursorNext row rows) = u64ListOnto row (flattenRowsChecked rows).bytes := by
  induction rows generalizing row with
  | nil =>
    cases row with
    | nil => simp [u64CursorNext, cursorBytes, u64ListOnto, flattenRowsChecked]
    | cons x rest => simp [u64CursorNext, cursorBytes, u64ListOnto]
  | cons r rest ih =>
    cases row with
    | nil => simp [u64CursorNext, u64ListOnto, ih, flattenRowsChecked_bytes_cons]
    | cons x xs => simp [u64CursorNext, cursorBytes, u64ListOnto]

theorem takeU32Word_cursorBytes (c : U64Cursor) :
    takeU32Word (cursorBytes c) =
      { word := (takeU64Words c).lo, got := cursorHalf c, rest := cursorMid c } := by
  unfold cursorBytes cursorMid cursorHalf takeU64Words
  by_cases h : c.found == 1
  · simp [h, u64BytesOnto, takeU32Word]
  · simp [h, takeU32Word]

theorem takeU32Word_cursorMid (c : U64Cursor) :
    takeU32Word (cursorMid c) =
      { word := (takeU64Words c).hi, got := cursorHalf c,
        rest := cursorBytes (takeU64Words c).next } := by
  unfold cursorMid cursorHalf takeU64Words
  by_cases h : c.found == 1
  · simp [h, takeU32Word, u64CursorStep_eq, cursorBytes_next]
  · simp [h, takeU32Word, cursorBytes]

theorem takeU64Words_got (c : U64Cursor) :
    (takeU64Words c).got = cursorHalf c + cursorHalf c := by
  unfold takeU64Words cursorHalf
  by_cases h : c.found == 1 <;> simp [h]

theorem takeBlock64_cursorBytes (c : U64Cursor) :
    takeBlock64 (cursorBytes c) =
      { block := (takeU64Block c).block, len := (takeU64Block c).len,
        rest := cursorBytes (takeU64Block c).rest } := by
  simp only [takeBlock64, takeU64Block]
  simp only [takeU32Word_cursorBytes, takeU32Word_cursorMid]
  simp only [takeU64Words_got, BlockTakeResult.mk.injEq, true_and, and_true]
  omega

theorem byteListLen_u64BytesOnto (x : U64Bytes) (tail : ByteList) :
    byteListLen (u64BytesOnto x tail) = 8 + byteListLen tail := by
  simp [u64BytesOnto, byteListLen]; omega

theorem byteListLen_u64ListOnto (row : U64List) (tail : ByteList) :
    byteListLen (u64ListOnto row tail) = 8 * (rowCheckCount row).count + byteListLen tail := by
  induction row with
  | nil => simp [u64ListOnto, rowCheckCount]
  | cons x rest ih => simp [u64ListOnto, rowCheckCount, byteListLen_u64BytesOnto, ih]; omega

theorem byteListLen_flattenRowsChecked (rows : U64ListList) :
    byteListLen (flattenRowsChecked rows).bytes = 8 * (rowsCheckCount rows).count := by
  induction rows with
  | nil => simp [flattenRowsChecked, rowsCheckCount, byteListLen]
  | cons r rest ih =>
    simp [flattenRowsChecked_bytes_cons, rowsCheckCount, byteListLen_u64ListOnto, ih]; omega

theorem cursorLen_next (c : U64Cursor) :
    byteListLen (cursorBytes (takeU64Words c).next) + cursorHalf c + cursorHalf c =
      byteListLen (cursorBytes c) := by
  unfold takeU64Words cursorHalf
  by_cases h : c.found == 1
  · simp only [h, ite_true, u64CursorStep_eq, cursorBytes_next]
    simp [cursorBytes, h, byteListLen_u64BytesOnto]; omega
  · simp [h]

theorem takeU64Block_rest_len (c : U64Cursor) (h : (takeU64Block c).rest.found == 1) :
    byteListLen (cursorBytes (takeU64Block c).rest) + 8 ≤ byteListLen (cursorBytes c) := by
  by_cases hc : c.found == 1
  · have e := fun d => cursorLen_next d
    simp only [takeU64Block] at h ⊢
    have h0 := e c
    have h1 := e (takeU64Words c).next
    have h2 := e (takeU64Words (takeU64Words c).next).next
    have h3 := e (takeU64Words (takeU64Words (takeU64Words c).next).next).next
    have h4 := e (takeU64Words (takeU64Words (takeU64Words (takeU64Words c).next).next).next).next
    have h5 := e (takeU64Words (takeU64Words (takeU64Words (takeU64Words
      (takeU64Words c).next).next).next).next).next
    have h6 := e (takeU64Words (takeU64Words (takeU64Words (takeU64Words (takeU64Words
      (takeU64Words c).next).next).next).next).next).next
    have h7 := e (takeU64Words (takeU64Words (takeU64Words (takeU64Words (takeU64Words
      (takeU64Words (takeU64Words c).next).next).next).next).next).next).next
    have hh : cursorHalf c = 4 := by simp [cursorHalf, hc]
    omega
  · have hn : ∀ d : U64Cursor, ¬ (d.found == 1) = true → (takeU64Words d).next = d := by
      intro d hd; simp [takeU64Words, hd]
    simp only [takeU64Block, hn c hc] at h
    exact absurd h hc

theorem blake3HashBlocksFuel_cursor (keyCv : Digest32) (baseFlag : UInt32) :
    ∀ (f f' : Nat) (c : U64Cursor) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32)
      (layer : LayerStack),
      byteListLen (cursorBytes c) < 8 * f → byteListLen (cursorBytes c) < 8 * f' →
      blake3HashBlocksFuel keyCv baseFlag f (cursorBytes c) blockNo ctrLo ctrHi cv layer =
        blake3HashU64Blocks keyCv baseFlag f' c blockNo ctrLo ctrHi cv layer := by
  intro f
  induction f with
  | zero => intro f' c _ _ _ _ _ h; omega
  | succ k ih =>
    intro f' c blockNo ctrLo ctrHi cv layer hf hf'
    cases f' with
    | zero => omega
    | succ k' =>
      rw [blake3HashBlocksFuel, blake3HashU64Blocks]
      simp only [takeBlock64_cursorBytes]
      by_cases hr : (takeU64Block c).rest.found == 1
      · have hl := takeU64Block_rest_len c hr
        have hA : byteListLen (cursorBytes (takeU64Block c).rest) < 8 * k := by omega
        have hB : byteListLen (cursorBytes (takeU64Block c).rest) < 8 * k' := by omega
        simp only [ih k' _ _ _ _ _ _ hA hB]
        have hc : cursorBytes (takeU64Block c).rest =
            u64BytesOnto (takeU64Block c).rest.x (u64ListOnto (takeU64Block c).rest.row
              (flattenRowsChecked (takeU64Block c).rest.rows).bytes) := by
          simp [cursorBytes, hr]
        simp only [hc, u64BytesOnto, hr]
        rfl
      · have hc : cursorBytes (takeU64Block c).rest = .nil := by simp [cursorBytes, hr]
        simp [hc, hr]

/-- The equation through which `v6MerkleLeafHashChecked` compiles to `blake3HashU64Blocks`. -/
theorem v6MerkleLeafHashChecked_eq_words (rows : U64ListList) :
    v6MerkleLeafHashChecked rows =
      let chk := rowsCheckCount rows
      let layer := blake3HashU64Blocks v6MerkleLeafCv (u32Lit 64) (chk.count + 1)
        (u64CursorNext .nil rows) 0 (u32Lit 0) (u32Lit 0) v6MerkleLeafCv .nil
      { ok := chk.ok
        digest := digest32ToDigestBytes
          (blake3CompressLayerFuel v6MerkleLeafCv (u32Lit 64) (layerStackDepth layer + 1)
            layer) } := by
  have hok : ∀ rows : U64ListList, (flattenRowsChecked rows).ok = (rowsCheckCount rows).ok := by
    have hrow : ∀ (row : U64List) (tail : ByteList),
        (flattenRowChecked row tail).ok = (rowCheckCount row).ok := by
      intro row tail
      induction row with
      | nil => simp [flattenRowChecked, rowCheckCount]
      | cons x rest ih => simp [flattenRowChecked, rowCheckCount, ih]
    intro rows
    induction rows with
    | nil => simp [flattenRowsChecked, rowsCheckCount]
    | cons r rest ih => simp [flattenRowsChecked, rowsCheckCount, hrow, ih]
  have hstart : cursorBytes (u64CursorNext .nil rows) = (flattenRowsChecked rows).bytes := by
    rw [cursorBytes_next]; rfl
  have hlen := byteListLen_flattenRowsChecked rows
  simp only [v6MerkleLeafHashChecked, blake3HashBytesWithCv, hok]
  rw [← hstart, blake3HashBlocksFuel_cursor v6MerkleLeafCv (u32Lit 64) _ ((rowsCheckCount rows).count + 1)
    _ _ _ _ _ _ (by rw [hstart]; omega) (by rw [hstart]; omega)]

/-- `(definition, equation theorem)` pairs to substitute into the `equations` list of an
`ix-compile --equations-out` sidecar; the theorems must be in the compiled closure. -/
def equationOverrides : List (String × String) :=
  [("CompressWrapPure.sysNodeLookup", "CompressionFastLookup.sysNodeLookup_eq_trie"),
   ("StarkWire.vkGet", "CompressionFastLookup.vkGet_eq_trie"),
   ("CompressWrapPure.extGlListLookup", "CompressionFastLookup.extGlListLookup_eq_trie"),
   ("StarkWire.blake3HashBytesWithCv", "CompressionFastLookup.blake3HashBytesWithCv_eq_blocksL"),
   ("StarkWire.sysNodeHasS2", "CompressionFastLookup.sysNodeHasS2_eq_split"),
   ("StarkWire.v6MerkleLeafHashChecked", "CompressionFastLookup.v6MerkleLeafHashChecked_eq_words")]

end CompressionFastLookup
