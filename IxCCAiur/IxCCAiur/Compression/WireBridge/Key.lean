import IxCCAiur.Compression.WireBridge.Lists

/-! # The verifying-key decoders (`WireBridge.Key`)

`StarkWire.readSystem` and CertiFRI's `Wire.key` (the raw key decoder behind `decodeKey`) read the
same dense `v6` key layout `7`. They do not accept the same byte strings:

* the mirror accepts a large constant (node tag `1`) below `2 ^ 16`, which CertiFRI rejects as
  having a small encoding (`readSystem_accepts_short_big_const`);
* the mirror rejects keys CertiFRI's raw decoder reads: a preprocessed commitment with other
  than one root, a non-power-of-two fixed height, a lookup group size outside `1..8`, a fixed
  width that is zero exactly when the height is not, preprocessed indices out of rank order,
  and an operand that is not an earlier node. `decodeKey` rejects all of these too, except a
  zero width under a nonzero height, which `Key.check` does not test.

So the agreement proved here is on keys both accept: `readSystem_key` shows that when the
mirror accepts the bytes of `b` and CertiFRI's `key` decodes `b` to `k`, the mirror's key is `k`
field by field (`SysKeyRel`): the parameters with the pinning flag, every circuit's sizes, nodes,
constraint roots and lookups, the derived lookup-trace width, the preprocessed commitment and
the preprocessed indices. `readSystem_decodeKey` restates it for `decodeKey`, the decoder of the
pinned verifier. The key of a deployment is a fixed public constant, so `decodeKey b = some k` is
a check of that one key.

The mirror does not keep the key's lookup prefix length nor its `vk_digest` field (only as
transcript limbs); neither enters `SysKeyRel`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder

/-! ## Decoder inversion -/

theorem bind_some_inv {α β : Type} {p : Decoder α} {f : α → Decoder β} {bs : List UInt8}
    {x : β × List UInt8} (h : (p >>= f) bs = some x) :
    ∃ a r, p bs = some (a, r) ∧ f a r = some x := by
  change Decoder.bind p f bs = some x at h
  unfold Decoder.bind at h
  split at h
  · rename_i a r hp; exact ⟨a, r, hp, h⟩
  · cases h

theorem pure_some_inv {α : Type} {a : α} {bs : List UInt8} {x : α × List UInt8}
    (h : (pure a : Decoder α) bs = some x) : x = (a, bs) := by
  change some (a, bs) = some x at h
  exact (Option.some.inj h).symm

theorem fail_some_inv {α : Type} {bs : List UInt8} {x : α × List UInt8}
    (h : (Decoder.fail : Decoder α) bs = some x) : False := by
  cases h

theorem ensure_some_inv {c : Bool} {bs : List UInt8} {x : Unit × List UInt8}
    (h : ensure c bs = some x) : c = true ∧ x.2 = bs := by
  unfold ensure at h
  split at h
  · rename_i hc; cases h; exact ⟨hc, rfl⟩
  · cases h

theorem many_succ_inv {α : Type} {p : Decoder α} {n : Nat} {bs : List UInt8}
    {xs : Array α} {r : List UInt8} (h : many p (n + 1) bs = some (xs, r)) :
    ∃ a r1 ys, p bs = some (a, r1) ∧ many p n r1 = some (ys, r) ∧ xs = #[a] ++ ys := by
  rw [many_succ] at h
  split at h
  · rename_i a r1 hp
    cases hm : many p n r1 with
    | none => simp [hm] at h
    | some q =>
      obtain ⟨ys, r'⟩ := q
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, r1, ys, hp, by rw [← h.2]; exact hm, h.1.symm⟩
  · cases h

theorem readU8_of {bs : List UInt8} {n : Nat} {r : List UInt8} (h : u8 bs = some (n, r)) :
    readU8 (ofBytes bs) = { ok := 1, val := n, rest := ofBytes r } := by
  rw [readU8_ofBytes, h]

theorem readU16LE_of {bs : List UInt8} {n : Nat} {r : List UInt8} (h : u16 bs = some (n, r)) :
    readU16LE (ofBytes bs) = { ok := 1, val := n, rest := ofBytes r } := by
  rw [readU16LE_ofBytes, h]

theorem readU32LE_of {bs : List UInt8} {n : Nat} {r : List UInt8} (h : u32 bs = some (n, r)) :
    readU32LE (ofBytes bs) = { ok := 1, val := n, rest := ofBytes r } := by
  rw [readU32LE_ofBytes, h]

theorem readU16Limb_of {bs : List UInt8} {n : Nat} {r : List UInt8} (h : u16 bs = some (n, r)) :
    (readU16Limb (ofBytes bs)).ok = 1 ∧ (readU16Limb (ofBytes bs)).val = n ∧
      (readU16Limb (ofBytes bs)).rest = ofBytes r := by
  have := readU16LE_of h
  rw [readU16LE_eq_readLeNatAux] at this
  simp only [readU16Limb_eq_readLeNatAux, this, and_self]

theorem readU32Limb_of {bs : List UInt8} {n : Nat} {r : List UInt8} (h : u32 bs = some (n, r)) :
    (readU32Limb (ofBytes bs)).ok = 1 ∧ (readU32Limb (ofBytes bs)).val = n ∧
      (readU32Limb (ofBytes bs)).rest = ofBytes r := by
  have := readU32LE_of h
  rw [readU32LE_eq_readLeNatAux] at this
  simp only [readU32Limb_eq_readLeNatAux, this, and_self]

theorem feltOfNat?_toNat {n : Nat} {a : Goldilocks} (h : feltOfNat? n = some a) : a.toNat = n := by
  unfold feltOfNat? Goldilocks.ofCanonical? at h
  split at h
  · rename_i hn
    split at h
    · cases h
      simp only [Goldilocks.toNat]
      exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hn (by decide))
    · cases h
  · cases h

/-! ## Relations -/

def sysNodeListToList : SysNodeList → List SysNode
  | .nil => []
  | .cons x xs => x :: sysNodeListToList xs

def sysLookupListToList : SysLookupList → List SysLookup
  | .nil => []
  | .cons x xs => x :: sysLookupListToList xs

def sysCircuitListToList : SysCircuitList → List StarkWire.SysCircuit
  | .nil => []
  | .cons x xs => x :: sysCircuitListToList xs

def optIdxListToList : OptIdxList → List OptIdx
  | .nil => []
  | .cons x xs => x :: optIdxListToList xs

/-- Constraint-graph nodes of the two decoders. -/
def NodeRel : SysNode → Node Goldilocks → Prop
  | .const v, .const a => v = a.toNat
  | .var s o i, .var c => s = sourceCode c.source ∧ o = (if c.next then 1 else 0) ∧ i = c.index
  | .pub i, .pub j => i = j
  | .isFirstRow, .isFirstRow => True
  | .isLastRow, .isLastRow => True
  | .isTransition, .isTransition => True
  | .add a b, .add a' b' => a = a' ∧ b = b'
  | .sub a b, .sub a' b' => a = a' ∧ b = b'
  | .mul a b, .mul a' b' => a = a' ∧ b = b'
  | .neg a, .neg a' => a = a'
  | _, _ => False

def LookupRel (m : SysLookup) (l : Lookup) : Prop :=
  m.multNode = l.multiplicity ∧ natListToList m.args = l.args.toList

/-- A circuit record of the two decoders, including the lookup-trace width the mirror derives. -/
def CircuitRel (m : StarkWire.SysCircuit) (c : KeyCircuit) : Prop :=
  m.mainWidth = c.mainWidth ∧ m.prepWidth = c.preprocessedWidth ∧
    m.prepHeight = c.preprocessedHeight ∧ m.maxDegree = c.maxConstraintDegree ∧
    m.lookupGroupSize = c.lookupGroupSize ∧ m.nodeCount = c.graph.nodes.size ∧
    LRel NodeRel (sysNodeListToList m.nodes) c.graph.nodes.toList ∧
    natListToList m.zeros = c.graph.zeros.toList ∧
    LRel LookupRel (sysLookupListToList m.lookups) c.graph.lookups.toList ∧
    m.stage2Width = c.stage2Width

def ParamsRel (m : SysParams) (p : KeyParams) : Prop :=
  m.logBlowup = p.logBlowup ∧ m.capHeight = p.capHeight ∧
    m.logFinalPolyLen = p.logFinalPolyLen ∧ m.maxLogArity = p.maxLogArity ∧
    m.numQueries = p.numQueries ∧ m.commitPowBits = p.commitPowBits ∧
    m.queryPowBits = p.queryPowBits ∧ m.pinning = (if p.stage1Pinning then 1 else 0)

def CommitRel : OptCommit → Option (Array Digest) → Prop
  | .noCommit, none => True
  | .someCommit cap, some a => LRel DigestRel (digestBytesListToList cap) a.toList
  | _, _ => False

def IdxRel : OptIdx → Option Nat → Prop
  | .noIdx, none => True
  | .someIdx i, some j => i = j
  | _, _ => False

/-- The keys of the two decoders, field by field. -/
def SysKeyRel (m : SysKey) (k : Key) : Prop :=
  ParamsRel m.params k.params ∧
    LRel CircuitRel (sysCircuitListToList m.circuits) k.circuits.toList ∧
    CommitRel m.prepCommit k.preprocessedCommit ∧
    LRel IdxRel (optIdxListToList m.prepIndices) k.preprocessedIndices.toList

/-! ## Nodes -/

theorem sourceCode_sourceOfCode {k : Nat} (hk : k ≤ 2) : sourceCode (sourceOfCode k) = k := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem readOneSysNode_of_node {bs : List UInt8} {idx : Nat} {nd : Node Goldilocks}
    {r : List UInt8} (hn : node bs = some (nd, r))
    (hm : (readOneSysNode (ofBytes bs) idx).ok ≠ 0) :
    NodeRel (readOneSysNode (ofBytes bs) idx).val nd ∧
      (readOneSysNode (ofBytes bs) idx).rest = ofBytes r := by
  unfold node at hn
  obtain ⟨t, r1, ht, hn⟩ := bind_some_inv hn
  have h8 := readU8_of ht
  simp only [readOneSysNode, h8, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hm ⊢
  by_cases t0 : t = 0
  · subst t0
    simp only [↓reduceIte] at hn hm ⊢
    obtain ⟨v, r2, hv, hn⟩ := bind_some_inv hn
    rw [readU16LE_of hv]
    cases ha : feltOfNat? v with
    | none => rw [ha] at hn; exact (fail_some_inv hn).elim
    | some a =>
      rw [ha] at hn
      cases pure_some_inv hn
      exact ⟨(feltOfNat?_toNat ha).symm, rfl⟩
  by_cases t1 : t = 1
  · subst t1
    simp only [Nat.one_ne_zero, ↓reduceIte] at hn hm ⊢
    obtain ⟨v, r2, hv, hn⟩ := bind_some_inv hn
    by_cases hv6 : v < 65536
    · simp only [hv6, ↓reduceIte] at hn; exact (fail_some_inv hn).elim
    · simp only [hv6, ↓reduceIte] at hn
      cases ha : feltOfNat? v with
      | none => rw [ha] at hn; exact (fail_some_inv hn).elim
      | some a =>
        rw [ha] at hn
        cases pure_some_inv hn
        have hf : felt r1 = some (a, r) := by rw [felt_eq, hv]; simp only [ha]
        have hg := readGlCanonical_ofBytes r1
        rw [hf] at hg
        exact ⟨hg.2.1, hg.2.2⟩
  by_cases t2 : t = 2
  · subst t2
    simp only [↓reduceIte] at hn hm ⊢
    obtain ⟨v, r2, hv, hn⟩ := bind_some_inv hn
    cases pure_some_inv hn
    rw [readU8_of hv]
    exact ⟨rfl, rfl⟩
  by_cases t3 : t = 3
  · subst t3; simp only [↓reduceIte] at hn ⊢
    cases pure_some_inv hn; exact ⟨trivial, rfl⟩
  by_cases t4 : t = 4
  · subst t4; simp only [↓reduceIte] at hn ⊢
    cases pure_some_inv hn; exact ⟨trivial, rfl⟩
  by_cases t5 : t = 5
  · subst t5; simp only [↓reduceIte] at hn ⊢
    cases pure_some_inv hn; exact ⟨trivial, rfl⟩
  simp only [t0, t1, t2, t3, t4, t5, ↓reduceIte] at hn hm ⊢
  have binop : ∀ (f : Nat → Nat → Node Goldilocks),
      (do let a ← u16; let b ← u16; pure (f a b) : Decoder (Node Goldilocks)) r1 = some (nd, r) →
      ∃ a b r2, u16 r1 = some (a, r2) ∧ u16 r2 = some (b, r) ∧ nd = f a b := by
    intro f h
    obtain ⟨a, r2, ha, h⟩ := bind_some_inv h
    obtain ⟨b, r3, hb, h⟩ := bind_some_inv h
    cases pure_some_inv h
    exact ⟨a, b, r2, ha, hb, rfl⟩
  by_cases t6 : t < 9
  · simp only [t6, ↓reduceIte] at hm ⊢
    have hlt : t = 6 ∨ t = 7 ∨ t = 8 := by omega
    rcases hlt with rfl | rfl | rfl
    · obtain ⟨a, b', r2, ha, hb, rfl⟩ := binop _ hn
      simp only [readU16LE_of ha, readU16LE_of hb, Nat.one_mul, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      split at hm
      · rename_i hc
        simp only [hc.1, hc.2, and_self, ↓reduceIte]
        exact ⟨by trivial, by trivial⟩
      · simp at hm
    · obtain ⟨a, b', r2, ha, hb, rfl⟩ := binop _ hn
      simp only [readU16LE_of ha, readU16LE_of hb, Nat.one_mul, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      split at hm
      · rename_i hc
        simp only [hc.1, hc.2, and_self, ↓reduceIte]
        exact ⟨by trivial, by trivial⟩
      · simp at hm
    · obtain ⟨a, b', r2, ha, hb, rfl⟩ := binop _ hn
      simp only [readU16LE_of ha, readU16LE_of hb, Nat.one_mul, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      split at hm
      · rename_i hc
        simp only [hc.1, hc.2, and_self, ↓reduceIte]
        exact ⟨by trivial, by trivial⟩
      · simp at hm
  have t6' : t ≠ 6 := by omega
  have t7 : t ≠ 7 := by omega
  have t8 : t ≠ 8 := by omega
  simp only [t6, t6', t7, t8, ↓reduceIte] at hn hm ⊢
  by_cases t9 : t = 9
  · subst t9
    simp only [↓reduceIte] at hn hm ⊢
    obtain ⟨a, r2, ha, hn⟩ := bind_some_inv hn
    cases pure_some_inv hn
    simp only [readU16LE_of ha, beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hm ⊢
    split at hm
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ⟨by trivial, by trivial⟩
    · simp at hm
  simp only [t9, ↓reduceIte] at hn hm ⊢
  split at hn
  · rename_i hr
    have h16 : t < 16 := by omega
    simp only [h16, ↓reduceIte] at hm ⊢
    obtain ⟨col, r2, hc, hn⟩ := bind_some_inv hn
    cases pure_some_inv hn
    rw [readU16LE_of hc]
    refine ⟨⟨?_, ?_, rfl⟩, rfl⟩
    · rw [sourceCode_sourceOfCode (by omega)]
    · by_cases hp : (t - 10) % 2 = 1
      · simp [hp]
      · have : (t - 10) % 2 = 0 := by omega
        simp [this]
  · exact (fail_some_inv hn).elim

theorem readSysNodesN_of_many :
    ∀ (n idx : Nat) (bs : List UInt8) (xs : Array (Node Goldilocks)) (r : List UInt8),
      many node n bs = some (xs, r) → (readSysNodesN (ofBytes bs) n idx).ok = 1 →
      LRel NodeRel (sysNodeListToList (readSysNodesN (ofBytes bs) n idx).val) xs.toList ∧
        (readSysNodesN (ofBytes bs) n idx).rest = ofBytes r
  | 0, _, bs, xs, r, hm, _ => by
    cases hm; exact ⟨trivial, rfl⟩
  | n + 1, idx, bs, xs, r, hm, h => by
    obtain ⟨a, r1, ys, ha, hys, rfl⟩ := many_succ_inv hm
    simp only [readSysNodesN] at h ⊢
    by_cases h0 : (readOneSysNode (ofBytes bs) idx).ok = 0
    · simp [h0] at h
    · simp only [h0, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hrel, hr1⟩ := readOneSysNode_of_node ha h0
      rw [hr1] at h ⊢
      obtain ⟨hrel', hr⟩ := readSysNodesN_of_many n (idx + 1) r1 ys r hys h
      refine ⟨?_, hr⟩
      simp only [sysNodeListToList, toList_singleton_append,
        LRel]
      exact ⟨hrel, hrel'⟩

theorem readNodeIdsN_of_many :
    ∀ (n : Nat) (bs : List UInt8) (xs : Array Nat) (r : List UInt8),
      many u16 n bs = some (xs, r) → (readNodeIdsN (ofBytes bs) n).ok = 1 →
      natListToList (readNodeIdsN (ofBytes bs) n).val = xs.toList ∧
        (readNodeIdsN (ofBytes bs) n).rest = ofBytes r
  | 0, bs, xs, r, hm, _ => by cases hm; exact ⟨rfl, rfl⟩
  | n + 1, bs, xs, r, hm, h => by
    obtain ⟨a, r1, ys, ha, hys, rfl⟩ := many_succ_inv hm
    simp only [readNodeIdsN, readU16LE_of ha, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
    obtain ⟨hrel, hr⟩ := readNodeIdsN_of_many n r1 ys r hys h
    refine ⟨?_, hr⟩
    simp only [natListToList, hrel, toList_singleton_append]

theorem readSysLookup_of_lookup {bs : List UInt8} {l : Lookup} {r : List UInt8}
    (hl : lookup bs = some (l, r)) (h : (readSysLookup (ofBytes bs)).ok = 1) :
    LookupRel (readSysLookup (ofBytes bs)).val l ∧ (readSysLookup (ofBytes bs)).rest = ofBytes r := by
  unfold lookup at hl
  obtain ⟨m, r1, hm, hl⟩ := bind_some_inv hl
  obtain ⟨n, r2, hn, hl⟩ := bind_some_inv hl
  obtain ⟨args, r3, hargs, hl⟩ := bind_some_inv hl
  cases pure_some_inv hl
  simp only [readSysLookup, readU16LE_of hm, readU16LE_of hn, Nat.one_ne_zero, beq_iff_eq,
    ↓reduceIte] at h ⊢
  obtain ⟨hrel, hr⟩ := readNodeIdsN_of_many n r2 args _ hargs h
  exact ⟨⟨rfl, hrel⟩, hr⟩

theorem readSysLookupsN_of_many :
    ∀ (n : Nat) (bs : List UInt8) (xs : Array Lookup) (r : List UInt8),
      many lookup n bs = some (xs, r) → (readSysLookupsN (ofBytes bs) n).ok = 1 →
      LRel LookupRel (sysLookupListToList (readSysLookupsN (ofBytes bs) n).val) xs.toList ∧
        (readSysLookupsN (ofBytes bs) n).rest = ofBytes r
  | 0, bs, xs, r, hm, _ => by cases hm; exact ⟨trivial, rfl⟩
  | n + 1, bs, xs, r, hm, h => by
    obtain ⟨a, r1, ys, ha, hys, rfl⟩ := many_succ_inv hm
    simp only [readSysLookupsN] at h ⊢
    by_cases h0 : (readSysLookup (ofBytes bs)).ok = 0
    · simp [h0] at h
    · simp only [h0, beq_iff_eq, ↓reduceIte] at h ⊢
      have h1 : (readSysLookup (ofBytes bs)).ok = 1 := by
        rcases readSysLookup_ok01 (ofBytes bs) with h' | h'
        · exact absurd h' h0
        · exact h'
      obtain ⟨hrel, hr1⟩ := readSysLookup_of_lookup ha h1
      rw [hr1] at h ⊢
      obtain ⟨hrel', hr⟩ := readSysLookupsN_of_many n r1 ys r hys h
      refine ⟨?_, hr⟩
      simp only [sysLookupListToList, toList_singleton_append,
        LRel]
      exact ⟨hrel, hrel'⟩
where
  readSysLookup_ok01 (s : ByteList) :
      (readSysLookup s).ok = 0 ∨ (readSysLookup s).ok = 1 := by
    simp only [readSysLookup]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact readNodeIdsN_ok01 _ _
  readNodeIdsN_ok01 : ∀ (s : ByteList) (n : Nat),
      (readNodeIdsN s n).ok = 0 ∨ (readNodeIdsN s n).ok = 1
    | _, 0 => Or.inr rfl
    | s, n + 1 => by
      simp only [readNodeIdsN]
      split
      · exact Or.inl rfl
      · exact readNodeIdsN_ok01 _ n

/-! ## Circuits -/

/-- `lookupGroupsCount L 0 k` is `⌈L / k⌉` for `k ≥ 1`. -/
theorem lookupGroupsCount_eq {k : Nat} (hk : 1 ≤ k) :
    ∀ (n rem : Nat), rem < k → lookupGroupsCount n rem k = (n + (k - 1 - rem)) / k
  | 0, rem, hr => by
    simp only [lookupGroupsCount, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | n + 1, 0, _ => by
    simp only [lookupGroupsCount]
    rw [lookupGroupsCount_eq hk n (k - 1) (by omega)]
    rw [show n + (k - 1 - (k - 1)) = n by omega, show n + 1 + (k - 1 - 0) = n + k by omega,
      Nat.add_div_right _ (by omega)]
    omega
  | n + 1, rem + 1, hr => by
    simp only [lookupGroupsCount]
    rw [lookupGroupsCount_eq hk n rem (by omega)]
    congr 1
    omega

theorem many_size {α : Type} (p : Decoder α) :
    ∀ (n : Nat) (bs : List UInt8) (xs : Array α) (r : List UInt8),
      many p n bs = some (xs, r) → xs.size = n
  | 0, _, xs, r, h => by cases h; rfl
  | n + 1, bs, xs, r, h => by
    obtain ⟨_, r1, ys, _, hys, rfl⟩ := many_succ_inv h
    rw [Array.size_append, many_size p n r1 ys r hys]
    simp only [List.size_toArray, List.length_cons, List.length_nil]
    omega

theorem readSysCircuit_of_keyCircuit {bs : List UInt8} {c : KeyCircuit} {r : List UInt8}
    (hc : keyCircuit bs = some (c, r)) (h : (readSysCircuit (ofBytes bs)).ok ≠ 0) :
    CircuitRel (readSysCircuit (ofBytes bs)).val c ∧
      (readSysCircuit (ofBytes bs)).rest = ofBytes r := by
  unfold keyCircuit at hc
  obtain ⟨mw, r1, hmw, hc⟩ := bind_some_inv hc
  obtain ⟨pw, r2, hpw, hc⟩ := bind_some_inv hc
  obtain ⟨ph, r3, hph, hc⟩ := bind_some_inv hc
  obtain ⟨md, r4, hmd, hc⟩ := bind_some_inv hc
  obtain ⟨gk, r5, hgk, hc⟩ := bind_some_inv hc
  obtain ⟨nc, r6, hnc, hc⟩ := bind_some_inv hc
  obtain ⟨lp, r7, hlp, hc⟩ := bind_some_inv hc
  obtain ⟨nodes, r8, hnodes, hc⟩ := bind_some_inv hc
  obtain ⟨zc, r9, hzc, hc⟩ := bind_some_inv hc
  obtain ⟨zeros, r10, hzeros, hc⟩ := bind_some_inv hc
  obtain ⟨lc, r11, hlc, hc⟩ := bind_some_inv hc
  obtain ⟨lks, r12, hlks, hc⟩ := bind_some_inv hc
  cases pure_some_inv hc
  obtain ⟨o1, v1, s1⟩ := readU16Limb_of hmw
  obtain ⟨o2, v2, s2⟩ := readU16Limb_of hpw
  obtain ⟨o3, v3, s3⟩ := readU32Limb_of hph
  obtain ⟨o4, v4, s4⟩ := readU16Limb_of hmd
  have hnodesSize : nodes.size = nc := many_size node nc r7 nodes r8 hnodes
  have hlksSize : lks.size = lc := many_size lookup lc r11 lks _ hlks
  unfold readSysCircuit at h ⊢
  simp only [s1, s2, s3, s4, o1, o2, o3, o4, v1, v2, v3, v4, readU8_of hgk,
    readU16LE_of hnc, readU16LE_of hlp, Nat.one_mul] at h ⊢
  split at h
  · simp at h
  rename_i hhdr
  simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hgk1 : 1 ≤ gk := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hhdr
    omega
  generalize hN : readSysNodesN (ofBytes r7) nc 0 = N at h ⊢
  have hNok : N.ok ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have hN' : N.ok = 1 := by
    rcases readSysNodesN_ok01 (ofBytes r7) nc 0 with h' | h'
    · rw [hN] at h'; exact absurd h' hNok
    · rw [hN] at h'; exact h'
  obtain ⟨hnrel, hnrest⟩ := readSysNodesN_of_many nc 0 r7 nodes r8 hnodes (by rw [hN]; exact hN')
  rw [hN] at hnrel hnrest
  rw [hnrest] at h ⊢
  simp only [readU16LE_of hzc] at h ⊢
  generalize hZ : readNodeIdsN (ofBytes r9) zc = Z at h ⊢
  have hZok : Z.ok = 1 := by
    rcases readSysLookupsN_of_many.readNodeIdsN_ok01 (ofBytes r9) zc with h' | h'
    · rw [hZ] at h'; rw [h'] at h; simp at h
    · rw [hZ] at h'; exact h'
  obtain ⟨hzrel, hzrest⟩ := readNodeIdsN_of_many zc r9 zeros r10 hzeros (by rw [hZ]; exact hZok)
  rw [hZ] at hzrel hzrest
  rw [hzrest] at h ⊢
  simp only [readU16LE_of hlc] at h ⊢
  generalize hK : readSysLookupsN (ofBytes r11) lc = K at h ⊢
  have hKok : K.ok = 1 := by
    rcases readSysLookupsN_ok01 (ofBytes r11) lc with h' | h'
    · rw [hK] at h'; rw [h'] at h; simp at h
    · rw [hK] at h'; exact h'
  obtain ⟨hkrel, hkrest⟩ := readSysLookupsN_of_many lc r11 lks _ hlks (by rw [hK]; exact hKok)
  rw [hK] at hkrel hkrest
  simp only [hN', hZok, hKok, Nat.one_mul, Nat.reduceBEq, Bool.false_or] at h ⊢
  split at h
  · simp at h
  rename_i hval
  rw [ite_eq_right (fun hc => hval hc)]
  dsimp +zetaHave only
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, hnodesSize.symm, hnrel, hzrel, hkrel, ?_⟩, hkrest⟩
  have hmax : max gk 1 = gk := by omega
  have hg : lookupGroupsCount lc 0 gk = (lc + gk - 1) / gk := by
    rw [lookupGroupsCount_eq hgk1 lc 0 (by omega)]
    congr 1
    omega
  simp only [KeyCircuit.stage2Width, KeyCircuit.lookupGroups, hmax, hlksSize, hg]
  generalize (lc + gk - 1) / gk = X
  by_cases hX : X = 0 <;> simp [hX] <;> omega
where
  readSysNodesN_ok01 : ∀ (s : ByteList) (n idx : Nat),
      (readSysNodesN s n idx).ok = 0 ∨ (readSysNodesN s n idx).ok = 1
    | _, 0, _ => Or.inr rfl
    | s, n + 1, idx => by
      simp only [readSysNodesN]
      split
      · exact Or.inl rfl
      · exact readSysNodesN_ok01 _ n _
  readSysLookupsN_ok01 : ∀ (s : ByteList) (n : Nat),
      (readSysLookupsN s n).ok = 0 ∨ (readSysLookupsN s n).ok = 1
    | _, 0 => Or.inr rfl
    | s, n + 1 => by
      simp only [readSysLookupsN]
      split
      · exact Or.inl rfl
      · exact readSysLookupsN_ok01 _ n

theorem readSysCircuitsN_of_many :
    ∀ (n : Nat) (bs : List UInt8) (xs : Array KeyCircuit) (r : List UInt8),
      many keyCircuit n bs = some (xs, r) → (readSysCircuitsN (ofBytes bs) n).ok ≠ 0 →
      LRel CircuitRel (sysCircuitListToList (readSysCircuitsN (ofBytes bs) n).val) xs.toList ∧
        (readSysCircuitsN (ofBytes bs) n).rest = ofBytes r
  | 0, bs, xs, r, hm, _ => by cases hm; exact ⟨trivial, rfl⟩
  | n + 1, bs, xs, r, hm, h => by
    obtain ⟨a, r1, ys, ha, hys, rfl⟩ := many_succ_inv hm
    simp only [readSysCircuitsN] at h ⊢
    by_cases h0 : (readSysCircuit (ofBytes bs)).ok = 0
    · simp [h0] at h
    · simp only [h0, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hrel, hr1⟩ := readSysCircuit_of_keyCircuit ha h0
      rw [hr1] at h ⊢
      obtain ⟨hrel', hr⟩ := readSysCircuitsN_of_many n r1 ys r hys h
      refine ⟨?_, hr⟩
      simp only [sysCircuitListToList, toList_singleton_append,
        LRel]
      exact ⟨hrel, hrel'⟩

theorem readVkCapN_of_many :
    ∀ (n : Nat) (bs : List UInt8) (xs : Array Digest) (r : List UInt8),
      many digest n bs = some (xs, r) → (readVkCapN (ofBytes bs) n).ok ≠ 0 →
      LRel DigestRel (digestBytesListToList (readVkCapN (ofBytes bs) n).val) xs.toList ∧
        (readVkCapN (ofBytes bs) n).rest = ofBytes r
  | 0, bs, xs, r, hm, _ => by cases hm; exact ⟨trivial, rfl⟩
  | n + 1, bs, xs, r, hm, h => by
    obtain ⟨a, r1, ys, ha, hys, rfl⟩ := many_succ_inv hm
    have hd := readDigest_ofBytes bs
    rw [ha] at hd
    obtain ⟨dok, dval, drest⟩ := hd
    simp only [readVkCapN, dok, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, drest] at h ⊢
    obtain ⟨hrel', hr⟩ := readVkCapN_of_many n r1 ys r hys h
    refine ⟨?_, hr⟩
    simp only [digestBytesListToList, toList_singleton_append,
      LRel, DigestRel, dval]
    exact ⟨trivial, hrel'⟩

theorem readOptCommit_of_keyCommit {bs : List UInt8} {cm : Option (Array Digest)}
    {r : List UInt8} (hc : keyCommit bs = some (cm, r)) (h : (readOptCommit (ofBytes bs)).ok ≠ 0) :
    CommitRel (readOptCommit (ofBytes bs)).val cm ∧ (readOptCommit (ofBytes bs)).rest = ofBytes r := by
  unfold keyCommit at hc
  obtain ⟨t, r1, ht, hc⟩ := bind_some_inv hc
  simp only [readOptCommit, readU8_of ht, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
  by_cases t0 : t = 0
  · subst t0
    simp only [↓reduceIte] at hc ⊢
    cases pure_some_inv hc
    exact ⟨trivial, rfl⟩
  simp only [t0, ↓reduceIte] at hc h ⊢
  by_cases t1 : t = 1
  · subst t1
    simp only [↓reduceIte] at hc h ⊢
    obtain ⟨n, r2, hn, hc⟩ := bind_some_inv hc
    obtain ⟨cap, r3, hcap, hc⟩ := bind_some_inv hc
    cases pure_some_inv hc
    rw [readU16LE_of hn] at h ⊢
    split at h
    · simp at h
    rename_i hcn
    simp only [hcn]
    have hn1 : n = 1 := by simpa using hcn
    subst hn1
    exact readVkCapN_of_many 1 r2 cap r hcap h
  · simp only [t1, ↓reduceIte] at hc; exact (fail_some_inv hc).elim

theorem readOptIdxN_of_many (hasCommit : Nat) :
    ∀ (n cnt : Nat) (bs : List UInt8) (xs : Array (Option Nat)) (r : List UInt8),
      many prepIndex n bs = some (xs, r) → (readOptIdxN (ofBytes bs) hasCommit n cnt).ok ≠ 0 →
      LRel IdxRel (optIdxListToList (readOptIdxN (ofBytes bs) hasCommit n cnt).val) xs.toList ∧
        (readOptIdxN (ofBytes bs) hasCommit n cnt).rest = ofBytes r
  | 0, _, bs, xs, r, hm, _ => by cases hm; exact ⟨trivial, rfl⟩
  | n + 1, cnt, bs, xs, r, hm, h => by
    obtain ⟨a, r1, ys, ha, hys, rfl⟩ := many_succ_inv hm
    unfold prepIndex at ha
    obtain ⟨v, r2, hv, ha⟩ := bind_some_inv ha
    cases pure_some_inv ha
    simp only [readOptIdxN, readU16LE_of hv, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
    by_cases h65 : v = 65535
    · simp only [h65, ↓reduceIte] at h ⊢
      obtain ⟨hrel', hr⟩ := readOptIdxN_of_many hasCommit n cnt r1 ys r hys h
      refine ⟨?_, hr⟩
      simp only [optIdxListToList, toList_singleton_append,
        LRel, IdxRel]
      exact ⟨trivial, hrel'⟩
    · simp only [h65, ↓reduceIte] at h ⊢
      split at h
      · rename_i hcond
        simp only [hcond, ↓reduceIte] at h ⊢
        obtain ⟨hrel', hr⟩ := readOptIdxN_of_many hasCommit n (cnt + 1) r1 ys r hys h
        refine ⟨?_, hr⟩
        simp only [optIdxListToList, toList_singleton_append,
          LRel, IdxRel]
        exact ⟨trivial, hrel'⟩
      · simp at h

theorem flag16_inv {bs : List UInt8} {b : Bool} {r : List UInt8} (h : flag16 bs = some (b, r)) :
    ∃ v, u16 bs = some (v, r) ∧ v < 2 ∧ v = (if b then 1 else 0) := by
  unfold flag16 at h
  obtain ⟨v, r1, hv, h⟩ := bind_some_inv h
  by_cases v0 : v = 0
  · subst v0
    simp only [↓reduceIte] at h
    cases pure_some_inv h
    exact ⟨0, hv, by decide, rfl⟩
  · simp only [v0, ↓reduceIte] at h
    by_cases v1 : v = 1
    · subst v1
      simp only [↓reduceIte] at h
      cases pure_some_inv h
      exact ⟨1, hv, by decide, rfl⟩
    · simp only [v1, ↓reduceIte] at h; exact (fail_some_inv h).elim

theorem readSysParams_of_keyParams {bs : List UInt8} {p : KeyParams} {r : List UInt8}
    (hp : keyParams bs = some (p, r)) :
    (readSysParams (ofBytes bs)).ok = 1 ∧ ParamsRel (readSysParams (ofBytes bs)).val p ∧
      (readSysParams (ofBytes bs)).rest = ofBytes r := by
  unfold keyParams at hp
  obtain ⟨x0, r0, h0, hp⟩ := bind_some_inv hp
  obtain ⟨x1, r1, h1, hp⟩ := bind_some_inv hp
  obtain ⟨x2, r2, h2, hp⟩ := bind_some_inv hp
  obtain ⟨x3, r3, h3, hp⟩ := bind_some_inv hp
  obtain ⟨x4, r4, h4, hp⟩ := bind_some_inv hp
  obtain ⟨x5, r5, h5, hp⟩ := bind_some_inv hp
  obtain ⟨x6, r6, h6, hp⟩ := bind_some_inv hp
  obtain ⟨x7, r7, h7, hp⟩ := bind_some_inv hp
  cases pure_some_inv hp
  obtain ⟨v, hv, hv2, hvb⟩ := flag16_inv h7
  obtain ⟨o0, w0, s0⟩ := readU16Limb_of h0
  obtain ⟨o1, w1, s1⟩ := readU16Limb_of h1
  obtain ⟨o2, w2, s2⟩ := readU16Limb_of h2
  obtain ⟨o3, w3, s3⟩ := readU16Limb_of h3
  obtain ⟨o4, w4, s4⟩ := readU16Limb_of h4
  obtain ⟨o5, w5, s5⟩ := readU16Limb_of h5
  obtain ⟨o6, w6, s6⟩ := readU16Limb_of h6
  unfold readSysParams
  simp only [s0, s1, s2, s3, s4, s5, s6, o0, o1, o2, o3, o4, o5, o6, w0, w1, w2, w3, w4, w5,
    w6, readU16LE_of hv, hv2, ↓reduceIte, Nat.mul_one, Nat.one_ne_zero, beq_iff_eq]
  exact ⟨trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvb⟩, trivial⟩

/-! ## Keys -/

theorem runList_some {α : Type} {p : Decoder α} {bs : List UInt8} {a : α}
    (h : runList p bs = some a) : p bs = some (a, []) := by
  unfold runList at h
  split at h
  · rename_i a' hp; cases h; exact hp
  · cases h

/-- **Key decoder agreement**: when the mirror's `readSystem` accepts the bytes of `b` and
CertiFRI's raw decoder `key` decodes `b` to `k`, the mirror's key is `k` field by field. -/
theorem readSystem_key (b : ByteArray) {k : Key} (hk : run key b = some k)
    (h : (readSystem (ofBytes b.data.toList)).ok = 1) :
    SysKeyRel (readSystem (ofBytes b.data.toList)).val k := by
  generalize hbs : b.data.toList = bs at h ⊢
  have hk' : key bs = some (k, []) := by
    apply runList_some; rw [← hbs]; exact hk
  unfold key at hk'
  obtain ⟨ver, r1, hver, hk'⟩ := bind_some_inv hk'
  obtain ⟨_, r1', hv1, hk'⟩ := bind_some_inv hk'
  obtain ⟨ext, r2, hext, hk'⟩ := bind_some_inv hk'
  obtain ⟨_, r2', he2, hk'⟩ := bind_some_inv hk'
  obtain ⟨bat, r3, hbat, hk'⟩ := bind_some_inv hk'
  obtain ⟨_, r3', he3, hk'⟩ := bind_some_inv hk'
  have e1 : r1 = r1' := (ensure_some_inv hv1).2.symm
  have e2 : r2 = r2' := (ensure_some_inv he2).2.symm
  have e3 : r3 = r3' := (ensure_some_inv he3).2.symm
  rw [← e1] at hext
  rw [← e2] at hbat
  obtain ⟨vk, r4, hvk, hk'⟩ := bind_some_inv hk'
  rw [← e3] at hvk
  obtain ⟨params, r5, hparams, hk'⟩ := bind_some_inv hk'
  obtain ⟨n, r6, hn, hk'⟩ := bind_some_inv hk'
  obtain ⟨circuits, r7, hcircuits, hk'⟩ := bind_some_inv hk'
  obtain ⟨cm, r8, hcm, hk'⟩ := bind_some_inv hk'
  obtain ⟨idx, r9, hidx, hk'⟩ := bind_some_inv hk'
  cases pure_some_inv hk'
  have hd := readDigest_ofBytes r3
  rw [hvk] at hd
  obtain ⟨dok, _, drest⟩ := hd
  obtain ⟨pok, prel, prest⟩ := readSysParams_of_keyParams hparams
  obtain ⟨nok, nval, nrest⟩ := readU16Limb_of hn
  unfold readSystem at h ⊢
  simp only [readU16LE_of hver, readU16LE_of hext, readU16LE_of hbat, dok, drest, pok, prest,
    nok, nval, nrest, Nat.one_mul] at h ⊢
  split at h
  · simp at h
  rename_i hhdr
  simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h ⊢
  generalize hC : readSysCircuitsN (ofBytes r6) n = C at h ⊢
  generalize hM : readOptCommit C.rest = M at h ⊢
  generalize hI : readOptIdxN M.rest (match M.val with
    | .noCommit => 0
    | .someCommit _ => 1) n 0 = I at h ⊢
  split at h
  · simp at h
  rename_i hprod
  simp only [hprod, Bool.false_eq_true, ↓reduceIte] at h ⊢
  simp only [beq_iff_eq, Nat.mul_eq_zero, not_or] at hprod
  obtain ⟨⟨hCok, hMok⟩, hIok⟩ := hprod
  obtain ⟨hcrel, hcrest⟩ := readSysCircuitsN_of_many n r6 circuits r7 hcircuits
    (by rw [hC]; exact hCok)
  rw [hC] at hcrel hcrest
  rw [hcrest] at hM
  obtain ⟨hmrel, hmrest⟩ := readOptCommit_of_keyCommit hcm (by rw [hM]; exact hMok)
  rw [hM] at hmrel hmrest
  rw [hmrest] at hI
  obtain ⟨hirel, _⟩ := readOptIdxN_of_many _ n 0 r8 idx _ hidx (by rw [hI]; exact hIok)
  rw [hI] at hirel
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i htr
  simp only [htr]
  exact ⟨prel, hcrel, hmrel, hirel⟩

/-- **Key decoder agreement for the pinned verifier's decoder**: when the mirror accepts the bytes
of `b` and `decodeKey b = some k` (the decoder of `Pinned.verifyBatchBytesPinned`), the mirror's
key is `k` field by field. -/
theorem readSystem_decodeKey (b : ByteArray) {k : Key} (hk : decodeKey b = some k)
    (h : (readSystem (ofBytes b.data.toList)).ok = 1) :
    SysKeyRel (readSystem (ofBytes b.data.toList)).val k := by
  unfold decodeKey at hk
  split at hk
  · rename_i k' hk'
    split at hk
    · cases hk; exact readSystem_key b hk' h
    · cases hk
  · cases hk

end WireBridge
